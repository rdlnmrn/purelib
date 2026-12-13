(ns purelib.build.modular
  "Require both verified modular proof checks on one stable artifact snapshot."
  (:require [babashka.cli :as cli]
            [babashka.fs :as fs]
            [babashka.process :as process]
            [cheshire.core :as json]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [purelib.build.artifacts :as artifacts]
            [purelib.build.modular-tools :as tools]
            [purelib.jobserver :as jobserver]
            [purelib.resources :as resources]
            [purelib.verification.compatibility :as compatibility])
  (:import [java.util.concurrent ArrayBlockingQueue Callable CountDownLatch Executors Future Semaphore]
           [java.util.concurrent.atomic AtomicInteger]))

(def ^:private contract (compatibility/revision :modular))
;; Keep checker allocation consistent with the checked compiler during parallel verification.
(def ^:private environment
  {"PATH" "/usr/bin:/bin"
   "LC_ALL" "C.UTF-8"
   "MIMALLOC_EAGER_COMMIT" "0"
   "MIMALLOC_ARENA_EAGER_COMMIT" "0"})

(defn- runtime! [{:keys [path] :as checker} cache]
  (let [process (process/check @(process/process ["ldd" path]
                                  {:env environment :out :string :err :string}))
        files (keep #(second (re-find #"(/[^\n]+?)[ ]*\(0x[0-9a-f]+\)\s*$" %))
                    (str/split-lines (:out process)))
        libraries (mapv (fn [file] [file (artifacts/observe file)]) (sort (distinct files)))
        _ (artifacts/require! (and (seq libraries) (not (str/includes? (:out process) "not found"))
                                   (every? second libraries)) (str "incomplete runtime for " path))
        observed (into libraries (map #(vector % (artifacts/observe %))) ["/etc/ld.so.cache" "/etc/ld.so.preload"])
        input {:schema contract :runtime observed}
        receipt (fs/path cache "checker-runtimes" (str (artifacts/digest input) ".json"))
        cached (artifacts/read-receipt receipt)
        runtime (if (= input (:input cached))
                  (:runtime cached)
                  (let [runtime (mapv (fn [[file observation]]
                                        [file (when observation (artifacts/fingerprint file observation))]) observed)]
                    (artifacts/write-receipt! receipt {:input input :runtime runtime})
                    runtime))]
    (assoc checker :runtime runtime :runtime-observations observed)))

(defn- checker-key [checker]
  (or (:key checker) (select-keys checker [:name :digest :pin :runtime])))

(defn- verify-checker! [{:keys [path observation runtime-observations]}]
  (artifacts/require! (= observation (artifacts/observe path)) (str "checker changed: " path))
  (doseq [[file observed] runtime-observations]
    (artifacts/require! (= observed (artifacts/observe file)) (str "checker runtime changed: " file))))

(defn- start! [lifecycle command]
  (locking lifecycle
    (artifacts/require! (not (:stopped @lifecycle)) "interrupted modular check")
    (let [child (process/process command {:env environment :out :string :err :string})]
      (swap! lifecycle update :children conj child)
      child)))

(defn- stop! [lifecycle]
  (let [children (locking lifecycle (:children (swap! lifecycle assoc :stopped true)))]
    (doseq [child children] (.destroy ^Process (:proc child)))
    (doseq [child children] @child)))

(defn- command! [lifecycle supervisor checker arguments timeout]
  (let [command (into [supervisor "--timeout" timeout "--" (:path checker)] arguments)
        started (System/nanoTime)
        child (start! lifecycle command)
        result (try @child (finally (swap! lifecycle update :children disj child)))
        elapsed (quot (- (System/nanoTime) started) 1000000)]
    (artifacts/require! (zero? (:exit result))
                        (str (:name checker) ": " (last arguments) " exited " (:exit result) "\n"
                             (str/trim (str (:out result) "\n" (:err result)))))
    {:stdout (:out result) :elapsed-ms elapsed}))

(defn- command-streaming! [lifecycle supervisor checker arguments timeout on-line]
  (let [command (into [supervisor "--timeout" timeout "--" (:path checker)] arguments)
        started (System/nanoTime)
        child (locking lifecycle
                (artifacts/require! (not (:stopped @lifecycle)) "interrupted modular check")
                (let [c (process/process command {:env environment :err :string})]
                  (swap! lifecycle update :children conj c)
                  c))
        lines (volatile! [])]
    (try
      (with-open [reader (io/reader (:out child) :encoding "UTF-8")]
        (loop []
          (when-let [line (.readLine reader)]
            (vswap! lines conj line)
            (when on-line (on-line line))
            (recur))))
      (let [result @child
            elapsed (quot (- (System/nanoTime) started) 1000000)]
        (artifacts/require! (zero? (:exit result))
                            (str (:name checker) ": " (last arguments) " exited " (:exit result) "\n"
                                 (str/trim (str (str/join "\n" (take-last 20 @lines)) "\n" (:err result)))))
        {:lines @lines :elapsed-ms elapsed})
      (finally
        (swap! lifecycle update :children disj child)))))

(defn- graph-accept [checker modules edges]
  (str (:name checker) ": graph: acyclic: " modules " modules, " edges " import edges"))

(defn- graph-roots [roots modules]
  ;; Every discarded root is reachable from another request root. Following
  ;; incoming edges in the acyclic closure ends at a retained root.
  (let [imported (into #{} (comp (mapcat :imports) (map first)) (vals modules))]
    (sort (map artifacts/spelling (remove imported roots)))))

(defn- path-option [search-dirs directories]
  ;; The snapshot resolves every import prefix against the complete path.
  ;; Keep that order while passing only the closure's resolved owners.
  (str "--search-path=" (str/join ":" (filter directories search-dirs))))

(defn- module-accept? [checker footer]
  (let [prefix (str (:name checker) ": accepted ")
        suffix " declarations (--verified)"]
    (and (string? footer) (str/starts-with? footer prefix) (str/ends-with? footer suffix)
         (re-matches #"[0-9]+" (subs footer (count prefix) (- (count footer) (count suffix)))))))

(defn- parse-modular-line [checker line]
  (let [prefix (str (:name checker) ": module ")
        mid ": accepted "
        suffix " declarations (--verified)"]
    (when (and (string? line) (str/starts-with? line prefix) (str/ends-with? line suffix))
      (let [body (subs line (count prefix) (- (count line) (count suffix)))
            idx (str/last-index-of body mid)]
        (when idx
          (let [mod-label (subs body 0 idx)
                count-str (subs body (+ idx (count mid)))]
            (when (re-matches #"[0-9]+" count-str)
              [mod-label (str (:name checker) ": accepted " count-str " declarations (--verified)")])))))))

(def ^:private env-rows
  (mapv vec (sort-by key environment)))

(defn- module-claim [checker row directory-option label]
  {:kind "module"
   :module label
   :closure (:fingerprint row)
   :search-path directory-option
   :verified true
   :contract contract
   :checker (checker-key checker)
   :environment env-rows})

(defn- legacy-module-claim [checker row directory-option label]
  {:kind "module"
   :closure (:fingerprint row)
   :contract contract
   :checker (checker-key checker)
   :environment env-rows
   :arguments ["--verified" "--jobs=1" "--olean" "--module" directory-option "--" label]})

(defn- has-dir-entries? [cache subdir]
  (let [dir (fs/path cache subdir)]
    (boolean (and (fs/directory? dir) (seq (fs/list-dir dir))))))

(defn- io-workers []
  (int (max 1 (min 32 (resources/cpus)))))

(defn- par-mapv [f coll]
  (let [items (vec coll)
        n (count items)
        workers (min (io-workers) n)]
    (if (or (<= workers 1) (< n 32))
      (mapv f items)
      (let [chunk-size (max 8 (quot (+ n workers -1) workers))
            pool (Executors/newFixedThreadPool workers)]
        (try
          (let [futs (mapv (fn [chunk]
                             (.submit pool ^Callable (bound-fn [] (mapv f chunk))))
                           (partition-all chunk-size items))]
            (into [] (mapcat (fn [^Future fut] (.get fut))) futs))
          (finally (.shutdownNow pool)))))))

(defn- par-run! [f coll]
  (let [items (vec coll)
        n (count items)
        workers (min (io-workers) n)]
    (if (or (<= workers 1) (< n 32))
      (run! f items)
      (let [chunk-size (max 8 (quot (+ n workers -1) workers))
            pool (Executors/newFixedThreadPool workers)]
        (try
          (let [futs (mapv (fn [chunk]
                             (.submit pool ^Callable (bound-fn [] (run! f chunk))))
                           (partition-all chunk-size items))]
            (doseq [^Future fut futs] (.get fut)))
          (finally (.shutdownNow pool)))))))

(defn- with-slot [jobserver ^Semaphore slot-semaphore f]
  (if jobserver
    (jobserver/with-slot jobserver f)
    (do
      (.acquire slot-semaphore)
      (try
        (f)
        (finally (.release slot-semaphore))))))

(defn- with-slots
  ([jobserver ^Semaphore slot-semaphore max-n f] (with-slots jobserver slot-semaphore max-n 1 f))
  ([jobserver ^Semaphore slot-semaphore max-n min-n f]
   (let [want (max 1 (int max-n))
         floor (min want (max 1 (int min-n)))]
     (if jobserver
       (let [max-retries (if (>= floor 32) 480 240)]
         (loop [retries 0]
           (let [res (jobserver/with-slots jobserver want
                       (fn [got]
                         (if (or (>= got floor) (>= retries max-retries))
                           [:ok (f got)]
                           [:retry got])))]
             (if (= :ok (first res))
               (second res)
               (do (Thread/sleep 250) (recur (inc retries)))))))
       (do
         (.acquire slot-semaphore)
         (let [extra (if (> want 1)
                       (loop [got 0]
                         (if (and (< got (dec want)) (.tryAcquire slot-semaphore))
                           (recur (inc got))
                           got))
                       0)
               total (+ 1 extra)]
           (try
             (f total)
             (finally (.release slot-semaphore total)))))))))

(defn- lookup-pass [cache checker input incarnation accept? passes-present? pending-present?]
  (when (or passes-present? pending-present?)
    (let [content-key (artifacts/digest input)
          receipt (fs/path cache "passes" (str content-key ".json"))
          acceptable? #(and (= input (:input %)) (accept? (:footer %)) (nat-int? (:elapsed-ms %)))
          cached (when passes-present? (artifacts/read-receipt receipt))]
      (if (acceptable? cached)
        {:pass cached :reused true}
        (when pending-present?
          (let [staging-key (artifacts/digest [content-key incarnation (:observation checker)
                                               (:runtime-observations checker)])
                pending (fs/path cache "pending" (str staging-key ".json"))
                staged (artifacts/read-receipt pending)]
            (when (and (= staging-key (:incarnation staged)) (acceptable? (:pass staged)))
              {:pass (:pass staged) :reused true :receipt receipt :pending pending})))))))

(defn- stage-pass! [cache checker input incarnation pass]
  (let [content-key (artifacts/digest input)
        receipt (fs/path cache "passes" (str content-key ".json"))
        staging-key (artifacts/digest [content-key incarnation (:observation checker)
                                       (:runtime-observations checker)])
        pending (fs/path cache "pending" (str staging-key ".json"))]
    ;; An interrupted run may adopt this result only while every
    ;; observed input still has its original incarnation.
    (artifacts/write-receipt! pending {:incarnation staging-key :pass pass} (constantly nil) false)
    {:pass pass :reused false :receipt receipt :pending pending}))

(defn- lookup-module-pass [cache checker row directory-option label passes-present? pending-present?]
  (when (or passes-present? pending-present?)
    (let [accept? #(module-accept? checker %)]
      (or (lookup-pass cache checker (module-claim checker row directory-option label) (:incarnation row) accept? passes-present? pending-present?)
          (lookup-pass cache checker (legacy-module-claim checker row directory-option label) (:incarnation row) accept? passes-present? pending-present?)))))

(defn- proof! [{:keys [lifecycle cache supervisor reuse-only module-timeout subprocess-semaphore slot-semaphore jobserver passes-present? pending-present?]}
               checker input incarnation arguments accept? & [{:keys [provenance]}]]
  (let [input (if (contains? input :contract)
                input
                (assoc input :contract contract :checker (checker-key checker)
                             :environment env-rows :arguments arguments))]
    (or (lookup-pass cache checker input incarnation accept? passes-present? pending-present?)
        (let [_ (artifacts/require! (not reuse-only)
                                    (str "missing modular " (:kind input) " pass for "
                                         (:name checker) " " (last arguments)))
              timeout (if (= "module" (:kind input)) module-timeout "300")
              {:keys [stdout elapsed-ms]}
              (do (when subprocess-semaphore (.acquire ^Semaphore subprocess-semaphore))
                  (try (with-slot jobserver slot-semaphore
                         #(command! lifecycle supervisor checker arguments timeout))
                       (finally (when subprocess-semaphore (.release ^Semaphore subprocess-semaphore)))))
              accepted (filter accept? (str/split-lines stdout))]
          (artifacts/require! (= 1 (count accepted))
                              (str (:name checker) ": missing unique verified verdict for " (last arguments)))
          (let [pass (cond-> {:input input :elapsed-ms elapsed-ms :timeout-seconds timeout :footer (first accepted)}
                       provenance (assoc :provenance provenance))]
            (stage-pass! cache checker input incarnation pass))))))

(defn- workers! [jobs tasks work]
  (let [pending (ArrayBlockingQueue. (max 1 (count tasks)) false tasks)
        pool (Executors/newFixedThreadPool jobs)
        loop-worker (fn []
                      (loop [done []]
                        (if-let [task (.poll pending)]
                          (let [outcome (try (work task)
                                             (catch Exception e {:error (.getMessage e)}))]
                            (recur (conj done outcome)))
                          done)))]
    (try
      (let [workers (mapv (fn [_] (.submit pool ^Callable (bound-fn [] (loop-worker)))) (range jobs))]
        (into [] (mapcat (fn [^Future worker] (.get worker))) workers))
      (finally (.shutdownNow pool)))))

(defn- memory-limited-jobs [requested]
  ;; Each `--module` worker loads its own decoded context (~0.5-0.7 GiB peak RSS)
  ;; and reads its full import closure from disk; throughput plateaus around 24-32
  ;; concurrent processes while higher concurrency burns extra RAM and kernel time.
  ;; Keep half of a small budget available to other jobs, with up to 24 GiB reserve on large hosts.
  (let [limit (or (resources/available-memory) 0)
        budget (- limit (min (quot limit 2) (* 24 resources/gib)))
        per-worker (* 1280 1024 1024)]
    (int (min requested 32 (resources/cpus) (max 1 (quot budget per-worker))))))

(defn- parse-shard [text]
  (let [[_ k n] (re-matches #"([0-9]+)/([0-9]+)" (str text))
        index (when k (parse-long k))
        total (when n (parse-long n))]
    (artifacts/require! (and index total (pos? total) (<= 1 index total))
                        (str "invalid --shard specification (expected K/N with 1 <= K <= N): " text))
    [index total]))

(defn- make-progress [steps total]
  (when (and steps (pos? steps))
    (let [done (AtomicInteger. 0)
          emitted (AtomicInteger. 0)
          bucket-fresh (atom false)
          last-mark (atom (System/nanoTime))
          lock (Object.)
          emit-step! (fn [id reused? elapsed-ms]
                       (let [payload (cond-> {"id" (str id) "ok" true "reused" (boolean reused?)}
                                       (and (not reused?) (pos? (long elapsed-ms)))
                                       (assoc "elapsedMs" (long elapsed-ms)))]
                         (println (str "@@PROGRESS " (json/generate-string payload)))
                         (flush)))
          emit-up-to! (fn [target]
                        (locking lock
                          (loop []
                            (let [next (inc (.get emitted))]
                              (when (<= next target)
                                (.set emitted next)
                                (let [now (System/nanoTime)
                                      prev @last-mark
                                      _ (reset! last-mark now)
                                      elapsed-ms (quot (- now prev) 1000000)
                                      reused? (not (first (reset-vals! bucket-fresh false)))]
                                  (emit-step! next reused? elapsed-ms))
                                (recur))))))]
      {:graph! (fn [reused? elapsed-ms]
                 (locking lock
                   (reset! last-mark (System/nanoTime))
                   (emit-step! "graph" reused? elapsed-ms)))
       :tick! (fn [reused?]
                (when-not reused? (reset! bucket-fresh true))
                (let [n (.incrementAndGet done)
                      limit (max 0 (dec steps))
                      target (if (pos? total) (min limit (quot (* n steps) total)) limit)]
                  (emit-up-to! target)))
       :finish! (fn [] (emit-up-to! steps))})))

(def ^:private modular-min-uncached 48)
(def ^:private modular-min-efficiency 0.0)
(def ^:private umbrella-min-uncached 48)
(def ^:private umbrella-min-efficiency 0.0)
(def ^:private modular-max-closure-by-checker {"con-leche" 20000 "con-ron" 20000})
(def ^:private modular-max-closure 20000)
(def ^:private modular-per-job-cap 450)
(def ^:private modular-small-host-per-job-cap 100)
(def ^:private modular-small-host-max-jobs 16)
(def ^:private modular-chunk-bytes-per-job (* 48 1024 1024))
(def ^:private modular-bytes-per-module-by-checker
  {"con-leche" (* 2200 1024)
   "con-ron" (* 2850 1024)})
(def ^:private modular-bytes-per-module (* 2850 1024))

(defn- bytes-per-module [checker]
  (get modular-bytes-per-module-by-checker (:name checker) modular-bytes-per-module))

(defn- modular-memory-budget
  ([parallel-checkers] (modular-memory-budget parallel-checkers nil nil))
  ([parallel-checkers checker all-checkers]
   (let [avail (or (resources/available-memory) 0)
         reserve (if (and (= 1 parallel-checkers) (<= avail (* 20 resources/gib)))
                   (min (quot avail 4) (* 5 (quot resources/gib 2)))
                   (min (quot avail 3) (* 12 resources/gib)))
         usable (max 0 (- avail reserve))]
     (if (and checker (> (count all-checkers) 1) (> parallel-checkers 1))
       (let [total-bpm (reduce + 0 (map bytes-per-module all-checkers))]
         (quot (* usable (bytes-per-module checker)) (max 1 total-bpm)))
       (quot usable (max 1 parallel-checkers))))))

(defn- max-modular-closure
  ([checker memory-budget batch-jobs]
   (max-modular-closure checker memory-budget batch-jobs nil))
  ([checker memory-budget _batch-jobs _uncached-count]
   ;; `--only-modules` chunks large uncached sets to stay within batch timeouts,
   ;; so closure planning is bounded by RAM rather than a low-core time cap.
   (let [checker-cap (get modular-max-closure-by-checker (:name checker) modular-max-closure)
         by-memory (max 0 (quot (- memory-budget (* 1 resources/gib)) (bytes-per-module checker)))]
     (min checker-cap by-memory))))

(defn- bitset-set! [^longs bs ^long idx]
  (let [w (unsigned-bit-shift-right idx 6)]
    (aset bs w (bit-or (aget bs w) (bit-shift-left 1 (bit-and idx 63))))))

(defn- bitset-or! [^longs dst ^longs src]
  (dotimes [w (alength dst)]
    (aset dst w (bit-or (aget dst w) (aget src w)))))

(defn- bitset-and-not! [^longs dst ^longs src]
  (dotimes [w (alength dst)]
    (aset dst w (bit-and-not (aget dst w) (aget src w)))))

(defn- bitset-count [^longs bs]
  (loop [w 0, total 0]
    (if (< w (alength bs))
      (recur (inc w) (+ total (Long/bitCount (aget bs w))))
      total)))

(defn- bitset-and-count [^longs a ^longs b]
  (loop [w 0, total 0]
    (if (< w (alength a))
      (recur (inc w) (+ total (Long/bitCount (bit-and (aget a w) (aget b w)))))
      total)))

(defn- bitset-members [^longs bs order]
  (let [n (count order)]
    (loop [w 0, acc (transient [])]
      (if (< w (alength bs))
        (let [word (aget bs w)]
          (if (zero? word)
            (recur (inc w) acc)
            (let [base (bit-shift-left w 6)
                  acc (loop [bits word, acc acc]
                        (if (zero? bits)
                          acc
                          (let [tz (Long/numberOfTrailingZeros bits)
                                idx (+ base tz)]
                            (recur (bit-and bits (unchecked-dec bits))
                                   (if (< idx n) (conj! acc (nth order idx)) acc)))))]
              (recur (inc w) acc))))
        (persistent! acc)))))

(defn- build-closure-bitsets [order modules]
  (let [n (count order)
        words (quot (+ n 63) 64)
        idx-of (into {} (map-indexed (fn [i m] [m i])) order)
        bitsets (object-array n)
        sizes (long-array n)]
    (dotimes [i n]
      (let [m (nth order i)
            bs (long-array words)]
        (bitset-set! bs i)
        (doseq [[dep _] (:imports (modules m))]
          (bitset-or! bs ^longs (aget bitsets (idx-of dep))))
        (aset bitsets i bs)
        (aset sizes i (long (bitset-count bs)))))
    {:idx-of idx-of :bitsets bitsets :sizes sizes :words words :order order}))

(defn- plan-bulk-roots
  "Greedily select single-root `--modular` batches covering dense uncached closures within RAM limits."
  [{:keys [idx-of bitsets ^longs sizes words order]} modules uncached-set max-closure mode]
  (let [min-uncached (if (= mode "modular") 1 modular-min-uncached)
        min-efficiency (if (= mode "modular") 0.0 modular-min-efficiency)
        effective-max (if (= mode "modular") (max max-closure (count order)) max-closure)]
    (if (or (< (count uncached-set) min-uncached) (zero? effective-max))
      []
      (let [remaining (long-array words)
            _ (doseq [m uncached-set] (bitset-set! remaining (idx-of m)))
            ;; Consider maximal uncached modules whose closure fits within `effective-max`
            ;; so oversized top-level facades do not hide eligible sub-roots underneath them.
            eligible (into #{} (filter (fn [m]
                                         (let [c (aget sizes (idx-of m))]
                                           (and (pos? c) (<= c effective-max))))) uncached-set)
            eligible-imported (into #{} (comp (mapcat #(:imports (modules %))) (map first) (filter eligible)) eligible)
            candidates (vec (remove eligible-imported eligible))]
        (loop [selected []]
          (if (< (bitset-count remaining) min-uncached)
            selected
            (let [best (reduce
                         (fn [acc m]
                           (let [idx (idx-of m)
                                 c (aget sizes idx)]
                             (if (and (pos? c) (<= c effective-max))
                               (let [^longs bs (aget bitsets idx)
                                     u (bitset-and-count bs remaining)
                                     eff (/ (double u) (double c))]
                                 (if (and (>= u min-uncached) (>= eff min-efficiency)
                                          (or (nil? acc) (> u (:uncached acc))))
                                   {:root m :closure-size c :uncached u :bitset bs}
                                   acc))
                               acc)))
                         nil candidates)]
              (if-not best
                selected
                (do
                  (bitset-and-not! remaining ^longs (:bitset best))
                  (recur (conj selected {:root (:root best)
                                         :closure (bitset-members ^longs (:bitset best) order)
                                         :uncached (:uncached best)})))))))))))

(defn- umbrella-eligible-root? [modules m]
  (let [s (artifacts/spelling m)
        olean-path (second (first (:parts (modules m))))]
    (and (not (str/ends-with? s "Main"))
         (not (str/starts-with? s "scripts."))
         (not (artifacts/defines-top-level-main? olean-path)))))

(defn- plan-umbrella-batches
  "Pack eligible uncached roots into 1+ ephemeral umbrella batches (each <= max-closure) when single-root batches leave many uncached modules."
  [{:keys [idx-of bitsets ^longs sizes words order]} modules uncached-set max-closure single-batches]
  (let [covered-by-single (into #{} (mapcat :closure) single-batches)
        leftover-count (count (remove covered-by-single uncached-set))]
    (when (and (>= leftover-count umbrella-min-uncached) (pos? max-closure))
      (let [remaining (long-array words)
            _ (doseq [m uncached-set] (bitset-set! remaining (idx-of m)))
            size-eligible (filterv (fn [m]
                                     (let [c (aget sizes (idx-of m))]
                                       (and (pos? c) (<= c max-closure))))
                                   uncached-set)
            eligible (into #{} (keep identity)
                           (par-mapv (fn [m] (when (umbrella-eligible-root? modules m) m)) size-eligible))
            eligible-imported (into #{} (comp (mapcat #(:imports (modules %))) (map first) (filter eligible)) eligible)
            all-candidates (vec (remove eligible-imported eligible))
            trial-bs (long-array words)
            finish (fn [batches]
                     (when (seq batches)
                       (let [umbrella-covered (into #{} (mapcat :closure) batches)
                             umbrella-u (count (filter umbrella-covered uncached-set))
                             single-u (count (filter covered-by-single uncached-set))]
                         (when (>= (- umbrella-u single-u) umbrella-min-uncached)
                           batches))))]
        (loop [batches []]
          (if (< (bitset-count remaining) umbrella-min-uncached)
            (finish batches)
            (let [scored (->> all-candidates
                              (keep (fn [m]
                                      (let [u (bitset-and-count ^longs (aget bitsets (idx-of m)) remaining)]
                                        (when (pos? u) [u m]))))
                              (sort-by (fn [[u _]] (- u)))
                              (mapv second))]
              (if (empty? scored)
                (finish batches)
                (let [union-bs (long-array words)
                      selected-roots
                      (reduce
                        (fn [acc m]
                          (let [^longs bs (aget bitsets (idx-of m))]
                            (if (zero? (bitset-and-count bs remaining))
                              acc
                              (do
                                (System/arraycopy union-bs 0 trial-bs 0 words)
                                (bitset-or! trial-bs bs)
                                (if (<= (bitset-count trial-bs) max-closure)
                                  (do
                                    (System/arraycopy trial-bs 0 union-bs 0 words)
                                    (conj acc m))
                                  acc)))))
                        [] scored)
                      c (bitset-count union-bs)
                      u (bitset-and-count union-bs remaining)
                      eff (if (pos? c) (/ (double u) (double c)) 0.0)]
                  (if (and (>= u umbrella-min-uncached) (>= eff umbrella-min-efficiency))
                    (do
                      (bitset-and-not! remaining union-bs)
                      (recur (conj batches
                                   (if (= 1 (count selected-roots))
                                     {:root (first selected-roots)
                                      :closure (bitset-members union-bs order)
                                      :uncached u}
                                     {:umbrella? true
                                      :umbrella-roots (vec (sort (map artifacts/spelling selected-roots)))
                                      :closure (bitset-members union-bs order)
                                      :uncached u}))))
                    (finish batches)))))))))))

(defn- compile-umbrella!
  "Compile a temporary module importing the selected real roots so `--modular` verifies their union in one pass."
  [lifecycle supervisor search-dirs modules {:keys [umbrella-roots closure]} jobs]
  (let [lean-bin (fs/path (fs/parent supervisor) "lean")]
    (when (fs/regular-file? lean-bin)
      (let [umbrella-name "PurelibModularUmbrella"
            all-dirs (into #{} (mapcat #(:directories (modules %))) closure)
            ordered-dirs (vec (filter all-dirs search-dirs))
            dir (fs/create-temp-dir {:prefix "purelib-modular-umbrella-"})
            lean-file (fs/path dir (str umbrella-name ".lean"))
            olean-file (fs/path dir (str umbrella-name ".olean"))
            env (assoc environment
                       "LEAN_PATH" (str/join ":" ordered-dirs)
                       "LEAN_NUM_THREADS" (str jobs))
            cmd [(str supervisor) "--timeout" "60" "--" (str lean-bin)
                 "-R" (str dir) "-o" (str olean-file) (str lean-file)]
            try-compile
            (fn [roots]
              (spit (fs/file lean-file)
                    (str "module\n" (str/join "\n" (map #(str "import " %) roots)) "\n"))
              (let [child (locking lifecycle
                            (artifacts/require! (not (:stopped @lifecycle)) "interrupted modular check")
                            (let [c (process/process cmd {:env env :out :string :err :string})]
                              (swap! lifecycle update :children conj c)
                              c))]
                (try @child (finally (swap! lifecycle update :children disj child)))))]
        (try
          (loop [roots umbrella-roots, attempts 0]
            (let [result (try-compile roots)]
              (if (and (zero? (:exit result)) (fs/regular-file? olean-file))
                (let [root-set (set roots)
                      kept-closure (if (= (count roots) (count umbrella-roots))
                                     closure
                                     ;; Recompute exact closure of surviving roots when collisions were pruned.
                                     (let [by-spelling (into {} (map (juxt artifacts/spelling identity)) closure)
                                           seeds (keep by-spelling root-set)]
                                       (loop [stack (vec seeds), seen (set seeds)]
                                         (if (empty? stack)
                                           (filterv seen closure)
                                           (let [cur (peek stack)
                                                 deps (remove seen (map first (:imports (modules cur))))]
                                             (recur (into (pop stack) deps) (into seen deps)))))))]
                  {:umbrella-dir (str dir)
                   :umbrella-name umbrella-name
                   :search-dirs (conj ordered-dirs (str dir))
                   :closure kept-closure})
                (let [combined (str (:err result) "\n" (:out result))
                      colliding (into #{} (map second) (re-seq #"error: import ([^\s]+) failed, environment already contains" combined))]
                  (if (and (< attempts 16) (seq colliding) (> (- (count roots) (count colliding)) 1))
                    (recur (filterv #(not (colliding %)) roots) (inc attempts))
                    (do
                      (binding [*out* *err*]
                        (println (str "modular umbrella fallback (lean exited " (:exit result) "): "
                                      (first (str/split-lines (str/trim combined))))))
                      (fs/delete-tree dir)
                      nil))))))
          (catch Exception e
            (fs/delete-tree dir)
            (if (:stopped @lifecycle)
              (throw e)
              (do
                (binding [*out* *err*]
                  (println (str "modular umbrella fallback: " (.getMessage e))))
                nil))))))))

(defn- run-modular-batch-once!
  [{:keys [lifecycle cache supervisor jobserver slot-semaphore]} checker search-dirs modules {:keys [root closure umbrella? umbrella-name] umbrella-search-dirs :search-dirs} uncached-mods batch-jobs parallel-checkers? tracker on-started!]
  (let [root-label (if umbrella? umbrella-name (artifacts/spelling root))
        directory-option (if umbrella?
                           (str "--search-path=" (str/join ":" umbrella-search-dirs))
                           (path-option search-dirs (:directories (modules root))))
        uncached-count (count uncached-mods)
        by-spelling (into {} (map (juxt artifacts/spelling identity)) closure)
        uncached-by-spelling (into {} (map (juxt artifacts/spelling identity)) uncached-mods)
        uncached-spellings (set (keys uncached-by-spelling))
        use-only-modules? (< uncached-count (if umbrella? (inc (count closure)) (count closure)))
        timeout "300"
        verdicts (atom {})
        min-slots (cond
                    (and parallel-checkers? (>= uncached-count 4000))
                    (min (max 1 (quot batch-jobs 2)) 24)
                    (and (= "con-ron" (:name checker)) (>= uncached-count 8000))
                    (min batch-jobs 48)
                    (>= uncached-count 6000)
                    (min batch-jobs 32)
                    :else 1)
        only-file (when use-only-modules?
                    (let [f (fs/create-temp-file {:prefix "purelib-only-modules-" :suffix ".txt"})]
                      (spit (fs/file f) (str (str/join "\n" (sort uncached-spellings)) "\n"))
                      f))]
    (try
      (let [{:keys [lines elapsed-ms actual-jobs provenance-args]}
            (with-slots jobserver slot-semaphore batch-jobs min-slots
              (fn [actual-jobs]
                (when on-started! (on-started!))
                (let [base-args ["--verified" (str "--jobs=" actual-jobs) "--olean" "--modular" directory-option]
                      arguments (cond-> base-args
                                  only-file (conj (str "--only-modules=" only-file))
                                  true (into ["--" root-label]))
                      provenance-args (cond-> base-args
                                        only-file (conj (str "--only-modules=<" uncached-count ">"))
                                        true (into ["--" root-label]))
                      res (command-streaming! lifecycle supervisor checker arguments timeout
                            (fn [line]
                              (when-let [[mod-label footer] (parse-modular-line checker line)]
                                (swap! verdicts assoc mod-label footer)
                                (when (and tracker (uncached-spellings mod-label))
                                  ((:tick! tracker) false)))))]
                  (assoc res :actual-jobs actual-jobs :provenance-args provenance-args))))
            expected-count (if use-only-modules?
                             uncached-count
                             (if umbrella? (inc (count closure)) (count closure)))
            expected-footer (str (:name checker) ": accepted " expected-count " modules (--verified)")
            footer-matches (filter #(= % expected-footer) lines)
            parsed @verdicts
            real-parsed (if (and umbrella? (not use-only-modules?))
                          (do
                            (artifacts/require! (module-accept? checker (get parsed root-label))
                                                (str (:name checker) ": invalid modular umbrella verdict for " root-label))
                            (dissoc parsed root-label))
                          parsed)
            expected-keys (if use-only-modules? (set (keys uncached-by-spelling)) (set (keys by-spelling)))]
        (artifacts/require! (= 1 (count footer-matches))
                            (str (:name checker) ": missing unique modular verdict for " root-label))
        (artifacts/require! (= (set (keys real-parsed)) expected-keys)
                            (str (:name checker) ": modular verdict set disagrees with closure of " root-label))
        (let [provenance (cond-> {:mode "modular" :root root-label :jobs actual-jobs :arguments provenance-args}
                           umbrella? (assoc :umbrella true)
                           use-only-modules? (assoc :only-modules uncached-count))]
          (par-mapv (fn [m]
                      (let [label (artifacts/spelling m)
                            row (modules m)
                            mod-path (path-option search-dirs (:directories row))
                            claim (module-claim checker row mod-path label)
                            footer (get real-parsed label)
                            _ (artifacts/require! (module-accept? checker footer)
                                                  (str (:name checker) ": invalid modular declaration verdict for " label))
                            pass {:input claim :elapsed-ms elapsed-ms :timeout-seconds timeout
                                  :footer footer :provenance provenance}
                            receipt (fs/path cache "passes" (str (artifacts/digest claim) ".json"))]
                        [m {:pass pass :reused false :receipt receipt}]))
                    uncached-mods)))
      (finally
        (when only-file (fs/delete-if-exists only-file))))))

(defn- commit-passes! [passes]
  (let [pending-commits (filterv #(and (:receipt %) (not (:committed %))) passes)]
    (when-let [first-receipt (:receipt (first pending-commits))]
      (fs/create-dirs (fs/parent first-receipt)))
    (let [digests (par-mapv (fn [{:keys [receipt pending pass]}]
                              (let [sha (artifacts/write-receipt! receipt pass (constantly nil) false)]
                                (when pending (fs/delete-if-exists pending))
                                [receipt sha]))
                            pending-commits)
          by-receipt (into {} digests)]
      (mapv (fn [item]
              (if-let [sha (and (:receipt item) (get by-receipt (:receipt item)))]
                (assoc item :committed true :pass-digest sha)
                item))
            passes))))

(defn- module-work-weight [modules m]
  (let [obs (:observations (modules m))]
    (long (or (get-in obs [2 1 1 2]) (get-in obs [0 1 1 2]) 0))))

(defn- sort-tasks-longest-first [modules tasks]
  (vec (sort-by (fn [[m _]] (- (module-work-weight modules m))) tasks)))

(defn- modular-chunk-count [modules uncached-mods batch-jobs]
  (let [n (count uncached-mods)
        jobs (max 1 batch-jobs)]
    (if (> jobs modular-small-host-max-jobs)
      (let [cap (* modular-per-job-cap jobs)]
        (if (<= n cap) 1 (quot (+ n cap -1) cap)))
      (let [count-cap (* (min modular-per-job-cap modular-small-host-per-job-cap) jobs)
            by-count (quot (+ n count-cap -1) count-cap)
            total-bytes (reduce (fn [acc m] (+ acc (module-work-weight modules m))) 0 uncached-mods)
            byte-cap (* modular-chunk-bytes-per-job jobs)
            by-bytes (max 1 (quot (+ total-bytes byte-cap -1) byte-cap))]
        (min n (max 1 by-count by-bytes))))))

(defn- balanced-chunks [modules uncached-mods k]
  (if (<= k 1)
    [(vec uncached-mods)]
    (let [ordered (sort-by (fn [m] (- (module-work-weight modules m))) uncached-mods)
          weights (long-array k)
          buckets (object-array k)]
      (dotimes [i k] (aset buckets i (transient [])))
      (doseq [m ordered]
        (let [w (module-work-weight modules m)
              best (loop [i 1, bi 0, bw (aget weights 0)]
                     (if (< i k)
                       (let [cw (aget weights i)]
                         (if (< cw bw) (recur (inc i) i cw) (recur (inc i) bi bw)))
                       bi))]
          (aset weights best (+ (aget weights best) w))
          (aset buckets best (conj! (aget buckets best) m))))
      (into [] (comp (map persistent!) (filter seq)) buckets))))

(defn- run-modular-batch!
  [opts checker search-dirs modules {:keys [closure] :as batch} uncached-set batch-jobs parallel-checkers? tracker verify! & [on-started!]]
  (let [uncached-mods (filterv uncached-set closure)]
    (if (empty? uncached-mods)
      []
      (let [chunks (balanced-chunks modules uncached-mods (modular-chunk-count modules uncached-mods batch-jobs))
            commit-chunk! (fn [pairs]
                            (if (seq pairs)
                              (do
                                (verify!)
                                (let [committed (commit-passes! (mapv second pairs))]
                                  (mapv (fn [[m _] item] [m item]) pairs committed)))
                              []))]
        (if (= 1 (count chunks))
          (commit-chunk!
            (run-modular-batch-once! opts checker search-dirs modules batch (first chunks)
                                     batch-jobs parallel-checkers? tracker on-started!))
          (into []
                (comp (map-indexed (fn [idx chunk]
                                     (commit-chunk!
                                       (run-modular-batch-once! opts checker search-dirs modules batch chunk
                                                                batch-jobs parallel-checkers? tracker
                                                                (when (zero? idx) on-started!)))))
                      cat)
                chunks))))))

(defn- run-graph-checks!
  [check-options checkers search-dirs owners graph-roots public-inputs graph-incarnation order edges subprocess-budget]
  ;; A successful --module checks that its ModuleData imports match the
  ;; public prefix consumed by --check-graph. Agreement at every visited
  ;; node closes the same roots under the checkers' import relation.
  (let [graph-path (path-option search-dirs (set (vals owners)))
        graph-args (into ["--verified" "--jobs=1" "--check-graph" graph-path "--"] graph-roots)
        run-one (fn [checker]
                  (proof! check-options checker {:kind "graph" :public-inputs public-inputs}
                          graph-incarnation graph-args #(= % (graph-accept checker (count order) edges))))]
    (if (and (> subprocess-budget 1) (> (count checkers) 1))
      (mapv deref (mapv #(future (run-one %)) checkers))
      (mapv run-one checkers))))

(defn- run-single-module!
  [check-options modules search-dirs cache passes-present? pending-present? tracker [module checker]]
  (let [label (artifacts/spelling module)
        row (modules module)
        directory-option (path-option search-dirs (:directories row))
        arguments ["--verified" "--jobs=1" "--olean" "--module" directory-option "--" label]
        claim (module-claim checker row directory-option label)
        pass (or (lookup-module-pass cache checker row directory-option label passes-present? pending-present?)
                 (proof! check-options checker claim (:incarnation row) arguments
                         #(module-accept? checker %)
                         {:provenance {:mode "module" :arguments arguments}}))]
    (when tracker ((:tick! tracker) (boolean (:reused pass))))
    pass))

(defn- plan-checker-batches
  [bitsets modules by-checker checkers active-checkers jobs mode shared-jobserver?]
  (let [par-jobs (int (max 1 (min (resources/cpus) (max 1 (quot jobs (max 1 (count active-checkers)))))))
        ser-jobs (int (max 1 (min (resources/cpus) jobs)))
        ser-budget (modular-memory-budget 1)
        par-budget-for (fn [checker] (modular-memory-budget (count active-checkers) checker active-checkers))
        par-jobs-for (fn [checker]
                       (if (and (> (count active-checkers) 1) (>= jobs 64))
                         (if (= "con-ron" (:name checker))
                           (min 48 (max par-jobs (quot (* jobs 55) 100)))
                           (min 36 (max par-jobs (quot (* jobs 40) 100))))
                         par-jobs))
        plan-for (fn [checker budget n-jobs]
                   (let [uncached-set (set (map first (get by-checker checker)))
                         max-c (max-modular-closure checker budget n-jobs (count uncached-set))
                         single-batches (plan-bulk-roots bitsets modules uncached-set max-c mode)
                         umbrellas (when (= mode "auto")
                                     (plan-umbrella-batches bitsets modules uncached-set max-c single-batches))]
                     {:single-batches single-batches :umbrellas umbrellas :max-closure max-c}))
        plan-all-par (fn []
                       (into {} (map (fn [checker]
                                       [(:name checker) (plan-for checker (par-budget-for checker) (par-jobs-for checker))]))
                             checkers))
        plan-all-ser (fn []
                       (into {} (map (fn [checker]
                                       [(:name checker) (plan-for checker ser-budget ser-jobs)]))
                             checkers))
        has-any? (fn [plan-map] (some (fn [{:keys [single-batches umbrellas]}] (or (seq single-batches) (seq umbrellas))) (vals plan-map)))
        ;; On large hosts (>= 64 cores and enough RAM for proportional budgets to fit
        ;; each checker's uncached closure in a single umbrella), run con-leche and
        ;; con-ron concurrently with asymmetric core budgets (e.g. 36 + 48). On smaller
        ;; or memory-tight hosts under a shared jobserver, run large checkers sequentially
        ;; so neither risks starving near the batch timeout.
        large-uncached? (some #(>= (count (get by-checker %)) 2000) active-checkers)
        fits-par-memory? (every? (fn [checker]
                                   (let [uncached-n (count (get by-checker checker))
                                         max-c (max-modular-closure checker (par-budget-for checker) (par-jobs-for checker) uncached-n)]
                                     (>= max-c uncached-n)))
                                 active-checkers)
        prefer-sequential? (or (< jobs (count active-checkers))
                               (and shared-jobserver?
                                    (> (count active-checkers) 1)
                                    large-uncached?
                                    (or (< jobs 64) (not fits-par-memory?))))
        plans-par (when-not prefer-sequential? (plan-all-par))
        plans-ser (when (or prefer-sequential? (not (has-any? plans-par))) (plan-all-ser))
        parallel-checkers? (and (not prefer-sequential?) (nil? plans-ser))
        plans (or plans-ser plans-par)
        shared? (and parallel-checkers? (> (count active-checkers) 1))
        batch-plan
        (into {}
          (map (fn [checker]
                 (let [{:keys [single-batches umbrellas]} (get plans (:name checker))
                       checker-jobs (if shared? (par-jobs-for checker) ser-jobs)
                       checker-budget (if shared? (par-budget-for checker) ser-budget)
                       batches (if (seq umbrellas) (vec umbrellas) (vec single-batches))
                       bpm (bytes-per-module checker)
                       conc (if (empty? batches)
                              0
                              (let [max-batch-mem (apply max (map #(* (count (:closure %)) bpm) batches))
                                    mem-conc (max 1 (quot (max 0 (- checker-budget (* 1 resources/gib)))
                                                          (max 1 max-batch-mem)))
                                    max-ron-conc (if shared?
                                                   (max 1 (min 2 (quot checker-jobs 24)))
                                                   (max 1 (min 4 (quot jobs 24))))]
                                (if (and (= "con-ron" (:name checker)) (> (count batches) 1) (>= checker-jobs 24))
                                  (int (min max-ron-conc (count batches) mem-conc))
                                  1)))
                       raw-per-batch (max 1 (quot checker-jobs (max 1 conc)))
                       per-batch-jobs (cond
                                        shared? (if (= "con-ron" (:name checker))
                                                  (min 48 raw-per-batch)
                                                  (min 40 raw-per-batch))
                                        prefer-sequential?
                                        (if (= "con-ron" (:name checker))
                                          (min 80 raw-per-batch)
                                          (min 72 raw-per-batch))
                                        (= "con-ron" (:name checker)) (min 72 raw-per-batch)
                                        :else raw-per-batch)]
                   [(:name checker) {:batches batches :fallback-batches (vec single-batches)
                                     :conc conc :per-batch-jobs per-batch-jobs}])))
          active-checkers)]
    {:parallel-checkers? parallel-checkers? :batch-plan batch-plan}))

(defn- materialize-umbrellas!
  "Compile each unique umbrella batch once (shared across checkers) and fall back to single-root batches on error."
  [{:keys [lifecycle supervisor jobserver slot-semaphore]} search-dirs modules batch-plan jobs]
  (let [compiled (atom {})
        dirs (atom [])
        compile-one!
        (fn [spec]
          (if-not (:umbrella? spec)
            spec
            (let [key (:umbrella-roots spec)
                  built (if (contains? @compiled key)
                          (get @compiled key)
                          (let [res (with-slots jobserver slot-semaphore (min 8 jobs)
                                      #(compile-umbrella! lifecycle supervisor search-dirs modules spec %))]
                            (swap! compiled assoc key res)
                            (when-let [d (:umbrella-dir res)] (swap! dirs conj d))
                            res))]
              (when built (merge spec built)))))
        resolve-entry
        (fn [{:keys [batches fallback-batches] :as entry}]
          (if (some :umbrella? batches)
            (let [resolved (mapv compile-one! batches)]
              (if (every? some? resolved)
                (assoc entry :batches resolved)
                (assoc entry :batches fallback-batches :conc (if (seq fallback-batches) 1 0))))
            entry))]
    {:batch-plan (into {} (map (fn [[k v]] [k (resolve-entry v)])) batch-plan)
     :umbrella-dirs @dirs}))

(defn- run-checker-batches!
  [check-options checker search-dirs modules batches conc per-batch-jobs parallel-checkers? uncached-all tracker batches-started verify!]
  (cond
    (empty? batches) []

    (= conc 1)
    (let [signaled (atom false)
          signal! #(when (compare-and-set! signaled false true)
                     (.countDown ^CountDownLatch batches-started))]
      (try
        (loop [bs batches, uncached uncached-all, acc []]
          (if-let [batch (first bs)]
            (let [pairs (run-modular-batch! check-options checker search-dirs modules batch uncached per-batch-jobs parallel-checkers? tracker verify! signal!)
                  covered (set (map first pairs))]
              (recur (rest bs) (apply disj uncached covered) (into acc pairs)))
            acc))
        (finally (signal!))))

    :else
    (let [claimed (atom #{})
          pending-batches (ArrayBlockingQueue. (count batches) false batches)
          pool (Executors/newFixedThreadPool conc)
          run-lane
          (fn []
            (let [signaled (atom false)
                  signal! #(when (compare-and-set! signaled false true)
                             (.countDown ^CountDownLatch batches-started))]
              (try
                (loop [acc []]
                  (if-let [batch (.poll pending-batches)]
                    (let [mine (loop []
                                 (let [prev @claimed
                                       ours (into #{} (remove prev) (filter uncached-all (:closure batch)))]
                                   (if (compare-and-set! claimed prev (into prev ours))
                                     ours
                                     (recur))))]
                      (if (empty? mine)
                        (recur acc)
                        (let [pairs (run-modular-batch! check-options checker search-dirs modules batch mine per-batch-jobs parallel-checkers? tracker verify! signal!)]
                          (recur (into acc pairs)))))
                    acc))
                (finally (signal!)))))]
      (try
        (let [futs (mapv (fn [_] (.submit pool ^Callable (bound-fn [] (run-lane)))) (range conc))]
          (into [] (mapcat #(.get ^Future %)) futs))
        (finally (.shutdownNow pool))))))

(defn- run-checker-plan!
  [check-options checker search-dirs modules by-checker batch-plan parallel-checkers? worker-count tracker batches-started verify! run-single]
  (let [{:keys [batches conc per-batch-jobs]} (get batch-plan (:name checker))
        missing-for-checker (vec (get by-checker checker))
        uncached-all (set (map first missing-for-checker))
        planned-covered (into #{} (mapcat :closure) batches)
        unplanned-leftover (sort-tasks-longest-first
                             modules
                             (filterv (fn [[m _]] (not (planned-covered m))) missing-for-checker))
        batch-pairs (run-checker-batches! check-options checker search-dirs modules batches conc per-batch-jobs parallel-checkers? uncached-all tracker batches-started verify!)
        committed-batch-outcomes (if (seq batch-pairs)
                                   (do
                                     (verify!)
                                     (commit-passes! (mapv second batch-pairs)))
                                   [])
        leftover-outcomes (if (seq unplanned-leftover)
                            (do
                              (when (empty? batches)
                                (.await ^CountDownLatch batches-started))
                              (workers! worker-count unplanned-leftover run-single))
                            [])
        covered-mods (into (into #{} (map first) batch-pairs)
                           (map first) unplanned-leftover)
        residual (sort-tasks-longest-first
                   modules
                   (filterv (fn [[m _]] (not (covered-mods m))) missing-for-checker))
        residual-outcomes (if (seq residual)
                            (workers! worker-count residual run-single)
                            [])]
    {:outcomes (into (into committed-batch-outcomes leftover-outcomes) residual-outcomes)}))

(defn- run-planned-checks!
  [check-options {:keys [search-dirs modules order]} checkers cached-outcomes missing worker-count jobs mode tracker verify! run-single]
  (let [by-checker (group-by second missing)
        threshold (if (= mode "modular") 1 modular-min-uncached)
        worth-planning? (some #(>= (count %) threshold) (vals by-checker))]
    (if-not worth-planning?
      (into cached-outcomes (workers! worker-count (sort-tasks-longest-first modules missing) run-single))
      (let [bitsets (build-closure-bitsets order modules)
            active-checkers (filterv #(seq (get by-checker %)) checkers)
            {:keys [parallel-checkers? batch-plan]}
            (plan-checker-batches bitsets modules by-checker checkers active-checkers jobs mode
                                  (boolean (:jobserver check-options)))
            {:keys [batch-plan umbrella-dirs]}
            (materialize-umbrellas! check-options search-dirs modules batch-plan worker-count)]
        (try
          (let [;; Let all initial `--modular` batches acquire their multi-slot jobserver
                ;; budgets before leftover `--module` workers start claiming single slots.
                initial-batch-lanes (if parallel-checkers?
                                      (reduce + 0 (map #(min (:conc %) (count (:batches %))) (vals batch-plan)))
                                      0)
                batches-started (CountDownLatch. (int initial-batch-lanes))
                run-one (fn [checker]
                          (try [:ok (run-checker-plan! check-options checker search-dirs modules by-checker
                                                       batch-plan parallel-checkers? worker-count tracker batches-started verify! run-single)]
                               (catch Exception e [:error (.getMessage e)])))
                checker-results (if (and parallel-checkers? (> (count active-checkers) 1))
                                  (mapv deref (mapv #(future (run-one %)) active-checkers))
                                  (mapv run-one active-checkers))
                checker-errors (keep (fn [[tag v]] (when (= tag :error) {:error v})) checker-results)
                checker-outcomes (into [] (mapcat (fn [[tag v]] (when (= tag :ok) (:outcomes v)))) checker-results)]
            (vec (concat cached-outcomes checker-outcomes checker-errors)))
          (finally
            (doseq [d umbrella-dirs]
              (try (fs/delete-tree d) (catch Exception _ nil)))))))))

(defn- check! [lifecycle {:keys [root tool-root search-dir roots cache receipt jobs shard graph-only no-graph reuse-only quiet progress mode checker] :as options}]
  (let [cache (or cache (fs/path root ".lake/verification/modular"))
        mode (or mode "auto")
        passes-present? (has-dir-entries? cache "passes")
        pending-present? (has-dir-entries? cache "pending")
        subprocess-budget (memory-limited-jobs jobs)
        check-options (assoc options :lifecycle lifecycle :cache cache
                             :passes-present? passes-present?
                             :pending-present? pending-present?
                             :slot-semaphore (Semaphore. (int (max 1 jobs)))
                             :subprocess-semaphore (Semaphore. (int (max 1 subprocess-budget))))
        input-cache (fs/path root ".lake/verification/input")
        {:keys [search-dirs owners modules order] :as graph} (artifacts/graph! input-cache search-dir roots)
        root-spellings (mapv artifacts/spelling roots)
        graph-roots (vec (graph-roots roots modules))
        by-name (sort order)
        closure (mapv (fn [name] [name (:fingerprint (modules name))]) by-name)
        graph-digest (artifacts/digest closure)
        public-inputs (artifacts/digest (mapv #(vector % (first (:parts (modules %)))) by-name))
        graph-incarnation (artifacts/digest (mapv #(:incarnation (modules %)) by-name))
        edges (transduce (map #(count (:imports %))) + (vals modules))
        all-pins (tools/pins tool-root)
        selected-pins (if checker
                        (let [matched (filterv #(= checker (name (first %))) all-pins)]
                          (artifacts/require! (= 1 (count matched))
                                              (str "unknown --checker " (pr-str checker)
                                                   " (expected one of: " (str/join ", " (map (comp name first) all-pins)) ")"))
                          matched)
                        all-pins)
        checkers (mapv (fn [[checker-name pin]]
                         (let [installed (runtime! (tools/installed root checker-name pin) cache)]
                           (assoc installed :key (checker-key installed))))
                       selected-pins)
        checker-label (str/join " and " (map :name checkers))
        verify! (fn [] (artifacts/verify! graph) (run! verify-checker! checkers))
        run-graph! #(run-graph-checks! check-options checkers search-dirs owners graph-roots
                                       public-inputs graph-incarnation order edges subprocess-budget)]
    (if graph-only
      (let [graph-passes (run-graph!)]
        (verify!)
        (commit-passes! graph-passes)
        (when receipt
          (artifacts/write-receipt! (fs/absolutize receipt)
            {:schema contract :kind "graph" :roots root-spellings :graph-roots graph-roots
             :graph-inputs public-inputs :modules (count order) :import-edges edges
             :passes (->> graph-passes (map #(artifacts/digest (:pass %))) sort vec)}
            verify!))
        (when-not quiet
          (println (str "Verified import graph (" (count order) " modules, " edges " edges) with " checker-label ". Reused "
                        (count (filter :reused graph-passes)) " of " (count graph-passes) " graph checks."))))
      (let [tasks (vec (for [module order, checker checkers] [module checker]))
            selected (if-let [[k n] shard]
                       (vec (keep-indexed (fn [idx task] (when (= (dec k) (mod idx n)) task)) tasks))
                       tasks)
            tracker (when-not shard (make-progress progress (count selected)))
            graph-passes (when-not (or shard no-graph)
                           (let [started (System/nanoTime)
                                 passes (run-graph!)
                                 elapsed-ms (quot (- (System/nanoTime) started) 1000000)]
                             (when tracker ((:graph! tracker) (every? :reused passes) elapsed-ms))
                             passes))
            worker-count subprocess-budget
            run-single #(run-single-module! check-options modules search-dirs cache passes-present? pending-present? tracker %)
            outcomes
            (if (or shard reuse-only (= mode "module"))
              (workers! worker-count (sort-tasks-longest-first modules selected) run-single)
              ;; Probe cache in parallel first; only consider `--modular` for large uncached sets.
              (let [probed (if (or passes-present? pending-present?)
                             (workers! worker-count selected
                               (fn [[module checker :as task]]
                                 (let [label (artifacts/spelling module)
                                       row (modules module)
                                       directory-option (path-option search-dirs (:directories row))]
                                   (if-let [hit (lookup-module-pass cache checker row directory-option label passes-present? pending-present?)]
                                     (do (when tracker ((:tick! tracker) true)) {:hit hit})
                                     {:miss task}))))
                             (mapv (fn [task] {:miss task}) selected))
                    cached-outcomes (vec (keep :hit probed))
                    missing (vec (keep :miss probed))]
                (if (empty? missing)
                  cached-outcomes
                  (run-planned-checks! check-options graph checkers cached-outcomes missing worker-count jobs mode tracker verify! run-single))))
            all-passes (concat graph-passes outcomes)
            errors (keep :error outcomes)]
        (verify!)
        (let [all-passes (commit-passes! all-passes)]
          (doseq [error errors] (binding [*out* *err*] (println error)))
          (artifacts/require! (empty? errors) (str (count errors) " of " (count selected) " modular checks did not pass"))
          (if-let [[k n] shard]
            (do
              (when receipt
                (artifacts/write-receipt! (fs/absolutize receipt)
                  {:schema contract :kind "shard" :shard [k n] :total-tasks (count tasks)
                   :checked (count selected)
                   :passes (->> (par-mapv #(or (:pass-digest %) (artifacts/digest (:pass %))) all-passes) sort vec)}
                  verify!))
              (when-not quiet
                (println (str "Modular shard " k "/" n ": verified " (count selected) " of " (count tasks)
                              " module checks (" (count (filter :reused outcomes)) " reused)."))))
            (do
              (when receipt
                (artifacts/write-receipt! (fs/absolutize receipt)
                  {:schema contract :roots root-spellings :graph-roots graph-roots
                   :search-dirs search-dirs :closure graph-digest :graph-inputs public-inputs
                   :modules (count order) :import-edges edges :checkers (mapv checker-key checkers)
                   :passes (->> (par-mapv #(or (:pass-digest %) (artifacts/digest (:pass %))) all-passes) sort vec)}
                  verify!))
              (when tracker ((:finish! tracker)))
              (when-not quiet
                (println (str "Verified " (count order) " modules with " checker-label ". Reused "
                              (count (filter :reused outcomes)) " of " (count tasks) " module checks."))))))))))

(defn -main [& args]
  (let [lifecycle (atom {:stopped false :children #{}})
        runtime (Runtime/getRuntime)
        hook (Thread. #(stop! lifecycle))]
    (.addShutdownHook runtime hook)
    (try
      (try
        (let [{:keys [opts args]}
              (cli/parse-args args {:restrict true
                                   :spec {:tool-root {:require true}
                                          :supervisor {:require true}
                                          :jobs {:coerce :int :default (min 16 (resources/cpus))}
                                          :search-dir {:require true :collect []}
                                          :receipt {}
                                          :manifest {}
                                          :shard {:coerce :string}
                                          :graph-only {:coerce :boolean}
                                          :no-graph {:coerce :boolean}
                                          :reuse-only {:coerce :boolean}
                                          :quiet {:coerce :boolean}
                                          :progress {:coerce :int}
                                          :mode {:coerce :string :default "auto"}
                                          :checker {:coerce :string}
                                          :cache {}}})
              modules (if-let [manifest (:manifest opts)]
                        (do (artifacts/require! (empty? args) "provide a manifest or positional modules")
                            (str/split-lines (slurp (fs/file manifest))))
                        args)
              shard (some-> (:shard opts) parse-shard)
              graph-only (boolean (:graph-only opts))
              no-graph (boolean (:no-graph opts))
              mode (:mode opts)
              _ (artifacts/require! (#{"auto" "module" "modular"} mode) "--mode must be auto, module or modular")
              _ (artifacts/require! (not (and shard graph-only)) "cannot combine --shard and --graph-only")
              _ (artifacts/require! (not (and graph-only no-graph)) "cannot combine --graph-only and --no-graph")
              _ (artifacts/require! (not (and no-graph (:receipt opts))) "cannot write a final --receipt with --no-graph")
              _ (artifacts/require! (not (and shard (:reuse-only opts))) "cannot combine --shard and --reuse-only")
              _ (artifacts/require! (not (and graph-only (:reuse-only opts))) "cannot combine --graph-only and --reuse-only")
              timeout (or (System/getenv "CCL_MODULE_TIMEOUT_SECONDS") "120")
              seconds (parse-double (str/trim timeout))
              max-jobs (max 100 (int (resources/cpus)))
              js (jobserver/open)
              opts (assoc opts :roots (mapv artifacts/module-name modules) :root (fs/cwd)
                               :shard shard :graph-only graph-only :no-graph no-graph :module-timeout timeout :jobserver js)]
          (try
            (artifacts/require! (<= 1 (:jobs opts) max-jobs) (str "--jobs must be between 1 and " max-jobs))
            (artifacts/require! (and (re-matches #"[0-9.\sEe+-]+" timeout)
                                     (some? seconds) (< 0 seconds) (<= seconds 300))
                                "CCL_MODULE_TIMEOUT_SECONDS must be a finite number in (0, 300]")
            (check! lifecycle (update opts :jobs min (resources/cpus)))
            (finally
              (jobserver/close! js))))
        (finally
          (stop! lifecycle)
          (.removeShutdownHook runtime hook)))
      (catch Exception error
        (binding [*out* *err*] (println "modular checking:" (.getMessage error)))
        (System/exit 1)))))
