(ns purelib.profiling.chains
  "Critical-path, staircase-import, cross-domain bridge, hub-split and public-import audits."
  (:require [clojure.data.json :as cjson]
            [clojure.set :as set]
            [clojure.string :as str]
            [purelib.artifacts.bytes :as b]
            [purelib.resources :as resources]
            [purelib.source.facts :as facts])
  (:import [java.io BufferedReader]
           [java.nio.charset StandardCharsets]
           [java.nio.file Files FileVisitOption LinkOption Path]
           [java.util.concurrent Callable Executors Future]))

(set! *warn-on-reflection* true)

(def ^:private source-roots ["Purelib" "TestPurelib" "formalisations" "examples"])

(def ^:private foundational-domains
  #{"Purelib.Data" "Purelib.Algebra" "Purelib.Tactic" "Purelib.Elab" "Purelib.System"})

(def ^:private body-start-re
  #"^(?:namespace|section|end|open|export|def|theorem|lemma|abbrev|opaque|structure|inductive|class|instance|example|variable|variables|universe|universes|set_option|attribute|initialize|builtin_initialize|run_cmd|run_meta|run_elab|elab|syntax|macro|macro_rules|local|scoped|protected|unsafe|partial|noncomputable|mutual|deriving|private\s+(?!import)|public\s+(?!import|meta\s+import))\b")

(defn- read-header-prefix
  "Read only the import preamble of a Lean source file so full-repo header scans stay fast."
  [^Path path]
  (let [sb (StringBuilder.)]
    (with-open [^BufferedReader reader (Files/newBufferedReader path StandardCharsets/UTF_8)]
      (loop [lines 0, in-block 0]
        (if-let [^String line (.readLine reader)]
          (let [trimmed (str/trim line)
                opens (count (re-seq #"/-" line))
                closes (count (re-seq #"-/" line))
                next-block (max 0 (+ in-block (- opens closes)))]
            (if (and (zero? in-block)
                     (not (str/blank? trimmed))
                     (not (str/starts-with? trimmed "--"))
                     (not (str/starts-with? trimmed "/-"))
                     (re-find body-start-re trimmed))
              {:header (str sb) :lines (long (inc lines))}
              (do
                (.append sb line)
                (.append sb "\n")
                (recur (inc lines) next-block))))
          {:header (str sb) :lines (long lines)})))))

(defn- count-lines [^Path path]
  (with-open [^BufferedReader reader (Files/newBufferedReader path StandardCharsets/UTF_8)]
    (loop [n 0]
      (if (.readLine reader) (recur (inc n)) n))))

(defn- path->module [^Path root ^Path file]
  (let [rel (str (.relativize root file))
        no-ext (subs rel 0 (- (count rel) 5))]
    (str/replace no-ext "/" ".")))

(defn- par-mapv [f coll]
  (let [items (vec coll)
        n (count items)
        workers (int (max 1 (min 16 (resources/cpus) n)))]
    (if (or (<= workers 1) (< n 32))
      (mapv f items)
      (let [chunk-size (max 8 (quot (+ n workers -1) workers))
            pool (Executors/newFixedThreadPool workers)]
        (try
          (let [futs (mapv (fn [chunk]
                             (.submit pool ^Callable (fn [] (mapv f chunk))))
                           (partition-all chunk-size items))]
            (into [] (mapcat (fn [^Future fut] (.get fut))) futs))
          (finally (.shutdownNow pool)))))))

(defn discover-modules
  "Scan project `.lean` sources under `root` and return `{module {:path :imports :public-imports :lines}}`."
  [root]
  (let [^Path root-path (b/path root)
        files (vec
                (for [^String dir source-roots
                      :let [^Path start (.resolve root-path dir)]
                      :when (Files/isDirectory start (into-array LinkOption [LinkOption/NOFOLLOW_LINKS]))
                      ^Path p (with-open [stream (Files/walk start (make-array FileVisitOption 0))]
                                (vec (filter (fn [^Path f]
                                               (and (Files/isRegularFile f (into-array LinkOption [LinkOption/NOFOLLOW_LINKS]))
                                                    (str/ends-with? (str (.getFileName f)) ".lean")))
                                             (iterator-seq (.iterator stream)))))]
                  p))
        rows (par-mapv
               (fn [^Path f]
                 (let [mod-name (path->module root-path f)
                       {:keys [header]} (read-header-prefix f)
                       imps (facts/imports header)
                       pub-imps (vec (keep (fn [[dep mode]]
                                             (when (str/starts-with? ^String mode "public") dep))
                                           imps))
                       all-imps (mapv first imps)]
                   [mod-name {:module mod-name
                              :path f
                              :imports all-imps
                              :public-imports (set pub-imps)
                              :import-modes (into {} imps)
                              :lines (count-lines f)}]))
               files)
        all-mods (into {} rows)
        mod-set (set (keys all-mods))]
    (into {}
      (map (fn [[m info]]
             [m (assoc info
                       :project-imports (filterv mod-set (:imports info))
                       :project-public-imports (filterv mod-set (filter (:public-imports info) (:imports info))))]))
      all-mods)))

(def ^:private built-line-re
  #"(?U)^.*\] Built ([A-Za-z0-9_.]+) \((\d+(?:\.\d+)?)(ms|s)\)$")

(defn read-log-timings
  "Parse `Built Mod (1.2s)` durations from a Lake build log restricted to `modules`."
  [log-path modules]
  (let [mod-set (set (keys modules))
        text (b/read-text log-path)]
    (reduce (fn [acc line]
              (if-let [[_ mod-name val-str unit] (re-matches built-line-re line)]
                (if (contains? mod-set mod-name)
                  (let [secs (/ (Double/parseDouble val-str) (if (= unit "ms") 1000.0 1.0))]
                    (assoc acc mod-name secs))
                  acc)
                acc))
            {}
            (str/split-lines text))))

(defn read-receipt-timings
  "Read per-module compile seconds from `.lake/module-times/lean/*.json` for `modules` under `root`."
  [root modules]
  (let [^Path root-path (.normalize (.toAbsolutePath (b/path root)))
        ^Path dir (.resolve root-path ".lake/module-times/lean")
        path->mod (into {} (map (fn [[m {:keys [^Path path]}]]
                                  [(str (.normalize (.toAbsolutePath path))) m]))
                        modules)]
    (if-not (Files/isDirectory dir (into-array LinkOption [LinkOption/NOFOLLOW_LINKS]))
      {}
      (let [files (with-open [stream (Files/newDirectoryStream dir "*.json")]
                    (vec (iterator-seq (.iterator stream))))
            parsed (par-mapv
                     (fn [^Path f]
                       (try
                         (let [m (cjson/read-str (Files/readString f StandardCharsets/UTF_8))
                               mod-path (get m "module")
                               exit-code (get m "exit_code")
                               secs (get m "seconds")]
                           (when (and (string? mod-path)
                                      (= 0 exit-code)
                                      (number? secs)
                                      (contains? path->mod mod-path))
                             [(get path->mod mod-path) (double secs) (.toMillis (Files/getLastModifiedTime f (make-array LinkOption 0)))]))
                         (catch Exception _ nil)))
                     files)]
        (into {}
          (map (fn [[m {:keys [seconds]}]] [m seconds]))
          (reduce (fn [acc entry]
                    (if-let [[mod-name secs mtime] entry]
                      (let [prev (get acc mod-name)]
                        (if (or (nil? prev) (> (long mtime) (long (:mtime prev))))
                          (assoc acc mod-name {:seconds secs :mtime mtime})
                          acc))
                      acc))
                  {}
                  parsed))))))

(defn- private-decl-name? [^String decl-name]
  (and (string? decl-name) (str/starts-with? decl-name "_private.")))

(defn parse-ilean-data
  "Extract declaration counts and external owner references from a decoded `.ilean` JSON map."
  [mod-name data]
  (let [decls-map (get data "decls")
        decls (if (map? decls-map) (set (keys decls-map)) #{})
        priv-count (count (filter private-decl-name? decls))
        pub-count (- (count decls) priv-count)
        refs (get data "references")
        n (if (sequential? refs) (count refs) 0)]
    (loop [i 0, refs-by-owner (transient {}), pub-refs-by-owner (transient {})]
      (if (>= (inc i) n)
        {:module mod-name
         :decls decls
         :total-decls (count decls)
         :public-decls pub-count
         :private-decls priv-count
         :facade? (zero? (count decls))
         :refs-by-owner (persistent! refs-by-owner)
         :public-refs-by-owner (persistent! pub-refs-by-owner)}
        (let [ref-key (nth refs i)
              usage-obj (nth refs (inc i))]
          (if (and (sequential? ref-key)
                   (>= (count ref-key) 3)
                   (= 0 (nth ref-key 0)))
            (let [owner (nth ref-key 1)
                  cname (nth ref-key 2)
                  usages (when (map? usage-obj) (get usage-obj "usages"))
                  used-in-public?
                  (if (seq usages)
                    (boolean
                      (some (fn [u]
                              (if (and (sequential? u) (>= (count u) 5))
                                (not (private-decl-name? (nth u 4)))
                                ;; Usages without an enclosing declaration (e.g. top-level signature/attribute)
                                true))
                            usages))
                    false)
                  r-next (assoc! refs-by-owner owner (conj (get refs-by-owner owner #{}) cname))
                  p-next (if used-in-public?
                           (assoc! pub-refs-by-owner owner (conj (get pub-refs-by-owner owner #{}) cname))
                           pub-refs-by-owner)]
              (recur (+ i 2) r-next p-next))
            (recur (+ i 2) refs-by-owner pub-refs-by-owner)))))))

(defn read-ilean-info
  "Read `.ilean` reference and declaration metadata in parallel from `build-dir` for `modules`."
  [build-dir modules]
  (let [^Path base (b/path build-dir)
        mod-names (vec (keys modules))]
    (if-not (Files/isDirectory base (into-array LinkOption [LinkOption/NOFOLLOW_LINKS]))
      {}
      (let [entries (par-mapv
                      (fn [^String mod-name]
                        (let [^Path f (.resolve base (str (str/replace mod-name "." "/") ".ilean"))]
                          (when (Files/isRegularFile f (into-array LinkOption [LinkOption/NOFOLLOW_LINKS]))
                            (try
                              [mod-name (parse-ilean-data mod-name (cjson/read-str (Files/readString f StandardCharsets/UTF_8)))]
                              (catch Exception _ nil)))))
                      mod-names)]
        (into {} (keep identity) entries)))))

(defn domain-of
  "Return the top-level mathematical/subject domain of a module name."
  [^String mod-name]
  (let [parts (str/split mod-name #"\.")]
    (cond
      (and (>= (count parts) 3) (= "Purelib" (nth parts 0)) (= "Examples" (nth parts 1)))
      (str (nth parts 0) "." (nth parts 1) "." (nth parts 2))

      (>= (count parts) 2)
      (str (nth parts 0) "." (nth parts 1))

      :else mod-name)))

(defn subtree-key
  "Grouping key for distinct critical-path tips."
  [^String mod-name]
  (let [parts (str/split mod-name #"\.")]
    (if (>= (count parts) 3)
      (str/join "." (take 3 parts))
      mod-name)))

(defn matches-scope? [scope-prefixes ^String mod-name]
  (or (empty? scope-prefixes)
      (boolean (some (fn [^String prefix]
                       (or (= mod-name prefix)
                           (str/starts-with? mod-name (str prefix "."))))
                     scope-prefixes))))

(defn topo-order
  "Return project modules in dependency-first topological order."
  [modules]
  (let [in-deg (atom (into {} (map (fn [[m {:keys [project-imports]}]] [m (count project-imports)])) modules))
        rdeps (reduce (fn [acc [m {:keys [project-imports]}]]
                        (reduce (fn [a d] (update a d (fnil conj []) m)) acc project-imports))
                      {}
                      modules)
        queue (java.util.ArrayDeque.)]
    (doseq [[m deg] @in-deg :when (zero? (long deg))]
      (.addLast queue m))
    (loop [out (transient [])]
      (if (.isEmpty queue)
        (persistent! out)
        (let [m (.removeFirst queue)]
          (doseq [parent (get rdeps m)]
            (let [d (dec (long (get @in-deg parent)))]
              (swap! in-deg assoc parent d)
              (when (zero? d) (.addLast queue parent))))
          (recur (conj! out m)))))))

(defn compute-critical-paths
  "Compute longest weighted path `:cum`, `:hops`, `:pred`, and reverse dependency counts."
  [modules durations]
  (let [order (topo-order modules)
        weighted? (boolean (seq durations))
        weight-of (fn [m] (if weighted? (double (get durations m 0.0)) 1.0))
        rdeps (reduce (fn [acc [m {:keys [project-imports]}]]
                        (reduce (fn [a d] (update a d (fnil conj []) m)) acc project-imports))
                      {}
                      modules)]
    (let [dp (reduce
               (fn [acc m]
                 (let [imps (:project-imports (get modules m))
                       w (double (weight-of m))]
                   (loop [xs imps, best-cum -1.0, best-hops 0, best-pred nil]
                     (if-let [d (first xs)]
                       (let [{:keys [cum hops]} (get acc d {:cum 0.0 :hops 0})
                             c (double cum)]
                         (if (or (> c best-cum)
                                 (and (== c best-cum) (> (long hops) (long best-hops))))
                           (recur (next xs) c (long hops) d)
                           (recur (next xs) best-cum best-hops best-pred)))
                       (let [base-cum (if (neg? best-cum) 0.0 best-cum)]
                         (assoc acc m {:cum (+ base-cum w)
                                       :self w
                                       :hops (inc (long best-hops))
                                       :pred best-pred}))))))
               {}
               order)]
      {:order order
       :weighted? weighted?
       :dp dp
       :rdeps rdeps})))

(defn chain-of
  "Return the ordered critical path from root to `tip`."
  [dp tip]
  (loop [cur tip, out ()]
    (if (nil? cur)
      (vec out)
      (recur (:pred (get dp cur)) (conj out cur)))))

(defn ancestors-of
  "Return the transitive set of strict project ancestors of `mod-name` (cached in `memo`)."
  [modules memo mod-name]
  (if-let [cached (get @memo mod-name)]
    cached
    (let [imps (:project-imports (get modules mod-name))
          res (reduce (fn [acc d]
                        (into (conj acc d) (ancestors-of modules memo d)))
                      #{}
                      imps)]
      (swap! memo assoc mod-name res)
      res)))

(defn top-critical-tips
  "Select top `n` distinct subtree tips by cumulative critical-path cost."
  [{:keys [dp]} scope-prefixes n]
  (let [candidates (->> (keys dp)
                        (filter #(matches-scope? scope-prefixes %))
                        (sort-by (fn [m] [(- (double (:cum (get dp m))))
                                          (- (long (:hops (get dp m))))
                                          m])))]
    (loop [xs candidates, seen #{}, out []]
      (if (or (empty? xs) (>= (count out) (long n)))
        out
        (let [m (first xs)
              k (subtree-key m)]
          (if (contains? seen k)
            (recur (next xs) seen out)
            (let [{:keys [cum hops self]} (get dp m)
                  chain (chain-of dp m)
                  by-ns (reduce (fn [acc cm]
                                  (let [parts (str/split ^String cm #"\.")
                                        ns-key (str/join "." (take 4 parts))
                                        w (double (:self (get dp cm 0.0)))]
                                    (-> acc
                                        (update-in [ns-key :count] (fnil inc 0))
                                        (update-in [ns-key :weight] (fnil + 0.0) w))))
                                {}
                                chain)
                  top-ns (->> by-ns
                              (sort-by (fn [[_ {:keys [weight]}]] (- (double weight))))
                              (take 6)
                              (mapv (fn [[ns-k {:keys [count weight]}]]
                                      {:namespace ns-k :modules count :weight weight})))]
              (recur (next xs)
                     (conj seen k)
                     (conj out {:module m :cum cum :self self :hops hops :chain chain :top-namespaces top-ns})))))))))

(defn audit-staircases
  "Find (1) pure relay imports (0 direct refs to `D`, using only ancestors of `D`) and
   (2) thin-coupling critical edges (<= `thin-refs` direct refs to a heavy `D`)."
  [modules ileans {:keys [dp weighted?]} {:keys [scope-prefixes thin-refs min-seconds top]}]
  (let [anc-memo (atom {})
        thin-limit (long (or thin-refs 3))
        min-save (double (if weighted? (or min-seconds 1.0) 1.0))
        all-findings
        (for [[m {:keys [project-imports public-imports]}] modules
              :when (matches-scope? scope-prefixes m)
              :let [m-ilean (get ileans m)]
              :when (and m-ilean (not (:facade? m-ilean)))
              :let [refs-by-owner (:refs-by-owner m-ilean)
                    m-pred (:pred (get dp m))]
              d project-imports
              :let [d-ilean (get ileans d)
                    d-info (get modules d)]
              :when (and d-ilean (not (:facade? d-ilean)) (seq (:project-imports d-info)))
              :let [direct-refs (get refs-by-owner d #{})
                    d-cum (double (:cum (get dp d)))
                    d-self (double (:self (get dp d)))
                    critical? (= d m-pred)
                    pub? (contains? public-imports d)]
              :let [finding
                    (cond
                      ;; Case A: pure relay — M references 0 symbols owned by D, while
                      ;; referencing symbols from strict ancestors of D not directly imported by M.
                      (empty? direct-refs)
                      (let [direct-set (set project-imports)
                            d-anc (ancestors-of modules anc-memo d)
                            used-anc (->> (keys refs-by-owner)
                                          (filter d-anc)
                                          sort
                                          vec)
                            repoint-to (filterv #(not (contains? direct-set %)) used-anc)]
                        (when (seq repoint-to)
                          (let [other-max (reduce max 0.0 (map #(double (:cum (get dp % 0.0)))
                                                               (remove #{d} project-imports)))
                                anc-max (reduce max 0.0 (map #(double (:cum (get dp % 0.0))) used-anc))
                                new-base (max other-max anc-max)
                                saved (max 0.0 (- d-cum new-base))
                                self-saved (max 0.0 (- d-cum anc-max))]
                            (when (or (>= self-saved min-save) critical?)
                              {:kind :relay
                               :module m
                               :import d
                               :public-import pub?
                               :critical-edge critical?
                               :import-cum d-cum
                               :import-self d-self
                               :saved-on-critical saved
                               :edge-depth-saved self-saved
                               :repoint-to repoint-to
                               :used-ancestors used-anc
                               :module-cum (double (:cum (get dp m)))}))))

                      ;; Case B: thin coupling on a critical or heavy edge
                      (and (<= (count direct-refs) thin-limit)
                           (or critical? (>= d-self (if weighted? 5.0 1.0)))
                           (>= (long (:total-decls d-ilean)) (+ 3 thin-limit)))
                      {:kind :thin-coupling
                       :module m
                       :import d
                       :public-import pub?
                       :critical-edge critical?
                       :import-cum d-cum
                       :import-self d-self
                       :referenced-decls (vec (sort direct-refs))
                       :import-total-decls (:total-decls d-ilean)
                       :import-public-decls (:public-decls d-ilean)
                       :module-cum (double (:cum (get dp m)))})]
              :when finding]
          finding)
        relays (->> all-findings
                    (filter #(= :relay (:kind %)))
                    (sort-by (fn [x] [(if (:critical-edge x) 0 1)
                                      (- (double (:saved-on-critical x)))
                                      (- (double (:edge-depth-saved x)))
                                      (- (double (:module-cum x)))
                                      (:module x)
                                      (:import x)]))
                    (take top)
                    vec)
        thin (->> all-findings
                  (filter #(= :thin-coupling (:kind %)))
                  (sort-by (fn [x] [(if (:critical-edge x) 0 1)
                                    (- (double (:import-self x)))
                                    (- (double (:module-cum x)))
                                    (count (:referenced-decls x))
                                    (:module x)
                                    (:import x)]))
                  (take top)
                  vec)]
    {:relay-count (count (filter #(= :relay (:kind %)) all-findings))
     :thin-coupling-count (count (filter #(= :thin-coupling (:kind %)) all-findings))
     :relays relays
     :thin-couplings thin}))

(defn- expected-consumer-edge?
  "Return true for expected test/publication/same-subject example edges rather than library domain bridges."
  [^String mod-name ^String m-dom ^String d-dom]
  (or (str/starts-with? mod-name "TestPurelib.")
      (str/starts-with? mod-name "formalisations.")
      (str/starts-with? mod-name "examples.")
      (and (str/starts-with? m-dom "Purelib.Examples.")
           (= d-dom (str "Purelib." (subs m-dom (count "Purelib.Examples.")))))))

(defn audit-cross-domain-bridges
  "Find library edges `M -> D` across distinct subject domains where `D` introduces heavy upstream wait."
  [modules ileans {:keys [dp weighted?]} {:keys [scope-prefixes top]}]
  (let [min-d-cum (if weighted? 30.0 15.0)
        findings
        (for [[m {:keys [project-imports public-imports]}] modules
              :when (matches-scope? scope-prefixes m)
              :let [m-dom (domain-of m)
                    m-ilean (get ileans m)
                    m-pred (:pred (get dp m))]
              :when (and (not (contains? foundational-domains m-dom))
                         (not (and m-ilean (:facade? m-ilean))))
              d project-imports
              :let [d-dom (domain-of d)
                    d-cum (double (:cum (get dp d)))]
              :when (and (not= m-dom d-dom)
                         (not (contains? foundational-domains d-dom))
                         (not (expected-consumer-edge? m m-dom d-dom))
                         (>= d-cum min-d-cum))
              :let [same-or-found-max
                    (reduce max 0.0
                            (for [other project-imports
                                  :let [od (domain-of other)]
                                  :when (or (= od m-dom) (contains? foundational-domains od))]
                              (double (:cum (get dp other 0.0)))))
                    added-wait (max 0.0 (- d-cum same-or-found-max))
                    refs (when m-ilean (vec (sort (get (:refs-by-owner m-ilean) d #{}))))]
              :when (pos? added-wait)]
          {:module m
           :module-domain m-dom
           :import d
           :import-domain d-dom
           :public-import (contains? public-imports d)
           :critical-edge (= d m-pred)
           :import-cum d-cum
           :added-wait added-wait
           :referenced-decls (or refs [])
           :module-cum (double (:cum (get dp m)))})]
    {:total (count findings)
     :bridges (->> findings
                   (sort-by (fn [x] [(if (:critical-edge x) 0 1)
                                     (- (double (:added-wait x)))
                                     (- (double (:import-cum x)))
                                     (:module x)
                                     (:import x)]))
                   (take top)
                   vec)}))

(defn audit-hub-splits
  "Find slow modules on heavy chains whose downstream importers only use a small slice of their declarations."
  [modules ileans {:keys [dp rdeps weighted?]} {:keys [scope-prefixes top min-seconds]}]
  (let [min-self (if weighted? (max 5.0 (double (or min-seconds 5.0))) 1.0)
        ;; Collect downstream modules referencing each owner module across the entire repo
        refs-to-owner (reduce
                        (fn [acc [m ilean]]
                          (reduce-kv (fn [a owner consts]
                                       (if (= owner m)
                                         a
                                         (-> a
                                             (update-in [owner :used-decls] (fnil set/union #{}) consts)
                                             (update-in [owner :ref-modules] (fnil conj #{}) m))))
                                     acc
                                     (:refs-by-owner ilean)))
                        {}
                        ileans)
        findings
        (for [[d info] modules
              :when (matches-scope? scope-prefixes d)
              :let [d-ilean (get ileans d)
                    {:keys [self cum]} (get dp d)
                    direct-deps (get rdeps d [])]
              :when (and d-ilean
                         (not (:facade? d-ilean))
                         (>= (double self) min-self)
                         (seq direct-deps)
                         (>= (long (:total-decls d-ilean)) 6))
              :let [{:keys [used-decls ref-modules]} (get refs-to-owner d)
                    used-cnt (count used-decls)
                    total-cnt (long (:total-decls d-ilean))
                    pub-cnt (long (:public-decls d-ilean))
                    priv-cnt (long (:private-decls d-ilean))
                    usage-ratio (if (pos? total-cnt) (/ (double used-cnt) (double total-cnt)) 1.0)]
              :when (<= usage-ratio 0.5)]
          {:module d
           :self (double self)
           :cum (double cum)
           :lines (:lines info)
           :direct-dependents (count direct-deps)
           :referencing-modules (count ref-modules)
           :used-decls used-cnt
           :public-decls pub-cnt
           :private-decls priv-cnt
           :total-decls total-cnt
           :usage-ratio usage-ratio
           :sample-used (vec (take 5 (sort used-decls)))})]
    {:total (count findings)
     :hubs (->> findings
                (sort-by (fn [x] [(- (* (double (:self x)) (Math/log (+ 2.0 (double (:direct-dependents x))))))
                                  (- (double (:self x)))
                                  (:module x)]))
                (take top)
                vec)}))

(defn audit-fat-hops
  "Find the slowest individual modules appearing on the top critical paths."
  [modules ileans {:keys [dp rdeps]} top-tips {:keys [top]}]
  (let [on-chains (into #{} (mapcat :chain) top-tips)
        findings
        (for [m on-chains
              :let [info (get modules m)
                    ilean (get ileans m)
                    {:keys [self cum]} (get dp m)]]
          {:module m
           :self (double self)
           :cum (double cum)
           :lines (:lines info)
           :direct-imports (count (:project-imports info))
           :public-imports (count (:project-public-imports info))
           :direct-dependents (count (get rdeps m []))
           :total-decls (if ilean (:total-decls ilean) nil)
           :private-decls (if ilean (:private-decls ilean) nil)})]
    (->> findings
         (sort-by (fn [x] [(- (double (:self x))) (- (double (:cum x))) (:module x)]))
         (take top)
         vec)))

(defn audit-public-imports
  "Find `public import D` edges in non-facade modules that have 0 usages in public declarations of `M`."
  [modules ileans {:keys [dp]} {:keys [scope-prefixes top]}]
  (let [findings
        (for [[m {:keys [project-public-imports]}] modules
              :when (matches-scope? scope-prefixes m)
              :let [m-ilean (get ileans m)]
              :when (and m-ilean (not (:facade? m-ilean)) (seq project-public-imports))
              d project-public-imports
              :let [d-ilean (get ileans d)]
              :when (and d-ilean (not (:facade? d-ilean)))
              :let [pub-refs (get (:public-refs-by-owner m-ilean) d #{})
                    all-refs (get (:refs-by-owner m-ilean) d #{})]
              :when (empty? pub-refs)]
          {:module m
           :import d
           :reason (if (seq all-refs) :private-only :zero-direct-refs)
           :private-ref-count (count all-refs)
           :import-cum (double (:cum (get dp d 0.0)))
           :module-cum (double (:cum (get dp m 0.0)))
           :critical-edge (= d (:pred (get dp m)))})]
    {:total (count findings)
     :private-only-count (count (filter #(= :private-only (:reason %)) findings))
     :zero-direct-count (count (filter #(= :zero-direct-refs (:reason %)) findings))
     :candidates (->> findings
                      (sort-by (fn [x] [(if (:critical-edge x) 0 1)
                                        (if (= :private-only (:reason x)) 0 1)
                                        (- (double (:import-cum x)))
                                        (- (double (:module-cum x)))
                                        (:module x)
                                        (:import x)]))
                      (take top)
                      vec)}))

(defn analyze
  "Run the complete dependency-chain audit and return a structured report map."
  [{:keys [root log build-dir scope-prefixes top thin-refs min-seconds] :as options}]
  (let [root (or root ".")
        build-dir (or build-dir (str (.resolve (b/path root) ".lake/build/lib/lean")))
        top (long (or top 15))
        modules (discover-modules root)
        durations (cond
                    log (read-log-timings log modules)
                    :else (read-receipt-timings root modules))
        weight-source (cond
                        (and log (seq durations)) (str "build-log:" log)
                        (seq durations) "module-times-receipts"
                        :else "hop-count")
        ileans (read-ilean-info build-dir modules)
        graph (compute-critical-paths modules durations)
        tips (top-critical-tips graph scope-prefixes top)
        opts (assoc options :top top :scope-prefixes scope-prefixes)]
    {:module-count (count modules)
     :timed-modules (count durations)
     :ilean-modules (count ileans)
     :weight-source weight-source
     :weighted? (:weighted? graph)
     :critical-paths tips
     :staircases (audit-staircases modules ileans graph opts)
     :cross-domain (audit-cross-domain-bridges modules ileans graph opts)
     :hubs (audit-hub-splits modules ileans graph opts)
     :fat-hops (audit-fat-hops modules ileans graph tips opts)
     :public-imports (audit-public-imports modules ileans graph opts)}))

(defn- fmt-weight [weighted? v]
  (if weighted?
    (format "%.1fs" (double v))
    (format "%.0fh" (double v))))

(defn format-report
  "Render a concise, human-readable text report from `analyze` output."
  [report sections]
  (let [sb (StringBuilder.)
        w? (:weighted? report)
        unit (if w? "s" " hops")
        show? (fn [k] (or (empty? sections) (contains? sections k)))
        add! (fn [^String s] (.append sb s) (.append sb "\n"))]
    (add! (format "Dependency-chain audit: %d modules (%d timed via %s, %d .ilean analyzed)"
                  (long (:module-count report))
                  (long (:timed-modules report))
                  ^String (:weight-source report)
                  (long (:ilean-modules report))))
    (when (and (zero? (long (:ilean-modules report)))
               (some show? [:staircases :hubs :public-imports]))
      (add! "  (note: no .ilean files found; build first for staircase, hub-split, and public-import audits)"))
    (when (show? :critical-paths)
      (add! "")
      (add! "=== 1. TOP CRITICAL PATHS (distinct subtrees) ===")
      (doseq [{:keys [module cum hops top-namespaces]} (:critical-paths report)]
        (add! (format "  %7s  hops=%3d  %s" (fmt-weight w? cum) (long hops) ^String module))
        (when (seq top-namespaces)
          (let [summary (str/join ", "
                          (map (fn [{:keys [namespace modules weight]}]
                                 (format "%s (%d, %s)" ^String namespace (long modules) (fmt-weight w? weight)))
                               (take 4 top-namespaces)))]
            (add! (str "           top segments: " summary))))))
    (when (show? :staircases)
      (let [{:keys [relay-count thin-coupling-count relays thin-couplings]} (:staircases report)]
        (add! "")
        (add! (format "=== 2. STAIRCASE & RELAY IMPORTS (total: %d relays, %d thin-coupling edges) ==="
                      (long relay-count) (long thin-coupling-count)))
        (if (empty? relays)
          (add! "  (no zero-ref relay imports found)")
          (do
            (add! "  -- Pure relay imports (0 direct refs to imported module; candidates to repoint to ancestors) --")
            (doseq [{:keys [module import public-import critical-edge saved-on-critical edge-depth-saved repoint-to]} relays]
              (add! (format "  %s save=%6s (edge=%6s)  %s -> %s%s"
                            (if critical-edge "[CRIT]" "      ")
                            (fmt-weight w? saved-on-critical)
                            (fmt-weight w? edge-depth-saved)
                            ^String module
                            (if public-import "public " "")
                            ^String import))
              (when (seq repoint-to)
                (add! (str "         repoint to (" (count repoint-to) "): "
                           (str/join ", " (take 5 repoint-to))
                           (when (> (count repoint-to) 5) " ...")))))))
        (when (seq thin-couplings)
          (add! "  -- Thin-coupling staircase edges (few direct refs to a heavy module; extract shared defs) --")
          (doseq [{:keys [module import public-import critical-edge import-self referenced-decls import-total-decls]} thin-couplings]
            (add! (format "  %s self=%6s  refs=%d/%d  %s -> %s%s"
                          (if critical-edge "[CRIT]" "      ")
                          (fmt-weight w? import-self)
                          (count referenced-decls)
                          (long import-total-decls)
                          ^String module
                          (if public-import "public " "")
                          ^String import))
            (add! (str "         refs: " (str/join ", " referenced-decls)))))))
    (when (show? :cross-domain)
      (let [{:keys [total bridges]} (:cross-domain report)]
        (add! "")
        (add! (format "=== 3. CROSS-DOMAIN CHOKE BRIDGES (total: %d) ===" (long total)))
        (if (empty? bridges)
          (add! "  (none above threshold)")
          (doseq [{:keys [module import import-domain added-wait import-cum critical-edge public-import referenced-decls]} bridges]
            (add! (format "  %s +%6s (cum=%6s)  %s -> %s%s [%s] (%d direct refs)"
                          (if critical-edge "[CRIT]" "      ")
                          (fmt-weight w? added-wait)
                          (fmt-weight w? import-cum)
                          ^String module
                          (if public-import "public " "")
                          ^String import
                          ^String import-domain
                          (count referenced-decls)))
            (when (seq referenced-decls)
              (add! (str "         refs: " (str/join ", " (take 5 referenced-decls))
                         (when (> (count referenced-decls) 5) " ..."))))))))
    (when (show? :hubs)
      (let [{:keys [total hubs]} (:hubs report)]
        (add! "")
        (add! (format "=== 4. HEAVY HUBS TO SPLIT DEFS FROM PROOFS (total: %d) ===" (long total)))
        (if (empty? hubs)
          (add! "  (none above threshold)")
          (doseq [{:keys [module self lines direct-dependents used-decls total-decls private-decls sample-used]} hubs]
            (add! (format "  %6s  %4dL  deps=%3d  used=%d/%d (%d priv)  %s"
                          (fmt-weight w? self) (long lines) (long direct-dependents)
                          (long used-decls) (long total-decls) (long private-decls) ^String module))
            (when (seq sample-used)
              (add! (str "         downstream uses: " (str/join ", " sample-used))))))))
    (when (show? :fat-hops)
      (add! "")
      (add! (format "=== 5. SLOWEST SINGLE HOPS ON CRITICAL PATHS (unit: %s) ===" unit))
      (doseq [{:keys [module self lines direct-imports public-imports direct-dependents total-decls]} (:fat-hops report)]
        (add! (format "  %6s  %4dL  imps=%3d (pub=%2d)  deps=%3d  decls=%3s  %s"
                      (fmt-weight w? self) (long lines) (long direct-imports) (long public-imports)
                      (long direct-dependents) (if total-decls (str total-decls) "?") ^String module))))
    (when (show? :public-imports)
      (let [{:keys [total private-only-count zero-direct-count candidates]} (:public-imports report)]
        (add! "")
        (add! (format "=== 6. PUBLIC-IMPORT NARROWING CANDIDATES (total: %d; %d private-only, %d zero-direct-refs) ==="
                      (long total) (long private-only-count) (long zero-direct-count)))
        (if (empty? candidates)
          (add! "  (none found)")
          (doseq [{:keys [module import reason private-ref-count import-cum critical-edge]} candidates]
            (add! (format "  %s %-16s cum=%6s  %s -> public %s%s"
                          (if critical-edge "[CRIT]" "      ")
                          (name reason)
                          (fmt-weight w? import-cum)
                          ^String module
                          ^String import
                          (if (pos? (long private-ref-count))
                            (format " (%d priv refs)" (long private-ref-count))
                            "")))))))
    (add! "")
    (add! "Note: .ilean references capture elaborated symbol references; verify any import narrowing with `scripts/run-lake.sh build <modules>` to preserve typeclass instances, simp lemmas, and public re-export contracts.")
    (str sb)))

(def ^:private valid-sections
  {"critical-paths" :critical-paths
   "staircases" :staircases
   "cross-domain" :cross-domain
   "hubs" :hubs
   "fat-hops" :fat-hops
   "public-imports" :public-imports})

(defn- usage []
  (str/join "\n"
    ["Usage: scripts/audit-chains.sh [OPTIONS] [MODULE_PREFIX ...]"
     ""
     "Audit serialized dependency chains, staircase imports, cross-domain bridges,"
     "heavy hub modules, fat critical-path hops, and over-exported public imports."
     ""
     "Options:"
     "  --root DIR          Repository root (default: current directory)"
     "  --log PATH          Lake build log with `Built Mod (Xs)` timings"
     "  --build-dir DIR     Directory containing `.ilean` files (default: <root>/.lake/build/lib/lean)"
     "  --scope PREFIX      Restrict findings to module prefix (repeatable; or pass positional args)"
     "  --only SECTION      Limit output to section(s): critical-paths, staircases, cross-domain,"
     "                      hubs, fat-hops, public-imports (repeatable)"
     "  --top N             Max items per section (default: 15)"
     "  --thin-refs N       Max direct refs for thin-coupling staircase edges (default: 3)"
     "  --min-seconds S     Minimum weight threshold for relay/hub reporting (default: 1.0)"
     "  --json              Emit structured JSON report"
     "  --help              Show this help"]))

(defn parse-args [args]
  (loop [xs (seq args)
         opts {:root "." :top 15 :thin-refs 3 :min-seconds 1.0 :scope-prefixes [] :sections #{} :json? false :help? false}]
    (if-not xs
      opts
      (let [^String a (first xs)]
        (cond
          (or (= a "-h") (= a "--help")) (assoc opts :help? true)
          (= a "--json") (recur (next xs) (assoc opts :json? true))
          (= a "--root") (recur (nnext xs) (assoc opts :root (second xs)))
          (= a "--log") (recur (nnext xs) (assoc opts :log (second xs)))
          (= a "--build-dir") (recur (nnext xs) (assoc opts :build-dir (second xs)))
          (= a "--scope") (recur (nnext xs) (update opts :scope-prefixes conj (second xs)))
          (= a "--top") (recur (nnext xs) (assoc opts :top (Long/parseLong ^String (second xs))))
          (= a "--thin-refs") (recur (nnext xs) (assoc opts :thin-refs (Long/parseLong ^String (second xs))))
          (= a "--min-seconds") (recur (nnext xs) (assoc opts :min-seconds (Double/parseDouble ^String (second xs))))
          (= a "--only") (let [sec (get valid-sections (second xs))]
                           (when-not sec
                             (throw (ex-info (str "unknown --only section: " (second xs)) {})))
                           (recur (nnext xs) (update opts :sections conj sec)))
          (str/starts-with? a "-") (throw (ex-info (str "unknown option: " a) {}))
          :else (recur (next xs) (update opts :scope-prefixes conj a)))))))

(defn -main [& args]
  (let [opts (parse-args args)]
    (if (:help? opts)
      (println (usage))
      (let [report (analyze opts)]
        (if (:json? opts)
          (println (cjson/write-str report))
          (print (format-report report (:sections opts))))
        (flush)))))
