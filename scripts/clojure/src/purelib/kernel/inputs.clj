(ns purelib.kernel.inputs
  "Complete invocation byte bindings for native-kernel tooling."
  (:require [clojure.data.json :as json] [clojure.java.io :as io] [clojure.string :as string]
            [purelib.artifacts.bytes :as b] [purelib.jvm :as jvm]
            [purelib.artifacts.imports] [purelib.artifacts.typed] [purelib.file-input :as file])
  (:import [java.nio.file Files Path Paths StandardCopyOption CopyOption]
           [java.nio.file.attribute FileTime]
           [java.util.concurrent Callable ExecutionException Executors Future TimeUnit]))

(set! *warn-on-reflection* true)

(defn bindings [] (atom {:rows {} :order [] :signatures {}}))
(def signature file/signature)
(defn encoded-signature
  "Encode the original path and nanosecond file incarnation without losing timestamp precision."
  [sig]
  (when sig
    (let [[target [dev inode bytes ^FileTime modified ^FileTime changed]] sig]
      [target dev inode bytes (.to modified TimeUnit/NANOSECONDS) (.to changed TimeUnit/NANOSECONDS)])))
(declare parallel-mapv!)
(defn observations
  "Serialize previously bound hashes only after checking their original physical observations."
  [binding rows]
  (let [signatures (:signatures @binding)]
    (parallel-mapv!
      (fn [row]
        (let [path (:path row) expected (get signatures path)]
          (b/require! (= expected (signature (b/path path))) (str "prepared input changed: " path))
          {:row row :signature (encoded-signature expected)}))
      rows)))
(defn- merge-retained [state row observed]
  (let [key (:path row)
        rows (:rows state)]
    (if-some [old (get rows key)]
      (do (b/require! (and (= (:sha256 old) (:sha256 row)) (= observed (get-in state [:signatures key])))
                      (str "changed consumed input: " key))
          (let [existing (:roles old)
                incoming (:roles row)]
            (if (every? #(some #{%} existing) incoming)
              state
              (assoc-in state [:rows key :roles] (vec (sort (distinct (into existing incoming))))))))
      (-> state (assoc-in [:rows key] row) (assoc-in [:signatures key] observed) (update :order conj key)))))
(defn retain! [binding row observed]
  (let [key (:path row)
        state @binding
        old (get-in state [:rows key])]
    (if (and old (= (:sha256 old) (:sha256 row)) (= observed (get-in state [:signatures key]))
             (every? #(some #{%} (:roles old)) (:roles row)))
      row
      (do (swap! binding merge-retained row observed)
          row))))
(defn retain-many!
  "Atomically retain a batch of `[row observed]` pairs in one binding update."
  [binding entries]
  (when (seq entries)
    (swap! binding (fn [state] (reduce (fn [acc [row observed]] (merge-retained acc row observed)) state entries))))
  nil)
(defn add! [binding filename role]
  (let [path (b/path filename) key (str path) before (signature path)
        sha (when before (b/file-sha path)) after (signature path)
        row {:path key :sha256 sha :bytes (when after (nth (second after) 2)) :roles [role]}]
    (b/require! (= before after) (str "changed while binding: " key))
    (retain! binding row before)))
(declare verify-signatures!)
(defn observe!
  "Reuse a bound canonical hash while retaining every consumed path and its original incarnation."
  [binding path role required?]
  (let [path (.normalize (b/path path)) key (str path)
        {:keys [rows signatures]} @binding
        row (if-some [existing (get rows key)]
              (let [expected (get signatures key)]
                (b/require! (= (signature path) expected) (str "changed invocation input: " key))
                (retain! binding (assoc existing :roles [role]) expected))
              (let [before (signature path) target (first before)]
                (if (and target (not= key target))
                  (let [row (observe! binding target role required?)]
                    (b/require! (and (= before (get-in @binding [:signatures target])) (= before (signature path)))
                                (str "changed input route while binding: " path))
                    (retain! binding (assoc row :path key :roles [role]) before))
                  (add! binding path role))))]
    (when required? (b/require! (:sha256 row) (str "missing " role ": " path))) row))
(defn adopt-region!
  "Retain a streamed compiled-part hash only with its unchanged observed file incarnation."
  [binding ^purelib.artifacts.bytes.Region region role]
  (b/verify! region)
  (let [observed (signature (.-path region))]
    (b/require! (= (.-identity region) (second observed)) (str "decoded region changed before binding: " (.-path region)))
    (retain! binding {:path (str (.-path region)) :sha256 (.-sha region) :bytes (.-size region) :roles [role]} observed)))
(defn rows [binding]
  (let [{:keys [rows order]} @binding] (mapv rows order)))
(defn- parallel-mapv!
  "Map f across items using bounded chunked workers that terminate cleanly before returning."
  [f items]
  (let [items (vec items)
        n (count items)
        threads (int (min 32 (max 1 (.availableProcessors (Runtime/getRuntime))) n))]
    (if (or (<= threads 1) (< n 512))
      (mapv f items)
      (let [chunk-size (long (max 1 (quot (+ n threads -1) threads)))
            chunks (mapv #(subvec items % (min n (+ % chunk-size))) (range 0 n chunk-size))
            pool (Executors/newFixedThreadPool (count chunks))]
        (try
          (let [futures (mapv #(.submit pool ^Callable (fn [] (mapv f %))) chunks)]
            (into [] (mapcat (fn [^Future fut]
                               (try (.get fut)
                                    (catch ExecutionException e (throw (or (.getCause e) e))))))
                  futures))
          (finally
            (.shutdownNow pool)
            (.awaitTermination pool 30 TimeUnit/SECONDS)))))))

(defn adopt-observations!
  "Reuse previously observed bytes only with their unchanged original file incarnations."
  [binding observations]
  (let [verified (parallel-mapv!
                   (fn [{:strs [row] expected "signature"}]
                     (let [{:strs [path sha256 bytes roles]} row
                           current (signature (b/path path))]
                       (b/require! (= expected (encoded-signature current)) (str "shared input changed: " path))
                       [{:path path :sha256 sha256 :bytes bytes :roles roles} current]))
                   observations)]
    (swap! binding
      (fn [state]
        (reduce (fn [{:keys [rows] :as acc} [row observed]]
                  (let [key (:path row)]
                    (if-some [old (get rows key)]
                      (do (b/require! (and (= (:sha256 old) (:sha256 row)) (= observed (get-in acc [:signatures key])))
                                      (str "changed consumed input: " key))
                          (assoc-in acc [:rows key :roles] (vec (sort (distinct (into (:roles old) (:roles row)))))))
                      (-> acc (assoc-in [:rows key] row) (assoc-in [:signatures key] observed) (update :order conj key)))))
                state verified)))
    nil))
(defn interpreter-path [filename]
  (let [path (b/path filename) text (str (.getFileName path)) dot (.lastIndexOf text ".")]
    (.resolveSibling path (str (if (pos? dot) (subs text 0 dot) text) ".ir"))))
(defn- verify-directories! [binding]
  (run! (fn [[path {:keys [observed kind]}]]
          (b/require! (= observed (signature (b/path path)))
                      (str "changed " kind " inventory: " path)))
        (:directory-observations @binding)))
(defn verify! [binding]
  (verify-directories! binding)
  (run! (fn [{:keys [path sha256]}]
          (let [path (b/path path) before (signature path) actual (when before (b/file-sha path))]
            (b/require! (and (= sha256 actual) (= before (signature path))
                             (= before (get-in @binding [:signatures (str path)])))
                        (str "changed invocation input: " path))))
        (rows binding))
  (verify-directories! binding))
(defn verify-signatures!
  "Reuse an existing hash observation while the retained path and incarnation remain unchanged."
  ([binding] (verify-directories! binding) (verify-signatures! binding (:order @binding)))
  ([binding paths]
   (let [{:keys [rows signatures]} @binding]
     (parallel-mapv!
       (fn [path]
         (let [key (str path)]
           (b/require! (and (contains? rows key)
                            (= (signature (b/path path)) (get signatures key)))
                       (str "changed invocation input: " path))))
       paths)
     nil)))
(defn module! [binding ^purelib.artifacts.imports.Module module role]
  (doseq [^purelib.artifacts.bytes.Region region (.-regions ^purelib.artifacts.bytes.Parts (.-parts ^purelib.artifacts.typed.Decoder (.-decoder module)))]
    (adopt-region! binding region role))
  (let [body (interpreter-path (.-path module))]
    (add! binding body (str role "-ir"))
    (add! binding (str body ".sig") (str role "-ir-signature"))))

(defn write-json! [filename value]
  (let [path (b/path filename) parent (.getParent path)]
    (Files/createDirectories parent (make-array java.nio.file.attribute.FileAttribute 0))
    (let [temp (Files/createTempFile parent "pending-" ".json" (make-array java.nio.file.attribute.FileAttribute 0))]
      (try
        (spit (str temp) (str (json/write-str value) "\n") :encoding "UTF-8")
        (Files/move temp path (into-array CopyOption [StandardCopyOption/ATOMIC_MOVE StandardCopyOption/REPLACE_EXISTING]))
        (finally (Files/deleteIfExists temp))))))
(defn repository ^Path []
  (loop [path (.getParent (Paths/get (.toURI (io/resource "purelib/kernel/inputs.clj"))))]
    (b/require! path "cannot locate repository tooling")
    (if (Files/isRegularFile (.resolve path "scripts/clojure/deps.edn") b/no-links) path (recur (.getParent path)))))
(defn- directory-inventory [^Path directory ancestors kind include?]
  (let [before (signature directory) target (first before)]
    (b/require! (and target (Files/isDirectory directory b/no-links) (not (ancestors target)))
                (str "invalid " kind " directory: " directory))
    (let [children (with-open [stream (Files/list directory)] (vec (sort (iterator-seq (.iterator stream)))))
          inventory (reduce
                      (fn [inventory ^Path child]
                        (cond
                          (Files/isDirectory child b/no-links)
                          (merge-with into inventory (directory-inventory child (conj ancestors target) kind include?))
                          (include? child) (update inventory :files conj child)
                          :else inventory))
                      {:files [] :directories {(str directory) {:observed before :kind kind}}} children)]
      (b/require! (= before (signature directory)) (str "changed " kind " inventory: " directory))
      inventory)))
(defn observe-directory-tree!
  "Bind selected regular files and directory membership through the original routes.

  Directory incarnation checks reject additions, removals and symlink changes
  before final publication, including under a symlinked root."
  [binding directory kind role include?]
  (let [{:keys [files directories]} (directory-inventory (b/path directory) #{} kind include?)]
    (swap! binding
      (fn [state]
        (doseq [[path {:keys [observed]}] directories
                :let [old (get-in state [:directory-observations path :observed])]]
          (b/require! (or (nil? old) (= old observed)) (str "changed " kind " inventory: " path)))
        (update state :directory-observations merge directories)))
    (let [rows (mapv #(observe! binding % role true) files)]
      (verify-directories! binding)
      rows)))
(defn runtime-libraries!
  "Bind the installed JDK's complete native library and process-helper inventory.

  Lazy linker initialization must not change a phase identity. Directory watches
  reject additions, removals and route changes during this invocation."
  [binding directory]
  (observe-directory-tree! binding directory "host runtime" "host-runtime"
                           #(re-matches #"(?:.*\.so(?:\..*)?|jspawnhelper)" (str (.getFileName ^Path %))))
  nil)
(defn- observe-runtime! [binding]
  (b/require! (>= (.feature (Runtime/version)) 25) "kernel tooling requires JDK 25+")
  (let [root (repository) java (.toRealPath (b/path (str (System/getProperty "java.home") "/bin/java")) b/no-links)
        home (.getParent (.getParent java))]
    (doseq [path [java (.resolve home "release") (.resolve home "lib/modules")
                  (.resolve root "scripts/clojure/deps.edn")
                  (.resolve root "scripts/run-clojure.sh")]]
      (b/require! (Files/isRegularFile path b/no-links) (str "missing host runtime input: " path))
      (add! binding path "host-runtime"))
    (runtime-libraries! binding (.resolve home "lib"))
    (doseq [item (jvm/classpath-entries)
            :let [path (b/path item)]]
      (if (Files/isDirectory path b/no-links)
        (with-open [files (Files/walk path (make-array java.nio.file.FileVisitOption 0))]
          (doseq [file (sort (filter #(Files/isRegularFile % b/no-links) (iterator-seq (.iterator files))))]
            (add! binding file "host-reader-source")))
        (add! binding path "host-runtime")))
    (doseq [path (distinct (keep #(second (re-find #"\s(/[^\n]*\.so(?:\.[^\s]+)?)$" %)) (string/split-lines (b/read-text "/proc/self/maps"))))]
      ;; libjvm is also an explicit runtime input above. Reuse its exact
      ;; observation within this binding round, retaining its native-library role.
      (observe! binding path "host-native-library" false))
    {:java (str java) :version (System/getProperty "java.version") :classpath (System/getProperty "java.class.path")}))
(defn runtime!
  "Bind the host JDK runtime and classpath sources for this invocation."
  [binding]
  (observe-runtime! binding))
