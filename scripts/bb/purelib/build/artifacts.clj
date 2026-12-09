(ns purelib.build.artifacts
  "Inspect the pinned Lean compacted headers and bind exact proof parts."
  (:require [babashka.fs :as fs]
            [cheshire.core :as json]
            [clojure.string :as str]
            [clojure.walk :as walk]
            [purelib.artifacts.compact-header :as compact]
            [purelib.file-input :as file]
            [purelib.resources :as resources]
            [purelib.validation :as validation])
  (:import [java.io FileOutputStream RandomAccessFile]
           [java.nio ByteBuffer ByteOrder]
           [java.nio.charset StandardCharsets]
           [java.nio.file NoSuchFileException]
           [java.nio.file.attribute FileTime]
           [java.security MessageDigest]
           [java.util HexFormat]
           [java.util.concurrent Callable ConcurrentHashMap CountDownLatch Executors Future LinkedBlockingQueue TimeUnit]
           [java.util.concurrent.atomic AtomicInteger AtomicReference]))

(def require! validation/require!)

(defn- canonical [value]
  (cond
    (map? value)
    (let [m (reduce-kv (fn [acc k v]
                         (assoc acc (if (keyword? k) (name k) k) (canonical v)))
                       (sorted-map)
                       value)]
      m)
    (vector? value) (mapv canonical value)
    (set? value) (into #{} (map canonical) value)
    (sequential? value) (mapv canonical value)
    :else value))

(defn- hex [digest] (.formatHex (HexFormat/of) (.digest ^MessageDigest digest)))

(defn digest [value]
  (file/sha256-text (json/generate-string (canonical value))))

(defn write-receipt!
  "Publish one complete receipt after flushing its bytes and checking the retained inputs.
  Returns the SHA-256 digest of `data`."
  ([file data] (write-receipt! file data (constantly nil) true))
  ([file data validate!] (write-receipt! file data validate! true))
  ([file data validate! sync?]
   (require! (not (fs/directory? file)) (str "receipt path names a directory: " file))
   (let [parent (fs/parent file)]
     (when-not (fs/directory? parent)
       (fs/create-dirs parent))
     (let [sha (digest data)
           temporary (fs/create-temp-file {:dir parent :prefix "proof-check-"})]
       (try
         (with-open [out (FileOutputStream. (fs/file temporary))]
           (.write out (.getBytes (str (json/generate-string {:data data :sha256 sha}) "\n")
                                  StandardCharsets/UTF_8))
           (when sync?
             (.force (.getChannel out) true)))
         (validate!)
         (fs/move temporary file {:replace-existing true :atomic-move true})
         sha
         (finally (fs/delete-if-exists temporary)))))))

(defn read-receipt [file]
  (try
    (let [{:keys [data sha256]} (json/parse-string (slurp (fs/file file)) true)]
      (when (= sha256 (digest data)) data))
    (catch Exception _ nil)))

(defn observe [file]
  (try
    (let [path (fs/real-path file)
          attrs (fs/read-attributes path "unix:dev,ino,size,lastModifiedTime,ctime,mode,isRegularFile")
          stamp (mapv (fn [entry]
                        (if (instance? FileTime entry) (.to ^FileTime entry TimeUnit/NANOSECONDS) entry))
                      (map attrs [:dev :ino :size :lastModifiedTime :ctime :mode]))]
      (require! (:isRegularFile attrs) (str "expected a regular file at " file))
      [(str path) stamp])
    (catch NoSuchFileException _
      (require! (not (fs/sym-link? file)) (str "dangling artifact link at " file))
      nil)))

(defn fingerprint [file observation]
  (require! (and observation (= observation (observe file))) (str "changed before fingerprinting " file))
  (let [hasher (MessageDigest/getInstance "SHA-256")
        buffer (byte-array 65536)
        size (with-open [input (java.io.FileInputStream. (fs/file (first observation)))]
               (loop [total 0]
                 (let [count (.read input buffer)]
                   (if (pos? count)
                     (do (.update hasher buffer 0 count) (recur (+ total count)))
                     total))))]
    (require! (and (= size (get-in observation [1 2])) (= observation (observe file)))
              (str "changed while fingerprinting " file))
    (hex hasher)))

(defn- checked-component [text]
  (require! (and (seq text) (not (#{"." ".."} text))
                 (not (re-find #"[/\x00\r\n«»]" text))) (str "invalid module component " (pr-str text)))
  text)

(defn module-name [text]
  (loop [text text, parts []]
    (let [[_ part tail] (or (re-matches #"«([^»]+)»(?:\.(.*))?" text)
                            (re-matches #"([^.«»]+)(?:\.(.*))?" text))
          parts (conj parts (checked-component part))]
      (if (nil? tail) parts (recur tail parts)))))

(defn spelling [name]
  (str/join "." (map #(if (str/includes? % ".") (str "«" % "»") %) name)))

(defn- artifact-file [directory name]
  (apply fs/path directory (conj (pop name) (str (peek name) ".olean"))))

(defn- read-bytes [{:keys [^RandomAccessFile stream size]} offset count]
  (require! (and (<= 0 offset) (<= 0 count Integer/MAX_VALUE) (<= count (- size offset)))
            "compacted object extends beyond its module part")
  (let [data (byte-array count)]
    (.seek stream offset)
    (.readFully stream data)
    (doto (ByteBuffer/wrap data) (.order ByteOrder/LITTLE_ENDIAN))))

(defn- open-part [^RandomAccessFile input]
  (let [part {:stream input :size (.length input)}
        {:keys [base data-end] :as header} (compact/read! (:size part) #(read-bytes part %1 %2))]
    (require! (and (<= 0 base) (zero? (mod base 8))) "invalid compact artifact address")
    (assoc (merge part header) :size data-end :end (+ base (:size part)))))

(defn- locate [parts address parent]
  (require! (and (zero? (mod address 8)) (< address parent)) "invalid compacted object pointer")
  (or (some (fn [{:keys [base first-object data-end] :as part}]
              (let [offset (- address base)]
                (when (<= first-object offset (- data-end 8)) [part offset])))
            parts)
      (throw (ex-info "compacted pointer lies outside the module's parts" {}))))

(defn- ctor [parts address parent tag fields scalars]
  (let [[part offset] (locate parts address parent)
        field-end (+ 8 (* 8 fields))
        data (read-bytes part offset (+ field-end scalars))]
    (require! (and (= fields (.get data 6)) (= tag (.get data 7))) "unexpected compacted constructor")
    [(mapv #(.getLong data (int (+ 8 (* 8 %)))) (range fields))
     (mapv #(.get data (int (+ field-end %))) (range scalars))]))

(defn- name-at [parts address parent]
  (loop [address address, parent parent, name ()]
    (if (= 1 address)
      (do (require! (seq name) "anonymous module name") (vec name))
      (let [[[prefix string]] (ctor parts address parent 1 2 0)
            [part offset] (locate parts string address)
            bytes (read-bytes part offset 32)
            size (.getLong bytes 8)
            _ (require! (and (= 249 (bit-and 255 (.get bytes 7))) (pos? size))
                        "invalid compacted module name string")
            contents (read-bytes part (+ offset 32) size)
            _ (require! (zero? (.get contents (int (dec size)))) "unterminated compacted module name")
            text (file/utf8 (java.util.Arrays/copyOf (.array contents) (int (dec size))))]
        (recur prefix address (cons (checked-component text) name))))))

(defn- imports-at [parts address parent]
  (let [[part offset] (locate parts address parent)
        header (read-bytes part offset 24)
        count (.getLong header 8)]
    (require! (= 246 (bit-and 255 (.get header 7))) "invalid compacted import array")
    (let [data (read-bytes part (+ offset 24) (* count 8))]
      (mapv (fn [index]
              (let [import (.getLong data (int (* 8 index)))
                    [[name] flags] (ctor parts import address 0 1 3)]
                (require! (every? #{0 1} flags) "invalid compacted import flags")
                [(name-at parts name import) flags]))
            (range count)))))

(defn- module-header [parts]
  (let [{:keys [root format]} (peek parts)
        [[imports] [flag]] (ctor parts root Long/MAX_VALUE 0 (compact/module-fields format) 1)]
    (require! (#{0 1} flag) "invalid compacted module-system flag")
    {:module-system (= 1 flag) :imports (imports-at parts imports root)}))

(defn defines-top-level-main?
  "Return true when the compacted `.olean` exports a top-level `main` constant."
  [path]
  (when (and path (fs/regular-file? path))
    (try
      (with-open [input (RandomAccessFile. (str path) "r")]
        (let [part (open-part input)
              parts [part]
              {:keys [root format]} part
              [fields] (ctor parts root Long/MAX_VALUE 0 (compact/module-fields format) 1)
              const-names (nth fields 1)
              [arr-part arr-off] (locate parts const-names root)
              header (read-bytes arr-part arr-off 24)]
          (when (= 246 (bit-and 255 (.get header 7)))
            (let [count (.getLong header 8)
                  data (read-bytes arr-part (+ arr-off 24) (* count 8))]
              (boolean
                (some (fn [index]
                        (let [addr (.getLong data (int (* 8 index)))]
                          (when (and (not= 1 addr) (zero? (mod addr 8)))
                            (let [[np no] (locate parts addr const-names)
                                  nb (read-bytes np no 24)]
                              (when (and (= 1 (.get nb 7)) (= 2 (.get nb 6)) (= 1 (.getLong nb 8)))
                                (let [[sp so] (locate parts (.getLong nb 16) addr)
                                      sh (read-bytes sp so 32)]
                                  (when (and (= 249 (bit-and 255 (.get sh 7))) (= 5 (.getLong sh 8)))
                                    (let [sb (read-bytes sp (+ so 32) 5)]
                                      (= "main" (file/utf8 (java.util.Arrays/copyOf (.array sb) 4)))))))))))
                      (range count)))))))
      (catch Exception _ false))))

(defn- read-headers [observed]
  (letfn [(read-tail [parts headers observed]
            (if-let [[path] (first observed)]
              (with-open [input (RandomAccessFile. path "r")]
                (let [part (open-part input)]
                  (require! (or (empty? parts)
                                (and (= (:format (peek parts)) (:format part))
                                     (<= (:end (peek parts)) (:base part))))
                            "overlapping or mixed compacted module parts")
                  (let [parts (conj parts part)]
                    (read-tail parts (conj headers (module-header parts)) (next observed)))))
              headers))]
    (read-tail [] [] observed)))

(defn- resolve-owner [dirs prefix]
  (let [hits (filterv #(or (fs/directory? (fs/path % prefix)) (fs/exists? (artifact-file % [prefix]))) dirs)]
    (require! (= 1 (count hits)) (str "expected one search directory for " prefix ", got " hits))
    (first hits)))

(defn- observe-module! [cache owner name]
  (let [label (spelling name) base (artifact-file owner name)
        files (mapv #(str base %) ["" ".server" ".private"])
        observed (mapv observe files)
        _ (require! (and (first observed) (= (nil? (second observed)) (nil? (peek observed))))
                    (str label ": missing compiled module or additional parts"))
        input {:schema "purelib-modular-artifact-v2" :parts observed}
        receipt (fs/path cache "artifacts" (str (digest input) ".json"))
        previous (read-receipt receipt)
        {:keys [header hashes]}
        (if (= input (:input previous))
          previous
          (let [headers (try (read-headers observed)
                            (catch Exception e (throw (ex-info (str label ": " (.getMessage e)) {} e))))
                header (first headers)
                _ (require! (every? #{header} headers) (str label ": imports disagree across module parts"))
                _ (require! (= (:module-system header) (= 3 (count headers)))
                            (str label ": artifact parts disagree with module-system flag"))
                hashes (mapv #(when %2 (fingerprint %1 %2)) files observed)
                current {:input input :header header :hashes hashes}]
            (write-receipt! receipt current)
            current))]
    {:name name :directories #{owner} :observations (mapv vector files observed)
     :parts (mapv (fn [file observation hash] [file (first observation) hash]) files observed hashes)
     :imports (:imports header)}))

(defn- parallel-observe! [cache dirs roots workers]
  (let [owners (ConcurrentHashMap.)
        owner-lock (Object.)
        resolve! (fn [prefix]
                   (or (.get owners prefix)
                       (locking owner-lock
                         (or (.get owners prefix)
                             (let [dir (resolve-owner dirs prefix)]
                               (.put owners prefix dir)
                               dir)))))
        observed (ConcurrentHashMap.)
        seen (ConcurrentHashMap.)
        queue (LinkedBlockingQueue.)
        in-flight (AtomicInteger. 0)
        failure (AtomicReference. nil)
        done (CountDownLatch. 1)
        enqueue! (fn [name]
                   (when (and (nil? (.get failure))
                              (nil? (.putIfAbsent seen name Boolean/TRUE)))
                     (.incrementAndGet in-flight)
                     (.offer queue name)))
        pool (Executors/newFixedThreadPool workers)
        worker-fn (fn []
                    (try
                      (loop []
                        (when (and (nil? (.get failure)) (pos? (.getCount done)))
                          (if-let [name (.poll queue 10 TimeUnit/MILLISECONDS)]
                            (when-not (= ::stop name)
                              (try
                                (let [owner (resolve! (first name))
                                      row (observe-module! cache owner name)]
                                  (.put observed name row)
                                  (doseq [[dep _] (:imports row)]
                                    (enqueue! dep)))
                                (catch Throwable error
                                  (.compareAndSet failure nil error)
                                  (.countDown done))
                                (finally
                                  (when (zero? (.decrementAndGet in-flight))
                                    (.countDown done))))
                              (recur))
                            (recur))))
                      (catch InterruptedException _
                        (.interrupt (Thread/currentThread)))))]
    (doseq [root roots] (enqueue! root))
    (try
      (let [futures (mapv (fn [_] (.submit pool ^Runnable worker-fn)) (range workers))]
        (.await done)
        (dotimes [_ workers] (.offer queue ::stop))
        (doseq [^Future f futures] (.get f)))
      (finally (.shutdownNow pool)))
    (when-let [error (.get failure)] (throw error))
    {:owners (into {} owners) :observed (into {} observed)}))

(defn- finalize-row [modules row]
  (let [name (:name row)
        imports (:imports row)
        hashes #(mapv (fn [[dep flags]] [dep flags (% (modules dep))]) imports)]
    (assoc row
           :directories (into (:directories row)
                              (mapcat (fn [[dep]] (:directories (modules dep))))
                              imports)
           :fingerprint (digest [name (:parts row) (hashes :fingerprint)])
           :incarnation (digest [name (:observations row) (hashes :incarnation)]))))

(defn- parallel-finalize [observed order workers]
  (let [depths (reduce (fn [acc name]
                         (let [imports (:imports (observed name))
                               depth (if (empty? imports)
                                       0
                                       (inc (reduce max 0 (map #(acc (first %)) imports))))]
                           (assoc acc name depth)))
                       {} order)
        by-depth (group-by depths order)
        max-depth (reduce max 0 (keys by-depth))
        pool (Executors/newFixedThreadPool workers)]
    (try
      (loop [d 0, modules {}]
        (if (> d max-depth)
          modules
          (let [level (get by-depth d [])
                updated (if (< (count level) 32)
                          (reduce (fn [acc name] (assoc acc name (finalize-row modules (observed name))))
                                  modules level)
                          (let [chunk-size (max 8 (quot (+ (count level) workers -1) workers))
                                tasks (mapv (fn [chunk]
                                              (.submit pool ^Callable
                                                       #(mapv (fn [name] [name (finalize-row modules (observed name))]) chunk)))
                                            (partition-all chunk-size level))]
                            (reduce (fn [acc ^Future f] (into acc (.get f))) modules tasks)))]
            (recur (inc d) updated))))
      (finally (.shutdownNow pool)))))

(defn graph!
  "Resolve the ordered import closure, caching hashes of unchanged artifact parts."
  [cache search-dirs roots]
  (let [dirs (vec (distinct (map #(str (if (fs/exists? %)
                                       (fs/real-path %)
                                       (fs/normalize (fs/absolutize %))))
                                search-dirs)))
        workers (int (max 1 (min 32 (resources/cpus))))]
    (require! (and (seq roots) (apply distinct? roots)) "expected unique nonempty root modules")
    (require! (and (seq dirs) (every? #(not (str/includes? % ":")) dirs)) "invalid search directories")
    (if (> workers 1)
      (let [{:keys [owners observed]} (parallel-observe! cache dirs roots workers)
            order (loop [pending (mapv #(vector :enter %) (reverse roots)), active #{}, done #{}, order []]
                    (if-let [[phase name] (peek pending)]
                      (let [pending (pop pending)]
                        (if (= phase :enter)
                          (if (done name)
                            (recur pending active done order)
                            (do (require! (not (active name)) (str "compiled import cycle at " (spelling name)))
                                (let [row (observed name)
                                      next (into (conj pending [:leave name])
                                                 (map #(vector :enter (first %)) (reverse (:imports row))))]
                                  (recur next (conj active name) done order))))
                          (recur pending (disj active name) (conj done name) (conj order name))))
                      order))
            modules (parallel-finalize observed order workers)]
        {:search-dirs dirs :roots roots :owners owners :modules modules :order order})
      (loop [pending (mapv #(vector :enter %) (reverse roots)), owners {}, active #{}, modules {}, order []]
        (if-let [[phase name] (peek pending)]
          (let [pending (pop pending)]
            (if (= phase :enter)
              (if (modules name)
                (recur pending owners active modules order)
                (let [_ (require! (not (active name)) (str "compiled import cycle at " (spelling name)))
                      prefix (first name)
                      owner (or (owners prefix) (resolve-owner dirs prefix))
                      row (observe-module! cache owner name)
                      next (into (conj pending [:leave row])
                                 (map #(vector :enter (first %)) (reverse (:imports row))))]
                  (recur next (assoc owners prefix owner) (conj active name) modules order)))
              (let [row (finalize-row modules name)]
                (recur pending owners (disj active (:name row)) (assoc modules (:name row) row) (conj order (:name row))))))
          {:search-dirs dirs :roots roots :owners owners :modules modules :order order})))))

(defn verify!
  "Fail if a package route or any file incarnation changed during the check."
  [{:keys [search-dirs owners modules]}]
  (doseq [[prefix directory] owners]
    (require! (= directory (resolve-owner search-dirs prefix)) (str "search route changed for " prefix)))
  (let [rows (vec (vals modules))
        workers (int (max 1 (min 16 (resources/cpus))))]
    (if (and (> workers 1) (>= (count rows) 64))
      (let [pool (Executors/newFixedThreadPool workers)
            chunk-size (max 16 (quot (+ (count rows) workers -1) workers))]
        (try
          (let [tasks (mapv (fn [chunk]
                              (.submit pool ^Callable
                                       (fn []
                                         (doseq [row chunk, [file observed] (:observations row)]
                                           (require! (= observed (observe file))
                                                     (str "artifact changed during modular checking: " file))))))
                            (partition-all chunk-size rows))]
            (doseq [^Future f tasks] (.get f)))
          (finally (.shutdownNow pool))))
      (doseq [row rows, [file observed] (:observations row)]
        (require! (= observed (observe file)) (str "artifact changed during modular checking: " file))))))
