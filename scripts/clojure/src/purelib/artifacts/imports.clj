(ns purelib.artifacts.imports
  "Ordered import phases, retained constant references and protected declaration merging."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.artifacts.typed :as t])
  (:import [java.nio.file Files Path] [java.util ArrayList HashMap HashSet LinkedHashMap]
           [java.util.concurrent ConcurrentHashMap]))

(set! *warn-on-reflection* true)

(deftype Module [name path ^purelib.artifacts.typed.Decoder decoder ^ArrayList roots modern
                 ^HashMap refs ^HashMap rows ^HashMap headers])
(defrecord Reference [module decoder pointer kind fields scalar base name key])
(defrecord Context [search cache store modules ir])

(def ^:dynamic *default-open-region* nil)

(defonce ^:private ^ConcurrentHashMap shared-imports-cache (ConcurrentHashMap.))
(defonce ^:private ^ConcurrentHashMap shared-entries-cache (ConcurrentHashMap.))
(defonce ^:private ^ConcurrentHashMap shared-extra-cache (ConcurrentHashMap.))

(defn- cache-put! [^ConcurrentHashMap cache key value]
  (when (< (.size cache) 65536)
    (.putIfAbsent cache key value))
  value)

(defn module-cache-key
  "Build a content-addressed key for an immutable compiled module using the shared name pool."
  [^Module module tag]
  (when (identical? (.-names ^purelib.artifacts.typed.Store (.-store ^purelib.artifacts.typed.Decoder (.-decoder module)))
                    names/shared-pool)
    (let [^ArrayList roots (.-roots module)
          n (.size roots)]
      (loop [i 0 acc (transient [tag (.-modern module)])]
        (if (< i n)
          (let [^purelib.artifacts.bytes.Region r (.get roots i)]
            (recur (unchecked-inc-int i) (conj! (conj! acc (str (.-path r))) (.-sha r))))
          (persistent! acc))))))

(defn verify-module-regions! [^Module module]
  (let [^ArrayList roots (.-roots module)
        n (.size roots)]
    (loop [i 0]
      (when (< i n)
        (b/verify! (.get roots i))
        (recur (unchecked-inc-int i))))))

(defn context [search]
  (cond-> (assoc (->Context (mapv b/path search) (b/page-cache) (t/store names/shared-pool) (HashMap.) (HashMap.))
                 :package-roots (HashMap.))
    *default-open-region* (assoc :open-region *default-open-region*)))

(defn- find-olean-with-cache [search ^java.util.Map pkg-cache module-name]
  (let [components (names/parse module-name)]
    (b/require! (and (seq components) (every? #(= 1 (first %)) components)) "ill-formed import module name")
    (let [^String package (second (first components))
          root (or (when pkg-cache (.get pkg-cache package))
                   (when-let [found (some (fn [^Path root]
                                            (when (or (Files/isDirectory (.resolve root package) b/no-links)
                                                      (Files/exists (.resolve root (str package ".olean")) b/no-links)) root))
                                          search)]
                     (when pkg-cache (.put pkg-cache package found))
                     found))]
      (when-not root (throw (ex-info (str "unknown module prefix: " package) {:missing-module-prefix package})))
      (str (reduce (fn [^Path path [_ component]] (.resolve path ^String component))
                   root (butlast components)) "/" (second (last components)) ".olean"))))

(defn find-olean
  ([search module-name] (find-olean-with-cache search nil module-name))
  ([search pkg-cache module-name] (find-olean-with-cache search pkg-cache module-name)))

(defn import-name [^purelib.artifacts.bytes.Parts parts pool pointer]
  (let [^HashMap cache (.-names parts) active (HashSet.)]
    (loop [pointer pointer pending []]
      (if (or (= pointer 1) (.containsKey cache pointer))
        (reduce (fn [^purelib.artifacts.names.Value parent [pointer text cached]]
                  (let [name (names/value pool cached (names/intern! pool (.-payload parent) 1 text))]
                    (.put cache pointer name) name))
                (if (= pointer 1) (names/value pool 1723 0) (.get cache pointer)) (rseq pending))
        (do (b/require! (not (.contains active pointer)) "cyclic import name")
            (.add active pointer)
            (let [[r scalar fields] (b/ctor parts pointer 1 2 8)]
              (recur (first fields) (conj pending [pointer (b/string-value parts (second fields) true)
                                                 (b/u64 r scalar)]))))))))

(defn- data-region ^purelib.artifacts.bytes.Region [^Module module private?]
  ;; Lean's interpreter and the IR-only main module view use the last part.
  ;; The first part of a split IR file is selected separately by leanir.
  (let [^ArrayList roots (.-roots module)]
    (.get roots (if (or private? (str/ends-with? (.-path module) ".ir")) (dec (.size roots)) 0))))

(defn data [^Module module private?]
  (nth (b/module-data (.-parts ^purelib.artifacts.typed.Decoder (.-decoder module))
                       (data-region module private?)) 2))

(defn import-header
  "Observe ordered import pointers and numeric flags once in their original compiled region."
  [^Module module ^purelib.artifacts.bytes.Region region]
  (b/verify! region)
  (let [^HashMap headers (.-headers module)]
    (when-not (.containsKey headers region)
      (let [parts (.-parts ^purelib.artifacts.typed.Decoder (.-decoder module))
            [r scalar fields] (b/module-data parts region)
            flag (b/u8 r scalar)]
        (b/require! (#{0 1} flag) "invalid ModuleData.isModule")
        (.put headers region
          {:isModule (= flag 1)
           :imports (mapv (fn [pointer]
                            (let [[r scalar fields] (b/ctor parts pointer 0 1 3)
                                  flags (mapv #(b/u8 r (+ scalar %)) (range 3))]
                              (b/require! (every? #{0 1} flags) "invalid import flags")
                              [(first fields) flags]))
                          (b/array-pointers parts (first fields)))})))
    (.get headers region)))
(defn read-module-imports [^Module module private?]
  (let [^purelib.artifacts.typed.Decoder decoder (.-decoder module) parts (.-parts decoder)
        pool (.-names ^purelib.artifacts.typed.Store (.-store decoder))
        region (data-region module private?)]
    (mapv (fn [[pointer flags]]
            (let [name (import-name parts pool pointer)]
              (b/require! (seq (names/parts name)) "anonymous import")
              [(names/render name) (mapv #(= 1 %) flags)]))
          (:imports (import-header module region)))))
(defn module-imports
  "Reuse parsed header edges while their original compiled regions remain current."
  [^Module module private?]
  (verify-module-regions! module)
  (let [^HashMap headers (.-headers module)]
    (when-not (.containsKey headers private?)
      (let [ck (module-cache-key module (if private? :imp-priv :imp-pub))
            cached (when ck (.get shared-imports-cache ck))]
        (.put headers private?
              (or cached
                  (let [val (read-module-imports module private?)]
                    (when ck (cache-put! shared-imports-cache ck val))
                    val)))))
    (.get headers private?)))

(defn open-interpreter-parts
  "Read the interpreter signature before any body that can refer to it."
  ([cache filename] (open-interpreter-parts cache filename b/open-region))
  ([cache filename open-region]
   (let [^purelib.artifacts.bytes.Region body (open-region cache filename)]
     (if (= 4 (.-format body))
       [(open-region cache (str filename ".sig")) body]
       [body]))))

(defn open-module [context module-name filename with-data?]
  (let [parts (b/parts) open-region (or (:open-region context) b/open-region)
        input (if (str/ends-with? (str filename) ".ir")
                (open-interpreter-parts (:cache context) filename open-region)
                [(open-region (:cache context) filename)])
        roots (ArrayList. ^java.util.Collection (mapv #(b/attach-region! parts %) input))
        [r scalar _] (b/module-data parts (peek input)) flag (b/u8 r scalar)]
    (b/require! (#{0 1} flag) "invalid module Bool")
    (when (and with-data? (= flag 1))
      (doseq [suffix [".server" ".private"]]
        (.add roots (b/attach-region! parts (open-region (:cache context) (str filename suffix))))))
    (Module. module-name filename (t/decoder parts (:store context)) roots (= flag 1) (HashMap.) (HashMap.) (HashMap.))))

(defn load! [context module-name ir?]
  (let [^HashMap cache (if ir? (:ir context) (:modules context))]
    (when-not (.containsKey cache module-name)
      (let [main (find-olean-with-cache (:search context) (:package-roots context) module-name)
            ;; Interpreter files replace the .olean suffix, rather than extending it.
            file (if ir? (str (subs main 0 (- (count main) 6)) ".ir") main)]
        (.put cache module-name
              (when (or (not ir?) (Files/exists (b/path file) b/no-links))
                (open-module context module-name file (not ir?))))))
    (.get cache module-name)))

(defn decode-name
  "Decode a compact Lean Name directly into the shared name pool without populating the typed Store."
  [^purelib.artifacts.typed.Decoder decoder ^long pointer]
  (let [^purelib.artifacts.bytes.Parts parts (.-parts decoder)
        pool (.-names ^purelib.artifacts.typed.Store (.-store decoder))
        ^HashMap cache (.-names parts)]
    (if (= pointer 1)
      (names/value pool 1723 0)
      (or (.get cache pointer)
          (let [active (HashSet.)]
            (loop [pointer pointer pending []]
              (if (or (= pointer 1) (.containsKey cache pointer))
                (reduce (fn [^purelib.artifacts.names.Value parent [ptr tag atom cached]]
                          (let [name (names/value pool cached (names/intern! pool (.-payload parent) tag atom))]
                            (.put cache ptr name) name))
                        (if (= pointer 1) (names/value pool 1723 0) (.get cache pointer)) (rseq pending))
                (do (b/require! (not (.contains active pointer)) "cyclic compact Name")
                    (.add active pointer)
                    (let [[r offset] (b/locate parts pointer)
                          tag (int (b/u8 r (+ offset 7)))]
                      (case tag
                        1 (let [[r scalar fields] (b/ctor parts pointer 1 2 8)]
                            (recur (long (first fields))
                                   (conj pending [pointer 1 (b/string-value parts (second fields) false) (b/u64 r scalar)])))
                        2 (let [[r scalar fields] (b/ctor parts pointer 2 2 8)]
                            (recur (long (first fields))
                                   (conj pending [pointer 2 (t/integer-value decoder (second fields) false) (b/u64 r scalar)])))
                        (throw (ex-info (str "unrecognized compact Name tag: " tag) {}))))))))))))

(defn reference [^Module module pointer]
  (let [^purelib.artifacts.typed.Decoder decoder (.-decoder module) parts (.-parts decoder)
        [r offset] (b/locate parts pointer) kind (b/u8 r (+ offset 7))]
    (b/require! (< kind (count t/info)) "invalid ConstantInfo tag")
    (let [val (first (nth (b/ctor parts pointer kind 1 0) 2))
          [types size] (get t/records (nth t/info kind))
          [r scalar fields] (b/ctor parts val 0 (count types) size)
          scalar (mapv #(b/u8 r (+ scalar %)) (range size))
          base (nth (b/ctor parts (first fields) 0 3 0) 2)
          key (decode-name decoder (long (first base)))]
      (->Reference module decoder pointer kind fields scalar base nil key))))

(defn- raw-entry-templates [^Module module private?]
  (let [^purelib.artifacts.typed.Decoder decoder (.-decoder module)
        parts (.-parts decoder)
        fields (data module private?)
        ns (b/array-pointers parts (nth fields 1))
        infos (b/array-pointers parts (nth fields 2))]
    (b/require! (= (count ns) (count infos)) "compiled declaration inventory length mismatch")
    (mapv (fn [name-ptr pointer]
            (let [key (decode-name decoder (long name-ptr))
                  [r offset] (b/locate parts pointer)
                  kind (b/u8 r (+ offset 7))]
              (b/require! (< kind (count t/info)) "invalid ConstantInfo tag")
              (let [val (first (nth (b/ctor parts pointer kind 1 0) 2))
                    [types size] (get t/records (nth t/info kind))
                    [r scalar cfields] (b/ctor parts val 0 (count types) size)
                    scalar-vec (mapv #(b/u8 r (+ scalar %)) (range size))
                    base (nth (b/ctor parts (first cfields) 0 3 0) 2)
                    ref-key (decode-name decoder (long (first base)))]
                [key pointer kind cfields scalar-vec base ref-key name-ptr])))
          ns infos)))

(defn entries [^Module module private?]
  (let [private? (and private? (.-modern module)) ^HashMap cache (.-rows module)
        ^purelib.artifacts.typed.Decoder decoder (.-decoder module)
        ^HashMap refs (.-refs module)]
    (when-not (.containsKey cache private?)
      (verify-module-regions! module)
      (let [ck (module-cache-key module (if private? :ent-priv :ent-pub))
            templates (or (when ck (.get shared-entries-cache ck))
                          (let [t (raw-entry-templates module private?)]
                            (when ck (cache-put! shared-entries-cache ck t))
                            t))]
        (.put cache private?
          (mapv (fn [[key pointer kind cfields scalar-vec base ref-key name-ptr]]
                  (let [ref (or (.get refs pointer)
                                (let [r (->Reference module decoder pointer kind cfields scalar-vec base nil ref-key)]
                                  (.put refs pointer r)
                                  r))]
                    [key ref name-ptr]))
                templates))))
    (.get cache private?)))

(defn typed-entries
  "Decode entry names into the typed Store for schema/contract inspection."
  [^Module module private?]
  (let [^purelib.artifacts.typed.Decoder decoder (.-decoder module)]
    (mapv (fn [[key ref name-ptr]]
            (let [id (t/decode decoder "Name" name-ptr)
                  ref (if (some? (:name ref)) ref (assoc ref :name (t/decode decoder "Name" (first (:base ref)))))]
              [key ref id]))
          (entries module private?))))

(defn type-id [ref] (t/decode (:decoder ref) "Expr" (nth (:base ref) 2)))
(defn levels-id [ref] (t/decode (:decoder ref) "List:Name" (nth (:base ref) 1)))
(defn all-id [ref]
  (b/require! (#{1 2 3} (:kind ref)) "no retained all field for declaration kind")
  (t/decode (:decoder ref) "List:Name" (nth (:fields ref) (if (= 1 (:kind ref)) 3 2))))
(defn equality [ref id] (.-equality (t/node (.-store ^purelib.artifacts.typed.Decoder (:decoder ref)) id)))

(defn subsumes? [new old ^LinkedHashMap constants]
  (and (= (:key new) (:key old)) (= (equality new (type-id new)) (equality old (type-id old)))
       (= (equality new (levels-id new)) (equality old (levels-id old)))
       (cond
         (and (= 2 (:kind new)) (= 2 (:kind old))) (= (equality new (all-id new)) (equality old (all-id old)))
         (and (= 2 (:kind new)) (= 0 (:kind old)))
         (let [store (.-store ^purelib.artifacts.typed.Decoder (:decoder new)) items (t/list-items store (all-id new))]
           (and (= 1 (count items)) (= (t/observe-name store (first items)) (:key old)) (zero? (first (:scalar old)))))
         (and (= 0 (:kind new)) (= 0 (:kind old)) (= (:scalar new) (:scalar old)))
         (let [store (.-store ^purelib.artifacts.typed.Decoder (:decoder new))
               start (loop [id (type-id new)] (let [n (t/node store id)] (if (= 7 (.-tag n)) (recur (t/child n 2)) id)))
               [id argc] (loop [id start argc 0] (let [n (t/node store id)]
                                                 (if (= 5 (.-tag n)) (recur (t/child n 0) (inc argc)) [id argc])))
               n (t/node store id)]
           (when (= 4 (.-tag n))
             (when-some [other (.get constants (t/observe-name store (t/child n 0)))]
               (loop [id (type-id other) left argc]
                 (let [n (t/node store id)]
                   (if (pos? left)
                     (when (= 7 (.-tag n)) (recur (t/child n 2) (dec left)))
                     (and (= 3 (.-tag n)) (zero? (.-tag (t/node store (t/child n 0)))))))))))
         :else false)))

(defn import-order [context roots private?]
  (let [active (HashSet.)]
    (loop [tasks (mapv #(vector :edge % [false true false] [true (not private?) true false]) (reverse roots))
           state {} order []]
      (if (empty? tasks)
        (do (when-not private?
              (doseq [name roots]
                (let [r (get state name) ^Module m (if (:data r) (:module r) (:ir r))]
                  (b/require! (or (nil? m) (.-modern m)) "cannot import a legacy module from a module"))))
            [order state])
        (let [[action name edge parent] (peek tasks) tasks (pop tasks)]
          (if (= action :leave)
            (if parent (do (.remove active name) (recur tasks (assoc state name edge) (conj order name)))
                (recur tasks state order))
            (let [[all-parent export-parent data-parent ir-parent] parent [all-edge export-edge meta-edge] edge
                  old (get state name) new? (nil? old)
                  data (and data-parent (or export-edge all-parent)) all (or private? (and all-parent all-edge))
                  export (and export-parent export-edge) irtrans (or ir-parent (and data meta-edge))]
              (if-not (or data irtrans all private?) (recur tasks state order)
                (let [_ (b/require! (not (.contains active name)) "cyclic compiled import")
                      phase (cond all :all irtrans :comptime :else :runtime)
                      data (boolean (or data (:data old))) all (boolean (or all (:all old)))
                      export (boolean (or export (:export old))) irtrans (boolean (or irtrans (:irtrans old)))
                      phase (if (and old (not= phase (:irphase old))) :all phase)
                      record {:data data :all all :export export :irtrans irtrans :irphase phase
                              :module (when data (load! context name false))
                              :ir (when (or irtrans all private?) (load! context name true))}]
                  (if (and old (= (select-keys record [:data :all :export :irtrans :irphase])
                                  (select-keys old [:data :all :export :irtrans :irphase])))
                    (recur tasks state order)
                    (let [state (if old (assoc state name record) state)
                          _ (when new? (.add active name)) selected (or old record)
                          main (if (:data selected) (:module selected) (:ir selected))
                          imports (when main (module-imports main (and (:all selected) (:data selected))))
                          tasks (conj tasks [:leave name record new?])
                          tasks (into tasks (map (fn [[dependency flags]] [:edge dependency flags [all export data irtrans]])
                                                 (reverse imports)))]
                      (recur tasks state order))))))))))))

(defn- codegen-name? [name]
  (when-let [^String text (names/leaf-string name)]
    (and (pos? (.length text))
         (= \_ (.charAt text 0))
         (or (.equals "_boxed" text)
             (.equals "_redArg" text)
             (.startsWith text "_closed_")
             (.startsWith text "_lam_")
             (.startsWith text "_elambda")
             (.startsWith text "_cstage")))))

(defn environment-from-order
  "Build owners and protected replacements from the already observed import plan."
  [context [order state] private?]
  (let [constants (LinkedHashMap. 65536) public (if private? (LinkedHashMap. 16) (LinkedHashMap. 65536))
        owners (LinkedHashMap. 65536) owner-names (HashMap. 65536)
        extra-owners (LinkedHashMap. 16384)]
    (doseq [name order]
      (let [r (get state name) ^Module main (if (:data r) (:module r) (:ir r))]
        (b/require! main (str "missing data file: " name))
        (b/require! (or (and (not private?) (= :runtime (:irphase r))) (not (.-modern main)) (:ir r))
                    (str "missing IR data file: " name))
        (when-some [ir (:ir r)]
          (b/require! (= (.-format (data-region main false)) (.-format (data-region ir false)))
                      (str "mixed kernel and interpreter artifact formats for " name)))))
    (doseq [name order]
      (let [r (get state name) ^Module main (if (:data r) (:module r) (:ir r))]
        (doseq [[key ref _] (entries main (and (:all r) (:data r)))]
          (if-some [old (.get constants key)]
            (cond (subsumes? ref old constants) (.put constants key ref)
                  (subsumes? old ref constants) nil
                  :else (throw (ex-info (str "import " name " collides on " (names/render (:key ref))) {})))
            (.put constants key ref))
          (when-not (.containsKey owners key) (.put owners key name) (.put owner-names key (:key ref))))
        (let [split? (= 4 (.-format (data-region main false)))
              ^Module extra-source (if split? (or (when (.-modern main) (:ir r)) main) (:ir r))
              scope-owners (if split? extra-owners owners)]
          (when extra-source
            (verify-module-regions! extra-source)
            (let [extra-priv? (boolean (and (:all r) (identical? extra-source main)))
                  ck (module-cache-key extra-source (if extra-priv? :ext-priv :ext-pub))
                  extra-keys (or (when ck (.get shared-extra-cache ck))
                                 (let [^purelib.artifacts.typed.Decoder decoder (.-decoder extra-source)
                                       fields (data extra-source extra-priv?)
                                       ks (mapv #(decode-name decoder (long %))
                                                (b/array-pointers (.-parts decoder) (nth fields 3)))]
                                   (when ck (cache-put! shared-extra-cache ck ks))
                                   ks))]
              (run! (fn [name-key]
                      (when-not (.containsKey scope-owners name-key)
                        (.put scope-owners name-key name)
                        (.putIfAbsent owner-names name-key name-key)))
                    extra-keys))))))
    (doseq [[key owner] extra-owners]
      (when (or (not (.containsKey owners key)) (codegen-name? key))
        (.put owners key owner)))
    (when-not private?
      (doseq [name order :let [r (get state name)] :when (:export r)]
        (when-some [main (if (:data r) (:module r) (:ir r))]
          (doseq [[key ref _] (entries main false)]
            (let [old (.get public key)] (when (or (nil? old) (subsumes? ref old public)) (.put public key ref)))))))
    (let [selected (if private? constants public)
          by-name (LinkedHashMap. (max 16 (* 2 (.size selected))))
          observed-owners (HashMap. (max 16 (* 2 (.size owners))))]
      (run! (fn [ref] (.put by-name (:key ref) ref)) (.values selected))
      (run! (fn [^java.util.Map$Entry e]
              (.put observed-owners (.get owner-names (.getKey e)) (.getValue e)))
            (.entrySet owners))
      {:context context :constants selected :by-name by-name :owners observed-owners :order order :state state})))

(defn environment
  "Resolve every original phase, first owner and protected replacement without target execution."
  [context roots private?]
  (environment-from-order context (import-order context roots private?) private?))

(defn regions [context]
  (vec (mapcat (fn [^Module module] (seq (.-roots module)))
               (concat (.values ^HashMap (:modules context)) (remove nil? (.values ^HashMap (:ir context)))))))
(defn index-regions
  "Pre-index observed regions into a fast read-only lookup map shared by retained-context workers."
  [observed]
  (if (or (:frozen-inputs observed) (:region-index observed))
    observed
    (let [table (HashMap.)]
      (run! (fn [^purelib.artifacts.bytes.Region r]
              (let [^Path rpath (.-path r)
                    raw (str rpath)
                    norm (str (.normalize rpath))]
                (.put table norm r)
                (when-not (.equals raw norm) (.put table raw r))))
            (regions observed))
      (assoc observed :region-index table))))

(defn retained-context
  "Give one worker its own decoder arenas over an exact, already hashed input set.

  Region metadata is shared; page caches, name pools and mutable decode tables
  belong to this worker. Imports outside the observed set fail before decoding."
  [observed]
  (if (:frozen-inputs observed)
    (assoc (context (:search observed)) :frozen-inputs true :open-region (:open-region observed))
    (let [^HashMap table (:region-index (index-regions observed))]
      (assoc (context (:search observed)) :open-region
        (fn [cache filename]
          (let [region (or (when (string? filename) (.get table filename))
                           (.get table (str (.normalize (b/path filename)))))]
            (b/require! region (str "unbound compiled input: " filename))
            (b/retained-region cache region)))))))
(defn verify! [context] (doseq [region (regions context)] (b/verify! region)))
