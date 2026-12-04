;; Construct an indexed graph from checked compiled observations and summarize axioms.
;; This reads the graph JSONL transport, not Lean's original .olean serialization.
(ns purelib.compiled-graph
  (:require [clojure.data.json :as json] [clojure.java.io :as io])
  (:import [java.io BufferedReader FileInputStream InputStreamReader PushbackReader StringReader]
           [java.nio ByteBuffer ByteOrder]
           [java.nio.charset CodingErrorAction StandardCharsets]
           [java.nio.file CopyOption Files Paths StandardCopyOption]
           [java.nio.file.attribute FileAttribute]
           [java.security DigestInputStream MessageDigest]
           [java.util ArrayList BitSet HexFormat]
           [java.util.concurrent Callable Executors TimeUnit]))

(set! *warn-on-reflection* true)

(defn require-input
  "Reject an invalid finite graph request before publishing an observation."
  [condition message]
  (when-not condition (throw (ex-info message {}))))

(defn elapsed
  "Measure elapsed seconds with the monotonic process clock."
  [started] (/ (double (- (System/nanoTime) started)) 1.0e9))

(deftype ParsedKey [value])

(defn parse-json
  "Decode one transport record and reject duplicate JSON members."
  [line]
  (letfn [(normalize [value]
            (cond
              (map? value)
              (persistent!
                (reduce-kv (fn [result key child]
                             (let [name (.-value ^ParsedKey key)]
                               (require-input (not (contains? result name)) "duplicate JSON object key")
                               (assoc! result name (normalize child))))
                           (transient {}) value))
              (vector? value)
              (let [n (count value)]
                (loop [i 0 out nil]
                  (if (< i n)
                    (let [el (nth value i)]
                      (if (or (map? el) (vector? el))
                        (let [nv (normalize el)]
                          (if (or out (not (identical? nv el)))
                            (let [acc (or out
                                          (loop [j 0 t (transient [])]
                                            (if (< j i)
                                              (recur (unchecked-inc-int j) (conj! t (nth value j)))
                                              t)))]
                              (recur (unchecked-inc-int i) (conj! acc nv)))
                            (recur (unchecked-inc-int i) nil)))
                        (recur (unchecked-inc-int i) (when out (conj! out el)))))
                    (if out (persistent! out) value))))
              :else value))]
    (with-open [reader (PushbackReader. (StringReader. line) 64)]
      (let [value (json/read reader :key-fn #(ParsedKey. %))]
        (loop []
          (let [next (.read reader)]
            (if (#{9 10 13 32} next) (recur)
                (require-input (= -1 next) "trailing data after JSON transport record"))))
        (normalize value)))))

(defrecord CompiledGraph
  [names owners owner-ids offsets edges axiom-flags row-order roots root-names
   input-sha256 summaries axiom-ids strategy])

(defn read-graph
  "Stream records, interning names and owners before compact adjacency emission."
  [filename]
  (let [digest (MessageDigest/getInstance "SHA-256")
        decoder (doto (.newDecoder StandardCharsets/UTF_8)
                  (.onMalformedInput CodingErrorAction/REPORT)
                  (.onUnmappableCharacter CodingErrorAction/REPORT))
        names (ArrayList.) owners (ArrayList.) owner-ids (ArrayList.)
        chunks (ArrayList.) row-order (ArrayList.)
        name-index (volatile! (transient {})) owner-index (volatile! (transient {}))
        defined (BitSet.) axiom-flags (BitSet.)]
    (.add owners nil)
    (letfn [(name-id [name]
              (require-input (and (string? name) (seq name)) "invalid declaration name")
              (if-some [id (get @name-index name)] id
                (let [id (.size names)]
                  (require-input (< id Integer/MAX_VALUE) "graph exceeds indexed node capacity")
                  (vswap! name-index assoc! name id)
                  (.add names name) (.add owner-ids -1) (.add chunks nil)
                  id)))
            (owner-id [owner]
              (require-input (or (nil? owner) (and (string? owner) (seq owner)))
                             "invalid first owner")
              (if (nil? owner) 0
                (if-some [id (get @owner-index owner)] id
                  (let [id (.size owners)]
                    (vswap! owner-index assoc! owner id) (.add owners owner) id))))]
      (with-open [stream (DigestInputStream. (FileInputStream. (str filename)) digest)
                  reader (BufferedReader. (InputStreamReader. stream decoder))]
        (let [first-line (.readLine reader)
              _ (require-input (some? first-line) "missing graph header")
              header (parse-json first-line)
              root-records (get header "roots")]
          (require-input (and (= 1 (get header "schema")) (vector? root-records) (seq root-records))
                         "expected schema 1 and nonempty root records")
          (loop [edge-count 0]
            (if-some [line (.readLine reader)]
              (if (empty? line) (recur edge-count)
                (let [row (parse-json line)
                      id (name-id (get row "name"))
                      deps (get row "dependencies")
                      axiom (get row "axiom")]
                  (require-input (and (contains? row "owner") (vector? deps) (boolean? axiom))
                                 "node requires owner, dependencies and boolean axiom")
                  (require-input (not (.get defined id)) "duplicate declaration record")
                  (require-input (<= (+ edge-count (count deps)) Integer/MAX_VALUE)
                                 "graph exceeds indexed edge capacity")
                  (.set defined id)
                  (.set owner-ids id (owner-id (get row "owner")))
                  (.set chunks id (int-array (map name-id deps)))
                  (when axiom (.set axiom-flags id))
                  (.add row-order id)
                  (recur (+ edge-count (count deps)))))
              (let [node-count (.size names)
                    _ (require-input (and (pos? node-count) (= node-count (.cardinality defined)))
                                     "dependency has no declaration record")
                    root-names (mapv #(get % "name") root-records)]
                (require-input (= (count root-names) (count (set root-names))) "duplicate graph root")
                (let [roots (int-array
                              (map (fn [root]
                                     (let [name (get root "name") id (get @name-index name)]
                                       (require-input (some? id) "unknown graph root")
                                       (require-input (and (contains? root "module")
                                                           (= (get root "module")
                                                              (.get owners (int (.get owner-ids (int id))))))
                                                      "root first owner does not match its declaration")
                                       id)) root-records))]
                  {:names (vec names) :owners (vec owners) :owner-ids (int-array owner-ids)
                   :chunks chunks :row-order (int-array row-order) :roots roots
                   :root-names root-names :axiom-flags axiom-flags :edge-count edge-count
                   :input-sha256 (.formatHex (HexFormat/of) (.digest digest))})))))))))

(defn compact-graph
  "Publish primitive CSR adjacency and immutable interned name/owner metadata."
  [{:keys [names owners owner-ids chunks row-order roots root-names axiom-flags input-sha256 edge-count]}]
  (let [n (count names) offsets (int-array (inc n)) edges (int-array edge-count)]
    (loop [node 0 cursor 0]
      (if (= node n)
        (aset-int offsets n cursor)
        (let [^ints children (.get ^ArrayList chunks node) size (alength children)]
          (aset-int offsets node cursor)
          (System/arraycopy children 0 edges cursor size)
          (recur (inc node) (+ cursor size)))))
    (->CompiledGraph names owners owner-ids offsets edges axiom-flags row-order roots root-names
                     input-sha256 nil nil nil)))

(defn reverse-adjacency
  "Construct a temporary CSR transpose without changing ordered direct edges."
  [graph]
  (let [n (count (:names graph)) ^ints offsets (:offsets graph) ^ints edges (:edges graph)
        degrees (int-array n) reverse-offsets (int-array (inc n))]
    (dotimes [i (alength edges)]
      (let [target (aget edges i)] (aset-int degrees target (inc (aget degrees target)))))
    (loop [node 0 cursor 0]
      (if (= node n) (aset-int reverse-offsets n cursor)
        (do (aset-int reverse-offsets node cursor)
            (recur (inc node) (+ cursor (aget degrees node))))))
    (let [cursor (aclone reverse-offsets) parents (int-array (alength edges))]
      (dotimes [node n]
        (loop [edge (aget offsets node)]
          (when (< edge (aget offsets (inc node)))
            (let [target (aget edges edge) position (aget cursor target)]
              (aset-int parents position node) (aset-int cursor target (inc position))
              (recur (inc edge))))))
      [reverse-offsets parents])))

(defn summarize
  "Propagate each axiom backwards once and publish immutable query summaries.

  At most 63 axioms use one packed long per declaration. Larger axiom inventories
  use BitSets allocated only for declarations reaching an axiom. Arrays and sets
  become read-only after construction; query threads mutate no graph data.
  "
  [graph]
  (let [n (count (:names graph)) ^BitSet flags (:axiom-flags graph)
        sources (or (:seed-sources graph)
                    (mapv (fn [id] [id [id]]) (.toArray (.stream flags))))
        axiom-ids (int-array (map first sources))
        a (alength axiom-ids) packed? (<= a 63)
        summaries (if packed? (long-array n) (object-array n))
        [reverse-offsets parents] (reverse-adjacency graph)
        ^ints reverse-offsets reverse-offsets ^ints parents parents
        seen (int-array n) stack (int-array n)]
    (dotimes [axiom a]
      (let [epoch (inc axiom) roots (second (nth sources axiom))
            mask (when packed? (bit-shift-left 1 axiom))]
        (doseq [[position root] (map-indexed vector roots)]
          (aset-int stack position root) (aset-int seen root epoch))
        (loop [top (count roots)]
          (when (pos? top)
            (let [top (dec top) node (aget stack top)]
              (if packed?
                (aset-long ^longs summaries node (bit-or (aget ^longs summaries node) (long mask)))
                (let [^BitSet bits (or (aget ^objects summaries node) (BitSet. a))]
                  (.set bits axiom) (aset ^objects summaries node bits)))
              (let [next-top
                    (loop [edge (aget reverse-offsets node) top top]
                      (if (= edge (aget reverse-offsets (inc node))) top
                        (let [parent (aget parents edge)]
                          (if (= epoch (aget seen parent))
                            (recur (inc edge) top)
                            (do (aset-int seen parent epoch) (aset-int stack top parent)
                                (recur (inc edge) (inc top)))))))]
                (recur (long next-top))))))))
    (assoc graph :summaries summaries :axiom-ids axiom-ids
           :strategy (if packed? "reverse-reachability-long-masks" "reverse-reachability-bitsets"))))

(defn graph-fingerprint
  "Hash complete stored logical names, first owners, kinds and ordered edges."
  [graph]
  (let [digest (MessageDigest/getInstance "SHA-256") buffer (doto (ByteBuffer/allocate 4) (.order ByteOrder/LITTLE_ENDIAN))
        names (:names graph) owners (:owners graph)
        name-bytes (mapv #(.getBytes ^String % StandardCharsets/UTF_8) names)
        owner-bytes (mapv #(when % (.getBytes ^String % StandardCharsets/UTF_8)) owners)
        ^ints owner-ids (:owner-ids graph) ^ints offsets (:offsets graph) ^ints edges (:edges graph)
        ^ints order (:row-order graph) ^BitSet axioms (:axiom-flags graph)]
    (letfn [(u32 [value]
              (.clear buffer) (.putInt buffer (int value)) (.update digest (.array buffer)))
            (field [^bytes bytes] (u32 (alength bytes)) (.update digest bytes))
            (tag [value] (.update digest (byte value)))]
      (dotimes [i (alength order)]
        (let [node (aget order i) owner (aget owner-ids node)
              start (aget offsets node) end (aget offsets (inc node))]
          (field (nth name-bytes node))
          (if (zero? owner) (tag 0) (do (tag 1) (field (nth owner-bytes owner))))
          (tag (if (.get axioms node) 1 0)) (u32 (- end start))
          (loop [edge start]
            (when (< edge end) (field (nth name-bytes (aget edges edge))) (recur (inc edge))))))
      (.formatHex (HexFormat/of) (.digest digest)))))

(defn query-ids
  "Read the complete axiom indices from the published shared summaries."
  [graph root]
  (let [^ints ids (:axiom-ids graph) summaries (:summaries graph)]
    (if (= "reverse-reachability-long-masks" (:strategy graph))
      (let [mask (aget ^longs summaries (int root))]
        (persistent!
          (loop [axiom 0 result (transient [])]
            (if (= axiom (alength ids)) result
              (recur (inc axiom) (if (bit-test mask axiom)
                                  (conj! result (aget ids axiom)) result))))))
      (let [^BitSet bits (aget ^objects summaries (int root))]
        (if (nil? bits) []
          (persistent!
            (loop [axiom (.nextSetBit bits 0) result (transient [])]
              (if (neg? axiom) result
                (recur (.nextSetBit bits (inc axiom)) (conj! result (aget ids axiom)))))))))))

(defn query
  "Read one root's complete axiom names from the shared summaries."
  [graph root]
  (mapv #(nth (:names graph) %) (query-ids graph root)))

(defn traverse
  "Complete finite query passes on shared graph data with bounded worker threads."
  [graph workers passes]
  (let [^ints roots (:roots graph) pool (Executors/newFixedThreadPool workers)
        tasks (mapv (fn [root] (reify Callable (call [_] (query graph root)))) roots)]
    (try
      (loop [remaining passes previous nil]
        (if (zero? remaining) previous
          (let [result (mapv #(.get ^java.util.concurrent.Future %) (.invokeAll pool tasks))]
            (require-input (or (nil? previous) (= previous result)) "graph changed between query passes")
            (recur (dec remaining) result))))
      (finally
        (.shutdownNow pool)
        (require-input (.awaitTermination pool 10 TimeUnit/SECONDS) "query workers did not stop")))))

(defn construct
  "Return compact graph data after temporary parsing and fingerprint indexes expire."
  [input]
  (let [started (System/nanoTime) parsed (read-graph input) parse-seconds (elapsed started)
        started (System/nanoTime) compact (compact-graph parsed)
        readback-started (System/nanoTime) fingerprint (graph-fingerprint compact)
        readback-seconds (elapsed readback-started) build-seconds (elapsed started)]
    [compact fingerprint parse-seconds build-seconds readback-seconds]))

(defn execute
  "Measure transport parsing, graph construction, closure precomputation and queries."
  [input workers passes]
  (let [[compact fingerprint parse-seconds build-seconds readback-seconds] (construct input)
        started (System/nanoTime) graph (summarize compact) closure-seconds (elapsed started)
        started (System/nanoTime) axioms (traverse graph workers passes) query-seconds (elapsed started)]
    [{:roots (:root-names graph) :axioms axioms :workers workers :passes passes
      :node_count (count (:names graph)) :edge_count (alength ^ints (:edges graph))
      :owner_count (dec (count (:owners graph))) :axiom_count (alength ^ints (:axiom-ids graph))
      :input_sha256 (:input-sha256 graph) :graph_sha256 fingerprint
      :parse_seconds parse-seconds :build_seconds build-seconds :closure_seconds closure-seconds
      :readback_seconds readback-seconds :query_seconds query-seconds :strategy (:strategy graph)
      :parse_scope "streaming JSONL decode, name/owner interning and edge indexing"
      :construction_seconds (+ parse-seconds build-seconds closure-seconds)
      :java_version (System/getProperty "java.version") :clojure_version (clojure-version)} graph]))

(def ^:dynamic *held-graph*
  "Retain the published graph throughout the post-query resident-memory sample."
  nil)

(defn write-lines!
  "Replace one complete UTF-8 report only after its final record is available."
  [filename lines]
  (let [path (.toAbsolutePath (Paths/get (str filename) (make-array String 0))) temporary (Files/createTempFile (.getParent path) ".audit-" ".tmp"
                                                             (make-array FileAttribute 0))]
    (try
      (with-open [writer (io/writer (.toFile temporary) :encoding "UTF-8")]
        (doseq [line lines] (.write writer ^String line) (.write writer "\n")))
      (Files/move temporary path (into-array CopyOption [StandardCopyOption/ATOMIC_MOVE StandardCopyOption/REPLACE_EXISTING]))
      (finally (Files/deleteIfExists temporary)))))

(defn write-result
  "Publish one complete JSON result by atomic file replacement."
  [filename result]
  (write-lines! filename [(json/write-str result)]))

(defn main
  "Execute one bounded graph construction and traversal request."
  [arguments]
  (require-input (even? (count arguments)) "options require values")
  (let [options (into {} (map vec (partition 2 arguments)))
        workers (Long/parseLong (get options "--workers" "0"))
        passes (Long/parseLong (get options "--passes" "0"))
        hold (Long/parseLong (get options "--hold-after-query-ms" "0"))]
    (require-input (and (= (count options) (/ (count arguments) 2))
                        (every? #{"--input" "--output" "--workers" "--passes" "--hold-after-query-ms"} (keys options))
                        (every? options ["--input" "--output" "--workers" "--passes"])) "unknown or missing options")
    (require-input (#{1 5} workers) "workers must be 1 or 5")
    (require-input (pos? passes) "passes must be positive")
    (require-input (<= 0 hold 1000) "sampling hold must be in [0,1000] milliseconds")
    (let [[result graph] (execute (get options "--input") workers passes)]
      (binding [*held-graph* graph]
        (write-result (get options "--output") result)
        (when (pos? hold) (.gc (Runtime/getRuntime)) (Thread/sleep hold))))))
