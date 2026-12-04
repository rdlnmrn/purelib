(ns purelib.audit-graph
  "Compiled axiom closures with exact imported-cache and Lean-name observations."
  (:refer-clojure :exclude [decimal?])
  (:require [purelib.compiled-graph :as graph])
  (:import [java.io BufferedReader FileInputStream InputStreamReader]
           [java.nio ByteBuffer ByteOrder]
           [java.nio.charset CodingErrorAction StandardCharsets]
           [java.security DigestInputStream MessageDigest]
           [java.util ArrayList BitSet HexFormat]))

(set! *warn-on-reflection* true)

(def schema "purelib-axiom-graph-v1")

(defn index? [value]
  (and (integer? value) (<= 0 value) (< value Integer/MAX_VALUE)))

(defn decimal? [value]
  (and (string? value) (boolean (re-matches #"0|[1-9][0-9]*" value))))

(defn name? [value]
  (and (vector? value) (= 2 (count value)) (decimal? (first value))
       (<= (.bitLength (java.math.BigInteger. ^String (first value))) 64)
       (vector? (second value))
       (every? (fn [part]
                 (and (vector? part) (= 2 (count part))
                      (condp = (first part) 1 (string? (second part))
                             2 (decimal? (second part)) false))) (second value))))

(defn read-graph
  "Read exact name components, ordered edges and optional terminal cache entries."
  [filename]
  (let [digest (MessageDigest/getInstance "SHA-256")
        decoder (doto (.newDecoder StandardCharsets/UTF_8)
                  (.onMalformedInput CodingErrorAction/REPORT)
                  (.onUnmappableCharacter CodingErrorAction/REPORT))
        names (ArrayList.) owners (ArrayList.) chunks (ArrayList.) cached (ArrayList.)
        flags (BitSet.) references (BitSet.)]
    (with-open [stream (DigestInputStream. (FileInputStream. (str filename)) digest)
                reader (BufferedReader. (InputStreamReader. stream decoder))]
      (let [header (graph/parse-json (.readLine reader)) roots (get header "roots")]
        (graph/require-input (and (= schema (get header "schema")) (vector? roots)
                                  (seq roots) (every? index? roots)) "invalid axiom graph header")
        (loop [known #{} total 0]
          (if-some [line (.readLine reader)]
            (let [row (graph/parse-json line) name (get row "name")
                  deps (get row "dependencies") entry (get row "cached")
                  owner (get row "owner") reference (get row "reference") axiom (get row "axiom")]
              (graph/require-input
                (and (= (.size names) (get row "id")) (name? name) (not (contains? known name))
                     (contains? row "owner") (or (nil? owner) (string? owner))
                     (boolean? reference) (boolean? axiom) (or reference (not axiom))
                     (vector? deps) (every? index? deps) (or reference (empty? deps))
                     (contains? row "cached") (or (nil? entry) (and (vector? entry) (every? index? entry)))
                     (or (nil? entry) (empty? deps)) (<= (+ total (count deps)) Integer/MAX_VALUE))
                "invalid, duplicate or reordered axiom graph record")
              (.add names name) (.add owners owner) (.add chunks (int-array deps))
              (.add cached (when (some? entry) (int-array entry)))
              (when axiom (.set flags (int (get row "id"))))
              (when reference (.set references (int (get row "id"))))
              (recur (conj known name) (+ total (count deps))))
            (let [n (.size names)]
              (graph/require-input (and (pos? n) (every? #(< % n) roots)) "missing axiom graph root")
              (dotimes [node n]
                (doseq [target (concat (seq (.get chunks node)) (seq (.get cached node)))]
                  (graph/require-input (< target n) "unresolved axiom graph dependency")))
              (let [compact (graph/compact-graph
                              {:names (vec names) :owners (vec owners) :owner-ids (int-array (range n))
                               :chunks chunks :row-order (int-array (range n)) :roots (int-array roots)
                               :axiom-flags flags :edge-count total})]
                (assoc compact :cached (vec cached) :reference-flags references
                       :input-sha256 (.formatHex (HexFormat/of) (.digest digest)))))))))))

(defn fingerprint
  "Bind retained names, owners, branch flags, ordered direct edges and caches."
  [g]
  (let [digest (MessageDigest/getInstance "SHA-256")
        buffer (doto (ByteBuffer/allocate 4) (.order ByteOrder/LITTLE_ENDIAN))
        ^ints offsets (:offsets g) ^ints edges (:edges g)
        ^BitSet axioms (:axiom-flags g) ^BitSet references (:reference-flags g)]
    (letfn [(u32 [value]
              (.clear buffer) (.putInt buffer (int value)) (.update digest (.array buffer)))
            (field [value]
              (let [data (.getBytes ^String value StandardCharsets/UTF_8)]
                (u32 (alength data)) (.update digest data)))]
      (dotimes [node (count (:names g))]
        (let [[hash parts] (nth (:names g) node) owner (nth (:owners g) node)
              ^ints entry (nth (:cached g) node)]
          (field hash) (u32 (count parts))
          (doseq [[tag value] parts] (u32 tag) (field value))
          (u32 (if (nil? owner) 0 1)) (when (some? owner) (field owner))
          (u32 (bit-or (if (.get references node) 1 0) (if (.get axioms node) 2 0)
                        (if (some? entry) 4 0)))
          (u32 (- (aget offsets (inc node)) (aget offsets node)))
          (loop [edge (aget offsets node)]
            (when (< edge (aget offsets (inc node))) (u32 (aget edges edge)) (recur (inc edge))))
          (when (some? entry) (u32 (alength entry)) (doseq [target entry] (u32 target)))))
      (.formatHex (HexFormat/of) (.digest digest)))))

(defn summarize
  "Seed cached names directly, treating every imported cache as terminal."
  [g]
  (let [^BitSet flags (:axiom-flags g)
        sources (reduce (fn [result node]
                          (let [entry (nth (:cached g) node)
                                targets (if (some? entry) (seq entry) (when (.get flags node) [node]))]
                            (reduce #(update %1 %2 (fnil conj #{}) node) result targets)))
                        (sorted-map) (range (count (:names g))))]
    (graph/summarize (assoc g :seed-sources (mapv (fn [[id nodes]] [id (vec nodes)]) sources)))))

(defn execute
  "Return one closure per requested root, retaining exact cached-root order."
  [input]
  (let [g (read-graph input) hash (fingerprint g) g (summarize g)]
    {:schema schema :input_sha256 (:input-sha256 g) :graph_sha256 hash
     :node_count (count (:names g)) :edge_count (alength ^ints (:edges g))
     :roots (vec (:roots g))
     :axioms (mapv (fn [root]
                     (let [entry (nth (:cached g) root)]
                       (if (some? entry) (vec entry) (graph/query-ids g root)))) (:roots g))}))

(defn -main
  "Publish a complete result only after the entire graph and every query succeed."
  [& arguments]
  (try
    (graph/require-input (= 2 (count arguments)) "expected input and output paths")
    (graph/write-result (second arguments) (execute (first arguments)))
    (catch Throwable error
      (binding [*out* *err*] (println (.getMessage error)))
      (System/exit 1))))
