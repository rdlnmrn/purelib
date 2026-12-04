(ns purelib.artifacts.typed
  "Iterative typed decoding with separate exact-storage and kernel-equality arenas."
  (:require [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names])
  (:import [java.math BigInteger] [java.util ArrayDeque ArrayList Arrays HashMap HashSet]))

(set! *warn-on-reflection* true)

(def records
  {"ConstantVal" [["Name" "List:Name" "Expr"] 0]
   "AxiomVal" [["ConstantVal"] 1]
   "DefinitionVal" [["ConstantVal" "Expr" "Hints" "List:Name"] 1]
   "TheoremVal" [["ConstantVal" "Expr" "List:Name"] 0]
   "OpaqueVal" [["ConstantVal" "Expr" "List:Name"] 1]
   "InductiveVal" [["ConstantVal" "Nat" "Nat" "List:Name" "List:Name" "Nat"] 3]
   "ConstructorVal" [["ConstantVal" "Name" "Nat" "Nat" "Nat"] 1]
   "RecursorRule" [["Name" "Nat" "Expr"] 0]
   "RecursorVal" [["ConstantVal" "List:Name" "Nat" "Nat" "Nat" "Nat" "List:RecursorRule"] 2]
   "QuotVal" [["ConstantVal"] 1]
   "Substring" [["String" "Nat" "Nat"] 0]
   "Constructor" [["Name" "Expr"] 0]
   "InductiveType" [["Name" "Expr" "List:Constructor"] 0]
   "GroupTail" [["Nat" "List:InductiveType"] 0]
   "GroupInputs" [["List:Name" "GroupTail"] 0]
   "ReplayPackets" [["Array:GroupInputs" "Array:Declaration"] 0]})
(def info ["AxiomVal" "DefinitionVal" "TheoremVal" "OpaqueVal" "QuotVal" "InductiveVal" "ConstructorVal" "RecursorVal"])
(def exprs [["Nat"] ["Name"] ["Name"] ["Level"] ["Name" "List:Level"] ["Expr" "Expr"]
            ["Name" "Expr" "Expr"] ["Name" "Expr" "Expr"] ["Name" "Expr" "Expr" "Expr"]
            ["Literal"] ["KVMap" "Expr"] ["Name" "Nat" "Expr"]])
(def empty-children (int-array 0))

(deftype Node [kind ^int tag ^ints children ^long scalar ^int extra ^int size atom
               ^int equality ^int payload ^int hash]
  Object
  (hashCode [_] hash)
  (equals [_ other]
    (and (instance? Node other) (= kind (.-kind ^Node other)) (= tag (.-tag ^Node other))
         (= scalar (.-scalar ^Node other)) (= extra (.-extra ^Node other)) (= size (.-size ^Node other))
         (= atom (.-atom ^Node other)) (Arrays/equals children ^ints (.-children ^Node other)))))
(deftype Store [^ArrayList nodes ^HashMap raw ^HashMap equal ^purelib.artifacts.names.Pool names])
(deftype Decoder [^purelib.artifacts.bytes.Parts parts ^Store store ^HashMap cache ^HashSet active])

(defn store ^Store
  ([] (store (names/pool)))
  ([pool] (Store. (ArrayList.) (HashMap.) (HashMap.) pool)))
(defn decoder ^Decoder [parts store] (Decoder. parts store (HashMap.) (HashSet.)))
(defn node ^Node [^Store s id] (.get ^ArrayList (.-nodes s) (int id)))
(defn child [^Node n i] (aget ^ints (.-children n) (int i)))
(defn scalar-byte [^Node n i]
  (if (= i 8) (.-extra n) (bit-and 255 (unsigned-bit-shift-right (.-scalar n) (* i 8)))))
(defn observe-name [^Store s id]
  (let [^Node n (node s id)]
    (b/require! (= "Name" (.-kind n)) "expected decoded Name")
    (names/value (.-names s) (if (zero? (.-tag n)) 1723 (.-scalar n)) (.-payload n))))

(defn substring-equality [^String text start stop]
  (let [data (.getBytes text java.nio.charset.StandardCharsets/UTF_8) n (alength data)
        valid? #(and (<= % n) (or (= % n) (not= 128 (bit-and 192 (aget data (int %))))))
        from (if (valid? start) (int start) n) to (if (valid? stop) (int stop) n)]
    (if (>= from to) "" (b/utf8 (Arrays/copyOfRange data from to)))))

(defn raw-key [kind tag ^ints children scalar extra size atom equality payload]
  (let [t (int tag)
        sc (long scalar)
        ex (int extra)
        sz (int size)
        h (int (hash kind))
        h (unchecked-add-int (unchecked-multiply-int 31 h) t)
        h (unchecked-add-int (unchecked-multiply-int 31 h) (Long/hashCode sc))
        h (unchecked-add-int (unchecked-multiply-int 31 h) ex)
        h (unchecked-add-int (unchecked-multiply-int 31 h) sz)
        h (unchecked-add-int (unchecked-multiply-int 31 h) (int (hash atom)))
        h (unchecked-add-int (unchecked-multiply-int 31 h) (Arrays/hashCode children))]
    (Node. kind t children sc ex sz atom (int equality) (int payload) h)))

(defn intern!
  "Retain exact scalar bytes while assigning the separate pinned equality identity."
  [^Store s kind tag ^ints children scalar extra size atom]
  (let [raw (raw-key kind tag children scalar extra size atom -1 -1)
        ^HashMap raw-map (.-raw s) ^HashMap equal-map (.-equal s) ^ArrayList nodes (.-nodes s)]
    (if-some [id (.get raw-map raw)] id
      (let [cn (alength children)
            eq-children (if (zero? cn)
                          empty-children
                          (let [arr (int-array cn)]
                            (loop [i 0]
                              (when (< i cn)
                                (aset arr i (.-equality (node s (aget children i))))
                                (recur (unchecked-inc-int i))))
                            arr))
            payload (if (= kind "Name")
                      (if (zero? tag) 0
                        (names/intern! (.-names s) (.-payload (node s (aget ^ints children 0))) tag
                                       (.-atom (node s (aget ^ints children 1))))) -1)
            eq-atom (cond (= kind "Name") payload
                          (= kind "Substring") (apply substring-equality (map #(.-atom (node s %)) children))
                          :else atom)
            eq-children (cond (#{"Name" "Substring"} kind) empty-children
                              (and (= kind "Syntax") (pos? tag)) (Arrays/copyOfRange ^ints eq-children 1 (alength ^ints eq-children))
                              :else eq-children)
            eq-scalar (if (#{"Expr" "Level"} kind) (bit-and scalar 0xffffffff) scalar)
            eq-key (raw-key kind tag eq-children eq-scalar extra size eq-atom -1 -1)
            equality (if-some [id (.get equal-map eq-key)] id
                         (let [id (int (.size equal-map))] (.put equal-map eq-key id) id))
            id (int (.size nodes))
            n (raw-key kind tag children scalar extra size atom equality payload)]
        (b/require! (< id Integer/MAX_VALUE) "decoded arena exceeds indexed node capacity")
        (.add nodes n) (.put raw-map n id) id))))

(defn integer-value [^Decoder d pointer signed?]
  (if (odd? pointer)
    (let [value (unsigned-bit-shift-right pointer 1)]
      (if signed? (unchecked-int (bit-and value 0xffffffff)) value))
    (let [[^purelib.artifacts.bytes.Region r offset] (b/locate (.-parts d) pointer)
          alloc (b/number-at r (+ offset 8) 4) signed (b/number-at r (+ offset 12) 4)
          limbs (Math/abs (long signed)) size (+ 24 (* 8 limbs))]
      (b/require! (and (zero? (b/number-at r offset 4)) (zero? (b/u8 r (+ offset 6)))
                       (= 250 (b/u8 r (+ offset 7))) (or signed? (not (neg? signed)))
                       (= alloc limbs) (= (b/u64 r (+ offset 16)) (unchecked-add (long pointer) 24))
                       (= (b/number-at r (+ offset 4) 2) (bit-and size 65535))) "invalid compact GMP integer")
      (let [data (b/bytes r (+ offset 24) (* 8 limbs))]
        (b/require! (or (zero? limbs) (not (zero? (b/u64 r (+ offset 24 (* 8 (dec limbs)))))))
                    "noncanonical compact GMP integer")
        (let [value (BigInteger. 1 (byte-array (reverse data))) value (if (neg? signed) (.negate value) value)]
          (if (< (.bitLength value) 63) (.longValue value) (bigint value)))))))

(defn constructor [^Decoder d pointer tag types size]
  (let [[r offset pointers] (b/ctor (.-parts d) pointer tag (count types) size)
        scalar (reduce (fn [value i] (bit-or value (bit-shift-left (long (b/u8 r (+ offset i))) (* 8 i))))
                       0 (range (min size 8)))
        extra (if (> size 8) (b/u8 r (+ offset 8)) 0)]
    [tag (mapv vector types pointers) scalar extra size nil]))

(defn descriptor [^Decoder d kind pointer]
  (cond
    (= kind "Nat") [0 [] 0 0 0 (integer-value d pointer false)]
    (= kind "Int") [0 [] 0 0 0 (integer-value d pointer true)]
    (= kind "String") [0 [] 0 0 0 (b/string-value (.-parts d) pointer false)]
    (= kind "KVMap") [0 [["List:Pair:Name:DataValue" pointer]] 0 0 0 nil]
    (= kind "Bool") (do (b/require! (#{1 3} pointer) "invalid Bool scalar") [ (bit-shift-right pointer 1) [] 0 0 0 (= pointer 3)])
    (.startsWith ^String kind "List:") (if (= pointer 1) [0 [] 0 0 0 nil]
                                          (constructor d pointer 1 [(.substring ^String kind 5) kind] 0))
    (.startsWith ^String kind "Array:") [0 (mapv #(vector (.substring ^String kind 6) %) (b/array-pointers (.-parts d) pointer)) 0 0 0 nil]
    (= kind "Pair:Name:DataValue") (constructor d pointer 0 ["Name" "DataValue"] 0)
    (and (#{"Name" "Level" "Syntax"} kind) (= pointer 1)) [0 [] 0 0 0 nil]
    (and (= kind "SourceInfo") (= pointer 5)) [2 [] 0 0 0 nil]
    (and (= kind "Declaration") (= pointer 9)) [4 [] 0 0 0 nil]
    (and (= kind "Hints") (#{1 3} pointer)) [(bit-shift-right pointer 1) [] 0 0 0 nil]
    :else
    (let [[r offset] (b/locate (.-parts d) pointer) tag (int (b/u8 r (+ offset 7)))
          [types size]
          (case kind
            "Name" (case tag 1 [["Name" "String"] 8] 2 [["Name" "Nat"] 8] nil)
            "Level" (when-let [types ({1 ["Level"] 2 ["Level" "Level"] 3 ["Level" "Level"] 4 ["Name"] 5 ["Name"]} tag)] [types 8])
            "Expr" (when (< tag (count exprs)) [(nth exprs tag) (if (#{6 7 8} tag) 9 8)])
            "Literal" (case tag 0 [["Nat"] 0] 1 [["String"] 0] nil)
            "ConstantInfo" (when (< tag (count info)) [[(nth info tag)] 0])
            "Declaration" ({0 [["AxiomVal"] 0] 1 [["DefinitionVal"] 0] 2 [["TheoremVal"] 0]
                           3 [["OpaqueVal"] 0] 5 [["List:DefinitionVal"] 0] 6 [["List:Name" "Nat" "List:InductiveType"] 1]} tag)
            "Hints" (when (= tag 2) [[] 4])
            "DataValue" (when-let [types ({0 ["String"] 1 [] 2 ["Name"] 3 ["Nat"] 4 ["Int"] 5 ["Syntax"]} tag)] [types (if (= tag 1) 1 0)])
            "Syntax" (when-let [types ({1 ["SourceInfo" "Name" "Array:Syntax"] 2 ["SourceInfo" "String"]
                                       3 ["SourceInfo" "Substring" "Name" "List:Preresolved"]} tag)] [types 0])
            "SourceInfo" (case tag 0 [["Substring" "Nat" "Substring" "Nat"] 0] 1 [["Nat" "Nat"] 1] nil)
            "Preresolved" (case tag 0 [["Name"] 0] 1 [["Name" "List:String"] 0] nil)
            (when (zero? tag) (get records kind)))]
      (b/require! types (str "unrecognized typed constructor: " kind "/" tag))
      (let [result (constructor d pointer tag types size) [_ _ scalar extra] result
            byte-at #(if (= % 8) extra (bit-and 255 (unsigned-bit-shift-right scalar (* 8 %))))
            positions (case kind "AxiomVal" [0] "OpaqueVal" [0] "InductiveVal" [0 1 2]
                            "ConstructorVal" [0] "RecursorVal" [0 1]
                            "SourceInfo" (if (= tag 1) [0] []) "DataValue" (if (= tag 1) [0] [])
                            "Expr" (if (= tag 8) [8] []) [])]
        (b/require! (every? #(#{0 1} (byte-at %)) positions) "invalid scalar Bool")
        (b/require! (not (or (and (= kind "Declaration") (= tag 6) (> scalar 1))
                             (and (= kind "Expr") (#{6 7} tag) (> extra 3))
                             (and (= kind "DefinitionVal") (> scalar 2))
                             (and (= kind "QuotVal") (> scalar 3)))) "invalid typed scalar discriminator")
        result))))

(defn decode
  "Decode a finite DAG without recursion, preserving pointer-local cache ownership."
  [^Decoder d kind pointer]
  (let [root [kind pointer] tasks (ArrayDeque.) ^HashMap cache (.-cache d)
        ^HashSet active (.-active d) ^Store store (.-store d)]
    (.push tasks [root nil])
    (while (not (.isEmpty tasks))
      (let [[key description] (.pop tasks)]
        (when-not (.containsKey cache key)
          (if (nil? description)
            (do (b/require! (not (.contains active key)) "cyclic typed compact object graph")
                (let [desc (descriptor d (first key) (second key))]
                  (.add active key) (.push tasks [key desc])
                  (doseq [request (rseq (second desc))]
                    (when-not (.containsKey cache request) (.push tasks [request nil])))))
            (let [[tag requests scalar extra size atom] description
                  children (if (empty? requests) empty-children (int-array (map #(.get cache %) requests)))
                  id (intern! store (first key) tag children scalar extra size atom)]
              (.put cache key id) (.remove active key))))))
    (.get cache root)))

(defn list-items [store id]
  (loop [id id result []]
    (let [n (node store id)]
      (if (= 1 (.-tag n)) (recur (child n 1) (conj result (child n 0))) result))))
(defn release! [^Store s]
  (.clear ^ArrayList (.-nodes s)) (.clear ^HashMap (.-raw s)) (.clear ^HashMap (.-equal s)))
