(ns purelib.artifacts.names
  "Interned name prefixes with exact cached hashes and pinned component ordering."
  (:refer-clojure :exclude [compare])
  (:require [clojure.string :as string] [purelib.artifacts.bytes :as b] [purelib.unicode :as unicode])
  (:import [java.nio ByteBuffer ByteOrder]
           [java.nio.charset StandardCharsets]
           [java.util.concurrent ConcurrentHashMap]
           [java.util.concurrent.atomic AtomicInteger AtomicReferenceArray]))

(set! *warn-on-reflection* true)

(deftype Payload [^int parent ^int tag atom ^int hash]
  Object
  (hashCode [_] hash)
  (equals [_ other]
    (and (instance? Payload other) (= parent (.-parent ^Payload other))
         (= tag (.-tag ^Payload other)) (= atom (.-atom ^Payload other)))))

(deftype ChunkedNodes [^AtomicReferenceArray chunks ^AtomicInteger size])

(defn- chunked-nodes []
  (let [chunks (AtomicReferenceArray. 4096)
        first-chunk (object-array 4096)]
    (aset first-chunk 0 (Payload. -1 0 nil 0))
    (.set chunks 0 first-chunk)
    (ChunkedNodes. chunks (AtomicInteger. 1))))

(defn- get-node ^Payload [^ChunkedNodes nodes ^long id]
  (let [chunk-idx (int (unsigned-bit-shift-right id 12))
        slot (int (bit-and id 4095))
        ^AtomicReferenceArray chunks (.-chunks nodes)]
    (aget ^objects (.get chunks chunk-idx) slot)))

(defn- add-node! [^ChunkedNodes nodes ^Payload payload]
  (let [^AtomicInteger sz (.-size nodes)
        id (.get sz)
        chunk-idx (int (unsigned-bit-shift-right id 12))
        slot (int (bit-and id 4095))
        ^AtomicReferenceArray chunks (.-chunks nodes)
        chunk (or (.get chunks chunk-idx)
                  (let [fresh (object-array 4096)]
                    (.set chunks chunk-idx fresh)
                    fresh))]
    (aset ^objects chunk slot payload)
    (.set sz (unchecked-inc-int id))
    id))

(deftype Pool [^ChunkedNodes nodes ^ConcurrentHashMap interned ^ConcurrentHashMap components])
(deftype Value [^Pool pool ^long cached ^int payload]
  Object
  (hashCode [_] (unchecked-int (bit-xor cached (unsigned-bit-shift-right cached 32) payload)))
  (equals [_ other]
    (and (instance? Value other) (identical? pool (.-pool ^Value other))
         (= cached (.-cached ^Value other)) (= payload (.-payload ^Value other)))))

(defn pool []
  (let [nodes (chunked-nodes) components (ConcurrentHashMap.)]
    (.put components (int 0) [])
    (Pool. nodes (ConcurrentHashMap.) components)))

(defonce shared-pool (pool))

(defn intern! [^Pool pool parent tag atom]
  (let [p (int parent)
        t (int tag)
        h (unchecked-add-int (unchecked-multiply-int 31 (unchecked-add-int (unchecked-multiply-int 31 p) t)) (int (hash atom)))
        key (Payload. p t atom h)
        ^ConcurrentHashMap interned (.-interned pool)]
    (or (.get interned key)
        (locking pool
          (or (.get interned key)
              (let [id (int (add-node! (.-nodes pool) key))]
                (.put interned key id)
                id))))))

(defn value [pool cached payload] (Value. pool cached payload))
(defn leaf-string
  "Return the final string component of a Name without flattening its prefix chain, or nil."
  ^String [^Value name]
  (let [id (.-payload name)]
    (when (pos? id)
      (let [^Payload node (get-node (.-nodes ^Pool (.-pool name)) (long id))]
        (when (= 1 (.-tag node))
          (.-atom node))))))

(defn parts
  "Share persistent prefix vectors rather than flattening every full name separately."
  [^Value name]
  (let [^Pool pool (.-pool name) ^ConcurrentHashMap cache (.-components pool) ^ChunkedNodes nodes (.-nodes pool)]
    (loop [id (.-payload name) pending []]
      (if-some [prefix (.get cache (int id))]
        (reduce (fn [prefix id]
                  (let [^Payload node (get-node nodes (long id))
                        result (conj prefix [(.-tag node) (.-atom node)])]
                    (.putIfAbsent cache (int id) result) result)) prefix (rseq pending))
        (let [^Payload node (get-node nodes (long id))]
          (recur (.-parent node) (conj pending id)))))))

(def multiplier (unchecked-long 0xc6a4a7935bd1e995))
(defn string-hash [^String text]
  (let [data (.getBytes text StandardCharsets/UTF_8) n (alength data)
        buffer (doto (ByteBuffer/wrap data) (.order ByteOrder/LITTLE_ENDIAN)) whole (* 8 (quot n 8))]
    (loop [i 0 h (bit-xor 11 (unchecked-multiply (long n) (long multiplier)))]
      (if (< i whole)
        (let [k (unchecked-multiply (.getLong buffer i) (long multiplier))
              k (unchecked-multiply (bit-xor k (unsigned-bit-shift-right k 47)) (long multiplier))]
          (recur (+ i 8) (unchecked-multiply (bit-xor h k) (long multiplier))))
        (let [tail (loop [j (dec n) value 0]
                     (if (< j whole) value
                       (recur (dec j) (bit-or (bit-shift-left value 8) (bit-and 255 (aget data j))))))
              h (if (= n whole) h (unchecked-multiply (bit-xor h tail) (long multiplier)))
              h (unchecked-multiply (bit-xor h (unsigned-bit-shift-right h 47)) (long multiplier))]
          (bit-xor h (unsigned-bit-shift-right h 47)))))))

(defn extend-hash [h tag atom]
  (let [k (if (= tag 1) (string-hash atom)
              (if (> atom 18446744073709551615N) 17 (unchecked-long atom)))
        k (unchecked-multiply (long k) (long multiplier))
        k (bit-xor k (unsigned-bit-shift-right k 47) multiplier)]
    (unchecked-multiply (bit-xor (long h) k) (long multiplier))))

(defn query [^Pool pool components]
  (let [[id h] (reduce (fn [[parent h] [tag atom]]
                        [(intern! pool parent tag atom) (extend-hash h tag atom)]) [0 1723] components)]
    (value pool h id)))

(def string-compare unicode/compare-points)

(defn component-compare [[tag a] [_ c]]
  (if (= tag 1) (string-compare a c) (clojure.core/compare a c)))

(defn compare [a c]
  (let [x (parts a) y (parts c)
        tags (loop [i (dec (count x)) j (dec (count y))]
               (if (and (>= i 0) (>= j 0))
                 (if (= (first (nth x i)) (first (nth y j))) (recur (dec i) (dec j))
                   (if (= 2 (first (nth x i))) -1 1)) (clojure.core/compare i j)))]
    (if (zero? tags)
      (or (some (fn [[u v]] (let [r (component-compare u v)] (when-not (zero? r) r))) (map vector x y)) 0)
      tags)))

(defn quick-compare [^Value a ^Value c]
  (if (= a c) 0
    (let [h (Long/compareUnsigned (.-cached a) (.-cached c))]
      (if-not (zero? h) h
        (let [x (parts a) y (parts c)]
          (or (some (fn [[u v]]
                      (let [r (if (= (first u) (first v)) (component-compare u v)
                                  (if (= (first u) 2) -1 1))]
                        (when-not (zero? r) r))) (map vector (rseq x) (rseq y)))
              (clojure.core/compare (count x) (count y))))))))

(defn first? [c]
  (or (<= 97 c 122) (<= 65 c 90) (= c 95)
      (and (<= 0x3b1 c 0x3c9) (not= c 0x3bb))
      (and (<= 0x391 c 0x3a9) (not (#{0x3a0 0x3a3} c)))
      (<= 0x3ca c 0x3fb) (<= 0x1f00 c 0x1ffe) (<= 0x2100 c 0x214f)
      (<= 0x1d49c c 0x1d59f) (and (<= 0xc0 c 0xff) (not (#{0xd7 0xf7} c)))
      (<= 0x100 c 0x17f)))
(defn rest? [c]
  (or (first? c) (<= 48 c 57) (#{39 33 63 0x2c7c} c)
      (<= 0x2080 c 0x2089) (<= 0x2090 c 0x209c) (<= 0x1d62 c 0x1d6a)))

(defn parse [^String text]
  (loop [at 0 result []]
    (if (= at (.length text)) result
      (let [c (.codePointAt text at)
            [end component]
            (cond
              (= c 0xab) (let [end (.indexOf text "»" (int (inc at)))]
                           (b/require! (not (neg? end)) "unterminated quoted name")
                           [(inc end) [1 (.substring text (inc at) end)]])
              (first? c) (let [end (loop [i (+ at (Character/charCount c))]
                                    (if (and (< i (.length text)) (rest? (.codePointAt text i)))
                                      (recur (+ i (Character/charCount (.codePointAt text i)))) i))]
                           [end [1 (.substring text at end)]])
              (<= 48 c 57) (let [end (loop [i (inc at)]
                                      (if (and (< i (.length text)) (<= 48 (.codePointAt text i) 57))
                                        (recur (inc i)) i))]
                             [end [2 (bigint (.substring text at end))]])
              :else (throw (ex-info "invalid name literal" {:name text})))]
        (if (= end (.length text)) (conj result component)
          (do (b/require! (and (= (.charAt text end) \.) (< (inc end) (.length text))) "invalid name separator")
              (recur (long (inc end)) (conj result component))))))))

(defn render-parts [components]
  (if (empty? components) "[anonymous]"
    (let [last-text (some (fn [[tag value]] (when (= tag 1) value)) (rseq components))
          escape (not (or (and last-text (or (.contains ^String last-text "✝") (#{"_inaccessible" "_hyg"} last-text)))
                          (= components [[1 "_"]])
                          (and (= 1 (ffirst components)) (or (.startsWith ^String (second (first components)) "#")
                                                                           (.startsWith ^String (second (first components)) "?")))))]
      (string/join "."
        (map (fn [[tag value]]
               (if (= tag 2) (str value)
                 (let [points (.toArray (.codePoints ^String value))]
                   (if (or (not escape) (.contains ^String value "»")
                           (and (pos? (alength points)) (first? (aget points 0)) (every? rest? (rest points))))
                     value (str "«" value "»"))))) components)))))
(defn render [name] (render-parts (parts name)))
(defn encode [^Value name]
  [(b/unsigned-text (.-cached name)) (mapv (fn [[tag atom]] [tag (if (= tag 2) (str atom) atom)]) (parts name))])
