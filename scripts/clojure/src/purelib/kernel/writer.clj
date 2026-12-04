(ns purelib.kernel.writer
  "Pinned compact kernel packets with shared object relocation and bounded byte storage."
  (:require [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.artifacts.typed :as t])
  (:import [java.io OutputStream] [java.nio ByteBuffer ByteOrder]
           [java.nio.charset StandardCharsets] [java.nio.file Files OpenOption]
           [java.util Arrays HashMap HashSet]))

(set! *warn-on-reflection* true)

(defprotocol Storage
  (position [storage])
  (append! [storage raw])
  (byte-at [storage offset])
  (long-at [storage offset])
  (put-long! [storage offset value])
  (write-to! [storage output]))

(deftype Buffer [^:unsynchronized-mutable ^bytes data ^:unsynchronized-mutable ^long size]
  Storage
  (position [_] size)
  (append! [_ raw]
    (let [^bytes raw raw end (+ size (alength raw)) padded (* 8 (quot (+ end 7) 8))]
      (b/require! (<= padded (- Integer/MAX_VALUE 8)) "kernel packet exceeds JVM byte-array capacity")
      (when (> padded (alength data))
        (set! data (Arrays/copyOf data (int (min (- Integer/MAX_VALUE 8) (max padded (* 2 (alength data))))))))
      (System/arraycopy raw 0 data (int size) (alength raw))
      (let [offset size] (set! size padded) offset)))
  (byte-at [_ offset]
    (b/require! (< -1 offset size) "kernel packet read out of bounds")
    (bit-and 255 (aget data (int offset))))
  (long-at [_ offset]
    (b/require! (<= 0 offset (- size 8)) "kernel packet read out of bounds")
    (.getLong (doto (ByteBuffer/wrap data) (.order ByteOrder/LITTLE_ENDIAN)) (int offset)))
  (put-long! [_ offset value]
    (b/require! (<= 0 offset (- size 8)) "kernel packet write out of bounds")
    (.putLong (doto (ByteBuffer/wrap data) (.order ByteOrder/LITTLE_ENDIAN)) (int offset) (long value)))
  (write-to! [_ output] (.write ^OutputStream output data 0 (int size))))

(defrecord Writer [base storage memo active format])
(defn little-buffer ^ByteBuffer [n] (doto (ByteBuffer/allocate n) (.order ByteOrder/LITTLE_ENDIAN)))
(defn writer [^bytes header base]
  (b/require! (and (>= (alength header) 80) (zero? (bit-and base 65535))) "invalid synthetic packet header/base")
  (let [format (aget header 5)
        header (Arrays/copyOf header (case (int format) 2 96 4 104))
        storage (Buffer. (byte-array 4096) 0)]
    (.putLong (doto (ByteBuffer/wrap header) (.order ByteOrder/LITTLE_ENDIAN)) 80 (long base))
    (append! storage header)
    (->Writer base storage (HashMap.) (HashSet.) format)))

(defn add! [w raw] (unchecked-add (long (:base w)) (long (append! (:storage w) raw))))
(defn ctor!
  ([w tag fields] (ctor! w tag fields (byte-array 0)))
  ([w tag fields ^bytes scalar]
   (let [n (count fields) size (* 8 (quot (+ 8 (* n 8) (alength scalar) 7) 8))]
     (b/require! (and (<= 0 tag 243) (<= n 255) (<= size 65535)) "unsupported constructor bounds")
     (let [out (little-buffer size)]
       (.putInt out 0) (.putShort out (unchecked-short size)) (.put out (unchecked-byte n)) (.put out (unchecked-byte tag))
       (doseq [field fields] (.putLong out (long field)))
       (.put out scalar) (add! w (.array out))))))

(defn array! [w fields]
  (let [out (little-buffer (+ 24 (* 8 (count fields))))]
    (.putLong out (unchecked-long 0xf600000100000000))
    (.putLong out (count fields)) (.putLong out (count fields))
    (doseq [field fields] (.putLong out (long field)))
    (add! w (.array out))))

(defn list! [w items] (reduce #(ctor! w 1 [%2 %1]) 1 (reverse items)))
(defn string! [w ^String text]
  (let [raw (.getBytes text StandardCharsets/UTF_8) n (inc (alength raw)) out (little-buffer (+ 32 n))]
    (.putLong out (unchecked-long 0xf900000100000000)) (.putLong out n) (.putLong out n)
    (.putLong out (.codePointCount text 0 (.length text))) (.put out raw) (.put out (byte 0))
    (add! w (.array out))))

(defn scalar-bytes
  "Encode the full pinned cache word and an optional trailing discriminator."
  ([value] (scalar-bytes value nil))
  ([value extra]
   (let [out (little-buffer (if (nil? extra) 8 9))]
     (.putLong out (long value)) (when (some? extra) (.put out (unchecked-byte extra))) (.array out))))

(defn cached-data [w pointer]
  (let [offset (unchecked-subtract (long pointer) (long (:base w))) storage (:storage w)]
    (long-at storage (+ offset 8 (* 8 (byte-at storage (+ offset 6)))))))

(defn mix-hash [h k]
  (let [k (unchecked-multiply (long k) (long names/multiplier))
        k (bit-xor k (unsigned-bit-shift-right k 47) names/multiplier)]
    (unchecked-multiply (bit-xor (long h) k) (long names/multiplier))))

(defn natural! [w value]
  (b/require! (and (integer? value) (not (neg? value))) "negative or nonintegral serialized Nat")
  (if (<= value Long/MAX_VALUE)
    (unchecked-inc (unchecked-multiply (long value) 2))
    (let [value (.toBigInteger (bigint value)) limbs (quot (+ (.bitLength value) 63) 64)
          n (* 8 limbs) raw (.toByteArray value) out (little-buffer (+ 24 n))]
      (.putInt out 0) (.putShort out (unchecked-short (+ 24 n))) (.put out (byte 0)) (.put out (unchecked-byte 250))
      (.putInt out limbs) (.putInt out limbs)
      (.putLong out (unchecked-add (long (:base w)) (+ (position (:storage w)) 24)))
      (dotimes [i n] (.put out (if (< i (alength raw)) (aget raw (- (alength raw) 1 i)) (byte 0))))
      (add! w (.array out)))))

(defn name!
  "Construct a fresh Name with exact pinned hashes, including large numeric components."
  [w components]
  (first (reduce (fn [[prefix hash] [tag value]]
                   (b/require! (#{1 2} tag) "invalid Name component")
                   (let [hash (names/extend-hash hash tag value)]
                     [(ctor! w tag [prefix (if (= tag 1) (string! w value) (natural! w value))] (scalar-bytes hash)) hash]))
                 [1 1723] components)))

(defn description [parts pointer]
  (let [[r offset] (b/locate parts pointer) size (b/number-at r (+ offset 4) 2)
        n (b/u8 r (+ offset 6)) tag (b/u8 r (+ offset 7))]
    (b/require! (zero? (b/number-at r offset 4)) "noncompact RC")
    (cond
      (< tag 244)
      (do (b/require! (and (>= size (+ 8 (* n 8))) (zero? (rem size 8))) "invalid constructor size")
          [:ctor (b/bytes r offset size) (mapv #(b/u64 r (+ offset 8 (* 8 %))) (range n))])
      (= tag 246) [:array nil (b/array-pointers parts pointer)]
      (= tag 249)
      (do (b/string-value parts pointer false) [:raw (b/bytes r offset (+ 32 (b/u64 r (+ offset 8)))) []])
      (= tag 250)
      (let [alloc (b/number-at r (+ offset 8) 4) signed (b/number-at r (+ offset 12) 4) n (Math/abs (long signed))]
        (b/require! (and (= alloc n) (zero? (b/u8 r (+ offset 6)))
                         (= (b/u64 r (+ offset 16)) (unchecked-add (long pointer) 24)) (= size (bit-and (+ 24 (* 8 n)) 65535)))
                    "invalid GMP object")
        [:mpz (b/bytes r offset (+ 24 (* 8 n))) []])
      :else (throw (ex-info (str "unsupported serialized runtime tag " tag) {})))))

(defn clone!
  "Relocate shared compact objects iteratively, retaining all original scalar/cache bytes."
  [w parts pointer]
  (if (odd? pointer) pointer
    (let [^HashMap memo (:memo w) ^HashSet active (:active w)]
      (loop [tasks [[pointer nil]]]
        (when (seq tasks)
          (let [[current desc] (peek tasks) tasks (pop tasks) key [parts current]]
            (cond
              (.containsKey memo key) (recur tasks)
              (odd? current) (do (.put memo key current) (recur tasks))
              (nil? desc)
              (do (b/require! (.add active key) "cyclic serialized object")
                  (let [desc (description parts current) children (nth desc 2)]
                    (recur (into (conj tasks [current desc])
                                 (map #(vector % nil) (reverse (remove #(.containsKey memo [parts %]) children)))))))
              :else
              (let [[kind raw children] desc fields (mapv #(.get memo [parts %]) children)
                    result (case kind
                             :array (array! w fields)
                             :ctor (let [out (doto (ByteBuffer/wrap ^bytes raw) (.order ByteOrder/LITTLE_ENDIAN))]
                                     (doseq [[i field] (map-indexed vector fields)] (.putLong out (+ 8 (* 8 i)) (long field)))
                                     (add! w raw))
                             :mpz (do (.putLong (doto (ByteBuffer/wrap ^bytes raw) (.order ByteOrder/LITTLE_ENDIAN))
                                               16 (unchecked-add (long (:base w)) (+ (position (:storage w)) 24))) (add! w raw))
                             :raw (add! w raw))]
                (.put memo key result) (.remove active key) (recur tasks))))))
      (.get memo [parts pointer]))))

(defn probe-constant!
  "Construct the original constant at its ordered universe parameters with complete caches."
  [w ref]
  (let [^purelib.artifacts.typed.Decoder d (:decoder ref) parts (.-parts d) store (.-store d)
        _ (t/decode d "List:Name" (nth (:base ref) 1))
        [levels hashes] (loop [pointer (nth (:base ref) 1) levels [] hashes []]
                          (if (= pointer 1) [levels hashes]
                            (let [[name tail] (nth (b/ctor parts pointer 1 2 0) 2)
                                  observed (t/observe-name store (t/decode d "Name" name))
                                  hash (bit-and 0xffffffff (mix-hash 2239 (.-cached ^purelib.artifacts.names.Value observed)))
                                  level (ctor! w 4 [(clone! w parts name)] (scalar-bytes (bit-or hash (bit-shift-left 1 33))))]
                              (recur tail (conj levels level) (conj hashes hash)))))
        levels (list! w levels) list-hash (reduce mix-hash 7 hashes)
        name (clone! w parts (first (:base ref)))
        hash (bit-and 0xffffffff (mix-hash 5 (mix-hash (.-cached ^purelib.artifacts.names.Value (:key ref)) list-hash)))
        data (cond-> hash (seq hashes) (bit-or (bit-shift-left 1 43)))]
    (ctor! w 4 [name levels] (scalar-bytes data))))

(defn write! [w filename root]
  (let [path (b/path filename) storage (:storage w) format (:format w)]
    (Files/createDirectories (.getParent path) (make-array java.nio.file.attribute.FileAttribute 0))
    (if (= 2 format)
      (put-long! storage 88 root)
      (do (put-long! storage 88 (- (position storage) 96))
          (put-long! storage 96 root)))
    (with-open [out (Files/newOutputStream path (make-array OpenOption 0))]
      (write-to! storage out)
      (when (= 4 format) (.write out (byte-array 8))))
    path))
