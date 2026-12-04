(ns purelib.artifacts.bytes
  "Checked, bounded reads of the pinned compact artifact format."
  (:refer-clojure :exclude [bytes])
  (:require [purelib.artifacts.compact-header :as compact] [purelib.file-input :as file] [purelib.validation :as validation])
  (:import [java.io FileInputStream RandomAccessFile]
           [java.math BigInteger]
           [java.nio ByteBuffer ByteOrder]
           [java.nio.charset StandardCharsets]
           [java.nio.file Path]
           [java.security MessageDigest]
           [java.util Arrays HexFormat LinkedHashMap]))

(set! *warn-on-reflection* true)

(def ^String version "4.37.0-rc1")
(def ^String revision "0b77e12952ad39077d80d8bd6b66d601f225c321")

(def ^:private compiler-headers
  {2 ["4.32.2" "f3b06c705e6c85f5314019d5d3baab0fec5b580c"]
   4 [version revision]})

(defn compiler-revision
  "Return the supported compiler revision for a compact artifact format."
  [format]
  (second (compiler-headers format)))

(def page-size 65536)
(def ^"[Ljava.nio.file.LinkOption;" no-links file/no-links)
(def require! validation/require!)
(defn path ^Path [value] (file/path value))
(def identity-of file/identity-of)

(defn- hash-and-first-page [^Path file]
  (let [digest (MessageDigest/getInstance "SHA-256")
        buffer (byte-array page-size)]
    (with-open [input (FileInputStream. (.toFile file))]
      (let [first-read (loop [filled 0]
                         (if (= filled page-size)
                           filled
                           (let [n (.read input buffer filled (- page-size filled))]
                             (if (pos? n)
                               (recur (+ filled n))
                               filled))))
            page0 (when (pos? first-read)
                    (let [arr (if (= first-read page-size) (aclone buffer) (Arrays/copyOf buffer (int first-read)))]
                      (.update digest arr 0 first-read)
                      arr))]
        (when (= first-read page-size)
          (loop []
            (let [n (.read input buffer)]
              (when (pos? n)
                (.update digest buffer 0 n)
                (recur)))))
        [(.formatHex (HexFormat/of) (.digest digest)) page0]))))

(defn file-sha [^Path file]
  (first (hash-and-first-page file)))

(deftype PageCache [^LinkedHashMap pages ^long capacity counter])
(deftype Region [^Path path identity ^long size ^long base ^long root ^long format ^long first-object ^long data-end ^String sha
                 ^long ordinal ^PageCache cache])
(deftype Parts [^java.util.ArrayList regions ^java.util.HashMap names])

(defn page-cache
  "Keep at most the requested byte budget in immutable read buffers."
  ([] (page-cache (* 128 1024 1024)))
  ([budget] (PageCache. (LinkedHashMap. 16 0.75 true) (max 1 (quot budget page-size)) (volatile! 0))))

(defn verify! [^Region r]
  (require! (= (.-identity r) (identity-of (.-path r)))
            (str "artifact changed: " (.-path r))))

(defn retained-region
  "Reuse an unchanged region observation with a reader's separate mutable page cache.

  Assigns a fresh ordinal in the receiving page cache so retained regions can
  safely coexist with newly opened regions in the same cache."
  [^PageCache cache ^Region observed]
  (verify! observed)
  (Region. (.-path observed) (.-identity observed) (.-size observed)
           (.-base observed) (.-root observed) (.-format observed)
           (.-first-object observed) (.-data-end observed) (.-sha observed)
           (vswap! (.-counter cache) inc) cache))

(defn check! [^Region r offset size]
  (require! (and (<= 0 offset) (<= 0 size) (<= offset (- (.-data-end r) size)))
            (str "out-of-bounds artifact bytes: " (.-path r))))

(defn page ^ByteBuffer [^Region r number]
  (let [^PageCache cache (.-cache r) ^LinkedHashMap pages (.-pages cache)
        key (bit-or (bit-shift-left (.-ordinal r) 32) (long number))]
    (or (.get pages key)
        (let [offset (* number page-size) n (min page-size (- (.-size r) offset))
              data (byte-array n)]
          (verify! r)
          (with-open [input (RandomAccessFile. (.toFile ^Path (.-path r)) "r")]
            (.seek input offset) (.readFully input data))
          (verify! r)
          (when (>= (.size pages) (.-capacity cache))
            (let [iterator (.iterator (.keySet pages))] (.next iterator) (.remove iterator)))
          (let [buffer (doto (ByteBuffer/wrap data) (.order ByteOrder/LITTLE_ENDIAN))]
            (.put pages key buffer) buffer)))))

(defn bytes ^bytes [^Region r offset n]
  (check! r offset n)
  (require! (<= n Integer/MAX_VALUE) "requested artifact slice exceeds JVM array capacity")
  (let [out (byte-array n)]
    (loop [offset (long offset) written 0]
      (when (< written n)
        (let [^ByteBuffer buffer (page r (quot offset page-size)) at (int (rem offset page-size))
              amount (int (min (- n written) (- (.limit buffer) at)))]
          (System/arraycopy (.array buffer) at out written amount)
          (recur (+ offset amount) (+ written amount)))))
    out))

(defn u8 [^Region r offset]
  (check! r offset 1)
  (bit-and 255 (.get (page r (quot offset page-size)) (int (rem offset page-size)))))

(defn number-at [^Region r offset n]
  (check! r offset n)
  (let [at (int (rem offset page-size))
        ^ByteBuffer buffer (if (<= (+ at n) page-size) (page r (quot offset page-size))
                             (doto (ByteBuffer/wrap (bytes r offset n)) (.order ByteOrder/LITTLE_ENDIAN)))
        at (if (<= (+ at n) page-size) at 0)]
    (case (int n) 2 (bit-and 65535 (.getShort buffer at))
          4 (.getInt buffer at) 8 (.getLong buffer at))))

(defn u64 [r offset] (number-at r offset 8))
(defn unsigned-big ^BigInteger [value]
  (if (neg? (long value)) (.setBit (BigInteger/valueOf (bit-and value Long/MAX_VALUE)) 63)
      (BigInteger/valueOf (long value))))
(defn unsigned-text [value] (Long/toUnsignedString (long value)))

(defn open-region
  "Hash complete bytes and validate the exact compiler/header before exposing saved offsets."
  [^PageCache cache filename]
  (let [file (path filename) before (identity-of file) size (long (nth before 2))
        [sha page0] (hash-and-first-page file)
        ordinal (vswap! (.-counter cache) inc)
        temporary (Region. file before size 0 0 0 0 size sha ordinal cache)]
    (verify! temporary)
    (require! (>= size 96) "truncated compact artifact header")
    (when page0
      (let [^LinkedHashMap pages (.-pages cache)
            key (bit-shift-left (long ordinal) 32)]
        (when (>= (.size pages) (.-capacity cache))
          (let [iterator (.iterator (.keySet pages))] (.next iterator) (.remove iterator)))
        (.put pages key (doto (ByteBuffer/wrap page0) (.order ByteOrder/LITTLE_ENDIAN)))))
    (let [{:keys [format base root first-object data-end]}
          (compact/read! size #(doto (ByteBuffer/wrap (bytes temporary %1 %2)) (.order ByteOrder/LITTLE_ENDIAN)))
          [compiler-version compiler-revision] (compiler-headers format)
          header (bytes temporary 0 80)
          expected (byte-array 73)]
      (System/arraycopy (.getBytes ^String compiler-version StandardCharsets/UTF_8) 0 expected 0 (count compiler-version))
      (System/arraycopy (.getBytes ^String compiler-revision StandardCharsets/UTF_8) 0 expected 33 40)
      (require! (Arrays/equals expected (Arrays/copyOfRange header 7 80)) "compiler revision mismatch or unsupported compact format")
      (require! (and (zero? (bit-and base 65535))
                     (<= (.compareTo (.add (unsigned-big base) (BigInteger/valueOf size))
                                     (.shiftLeft BigInteger/ONE 64)) 0)) "invalid saved region bounds")
      (Region. file before size base root format first-object data-end sha ordinal cache))))

(defn parts [] (Parts. (java.util.ArrayList.) (java.util.HashMap.)))
(defn attach-region! [^Parts p ^Region r]
  (let [start (unsigned-big (.-base r)) end (.add start (BigInteger/valueOf (.-size r)))]
    (doseq [^Region old (.-regions p)]
      (require! (= (.-format old) (.-format r)) "mixed compact artifact formats")
      (let [other (unsigned-big (.-base old)) other-end (.add other (BigInteger/valueOf (.-size old)))]
        (require! (not (and (neg? (.compareTo start other-end)) (neg? (.compareTo other end))))
                  "overlapping saved region addresses"))))
  (.add ^java.util.ArrayList (.-regions p) r) r)
(defn add-region! [^Parts p cache filename] (attach-region! p (open-region cache filename)))

(defn locate [^Parts p ^long pointer]
  (require! (zero? (bit-and pointer 7)) "expected aligned saved object pointer")
  (let [^java.util.ArrayList regions (.-regions p)
        n (.size regions)]
    (loop [i 0]
      (if (< i n)
        (let [^Region r (.get regions i)
              offset (unchecked-subtract pointer (.-base r))]
          (if (and (not (neg? (Long/compareUnsigned pointer (.-base r))))
                   (<= (.-first-object r) offset)
                   (<= offset (- (.-data-end r) 8)))
            [r offset]
            (recur (unchecked-inc-int i))))
        (throw (ex-info "unresolved saved object pointer" {:pointer (unsigned-text pointer)}))))))

(defn- read-u64-vec [^Region r ^long start ^long n]
  (if (zero? n)
    []
    (let [total (* 8 n)]
      (check! r start total)
      (let [first-page (quot start page-size)
            at (int (rem start page-size))]
        (if (<= (+ at total) page-size)
          (let [^ByteBuffer buf (page r first-page)]
            (loop [i 0 off at acc (transient [])]
              (if (< i n)
                (recur (unchecked-inc-int i) (unchecked-add-int off 8) (conj! acc (.getLong buf off)))
                (persistent! acc))))
          (loop [i 0 off start acc (transient [])]
            (if (< i n)
              (recur (unchecked-inc-int i) (unchecked-add off 8) (conj! acc (u64 r off)))
              (persistent! acc))))))))

(defn ctor
  "Validate a constructor's exact tag, pointer arity, padded size and scalar span."
  [p pointer tag count scalar-size]
  (let [[^Region r ^long offset] (locate p pointer) actual-size (number-at r (+ offset 4) 2)
        expected (* 8 (quot (+ 8 (* 8 count) scalar-size 7) 8))]
    (require! (and (zero? (number-at r offset 4)) (= actual-size expected)
                   (= count (u8 r (+ offset 6))) (= tag (u8 r (+ offset 7)))) "wrong compact constructor shape")
    (check! r offset expected)
    [r (+ offset 8 (* 8 count)) (read-u64-vec r (+ offset 8) count)]))

(defn module-data [parts ^Region region]
  (ctor parts (.-root region) 0 (compact/module-fields (.-format region)) 1))

(defn array-pointers [p pointer]
  (let [[^Region r ^long offset] (locate p pointer) n (u64 r (+ offset 8)) cap (u64 r (+ offset 16))]
    (require! (and (= (u64 r offset) (unchecked-long 0xf600000100000000))
                   (= n cap) (<= 0 n Integer/MAX_VALUE)) "invalid compact array header/capacity")
    (read-u64-vec r (+ offset 24) n)))

(def utf8 file/utf8)

(def read-text file/read-text)

(defn string-value [p pointer import-name?]
  (let [[^Region r offset] (locate p pointer) n (u64 r (+ offset 8)) cap (u64 r (+ offset 16))
        length (u64 r (+ offset 24))]
    (require! (and (= (u64 r offset) (unchecked-long 0xf900000100000000)) (= n cap) (pos? n))
              "invalid compact string header/capacity")
    (let [raw (bytes r (+ offset 32) n)]
      (require! (zero? (aget raw (dec (alength raw)))) "invalid string terminator")
      (let [data (Arrays/copyOf raw (dec (alength raw))) ^String text (utf8 data)]
        (require! (and (= length (.codePointCount text 0 (.length text)))
                       (or (not import-name?) (not (some zero? data)))) "invalid string length/import name")
        text))))
