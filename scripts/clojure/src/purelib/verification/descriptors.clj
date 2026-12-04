(ns purelib.verification.descriptors
  "Private Linux descriptor transport; compiler policy belongs to verification.module."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.verification.linux :as linux])
  (:import [java.lang.foreign Arena MemorySegment ValueLayout]
           [java.nio ByteBuffer ByteOrder] [java.nio.charset StandardCharsets CodingErrorAction]))

(set! *warn-on-reflection* true)

(def ^:private api
  (delay {:socket (linux/bind "socket" ValueLayout/JAVA_INT (repeat 3 ValueLayout/JAVA_INT))
          :bind (linux/bind "bind" ValueLayout/JAVA_INT [ValueLayout/JAVA_INT ValueLayout/ADDRESS ValueLayout/JAVA_INT])
          :listen (linux/bind "listen" ValueLayout/JAVA_INT [ValueLayout/JAVA_INT ValueLayout/JAVA_INT])
          :accept (linux/bind "accept4" ValueLayout/JAVA_INT [ValueLayout/JAVA_INT ValueLayout/ADDRESS ValueLayout/ADDRESS ValueLayout/JAVA_INT])
          :poll (linux/bind "poll" ValueLayout/JAVA_INT [ValueLayout/ADDRESS ValueLayout/JAVA_LONG ValueLayout/JAVA_INT])
          :recvmsg (linux/bind "recvmsg" ValueLayout/JAVA_LONG [ValueLayout/JAVA_INT ValueLayout/ADDRESS ValueLayout/JAVA_INT])
          :recv (linux/bind "recv" ValueLayout/JAVA_LONG [ValueLayout/JAVA_INT ValueLayout/ADDRESS ValueLayout/JAVA_LONG ValueLayout/JAVA_INT])
          :send (linux/bind "send" ValueLayout/JAVA_LONG [ValueLayout/JAVA_INT ValueLayout/ADDRESS ValueLayout/JAVA_LONG ValueLayout/JAVA_INT])}))
(defn- call [key arguments] (linux/call (get @api key) arguments))
(defn validate-abi!
  "Check the transport layouts measured by the client built against this installed libc."
  [abi]
  (b/require! (= {:iovec-size 16 :msghdr-size 56 :cmsghdr-size 16 :iov-offset 16 :control-offset 32 :flags-offset 48}
                 (select-keys abi [:iovec-size :msghdr-size :cmsghdr-size :iov-offset :control-offset :flags-offset]))
              "unsupported native descriptor transport ABI")
  (b/require! (and (integer? (:file-actions-size abi)) (<= 1 (:file-actions-size abi) 65536)
                   (#{1 2 4 8 16} (:file-actions-align abi))) "unsupported native spawn file-action ABI") abi)
(defn listener!
  "Listen in a caller-owned private directory, with close-on-exec on every descriptor."
  [path]
  (let [bytes (.getBytes (str path) StandardCharsets/UTF_8)
        _ (b/require! (< 0 (alength bytes) 108) "module worker socket path is too long")
        [fd errno] (call :socket [(int 1) (int (bit-or 1 2048 524288)) (int 0)])]
    (b/require! (not (neg? fd)) (str "cannot create module worker socket: errno " errno))
    (try
      (with-open [arena (Arena/ofConfined)]
        (let [address (.allocate arena 110 2)]
          (.set address ValueLayout/JAVA_SHORT 0 (short 1))
          (MemorySegment/copy bytes 0 address ValueLayout/JAVA_BYTE 2 (alength bytes))
          (doseq [[result errno] [(call :bind [(int fd) address (int 110)]) (call :listen [(int fd) (int 128)])]]
            (b/require! (zero? result) (str "cannot listen for module invocations: errno " errno))))) fd
      (catch Throwable error (linux/close! fd) (throw error)))))
(defn accept!
  "Accept an available client without blocking the worker's lifecycle loop."
  [fd]
  (let [[client errno] (call :accept [(int fd) MemorySegment/NULL MemorySegment/NULL (int (bit-or 2048 524288))])]
    (cond (not (neg? client)) client (#{4 11} errno) nil
          :else (throw (ex-info (str "cannot accept module client: errno " errno) {})))))
(defn- await! [fd writing? deadline]
  (with-open [arena (Arena/ofConfined)]
    (let [poll (.allocate arena 8 4)]
      (.set poll ValueLayout/JAVA_INT 0 (int fd))
      (.set poll ValueLayout/JAVA_SHORT 4 (short (if writing? 4 1)))
      (loop []
        (b/require! (< (System/nanoTime) deadline) "incomplete module transport frame")
        (let [[result errno] (call :poll [poll (long 1) (int 100)])]
          (cond (pos? result) true
                (or (zero? result) (= errno 4)) (recur)
                :else (throw (ex-info (str "cannot wait for module client: errno " errno) {}))))))))
(defn- receive-bytes! [fd length deadline]
  (with-open [arena (Arena/ofConfined)]
    (let [buffer (.allocate arena (long length) 1)]
      (loop [offset 0]
        (if (= offset length) (.toArray buffer ValueLayout/JAVA_BYTE)
          (do (await! fd false deadline)
              (let [[n errno] (call :recv [(int fd) (.asSlice buffer (long offset)) (long (- length offset)) (int 0)])]
                (cond (pos? n) (recur (long (+ offset (long n))))
                      (and (neg? n) (#{4 11} errno)) (recur offset)
                      :else (throw (ex-info "module client closed an incomplete request" {:client-closed true}))))))))))
(defn write!
  "Send bounded protocol bytes or diagnostics without changing the descriptor's flags."
  [fd ^bytes bytes]
  (with-open [arena (Arena/ofConfined)]
    (let [buffer (.allocateFrom arena ValueLayout/JAVA_BYTE bytes) deadline (+ (System/nanoTime) 10000000000)]
      (loop [offset 0]
        (when (< offset (alength bytes))
          (await! fd true deadline)
          (let [[n errno] (call :send [(int fd) (.asSlice buffer (long offset)) (long (- (alength bytes) offset)) (int (bit-or 64 16384))])]
            (cond (pos? n) (recur (long (+ offset (long n))))
                  (and (neg? n) (#{4 11} errno)) (recur offset)
                  :else (throw (ex-info (str "cannot write module client response: errno " errno)
                                       {:client-closed (boolean (#{32 104} errno))})))))))))
(defn reply!
  ([fd code] (reply! fd code ""))
  ([fd code diagnostics]
   (let [bytes (.getBytes ^String diagnostics StandardCharsets/UTF_8)]
     (b/require! (<= (alength bytes) 65536) "module diagnostics exceed transport bounds")
     (write! fd (.array (doto (ByteBuffer/allocate 8) (.order ByteOrder/BIG_ENDIAN) (.putInt (int code)) (.putInt (alength bytes)))))
     (when (pos? (alength bytes)) (write! fd bytes)))))
(defn cancelled?
  "A closed client or a cancellation byte revokes the current invocation."
  [fd]
  (with-open [arena (Arena/ofConfined)]
    (let [byte (.allocate arena 1 1) [n errno] (call :recv [(int fd) byte (long 1) (int (bit-or 2 64))])]
      (not (and (neg? n) (#{4 11} errno))))))
(defn close-descriptors! [descriptors]
  (doseq [fd (remove nil? descriptors)] (linux/close! fd)))
(defn receive!
  "Receive exact stdio and a bounded NUL-delimited invocation; declined admission returns nil.

  Environment bytes remain transient and are never written to receipts or logs.
  All received descriptors are closed on malformed or truncated requests."
  [fd]
  (let [owned (volatile! []) deadline (+ (System/nanoTime) 10000000000)]
    (try
      (with-open [arena (Arena/ofConfined)]
        (let [byte (.allocate arena 1 1) iovec (.allocate arena 16 8) control (.allocate arena 1040 8) message (.allocate arena 56 8)
              _ (.set iovec ValueLayout/ADDRESS 0 byte) _ (.set iovec ValueLayout/JAVA_LONG 8 (long 1))
              _ (.set message ValueLayout/ADDRESS 16 iovec) _ (.set message ValueLayout/JAVA_LONG 24 (long 1))
              _ (.set message ValueLayout/ADDRESS 32 control) _ (.set message ValueLayout/JAVA_LONG 40 (long 1040))
              [n errno] (loop []
                          (await! fd false deadline)
                          (let [[n errno :as result] (call :recvmsg [(int fd) message (int 1073741824)])]
                            (if (and (neg? n) (#{4 11} errno)) (recur) result)))
              size (.get message ValueLayout/JAVA_LONG 40)]
          (when (pos? n)
            (loop [offset 0]
              (when (<= (+ offset 16) size)
                (let [length (.get control ValueLayout/JAVA_LONG (long offset))
                      level (.get control ValueLayout/JAVA_INT (long (+ offset 8))) type (.get control ValueLayout/JAVA_INT (long (+ offset 12)))]
                  (b/require! (<= 16 length (- size offset)) "malformed descriptor control message")
                  (when (and (= 1 level type) (zero? (mod (- length 16) 4)))
                    (vswap! owned into (for [position (range (+ offset 16) (+ offset length) 4)]
                                        (.get control ValueLayout/JAVA_INT (long position)))))
                  (recur (+ offset (* 8 (quot (+ length 7) 8))))))))
          (if (or (zero? n) (and (neg? n) (= 104 errno))) nil
            (do
              (b/require! (and (= 1 n) (<= 64 (.get byte ValueLayout/JAVA_BYTE 0) 71)
                               (zero? (bit-and 40 (.get message ValueLayout/JAVA_INT 48)))
                               (= (Integer/bitCount (int (bit-and 7 (.get byte ValueLayout/JAVA_BYTE 0)))) (count @owned)))
                          (str "invalid module descriptor message: errno " errno))
              (let [header (doto (ByteBuffer/wrap (receive-bytes! fd 16 deadline)) (.order ByteOrder/BIG_ENDIAN))
                    magic (.getInt header) argc (.getInt header) envc (.getInt header) length (.getInt header)
                    _ (b/require! (and (= 0x43434c31 magic) (<= 1 argc 65536) (<= 0 envc 65536) (<= 3 length 8388608)) "invalid module request bounds")
                    decoder (doto (.newDecoder StandardCharsets/UTF_8) (.onMalformedInput CodingErrorAction/REPORT) (.onUnmappableCharacter CodingErrorAction/REPORT))
                    text (str (.decode decoder (ByteBuffer/wrap (receive-bytes! fd length deadline))))
                    fields (str/split text #"\x00" -1)
                    _ (b/require! (and (= (+ 3 argc envc) (count fields)) (= "" (peek fields))) "invalid module request string inventory")
                    environment (reduce (fn [result value]
                                          (let [index (.indexOf ^String value "=")]
                                            (b/require! (pos? index) "invalid module request environment")
                                            (assoc result (subs value 0 index) (subs value (inc index)))))
                                        {} (subvec fields (+ 2 argc) (+ 2 argc envc)))]
                {:reports (fields 0) :cwd (fields 1) :command (subvec fields 2 (+ 2 argc))
                 :environment environment
                 :descriptors (let [mask (bit-and 7 (.get byte ValueLayout/JAVA_BYTE 0))]
                                (first (reduce (fn [[result pending] position]
                                                 (if (bit-test mask position) [(conj result (first pending)) (next pending)] [(conj result nil) pending]))
                                               [[] @owned] (range 3))))})))))
      (catch Throwable error (close-descriptors! @owned) (throw error)))))
