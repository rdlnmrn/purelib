(ns purelib.jobserver
  "POSIX FIFO jobserver client shared across JVM Clojure and Babashka controllers."
  (:require [clojure.string :as str])
  (:import [java.io File FileInputStream FileOutputStream IOException]))

(set! *warn-on-reflection* true)

(defn open
  "Open the inherited POSIX FIFO jobserver at `path` (or `PURELIB_JOBSERVER_FIFO`), or return nil."
  ([] (open (System/getenv "PURELIB_JOBSERVER_FIFO")))
  ([path]
   (when (and (string? path) (not (str/blank? path)))
     (let [f (File. ^String path)]
       (when (.exists f)
         (let [in (FileInputStream. f)]
           (try
             {:path path
              :in in
              :out (FileOutputStream. f)
              :write-lock (Object.)}
             (catch Throwable t
               (try (.close in) (catch IOException _ nil))
               (throw t)))))))))

(defn close!
  "Close an opened jobserver handle without releasing unreturned tokens."
  [js]
  (when js
    (try (.close ^FileInputStream (:in js)) (catch IOException _ nil))
    (try (.close ^FileOutputStream (:out js)) (catch IOException _ nil))))

(defn acquire!
  "Block until one jobserver token is acquired. Returns 1 on success (or when js is nil), 0 on EOF."
  [js]
  (if-not js
    1
    (let [b (.read ^FileInputStream (:in js))]
      (if (neg? b) 0 1))))

(defn try-acquire!
  "Non-blockingly acquire up to `max-n` jobserver tokens using O_NONBLOCK. Never blocks."
  [js max-n]
  (let [max-n (int max-n)]
    (if (or (nil? js) (<= max-n 0))
      0
      (let [avail (try (.available ^FileInputStream (:in js)) (catch IOException _ 0))]
        (if (<= avail 0)
          0
          (let [want (int (min max-n avail))
                ^java.util.List cmd ["/usr/bin/dd" (str "if=" (:path js)) (str "bs=" want)
                                     "count=1" "iflag=nonblock" "status=none"]
                pb (doto (ProcessBuilder. cmd)
                     (.redirectError (File. "/dev/null")))
                proc (.start pb)
                buf (byte-array want)]
            (try
              (with-open [s (.getInputStream proc)]
                (loop [total 0]
                  (if (>= total want)
                    total
                    (let [n (.read s buf total (- want total))]
                      (if (neg? n) total (recur (+ total n)))))))
              (finally
                (try (.waitFor proc) (catch InterruptedException _
                                       (.destroyForcibly proc)
                                       (.interrupt (Thread/currentThread))))))))))))

(defn acquire-up-to!
  "Acquire 1 blocking token followed by up to `max-n - 1` non-blocking tokens (deadlock-free)."
  [js max-n]
  (let [max-n (max 1 (int max-n))]
    (if-not js
      max-n
      (let [first-tok (acquire! js)]
        (if (zero? first-tok)
          0
          (+ first-tok (if (> max-n 1) (try-acquire! js (dec max-n)) 0)))))))

(defn release!
  "Return `n` tokens atomically to the jobserver FIFO."
  [js n]
  (let [n (int n)]
    (when (and js (pos? n))
      (let [buf (byte-array n (byte \+))]
        (locking (:write-lock js)
          (.write ^FileOutputStream (:out js) buf)
          (.flush ^FileOutputStream (:out js)))))))

(defn with-slot
  "Run zero-arg `f` while holding one jobserver token (no-op when `js` is nil)."
  [js f]
  (if-not js
    (f)
    (let [got (acquire! js)]
      (try
        (f)
        (finally
          (release! js got))))))

(defn with-slots
  "Run one-arg `(f k)` while holding `1 <= k <= max-n` jobserver tokens (deadlock-free)."
  [js max-n f]
  (if-not js
    (f max-n)
    (let [got (acquire-up-to! js max-n)]
      (try
        (f (max 1 got))
        (finally
          (release! js got))))))
