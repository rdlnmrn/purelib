(ns purelib.verification.worker
  "Reusable single-caller stage supervision, with a private bounded control stream."
  (:require [clojure.data.json :as json] [purelib.artifacts.bytes :as b]
            [purelib.compiled-graph :as transport] [purelib.verification.stage :as stage])
  (:import [java.io InputStream OutputStream ByteArrayOutputStream] [java.nio.charset StandardCharsets]
           [java.lang ProcessHandle]))

(set! *warn-on-reflection* true)

(def protocol 1)
(def frame-limit (* 1024 1024))
(defn receive!
  "Read one bounded UTF-8 JSON line, rejecting partial, oversized and duplicate-key frames."
  [^InputStream source]
  (let [buffer (ByteArrayOutputStream.)]
    (loop []
      (let [byte (.read source)]
        (cond (= -1 byte) (do (b/require! (zero? (.size buffer)) "incomplete worker control frame") nil)
              (= 10 byte) (transport/parse-json (b/utf8 (.toByteArray buffer)))
              :else (do (b/require! (< (.size buffer) frame-limit) "oversized worker control frame") (.write buffer byte) (recur)))))))
(defn send! [^OutputStream target value]
  (let [data (.getBytes (str (json/write-str value :escape-unicode false :escape-slash false) "\n") StandardCharsets/UTF_8)]
    (b/require! (<= (dec (alength data)) frame-limit) "oversized worker control frame")
    (locking target (.write target data) (.flush target))))
(defn serve!
  "Keep control descriptors out of test stdin and retain raw exits before reporting completion."
  [source target]
  (let [pid (.pid (ProcessHandle/current))]
    (stage/prepare!)
    (send! target {"event" "ready" "protocol" protocol "pid" pid})
    (loop []
      (when-let [request (receive! source)]
        (b/require! (map? request) "invalid worker control request")
        (if (= "stop" (get request "op"))
          (send! target {"event" "stopped" "protocol" protocol "pid" pid})
          (let [{:strs [op id name command cwd directory environment timeout_ms grace_ms configured_regression function]} request]
            (b/require! (and (= "run" op) (string? id) (string? name) (vector? command) (map? environment)
                             (stage/valid-stage-timeout? name timeout_ms configured_regression)) "invalid worker stage request")
            (let [operation (when function
                              (b/require! (and (string? function) (map? (get request "arguments"))) "invalid worker operation")
                              ;; The production operation has a literal owner.
                              ;; Additional operations must already be loaded by
                              ;; their worker launcher, rather than auto-loading
                              ;; an arbitrary namespace from request data.
                              (let [operation (case function
                                                "purelib.toolchain.epoch-job/execute!"
                                                (requiring-resolve 'purelib.toolchain.epoch-job/execute!)
                                                "purelib.toolchain.core-bootstrap/execute-sdk-command!"
                                                (requiring-resolve 'purelib.toolchain.core-bootstrap/execute-sdk-command!)
                                                "purelib.verification.test-runner/execute-worker!"
                                                (requiring-resolve 'purelib.verification.test-runner/execute-worker!)
                                                (find-var (symbol function)))]
                                (b/require! operation "worker operation is not loaded") operation))
                  _ (send! target {"event" "started" "id" id "pid" pid})
                  published (atom false)
                  complete! (fn [result]
                              (when (compare-and-set! published false true)
                                (send! target {"event" "complete" "id" id "pid" pid "result" result})))
                  ;; A caller may supply a Clojure operation that owns its own
                  ;; watched stage and durable result. It shares this JVM for
                  ;; subsequent jobs and the same bounded private control stream.
                  result (if function
                           (operation request complete!)
                           (stage/run! name command {:cwd cwd :directory directory :environment environment :input "/dev/null"
                                                    :output-stream (OutputStream/nullOutputStream) :timeout-ms timeout_ms
                                                    :grace-ms grace_ms :configured-regression (true? configured_regression)
                                                    :on-shutdown complete!}))]
              ;; Cancellation, timeout or residual application threads must not reuse this JVM.
              (complete! result)
              (when-not (or (get result "interrupted") (get result "timed_out") (get result "worker_exit")) (recur)))))))))
(defn -main [& arguments]
  (let [control-in System/in
        control-out System/out]
    (try
      (b/require! (empty? arguments) "stage worker takes only its private control stream")
      ;; Reserve the control stream exclusively for worker protocol frames so
      ;; in-process operations cannot accidentally corrupt stdout framing.
      (System/setOut System/err)
      (serve! control-in control-out)
      (catch Throwable error (.println System/err (str "stage worker failed: " (.getMessage error))) (System/exit 1)))))
