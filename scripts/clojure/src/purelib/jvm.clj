(ns purelib.jvm
  "Launch child Clojure commands with the current checked JVM and absolute classpath."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b])
  (:import [java.io File] [java.nio.file Paths] [java.time Duration]
           [java.util.concurrent Executors ThreadFactory]))

(set! *warn-on-reflection* true)

(def path-separator-pattern
  "Precompiled regex matching the platform File/pathSeparator."
  (re-pattern (java.util.regex.Pattern/quote File/pathSeparator)))

(defn classpath-entries
  "Split the current JVM classpath on File/pathSeparator."
  ([] (str/split (System/getProperty "java.class.path") path-separator-pattern))
  ([limit] (str/split (System/getProperty "java.class.path") path-separator-pattern limit)))

(defn absolute-classpath
  "Return the current JVM classpath with every entry normalized to an absolute path."
  []
  (str/join File/pathSeparator
            (map #(str (.normalize (.toAbsolutePath (Paths/get ^String % (make-array String 0)))))
                 (classpath-entries -1))))

(defn command
  "Build an argument vector, retaining explicit heap and processor budgets."
  ([arguments] (command {} arguments))
  ([{:keys [heap-mib cores] :or {heap-mib 1024 cores 1}} arguments]
   (b/require! (and (pos-int? heap-mib) (pos-int? cores)) "JVM heap and processor budgets must be positive integers")
   (into [(str (System/getProperty "java.home") "/bin/java") "--enable-native-access=ALL-UNNAMED"
          "-XX:-UsePerfData" "-Xms32m" (str "-Xmx" heap-mib "m") (str "-XX:ActiveProcessorCount=" cores)
          "-cp" (absolute-classpath) "clojure.main"] arguments)))

(defn with-worker-pool!
  "Run work in a bounded executor and join its workers before returning to the caller."
  [size cleanup-seconds run]
  (let [workers (atom [])
        default-factory (Executors/defaultThreadFactory)
        factory (reify ThreadFactory
                  (newThread [_ task]
                    (let [worker (.newThread default-factory task)]
                      (swap! workers conj worker)
                      worker)))
        executor (Executors/newFixedThreadPool (int size) factory)]
    (try
      (run executor)
      (finally
        (.shutdownNow executor)
        ;; Executor termination can be reported before its final thread exits.
        ;; The native stage supervisor requires the actual threads to be gone.
        (let [deadline (+ (System/nanoTime) (* cleanup-seconds 1000000000))]
          (doseq [^Thread worker @workers]
            (let [remaining (max 0 (- deadline (System/nanoTime)))]
              (b/require! (.join worker (Duration/ofNanos (long remaining)))
                          (str "JVM worker did not stop: " (.getName worker))))))))))
