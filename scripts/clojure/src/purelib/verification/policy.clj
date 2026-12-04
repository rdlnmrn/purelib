(ns purelib.verification.policy
  "Whole-driver CPU affinity and measured memory budgets for completion gates."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.verification.inputs :as inputs] [purelib.verification.linux :as linux])
  (:import [java.lang.foreign Arena ValueLayout] [java.lang ProcessHandle] [java.nio.file Files Path]))

(set! *warn-on-reflection* true)

(def ^:private affinity-api
  (delay {:get (linux/bind "sched_getaffinity" ValueLayout/JAVA_INT [ValueLayout/JAVA_INT ValueLayout/JAVA_LONG ValueLayout/ADDRESS])
          :set (linux/bind "sched_setaffinity" ValueLayout/JAVA_INT [ValueLayout/JAVA_INT ValueLayout/JAVA_LONG ValueLayout/ADDRESS])}))
(defn affinity
  "Read the kernel CPU set, growing the native mask for large hosts."
  ([] (affinity 0))
  ([tid]
   (loop [size 128]
     (let [result (with-open [arena (Arena/ofConfined)]
                    (let [mask (.allocate arena (long size) 8)
                          [code errno] (linux/call (:get @affinity-api) [(int tid) (long size) mask])]
                      (cond (zero? code) (vec (for [cpu (range (* size 8))
                                                   :when (bit-test (bit-and 255 (.get mask ValueLayout/JAVA_BYTE (long (quot cpu 8)))) (mod cpu 8))] cpu))
                            (= errno 3) nil
                            (and (= errno 22) (< size 16384)) ::grow
                            :else (throw (ex-info (str "cannot inspect CPU affinity: errno " errno) {})))))]
       (if (= result ::grow) (recur (* 2 size)) result)))))
(defn- tasks []
  (with-open [entries (Files/newDirectoryStream (b/path "/proc/self/task"))]
    (mapv #(Long/parseLong (str (.getFileName ^Path %))) (iterator-seq (.iterator entries)))))
(defn restrict!
  "Restrict existing JVM threads; subsequently spawned workers inherit that same CPU set."
  [maximum]
  (b/require! (and (integer? maximum) (pos? maximum)) "maximum CPU count must be positive")
  (b/require! (= (.pid (ProcessHandle/current)) (Long/parseLong (str/trim (first (str/split (b/read-text "/proc/self/stat") #"\(")))))
              "CPU restriction requires procfs in the caller's PID namespace")
  (let [selected (vec (take maximum (affinity))) desired (set selected)
        size (max 128 (inc (quot (last selected) 8)))]
    (b/require! (seq selected) "empty CPU affinity")
    (with-open [arena (Arena/ofConfined)]
      (let [mask (.allocate arena (long size) 8)]
        (doseq [cpu selected]
          (let [offset (long (quot cpu 8)) old (.get mask ValueLayout/JAVA_BYTE offset)]
            (.set mask ValueLayout/JAVA_BYTE offset (unchecked-byte (bit-or old (bit-shift-left 1 (mod cpu 8)))))))
        (loop [round 0]
          (b/require! (< round 8) "JVM CPU affinity did not settle")
          (doseq [tid (tasks)]
            (let [[code errno] (linux/call (:set @affinity-api) [(int tid) (long size) mask])]
              (b/require! (or (zero? code) (= errno 3)) (str "cannot restrict owned JVM thread: errno " errno))))
          (when-not (every? #(every? desired (or (affinity %) [])) (tasks)) (recur (inc round))))))
    selected))
(defn workers
  "Validate positive CPU and memory budgets without adding scheduling env variables."
  [env cpus budget]
  (b/require! (and (integer? cpus) (pos? cpus)) "CPU count must be positive")
  (b/require! (or (nil? budget) (and (integer? budget) (pos? budget))) "no available worker memory")
  env)

(defn environment
  "Sanitize the execution environment and validate available host/cgroup headroom."
  ([env cpus available] (environment env cpus available nil))
  ([environment cpus available maximum]
   (b/require! (or (nil? available) (pos? available)) "no available memory headroom for completion checks")
   (b/require! (or (nil? maximum) (and (integer? maximum) (pos? maximum))) "maximum memory must be positive")
   (let [env (inputs/execution-environment environment)
         available (when (or available maximum) (apply min (remove nil? [available maximum])))
         budget (when available (quot (* 3 available) 4))]
     (workers env cpus budget))))
