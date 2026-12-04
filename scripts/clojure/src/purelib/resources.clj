(ns purelib.resources
  "CPU affinity and measured host/cgroup memory budgets for native worker pools."
  (:require [clojure.string :as str] [purelib.file-input :as file] [purelib.validation :refer [require!]])
  (:import [java.nio.file Path]))

(set! *warn-on-reflection* true)

(def gib (* 1024 1024 1024))
(defn memory-size
  "Parse positive byte counts or exact binary units such as 64GiB, 512MiB or 4G."
  [text]
  (let [[_ digits unit] (and (string? text) (re-matches #"([1-9][0-9]*)(B|[KMGT](?:i?B)?)?" text))
        powers {nil 0 "B" 0 "K" 1 "KB" 1 "KiB" 1 "M" 2 "MB" 2 "MiB" 2
                "G" 3 "GB" 3 "GiB" 3 "T" 4 "TB" 4 "TiB" 4}
        value (when digits (* (bigint digits) (reduce * 1 (repeat (get powers unit) 1024))))]
    (require! (and value (<= value Long/MAX_VALUE)) "memory must be positive bytes or a binary size such as 64GiB")
    (long value)))
(defn optional-text [path] (try (file/read-text path) (catch java.io.IOException _ nil)))
(defn unsigned [text]
  (require! (and (string? text) (re-matches #"(?U)\d+" text)) "expected an unsigned decimal integer") (bigint text))
(defn- env-cpu-limit []
  (when-let [raw (System/getenv "LEAN_NUM_THREADS")]
    (let [trimmed (str/trim raw)]
      (when (re-matches #"[1-9][0-9]*" trimmed)
        (Long/parseLong trimmed)))))
(defn cpus
  ([] (let [host (cpus (optional-text "/proc/self/status"))]
        (if-let [limit (env-cpu-limit)]
          (min host limit)
          host)))
  ([status]
   (if-let [[_ text] (and status (re-find #"(?m)^Cpus_allowed_list:\s*([^\n]+)" status))]
     (reduce + (for [part (str/split (str/trim text) #",") :let [[low high] (str/split part #"-" 2) low (unsigned low) high (if high (unsigned high) low)]]
                 (do (require! (>= high low) "invalid CPU affinity range") (inc (- high low)))))
     (.availableProcessors (Runtime/getRuntime)))))
(defn- cgroup-directories
  "Walk a checked cgroup membership from its leaf through the configured root."
  [root membership]
  (when-let [[_ member] (some->> (optional-text membership) (re-find #"(?m)^0::([^\n]*)"))]
    (let [root (.normalize (file/path root)) relative (str/replace-first member #"^/+" "")]
      (require! (not (some #{".."} (str/split relative #"/"))) "invalid cgroup membership path")
      (take-while some? (iterate #(when-not (= root %) (.getParent ^Path %)) (.resolve root ^String relative))))))
(defn cgroup-available
  ([] (cgroup-available "/sys/fs/cgroup" "/proc/self/cgroup"))
  ([root membership]
   (let [bounds (for [^Path directory (cgroup-directories root membership) name ["memory.max" "memory.high"]
                      :let [value (some-> (optional-text (.resolve directory ^String name)) str/trim)]
                      :when (and value (not= value "max"))]
                  (let [used (optional-text (.resolve directory "memory.current"))]
                    (require! used "cannot determine cgroup memory headroom")
                    (max 0 (- (unsigned value) (unsigned (str/trim used))))))]
     (when (seq bounds) (apply min bounds)))))
(defn available-memory []
  (let [host (when-let [[_ value] (some->> (optional-text "/proc/meminfo") (re-find #"(?m)^MemAvailable:\s+(\d+) kB"))] (* 1024 (unsigned value)))
        group (cgroup-available)
        values (remove nil? [host group])]
    (when (seq values) (apply min values))))
(defn- cgroup-limit [root membership filename]
  (let [limits (for [^Path directory (cgroup-directories root membership)
                     :let [value (some-> (optional-text (.resolve directory ^String filename)) str/trim)]
                     :when (and value (not= value "max"))] (unsigned value))]
    (when (seq limits) (apply min limits))))
(defn cgroup-memory-limit
  "Read the smallest enforced memory.max in the current cgroup ancestry."
  ([] (cgroup-memory-limit "/sys/fs/cgroup" "/proc/self/cgroup"))
  ([root membership] (cgroup-limit root membership "memory.max")))
(defn cgroup-swap-limit
  "Read the smallest enforced memory.swap.max in the current cgroup ancestry."
  ([] (cgroup-swap-limit "/sys/fs/cgroup" "/proc/self/cgroup"))
  ([root membership] (cgroup-limit root membership "memory.swap.max")))
(defn axiom-jobs
  "Admit independent axiom groups within the shared CPU and memory budgets."
  [cpus available]
  (min cpus (if available (max 1 (quot available (* 12 gib))) 1)))

(defn lint-jobs
  ([environment] (lint-jobs environment (cpus) (available-memory) (.maxMemory (Runtime/getRuntime))))
  ([_environment cpus available reserve]
   (if (nil? available) (min cpus 8) (max 1 (min cpus (quot (max 0 (- available reserve)) (* 2 gib)))))))
