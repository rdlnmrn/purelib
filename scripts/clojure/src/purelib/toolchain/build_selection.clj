(ns purelib.toolchain.build-selection
  "Prepare and attest the checked SDK for a JVM-free Lake invocation."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.compiled-graph :as transport] [purelib.file-input :as file-input]
            [purelib.json :as json] [purelib.kernel.inputs :as inputs]
            [purelib.toolchain.files :as files] [purelib.toolchain.preparation :as preparation]
            [purelib.toolchain.rebuild :as rebuild] [purelib.toolchain.sdk :as sdk]
            [purelib.verification.lock :as lock])
  (:import [java.nio.file Files Path]))

(set! *warn-on-reflection* true)

(defn- reuse-prepared-sdk!
  "Reuse the signed .lake/checked-build.json selection when every bound input signature and tree still matches."
  [^Path root ^Path prefix environment]
  (let [path (.resolve root ".lake/checked-build.json")]
    (when (Files/isRegularFile path b/no-links)
      (try
        (let [observed (inputs/signature path)
              bytes (Files/readAllBytes path)
              _ (b/require! (= observed (inputs/signature path)) "checked SDK changed while reading")
              {payload "record" digest "sha256"} (transport/parse-json (b/utf8 bytes))
              _ (b/require! (and (string? payload) (= digest (file-input/sha256-text payload))) "damaged checked SDK")
              {schema "schema" owner "root" core "core" frontend "frontend" sysroot "sysroot"
               lake "lake" epoch "lean_githash" rows "inputs" trees "trees"} (transport/parse-json payload)
              canonical-root (str (files/canonical root))
              canonical-prefix (str (files/canonical prefix))]
          (when (and (= schema "purelib-prepared-build-v1")
                     (= owner canonical-root)
                     (= core canonical-prefix)
                     (string? frontend) (seq frontend)
                     (string? sysroot) (seq sysroot)
                     (= lake (str (.resolve (b/path sysroot) "bin/lake")))
                     (string? epoch) (seq epoch)
                     (vector? rows) (seq rows)
                     (vector? trees))
            (run! (fn [[directory recursive? suffix expected-files]]
                    (b/require! (= expected-files (mapv str (preparation/files-in directory recursive? suffix)))
                                (str "checked SDK inventory changed: " directory)))
                  trees)
            (let [session (preparation/session environment)
                  binding (:binding session)]
              (inputs/adopt-observations! binding rows)
              (run! (fn [[directory recursive? suffix expected-files]]
                      (swap! (:trees session) assoc [(str (files/canonical directory)) (boolean recursive?) suffix]
                             (mapv b/path expected-files)))
                    trees)
              (b/require! (= observed (inputs/signature path)) "checked SDK changed during verification")
              (let [guard (b/path sysroot)
                    frontend-path (b/path frontend)]
                {:lake lake :guard guard :client (.resolve guard "bin/purelib-module-client")
                 :core (b/path core) :frontend frontend-path :key epoch :session session
                 :environment (assoc environment "LEAN_SYSROOT" (str guard) "LAKE_OVERRIDE_LEAN" "true"
                                     "LEAN_GITHASH" epoch "ELAN_NO_UPDATE_CHECK" "1"
                                     "PATH" (str (.resolve guard "bin") ":" (.resolve frontend-path "bin") ":"
                                                 (get environment "PATH" "")))}))))
        (catch Throwable _ nil)))))

(defn- select-fresh!
  [^Path root environment]
  (let [config (.resolve root "scripts/toolchain/config.json")
        prefix (files/path (get environment "CCL_CORE_PREFIX" (str (.resolve root ".lake/core-toolchain"))))
        _ (when-not (Files/isRegularFile (.resolve prefix "CORE-PREFIX.json") b/no-links)
            (let [upstream (str/trim (:stdout (files/run! ["elan" "which" "lean"]
                                                         {:capture? true :cwd root
                                                          :environment (assoc environment "ELAN_NO_UPDATE_CHECK" "1")})))]
              (rebuild/run! {:base (.getParent (.getParent (files/canonical upstream))) :config config :prefix prefix
                             :cache (.resolve root ".lake/core-toolchain-build") :repo root :environment environment})))
        session (preparation/session environment)
        {:keys [^Path frontend key ^Path guard]} (sdk/prepare! session {:prefix prefix :frontend-cache (.resolve root ".lake/frontend-toolchain")
                                                           :lake-cache (.resolve root ".lake/lake-toolchain")
                                                           :guard-cache (.resolve root ".lake/module-toolchain")})]
    {:lake (str (.resolve guard "bin/lake")) :guard guard :client (.resolve guard "bin/purelib-module-client")
     :core (files/canonical prefix) :frontend frontend :key key :session session
     :environment (assoc environment "LEAN_SYSROOT" (str guard) "LAKE_OVERRIDE_LEAN" "true" "LEAN_GITHASH" key "ELAN_NO_UPDATE_CHECK" "1"
                         "PATH" (str (.resolve guard "bin") ":" (.resolve frontend "bin") ":" (get environment "PATH" "")))}))

(defn select!
  "Select the project SDK and retain the session that verified its inputs."
  [^Path root environment]
  (let [prefix (files/path (get environment "CCL_CORE_PREFIX" (str (.resolve root ".lake/core-toolchain"))))]
    (or (reuse-prepared-sdk! root prefix environment)
        (select-fresh! root environment))))

(defn- publish! [^Path root environment]
  (let [{:keys [core frontend guard lake session] epoch :key} (select-fresh! root environment)
        binding (:binding session)
        _ (preparation/mkdir! (.resolve root ".lake/build-verification"))
        checked (map #(.resolve ^Path guard ^String %)
                     ["bin/lean" "bin/lake" "bin/leanir" "bin/leanc" "bin/clang" "bin/llvm-ar"
                      "bin/purelib-module-run" "bin/purelib-supervise" "lib/lean/libleanshared.so"
                      "lib/lean/libLake_shared.so" "MODULE-GUARD.json"])
        _ (doseq [path (concat checked (map #(.resolve root ^String %)
                                          ["lean-toolchain" "scripts/verification/supervise.c"]))]
            (inputs/observe! binding path "prepared-build" true))
        _ (doseq [path checked]
            (inputs/observe! binding (files/canonical path) "prepared-build-resolved" true))
        inputs (filterv #(some #{"sdk-input" "prepared-build" "prepared-build-resolved"} (:roles %))
                        (inputs/rows binding))
        record {"schema" "purelib-prepared-build-v1"
                "root" (str root) "core" (str core) "frontend" (str frontend) "sysroot" (str guard)
                "lean_githash" epoch "lake" lake
                "inputs" (inputs/observations binding inputs)
                "trees" (mapv (fn [[[directory recursive? suffix] paths]] [directory recursive? suffix (mapv str paths)])
                              (sort-by (comp str key) @(:trees session)))}
        payload (json/encoded record)
        destination (.resolve root ".lake/checked-build.json")]
    (json/atomic-write! destination
      (fn [out] (json/write! out {"record" payload "sha256" (json/digest record)} false))
      #(preparation/verify! session))
    (println (str "Prepared checked Lake at " lake))))

(defn -main [& arguments]
  (try
    (b/require! (empty? arguments) "expected no preparation arguments")
    (let [root (files/canonical (inputs/repository)) environment (into {} (System/getenv))]
      (lock/verify-inherited! (.resolve root ".lake/BUILD.lock") (get environment "CCL_BUILD_LOCK_FD"))
      (publish! root environment))
    (catch Exception error
      (.println System/err (str "build preparation failed: " (.getMessage error)))
      (System/exit 1))))
