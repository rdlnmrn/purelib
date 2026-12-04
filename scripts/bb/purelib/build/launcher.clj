(ns purelib.build.launcher
  "Validate the selected Core, Lean, Lake and watchdog before starting Lake."
  (:require [babashka.fs :as fs] [cheshire.core :as json] [cheshire.factory :as factory]
            [clojure.string :as str]
            [purelib.file-input :as file] [purelib.resources :as resources]
            [purelib.validation :refer [require!]])
  (:import [java.nio.file.attribute FileTime]
           [java.util.concurrent TimeUnit]))

(defn- signature [path]
  (when-let [[resolved [device inode size modified changed]] (file/signature path)]
    [resolved device inode size (.to ^FileTime modified TimeUnit/NANOSECONDS)
     (.to ^FileTime changed TimeUnit/NANOSECONDS)]))

(defn checked-sdk!
  "Read and validate the prepared SDK before using its executables or artifact paths."
  [root expected]
  (let [path (fs/path root ".lake/checked-build.json")
        {:keys [bytes sha256] :as observed} (file/observe! path)
        _ (require! (or (nil? expected) (= expected sha256)) "the selected SDK changed during the build")
        {payload "record" digest "sha256"}
        (binding [factory/*json-factory* (factory/make-json-factory {:max-input-string-length (alength bytes)
                                                                    :strict-duplicate-detection true})]
          (json/parse-string (file/utf8 bytes)))
        _ (require! (and (string? payload) (= digest (file/sha256-text payload))) "damaged checked SDK record")
        {schema "schema" owner "root" core "core" sysroot "sysroot" lake "lake"
         epoch "lean_githash" inputs "inputs" trees "trees" :as selected} (json/parse-string payload)
        wanted (System/getenv "CCL_CORE_PREFIX")]
    (require! (and (= schema "purelib-prepared-build-v1") (= owner (str root)) (seq inputs) (vector? trees)
                   (string? core) (seq core)
                   (= lake (str (fs/path sysroot "bin/lake"))) (string? epoch) (seq epoch)
                   (or (nil? wanted) (= core (str (fs/real-path wanted)))))
              "prepared SDK scope differs from this request")
    (doseq [{record "row" expected-signature "signature"} inputs
            :let [path (get record "path")]]
      (require! (and (string? path) (= expected-signature (signature (file/path path))))
                (str "checked SDK input changed: " path)))
    (doseq [[directory recursive? suffix expected-files] trees]
      (require! (= expected-files (mapv str (file/files-in directory recursive? suffix)))
                (str "checked SDK inventory changed: " directory)))
    (require! (= (:signature observed) (file/signature path)) "the SDK record changed during verification")
    (assoc selected "record_sha256" sha256)))

(defn- limit [name default]
  (let [text (System/getenv name)]
    (if (or (nil? text) (= text "auto"))
      default
      (let [value (parse-long text)]
        (require! (and value (pos? value)) (str name " must be a positive integer or auto"))
        value))))

(defn- compiler-memory-limit [available]
  (let [gib resources/gib]
    (if available
      (max 0 (quot (- available gib) (* 2 gib)))
      8)))

(defn- scheduling []
  (let [affinity (resources/cpus)
        requested (limit "LEAN_NUM_THREADS" nil)
        cpus (min affinity (or requested affinity))
        available (resources/available-memory)
        workers (min cpus (compiler-memory-limit available))]
    (require! (pos? workers) "insufficient memory headroom for a compiler")
    [workers (min 4 (quot cpus workers))]))

(defn -main [action root & [expected]]
  (try
    (let [selected (checked-sdk! (fs/real-path root) expected)]
      (case action
        "print" (let [[workers threads] (scheduling)]
                  (doseq [value (concat (map selected ["sysroot" "frontend" "lean_githash" "record_sha256" "core"])
                                        [workers threads])]
                    (require! (not (str/includes? (str value) "\n")) "newline in checked build selection")
                    (println (str value))))
        "supervisor" (println (str (fs/path (get selected "sysroot") "bin/purelib-supervise")))
        "check" nil
        (throw (ex-info "expected print, supervisor or check" {}))))
    (catch Exception error
      (binding [*out* *err*]
        (println (str "checked Lake: " (ex-message error)))
        (println "Prepare the selected SDK with scripts/run-lake.sh --prepare."))
      (System/exit 1))))
