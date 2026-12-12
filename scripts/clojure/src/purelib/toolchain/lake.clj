(ns purelib.toolchain.lake
  "Select the official native Lake for the checked Core epoch."
  (:require [clojure.string :as str]
            [purelib.artifacts.bytes :as b]
            [purelib.kernel.inputs :as inputs]
            [purelib.toolchain.files :as f]
            [purelib.toolchain.preparation :as sdk]
            [purelib.verification.lock :as lock])
  (:import [java.nio.file Files]))

(set! *warn-on-reflection* true)

(def ^:private lake-files ["bin/lake" "lib/lean/libLake.a" "lib/lean/libLake_shared.so"])
(def ^:private runtime-files ["lib/lean/libInit_shared.so" "lib/lean/libleanshared.so"])

(defn prepare!
  "Bind the upstream native Lake to the selected checked frontend."
  [session prefix cache config-path]
  (let [binding (:binding session) prefix (b/path prefix) cache (b/path cache) config-path (b/path config-path)
        cfg (f/read! binding config-path) expected (get cfg "native_inputs")
        _ (b/require! (and (= 2 (get cfg "schema"))
                           (= (set (concat lake-files runtime-files)) (set (keys expected))))
                      "unsupported native Lake inputs")
        parent (f/child prefix "CORE-PREFIX.json")
        core (f/read! binding parent)
        base (b/path (get core "base_sysroot"))
        native-inputs (mapv (fn [relative]
                              (let [path (f/child (if (some #{relative} lake-files) base prefix) relative)
                                    row (sdk/bind! binding path)]
                                (b/require! (= (get row "sha256") (expected relative))
                                            (str "unsupported upstream native input: " relative))
                                row))
                            (concat lake-files runtime-files))
        in (into (mapv #(sdk/bind! binding %) [parent config-path]) native-inputs)
        reader (sdk/reader! session 'purelib.toolchain.lake)
        ;; Restoring the same bytes changes device, inode and timestamps. Keep
        ;; those observations in the receipt for refresh-rows, outside the key.
        recipe {"schema" "purelib-official-lake-sdk-v1" "prefix" (str prefix)
                "inputs" (mapv #(dissoc % "signature") in) "reader" (sdk/reader-identity reader)}
        key (f/record-key recipe)
        _ (sdk/mkdir! cache)
        receipt (f/child cache (str key ".json"))]
    (lock/with-lock! (f/child cache "install.lock") true
      (fn []
        (if-let [saved (sdk/selection! session cache recipe reader "lake")]
          (b/path (get saved "lake"))
          (let [workspace (inputs/bindings)
                target (Files/createTempDirectory cache (str key ".") (make-array java.nio.file.attribute.FileAttribute 0))
                replacements (into {} (map #(vector % (f/child base %))) lake-files)]
            (sdk/overlay! prefix target replacements)
            (let [outputs (mapv (fn [relative]
                                  (let [output (sdk/bind! workspace (f/child target relative))]
                                    (b/require! (= (get output "sha256") (expected relative))
                                                (str "native Lake copy differs: " relative))
                                    output))
                                lake-files)
                  lake (f/child target "bin/lake")
                  library (str (f/child target "lib/lean"))
                  environment (sdk/environment session)
                  smoke (sdk/run! [lake "--version"] target
                          (assoc environment "LEAN_SYSROOT" (str prefix) "LAKE_OVERRIDE_LEAN" "true"
                                 "LD_LIBRARY_PATH" (str/join ":" (remove str/blank? [library (get environment "LD_LIBRARY_PATH")])))
                          "smoke")
                  _ (b/require! (str/includes? (slurp (get smoke "log")) (str "Lean version " (get cfg "lean_version")))
                                "upstream Lake version differs")]
              (sdk/publish! session workspace receipt {"schema" 2 "key" key "reader" reader "lake" (str lake)
                                                       "inputs" in "outputs" outputs "links" (sdk/links target)})
              lake)))))))
