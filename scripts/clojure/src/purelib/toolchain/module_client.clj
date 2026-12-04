(ns purelib.toolchain.module-client
  "Checked native descriptor-client builds, separate from compiled Lean SDK identities."
  (:require [clojure.edn :as edn] [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.json :as j]
            [purelib.kernel.inputs :as inputs] [purelib.toolchain.files :as f]
            [purelib.toolchain.preparation :as sdk] [purelib.verification.descriptors :as descriptors]
            [purelib.verification.lock :as lock])
  (:import [java.nio.file Files CopyOption StandardCopyOption]
           [java.nio.file.attribute PosixFilePermissions]))

(set! *warn-on-reflection* true)

(def flags ["-std=c11" "-O2" "-Wall" "-Wextra" "-Werror"])
(defn- query! [session command]
  (:stdout (f/run! (mapv str command) {:environment (sdk/environment session) :capture? true :timeout-ms 120000})))
(defn- abi! [session binary]
  (descriptors/validate-abi! (edn/read-string (query! session [binary "--abi"]))))
(defn- prepare-tool!
  [session source cache name schema check!]
  (let [binding (:binding session)
        _ @(:runtime session) source-row (sdk/bind! binding source) compiler (sdk/executable! session "cc")
        preprocessed (query! session [compiler "-std=c11" "-E" "-P" source])
        tools (mapv (fn [name]
                      (let [selected (str/trim (query! session [compiler (str "-print-prog-name=" name)]))]
                        (if (.isAbsolute (f/path selected)) (sdk/bind! binding selected)
                          (sdk/bind! binding (sdk/executable! session selected))))) ["cc1" "collect2" "ld"])
        native (filter #(and (some #{"host-native-library"} (:roles %))
                              (re-find #"/(?:libc\.so|ld-linux|ld-musl)" (:path %))) (inputs/rows binding))
        rows (into [source-row (sdk/bind! binding compiler)] tools)
        key (j/digest {:schema schema :source (f/sha! binding source) :compiler (f/sha! binding compiler)
                       :headers (j/digest preprocessed) :flags flags :tools (mapv #(select-keys % ["path" "sha256"]) tools)
                       :native (into (sorted-map) (map (juxt :path :sha256)) native)
                       :architecture (System/getProperty "os.arch")})
        cache (b/path cache) _ (sdk/mkdir! cache)]
    (lock/with-lock! (f/child cache "prepare.lock") true
      (fn []
        (let [target (f/child cache key) _ (sdk/mkdir! target) binary (f/child target name)
              manifest (f/child target "CLIENT.json") previous (sdk/read-cache manifest)
              valid? (and (= schema (get previous "schema")) (= key (get previous "key")) (Files/isRegularFile binary b/no-links)
                           (not (Files/isSymbolicLink binary)) (Files/isExecutable binary)
                           (= (get previous "sha256") (b/file-sha binary)))]
          (when-not valid?
            (let [temporary (Files/createTempFile target "client-" ".partial" (make-array java.nio.file.attribute.FileAttribute 0))]
              (try
                (sdk/run! (into (into [compiler] flags) [source "-o" temporary]) target (sdk/environment session) "client-build" {:timeout-ms 120000})
                (let [abi (check! session temporary) sha (b/file-sha temporary)]
                  (sdk/verify! session)
                  (Files/setPosixFilePermissions temporary (PosixFilePermissions/fromString "rwxr-xr-x"))
                  (Files/move temporary binary (into-array CopyOption [StandardCopyOption/ATOMIC_MOVE StandardCopyOption/REPLACE_EXISTING]))
                  (j/write-file! manifest {"schema" schema "key" key "sha256" sha "abi" abi "inputs" rows} true))
                (finally (Files/deleteIfExists temporary)))))
          (let [record (j/read-file manifest) abi (check! session binary)]
            (b/require! (= abi (into {} (map (fn [[k v]] [(keyword k) v])) (get record "abi"))) "native client ABI differs from its retained build")
            (b/require! (= (get record "sha256") (f/sha! binding binary)) "native client changed before selection")
            (sdk/verify! session)
            {:path binary :abi abi :sha256 (get record "sha256")}))))))

(defn prepare!
  "Select a checked native descriptor client by its source, compiler, headers and loaded libc."
  [session root cache]
  (prepare-tool! session (f/child root "scripts/verification/module_client.c") cache
                 "module-client" "purelib-module-client-v1" abi!))

(defn prepare-supervisor!
  "Select the native watchdog without changing the compiler or SDK identity."
  [session root cache]
  (prepare-tool! session (f/child root "scripts/verification/supervise.c") cache
                 "supervise" "purelib-supervise-v1"
                 (fn [session executable]
                   (b/require! (= "purelib-supervise-v1" (str/trim (query! session [executable "--version"])))
                               "unexpected module supervisor version")
                   {})))
