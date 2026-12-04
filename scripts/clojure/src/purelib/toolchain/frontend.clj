(ns purelib.toolchain.frontend
  "Prepare the pinned frontend repairs over an accepted, unchanged Core compiler."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.kernel.inputs :as inputs]
            [purelib.toolchain.files :as f] [purelib.toolchain.preparation :as sdk]
            [purelib.verification.lock :as lock])
  (:import [java.nio.file Files OpenOption]))

(set! *warn-on-reflection* true)

(defn- setup! [filename module package artifacts]
  (sdk/write! filename {"name" module "package" package "isModule" true "imports" nil "importArts" artifacts
                        "options" {} "dynlibs" [] "plugins" []}))
(defn- owner!
  [session workspace stage environment cfg-prefix base prepared state [index row]]
  (let [binding (:binding session) module (get row "module") prefix (b/path cfg-prefix)
        original (f/child base (get row "source")) selected (f/child prefix (get row "source"))
        patch (get row "patch-path") source-root (f/child stage "source")
        source (f/child source-root (str (str/replace module "." "/") ".lean"))
        _ (b/require! (and (= (f/sha! binding original) (get row "original_source_sha256"))
                               (= (f/sha! binding selected) (get row "original_source_sha256")))
                      (str "unsupported frontend source: " module))
        _ (sdk/copy! binding original source)
        _ (sdk/run! ["patch" "--batch" "--fuzz=0" "-p1" "-i" patch] source-root environment (str "patch-" index))
        _ (b/require! (= (f/sha! workspace source) (get row "candidate_source_sha256")) (str "patched frontend source mismatch: " module))
        owners (sdk/artifacts prepared (f/child prefix "lib/lean") (nth (:groups prepared) (inc index)))
        in (into (conj (:inputs state) (sdk/bind! binding original)) (mapcat :pins owners))
        setup (f/child stage (str "setup-" index ".json"))
        _ (setup! setup module (get (:packages prepared) module) (into {} (map (juxt :name :paths)) (remove #(= module (:name %)) owners)))
        source-pin (f/bind! workspace source) setup-pin (f/bind! workspace setup)
        stem (f/child stage (str "Module-" index))
        command [(f/child prefix "bin/lean") "-R" source-root "--setup" setup "-DwarningAsError=true" source
                 "-o" (str stem ".olean") "-i" (str stem ".ilean") "-c" (str stem ".c")]
        key (f/record-key {"inputs" (mapv #(mapv % ["path" "sha256"]) in) "source" source-pin "setup" setup-pin
                           "command" (mapv str command) "threads" (get environment "LEAN_NUM_THREADS")})
        _ (sdk/compile! session workspace stage environment (str "compile-" index) command key stem)
        object (f/child stage (str "Frontend-" index ".o"))]
    (sdk/run! [(f/child prefix "bin/leanc") "-DLEAN_EXPORTING" "-O3" "-c" (str stem ".c") "-o" object] stage environment (str "native-" index))
    {:inputs in :objects (conj (:objects state) object)
     :replacements (into (assoc (:replacements state) (get row "source") source)
                         (map #(vector (str "lib/lean/" (str/replace module "." "/") %) (str stem %)) sdk/parts))}))
(defn prepare!
  "Select a checked native frontend, preserving complete reusable compile checkpoints."
  [session prefix cache config-path]
  (let [binding (:binding session) prefix (b/path prefix) cache (b/path cache) config-path (b/path config-path)
        config (f/read! binding config-path) parent (f/child prefix "CORE-PREFIX.json")
        base (b/path (get (f/read! binding parent) "base_sysroot"))
        rows (mapv #(assoc % "patch-path" (str (f/child (.getParent config-path) (get % "patch")))) (get config "sources"))
        modules (mapv #(get % "module") rows)
        _ (b/require! (and (= 1 (get config "schema")) (seq rows) (= (count modules) (count (set modules)))) "unsupported, empty or duplicate frontend configuration")
        _ (doseq [row rows] (b/require! (= (f/sha! binding (get row "patch-path")) (get row "patch_sha256")) (str "frontend patch hash mismatch: " (get row "module"))))
        driver (f/child (.getParent config-path) (get config "driver"))
        _ (b/require! (= (f/sha! binding driver) (get config "driver_sha256")) "frontend CLI source mismatch")
        reader (sdk/reader! session 'purelib.toolchain.frontend)
        recipe {"schema" "purelib-frontend-sdk-v2" "prefix" (str prefix) "parent" (f/sha! binding parent)
                           "config" (f/bind! binding config-path) "patches" (mapv #(f/bind! binding (get % "patch-path")) rows)
                           "driver" (f/bind! binding driver) "reader" (sdk/reader-identity reader)}
        key (f/record-key recipe)
        _ (sdk/mkdir! cache) receipt (f/child cache (str key ".json"))]
    (lock/with-lock! (f/child cache "install.lock") true
      (fn []
        (if-let [saved (sdk/selection! session cache recipe reader "prefix")] (b/path (get saved "prefix"))
          (let [stage (sdk/mkdir! (f/child cache (str key ".building"))) workspace (inputs/bindings)
                environment (assoc (sdk/environment session) "LEAN_NUM_THREADS" "8")
                in (into (mapv #(sdk/bind! binding %) (concat [parent config-path driver] (map #(get % "patch-path") rows)))
                         (concat (map #(sdk/bind! binding (f/child prefix %))
                                      ["bin/lean" "bin/leanc" "bin/clang" "bin/ld.lld" "lib/lean/libLean.a" "lib/lean/libInit.a"
                                       "lib/lean/libStd.a" "lib/lean/libleancpp.a" "lib/lean/libleanrt.a"])
                                 (sdk/tool-inputs! session prefix)))
                groups (into [["Lean.Shell" "Lean.Elab.Frontend"]] (map vector modules))
                prepared (sdk/compiled! session {"modules" (vec (distinct (mapcat identity groups))) "search" [(str (f/child prefix "lib/lean"))]
                                                  "mode" "audit" "packages" modules "groups" groups})
                cli-owners (sdk/artifacts prepared (f/child prefix "lib/lean") (first (:groups prepared)))
                state (reduce (partial owner! session workspace stage environment prefix base prepared)
                              {:inputs (into in (mapcat :pins cli-owners)) :objects [] :replacements {}} (map-indexed vector rows))
                archive (f/child stage "libLean.a") _ (sdk/copy! binding (f/child prefix "lib/lean/libLean.a") archive)]
            (doseq [[index row] (map-indexed vector rows)]
              (let [member (get row "archive_member")
                    members (str/split-lines (sdk/query! session ["ar" "t" archive] stage))]
                (b/require! (= (count (filter #{member} members)) (get row "archive_member_count")) "unexpected frontend archive member count")
                (sdk/run! ["ar" "xN" (get row "archive_instance") archive member] stage environment (str "extract-" index))
                (b/require! (= (b/file-sha (f/child stage member)) (get row "original_member_sha256")) (str "unsupported native frontend member: " (get row "module")))
                (b/require! (some #(= (get row "initializer") (last (str/split (str/trim %) #"\s+")))
                                  (str/split-lines (sdk/query! session ["nm" "--defined-only" (f/child stage member)] stage))) "wrong frontend archive member selected")
                (sdk/run! ["ar" "dN" (get row "archive_instance") archive member] stage environment (str "remove-" index))))
            (sdk/run! (into ["ar" "rcs" archive] (:objects state)) stage environment "archive")
            (let [source-root (f/child stage "source") cli (f/child source-root "PrivateLeanCLI.lean")
                  _ (sdk/copy! binding driver cli) _ (f/sha! workspace cli)
                  setup (f/child stage "cli-setup.json") _ (setup! setup "PrivateLeanCLI" nil (into {} (map (juxt :name :paths)) cli-owners))
                  _ (f/sha! workspace setup) entry (f/child stage "CLI.c")]
              (sdk/run! [(f/child prefix "bin/lean") "-R" source-root "--setup" setup cli "-c" entry]
                        stage (assoc environment "LEAN_PATH" (str (f/child prefix "lib/lean"))) "cli")
              (let [text (b/read-text entry) old "res = runtime_initialize_PrivateLeanCLI(1 /* builtin */);"
                    _ (b/require! (= 1 (count (re-seq (re-pattern (java.util.regex.Pattern/quote old)) text))) "frontend CLI entry shape changed")
                    _ (Files/writeString entry (str/replace text old "res = initialize_PrivateLeanCLI(1 /* builtin */);") (make-array OpenOption 0))
                    _ (f/sha! workspace entry) host (f/child stage "lean")]
                (sdk/run! (into [(f/child prefix "bin/leanc") "-O3" "-Wl,--export-dynamic" "-o" host entry "-Wl,--whole-archive" archive]
                               (concat (map #(f/child prefix (str "lib/lean/" %)) ["libInit.a" "libStd.a" "libleancpp.a" "libleanrt.a"])
                                       ["-Wl,--no-whole-archive"])) stage environment "link")
                (let [replacements (assoc (:replacements state) "bin/lean" host "lib/lean/libLean.a" archive)
                      target (Files/createTempDirectory cache (str key ".") (make-array java.nio.file.attribute.FileAttribute 0))
                      _ (sdk/overlay! prefix target replacements)
                      outputs (mapv #(sdk/bind! workspace %)
                                    (concat (map #(f/child target %) (keys replacements)) [entry cli setup] (:objects state)
                                            (sdk/files-in stage false "-exit.json")
                                            (sdk/files-in (f/child stage "process-receipts") false ".json")))]
                  (doseq [[option expected] [["--print-prefix" target] ["--print-libdir" (f/child target "lib/lean")]]]
                    (b/require! (= (str expected) (str/trim (sdk/query! session [(f/child target "bin/lean") option] stage))) "frontend selected the wrong detached prefix"))
                  (sdk/publish! session workspace receipt {"schema" 2 "key" key "reader" reader "prefix" (str target)
                                                           "inputs" (:inputs state) "outputs" outputs "links" (sdk/links target)})
                  target)))))))))
