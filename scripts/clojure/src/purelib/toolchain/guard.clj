(ns purelib.toolchain.guard
  "Stable guarded SDK views with separately retained execution-control bindings."
  (:require [clojure.data.json :as json] [clojure.string :as str]
            [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.json :as j] [purelib.kernel.inputs :as inputs] [purelib.runtime :as runtime]
            [purelib.toolchain.files :as f] [purelib.toolchain.preparation :as sdk]
            [purelib.toolchain.module-client :as client]
            [purelib.verification.lock :as lock] [purelib.verification.module :as module])
  (:import [java.nio.file Files Path OpenOption CopyOption StandardCopyOption FileVisitOption]
           [java.security MessageDigest] [java.util HexFormat]
           [java.nio.file.attribute PosixFilePermissions]))

(set! *warn-on-reflection* true)

(defn shell-quote [value] (str "'" (str/replace (str value) "'" "'\"'\"'") "'"))
(defn- text-sha [text]
  (.formatHex (HexFormat/of) (.digest (MessageDigest/getInstance "SHA-256")
                                    (.getBytes ^String text java.nio.charset.StandardCharsets/UTF_8))))
(defn launcher
  "Keep metadata direct and dispatch sources through stable execution-control paths."
  [root compiler]
  (str "#!/bin/sh\nsource_job=\nfor argument do\n"
       "  case \"$argument\" in\n"
       "    --run|--server|--worker) exec " (shell-quote compiler) " \"$@\";;\n"
       "    -*) ;;\n    *.lean) source_job=1;;\n  esac\ndone\n"
       "if [ -z \"$source_job\" ]; then exec " (shell-quote compiler) " \"$@\"; fi\n"
       "guard_bin=${0%/*}\n"
       "if [ -n \"${CCL_MODULE_DIRECTORY-}${CCL_MODULE_WORKERS-}\" ]; then\n"
       "  exec \"$guard_bin/purelib-module-client\" \"${CCL_MODULE_DIRECTORY-}\" \"${CCL_MODULE_WORKERS-}\" "
       (shell-quote (f/child root ".lake/module-times/lean")) " " (shell-quote compiler) " \"$@\"\nfi\n"
       "exec \"$guard_bin/purelib-module-run\" \"$@\"\n"))
(defn- codegen-launcher [root driver]
  (str "#!/bin/sh\n"
       "if [ \"$#\" -eq 3 ] && [ \"${1%.irsetup.json}\" != \"$1\" ]"
       " && [ \"${2%.ir}\" != \"$2\" ] && [ \"${3%.c}\" != \"$3\" ]; then\n"
       "  exec \"${0%/*}/purelib-supervise\" --leanir "
       (str/join " " (map shell-quote [(f/child root ".lake/module-times/lean") "--" driver]))
       " \"$@\"\nfi\n"
       "exec " (shell-quote driver) " \"$@\"\n"))
(defn- runner [session root compiler]
  (let [{:keys [java classpath]} @(:runtime session)]
    (str "#!/bin/sh\nif [ \"" "$" "{PURELIB_NATIVE_BUILD-}\" = 1 ]; then\n  exec \""
         "$" "{0%/*}/purelib-supervise\" --module "
         (str/join " " (map shell-quote [(f/child root ".lake/module-times/lean") "--" compiler]))
         " \"$@\"\nfi\nexec "
         (str/join " " (map shell-quote [java "--enable-native-access=ALL-UNNAMED" "-XX:-UsePerfData" "-Xms32m" "-Xmx256m"
                                         "-XX:ActiveProcessorCount=1" "-cp" classpath "clojure.main" "-m" "purelib.verification.module"
                                         "--lean" compiler (f/child root ".lake/module-times/lean")])) " \"$@\"\n")))
(defn- executable! [^Path target content source]
  (let [expected (when source (b/file-sha source))
        current? (and (Files/isRegularFile target b/no-links) (not (Files/isSymbolicLink target)) (Files/isExecutable target)
                       (if source (= expected (b/file-sha target)) (= content (b/read-text target))))]
    (when-not current?
      (let [temporary (Files/createTempFile (.getParent target) "module-control-" ".partial" (make-array java.nio.file.attribute.FileAttribute 0))]
        (try
          (if source (Files/copy ^Path source temporary ^"[Ljava.nio.file.CopyOption;" (into-array CopyOption [StandardCopyOption/REPLACE_EXISTING]))
            (Files/writeString temporary content (make-array OpenOption 0)))
          (Files/setPosixFilePermissions temporary (PosixFilePermissions/fromString "rwxr-xr-x"))
          (Files/move temporary target (into-array CopyOption [StandardCopyOption/ATOMIC_MOVE StandardCopyOption/REPLACE_EXISTING]))
          (finally (Files/deleteIfExists temporary)))))))
(defn- entries [directory]
  (with-open [paths (Files/newDirectoryStream (b/path directory))]
    (vec (sort-by str names/string-compare (iterator-seq (.iterator paths))))))
(defn- link-route? [^Path target ^Path source]
  (and (Files/isSymbolicLink target)
       (= (.normalize source) (.normalize (.resolve (.getParent target) (Files/readSymbolicLink target))))))
(defn- linked? [target source]
  (or (link-route? target source) (= (f/canonical target) (f/canonical source))))
(defn validate!
  "Check the actual launcher, co-located detached Lake and every selected SDK link."
  [binding prefix target record shim codegen-shim]
  (let [bin (f/child target "bin") lean (f/child bin "lean")]
    (b/require! (and (not (Files/isSymbolicLink bin)) (Files/isDirectory bin b/no-links)
                     (not (Files/isSymbolicLink lean)) (Files/isExecutable lean) (= shim (b/read-text lean))) "invalid module guard compiler entry point")
    (doseq [[name sha] (get record "execution_files")]
      (let [path (f/child bin name)]
        (b/require! (and (not (Files/isSymbolicLink path)) (Files/isRegularFile path b/no-links) (Files/isExecutable path)
                         (= sha (f/sha! binding path))) "invalid module guard execution control")))
    (doseq [^Path entry (entries prefix) :when (not= "bin" (str (.getFileName entry)))]
      (b/require! (linked? (.resolve (b/path target) (.getFileName entry)) entry)
                  (str "invalid module guard SDK link: " (.getFileName entry))))
    (doseq [^Path entry (entries (f/child prefix "bin")) :let [name (str (.getFileName entry)) destination (f/child bin name)]]
      (case name
        "lean" nil
        "lake" (b/require! (and (not (Files/isSymbolicLink destination))
                                 (= (f/sha! binding destination) (get record "lake"))) "invalid guarded Lake executable")
        "leanir" (b/require! (if codegen-shim
                               (and (not (Files/isSymbolicLink destination)) (Files/isExecutable destination)
                                    (= codegen-shim (b/read-text destination))
                                    (= (str entry) (get-in record ["leanir" "path"]))
                                    (= (f/sha! binding entry) (get-in record ["leanir" "sha256"])))
                               (link-route? destination entry))
                              "invalid module guard code-generation entry point")
        (b/require! (linked? destination entry) (str "invalid module guard SDK tool: " name))))))
(defn- sdk-binding [record]
  (select-keys (merge {"prefix" nil "compiler" nil "lake" nil} record) ["prefix" "compiler" "lake" "leanir"]))
(defn- write-binding! [binding target value validate]
  (j/atomic-write! (f/child target "MODULE-GUARD.json")
    #(do (json/write value % :escape-unicode true :escape-slash false) (.write ^java.io.Writer % "\n"))
    #(do (inputs/verify-signatures! binding) (validate))))
(defn prepare!
  "Prepare or rebind a guarded SDK without changing its path for helper or deadline updates."
  [session root prefix cache]
  (let [binding (:binding session) workspace (inputs/bindings) root (f/canonical root) prefix (f/canonical prefix) cache (f/canonical cache)
        _ (b/require! (not (.startsWith cache prefix)) "module guard cache must be outside the selected SDK")
        _ (b/require! (not-any? #(Files/exists (f/child prefix (str "bin/" %)) b/no-links)
                                ["purelib-module-client" "purelib-module-run" "purelib-supervise"]) "selected SDK already owns a reserved module control tool")
        compiler (f/child prefix "bin/lean") shim (launcher root compiler)
        leanir (f/child prefix "bin/leanir")
        codegen-shim (when (Files/exists leanir b/no-links) (codegen-launcher root leanir))
        native-codegen (when codegen-shim
                         (b/require! (Files/isExecutable leanir) "selected SDK code-generation driver is not executable")
                         (f/bind! binding leanir))
        seconds (module/selected-timeout (:environment session))
        selected (client/prepare! session root (f/child cache "clients"))
        supervisor (client/prepare-supervisor! session root (f/child cache "supervisors"))
        run-shim (runner session root compiler)
        controls (map #(f/child root %) ["scripts/verification/module_client.c" "scripts/verification/supervise.c"])
        reader (sdk/reader! session 'purelib.toolchain.guard)
        _ (sdk/mkdir! (f/child root ".lake/module-times/lean"))
        helpers (into (sorted-map) (map #(vector (str %) (f/sha! binding %)))
                      (concat controls [(:path selected) (:path supervisor)] (map b/path (runtime/source-paths binding ['purelib.toolchain.guard]))
                              (for [row (inputs/rows binding)
                                    :when (or (some #{"host-runtime" "host-native-library"} (:roles row))
                                              (contains? (get reader "resources") (:path row)))] (b/path (:path row)))))
        helpers (cond-> helpers native-codegen (assoc (get native-codegen "path") (get native-codegen "sha256")))
        record (cond-> {"prefix" (str prefix) "compiler" (f/sha! binding compiler) "helpers" helpers
                         "module_timeout_seconds" seconds "preparer" reader}
                  native-codegen (assoc "leanir" native-codegen)
                  (Files/exists (f/child prefix "bin/lake") b/no-links) (assoc "lake" (f/sha! binding (f/child prefix "bin/lake"))))
        sdk (sdk-binding record) key (f/record-key (assoc sdk "shim" shim))
        _ (sdk/mkdir! cache)]
    (lock/with-lock! (f/child cache "prepare.lock") true
      (fn []
        (let [canonical-target (f/child cache key)
              legacy-sdk (when native-codegen (dissoc sdk "leanir"))
              candidates (when-not (Files/exists canonical-target b/no-links)
                           (into {} (keep (fn [candidate]
                                           (let [previous (sdk/read-cache (f/child candidate "MODULE-GUARD.json"))
                                                 previous-sdk (sdk-binding previous)]
                                             (when (and (or (= sdk previous-sdk) (= legacy-sdk previous-sdk))
                                                        (= "purelib-module-guard-v2" (get previous "schema"))
                                                        (map? (get previous "helpers"))
                                                        (contains? (get previous "helpers") (str (f/child root "scripts/verification/module_client.c"))))
                                               [previous-sdk candidate]))))
                                 (reverse (filter #(Files/isDirectory % b/no-links) (entries cache)))))
              target (or (get candidates sdk) (get candidates legacy-sdk) canonical-target)
              files (cond-> {"purelib-module-client" (:sha256 selected) "purelib-supervise" (:sha256 supervisor)
                             "purelib-module-run" (text-sha run-shim)}
                      codegen-shim (assoc "leanir" (text-sha codegen-shim)))
              record (assoc record "schema" "purelib-module-guard-v2" "execution_files" files
                            "helpers" (reduce-kv #(assoc %1 (str (f/child target (str "bin/" %2))) %3) helpers files))
              install! (fn [destination]
                         (executable! (f/child destination "bin/purelib-module-client") nil (:path selected))
                         (executable! (f/child destination "bin/purelib-supervise") nil (:path supervisor))
                         (executable! (f/child destination "bin/purelib-module-run") run-shim nil)
                         (executable! (f/child destination "bin/lean") shim nil)
                         (when codegen-shim
                           (executable! (f/child destination "bin/leanir") codegen-shim nil)))]
          (if (Files/exists target b/no-links)
            (let [previous (sdk/read-cache (f/child target "MODULE-GUARD.json"))
                  previous-sdk (sdk-binding previous)
                  upgrading? (= legacy-sdk previous-sdk)
                  codegen-entry (f/child target "bin/leanir")]
              (b/require! (and (= "purelib-module-guard-v2" (get previous "schema"))
                               (or (= sdk previous-sdk) upgrading?)) "invalid module guard compiler entry point")
              ;; A prior invocation may have installed the exact new launcher before publishing its record.
              (validate! workspace prefix target (dissoc record "execution_files") shim
                         (when-not (and upgrading? (Files/isSymbolicLink codegen-entry)) codegen-shim))
              (install! target)
              (validate! (inputs/bindings) prefix target record shim codegen-shim)
              (sdk/verify! session)
              (when-not (= previous record) (write-binding! binding target record #(validate! workspace prefix target record shim codegen-shim)))
              target)
            (let [temporary (Files/createTempDirectory cache "prepare-" (make-array java.nio.file.attribute.FileAttribute 0))]
              (try
                (doseq [^Path entry (entries prefix) :when (not= "bin" (str (.getFileName entry)))]
                  (Files/createSymbolicLink (.resolve temporary (.getFileName entry)) entry (make-array java.nio.file.attribute.FileAttribute 0)))
                (sdk/mkdir! (f/child temporary "bin"))
                (doseq [^Path entry (entries (f/child prefix "bin")) :let [name (str (.getFileName entry)) destination (f/child temporary (str "bin/" name))]]
                  (case name
                    "lean" nil "leanir" nil "lake" (sdk/copy! binding entry destination)
                    (Files/createSymbolicLink destination entry (make-array java.nio.file.attribute.FileAttribute 0))))
                (install! temporary)
                (validate! workspace prefix temporary record shim codegen-shim)
                (write-binding! binding temporary record #(validate! (inputs/bindings) prefix temporary record shim codegen-shim))
                (sdk/verify! session)
                (Files/move temporary target (into-array CopyOption [StandardCopyOption/ATOMIC_MOVE]))
                target
                (finally
                  (when (Files/exists temporary b/no-links)
                    (with-open [paths (Files/walk temporary (make-array FileVisitOption 0))]
                      (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))))))))
