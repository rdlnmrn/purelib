(ns purelib.testing.native
  "Small real compiler fixtures using the production SDK selection and retained import inventory."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.artifacts.inputs :as inputs]
            [purelib.testing :as t] [purelib.testing.compiled-audit :as compiled-audit]
            [purelib.testing.sdk :as sdk] [purelib.json :as j])
  (:import [java.nio.file Files Path StandardCopyOption]))

(set! *warn-on-reflection* true)

(defonce ^:private init-compiled-cache (atom nil))

(defn compiled-init
  "Reuse the checked Init compiled inventory across fixture calls when the SDK library is unchanged."
  [library]
  (let [lib-str (str (.toRealPath (b/path library) b/no-links))
        cached @init-compiled-cache]
    (if (and cached (= lib-str (:library cached)))
      (:compiled cached)
      (let [compiled (inputs/execute {"modules" ["Init"] "search" [lib-str] "ir_imports" true})]
        (reset! init-compiled-cache {:library lib-str :compiled compiled})
        compiled))))

(defn import-artifacts
  "Build Lean setup entries with the interpreter dependencies needed for meta imports."
  [modules search]
  (let [compiled (if (and (= ["Init"] modules) (= 1 (count search)))
                   (compiled-init (first search))
                   (inputs/execute {"modules" modules "search" (mapv str search) "ir_imports" true}))]
    (into {} (map (fn [{:keys [name files interpreter_files]}]
                    [name [(vec (take 2 files)) interpreter_files]])
                  (get-in compiled [:inventory :modules])))))

(defn compile!
  "Emit every compiler part of a fixture module under the checked guard."
  [{:keys [source-dir ir artifacts guard environment import-artifacts]} name source & [{:keys [imports options warning-as-error] :or {options {} warning-as-error true}}]]
  (let [^Path artifacts artifacts ^Path guard guard ^Path ir ir
        file (t/put! source-dir (str name ".lean") source)
        setup (t/put! ir (str "CljWitnessFixture/" name ".setup.json")
                (j/encoded {"name" (str "CljWitnessFixture." name) "package" "clojure-witness-fixture" "isModule" true
                            "imports" nil "importArts" (or imports import-artifacts) "options" options "plugins" [] "dynlibs" []}))
        artifact (.resolve artifacts (str "CljWitnessFixture/" name ".olean"))]
    (Files/createDirectories (.getParent artifact) (make-array java.nio.file.attribute.FileAttribute 0))
    (t/exec! [(.resolve guard "bin/lean") file (str "-DwarningAsError=" warning-as-error) "--setup" setup "-o" artifact
              "-i" (.resolve ir (str "CljWitnessFixture/" name ".ilean")) "-c" (.resolve ir (str "CljWitnessFixture/" name ".c"))]
             {:environment environment :timeout-ms 120000}) artifact))

(defn with-fixture!
  ([f] (with-fixture! {} f))
  ([{:keys [compile?] :or {compile? true}} f]
   (let [root (t/root)
         {:keys [selected environment]} (compiled-audit/select-compiler! root (sdk/environment))
         guard (b/path (:guard selected)) library (.resolve ^Path guard "lib/lean")
         packages (.resolve root ".lake/packages")
         _ (Files/createDirectories packages (make-array java.nio.file.attribute.FileAttribute 0))
         package (Files/createTempDirectory packages "clojure-witness-" (make-array java.nio.file.attribute.FileAttribute 0))]
     (try
       (let [source-dir (.resolve package "CljWitnessFixture") artifacts (.resolve package ".lake/build/lib/lean")
             ir (.resolve package ".lake/build/ir") search [artifacts library]
             environment (assoc environment "LEAN_SYSROOT" (str guard) "LEAN_PATH" (str/join ":" search) "LEAN_NUM_THREADS" "8")
             sources [["Base" "module\npublic import Init\n/-- A fixed finite input. -/\n@[expose] public def CljWitnessFixture.base : Nat := 7\n"]
                      ["Leaf" "module\npublic import CljWitnessFixture.Base\n/-- Check the imported finite value. -/\npublic theorem CljWitnessFixture.identity : CljWitnessFixture.base = 7 := rfl\n"]]
             mappings (if compile?
                        (reduce
                          (fn [mappings [name source]]
                            (let [artifact (compile! {:source-dir source-dir :ir ir :artifacts artifacts :guard guard
                                                      :environment environment :import-artifacts mappings} name source)
                                  body (str/replace (str artifact) #"\.olean$" ".ir")]
                              (assoc mappings (str "CljWitnessFixture." name)
                                     [[(str artifact) (str artifact ".server")] [(str body ".sig") body]])))
                          (import-artifacts ["Init"] [library])
                          sources)
                        (do (doseq [[name source] sources] (t/put! source-dir (str name ".lean") source))
                            nil))]
         (f {:guard guard :library library :package package :source-dir source-dir :artifacts artifacts :ir ir
             :search search :environment environment :import-artifacts mappings}))
       (finally (t/remove-tree! package))))))

(defn lake-project! ^Path [{:keys [package guard environment]}]
  (let [^Path package package ^Path guard guard]
    (t/put! package "lakefile.toml" "name = \"clojure_witness_fixture\"\ndefaultTargets = [\"CljWitnessFixture\"]\n\n[[lean_lib]]\nname = \"CljWitnessFixture\"\nroots = [\"CljWitnessFixture.Base\", \"CljWitnessFixture.Leaf\"]\n")
    (t/put! package "lean-toolchain" (Files/readAllBytes (.resolve (t/root) "lean-toolchain")))
    (t/exec! [(.resolve guard "bin/lake") "--quiet" "update"]
             {:cwd package :environment (assoc environment "LAKE_OVERRIDE_LEAN" "true" "ELAN_NO_UPDATE_CHECK" "1") :timeout-ms 120000})
    (b/require! (Files/isRegularFile (.resolve package "lake-manifest.json") b/no-links) "fixture Lake preparation did not retain its manifest")
    package))

(defn tooling-project! [data]
  (let [package (lake-project! data) source (.resolve (t/root) "scripts") target (.resolve package "scripts")]
    (with-open [paths (Files/walk source (make-array java.nio.file.FileVisitOption 0))]
      (doseq [^Path path (iterator-seq (.iterator paths)) :let [^Path relative (.relativize source path) out (.resolve target relative)]
              :when (not (some #{"__pycache__"} (map str (iterator-seq (.iterator relative)))))]
        (if (Files/isDirectory path b/no-links)
          (Files/createDirectories out (make-array java.nio.file.attribute.FileAttribute 0))
          (Files/copy path out ^"[Ljava.nio.file.CopyOption;" (into-array java.nio.file.CopyOption [StandardCopyOption/COPY_ATTRIBUTES]))))) package))
