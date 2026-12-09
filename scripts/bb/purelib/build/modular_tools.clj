(ns purelib.build.modular-tools
  "Prepare the two independently pinned modular checker executables."
  (:require [babashka.cli :as cli]
            [babashka.fs :as fs]
            [babashka.process :as process]
            [cheshire.core :as json]
            [clojure.string :as str]
            [purelib.build.artifacts :as artifacts]
            [purelib.build.launcher :as launcher]
            [purelib.file-input :as file]
            [purelib.resources :as resources]))

(def ^:private schema "purelib-modular-checker-v2")

(defn pins [tool-root]
  (let [{:keys [checkers nat-pins]}
        (json/parse-string (slurp (fs/file tool-root "scripts/verification/modular-checkers.json")) true)]
    (artifacts/require! (= #{:con-leche :con-ron} (set (keys checkers))) "expected both pinned checker revisions")
    (artifacts/require! (map? nat-pins) "expected the checked Core Nat pin recipe")
    (update-vals checkers #(assoc % :nat-pins nat-pins))))

(defn- tool-dir [root checker pin]
  (fs/path root ".external" "modular-checkers" (str (name checker) "-" (:revision pin))))

(defn installed [root checker pin]
  (let [directory (tool-dir root checker pin)
        binary (str (fs/path directory (name checker)))
        receipt (artifacts/read-receipt (fs/path directory "tool.json"))
        observation (artifacts/observe binary)]
    (artifacts/require! (and (= schema (:schema receipt)) (= pin (:pin receipt))
                             (fs/executable? binary) observation)
                        (str (name checker) ": run scripts/prepare-modular-checkers.sh"))
    (let [digest (artifacts/fingerprint binary observation)]
      (artifacts/require! (= digest (:sha256 receipt)) (str (name checker) ": damaged executable"))
      {:path binary :observation observation :digest digest :pin pin :name (name checker)})))

(defn- clean-env []
  (apply dissoc (into {} (System/getenv))
         ["LEAN_PATH" "LEAN_SRC_PATH" "LEAN_SYSROOT" "LEAN_CC" "LEAN_AR"
          "ELAN_TOOLCHAIN" "LAKE_OVERRIDE_LEAN" "RUSTFLAGS" "RUSTUP_TOOLCHAIN"
          "RUSTC" "RUSTC_WRAPPER" "RUSTC_WORKSPACE_WRAPPER" "CARGO_ENCODED_RUSTFLAGS"
          "LD_PRELOAD" "LD_LIBRARY_PATH"]))

(defn- checked! [supervisor cwd environment command]
  (let [result @(process/process (into [supervisor "--timeout" "300" "--"] command)
                                 {:dir cwd :env environment :out :inherit :err :inherit})]
    (artifacts/require! (zero? (:exit result)) (str (str/join " " command) " exited " (:exit result)))))

(defn- checked-text! [path expected]
  (let [{:keys [bytes sha256]} (file/observe! path)]
    (artifacts/require! (= expected sha256) (str "unexpected pin data or patch digest for " path))
    (file/utf8 bytes)))

(defn- checkout! [directory pin supervisor environment]
  (fs/create-dirs directory)
  (let [command (partial checked! supervisor directory environment)]
    (command ["git" "init" "--quiet"])
    (command ["git" "fetch" "--quiet" "--depth=1" (:repository pin) (:revision pin)])
    (let [commit (-> (process/shell {:dir directory :env environment :out :string}
                                   "git" "rev-parse" "FETCH_HEAD^{commit}") :out str/trim)]
      (artifacts/require! (= commit (:revision pin)) "fetched Git revision disagrees with pin"))
    (command ["git" "checkout" "--quiet" "--detach" (:revision pin)])))

(defn- apply-patches! [tool-root checkout checker pin supervisor environment]
  (let [patches (into [{:file (str (name checker) "-olean4.patch") :sha256 (:patch-sha256 pin)}]
                      (:extra-patches pin))]
    (doseq [{:keys [file sha256]} patches]
      (artifacts/require! (and (string? file) (string? sha256) (not (str/includes? file "/")))
                          (str "invalid modular checker patch entry: " file))
      (let [source (fs/path tool-root "scripts/verification" file)
            patch (fs/path checkout file)]
        (spit (fs/file patch) (checked-text! source sha256))
        (checked! supervisor checkout environment ["patch" "--fuzz=0" "-p1" "-i" (str patch)])))))

(defn- prepare-nat-pins!
  "Generate and verify the certificate variant against the project's checked Core."
  [tool-root checkout {:keys [variant pinner-base toolchain variant-sha256 loader-prelude]} supervisor environment]
  (let [tool-root (fs/real-path tool-root)
        {sysroot "sysroot" lake "lake" epoch "lean_githash" receipt "record_sha256"}
        (launcher/checked-sdk! tool-root nil)
        pins (fs/path checkout "pins")
        pinner (fs/path checkout "pinners" variant)
        environment (-> environment
                        (update "PATH" #(str (fs/path sysroot "bin") ":" %))
                        (assoc "LEAN_SYSROOT" sysroot "LEAN_GITHASH" epoch "LAKE_OVERRIDE_LEAN" "true"
                               "ELAN_NO_UPDATE_CHECK" "1" "PURELIB_NATIVE_BUILD" "1"))
        prelude-body (fn [name] (second (str/split (slurp (fs/file pins name)) #"\n" 2)))]
    (fs/copy-tree (fs/path checkout "pinners" pinner-base) pinner)
    (spit (fs/file pinner "lean-toolchain") (str toolchain "\n"))
    (checked! supervisor pinner environment [lake "--no-ansi" "--wfail" "exe" "natop-pins-export" (str pins)])
    (checked-text! (fs/path pins (str variant ".json")) variant-sha256)
    (let [generated (prelude-body (str variant ".prelude.ndjson"))]
      (artifacts/require! (and (seq generated) (= generated (prelude-body loader-prelude)))
                          "the generated variant requires a different checked prelude"))
    (launcher/checked-sdk! tool-root receipt)))

(defn- rust-pin-data [root pin]
  (checked-text! (fs/path (tool-dir root :con-leche pin) "con-ron-pins.dump")
                 (get-in pin [:nat-pins :rust-dump-sha256])))

(defn- build-leche! [root tool-root checkout supervisor jobs environment {:keys [con-leche con-ron]}]
  (let [{:keys [toolchain nat-pins]} con-leche
        environment (assoc environment "LEAN_NUM_THREADS" (str jobs))
        generator (fs/path checkout "rust-pin-generator")
        dump (fs/path checkout "con-ron-pins.dump")
        build ["elan" "run" "--install" toolchain "lake" "--no-ansi" "--wfail" "build"]]
    (artifacts/require! (= toolchain (str/trim (slurp (fs/file checkout "lean-toolchain"))))
                        "con-leche build toolchain disagrees with pin")
    (prepare-nat-pins! tool-root checkout nat-pins supervisor environment)
    (checkout! generator con-ron supervisor environment)
    (fs/copy (fs/path generator "proof/ConRon/Dump/Pins.lean") (fs/path checkout "RustPins.lean"))
    (spit (fs/file checkout "lakefile.lean")
          "\nlean_exe «con-ron-dump-pins» where\n  root := `RustPins\n" :append true)
    ;; Each stage keeps its own watchdog and reuses the preceding Lake outputs.
    ;; Elaborate the reader proofs and checker before asking Lake for native code.
    (doseq [target ["+ConLeche.Verify.Frontend.Olean.Files:olean"
                    "+ConLeche.Driver.Run:olean"
                    "+Main:olean"
                    "+ConLeche.Verify.Driver.Modular:olean"
                    "con-leche"
                    "con-ron-dump-pins"]]
      (println "Building con-leche target" target)
      (flush)
      (checked! supervisor checkout environment (conj build target)))
    (checked! supervisor checkout environment [(str (fs/path checkout ".lake/build/bin/con-ron-dump-pins")) (str dump)])
    (checked-text! dump (:rust-dump-sha256 nat-pins))
    (let [directory (tool-dir root :con-leche con-leche)]
      (fs/create-dirs directory)
      (fs/move dump (fs/path directory "con-ron-pins.dump") {:replace-existing true :atomic-move true}))
    (fs/path checkout ".lake/build/bin/con-leche")))

(defn- build-ron! [root checkout supervisor jobs environment {:keys [con-leche con-ron]}]
  (let [pin-file (fs/file checkout "crates/con-ron-core/src/kernel/pins_text.rs")
        marker (str "pub const PINS_TEXT: &str = " \" \\ \newline)
        [header body :as sections] (str/split (slurp pin-file) (re-pattern (java.util.regex.Pattern/quote marker)))
        dump (rust-pin-data root con-leche)
        cargo (or (fs/which "cargo") (fs/path (fs/home) ".cargo" "bin" "cargo"))]
    (artifacts/require! (and (= 2 (count sections)) (str/starts-with? body "con-ron-pins/2\n"))
                        "con-ron pin literal shape changed")
    (spit pin-file (str header marker (-> dump (str/replace "\\" "\\\\") (str/replace "\"" "\\\"")) "\";\n"))
    (checked! supervisor checkout
              (update environment "PATH" #(str (fs/parent cargo) ":" %))
              [(str cargo) (str "+" (:toolchain con-ron)) "build" "--locked" "--release"
               "--jobs" (str jobs) "--package" "con-ron" "--bin" "con-ron"])
    (fs/path checkout "target/release/con-ron")))

(defn- prepare! [root tool-root checker checker-pins supervisor jobs]
  (let [pin (checker-pins checker)]
    (when-not (try
                (installed root checker pin)
                (when (= checker :con-leche) (rust-pin-data root pin))
                true
                (catch Exception _ nil))
      (let [directory (tool-dir root checker pin)
            parent (fs/parent directory)
            name (name checker)
            environment (assoc (clean-env) "GIT_NO_REPLACE_OBJECTS" "1" "TERM" "dumb")]
        (fs/create-dirs parent)
        (fs/with-temp-dir [checkout {:dir parent :prefix (str name "-")}]
          (checkout! checkout pin supervisor environment)
          (apply-patches! tool-root checkout checker pin supervisor environment)
          (let [produced (case checker
                           :con-leche (build-leche! root tool-root checkout supervisor jobs environment checker-pins)
                           :con-ron (build-ron! root checkout supervisor jobs environment checker-pins))
                pending (fs/path checkout "executable")
                binary (fs/path directory name)]
            (fs/create-dirs directory)
            (fs/copy produced pending {:copy-attributes true})
            (artifacts/require! (fs/executable? pending) (str name ": missing executable output"))
            (fs/move pending binary {:replace-existing true :atomic-move true})
            (artifacts/write-receipt! (fs/path directory "tool.json")
                                      {:schema schema :pin pin
                                       :sha256 (artifacts/fingerprint binary (artifacts/observe binary))})))))))

(defn -main [& args]
  (try
    (let [{:keys [root tool-root supervisor jobs]}
          (cli/parse-opts args {:spec {:root {:default (str (fs/cwd))}
                                      :tool-root {:require true}
                                      :supervisor {:require true}
                                      :jobs {:coerce :int :default (min 16 (resources/cpus))}}})
          root (fs/real-path root)]
      (artifacts/require! (<= 1 jobs 100) "--jobs must be between 1 and 100")
      (let [checker-pins (pins tool-root)
            jobs (min jobs (resources/cpus))]
        (doseq [checker [:con-leche :con-ron]]
          (prepare! root tool-root checker checker-pins supervisor jobs))))
    (catch Exception error
      (binding [*out* *err*] (println "modular checker preparation:" (.getMessage error)))
      (System/exit 1))))
