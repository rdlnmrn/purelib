(ns purelib.axioms.lake-prepared
  "Validate a configured audit handoff from Lake's completed prerequisite jobs."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.artifacts.imports :as imports] [purelib.artifacts.preparation :as preparation]
            [purelib.artifacts.names :as names]
            [purelib.compiled-graph :as graph] [purelib.file-input :as file] [purelib.kernel.inputs :as inputs]
            [purelib.nanoda.planning :as planning] [purelib.source.build-scan :as build-scan]
            [purelib.source.catalog :as catalog] [purelib.source.census :as census]
            [purelib.verification.lock :as lock])
  (:import [java.nio.file Files Path]))

(set! *warn-on-reflection* true)

(def schema "purelib-lake-prepared-axiom-inputs-v4")

(defn- absolute-path! ^Path [value]
  (let [path (b/path value)]
    (b/require! (and (string? value) (= value (str (.normalize path))))
                (str "expected an absolute normalized Lake path: " value))
    path))

(defn- sha! [value]
  (b/require! (and (string? value) (re-matches #"[0-9a-f]{64}" value)) "invalid Lake input hash")
  value)

(defn- match-hash! [session path expected role]
  (b/require! (= (sha! expected) (:sha256 (inputs/observe! (:binding session) path role true)))
              (str "Lake input hash changed: " path)))

(defn- read-pin! [session {:strs [path sha256] :as pin} role]
  (b/require! (= #{"path" "sha256"} (set (keys pin))) "invalid Lake input pin")
  (let [path (absolute-path! path)
        value (catalog/read! session path role)]
    (match-hash! session path sha256 role)
    (graph/parse-json value)))

(defn- fraction-receipt!
  [{:keys [^Path root] :as session} {:strs [marker pass binding runtime_paths] :as receipt} environment]
  (let [output-path (.resolve root ".lake/verification/regressions/fraction_regression.json")]
    (b/require! (and (= #{"marker" "pass" "binding" "runtime_paths"} (set (keys receipt)))
                     (= (str output-path) (get marker "path"))
                     (= (str output-path ".pass") (get pass "path"))
                     (string? binding) (vector? runtime_paths)
                     (= (str (.resolve root ".lake/build/bin/fraction_regression")) (first runtime_paths))
                     (= "/usr/bin/ldd" (second runtime_paths)))
                "expected the configured Fraction runtime receipt")
    (let [[domain [fingerprints [revision environment-hash]] :as original] (graph/parse-json binding)
          input (file/sha256-text binding)
          output (read-pin! session marker "lake-fraction-prerequisite")
          proof (read-pin! session pass "lake-fraction-pass")
          route (str (.toRealPath output-path b/no-links))]
      (b/require! (and (= original [domain [fingerprints [revision environment-hash]]])
                       (= "purelib-runtime-regression-v2" domain)
                       (= revision (get environment "LEAN_GITHASH")) (string? revision) (seq revision)
                       (sha! environment-hash)
                       (vector? fingerprints) (= (count runtime_paths) (count fingerprints))
                       (= output {"check" "native regression" "input" input})
                       (= proof {"input" input "output" {"route" route "sha256" (get marker "sha256")}}))
                  "Fraction runtime receipt does not bind the awaited native regression")
      (doseq [[path {:strs [route sha256] :as fingerprint}] (map vector runtime_paths fingerprints)]
        (let [path (absolute-path! path)]
          (b/require! (and (= #{"route" "sha256"} (set (keys fingerprint)))
                           (= route (str (.toRealPath path b/no-links))))
                      (str "Fraction runtime route changed: " path))
          (match-hash! session path sha256 "lake-fraction-runtime"))))))

(def integration-target "integration_replay_regression")
(def integration-root "TestPurelib.Integration.Replay.Runtime")

(defn integration-replay-selected?
  "Recognize the exact declared integration replay executable in this audit scope."
  [configuration modules]
  (and (some #{integration-root} modules)
       (= [integration-root]
          (into [] (comp (filter #(= integration-target (get % "name")))
                         (map #(get % "root")))
                (get configuration "lean_exe")))))

(defn integration-executable ^Path [^Path root]
  (.resolve root (str ".lake/build/bin/" integration-target)))

(defn configured-executable-roots!
  "Select the declared target and root pairs in a complete configured audit scope."
  [configuration modules]
  (let [executables (get configuration "lean_exe" [])
        selected (set modules)]
    (b/require! (and (vector? executables)
                     (every? (fn [{:strs [name root]}]
                               (and (string? name) (seq name) (contains? selected root)))
                             executables))
                "configured executable targets differ from the selected module scope")
    (let [roots (into (sorted-map) (map (juxt #(get % "name") #(get % "root"))) executables)]
      (b/require! (= (count roots) (count executables)) "duplicate configured executable target")
      roots)))

(defn- executable-pins!
  [{project :root :as session} configuration modules pins]
  (let [roots (configured-executable-roots! configuration modules)
        ^Path bin-dir (.resolve ^Path project ".lake/build/bin")]
    (b/require! (and (map? pins) (= (set (keys roots)) (set (keys pins))))
                "Lake executable pins differ from the configured targets")
    (into (sorted-map)
          (map (fn [{:strs [name root exeName]}]
                 (let [{:strs [path route sha256] :as pin} (get pins name)
                       basename (or exeName (str/join "-" (map second (names/parse name))))
                       executable (.normalize (.resolve bin-dir ^String basename))]
                   (b/require! (and (= #{"root" "path" "route" "sha256"} (set (keys pin)))
                                    (= root (get pin "root"))
                                    (.startsWith executable bin-dir)
                                    (= (str executable) path) (catalog/file? executable) (Files/isExecutable executable)
                                    (= route (str (.toRealPath executable b/no-links))))
                               (str "expected the configured executable root and resolved file route: " name))
                   (match-hash! session executable sha256 "lake-configured-executable")
                   [name {:root root :path path :route route :sha256 sha256}])))
          (get configuration "lean_exe" []))))

(defn- checked-search! [root environment]
  (let [sysroot (absolute-path! (get environment "LEAN_SYSROOT"))
        lean-path (get environment "LEAN_PATH")
        paths (mapv absolute-path! (if (seq lean-path) (str/split lean-path #":" -1) []))]
    (b/require! (= root (.toRealPath (b/path ".") b/no-links)) "Lake worker has the wrong working directory")
    {:sysroot (str sysroot) :search (mapv str (conj paths (.resolve sysroot "lib/lean")))}))

(def ^:private proof-parts ["olean" "server" "private"])
(def ^:private part-roles (into (set proof-parts) ["ir-sig" "ir" "ilean" "c"]))

(defn- pinned-module! [session search [module {:strs [parts source] :as row}] expected-source]
  (b/require! (and (= #{"source" "parts"} (set (keys row)))
                   (= expected-source source) (= part-roles (set (keys parts)))
                   (get parts "olean")
                   (apply = (map #(boolean (get parts %)) ["server" "private" "ir-sig" "ir"]))
                   (or (nil? source) (every? #(get parts %) ["ilean" "c"])))
              (str "invalid Lake prerequisite for " module))
  (let [olean (imports/find-olean search module)
        ir (str (inputs/interpreter-path olean))
        expected {"olean" olean "server" (str olean ".server") "private" (str olean ".private")
                  "ir-sig" (str ir ".sig") "ir" ir}]
    (into {}
      (keep (fn [[role pin]]
              (if pin
                (let [{:strs [path sha256]} pin
                      path (absolute-path! path)]
                  (b/require! (and (= #{"path" "sha256"} (set (keys pin)))
                                   (or (not (expected role)) (= (expected role) (str path))))
                              (str "Lake artifact route differs for " module " " role))
                  (if (expected role)
                    [(str path) (sha! sha256)]
                    (do (match-hash! session path sha256 "lake-module-artifact") nil)))
                (when-let [path (expected role)]
                  (inputs/observe! (:binding session) path "lake-absent-module-artifact" false)
                  (b/require! (not (Files/exists (b/path path) b/no-links))
                              (str "Lake prerequisite omitted an emitted part for " module " " role))
                  nil))))
      parts)))

(defn read!
  "Read an exact full configured handoff under the inherited lease. The returned checks are reusable through publication."
  [root request request-sha policy environment]
  (let [root (.toRealPath (b/path root) b/no-links)
        session (catalog/session root)
        lease! #(lock/verify-inherited! (.resolve root ".lake/BUILD.lock") (get environment "CCL_BUILD_LOCK_FD"))]
    (lease!)
    (let [{:strs [package_root configuration lakefile_sha256 source_manifest fraction_receipt executable_pins modules
                  canonical support module_pins sysroot search reuse_only] :as handoff}
          (read-pin! session {"path" (str (absolute-path! request)) "sha256" request-sha} "lake-audit-handoff")
          configured (assoc session :config (delay configuration))
          checked (checked-search! root environment)]
      (b/require! (and (= (get handoff "schema") schema)
                       (= (set (keys handoff))
                          #{"schema" "package_root" "configuration" "lakefile_sha256" "source_manifest"
                            "fraction_receipt" "executable_pins" "modules" "canonical" "support"
                            "module_pins" "sysroot" "search" "reuse_only"})
                       (= package_root (str root)) (= checked {:sysroot sysroot :search search})
                       (boolean? reuse_only) (map? configuration)
                       (= #{"name" "lean_lib" "lean_exe" "defaultTargets"} (set (keys configuration)))
                       (string? (get configuration "name")) (seq (get configuration "name"))
                       (every? #(vector? (get configuration %)) ["lean_lib" "lean_exe" "defaultTargets"]))
                  "Lake handoff package, configuration or search path differs")
      (match-hash! session (.resolve root "lakefile.lean") lakefile_sha256 "lake-package-configuration")
      (let [scope (catalog/select! configured [:audit true] #(census/discover-active root configuration true))
            sources (into {} (map (fn [path] (let [label (catalog/label root path)] [(catalog/module-name label) label]))) scope)
            manifest (build-scan/verify-manifest (read-pin! session source_manifest "lake-source-manifest"))
            required (into (set (keys sources)) (concat canonical support))]
        (b/require! (and (= (set (planning/modules! modules)) (set (keys sources)) (set (keys manifest)))
                         (contains? sources (get policy "regression_module"))
                         (= (planning/modules! canonical) (get policy "canonical"))
                         (= (planning/modules! support) (get policy "support"))
                         (= required (set (keys module_pins))))
                    "Lake handoff differs from the full configured axiom scope")
        (b/require! (integration-replay-selected? configuration modules)
                    "Lake handoff omitted the configured Integration replay target or root")
        (fraction-receipt! session fraction_receipt environment)
        (doseq [[module path] sources]
          (let [row (get manifest module)]
            (b/require! (= path (get row "path")) (str "Lake source route differs for " module))
            (match-hash! session (.resolve root ^String path) (get row "sha256") "lake-checked-source")))
        (let [executables (executable-pins! session configuration modules executable_pins)
              search-paths (mapv b/path search)
              compiled-hashes (into {} (mapcat (fn [[module _ :as pin]]
                                                  (pinned-module! session search-paths pin (get sources module)))
                                                module_pins))
              verify-current! (fn []
                                (lease!)
                                (catalog/verify-scopes! configured)
                                (inputs/verify-signatures! (:binding session))
                                (lease!))
              verify! (fn [prepared]
                        (lease!)
                        (b/require! (and (identical? (:binding session) (:binding prepared))
                                         (= search-paths (:search prepared))
                                         (= required (set (:roots prepared))))
                                    "compiled preparation differs from the Lake handoff scope")
                        (let [observed (into {} (map (juxt :path :sha256)) (get-in prepared [:compiled-response :inputs]))]
                          (doseq [[path sha256] compiled-hashes]
                            (b/require! (= sha256 (observed path)) (str "Lake compiled artifact hash differs: " path))))
                        (preparation/verify-resolutions! prepared)
                        (verify-current!))]
          (verify-current!)
          {:session configured :checked environment :search search :reuse-only reuse_only
           :verify! verify! :verify-current! verify-current!
           :output (.resolve (.getParent (absolute-path! request)) "result.json")
           :modules modules :fraction fraction_receipt :executable-pins executables
           :integration-executable (select-keys (get executables integration-target) [:path :sha256])
           :request-sha request-sha})))))
