(ns purelib.verification.receipt
  "Portable full-completion evidence shared by verification and publication."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.files :as files] [purelib.compiled-graph :as transport]
            [purelib.kernel.inputs :as inputs] [purelib.runtime :as runtime]
            [purelib.maintenance.publication :as publication]
            [purelib.verification.inputs :as execution]
            [purelib.verification.checkpoints :as checkpoints] [purelib.verification.compatibility :as claims])
  (:import [java.nio.file Files Path CopyOption StandardCopyOption StandardOpenOption]
           [java.nio.channels FileChannel]))

(set! *warn-on-reflection* true)

(def schema "purelib-full-completion-v3")
(def stages [["verify" ["scripts/run-lake.sh" "--no-ansi" "--wfail" "build" "verify"]]])
(def ^:private lake-manifests #{"sources" "module-checks" "axioms" "modular" "tooling"})
(defn source!
  "Require a clean committed source, including unignored new files."
  [root environment]
  (let [context (execution/context root environment nil)
        query #(str/trim (execution/capture! context (into ["git"] %)))
        source (query ["rev-parse" "HEAD"]) tree (query ["rev-parse" "HEAD^{tree}"])]
    (b/require! (and (re-matches #"[0-9a-f]{40}" source) (re-matches #"[0-9a-f]{40}" tree)
                     (empty? (query ["status" "--porcelain" "--untracked-files=all"])))
                "release requires a clean committed source, including untracked files")
    {"source_commit" source "source_tree" tree}))
(defn- producer! [binding]
  (inputs/runtime! binding)
  (runtime/phase-key binding ['purelib.verification.lake 'purelib.verification.receipt]))
(defn- version! [root environment source]
  (binding [publication/*environment* environment]
    (publication/committed-package-version! root source)))
(defn- read-json! [binding path role]
  (b/require! (not (Files/isSymbolicLink path)) "completion receipt must not be a symlink")
  (transport/parse-json (b/utf8 (files/read! binding path role))))
(defn- pin! [binding path]
  (select-keys (inputs/observe! binding path "completion-evidence" true) [:sha256 :bytes]))
(defn- safe-path ^Path [directory relative]
  (b/require! (and (string? relative) (or (#{"summary.json" "lake-evidence.json"} relative) (re-matches #"logs/[0-9a-f]{64}\.log" relative)))
              "invalid completion evidence path")
  (let [path (.resolve ^Path directory ^String relative)]
    (b/require! (not-any? #(Files/isSymbolicLink %) [directory (.getParent path) path]) "completion evidence must not be a symlink") path))
(defn successful!
  "Require complete ordered results and successful owning waits for the expected plan."
  [summary expected]
  (let [stages (get summary "stages")]
    (b/require! (and (= "passed" (get summary "status")) (vector? stages) (= (count expected) (count stages)))
                "completion receipt requires the complete successful gate plan")
    (doseq [[[name command] result] (map vector expected stages)]
      (b/require! (and (= name (get result "name")) (= command (get result "command"))
                       (= 0 (get result "exit_code") (get result "raw_exit_code"))
                       (false? (get result "timed_out")) (false? (get result "interrupted"))
                       (true? (get result "children_reaped")) (= [] (get result "errors"))
                       (string? (get result "log")))
                  (str "completion gate has no clean successful owning wait: " name))) summary))
(defn lake-evidence!
  "Validate the full Lake target's output for the commit, tree and package version in this run."
  [binding path source version]
  (let [value (read-json! binding path "lake-verification-evidence")
        manifests (get value "manifests")]
    (b/require! (and (= "purelib-lake-release-evidence-v1" (get value "schema"))
                     (= "verify" (get value "target"))
                     (= source (select-keys value ["source_commit" "source_tree"]))
                     (string? version) (= version (get value "version"))
                     (map? manifests) (= lake-manifests (set (keys manifests))))
                "Lake verification evidence does not match the release run")
    (doseq [[name manifest] manifests]
      (b/require! (and (pos-int? (get manifest "bytes"))
                       (re-matches #"[0-9a-f]{64}" (get manifest "sha256" "")))
                  (str "invalid verified input manifest binding: " name)))
    value))
(defn- copy! [binding source ^Path target]
  (b/require! (not-any? #(Files/isSymbolicLink %) [source target (.getParent target)]) "completion evidence must not be a symlink")
  (let [pin (pin! binding source)]
    (Files/createDirectories (.getParent target) (make-array java.nio.file.attribute.FileAttribute 0))
    (if (Files/exists target b/no-links)
      (b/require! (= pin (pin! binding target)) "retained completion evidence changed")
      (let [temporary (Files/createTempFile (.getParent target) ".evidence-" ".pending" (make-array java.nio.file.attribute.FileAttribute 0))]
        (try
          (Files/copy ^Path source temporary ^"[Ljava.nio.file.CopyOption;" (into-array CopyOption [StandardCopyOption/REPLACE_EXISTING]))
          (b/require! (= (:sha256 pin) (b/file-sha temporary)) "completion evidence changed while copying")
          (inputs/verify-signatures! binding)
          (with-open [channel (FileChannel/open temporary (into-array java.nio.file.OpenOption [StandardOpenOption/WRITE]))] (.force channel true))
          (Files/move temporary target (into-array CopyOption [StandardCopyOption/ATOMIC_MOVE]))
          (with-open [channel (FileChannel/open (.getParent target) (into-array java.nio.file.OpenOption [StandardOpenOption/READ]))] (.force channel true))
          (finally (Files/deleteIfExists temporary))))) pin))
(defn seal!
  "Seal the complete current plan, source pin and independent retained stage logs.

  The bundle is portable: every referenced output is inside its directory. A
  summary alone cannot be admitted by the publisher."
  [root environment directory]
  (let [root (b/path root) directory (b/path directory) binding (inputs/bindings)
        source (source! root environment) producer (producer! binding)
        version (version! root environment (get source "source_commit"))
        summary (read-json! binding (.resolve directory "summary.json") "completion-summary")
        origin-source (select-keys summary (keys source))
        _ (successful! summary stages)
        _ (b/require! (= (claims/current) (get summary "verification_contracts")) "completion report has incompatible verification contracts")
        _ (b/require! (and (re-matches #"[0-9a-f]{40}" (get origin-source "source_commit" ""))
                           (= (get source "source_tree") (get origin-source "source_tree")))
                      "completion report must name the verified release source tree")
        context (execution/context root environment nil)
        _ (b/require! (= (get summary "inputs") (execution/snapshot! context)) "completion source snapshot changed")
        bundle (.resolve directory "evidence")
        lake-path (safe-path directory "lake-evidence.json")
        _ (lake-evidence! binding lake-path origin-source version)
        _ (b/require! (= (get summary "lake_evidence_sha256") (:sha256 (pin! binding lake-path)))
                      "Lake verification evidence changed after the successful build")
        lake-pin (assoc (copy! binding lake-path (safe-path bundle "lake-evidence.json")) :path "lake-evidence.json")
        portable-summary (merge summary source {"origin_source" origin-source})
        _ (Files/createDirectories bundle (make-array java.nio.file.attribute.FileAttribute 0))
        _ (checkpoints/write! (.resolve bundle "summary.json") portable-summary)
        summary-pin (pin! binding (.resolve bundle "summary.json"))
        logs (into (sorted-map)
               (for [result (get summary "stages") :let [path (b/path (get result "log")) pin (pin! binding path)
                                                         relative (str "logs/" (:sha256 pin) ".log")]]
                 [(get result "name") (assoc (copy! binding path (safe-path bundle relative)) :path relative)]))
        record (merge source {"schema" schema "producer" producer "verification_contracts" (claims/current) "plan" stages
                              "summary" (assoc summary-pin :path "summary.json") "logs" logs
                              "lake_evidence" lake-pin "version" version})
        path (.resolve bundle "receipt.json")]
    (inputs/verify-signatures! binding)
    (b/require! (= source (source! root environment)) "release source changed while sealing completion")
    (checkpoints/write! path record) path))
(defn verify!
  "Validate a sealed run for its exact source; current admission also checks producer and working tree.

  Historical publication records retain their original plan and producer. They
  remain verifiable after later tooling revisions, using their portable evidence."
  ([root source tree filename] (verify! root source tree filename {}))
  ([root source tree filename {:keys [current environment]}]
   (let [path (b/path filename) directory (.getParent path) binding (inputs/bindings)
         record (read-json! binding path "sealed-completion")
         checked-schema (get record "schema")
         _ (b/require! (and (#{schema "purelib-full-completion-v2" "purelib-full-completion-v1"} checked-schema) (= source (get record "source_commit"))
                            (= tree (get record "source_tree"))
                            (re-matches #"[0-9a-f]{64}" (get record "producer" ""))) "completion receipt does not match the release source")
         _ (b/require! (or (not current) (= checked-schema schema)) "current publication requires an exact Lake verification receipt")
         expected (if current stages (get record "plan"))
         _ (b/require! (and (vector? expected) (seq expected) (= expected (get record "plan"))) "completion receipt has a different gate plan")
         pin-file! (fn [pin]
                     (let [file (safe-path directory (get pin "path")) actual (pin! binding file)]
                       (b/require! (= actual {:sha256 (get pin "sha256") :bytes (get pin "bytes")}) "completion evidence changed") file))
         summary (read-json! binding (pin-file! (get record "summary")) "sealed-completion-summary")]
     (successful! summary expected)
     (b/require! (and (= source (get summary "source_commit")) (= tree (get summary "source_tree"))
                      (= (set (map first expected)) (set (keys (get record "logs"))))) "completion evidence has incomplete source or logs")
     (doseq [pin (vals (get record "logs"))] (pin-file! pin))
     (when (= checked-schema schema)
       (let [pin (get record "lake_evidence") origin (get summary "origin_source") version (get record "version")]
         (b/require! (and (= tree (get origin "source_tree")) (= "lake-evidence.json" (get pin "path"))
                          (= (get pin "sha256") (get summary "lake_evidence_sha256"))
                          (or (not current) (= version (version! root environment source))))
                     "Lake verification evidence has a different source or version")
         (lake-evidence! binding (pin-file! pin) origin version)))
     (when current
       (b/require! (= (claims/current) (get record "verification_contracts") (get summary "verification_contracts"))
                   "completion verification contracts changed")
       (b/require! (= (select-keys record ["source_commit" "source_tree"]) (source! root environment)) "completion source changed")
       (b/require! (= (get summary "inputs") (execution/snapshot! (execution/context root environment nil))) "completion source snapshot changed"))
     (inputs/verify-signatures! binding)
     {:record record :sha256 (:sha256 (pin! binding path)) :directory directory :path path})))
(defn install!
  "Copy a validated portable receipt into the publisher's durable record store, marker last."
  [verified destination]
  (let [destination (b/path destination) binding (inputs/bindings) record (:record verified)
        source (:directory verified) target (.resolve destination "receipt.json")]
    (b/require! (= (:sha256 verified) (:sha256 (pin! binding (:path verified)))) "completion receipt changed before installation")
    (doseq [pin (concat [(get record "summary")] (vals (get record "logs")) (when-let [evidence (get record "lake_evidence")] [evidence]))]
      (let [file (safe-path source (get pin "path")) expected {:sha256 (get pin "sha256") :bytes (get pin "bytes")}]
        (b/require! (= expected (pin! binding file)) "completion evidence changed before installation")
        (b/require! (= expected (copy! binding file (safe-path destination (get pin "path"))))
                    "completion evidence changed before installation")))
    (b/require! (= (:sha256 verified) (:sha256 (copy! binding (:path verified) target))) "completion receipt changed before installation")
    (inputs/verify-signatures! binding) target))
