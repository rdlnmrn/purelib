(ns purelib.source.observer
  "Replay candidate-bearing original sources with exact emitted and command ownership checks."
  (:require [clojure.string :as str]
            [purelib.artifacts.bytes :as b]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.preparation :as preparation]
            [purelib.artifacts.setup :as setup-artifacts]
            [purelib.compiled-graph :as transport]
            [purelib.files :as files]
            [purelib.json :as j]
            [purelib.kernel.inputs :as inputs]
            [purelib.kernel.witness :as witness]
            [purelib.process :as process]
            [purelib.profiling.build :as build]
            [purelib.profiling.trace :as trace]
            [purelib.source.commands :as commands]
            [purelib.source.facts :as facts])
  (:import [java.nio.file Files OpenOption Path]
           [java.nio.file.attribute FileAttribute]))

(set! *warn-on-reflection* true)

(defn- selected-path! [value]
  (let [path (b/path value)]
    (b/require! (= path (.normalize path)) (str "noncanonical source replay path: " path))
    path))

(defn- observe-setup! [binding search setup module]
  (let [data (transport/parse-json (b/utf8 (files/read! binding setup "source-replay-setup")))
        mappings (get data "importArts")]
    (b/require! (and (= module (get data "name")) (true? (get data "isModule"))
                     (nil? (get data "imports")) (map? (get data "options")) (map? mappings)
                     (vector? (get data "plugins")) (vector? (get data "dynlibs")))
                (str "unsupported source replay setup: " module))
    (doseq [[name entry] mappings
            :let [files (setup-artifacts/import-paths entry)
                  owner (b/path (imports/find-olean search name))
                  ir (inputs/interpreter-path owner)
                  allowed #{owner ir (b/path (str ir ".sig"))
                            (b/path (str owner ".server")) (b/path (str owner ".private"))}]]
      (b/require! (and (seq files) (= (count files) (count (set files)))
                       (some #{(str owner)} files) (every? #(allowed (selected-path! %)) files))
                  (str "source replay setup resolves a different import: " name))
      (doseq [path files] (inputs/observe! binding path "source-replay-import" true)))
    (mapv (fn [provider]
            (b/require! (and (string? provider) (seq provider) (.isAbsolute (Path/of provider (make-array String 0))))
                        (str "source replay provider is not absolute: " provider))
            (let [path (selected-path! provider)]
              (inputs/observe! binding path "source-replay-provider" true)
              path))
          (concat (get data "dynlibs") (map #(get % "path") (get data "plugins"))))))

(defn- checked-compiler! [binding compiler]
  (let [record (.resolve (.getParent (.getParent ^Path compiler)) "MODULE-GUARD.json")]
    (inputs/observe! binding record "source-replay-guard" true)
    (inputs/observe! binding compiler "source-replay-guard-launcher" true)
    (b/path (build/native-compiler! binding compiler))))

(defn- run-frontend! [registry command root environment input log]
  (let [result (process/run! registry (mapv str command)
                             {:cwd root :environment environment :input input :output log
                              :timeout-ms 120000 :grace-ms 15000})]
    (b/require! (process/successful? result)
                (str "source frontend failed with owning exit " (:raw-exit-code result)
                     (when (:timed-out result) " after the module watchdog") ". Log: " log))))

(defn replay!
  "Return verified command attribution for one current original source owner.

  The caller retains the build read lease and feeds the exact compiled input
  inventory and project search path used by its mathematical audit."
  [root checked prepared module source filename inventory]
  (let [^Path root (b/path root) search (:search prepared) binding (:binding prepared)
        parts (names/parse module)
        _ (b/require! (and (seq parts) (every? #(and (= 1 (first %)) (not (str/includes? (second %) "/"))) parts))
                      "unsupported original source module name")
        name (str/join "/" (map second parts)) file (.resolve root (str name ".lean"))
        olean (.resolve root (str ".lake/build/lib/lean/" name ".olean"))
        ilean (.resolve root (str ".lake/build/lib/lean/" name ".ilean"))
        code (.resolve root (str ".lake/build/ir/" name ".c"))
        setup (.resolve root (str ".lake/build/ir/" name ".setup.json"))
        trace (.resolve root (str ".lake/build/lib/lean/" name ".trace"))
        _ (b/require! (and (= file (b/path filename) (.toRealPath file b/no-links))
                           (= olean (b/path (imports/find-olean search module))))
                      (str "source replay selected a different original owner: " module))
        trace-data (transport/parse-json (b/utf8 (files/read! binding trace "source-replay-build-trace")))
        [recorded overrides] (trace/compiler-command trace trace-data)
        expected [file "-o" olean "-i" ilean "-c" code "--setup" setup "--json"]
        _ (b/require! (and (= (mapv str expected) (subvec recorded 1)) (= #{"LEAN_PATH"} (set (keys overrides))))
                      (str "source replay trace differs from the original build recipe: " module))
        compiler (checked-compiler! binding (.resolve (b/path (get checked "LEAN_SYSROOT")) "bin/lean"))
        recorded-compiler (checked-compiler! binding (selected-path! (first recorded)))
        compiler-pin (fn [path] (:sha256 (inputs/observe! binding path "source-replay-native-compiler" true)))
        _ (b/require! (= (compiler-pin compiler) (compiler-pin recorded-compiler)) "source replay native compiler differs from the original build")
        providers (observe-setup! binding search setup module)
        source-bytes (files/read! binding file "source-replay-original-source")
        _ (b/require! (= source (b/utf8 source-bytes)) "source replay input differs from scanned bytes")
        sha (get-in @binding [:rows (str file) :sha256])
        ir (inputs/interpreter-path olean)
        outputs [olean (b/path (str olean ".server")) (b/path (str olean ".private"))
                 (b/path (str ir ".sig")) ir ilean code]
        compiled (get-in prepared [:artifact-inputs "files"])
        output-shas (mapv #(:sha256 (inputs/observe! binding % "source-replay-original-output" true)) outputs)
        _ (doseq [[path sha] (take 5 (map vector outputs output-shas))]
            (b/require! (= sha (get compiled (str (preparation/canonical path))))
                        (str "source replay output differs from the audited bytes: " path)))
        observer (.resolve root "scripts/verification/SourceCommandObserver.lean")
        driver-source (b/utf8 (files/read! binding observer "source-replay-command-observer"))
        driver-imports (vec (distinct (into ["Init"] (map first (facts/imports driver-source)))))
        driver-inputs (preparation/compiled! binding driver-imports search)
        environment (witness/compiler-environment checked (mapv str search))
        _ (doseq [executable (cons compiler providers)] (witness/compiler-runtime! binding executable environment))
        directory (Files/createTempDirectory "purelib-source-replay-" (make-array FileAttribute 0))
        input (.resolve directory "source.lean")
        replay (mapv #(.resolve directory ^String %) ["Module.olean" "Module.olean.server" "Module.olean.private" "Module.ir.sig" "Module.ir" "Module.ilean" "Module.c"])
        journal (.resolve directory "commands.json")
        registry (process/registry)]
    (try
      (Files/write input ^bytes source-bytes ^"[Ljava.nio.file.OpenOption;" (make-array OpenOption 0))
      (run-frontend! registry [compiler "--stdin" file "-o" (nth replay 0) "-i" (nth replay 5) "-c" (nth replay 6)
                               "--setup" setup "--json" "-DwarningAsError=true"]
                     root environment input (.resolve directory "replay.log"))
      (doseq [[path expected] (map vector replay output-shas)]
        (b/require! (and (Files/isRegularFile path b/no-links) (= expected (b/file-sha path)))
                    (str "source did not reproduce complete checked emission: " path)))
      (run-frontend! registry [compiler "-DwarningAsError=true" "--run" observer file setup journal sha]
                     root environment input (.resolve directory "observer.log"))
      (let [result (commands/decode (j/read-file journal) module file source inventory)]
        (preparation/verify-resolutions! prepared)
        (preparation/verify-resolutions! driver-inputs)
        (inputs/verify-signatures! binding)
        (witness/remove-tree! directory)
        result)
      (finally (process/stop! registry)))))
