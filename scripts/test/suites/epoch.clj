(ns purelib.test.epoch
  "Completed foreign checkpoints and exact finite compiler DAG failure boundaries."
  (:require [clojure.test :refer [deftest is]] [clojure.string :as str] [purelib.testing :as t]
            [purelib.testing.epoch :as fixture] [purelib.artifacts.bytes :as b] [purelib.json :as j]
            [purelib.toolchain.epoch :as epoch] [purelib.toolchain.epoch-job :as job] [purelib.procfs :as procfs]
            [purelib.toolchain.core-bootstrap :as core]
            [purelib.testing.native :as native] [purelib.artifacts.inputs :as compiled]
            [purelib.verification.children :as children] [purelib.jvm :as jvm])
  (:import [java.nio.file Files] [java.lang ProcessHandle]
           [java.util.concurrent Callable ExecutionException Executors Future TimeUnit]))

(defn- run-parallel! [items f]
  (let [items (vec items)
        pool (Executors/newFixedThreadPool (max 1 (count items)))]
    (try
      (let [futs (mapv (fn [item] (.submit pool ^Callable (bound-fn [] (f item)))) items)]
        (mapv (fn [^Future fut]
                (try (.get fut)
                     (catch ExecutionException e (throw (or (.getCause e) e)))))
              futs))
      (finally
        (.shutdownNow pool)
        (.awaitTermination pool 15 TimeUnit/SECONDS)))))

(defn- await! [predicate seconds message]
  (let [deadline (+ (System/nanoTime) (* seconds 1000000000))]
    (loop [] (when-not (predicate) (b/require! (< (System/nanoTime) deadline) message) (Thread/sleep 10) (recur)))))

(deftest completed-worker-receipt-survives-coordinator-sigkill-and-resumes-without-emission
  (t/with-temp [root "epoch-coordinator-crash-"]
    (let [{:keys [request output]} (fixture/fresh! root {"A" []} {"A" "wait"})
          state-file (children/within!
                       (fn [scope]
                         (children/spawn! scope
                           (jvm/command {:heap-mib 512} ["-m" "purelib.toolchain.epoch" "--request" (str request) "--out" (str output) "--jobs" "1"])
                           {:cwd root :environment t/*environment* :output (.resolve root "coordinator.log")})
                         (await! #(Files/exists (.resolve root "WAITING") b/no-links) 60 "epoch compiler did not start")
                         (let [state-file (with-open [paths (Files/walk (.resolve output "jobs") (make-array java.nio.file.FileVisitOption 0))]
                                            (first (filter #(= "STATE.json" (str (.getFileName %))) (iterator-seq (.iterator paths)))))
                               worker (get-in (j/read-file state-file) ["worker_owner" "pid"])
                               leader (:leader (children/status scope))]
                           (.destroyForcibly (.orElse (ProcessHandle/of leader) nil))
                           (await! #(some? (children/poll! scope)) 10 "coordinator owning wait did not complete")
                           (is (= -9 (:raw-exit-code (children/poll! scope))))
                           (t/put! root "RELEASE" "complete the owned finite job")
                           ;; Let the adopted worker publish normally before scope cleanup reaps it.
                           (await! #(= "Z" (:state (procfs/stat worker))) 20 "disconnected worker did not finish its receipt")
                           ;; The deliberately killed coordinator cannot close its remaining
                           ;; pool helpers. Reap the whole adopted scope after the worker exits.
                           (children/terminate! scope 15000)
                           state-file)) {})
          receipt (.resolveSibling state-file "COMPILE.json") record (j/read-file receipt)
          original (fixture/snapshots (.getParent state-file))]
      (is (= 0 (get record "exit_code")))
      (is (= (set job/emitted-parts) (set (keys (get record "parts")))))
      (is (= "TERMINAL" (get (j/read-file state-file) "status")))
      (is (not (Files/exists (.resolve output "EPOCH.json") b/no-links)))
      (is (= 0 (get (epoch/run! request output 1) "worker_jvm_starts")))
      (is (= original (fixture/snapshots (.getParent state-file))))
      (is (= "compiled\n" (b/read-text (.resolve root "counts/A")))))))

(deftest ^{:kernel true :memory-gib 6} native-source-chain-reuses-complete-private-and-code-emissions
  (native/with-fixture! {:compile? false}
    (fn [{:keys [package source-dir library guard environment]}]
      (let [compiled (native/compiled-init library)
            core (get-in compiled [:inventory :modules])
            by-path (into {} (map (fn [{:keys [path bytes sha256]}]
                                    [path {"path" path "bytes" bytes "sha256" sha256}]))
                          (:inputs compiled))
            graph (into {"CljWitnessFixture.Base" ["Init"] "CljWitnessFixture.Leaf" ["CljWitnessFixture.Base"]}
                        (map (juxt :name :imports) core))
            sources (mapv #(hash-map "module" (str "CljWitnessFixture." %) "immutable" (fixture/pin (.resolve source-dir (str % ".lean")))) ["Base" "Leaf"])
            rows (vec (for [{:keys [name files]} core part job/parts
                            :let [target (str (str/replace (first files) #"[.]olean$" "") part)]]
                        {"module" name "part" part "immutable" (or (get by-path target) (fixture/pin (b/path target)))}))
            recovery (fixture/put! package "recovery.json" {"rows" rows "original_sources" sources})
            contexts (fixture/put! package "contexts.json" {"rows" (mapv #(hash-map "module" (get % "module") "package" "clojure-witness-fixture" "isModule" true) sources)})
            graph-path (fixture/put! package "graph.json" graph)
            prefix (b/path (get (j/read-file (.resolve guard "MODULE-GUARD.json")) "prefix"))
            request (fixture/put! package "epoch-request.json"
                      {"root_private_compilation_authorized" true "source_in_place" true "host" (fixture/pin (.resolve prefix "bin/lean"))
                       "recovery" (fixture/pin recovery) "contexts" (fixture/pin contexts) "full_import_graph" (fixture/pin graph-path)
                       "topological_order" ["CljWitnessFixture.Leaf" "CljWitnessFixture.Base"]})
            output (.resolve package ".lake/epoch")]
        (binding [t/*environment* environment]
          (let [command [(str (.resolve (t/root) "scripts/toolchain/epoch_worker.sh")) "--request" (str request) "--out" (str output) "--jobs" "2"]]
            (t/exec! command)
            (let [result (j/read-file (.resolve output "EPOCH.json"))]
              (is (= 1 (get result "worker_jvm_starts")))
              (is (= ["CljWitnessFixture.Base" "CljWitnessFixture.Leaf"] (mapv #(get % "module") (get result "compiled_rows")))))
            (doseq [[_ record] (fixture/receipts output)]
              (is (= (set job/emitted-parts) (set (keys (get record "parts")))))
              (is (= 0 (get record "raw_exit_code"))))
            (is (= ["CljWitnessFixture.Leaf"] (get-in (compiled/execute {"modules" ["CljWitnessFixture.Leaf"] "search" [(str (.resolve output "resolver")) (str library)] "mode" "inventory"}) [:inventory :roots])))
            (let [warm (epoch/run! request output 2)]
              (is (= 0 (get warm "worker_jvm_starts"))))))))))

(deftest complete-foreign-bytes-reuse-without-treating-historical-ids-as-live-leases
  (t/with-temp [root "epoch-foreign-"]
    (let [{:keys [request output directory preserved]} (fixture/foreign! root {})
          result (epoch/run! request output 1)]
      (is (Files/isRegularFile (.resolve output "EPOCH.json") b/no-links))
      (is (= 0 (get result "worker_jvm_starts")))
      (is (= preserved (fixture/snapshots directory))))))

(deftest incomplete-stale-or-nonterminal-foreign-work-is-preserved-and-rejected
  (doseq [options [{:complete false :state "RUNNING"} {:stale true} {:state "RUNNING"}]]
    (t/with-temp [root "epoch-foreign-rejection-"]
      (let [{:keys [request output directory preserved]} (fixture/foreign! root options)]
        (is (thrown? Exception (epoch/run! request output 1)))
        (is (not (Files/exists (.resolve output "EPOCH.json") b/no-links)))
        (is (= preserved (fixture/snapshots directory)))))))

(deftest dag-emits-complete-parts-and-reuses-without-worker-startup
  (t/with-temp [root "epoch-dag-"]
    (let [{:keys [request output]} (fixture/fresh! root {"A" [] "B" [] "C" ["A" "B"] "D" ["C"]} {})
          result (epoch/run! request output 1) records (fixture/receipts output)]
      (is (= 1 (get result "worker_jvm_starts")))
      (is (= ["B" "A" "C" "D"] (mapv #(get % "module") (get result "compiled_rows"))))
      (is (= (* 4 (count job/parts)) (count (get result "rows"))))
      (doseq [[name record] records]
        (is (= (set job/emitted-parts) (set (keys (get record "parts")))))
        (is (= job/pass (get record "status")))
        (is (= [] (get record "live_handles"))) (is (= 0 (get record "raw_exit_code")))
        (is (= "compiled\n" (b/read-text (.resolve root (str "counts/" name)))))
        (is (Files/isRegularFile (b/path (get-in record ["log" "path"])) b/no-links)))
      (is (= #{"A" "B" "C"} (set (map #(get % "module") (get-in records ["D" "key" "all_import_parts"])))))
      (let [preserved (fixture/snapshots (.resolve output "jobs")) again (epoch/run! request output 1)]
        (is (= 0 (get again "worker_jvm_starts")))
        (is (= preserved (fixture/snapshots (.resolve output "jobs"))))))))

(deftest bootstrap-subset-follows-indirect-imports
  (is (= ["Lean.Expr" "Lean.AddDecl"]
         (core/topological {"Lean.AddDecl" ["Lean.OriginalConstKind"]
                            "Lean.OriginalConstKind" ["Lean.Expr"]
                            "Lean.Expr" []}
                           ["Lean.AddDecl" "Lean.Expr"]))))

(deftest combined-epoch-requires-all-owners-and-binds-the-worker-environment
  (t/with-temp [root "combined-epoch-"]
    (let [{:keys [request output]} (fixture/fresh! root {"Init" [] "Lean" ["Init"] "Std" ["Init"]} {})
          full (assoc (j/read-file request) "regenerate_all_core" true "installed_core_owners" ["Init" "Lean" "Std"]
                     "compiler_environment" core/compiler-environment)]
      (doseq [invalid [(assoc full "topological_order" ["Init" "Lean"])
                       (assoc full "compiler_environment" {"MIMALLOC_EAGER_COMMIT" "1"})]]
        (j/write-file! request invalid false)
        (is (thrown-with-msg? Exception #"incomplete combined Core epoch request" (epoch/run! request output 1)))
        (is (not (Files/exists (.resolve output "EPOCH.json") b/no-links))))
      (j/write-file! request full false)
      (let [report (epoch/run! request output 1)
            records (fixture/receipts output)]
        (is (= #{"Init" "Lean" "Std"} (set (map #(get % "module") (get report "compiled_rows")))))
        (is (= #{"Init" "Lean" "Std"} (set (keys records))))
        (is (every? #(= core/compiler-environment (get-in % ["key" "compiler_environment"])) (vals records)))
        (is (= 0 (get (epoch/run! request output 1) "worker_jvm_starts")))))))

(deftest failed-emission-keeps-completed-parents-and-never-dispatches-children
  (run-parallel! ["fail" "missing" "mutate"]
    (fn [failure]
      (t/with-temp [root "epoch-emission-failure-"]
        (let [{:keys [request output]} (fixture/fresh! root {"A" [] "B" ["A"] "C" ["B"]} {"B" failure})]
          (is (thrown? Exception (epoch/run! request output 1)))
          (is (not (Files/exists (.resolve output "EPOCH.json") b/no-links)))
          (let [records (fixture/receipts output)]
            (is (= #{"A" "B"} (set (keys records))))
            (is (= 0 (get-in records ["A" "exit_code"])))
            (is (= (if (= failure "fail") 7 1) (get-in records ["B" "exit_code"])))
            (is (= (if (= failure "fail") 7 0) (get-in records ["B" "raw_exit_code"])))
            (is (= {} (get-in records ["B" "parts"])))
            (is (not (Files/exists (.resolve root "counts/C") b/no-links)))
            (is (thrown-with-msg? Exception #"Preserved prior semantic failure" (epoch/run! request output 1)))
            (doseq [name ["A" "B"]] (is (= "compiled\n" (b/read-text (.resolve root (str "counts/" name))))))))))))

(deftest fresh-worker-timeouts-stop-even-a-resistant-compiler-without-publishing-success
  (run-parallel! [false true]
    (fn [resist]
      (t/with-temp [root "epoch-watchdog-"]
        (let [{:keys [request output host]} (fixture/fresh! root {"CacheReader" []} {})
              body (str "#!/bin/sh\ntrap 'touch " (t/quote-shell (.resolve root "terminated"))
                        (if resist "'" "; exit 0'") " TERM\nprintf '%s' $$ > " (t/quote-shell (.resolve root "pid"))
                        "\nwhile :; do sleep .02; done\n")]
          (t/executable! root "synthetic-compiler" body)
          (j/write-file! request (assoc (j/read-file request) "host" (fixture/pin host)) false)
          (is (thrown? Exception (epoch/run! request output 1 {:timeout-ms 900 :grace-ms 200})))
          (is (Files/isRegularFile (.resolve root "terminated") b/no-links))
          (is (not (Files/exists (.resolve output "EPOCH.json") b/no-links)))
          (let [row (get (fixture/receipts output) "CacheReader")]
            (is (true? (get row "timed_out"))) (is (= 124 (get row "exit_code")))
            (is (= {} (get row "parts"))) (is (= -15 (get row "raw_exit_code"))))
          (is (nil? (procfs/stat (parse-long (str/trim (b/read-text (.resolve root "pid"))))))))))))
