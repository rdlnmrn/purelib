(ns module-test
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.string :as str]
            [purelib.artifacts.bytes :as b] [purelib.json :as j] [purelib.procfs :as procfs]
            [purelib.verification.module :as module] [purelib.verification.children :as children])
  (:import [java.nio.file Files Path FileVisitOption]))
(defn temporary [function]
  (let [root (Files/createTempDirectory "clojure-module-" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try (function root)
      (finally (with-open [paths (Files/walk root (make-array FileVisitOption 0))]
                 (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))
(defn run-module [root command options]
  (module/run! ["/bin/sh" "-c" command] "Fixture" (.resolve ^Path root "reports")
               (merge {:cwd root :output (.resolve root "out") :grace 0.08 :target-seconds nil} options)))
(defn gone-file? [root filename]
  (nil? (procfs/stat (Long/parseLong (str/trim (b/read-text (.resolve ^Path root filename)))))))

(deftest source-routing-retains-query-server-and-run-bypass
  (doseq [args [["--version"] ["--server" "Source.lean"] ["--worker" "Source.lean"]
               ["--run" "Source.lean"] ["-Doption=Source.lean"]]]
    (is (= {:mode :direct :command (into ["compiler"] args)}
           (module/plan "compiler" args {"CCL_MODULE_TIMEOUT_SECONDS" "invalid"}))))
  (is (= {:mode :source :command ["compiler" "One.lean" "Two.lean"] :module "One.lean,Two.lean" :timeout 300.0}
         (module/plan "compiler" ["One.lean" "Two.lean"] {"CCL_MODULE_TIMEOUT_SECONDS" "300"}))))
(deftest raw-signals-and-explicit-numerical-exits-stay-distinct
  (temporary
    (fn [root]
      (doseq [[command raw code] [["exit 0" 0 0] ["exit 7" 7 7] ["exit 137" 137 137]
                                  ["kill -KILL $$" -9 137] ["exit 143" 143 143] ["kill -TERM $$" -15 143]]]
        (let [result (run-module root command {}) record (j/read-file (get result "receipt"))]
          (is (= raw (get result "raw_exit_code"))) (is (= code (get result "exit_code")))
          (is (= (dissoc result "receipt") record)) (is (= [] (get result "errors")))
          (is (= 120.0 (get result "wall_timeout_seconds")))
          (is (= "rw-------" (java.nio.file.attribute.PosixFilePermissions/toString
                              (Files/getPosixFilePermissions (b/path (get result "receipt")) b/no-links)))))))))
(deftest timeout-with-zero-term-exit-and-closed-output-is-not-success
  (temporary
    (fn [root]
      (let [result (run-module root "trap 'exit 0' TERM; echo $$ > leader; exec 1>&- 2>&-; while :; do :; done" {:timeout 0.2})]
        (is (= 124 (get result "exit_code"))) (is (= 0 (get result "raw_exit_code")))
        (is (true? (get result "timed_out"))) (is (gone-file? root "leader"))
        (is (empty? (children/children)))))))
(deftest kernel-adoption-rejects-even-immediate-detached-orphans
  (temporary
    (fn [root]
      (let [result (run-module root "/usr/bin/setsid /bin/sh -c 'trap \"\" TERM; echo $$ > orphan; exec /bin/sleep 30' & while [ ! -s orphan ]; do :; done; exit 0" {})]
        (is (= 1 (get result "exit_code"))) (is (= 0 (get result "raw_exit_code")))
        (is (false? (get result "timed_out"))) (is (seq (get result "errors")))
        (is (gone-file? root "orphan")) (is (empty? (children/children)))))))
(deftest resistant-leader-and-detached-children-share-the-finite-grace
  (temporary
    (fn [root]
      (let [result (run-module root "trap '' TERM; echo $$ > leader; /usr/bin/setsid /bin/sh -c 'trap \"\" TERM; echo $$ > orphan; exec /bin/sleep 30' & while :; do :; done" {:timeout 0.2})]
        (is (= 124 (get result "exit_code"))) (is (= -9 (get result "raw_exit_code")))
        (is (gone-file? root "leader")) (is (gone-file? root "orphan"))
        (is (empty? (children/children)))))))
(deftest explicit-files-cwd-environment-and-named-receipt-retain-their-contract
  (temporary
    (fn [root]
      (let [input (.resolve root "input") error (.resolve root "err") receipt (.resolve root "named.json")
            _ (spit (str input) "input\n")
            result (run-module root "printf '%s\\n' \"$PWD\" \"$BOUND_VALUE\"; cat; printf err >&2"
                               {:input input :error error :environment {"BOUND_VALUE" "retained"} :receipt-path receipt})]
        (is (= 0 (get result "exit_code")))
        (is (= [(str root) "retained" "input"] (str/split-lines (b/read-text (.resolve root "out")))))
        (is (= "err" (b/read-text error))) (is (= (str receipt) (get result "receipt")))))))
(deftest repeated-jobs-reuse-the-caller-and-restore-subreaper-ownership
  (temporary
    (fn [root]
      (let [before (children/subreaper) results (mapv #(run-module root (str "printf " %) {}) (range 8))]
        (is (every? #(zero? (get % "exit_code")) results))
        (is (= 8 (count (set (map #(get % "receipt") results)))))
        (is (= before (children/subreaper))) (is (empty? (children/children)))))))
(deftest invalid-budgets-fail-before-spawn-and-receipt-failure-retains-the-owning-wait
  (temporary
    (fn [root]
      (doseq [options [{:timeout 0} {:timeout 301} {:timeout Double/NaN} {:grace 16} {:grace 0} {:target-seconds -1}]]
        (is (thrown? Exception (run-module root "touch UNEXPECTED" options))))
      (is (not (Files/exists (.resolve root "UNEXPECTED") b/no-links)))
      (let [target (Files/createDirectory (.resolve root "directory") (make-array java.nio.file.attribute.FileAttribute 0))
            error (try (run-module root "exit 7" {:receipt-path target}) nil (catch Exception error error))]
        (is (some? error)) (is (= 7 (get-in (ex-data error) [:report "raw_exit_code"])))
        (is (empty? (children/children)))))))

(let [result (run-tests 'module-test)]
  (shutdown-agents)
  (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1)))
