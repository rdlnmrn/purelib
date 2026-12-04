(ns papers-controller-test
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.string :as str]
            [purelib.artifacts.bytes :as b] [purelib.json :as j] [purelib.kernel.inputs :as inputs]
            [purelib.maintenance.papers :as papers] [purelib.verification.checkpoints :as checkpoints])
  (:import [java.nio.file Files Path OpenOption]))

(defn put! [^Path root name text]
  (let [path (.resolve root ^String name)]
    (Files/createDirectories (.getParent path) (make-array java.nio.file.attribute.FileAttribute 0))
    (Files/writeString path text (make-array OpenOption 0)) path))
(defn fixture [f]
  (let [root (Files/createTempDirectory "paper-controller-test-" (make-array java.nio.file.attribute.FileAttribute 0))]
    (doseq [relative papers/manuscripts] (put! root relative (str "\\documentclass{article}\n% " relative "\n\\begin{document}Fixture\\end{document}\n")))
    (put! root "papers/shared/macros.tex" "\\newcommand{\\fixture}{checked}\n")
    (put! root "papers/shared/references.bib" "@misc{fixture, title={Fixture}}\n")
    (put! root "papers/shared/layout.sty" "\\ProvidesPackage{layout}\n")
    (try (f root)
      (finally
        (Thread/interrupted)
        (with-open [paths (Files/walk root (make-array java.nio.file.FileVisitOption 0))]
          (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))
(defn pdf-path [^Path source] (.resolveSibling source (str/replace (str (.getFileName source)) #"\.tex$" ".pdf")))
(defn runner [calls behavior]
  (fn [name command {:keys [cwd directory] :as options}]
    (let [source (.resolve ^Path cwd ^String (second command))
          entry {:name name :command command :options options :source source}
          _ (swap! calls conj entry) controls (or (behavior entry) {})
          report (merge {"name" name "command" command "exit_code" 0 "raw_exit_code" 0 "timed_out" false "interrupted" false
                         "errors" [] "children_reaped" true "seconds" 0.01 "log" (str (.resolve ^Path directory (str name ".log")))}
                        (:report controls))]
      (put! directory (str name ".log") "retained native Tectonic output\n")
      (checkpoints/write! (.resolve ^Path directory (str name "-exit.json")) {"raw_exit_code" (get report "raw_exit_code")})
      (when-not (:omit-pdf controls)
        (let [pdf (pdf-path source)] (put! (.getParent pdf) (str (.getFileName pdf)) (if (:empty-pdf controls) "" "%PDF-1.5\nfixture\n"))))
      report)))
(defn options [root calls behavior]
  {:directory (.resolve ^Path root "reports") :environment {"PAPER_FIXTURE" "same invocation"} :run! (runner calls behavior)})

(deftest complete-four-paper-build-retains-order-owner-directories-limits-and-raw-receipts
  (fixture
    (fn [root]
      (let [calls (atom []) opts (options root calls (fn [_]))]
        (is (= 0 (papers/execute! root opts)))
        (is (= ["paper-1" "paper-2" "paper-3" "paper-4"] (mapv :name @calls)))
        (is (= papers/manuscripts (mapv #(str (.relativize root ^Path (:source %))) @calls)))
        (doseq [{:keys [name command source options]} @calls]
          (is (= ["tectonic" (str (.getFileName ^Path source))] command))
          (is (= (.getParent ^Path source) (:cwd options)))
          (is (= 300000 (:timeout-ms options))) (is (= 15000 (:grace-ms options)))
          (is (= {"PAPER_FIXTURE" "same invocation"} (:environment options)))
          (is (= {"raw_exit_code" 0} (j/read-file (.resolve ^Path (:directory opts) (str name "-exit.json")))))
          (is (= 0 (get (j/read-file (.resolve ^Path (:directory opts) (str name ".json"))) "raw_exit_code")))
          (is (pos? (Files/size (pdf-path source)))))))))
(deftest raw-failure-zero-exit-timeout-and-unknown-cleanup-stop-before-later-manuscripts
  (doseq [[failure expected] [[{"exit_code" 9 "raw_exit_code" 9} 9]
                              [{"exit_code" 0 "raw_exit_code" 7} 1]
                              [{"exit_code" 0 "raw_exit_code" 0 "timed_out" true} 1]
                              [{"exit_code" 130 "raw_exit_code" -15 "interrupted" true} 130]
                              [{"exit_code" 0 "raw_exit_code" 0 "children_reaped" false} 1]
                              [{"exit_code" 0 "raw_exit_code" 0 "errors" ["owned cleanup failed"]} 1]]]
    (fixture
      (fn [root]
        (let [calls (atom []) opts (options root calls (fn [{:keys [name]}] (when (= name "paper-2") {:report failure})))]
          (is (= expected (papers/execute! root opts)))
          (is (= ["paper-1" "paper-2"] (mapv :name @calls)))
          (is (= {"raw_exit_code" (get failure "raw_exit_code")} (j/read-file (.resolve ^Path (:directory opts) "paper-2-exit.json"))))
          (is (= (get failure "raw_exit_code") (get (j/read-file (.resolve ^Path (:directory opts) "paper-2.json")) "raw_exit_code")))
          (let [later (pdf-path (.resolve root ^String (nth papers/manuscripts 2)))]
            (is (not (Files/exists later b/no-links)))))))))
(deftest absent-or-empty-pdf-and-missing-native-status-never-pass
  (doseq [control [{:omit-pdf true} {:empty-pdf true} {:report {"exit_code" nil}}]]
    (fixture
      (fn [root]
        (let [calls (atom []) opts (options root calls (constantly control))]
          (is (thrown? Exception (papers/execute! root opts)))
          (is (= ["paper-1"] (mapv :name @calls)))
          (is (= {"raw_exit_code" 0} (j/read-file (.resolve ^Path (:directory opts) "paper-1-exit.json"))))
          (is (Files/isRegularFile (.resolve ^Path (:directory opts) "paper-1.json") b/no-links)))))))
(deftest all-manuscripts-must-exist-before-the-first-compiler-worker
  (doseq [missing [(first papers/manuscripts) (last papers/manuscripts)]]
    (fixture
      (fn [root]
        (Files/delete (.resolve root ^String missing))
        (let [calls (atom []) opts (options root calls (fn [_]))]
          (is (thrown? Exception (papers/execute! root opts)))
          (is (empty? @calls)))))))
(deftest manuscript-and-shared-typesetting-input-mutations-refuse-success
  (doseq [changed [(first papers/manuscripts) "papers/shared/macros.tex" "papers/shared/references.bib" "papers/shared/layout.sty"]]
    (fixture
      (fn [root]
        (let [calls (atom []) opts (options root calls (fn [_] (put! root changed "changed while the compiler was running\n") nil))]
          (is (thrown? Exception (papers/execute! root opts)))
          (is (= ["paper-1"] (mapv :name @calls)))
          (is (= {"raw_exit_code" 0} (j/read-file (.resolve ^Path (:directory opts) "paper-1-exit.json")))))))))
(deftest later-paper-cannot-change-a-completed-manuscript-or-add-unbound-tex
  (doseq [changed [(first papers/manuscripts) "papers/new-inputs/late.tex"]]
    (fixture
      (fn [root]
        (let [calls (atom []) opts (options root calls (fn [{:keys [name]}]
                                                      (when (= name "paper-2") (put! root changed "late changed typesetting input\n")) nil))]
          (is (thrown? Exception (papers/execute! root opts)))
          (is (= ["paper-1" "paper-2"] (mapv :name @calls)))
          (is (= {"raw_exit_code" 0} (j/read-file (.resolve ^Path (:directory opts) "paper-2-exit.json")))))))))
(deftest pdf-and-unrelated-note-output-do-not-enter-the-typesetting-input-census
  (fixture
    (fn [root]
      (let [calls (atom []) opts (options root calls (fn [_] (put! root "papers/shared/notes.txt" "unrelated generated note\n") nil))]
        (is (= 0 (papers/execute! root opts)))
        (is (= 4 (count @calls)))))))
(deftest public-help-and-usage-errors-never-invoke-the-build-controller
  (with-redefs [inputs/repository (fn [] (throw (Exception. "help accessed repository")))
                papers/execute! (fn [& _] (throw (Exception. "unexpected paper build")))]
    (doseq [args [["--help"] ["-h"]]]
      (let [output (java.io.StringWriter.)]
        (binding [*out* output] (is (= 0 (papers/main! args))))
        (is (str/includes? (str output) "build-papers.sh"))))
    (binding [*err* (java.io.StringWriter.)]
      (is (= 2 (papers/main! ["--unknown"])))
      (is (= 2 (papers/main! ["paper.tex"])))))
  (with-redefs [inputs/repository (constantly (b/path "/tmp/paper-test-root"))
                papers/execute! (fn [_] 9)]
    (is (= 9 (papers/main! [])))))

(when-not (some-> (resolve (quote purelib.testing/*in-process*)) deref)
  (let [result (run-tests 'papers-controller-test)]
    (shutdown-agents)
    (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1))))
