(ns purelib.worktrees-test
  (:require [clojure.test :refer [deftest is run-tests]]
            [purelib.maintenance.worktrees :as worktrees]
            [purelib.artifacts.bytes :as b] [purelib.json :as j])
  (:import [java.nio.file Files Path AtomicMoveNotSupportedException]))

(def ^:dynamic *parent* nil)
(defn repository! [name]
  (let [root (.resolve (b/path *parent*) name)
        _ (Files/createDirectories root (make-array java.nio.file.attribute.FileAttribute 0))
        root (.toRealPath root b/no-links)]
    (doseq [args [["init" "--quiet" "-b" "master"] ["config" "user.name" "Clojure fixture"]
                 ["config" "user.email" "worktree@example.invalid"] ["config" "commit.gpgsign" "false"]
                 ["config" "core.hooksPath" "/dev/null"] ["config" "maintenance.auto" "false"]
                 ["config" "gc.auto" "0"] ["config" "core.fsmonitor" "false"]]]
      (worktrees/git! root args))
    (spit (str (.resolve root ".gitignore")) "/.worktrees/\n/.lake/\n*.cache\n")
    (spit (str (.resolve root "source.txt")) "original\n")
    (worktrees/git! root ["add" "."])
    (worktrees/git! root ["commit" "--quiet" "-m" "Fixture"])
    root))
(defn cache! [target]
  (let [path (.resolve ^Path target ".lake/checkpoints/data")]
    (Files/createDirectories (.getParent path) (make-array java.nio.file.attribute.FileAttribute 0))
    (spit (str path) "old checkpoint") path))
(defn receipt [root]
  (with-open [paths (Files/walk (.resolve ^Path root ".worktrees/.retired") (make-array java.nio.file.FileVisitOption 0))]
    (let [path (first (filter #(= "retirement.json" (str (.getFileName ^Path %))) (iterator-seq (.iterator paths))))]
      [path (j/read-file path)])))

(deftest removal-failure-restores-every-store
  (let [root (repository! "remove-failure") target (worktrees/create! root "topic" "master") data (cache! target)
        git worktrees/git!]
    (with-redefs [worktrees/git! (fn [root args & options]
                                  (if (= ["worktree" "remove"] (subvec (vec args) 0 (min 2 (count args))))
                                    (throw (ex-info "read-only administration" {}))
                                    (git root args (if (seq options) (first options) true))))]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"retirement failed"
            (worktrees/retire! root root "topic" "master"))))
    (is (= "old checkpoint" (slurp (str data))))
    (let [[_ record] (receipt root)]
      (is (= "failed" (get record "status")))
      (is (= [] (get record "retained_ignored"))))))

(deftest cross-device-moves-have-no-copy-fallback
  (let [root (repository! "cross-device") target (worktrees/create! root "topic" "master") data (cache! target)
        move @#'worktrees/move!]
    (with-redefs-fn {#'worktrees/move!
                    (fn [source destination]
                      (if (= source (.resolve target ".lake"))
                        (throw (AtomicMoveNotSupportedException. (str source) (str destination) "cross-device"))
                        (move source destination)))}
      #(is (thrown-with-msg? clojure.lang.ExceptionInfo #"cross-device"
             (worktrees/retire! root root "topic" "master"))))
    (is (= "old checkpoint" (slurp (str data))))))

(deftest concurrent-ignored-work-keeps-both-generations
  (let [root (repository! "new-store") target (worktrees/create! root "topic" "master") _ (cache! target)
        ignored worktrees/ignored-paths calls (atom 0)]
    (with-redefs [worktrees/ignored-paths
                  (fn [path]
                    (when (= 2 (swap! calls inc))
                      (Files/createDirectories (.resolve target ".lake") (make-array java.nio.file.attribute.FileAttribute 0))
                      (spit (str (.resolve target ".lake/new")) "new checkpoint"))
                    (ignored path))]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"new ignored data"
            (worktrees/retire! root root "topic" "master"))))
    (is (= "new checkpoint" (slurp (str (.resolve target ".lake/new")))))
    (let [[path record] (receipt root)]
      (is (= [".lake"] (get record "retained_ignored")))
      (is (= "old checkpoint" (slurp (str (.resolve (.getParent ^Path path) "ignored/.lake/checkpoints/data"))))))))

(deftest tracked-edits-during-preservation-are-kept
  (let [root (repository! "new-edit") target (worktrees/create! root "topic" "master") data (cache! target)
        move @#'worktrees/move!]
    (with-redefs-fn {#'worktrees/move!
                    (fn [source destination]
                      (let [result (move source destination)]
                        (when (= source (.resolve target ".lake"))
                          (spit (str (.resolve target "source.txt")) "new work"))
                        result))}
      #(is (thrown-with-msg? clojure.lang.ExceptionInfo #"changed during retirement"
             (worktrees/retire! root root "topic" "master"))))
    (is (= "new work" (slurp (str (.resolve target "source.txt")))))
    (is (= "old checkpoint" (slurp (str data))))))

(deftest partial-removal-retains-the-archive-and-recovery-record
  (let [root (repository! "partial-remove") target (worktrees/create! root "topic" "master") _ (cache! target)
        git worktrees/git!]
    (with-redefs [worktrees/git!
                  (fn [root args & options]
                    (let [result (git root args (if (seq options) (first options) true))]
                      (when (= ["worktree" "remove"] (subvec (vec args) 0 (min 2 (count args))))
                        (throw (ex-info "administrative failure after removal" {})))
                      result))]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"recovery receipt"
            (worktrees/retire! root root "topic" "master"))))
    (is (not (Files/exists target b/no-links)))
    (let [[path record] (receipt root)]
      (is (= "failed" (get record "status")))
      (is (= [".lake"] (get record "retained_ignored")))
      (is (= "old checkpoint" (slurp (str (.resolve (.getParent ^Path path) "ignored/.lake/checkpoints/data"))))))))

(deftest newly-locked-checkout-is-not-unlocked-or-removed
  (let [root (repository! "new-lock") target (worktrees/create! root "topic" "master") data (cache! target)
        ignored worktrees/ignored-paths calls (atom 0)]
    (with-redefs [worktrees/ignored-paths
                  (fn [path]
                    (when (= 2 (swap! calls inc)) (worktrees/git! root ["worktree" "lock" (str target)]))
                    (ignored path))]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"ownership or lock changed"
            (worktrees/retire! root root "topic" "master"))))
    (is (= "old checkpoint" (slurp (str data))))
    (is (some #(contains? % "locked") (worktrees/inventory root)))))

(defn run-suite [parent]
  (binding [*parent* parent]
    (let [result (run-tests 'purelib.worktrees-test)]
      (b/require! (and (= 6 (:test result)) (zero? (+ (:fail result) (:error result)))) "worktree transaction regressions failed"))))
