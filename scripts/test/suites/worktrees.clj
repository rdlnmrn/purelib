(ns purelib.test.worktrees
  "Task checkout boundaries, retained ignored data and real process-use protection."
  (:require [clojure.test :refer [deftest is]] [purelib.testing :as t]
            [purelib.artifacts.bytes :as b] [purelib.json :as j] [purelib.maintenance.worktrees :as worktrees])
  (:import [java.nio.file Files Path StandardCopyOption]))

(defn- repository! [root]
  (t/git! root "init" "--quiet" "-b" "master")
  (doseq [[key value] [["user.name" "Fixture"] ["user.email" "fixture@example.invalid"] ["commit.gpgsign" "false"] ["core.hooksPath" "/dev/null"]]]
    (t/git! root "config" key value))
  (t/put! root ".gitignore" "/.worktrees/\n/.lake/\n*.cache\n") (t/put! root "source.txt" "original\n")
  (t/git! root "add" ".") (t/git! root "commit" "--quiet" "-m" "Fixture"))
(defn- cache! [target] (t/put! target ".lake/checkpoints/data.bin" (byte-array [0 -1 10 7])))
(defn- receipt [root]
  (with-open [paths (Files/walk (.resolve root ".worktrees/.retired") (make-array java.nio.file.FileVisitOption 0))]
    (let [file (first (filter #(= "retirement.json" (str (.getFileName %))) (iterator-seq (.iterator paths))))]
      [file (j/read-file file)])))

(deftest nested-creation-and-retirement-preserve-ignored-bytes-links-and-branch
  (t/with-temp [root "task-worktrees-"]
    (repository! root)
    (let [target (worktrees/create! root "topic/subject" "master") data (cache! target)
          original (vec (Files/readAllBytes data)) head (t/git! target "rev-parse" "HEAD")]
      (Files/createSymbolicLink (.resolve target "link.cache") (Path/of "source.txt" (make-array String 0)) (make-array java.nio.file.attribute.FileAttribute 0))
      (is (= root (worktrees/original-root target)))
      (is (= "topic/subject" (t/git! target "branch" "--show-current")))
      (worktrees/retire! root root "topic/subject" "master")
      (is (not (Files/exists target b/no-links)))
      (is (= head (t/git! root "rev-parse" "topic/subject")))
      (let [[file record] (receipt root) ignored (.resolve (.getParent file) "ignored")]
        (is (= "retired" (get record "status")))
        (is (= original (vec (Files/readAllBytes (.resolve ignored ".lake/checkpoints/data.bin")))))
        (is (= "source.txt" (str (Files/readSymbolicLink (.resolve ignored "link.cache")))))))))

(deftest invalid-dirty-unmerged-locked-and-nested-worktrees-are-protected
  (t/with-temp [root "worktree-protections-"]
    (repository! root)
    (doseq [name ["master" "../escape" "--orphan"]] (is (thrown? Exception (worktrees/create! root name "master"))))
    (let [target (worktrees/create! root "subject" "master")]
      (cache! target)
      (is (thrown? Exception (worktrees/create! root "subject" "master")))
      (is (thrown? Exception (worktrees/create! root "bad-base" "--output=unwanted")))
      (t/put! target "source.txt" "dirty\n")
      (is (thrown-with-msg? Exception #"tracked changes" (worktrees/retire! root root "subject" "master")))
      (t/git! target "add" "source.txt") (t/git! target "commit" "--quiet" "-m" "Unmerged")
      (is (thrown-with-msg? Exception #"not contained" (worktrees/retire! root root "subject" "master")))
      (t/git! target "reset" "--hard" "master") (t/git! root "worktree" "lock" (str target))
      (is (thrown-with-msg? Exception #"locked" (worktrees/retire! root root "subject" "master")))
      (t/git! root "worktree" "unlock" (str target))
      (let [child (.resolve target ".worktrees/child")]
        (t/git! root "worktree" "add" "-b" "child" (str child) "master")
        (is (thrown? Exception (worktrees/retire! root root "subject" "master")))))))

(deftest symlinks-and-missing-ignore-rules-cannot-redirect-archives
  (t/with-temp [root "worktree-symlinks-"]
    (repository! root)
    (t/put! root ".gitignore" "/.lake/\n")
    (is (thrown-with-msg? Exception #"ignore" (worktrees/create! root "subject" "master")))
    (t/put! root ".gitignore" "/.worktrees/\n/.lake/\n*.cache\n")
    (let [outside (.resolve root ".lake/outside") storage (.resolve root ".worktrees")]
      (Files/createDirectories outside (make-array java.nio.file.attribute.FileAttribute 0))
      (Files/createSymbolicLink storage outside (make-array java.nio.file.attribute.FileAttribute 0))
      (is (thrown-with-msg? Exception #"symlink" (worktrees/create! root "subject" "master")))
      (Files/delete storage)
      (let [target (worktrees/create! root "subject" "master") data (cache! target)]
        (Files/createSymbolicLink (.resolve storage ".retired") outside (make-array java.nio.file.attribute.FileAttribute 0))
        (is (thrown-with-msg? Exception #"symlink" (worktrees/retire! root root "subject" "master")))
        (is (= [0 -1 10 7] (vec (Files/readAllBytes data))))))))

(deftest live-cwd-open-files-and-executables-block-retirement
  (t/with-temp [root "worktree-processes-"]
    (repository! root)
    (let [target (worktrees/create! root "subject" "master") executable (.resolve target ".lake/sleep")]
      (cache! target)
      (Files/copy (b/path "/bin/sleep") executable (into-array java.nio.file.CopyOption [StandardCopyOption/COPY_ATTRIBUTES]))
      (doseq [[command cwd] [[["/bin/sleep" "60"] target]
                             [["sh" "-c" "exec 3<\"$1\"; exec sleep 60" "fixture" (str (.resolve target "source.txt"))] root]
                             [[(str executable) "60"] root]]]
        (t/with-child! command {:cwd cwd :output (.resolve root ".lake/child.log")}
          (fn [{:keys [pid]} _]
            (let [deadline (+ (System/nanoTime) 10000000000)]
              (loop []
                (when-not (some #{pid} (worktrees/active-processes target))
                  (b/require! (< (System/nanoTime) deadline) (str "test child did not use worktree: " command))
                  (Thread/sleep 5)
                  (recur))))
            (let [result (t/run! [(str (.resolve (t/root) "scripts/worktrees.sh")) "--root" root "retire" "subject"])]
              (is (not (zero? (:raw-exit-code result))))
              (is (re-find #"in use" (:out result)))))))
      (worktrees/retire! root root "subject" "master")
      (is (not (Files/exists target b/no-links))))))

(deftest nul-delimited-paths-preserve-unicode-and-control-characters
  (t/with-temp [root "worktree-paths-"]
    (repository! root)
    (let [target (.resolve root ".worktrees/task\nλ\tcheck")]
      (t/git! root "worktree" "add" "-b" "weird/path" (str target) "master")
      (cache! target)
      (is (some #(= (str target) (get % "worktree")) (worktrees/listing root "master")))
      (worktrees/retire! root root (str target) "master")
      (is (= (str target) (get (second (receipt root)) "worktree"))))))

(deftest ^{:isolated true} archive-failures-and-rollback-retain-both-generations
  (t/with-temp [root "worktree-rollback-"]
    (let [path (str (.resolve (t/root) "scripts/test/maintenance/worktrees_test.clj"))]
      (when-not (find-ns 'purelib.worktrees-test)
        (load-file path))
      (let [out (java.io.StringWriter.)]
        (try
          (binding [*out* out *err* out clojure.test/*test-out* out]
            ((requiring-resolve 'purelib.worktrees-test/run-suite) (str root)))
          (catch Throwable error
            (throw (ex-info (str (.getMessage error) "\n" (str out))
                            (or (ex-data error) {}) error))))
        (is (re-find #"0 failures, 0 errors[.]" (str out)) (str out))))))
