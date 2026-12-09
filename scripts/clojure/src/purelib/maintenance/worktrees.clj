(ns purelib.maintenance.worktrees
  "Nested task checkouts with current Git ownership and lossless ignored-store retirement."
  (:require [clojure.string :as str] [purelib.cli :as cli]
            [purelib.artifacts.bytes :as b] [purelib.kernel.inputs :as inputs]
            [purelib.toolchain.files :as files] [purelib.json :as j])
  (:import [java.nio.file Files Path StandardCopyOption]
           [java.time Instant ZoneOffset] [java.time.format DateTimeFormatter]
           [java.util UUID]))

(set! *warn-on-reflection* true)

(def redirects ["GIT_DIR" "GIT_COMMON_DIR" "GIT_WORK_TREE" "GIT_INDEX_FILE"
                "GIT_OBJECT_DIRECTORY" "GIT_ALTERNATE_OBJECT_DIRECTORIES" "GIT_NAMESPACE"])
(def usage "Usage: scripts/worktrees.sh [--root ORIGINAL_ROOT] {list [--base REV] [--json],create TOPIC [--base REV],retire TARGET [--base REV]}")
(defn- line [text] (str/replace-first text #"\n$" ""))
(defn- exists? [path] (or (Files/exists (b/path path) b/no-links) (Files/isSymbolicLink (b/path path))))
(defn git!
  "Run a bounded Git operation with repository-redirection variables removed."
  ([root args] (git! root args true))
  ([root args check?]
   (let [environment (assoc (apply dissoc (into {} (System/getenv)) redirects) "GIT_OPTIONAL_LOCKS" "0")
         result (try (files/run! (into ["git" "-C" (str root) "-c" "maintenance.auto=false" "-c" "gc.auto=0"] args)
                                 {:capture? true :environment environment})
                     (catch java.nio.charset.CharacterCodingException error
                       (throw (ex-info "Git output must be valid UTF-8" {} error)))
                     (catch Exception error
                       (let [result (:result (ex-data error))]
                         (if (and result (not (:timed-out result)) (not (:cancelled result))) result (throw error)))))]
     (b/require! (not (neg? (:raw-exit-code result))) (str "Git command terminated by signal: " (- (:raw-exit-code result))))
     (when (and check? (not (zero? (:raw-exit-code result))))
       (throw (ex-info (or (not-empty (str/trim (:stderr result))) (not-empty (str/trim (:stdout result))) "Git command failed")
                       {:git-result result})))
     result)))
(defn original-root
  "Find the outermost containing checkout with the selected repository's common Git directory."
  [path]
  (let [root (files/canonical (line (:stdout (git! path ["rev-parse" "--show-toplevel"]))))
        common (line (:stdout (git! root ["rev-parse" "--path-format=absolute" "--git-common-dir"])))]
    (loop [parent (.getParent root) found root]
      (if-not parent found
        (let [record (when (exists? (.resolve parent ".git"))
                       (git! parent ["rev-parse" "--path-format=absolute" "--git-common-dir"] false))]
          (recur (.getParent parent)
                 (if (and record (zero? (:raw-exit-code record)) (= common (line (:stdout record)))) parent found)))))))
(defn inventory
  "Read unquoted NUL-delimited worktree paths, heads, branches and administrative flags."
  [root]
  (let [output (:stdout (git! root ["worktree" "list" "--porcelain" "-z"]))
        rows (mapv (fn [block]
                     (reduce (fn [row field]
                               (let [[key value] (str/split field #" " 2)]
                                 (b/require! (not (contains? row key)) "duplicate Git worktree field")
                                 (assoc row key (or value "")))) {}
                             (remove empty? (str/split block #"\x00"))))
                   (remove empty? (str/split (str/replace output #"\x00+$" "") #"\x00\x00")))]
    (b/require! (and (seq rows) (every? #(seq (get % "worktree")) rows)
                     (= (count rows) (count (set (map #(get % "worktree") rows))))) "invalid Git worktree inventory")
    rows))
(defn commit [root revision]
  (line (:stdout (git! root ["rev-parse" "--verify" "--end-of-options" (str revision "^{commit}")]))))
(defn- merged? [root head base]
  (let [result (git! root ["merge-base" "--is-ancestor" head base] false) code (:raw-exit-code result)]
    (b/require! (#{0 1} code) (str/trim (:stderr result))) (zero? code)))
(defn- slug [topic]
  (let [value (-> topic (str/replace #"[^A-Za-z0-9._-]+" "-") (str/replace #"^[.-]+|[.-]+$" ""))]
    (b/require! (seq value) "the topic has no usable directory name") value))
(defn- task-directory! [root]
  (let [directory (.resolve ^Path root ".worktrees")]
    (b/require! (not (Files/isSymbolicLink directory)) ".worktrees must not be a symlink")
    (b/require! (zero? (:raw-exit-code (git! root ["check-ignore" "--quiet" "--no-index" "--" ".worktrees/.policy-probe"] false)))
                "ignore /.worktrees/ in the original checkout before creating or archiving worktrees")
    (Files/createDirectories directory (make-array java.nio.file.attribute.FileAttribute 0)) directory))
(defn create!
  "Create a nested topic checkout, keeping an existing branch's exact tip."
  [root topic base]
  (git! root ["check-ref-format" "--branch" topic])
  (b/require! (not= "master" topic) "task worktrees require a topic branch")
  (let [destination (.resolve ^Path (task-directory! root) ^String (slug topic))]
    (b/require! (not (exists? destination)) (str "destination already exists: " destination))
    (b/require! (not-any? #(= (get % "branch") (str "refs/heads/" topic)) (inventory root))
                (str "branch is already checked out: " topic))
    (let [result (git! root ["show-ref" "--verify" "--quiet" (str "refs/heads/" topic)] false)]
      (b/require! (#{0 1} (:raw-exit-code result)) (str/trim (:stderr result)))
      (git! root (if (zero? (:raw-exit-code result))
                   ["worktree" "add" "--quiet" (str destination) topic]
                   ["worktree" "add" "--quiet" "-b" topic (str destination) (commit root base)])))
    destination))
(defn ignored-paths [path]
  (mapv #(str/replace % #"/+$" "")
        (remove empty? (str/split (:stdout (git! path ["ls-files" "--others" "--ignored" "--exclude-standard" "--directory" "-z"])) #"\x00"))))
(defn- link-used? [link path]
  (try
    (let [target (Files/readSymbolicLink link) text (str target)
          deleted (when (str/ends-with? text " (deleted)") (files/path (subs text 0 (- (count text) 10))))]
      (or (.startsWith target ^Path path) (and deleted (.startsWith ^Path deleted ^Path path))))
    (catch java.io.IOException _ false)
    (catch java.nio.file.InvalidPathException _ false)
    (catch SecurityException _ false)))
(defn- directory-entries [^Path directory]
  (try
    (with-open [stream (Files/newDirectoryStream directory)]
      (let [it (.iterator stream)]
        (loop [acc (transient [])]
          (let [entry (try (when (.hasNext it) (.next it))
                           (catch java.nio.file.DirectoryIteratorException _ ::stop))]
            (if (or (nil? entry) (= entry ::stop))
              (persistent! acc)
              (recur (conj! acc entry)))))))
    (catch java.io.IOException _ [])
    (catch SecurityException _ [])))
(defn active-processes
  "Find visible cwd, executable and open-file use without signalling those processes."
  [path]
  (b/require! (Files/isDirectory (b/path "/proc") b/no-links) "retirement's process-use check requires Linux /proc")
  (vec (sort
    (keep (fn [^Path folder]
            (when (re-matches #"[0-9]+" (str (.getFileName folder)))
              (when (or (link-used? (.resolve folder "cwd") path)
                        (link-used? (.resolve folder "exe") path)
                        (boolean (some #(link-used? % path) (directory-entries (.resolve folder "fd")))))
                (Long/parseLong (str (.getFileName folder))))))
          (directory-entries (b/path "/proc"))))))
(defn- select-worktree [root cwd target rows]
  (or (some #(when (= (get % "branch") (str "refs/heads/" target)) %) rows)
      (let [paths (set [(files/canonical (.resolve (b/path cwd) ^String target))
                        (files/canonical (.resolve (.resolve ^Path root ".worktrees") ^String target))])
            matches (filter #(contains? paths (files/canonical (get % "worktree"))) rows)]
        (b/require! (= 1 (count matches)) (str "target does not identify one registered worktree: " target))
        (first matches))))
(defn- dirty? [path]
  (boolean (seq (:stdout (git! path ["status" "--porcelain=v1" "-z" "--untracked-files=all"])))))
(defn- children? [path rows]
  (boolean (some #(let [other (files/canonical (get % "worktree"))]
                   (and (not= path other) (.startsWith other ^Path path))) rows)))
(defn- idle! [path message]
  (let [busy (active-processes path)] (b/require! (empty? busy) (str message ": " busy))))
(defn- safe-relative ^Path [name]
  (let [relative (files/path name)]
    (b/require! (and (not (.isAbsolute relative)) (not-any? #(= ".." (str %)) (iterator-seq (.iterator relative))))
                (str "unsafe ignored path: " name)) relative))
(defn- move! [source destination]
  (Files/move source destination (into-array java.nio.file.CopyOption [StandardCopyOption/ATOMIC_MOVE])))
(defn- write-receipt! [archive receipt]
  (j/write-file! (.resolve ^Path archive "retirement.json") receipt true))
(defn retire!
  "Retire only a clean merged checkout, retaining its branch and every ignored store."
  [root cwd target base]
  (let [rows (inventory root) row (select-worktree root cwd target rows)
        path (files/canonical (get row "worktree"))]
    (b/require! (not (contains? (set [root (files/canonical (get (first rows) "worktree"))]) path)) "cannot retire the original task root or main worktree")
    (b/require! (not (contains? row "locked")) (str "worktree is locked: " (get row "locked")))
    (b/require! (Files/isDirectory path b/no-links) "missing checkout: preserve detached tips before pruning stale registrations")
    (b/require! (not (children? path rows)) "retire or relocate registered child worktrees first")
    (b/require! (not (dirty? path)) "worktree has tracked changes or untracked files")
    (let [head (commit path "HEAD") base-head (commit root base)]
      (b/require! (merged? root head base-head) (str "worktree has commits not contained in " base))
      (idle! path "worktree is in use by visible processes")
      (let [ignored (ignored-paths path)
            stamp (.format (.withZone (DateTimeFormatter/ofPattern "yyyyMMdd'T'HHmmss'Z'") ZoneOffset/UTC) (Instant/now))
            topic (or (some-> (get row "branch") (str/replace-first #"^refs/heads/" "")) (str (.getFileName path)))
            retained (.resolve ^Path (task-directory! root) ".retired")
            _ (b/require! (not (Files/isSymbolicLink retained)) ".worktrees/.retired must not be a symlink")
            _ (Files/createDirectories retained (make-array java.nio.file.attribute.FileAttribute 0))
            archive (.resolve retained (str (slug topic) "-" stamp "-" (subs (str/replace (str (UUID/randomUUID)) "-" "") 0 8)))
            _ (Files/createDirectory archive (make-array java.nio.file.attribute.FileAttribute 0))
            receipt {"worktree" (str path) "head" head "branch" (get row "branch")
                     "base" base-head "ignored" ignored "archive" (str archive) "status" "preserving"}
            moved (atom [])]
        (write-receipt! archive receipt)
        (try
          (doseq [name ignored :let [relative (safe-relative name) destination (.resolve (.resolve archive "ignored") relative)]]
            (Files/createDirectories (.getParent destination) (make-array java.nio.file.attribute.FileAttribute 0))
            (b/require! (not (exists? destination)) (str "archive destination already exists: " destination))
            (move! (.resolve path relative) destination)
            (swap! moved conj relative))
          (b/require! (and (= head (commit path "HEAD")) (not (dirty? path))) "worktree changed during retirement")
          (b/require! (empty? (ignored-paths path)) "new ignored data appeared during retirement")
          (let [current-rows (inventory root) current (select-worktree root cwd (str path) current-rows)]
            (b/require! (and (not (contains? current "locked")) (= (get current "branch") (get row "branch")))
                        "worktree ownership or lock changed during retirement")
            (b/require! (not (children? path current-rows)) "a registered child worktree appeared during retirement"))
          (idle! path "worktree became busy during retirement")
          (git! root ["worktree" "remove" (str path)])
          (catch Throwable error
            (let [interrupted (Thread/interrupted)
                  remaining (reduce (fn [remaining relative]
                                      (try
                                        (let [destination (.resolve path ^Path relative)]
                                          (b/require! (and (Files/isDirectory path b/no-links) (not (exists? destination))) "original path unavailable")
                                          (Files/createDirectories (.getParent destination) (make-array java.nio.file.attribute.FileAttribute 0))
                                          (move! (.resolve (.resolve archive "ignored") ^Path relative) destination)
                                          remaining)
                                        (catch Exception _ (conj remaining (str relative))))) [] (rseq @moved))
                  failed (assoc receipt "status" "failed" "error" (.getMessage error) "retained_ignored" remaining)]
              (try (write-receipt! archive failed)
                   (finally (when interrupted (.interrupt (Thread/currentThread)))))
              (throw (ex-info (str "retirement failed: " (.getMessage error) "; recovery receipt: " (.resolve archive "retirement.json"))
                              {:receipt failed :interrupted interrupted} error)))))
        (let [completed (assoc receipt "status" "retired")]
          (write-receipt! archive completed) completed)))))
(defn listing [root base]
  (let [base-head (commit root base)]
    (mapv (fn [row]
            (let [path (files/path (get row "worktree")) present? (Files/isDirectory path b/no-links)]
              (b/require! (get row "HEAD") "worktree inventory has no commit; a bare repository is not a task checkout")
              (assoc row "exists" present? "merged" (merged? root (get row "HEAD") base-head)
                     "dirty" (when present? (dirty? path)) "ignored" (if present? (ignored-paths path) [])))) (inventory root))))
(defn arguments [args]
  (let [options (cli/arguments args {:values {"--root" :root "--base" :base}
                                    :flags {"--json" :json "--help" :help "-h" :help}
                                    :positionals :positions :defaults {:root (str (inputs/repository)) :base "master"}})
        [command & rest] (:positions options)]
    (when-not (:help options)
      (cli/usage! (#{"list" "create" "retire"} command) "select list, create or retire")
      (cli/usage! (= (count rest) (if (= command "list") 0 1)) "invalid worktree command arguments")
      (cli/usage! (or (not (:json options)) (= command "list")) "--json requires list"))
    (assoc options :command command :target (first rest))))
(defn main!
  "Execute one whole maintenance command using the current Git inventory."
  [args]
  (try
    (let [{:keys [help root command target base json]} (arguments args)]
      (if help (println usage)
        (let [root (original-root root) cwd (cli/invocation-path ".")]
          (case command
            "create" (println (str (create! root target base)))
            "retire" (let [result (retire! root cwd target base)]
                       (println (str "Retired " (get result "worktree") "; branch retained; ignored data and receipt: " (get result "archive"))))
            "list" (let [rows (listing root base)]
                     (if json (print (j/encoded {"root" (str root) "worktrees" rows} true))
                       (doseq [row rows]
                         (let [topic (str/replace-first (get row "branch" "detached") #"^refs/heads/" "")
                               state (cond-> [(if (get row "merged") "merged" "unmerged")]
                                       (contains? row "locked") (conj "locked") (contains? row "prunable") (conj "prunable")
                                       (get row "dirty") (conj "dirty") (seq (get row "ignored")) (conj (str (count (get row "ignored")) " ignored entries")))]
                           (println (str topic "\t" (str/join ", " state) "\t" (get row "worktree"))))))))))
      (flush) 0)
    (catch Throwable error
      (.println System/err (str "worktrees: " (.getMessage error)))
      (when (:usage (ex-data error)) (.println System/err usage))
      (cond (:usage (ex-data error)) 2 (:timed-out (ex-data error)) 124
            (or (:interrupted (ex-data error)) (instance? InterruptedException error)) 130 :else 1))))
(defn -main [& args] (System/exit (main! args)))
