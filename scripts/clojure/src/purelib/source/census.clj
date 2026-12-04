(ns purelib.source.census
  "Active Lean files and authored script owners in the configured package."
  (:require [clojure.string :as str] [purelib.file-input :as file]
            [purelib.unicode :as unicode] [purelib.validation :refer [require!]])
  (:import [java.nio.file Files LinkOption Path]))

(set! *warn-on-reflection* true)

(def ^:private ignored #{".git" ".lake" ".elan" ".external" ".worktrees" "scripts" "docs" ".github"})
(def ^:private active-roots #{"Purelib" "TestPurelib" "papers" "formalisations"})
(def ^:private no-follow (into-array LinkOption [LinkOption/NOFOLLOW_LINKS]))

(defn module-name [path]
  (-> path (str/replace #"\.lean$" "") (str/replace "/" ".")))

(defn label [root path]
  (let [root (file/path root) path (file/path path)]
    (if (.startsWith path root) (str (.relativize root path)) (str path))))

(defn configured-scripts [root config]
  (let [paths (set (for [kind ["lean_lib" "lean_exe"] target (get config kind [])
                         name (cond-> (get target "roots" []) (contains? target "root") (conj (get target "root")))
                         :when (str/starts-with? name "scripts.")]
                     (str (str/replace name "." "/") ".lean")))
        missing (sort (remove #(file/file? (.resolve (file/path root) ^String %)) paths))]
    (require! (seq paths) "configured script inventory is empty")
    (require! (empty? missing) (str "missing configured script sources: " (str/join ", " missing)))
    paths))

(defn- walk [^Path root ^Path directory state]
  (with-open [contents (Files/newDirectoryStream directory)]
    (reduce (fn [state ^Path child]
              (cond
                (and (= directory root) (ignored (str (.getFileName child)))) state
                (Files/isDirectory child no-follow) (walk root child state)
                (and (not= child (.resolve root "lakefile.lean"))
                     (str/ends-with? (str child) ".lean")
                     (not (Files/isDirectory child file/no-links)))
                (let [relative (.relativize root child)]
                  (require! (file/file? child) (str "nonregular Lean source: " child))
                  (update state (if (and (> (.getNameCount relative) 1)
                                         (active-roots (str (.getName relative 0))))
                                  :active :unknown)
                          conj (str relative)))
                :else state))
            state contents)))

(defn discover-active
  "Walk current project roots, preserving file aliases and rejecting unclassified sources."
  [root config include-scripts?]
  (let [root (file/path root)
        seeds (if include-scripts? (configured-scripts root config) #{})
        {:keys [active unknown]} (walk root root {:active seeds :unknown []})
        modules (map module-name active)]
    (require! (empty? unknown) (str "unclassified project Lean sources: " (str/join ", " (sort unknown))))
    (require! (seq active) "active project inventory is empty")
    (require! (= (count modules) (count (set modules))) "duplicate active project module names")
    (mapv #(.resolve root ^String %) (sort unicode/compare-points active))))
