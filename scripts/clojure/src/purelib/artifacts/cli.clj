(ns purelib.artifacts.cli
  "Trace and compare compiled declarations through shared Clojure readers."
  (:require [purelib.cli :as cli]
            [purelib.artifacts.bytes :as b]
            [purelib.artifacts.contracts :as contracts]
            [purelib.artifacts.identity :as identity]
            [purelib.artifacts.search-path :as search-path]
            [purelib.artifacts.query :as query]
            [purelib.kernel.inputs :as inputs]
            [purelib.verification.lock :as lock]
            [purelib.watchdog :as watchdog])
  (:import [java.nio.file Files Path FileVisitOption]))

(set! *warn-on-reflection* true)

(def usage "Usage: trace-axiom.sh [--axiom AXIOM | --use TARGET] MODULE DECLARATION [DECLARATION ...]\n       project-module-data.sh compare-contracts --left-module MODULE --left-search-path PATH --right-module MODULE --right-search-path PATH DECLARATION ...")
(defn arguments [[mode & args]]
  (cli/usage! (#{"trace" "compare-contracts"} mode) "expected trace or compare-contracts subcommand")
  (let [comparison? (= mode "compare-contracts")
        comparison-values {"--left-module" :left-modules "--right-module" :right-modules
                           "--left-search-path" :left-search "--right-search-path" :right-search}
        options (cli/arguments
                  args {:values (if comparison? comparison-values
                                    {"--search-path" :search "--mode" :trace-mode "--target" :target})
                        :positionals :positionals
                        :repeated (if comparison? (set (keys comparison-values)) #{"--search-path"})
                        :flags {"--help" :help "-h" :help}
                        :defaults {:trace-mode "axiom" :target "Quot.sound"}})
        n (count (:positionals options))]
    (when-not (:help options)
      (if comparison?
        (do
          (cli/usage! (pos? n) "compare-contracts requires at least one DECLARATION")
          (cli/usage! (every? options (vals comparison-values)) "compare-contracts requires both module and search paths"))
        (do
          (cli/usage! (<= 2 n) "trace requires MODULE and at least one DECLARATION")
          (cli/usage! (#{"axiom" "use"} (:trace-mode options)) "--mode must be axiom or use"))))
    (assoc options :mode mode)))
(defn- temporary! [f]
  (let [directory (Files/createTempDirectory "compiled-command-" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try (f directory)
         (finally (with-open [paths (Files/walk directory (make-array FileVisitOption 0))]
                    (run! #(Files/deleteIfExists ^Path %) (reverse (sort (iterator-seq (.iterator paths))))))))))
(defn- stream! [path]
  (with-open [input (Files/newInputStream (b/path path) (make-array java.nio.file.OpenOption 0))]
    (.transferTo input System/out))
  (.flush System/out)
  (b/require! (not (.checkError System/out)) "cannot write compiled report to stdout"))
(defn- report! [options search binding check!]
  (temporary!
    (fn [directory]
      (let [output (.resolve ^Path directory "report") positions (:positionals options)
            request {"mode" "trace" "module" (first positions) "declarations" (subvec positions 1)
                     "trace_mode" (:trace-mode options) "target" (:target options)
                     "search" search "output" (str output)}
            result (query/execute request)]
        (inputs/verify-signatures! binding) (check!) (stream! output) (if (:ok result) 0 1)))))
(defn- live-build-locks [search]
  (->> search
       (mapcat (fn [^Path path]
                 (cond-> [path] (Files/exists path b/no-links) (conj (.toRealPath path b/no-links)))))
       (mapcat #(take-while some? (iterate (fn [^Path path] (.getParent path)) %)))
       (keep (fn [^Path path]
               (when (and (= ".lake" (str (.getFileName path)))
                          (Files/isDirectory path b/no-links)
                          (Files/exists (.resolve (.getParent path) ".git") b/no-links))
                 (.resolve (.toRealPath path b/no-links) "BUILD.lock"))))
       distinct
       (sort-by str)))

(defn- compare-contracts! [{:keys [left-modules right-modules left-search right-search positionals]}]
  (let [left-search (mapv cli/invocation-path left-search)
        right-search (mapv cli/invocation-path right-search)]
    (letfn [(compare! [locks]
              (if-let [path (first locks)]
                (lock/with-shared-lock! path #(compare! (next locks)))
                (watchdog/within! 300000 15000
                  (fn [check!]
                    (let [result (identity/compare! {:modules left-modules :search left-search}
                                                    {:modules right-modules :search right-search}
                                                    positionals)]
                      (check!) (println (contracts/compress result)) (flush)
                      ({:equal 0 :different 1 :inconclusive 2} (:status result)))))))]
      (compare! (live-build-locks (concat left-search right-search))))))

(defn main!
  "Trace a declaration closure or compare retained compiled declarations."
  ([args] (main! args {}))
  ([args options]
   (if (or (empty? args) (#{"--help" "-h"} (first args)))
     (do (println usage) (if (empty? args) 2 0))
     (let [parsed (try (arguments args) (catch Exception error error))]
       (if (instance? Throwable parsed)
         (do (binding [*out* *err*] (println (.getMessage ^Throwable parsed)) (println usage)) 2)
         (if (:help parsed)
           (do (println usage) 0)
           (try
             (if (= "compare-contracts" (:mode parsed))
               (compare-contracts! parsed)
               (let [search (search-path/roots parsed)
                     binding (or (:binding options) (inputs/bindings))
                     _ (if-some [ready (:runtime options)] (force ready) (inputs/runtime! binding))]
                 (watchdog/within! 300000 15000
                   (fn [check!] (report! parsed search binding check!)))))
             (catch Throwable error
               (binding [*out* *err*] (println (or (.getMessage error) (str error))))
               (cond (:timed-out (ex-data error)) 124
                     (= "compare-contracts" (:mode parsed)) 2
                     :else 1)))))))))
(defn -main [& args] (System/exit (main! (vec args))))
