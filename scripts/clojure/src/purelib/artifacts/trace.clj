(ns purelib.artifacts.trace
  "Public axiom/use tracing with one checked SDK and retained reader runtime."
  (:require [clojure.string :as str] [purelib.cli :as cli]
            [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.artifacts.cli :as command] [purelib.kernel.inputs :as inputs]
            [purelib.profiling.build :as build] [purelib.verification.driver :as driver]))

(set! *warn-on-reflection* true)

(def usage "usage: trace-axiom.sh [--axiom AXIOM | --use TARGET] MODULE DECLARATION [DECLARATION ...]")
(defn arguments
  "Retain ordered declarations and parse names as serialized Lean names."
  [args]
  (let [[flag target & remaining] args
        [mode target positions] (if (#{"--axiom" "--use"} flag)
                                  [(if (= flag "--use") "use" "axiom") target remaining]
                                  ["axiom" "Quot.sound" args])]
    (cli/usage! (and target (<= 2 (count positions))) usage)
    (run! (fn [value]
            (cli/usage! (and (string? value) (seq value)
                             (try (seq (names/parse value)) (catch Exception _ false))) (str "invalid Lean identifier: " value)))
          (cons target positions))
    {:mode mode :target target :module (first positions) :declarations (vec (rest positions))}))
(defn execute!
  "Run the existing complete trace command directly over one checked environment."
  ([root args] (execute! root args {}))
  ([root args boundaries]
   (let [{:keys [mode target module declarations]} (arguments args)
         selected ((get boundaries :select-sdk! build/select-sdk!) root (or (:environment boundaries) (into {} (System/getenv))))
         environment ((get boundaries :environment! build/lake-environment!) root selected)
         prefix (or (get environment "LEAN_SYSROOT") (some-> (:guard selected) str))
         _ (b/require! prefix "trace requires a checked compiler prefix")
         search (vec (distinct (conj (mapv #(str (.normalize (.resolve (b/path root) ^String %)))
                                                          (str/split (get environment "LEAN_PATH" "") #":" -1))
                                         (str (.resolve (b/path prefix) "lib/lean")))))
         argv (into ["trace" "--mode" mode "--target" target]
                    (concat (mapcat #(vector "--search-path" %) search) [module] declarations))]
     ((get boundaries :command! command/main!) argv
       {:binding (get-in selected [:session :binding]) :runtime (get-in selected [:session :runtime])}))))
(defn main! [args]
  (try
    (if (some #{"--help" "-h"} args) (do (println usage) 0)
      (let [[root args] (if (= "--root" (first args)) [(b/path (second args)) (nnext args)] [(inputs/repository) args])]
        (execute! root (vec args))))
    (catch Throwable error
      (binding [*out* *err*] (println (or (.getMessage error) (str error))))
      (let [data (ex-data error) raw (or (:raw-exit data) (:result data))]
        (cond (:usage data) 2 (instance? InterruptedException error) 130
              (:cancelled raw) 130 (or (:timed-out data) (:timed-out raw)) 124
              (integer? (:raw-exit-code raw)) (max 1 (driver/exit-code raw)) :else 1)))))
(defn -main [& args] (System/exit (main! args)))
