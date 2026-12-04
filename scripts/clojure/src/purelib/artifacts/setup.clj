(ns purelib.artifacts.setup
  "Validate the paths recorded in a Lean compiler setup's import entries."
  (:require [purelib.validation :refer [require!]]))

(set! *warn-on-reflection* true)

(defn import-paths
  "Read both flat format-2 import entries and the ordered format-4 artifact groups."
  [entry]
  (require! (vector? entry) "compiler setup import artifacts must be arrays")
  (let [paths (if (every? vector? entry)
                (do (require! (<= (count entry) 2) "invalid compiler import artifact groups")
                    (into [] cat entry))
                entry)]
    (require! (every? #(and (string? %) (seq %)) paths) "invalid compiler import artifact path")
    paths))
