(ns purelib.verification.compatibility
  "Reviewed compatibility revisions for verification claims, independent of execution provenance."
  (:require [purelib.validation :refer [require!]]))

(set! *warn-on-reflection* true)

;; Bump a revision when rules or coverage change, or a fix could reject an old
;; success. Leave it unchanged for compatible refactoring and scheduling changes.
;; If compatibility is uncertain, bump it and recheck.
(def revisions
  {:source-witness "guarded-source-correspondence-and-complete-emission-v2"
   :native-tools "rust-native-tools-complete-inputs-and-outputs-v1"
   :lint "native-builtin-lint-complete-closures-v2"
   :axioms "axiom-closure-retained-source-constructions-and-original-recursors-v80"
   :axiom-execution "full-configured-execution-coverage-v162"
   :lake-axioms "purelib-lake-axiom-closure-and-retained-source-policy-v2"
   :modular "purelib-direct-modular-v1"
   :nanoda "zero-axioms-exact-count-and-module-coverage-v1"
   :release "complete-lake-gates-and-exact-release-source-v2"})

(defn revision
  "Return a known verification contract; an unknown contract cannot certify reuse."
  [claim]
  (let [value (get revisions claim)]
    (require! value (str "unknown verification contract: " claim))
    value))

(defn current
  "Expose the complete accepted revision inventory in receipt encoding."
  []
  (into (sorted-map) (map (fn [[claim revision]] [(name claim) revision]) revisions)))
