(ns purelib.verification-compatibility-test
  (:require [clojure.test :refer [deftest is run-tests]]
            [purelib.verification.compatibility :as claims]))

(deftest unknown-checking-contracts-fail
  (is (thrown-with-msg? Exception #"unknown verification contract" (claims/revision :unknown))))

(deftest active-verification-contracts-are-present-and-encoded
  (let [current (claims/current)]
    (is (string? (claims/revision :lake-axioms)))
    (is (string? (claims/revision :modular)))
    (is (string? (claims/revision :release)))
    (is (= (claims/revision :lake-axioms) (get current "lake-axioms")))
    (is (= (claims/revision :modular) (get current "modular")))
    (is (= (claims/revision :release) (get current "release")))))

(when-not (some-> (resolve (quote purelib.testing/*in-process*)) deref)
  (let [result (run-tests)]
    (shutdown-agents)
    (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1))))
