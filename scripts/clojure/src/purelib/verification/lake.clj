(ns purelib.verification.lake
  "Supervise one full Lake verification request for an exact release source."
  (:refer-clojure :exclude [run!])
  (:require [purelib.artifacts.bytes :as b] [purelib.kernel.inputs :as kernel]
            [purelib.verification.compatibility :as claims] [purelib.verification.inputs :as inputs]
            [purelib.verification.receipt :as receipt]
            [purelib.verification.report :as report] [purelib.verification.stage :as stage])
  (:import [java.nio.file Files]))

(set! *warn-on-reflection* true)

(defn run!
  "Keep the owning wait, final source comparison and full target evidence together."
  [root directory environment {:keys [source version resume]}]
  (let [directory (b/path directory) summary (.resolve directory "summary.json") evidence (.resolve directory "lake-evidence.json")
        [name command] (first receipt/stages)
        environment (inputs/execution-environment environment)
        worker-environment (cond-> (assoc environment "PURELIB_RELEASE_EVIDENCE" (str evidence))
                             (not resume) (assoc "PURELIB_RELEASE_FRESH" "1"))
        context (inputs/context root environment nil)
        state (atom (merge source {"status" "running" "stages" []
                                   "verification_contracts" (claims/current)}))
        publish! #(report/publish! summary state %)]
    (b/require! (= source (receipt/source! root environment)) "release source changed before verification")
    (b/require! (not-any? #(Files/exists % b/no-links) [summary evidence]) "release verification requires a new run directory")
    (report/with-shutdown! summary state
      (fn []
        (try
          (let [{:keys [code sha]} (inputs/with-batch! context
                                    (fn [context]
                                      (publish! #(assoc % "inputs" (inputs/sources! context)))
                                      (let [result (stage/run! name command {:cwd root :directory directory :environment worker-environment
                                                              :on-shutdown (fn [outcome] (publish! #(assoc % "status" "interrupted" "stages" [outcome])))})
                                            code (get result "exit_code")]
                                        (publish! #(assoc % "stages" [result]))
                                        (if (zero? code)
                                          (let [binding (kernel/bindings)]
                                            (receipt/successful! (assoc @state "status" "passed") receipt/stages)
                                            (b/require! (= source (receipt/source! root environment)) "release source changed during verification")
                                            (receipt/lake-evidence! binding evidence source version)
                                            (let [sha (:sha256 (kernel/observe! binding evidence "lake-verification-evidence" true))]
                                              (kernel/verify-signatures! binding)
                                              {:code code :sha sha}))
                                          {:code code}))))]
            (when (and (zero? code) (.isInterrupted (Thread/currentThread)))
              (throw (InterruptedException. "release verification interrupted")))
            (publish! #(if (zero? code) (assoc % "status" "passed" "lake_evidence_sha256" sha)
                         (assoc % "status" (if (= code 130) "interrupted" "failed"))))
            {:exit-code code :directory directory :environment environment})
          (catch Throwable error
            (publish! #(assoc % "status" (if (or (instance? InterruptedException error) (.isInterrupted (Thread/currentThread))) "interrupted" "failed")
                                "error" (or (.getMessage error) (.getName (class error)))))
            (throw error)))))))
