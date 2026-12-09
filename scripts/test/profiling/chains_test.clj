(ns profiling-chains-test
  "Unit tests for critical-path, staircase-import, cross-domain, hub-split and public-import audits."
  (:require [clojure.data.json :as cjson]
            [clojure.string :as str]
            [clojure.test :refer [deftest is run-tests]]
            [purelib.profiling.chains :as chains]
            [purelib.testing :as t])
  (:import [java.nio.file Files Path]))

(defn- put-ilean! [^Path root ^String mod-name data]
  (let [rel (str ".lake/build/lib/lean/" (str/replace mod-name "." "/") ".ilean")]
    (t/put! root rel (cjson/write-str data))))

(defn- fixture-repo! [^Path root]
  ;; Foundational base
  (t/put! root "Purelib/Data/Base.lean"
          "module\ndef baseVal : Nat := 1\n")
  ;; Heavy Riemann module in a different domain
  (t/put! root "Purelib/Riemann/Core.lean"
          "module\npublic import Purelib.Data.Base\ndef riemannVal : Nat := baseVal\n")
  ;; Cross-domain bridge from Geometry -> Riemann
  (t/put! root "Purelib/Geometry/Bridge.lean"
          "module\npublic import Purelib.Riemann.Core\ndef bridgeVal : Nat := riemannVal\n")
  ;; Heavy hub mixing public defs + many private proofs
  (t/put! root "Purelib/Geometry/Hub.lean"
          "module\npublic import Purelib.Geometry.Bridge\ndef hubKey : Nat := bridgeVal\n")
  ;; Staircase relay: StepA imports Hub, StepB public-imports StepA but uses only Base
  (t/put! root "Purelib/Examples/Geometry/Sphere/StepA.lean"
          "module\npublic import Purelib.Geometry.Hub\ndef stepAVal : Nat := hubKey\n")
  (t/put! root "Purelib/Examples/Geometry/Sphere/StepB.lean"
          "module\npublic import Purelib.Examples.Geometry.Sphere.StepA\ndef stepBVal : Nat := baseVal\n")
  ;; Private-only public import + thin coupling
  (t/put! root "Purelib/Examples/Geometry/Sphere/Helper.lean"
          "module\nimport Purelib.Data.Base\ndef helperVal : Nat := baseVal\n")
  (t/put! root "Purelib/Examples/Geometry/Sphere/StepC.lean"
          "module\npublic import Purelib.Geometry.Hub\npublic import Purelib.Examples.Geometry.Sphere.Helper\ndef stepCVal : Nat := hubKey\n")
  ;; Pure re-export facade (0 decls)
  (t/put! root "Purelib/Library.lean"
          "module\npublic import Purelib.Examples.Geometry.Sphere.StepB\npublic import Purelib.Examples.Geometry.Sphere.StepC\n")

  ;; Write matching .ilean metadata
  (put-ilean! root "Purelib.Data.Base"
    {"module" "Purelib.Data.Base"
     "decls" {"Purelib.Data.Base.baseVal" [1 0 1 20]}
     "references" []})
  (put-ilean! root "Purelib.Riemann.Core"
    {"module" "Purelib.Riemann.Core"
     "decls" {"Purelib.Riemann.Core.riemannVal" [2 0 2 30]}
     "references" [[0 "Purelib.Data.Base" "baseVal"] {"usages" [[2 22 2 29 "Purelib.Riemann.Core.riemannVal"]]}]})
  (put-ilean! root "Purelib.Geometry.Bridge"
    {"module" "Purelib.Geometry.Bridge"
     "decls" {"Purelib.Geometry.Bridge.bridgeVal" [2 0 2 32]}
     "references" [[0 "Purelib.Riemann.Core" "riemannVal"] {"usages" [[2 22 2 32 "Purelib.Geometry.Bridge.bridgeVal"]]}]})
  (put-ilean! root "Purelib.Geometry.Hub"
    {"module" "Purelib.Geometry.Hub"
     "decls" {"Purelib.Geometry.Hub.hubKey" [2 0 2 20]
              "Purelib.Geometry.Hub.aux1" [3 0 3 20]
              "Purelib.Geometry.Hub.aux2" [4 0 4 20]
              "_private.Purelib.Geometry.Hub.0.p1" [5 0 5 20]
              "_private.Purelib.Geometry.Hub.0.p2" [6 0 6 20]
              "_private.Purelib.Geometry.Hub.0.p3" [7 0 7 20]
              "_private.Purelib.Geometry.Hub.0.p4" [8 0 8 20]}
     "references" [[0 "Purelib.Geometry.Bridge" "bridgeVal"] {"usages" [[2 18 2 27 "Purelib.Geometry.Hub.hubKey"]]}]})
  (put-ilean! root "Purelib.Examples.Geometry.Sphere.StepA"
    {"module" "Purelib.Examples.Geometry.Sphere.StepA"
     "decls" {"Purelib.Examples.Geometry.Sphere.StepA.stepAVal" [2 0 2 25]}
     "references" [[0 "Purelib.Geometry.Hub" "hubKey"] {"usages" [[2 20 2 26 "Purelib.Examples.Geometry.Sphere.StepA.stepAVal"]]}]})
  (put-ilean! root "Purelib.Examples.Geometry.Sphere.StepB"
    {"module" "Purelib.Examples.Geometry.Sphere.StepB"
     "decls" {"Purelib.Examples.Geometry.Sphere.StepB.stepBVal" [2 0 2 25]}
     "references" [[0 "Purelib.Data.Base" "baseVal"] {"usages" [[2 20 2 27 "Purelib.Examples.Geometry.Sphere.StepB.stepBVal"]]}]})
  (put-ilean! root "Purelib.Examples.Geometry.Sphere.Helper"
    {"module" "Purelib.Examples.Geometry.Sphere.Helper"
     "decls" {"Purelib.Examples.Geometry.Sphere.Helper.helperVal" [2 0 2 25]}
     "references" [[0 "Purelib.Data.Base" "baseVal"] {"usages" [[2 21 2 28 "Purelib.Examples.Geometry.Sphere.Helper.helperVal"]]}]})
  (put-ilean! root "Purelib.Examples.Geometry.Sphere.StepC"
    {"module" "Purelib.Examples.Geometry.Sphere.StepC"
     "decls" {"Purelib.Examples.Geometry.Sphere.StepC.stepCVal" [3 0 3 25]
              "_private.Purelib.Examples.Geometry.Sphere.StepC.0.proof" [4 0 4 25]}
     "references" [[0 "Purelib.Geometry.Hub" "hubKey"] {"usages" [[3 20 3 26 "Purelib.Examples.Geometry.Sphere.StepC.stepCVal"]]}
                   [0 "Purelib.Examples.Geometry.Sphere.Helper" "helperVal"] {"usages" [[4 10 4 19 "_private.Purelib.Examples.Geometry.Sphere.StepC.0.proof"]]}]})
  (put-ilean! root "Purelib.Library"
    {"module" "Purelib.Library"
     "decls" {}
     "references" []}))

(deftest critical-paths-staircases-bridges-hubs-and-public-imports
  (t/with-temp [root "chains-audit-"]
    (fixture-repo! root)
    (let [log-file (t/put! root "build.log"
                     (str/join "\n"
                       ["[+0001.0s] ✔ [1/9] Built Purelib.Data.Base (500ms)"
                        "[+0040.0s] ✔ [2/9] Built Purelib.Riemann.Core (40.0s)"
                        "[+0042.0s] ✔ [3/9] Built Purelib.Geometry.Bridge (2.0s)"
                        "[+0054.0s] ✔ [4/9] Built Purelib.Geometry.Hub (12.0s)"
                        "[+0064.0s] ✔ [5/9] Built Purelib.Examples.Geometry.Sphere.StepA (10.0s)"
                        "[+0067.0s] ✔ [6/9] Built Purelib.Examples.Geometry.Sphere.StepB (3.0s)"
                        "[+0003.0s] ✔ [7/9] Built Purelib.Examples.Geometry.Sphere.Helper (1.0s)"
                        "[+0056.0s] ✔ [8/9] Built Purelib.Examples.Geometry.Sphere.StepC (2.0s)"
                        "[+0068.0s] ✔ [9/9] Built Purelib.Library (200ms)"]))
          report (chains/analyze {:root (str root) :log (str log-file) :top 10 :thin-refs 3 :min-seconds 1.0})]
      (is (= 9 (:module-count report)))
      (is (= 9 (:timed-modules report)))
      (is (= 9 (:ilean-modules report)))
      (is (true? (:weighted? report)))

      ;; 1. Critical path tip is Purelib.Library (0.5 + 40 + 2 + 12 + 10 + 3 + 0.2 = 67.7s)
      (let [top-tip (first (:critical-paths report))]
        (is (= "Purelib.Library" (:module top-tip)))
        (is (< (Math/abs (- 67.7 (double (:cum top-tip)))) 1e-6)))

      ;; 2. Pure relay: StepB -> StepA (0 refs to StepA, uses Purelib.Data.Base)
      (let [relays (get-in report [:staircases :relays])
            stepb-relay (first (filter #(= "Purelib.Examples.Geometry.Sphere.StepB" (:module %)) relays))]
        (is (some? stepb-relay))
        (is (= "Purelib.Examples.Geometry.Sphere.StepA" (:import stepb-relay)))
        (is (true? (:critical-edge stepb-relay)))
        (is (= ["Purelib.Data.Base"] (:repoint-to stepb-relay)))
        (is (< (Math/abs (- 64.0 (double (:saved-on-critical stepb-relay)))) 1e-6))
        ;; Pure facade Purelib.Library is not flagged as a relay
        (is (not-any? #(= "Purelib.Library" (:module %)) relays)))

      ;; 2b. Thin coupling: StepC -> Hub (1 ref out of 7 decls on a 12s hub)
      (let [thin (get-in report [:staircases :thin-couplings])
            stepc-thin (first (filter #(and (= "Purelib.Examples.Geometry.Sphere.StepC" (:module %))
                                            (= "Purelib.Geometry.Hub" (:import %))) thin))]
        (is (some? stepc-thin))
        (is (= ["hubKey"] (:referenced-decls stepc-thin))))

      ;; 3. Cross-domain bridge: Geometry.Bridge -> Riemann.Core (and same-subject Examples.Geometry -> Geometry is excluded)
      (let [bridges (get-in report [:cross-domain :bridges])
            geo-riemann (first (filter #(= "Purelib.Geometry.Bridge" (:module %)) bridges))]
        (is (some? geo-riemann))
        (is (= "Purelib.Riemann.Core" (:import geo-riemann)))
        (is (= "Purelib.Riemann" (:import-domain geo-riemann)))
        (is (= ["riemannVal"] (:referenced-decls geo-riemann)))
        (is (not-any? #(and (= "Purelib.Examples.Geometry.Sphere.StepA" (:module %))
                            (= "Purelib.Geometry.Hub" (:import %))) bridges)))

      ;; 4. Heavy hub split candidate: Purelib.Geometry.Hub (12s, 1/7 decls used downstream)
      (let [hubs (get-in report [:hubs :hubs])
            hub (first (filter #(= "Purelib.Geometry.Hub" (:module %)) hubs))]
        (is (some? hub))
        (is (= 1 (:used-decls hub)))
        (is (= 7 (:total-decls hub)))
        (is (= 4 (:private-decls hub))))

      ;; 6. Public-import narrowing: StepC -> public Helper is private-only; StepC -> public Hub is NOT flagged
      (let [pub-cands (get-in report [:public-imports :candidates])
            helper-cand (first (filter #(and (= "Purelib.Examples.Geometry.Sphere.StepC" (:module %))
                                             (= "Purelib.Examples.Geometry.Sphere.Helper" (:import %))) pub-cands))]
        (is (some? helper-cand))
        (is (= :private-only (:reason helper-cand)))
        (is (not-any? #(and (= "Purelib.Examples.Geometry.Sphere.StepC" (:module %))
                            (= "Purelib.Geometry.Hub" (:import %))) pub-cands))
        (is (not-any? #(= "Purelib.Library" (:module %)) pub-cands)))

      ;; Report text and JSON serialize cleanly
      (let [text (chains/format-report report #{})]
        (is (str/includes? text "TOP CRITICAL PATHS"))
        (is (str/includes? text "STAIRCASE & RELAY IMPORTS"))
        (is (str/includes? text "CROSS-DOMAIN CHOKE BRIDGES"))
        (is (string? (cjson/write-str report)))))))

(deftest receipt-timings-hop-fallback-and-cli-parsing
  (t/with-temp [root "chains-receipts-"]
    (t/put! root "Purelib/A.lean" "module\ndef a : Nat := 1\n")
    (t/put! root "Purelib/B.lean" "module\nimport Purelib.A\ndef b : Nat := a\n")
    ;; No receipts and no .ilean -> graceful hop-count fallback
    (let [unweighted (chains/analyze {:root (str root) :top 5})]
      (is (false? (:weighted? unweighted)))
      (is (= "hop-count" (:weight-source unweighted)))
      (is (= 0 (:ilean-modules unweighted)))
      (is (str/includes? (chains/format-report unweighted #{}) "no .ilean files found")))
    ;; Add successful and failed receipts; failed receipt must be ignored
    (let [a-path (str (.normalize (.toAbsolutePath (.resolve root "Purelib/A.lean"))))
          b-path (str (.normalize (.toAbsolutePath (.resolve root "Purelib/B.lean"))))]
      (t/put! root ".lake/module-times/lean/module-1.json"
              (cjson/write-str {"module" a-path "exit_code" 0 "seconds" 3.25}))
      (t/put! root ".lake/module-times/lean/module-2.json"
              (cjson/write-str {"module" b-path "exit_code" 1 "seconds" 99.0}))
      (t/put! root ".lake/module-times/lean/module-3.json"
              (cjson/write-str {"module" b-path "exit_code" 0 "seconds" 1.75}))
      (let [weighted (chains/analyze {:root (str root) :top 5})]
        (is (true? (:weighted? weighted)))
        (is (= "module-times-receipts" (:weight-source weighted)))
        (is (< (Math/abs (- 5.0 (double (:cum (first (:critical-paths weighted)))))) 1e-6))))
    ;; CLI argument parsing
    (let [parsed (chains/parse-args ["--top" "5" "--only" "staircases" "--scope" "Purelib.Geometry" "Purelib.Curves" "--json"])]
      (is (= 5 (:top parsed)))
      (is (= #{:staircases} (:sections parsed)))
      (is (= ["Purelib.Geometry" "Purelib.Curves"] (:scope-prefixes parsed)))
      (is (true? (:json? parsed))))
    (is (thrown-with-msg? Exception #"unknown --only section" (chains/parse-args ["--only" "bogus"])))
    (is (thrown-with-msg? Exception #"unknown option" (chains/parse-args ["--nope"])))))

(when-not t/*in-process*
  (let [{:keys [fail error]} (run-tests 'profiling-chains-test)]
    (System/exit (if (zero? (+ fail error)) 0 1))))
