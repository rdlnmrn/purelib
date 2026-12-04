(ns purelib.test.native
  "Checked native compiler and build-profiling controls."
  (:require [clojure.test :refer [deftest is]] [purelib.artifacts.bytes :as b]
            [purelib.jvm :as jvm] [purelib.testing :as t] [purelib.testing.sdk :as sdk]
            [purelib.verification.driver :as driver]))

(deftest ^{:kernel true :memory-gib 6} actual-build-and-four-profile-replays-reuse-native-workers-and-receipts
  (t/with-temp [dir "native-profile-"]
    (let [output (.resolve dir "out.log")
          command (jvm/command {:heap-mib 1536 :cores 8} [(str (.resolve (t/root) "scripts/test/profiling/build_native_test.clj")) "--scenario"])
          result (driver/run! command {:environment (sdk/environment) :output output :timeout-ms 300000 :reject-orphans true})
          text (b/read-text output)]
      (is (zero? (driver/exit-code result)) text)
      (is (re-find #"all four warm receipts reused" text)))))

(deftest ^{:kernel true} private-structure-defaults-resolve-in-their-defining-module
  (t/with-temp [directory "private-defaults-"]
    (let [core (sdk/core-prefix)
          source (t/put! directory "PrivateDefaults.lean"
                   "module

public section

/-- A private structure with a dependent default. -/
private structure PrivateDefault where
  /-- The selected bit. -/
  bit : Bool := true
  /-- Evidence for the selected bit. -/
  property : bit := by decide

/-- A public structure with a private constructor and a dependent default. -/
structure SealedDefault where
  private mk ::
  /-- The selected bit. -/
  bit : Bool := true
  /-- Evidence for the selected bit. -/
  property : bit := by decide

example : ({} : PrivateDefault).bit = true := rfl
example : ({} : SealedDefault).bit = true := rfl
")
          result (t/exec! [(.resolve core "bin/lean") "-R" directory source "-DwarningAsError=true"
                           "-o" "PrivateDefaults.olean" "-i" "PrivateDefaults.ilean" "-c" "PrivateDefaults.c"]
                   {:cwd directory :environment (dissoc (sdk/environment) "LEAN_PATH" "LEAN_SYSROOT")
                    :timeout-ms 120000})]
      (is (zero? (:raw-exit-code result))))))
