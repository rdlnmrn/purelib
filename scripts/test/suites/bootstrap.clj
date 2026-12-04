(ns purelib.test.bootstrap
  (:require [clojure.test :refer [deftest is]] [clojure.string :as str]
            [purelib.testing :as t] [purelib.jvm :as jvm]
            [purelib.artifacts.bytes :as b] [purelib.verification.test-runner :as runner])
  (:import [java.nio.file Paths]))

(deftest explicit-jvm-budgets-and-absolute-classpath
  (let [command (jvm/command {:cores 3 :heap-mib 256} ["-e" "nil"])
        cp (nth command (inc (.indexOf command "-cp")))]
    (is (some #{"-Xmx256m"} command))
    (is (some #{"-XX:ActiveProcessorCount=3"} command))
    (is (every? #(.isAbsolute (Paths/get ^String % (make-array String 0))) (str/split cp #":"))))
  (doseq [options [{:cores 0} {:heap-mib 0} {:cores -1}]]
    (is (thrown? Exception (jvm/command options ["-e" "nil"])))))

(deftest shell-bootstrap-preserves-exact-arguments-and-rejects-old-jvms
  (t/with-temp [directory "clojure bootstrap λ "]
    (let [java (t/executable! directory "jdk/bin/java" "#!/bin/sh\nprintf '%s\\0' \"$@\"\n")
          release (t/put! directory "jdk/release" "JAVA_VERSION=\"25.0.5\"\n")
          jar (t/put! directory "runtime.jar" "retained classpath fixture")
          cli (t/executable! directory "bin/clojure" (str "#!/bin/sh\nprintf '%s\\n' " (t/quote-shell jar) "\n"))
          environment (assoc t/*environment* "JAVA_HOME" (str (.getParent (.getParent java)))
                             "PATH" (str (.getParent cli) ":/usr/bin:/bin"))
          launcher (str (.resolve (t/root) "scripts/run-clojure.sh"))
          argument "literal $(touch UNEXPECTED)\nλ"
          result (t/exec! [launcher "--cores" "3" "--heap-mib" "256" "--" "-e" argument] {:environment environment})
          args (str/split (:out result) #"\u0000")]
      (is (= argument (last args)))
      (is (some #{"-XX:ActiveProcessorCount=3"} args))
      (is (some #{"-Xmx256m"} args))
      (is (not (java.nio.file.Files/exists (.resolve (t/root) "UNEXPECTED") b/no-links)))
      (spit (str release) "JAVA_VERSION=\"24\"\n")
      (let [failed (t/run! [launcher "-e" "nil"] {:environment environment})]
        (is (= 1 (:raw-exit-code failed)))
        (is (str/includes? (:out failed) "JDK 25")))
      (doseq [flags [["--cores" "0"] ["--heap-mib" "bad"] ["--cores"]]]
        (is (= 2 (:raw-exit-code (t/run! (into [launcher] flags) {:environment environment}))))))))

(deftest literal-test-discovery-never-executes-fixtures
  (t/with-temp [directory "clojure-discovery-"]
    (let [marker (.resolve directory "executed")
          source (str "(ns purelib.test.discovery-fixture (:require [clojure.test :refer :all]))\n"
                      "(deftest ^{:memory-gib 4 :heap-mib 1536 :kernel true} acceptance (spit " (pr-str (str marker)) " \"called\") (is true))\n")
          _ (t/put! directory "scripts/test/suites/fixture.clj" source)
          inventory (runner/discover directory)]
      (is (= ["purelib.test.discovery-fixture/acceptance"] (vec (keys inventory))))
      (is (= 4 (:memory-gib (val (first inventory)))))
      (is (= 1536 (:heap-mib (val (first inventory)))))
      (is (not (java.nio.file.Files/exists marker b/no-links)))
      (is (zero? (runner/run-case! directory (key (first inventory)))))
      (is (= "called" (slurp (str marker))))
      (t/put! directory "scripts/test/suites/duplicate.clj" source)
      (is (thrown-with-msg? Exception #"duplicate" (runner/discover directory))))))

(deftest empty-and-unreadable-test-inventories-fail
  (t/with-temp [directory "clojure-empty-"]
    (is (thrown? Exception (runner/discover directory)))
    (t/put! directory "scripts/test/suites/invalid.clj" "#=(throw (Exception. \"reader execution\"))")
    (is (thrown? Exception (runner/discover directory)))
    (doseq [budget [":heap-mib 0" ":memory-gib 1 :heap-mib 1536"]]
      (t/put! directory "scripts/test/suites/invalid.clj"
              (str "(ns purelib.test.invalid) (clojure.test/deftest ^{" budget "} invalid nil)"))
      (is (thrown? Exception (runner/discover directory))))))
