(ns purelib.axioms.cli
  "Kernel ownership around the complete checked audit controller."
  (:require [purelib.axioms.workflow :as workflow] [purelib.cli :as cli]
            [purelib.kernel.inputs :as inputs] [purelib.verification.driver :as driver]))

(set! *warn-on-reflection* true)

(defn -main [& args]
  (try
    (let [controller? (= "--controller" (first args))
          [root cwd args] (if controller? [(second args) (nth args 2) (drop 3 args)]
                             [(str (inputs/repository)) (str (cli/invocation-path ".")) args])
          environment (into {} (System/getenv))
          prepared? (= "--lake-prepared" (first args))
          _ (when prepared? (cli/usage! (= 3 (count args)) "expected Lake handoff path and digest"))
          options (when-not prepared? (workflow/arguments args environment))]
      (System/exit
        (cond (:help options) (do (println workflow/usage) 0)
              (and controller? prepared?) (workflow/check-prepared! root (second args) (nth args 2) environment)
              controller? (workflow/check! root cwd options environment)
              :else (let [{:keys [heap-mib processors]} (workflow/controller-budget (System/getenv))]
                      (driver/exit-code
                        (driver/run! (into [(str (System/getProperty "java.home") "/bin/java") "--enable-native-access=ALL-UNNAMED"
                                            "-XX:-UsePerfData" "-Xms32m" (str "-Xmx" heap-mib "m")
                                            (str "-XX:ActiveProcessorCount=" processors)
                                            "-cp" (System/getProperty "java.class.path") "clojure.main" "-m" "purelib.axioms.cli"
                                            "--controller" root cwd] args) {:reject-orphans true}))))))
    (catch Throwable error
      (.println System/err (.getMessage error))
      (let [raw (:raw-exit (ex-data error)) code (when raw (driver/exit-code raw))]
        (System/exit (cond (:usage (ex-data error)) 2 (instance? InterruptedException error) 130
                          (:exit-code (ex-data error)) (:exit-code (ex-data error))
                          (and code (not (zero? code))) code :else 1))))))
