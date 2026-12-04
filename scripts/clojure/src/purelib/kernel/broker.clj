(ns purelib.kernel.broker
  "JVM subprocess command construction for owned Clojure workers."
  (:require [purelib.jvm :as jvm]))

(set! *warn-on-reflection* true)

(defn java-command
  ([heap-mib namespace] (java-command heap-mib namespace 1))
  ([heap-mib namespace cores]
   (jvm/command {:heap-mib heap-mib :cores cores} ["-m" namespace])))
