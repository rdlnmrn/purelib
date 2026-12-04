(ns purelib.validation
  "Checked preconditions shared by JVM and native tooling.")

(set! *warn-on-reflection* true)

(defn require!
  "Reject an input or result that fails its required condition."
  [condition message]
  (when-not condition
    (throw (ex-info message {}))))
