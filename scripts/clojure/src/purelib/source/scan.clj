(ns purelib.source.scan
  "Shared source observations for policy, namespace lint and project imports."
  (:require [purelib.source.facts :as facts] [purelib.source.namespace-prefixes :as prefixes]
            [purelib.source.policy :as policy]))

(set! *warn-on-reflection* true)

(defn analyze
  "Compute source findings using a single lexical observation."
  ([path value] (analyze path value nil))
  ([path value sha256]
   (let [analysis (facts/prepare value)
         namespace (if sha256 (prefixes/inspect-source path analysis prefixes/defaults sha256)
                       (prefixes/inspect-source path analysis))]
     {:imports (facts/imports analysis) :candidates (policy/candidates analysis) :namespace namespace})))
