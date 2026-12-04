(ns purelib.source.retained
  "Conservative ordinary and executable dependency coverage for source-command roles."
  (:require [purelib.artifacts.ir-calls :as ir]
            [purelib.artifacts.observations :as obs])
  (:import [java.util ArrayDeque HashSet LinkedHashMap]))

(set! *warn-on-reflection* true)

(defn uses
  "Read all retained uses, or return the first runtime obligation that needs evidence."
  [env roots rewrite-proofs]
  (let [owned ^LinkedHashMap (:by-name env)
        lookup (ir/lookup env)
        implemented-by (obs/implemented-by-reader env)
        dependencies (obs/logical-dependency-reader (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store])))
        logical (HashSet.) executable (HashSet.)
        pending (ArrayDeque.)]
    (doseq [root roots]
      (.add pending [root false])
      (when (#{1 3} (:kind (.get owned root))) (.add pending [root true])))
    (doseq [proof rewrite-proofs] (.add pending [proof false]))
    (loop []
      (if-let [[name runtime?] (.poll pending)]
        (let [seen (if runtime? executable logical)]
          (if-not (.add seen name)
            (recur)
            (let [ref (.get owned name)
                  replacement (:target (implemented-by name))
                  flow (when runtime? (lookup (or replacement name)))]
              (cond
                (nil? ref) {:complete? false :name name :reason "missing retained kernel declaration"}
                (and runtime? (not replacement) (nil? flow)) {:complete? false :name name :reason "missing actual IR definition"}
                (:extern? flow) {:complete? false :name name :reason "native execution contract required"}
                (:indirect? flow) {:complete? false :name name :reason "indirect callback closure required"}
                :else
                (do
                  (when replacement (.add pending [replacement runtime?]))
                  (if runtime?
                    (do (.add pending [name false])
                        (doseq [target (:targets flow)] (.add pending [target true])))
                    (doseq [dependency (dependencies ref)] (.add pending [dependency false])))
                  (recur))))))
        {:complete? true :retained (into (set logical) executable)}))))
