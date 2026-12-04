(ns purelib.source.policy
  "Lexical source diagnostics with separate mathematical and engineering obligations."
  (:require [clojure.string :as str] [purelib.source.facts :as facts] [purelib.source.text :as s]))

(set! *warn-on-reflection* true)

(def forbidden #{"noncomputable" "classical" "native_decide" "sorry" "admit"})
(def named-declarations #{"def" "abbrev" "opaque" "theorem" "lemma"})
(def resource-options #{"maxRecDepth" "maxHeartbeats"})
(def completed-imports ["Mathlib.MeasureTheory" "Mathlib.Topology" "Mathlib.SetTheory" "Mathlib.Cardinal" "Mathlib.Analysis"])
(def project-prefixes #{"Purelib" "TestPurelib" "scripts" "papers" "formalisations"})

(defn- components [name]
  (mapv #(if (str/starts-with? % "«") (subs % 1 (dec (count %))) %)
        (re-seq #"«[^»]+»|[^.]+"
                (str/replace-first name #"^_root_\." ""))))

(def ^:private completed-prefixes (mapv components completed-imports))

(defn completed-owner? [name]
  (let [parts (components name)]
    (boolean (some #(= % (take (count %) parts)) completed-prefixes))))

(defn project-owner? [name]
  (boolean (project-prefixes (first (components name)))))

(defn- import-all? [mode]
  (boolean (some #{"all"} (str/split (or mode "") #"\s+"))))

(defn- shortcut? [token]
  (or (contains? forbidden token)
      (let [qualified (if (str/starts-with? token "_root_.") (subs token 7) token)]
        (or (str/starts-with? qualified "Classical.") (str/starts-with? qualified "«Classical».")))))

(defn- candidate [source kind message {:keys [start end]}]
  {:kind kind :line (s/line-number source start) :message message :start start :end end})

(defn candidates
  "Find literal policy sites while preserving their original source offsets."
  [value]
  (let [analysis (facts/prepare value) text (:text analysis) code @(:labeled analysis)
        tokens (filterv #(and (= "ident" (:kind %)) (not (s/white? (s/char code (:start %))))) (:tokens analysis))
        quoted? #(and (pos? (:start %)) (= (s/char text (dec (:start %))) \`))
        separated? (fn [left right]
                     (and (< (:end left) (:start right))
                          (s/blank? (s/sub code (:end left) (:start right)))))]
    (vec (concat
      (keep-indexed
        (fn [i token]
          (when (and (shortcut? (:text token))
                     (not (quoted? token))
                     (not (and (= "admit" (:text token)) (pos? i)
                               (let [previous (nth tokens (dec i))]
                                 (and (named-declarations (:text previous)) (not (quoted? previous))
                                      (separated? previous token))))))
            (candidate text :mathematics (str "forbidden constructive shortcut: " (:text token)) token)))
        tokens)
      (keep-indexed
        (fn [i token]
          (when-not (quoted? token)
            (case (:text token)
              "unlock_limits" (candidate text :engineering "resource override: unlock_limits" token)
              "set_option" (when-let [option (get tokens (inc i))]
                             (let [[component & tail] (components (:text option))]
                               (when (and (not (seq tail)) (resource-options component) (separated? token option))
                                 (candidate text :engineering (str "resource override: " component)
                                            (assoc token :end (:end option))))))
              nil)))
        tokens)
      (for [[name _] (facts/imports analysis) :when (completed-owner? name)]
        {:kind :import :line 1 :owner name :message (str "completed/infinite import route: " name)})
      (for [[name mode] (facts/imports analysis) :when (and (import-all? mode) (project-owner? name))]
        {:kind :engineering :line 1 :owner name :message (str "forbidden project-internal import all: " name)})))))

(defn diagnostics [candidates]
  (mapv (juxt :line :message) candidates))

(defn engineering-diagnostics [candidates]
  (diagnostics (filter #(= :engineering (:kind %)) candidates)))

(defn violations
  "Check all candidates before compiled role evidence is available."
  [value]
  (diagnostics (candidates value)))
