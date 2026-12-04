(ns purelib.toolchain.sdk
  "One Clojure invocation for checked Core, frontend, native Lake and compiler-guard preparation."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.kernel.inputs :as inputs]
            [purelib.toolchain.files :as f] [purelib.toolchain.prefix :as prefix]
            [purelib.toolchain.preparation :as preparation] [purelib.toolchain.frontend :as frontend]
            [purelib.toolchain.lake :as lake] [purelib.toolchain.guard :as guard])
  (:import [java.nio.file Path]))

(set! *warn-on-reflection* true)

(def usage "Usage: sdk {prepare,frontend,lake,guard} --prefix PREFIX [--cache CACHE | --frontend-cache CACHE --lake-cache CACHE --guard-cache CACHE] [--config CONFIG] [--core-config CONFIG] [--selection]")
(def option-names {"prepare" #{"prefix" "core-config" "frontend-cache" "lake-cache" "guard-cache"}
                   "frontend" #{"prefix" "cache" "config" "core-config"} "lake" #{"prefix" "cache" "config"} "guard" #{"prefix" "cache"}})
(defn arguments [[mode & arguments]]
  (b/require! (contains? option-names mode) "expected prepare, frontend, lake or guard")
  (loop [arguments (mapcat #(if (str/starts-with? % "--") (str/split % #"=" 2) [%]) arguments) options {:mode mode}]
    (if (empty? arguments)
      (do (b/require! (every? options (if (= mode "prepare") [:prefix :frontend-cache :lake-cache :guard-cache] [:prefix :cache])) "missing prefix or preparation cache") options)
      (let [[arg value & more] arguments]
        (if (and (= mode "frontend") (= arg "--selection")) (recur (rest arguments) (assoc options :selection true))
          (let [name (when (str/starts-with? arg "--") (subs arg 2))]
            (b/require! (and ((option-names mode) name) value (not (str/starts-with? value "--"))) (str "invalid option or missing value: " arg))
            (recur more (assoc options (keyword name) value))))))))
(defn- frontend-selection! [session prefix cache config core-config check-core?]
  (let [parent (f/read! (:binding session) (f/child prefix "CORE-PREFIX.json"))
        combined? (contains? parent "combined_frontend")
        epoch (cond combined? (prefix/check-combined! session core-config prefix config cache parent)
                    check-core? (prefix/check! session core-config prefix config))
        ^Path frontend (if combined? (f/canonical prefix) (frontend/prepare! session prefix cache config))]
    {:frontend frontend :key (if combined? epoch (first (str/split (str (.getFileName frontend)) #"\.")))}))
(defn prepare!
  "Share byte, runtime and discovery observations across frontend, Lake and guard selection."
  [session {:keys [prefix frontend-cache lake-cache guard-cache core-config]}]
  (let [root (inputs/repository)
        {:keys [frontend key]} (frontend-selection! session prefix frontend-cache (f/child root "scripts/toolchain/frontend-patches.json")
                                                   (or core-config (f/child root "scripts/toolchain/config.json")) true)
        ^Path lake (lake/prepare! session frontend lake-cache (f/child root "scripts/toolchain/lake.json"))
        guarded (guard/prepare! session root (.getParent (.getParent lake)) guard-cache)]
    (preparation/verify! session)
    {:frontend frontend :key key :lake lake :guard guarded}))
(defn main! [args]
  (if (some #{"-h" "--help"} args) (do (println usage) 0)
    (let [parsed (try (arguments args) (catch Exception error error))]
      (if (instance? Throwable parsed)
        (do (binding [*out* *err*] (println (.getMessage ^Throwable parsed)) (println usage)) 2)
        (try
          (let [{:keys [mode prefix cache config core-config selection]} parsed session (preparation/session) root (inputs/repository)]
            (case mode
              "prepare" (let [{:keys [frontend key lake guard]} (prepare! session parsed)]
                          (println (str frontend)) (println key) (println (str lake)) (println (str guard)))
              "frontend" (let [{:keys [frontend key]}
                               (frontend-selection! session prefix cache (or config (f/child root "scripts/toolchain/frontend-patches.json"))
                                                    (or core-config (f/child root "scripts/toolchain/config.json")) false)]
                           (println (str frontend)) (when selection (println key)))
              "lake" (println (str (lake/prepare! session prefix cache (or config (f/child root "scripts/toolchain/lake.json")))))
              "guard" (println (str (guard/prepare! session root prefix cache))))) 0
          (catch Throwable error (binding [*out* *err*] (println (str "SDK preparation: " (.getMessage error)))) 1))))))
(defn -main [& args] (System/exit (main! args)))
