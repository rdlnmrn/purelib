(ns purelib.toolchain.combined
  "Inputs shared by the combined Core/frontend bootstrap and selector."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.toolchain.epoch-job :as job] [purelib.toolchain.files :as f]
            [purelib.toolchain.preparation :as sdk])
  (:import [java.nio.file Files Path]))

(set! *warn-on-reflection* true)

(defn installed-owners
  "Enumerate the complete original Init, Lean and Std installation."
  [session base]
  (let [lib (f/child base "lib/lean")
        owners (into []
                     (comp
                       (map #(.relativize lib ^Path %))
                       (filter #(#{ "Init" "Lean" "Std" }
                                  (first (str/split (str %) #"/|\.olean$"))))
                       (map #(str/replace (subs (str %) 0 (- (count (str %)) 6)) "/" ".")))
                     (sdk/tree! session lib true ".olean"))]
    (b/require! (every? (set owners) ["Init" "Lean" "Std"]) "incomplete installed Core owner inventory")
    (doseq [module owners :let [relative (job/module-path module)]]
      (b/require! (and (Files/isRegularFile (f/child base (str "src/lean/" relative ".lean")) b/no-links)
                       (every? #(Files/isRegularFile (f/child lib (str relative %)) b/no-links) job/parts))
                  (str "installed Core owner has incomplete original parts or source: " module)))
    owners))

(defn- checked-input! [binding ^Path owner relative expected]
  (let [parent (.getParent owner) path (f/child parent relative)]
    (b/require! (and (not (.isAbsolute (f/path relative))) (.startsWith (f/canonical path) (f/canonical parent))
                     (string? expected) (= expected (f/sha! binding path)))
                (str "combined toolchain input differs: " path))
    path))

(defn- unique-modules! [rows label]
  (b/require! (and (vector? rows) (seq rows) (every? #(string? (get % "module")) rows)) (str "missing " label " modules"))
  (let [modules (into {} (map (juxt #(get % "module") identity)) rows)]
    (b/require! (= (count rows) (count modules)) (str "duplicate " label " module"))
    modules))

(defn frontend-config!
  "Verify that the combined bootstrap implements the pinned frontend contract."
  ([binding config config-path] (frontend-config! binding config config-path nil))
  ([binding config config-path requested-frontend]
   (let [contract (get config "combined_frontend") config-path (.toAbsolutePath (f/path config-path))
         _ (b/require! (and (true? (get config "rebuild_all"))
                          (map? contract) (= #{"config" "sha256"} (set (keys contract))))
                     "combined frontend requires an explicit complete Core regeneration")
         selected (checked-input! binding config-path (get contract "config") (get contract "sha256"))
         path (if requested-frontend (.toAbsolutePath (f/path requested-frontend)) selected)
         _ (b/require! (= (get contract "sha256") (f/sha! binding path)) "selected frontend contract differs")
         frontend (f/read! binding path)
         _ (b/require! (= 1 (get frontend "schema")) "unsupported frontend contract")
         owners (unique-modules! (get frontend "sources") "frontend")
         sources (unique-modules! (get config "sources") "Core source")
         native (unique-modules! (get config "native_replacements") "Core native replacement")]
     (doseq [[module row] owners]
       (let [source (sources module) member (native module)
             fields ["original_source_sha256" "candidate_source_sha256" "patch_sha256"]
             expected {"archive_member" (get row "archive_member") "instance" (parse-long (str (get row "archive_instance")))
                       "original_member_count" (get row "archive_member_count") "initializer_symbol" (get row "initializer")
                       "original_member_sha256" (get row "original_member_sha256")}]
         (b/require! (and source member (every? #(and (string? (get row %)) (= (get row %) (get source %))) fields))
                     (str "combined frontend source differs: " module))
         (checked-input! binding selected (get row "patch") (get row "patch_sha256"))
         (checked-input! binding path (get row "patch") (get row "patch_sha256"))
         (checked-input! binding config-path (get source "patch") (get row "patch_sha256"))
         (b/require! (and (= "libLean.a" (get member "archive" "libLean.a")) (= expected (select-keys member (keys expected))))
                     (str "combined frontend native member differs: " module))
         (b/require! (= (get-in config ["additional_imports" module] []) (get-in frontend ["additional_imports" module] []))
                     (str "combined frontend import contract differs: " module))))
     (let [sha (get frontend "driver_sha256")]
       (b/require! (= sha (get config "native_driver_source_sha256")) "combined frontend CLI source differs")
       (checked-input! binding selected (get frontend "driver") sha)
       (checked-input! binding path (get frontend "driver") sha)
       (checked-input! binding config-path (get config "native_driver_source") sha))
     (f/bind! binding selected))))
