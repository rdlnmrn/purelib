(ns purelib.testing.sdk
  "SDK selection for fixtures using the checked compiler or direct installers."
  (:require [purelib.artifacts.bytes :as b] [purelib.testing :as t])
  (:import [java.nio.file Files Path]))

(set! *warn-on-reflection* true)

(defn environment
  "Preserve the normal SDK selection, including any CCL_CORE_PREFIX override."
  []
  t/*environment*)

(defn core-prefix
  "Locate the Core manifest needed by an installer fixture."
  []
  (let [prefix (.resolve ^Path (t/root) ^Path (b/path (get (environment) "CCL_CORE_PREFIX" ".lake/core-toolchain")))]
    (b/require! (Files/isRegularFile (.resolve prefix "CORE-PREFIX.json") b/no-links)
                (str "native installer tests require a Core prefix manifest at " prefix))
    (.toRealPath prefix b/no-links)))
