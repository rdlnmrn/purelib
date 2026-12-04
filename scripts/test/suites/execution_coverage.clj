(ns purelib.test.execution-coverage
  "Compiled positive and negative controls for authoritative physical IR
   execution coverage, pinned standard-runtime trust and project implemented_by
   policy."
  (:require [clojure.test :refer [deftest is]]
            [purelib.artifacts.constructions :as constructions]
            [purelib.artifacts.execution-coverage :as coverage]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.observations :as obs]
            [purelib.kernel.inputs :as inputs]
            [purelib.testing.compiled-audit :as fixture])
  (:import [java.nio.file Files Path]))

(defn- run-scope-check [search module project-owners]
  (let [context (imports/context search)
        env (imports/environment context [module] true)
        metadata (obs/root-metadata env)
        requests (mapv (fn [name] {:module module :name name})
                       (obs/mathematical-roots env metadata module (obs/inventory env module)))
        res (coverage/check-scope! env metadata requests [module] [] project-owners)]
    (imports/verify! context)
    (assoc res :env env :metadata metadata :requests requests)))

(deftest ^{:memory-gib 4 :heap-mib 1536} clean-math-output-and-impure-meta-producer-pass
  (fixture/with-compiler!
    (fn [{:keys [search environment] :as compiler}]
      (let [binding (inputs/bindings)
            pins (coverage/observe-runtime-pins! binding (get environment "LEAN_SYSROOT"))]
        (is (true? (:verified pins)) (pr-str pins))
        (is (= coverage/rule-standard-runtime (:rule pins)))
        (is (= 5 (count (:inputs pins)))))
      (let [module "Purelib.ExecCov.Clean"
            src "module
meta import Lean.CoreM

public inductive Color where
  | red
  | green
  | blue

public def colorCode : Color → Nat
  | .red => 1
  | .green => 2
  | .blue => 3

public def allProp : Prop := ∀ (P : Prop), P → P

public theorem allProp_proof : allProp := fun _ h => h

public def addScaled (a b : Nat) : Nat := (a + b) * 3

meta def impureProducer : Lean.CoreM Nat := do
  let _ ← Lean.getEnv
  pure 42
"]
        (fixture/compile! compiler module src)
        (let [res (run-scope-check search module #{module})]
          (is (true? (:ok res)) (pr-str (:violations res)))
          (is (empty? (:violations res)))
          (is (pos? (:visited_ir_nodes res)))
          (is (pos? (:verified_ctor_idx_registrations res)))
          (let [c-findings (constructions/findings (:env res) (:requests res)
                                                   [constructions/quotient-violations])]
            (is (empty? c-findings))))))))

(deftest ^{:memory-gib 4 :heap-mib 1536} rejects-new-authored-and-programmatic-implemented-by
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      ;; 1. Authored @[implemented_by] in a project module
      (let [authored "Purelib.ExecCov.AuthoredImpl"
            authored-src "module
def implFn (n : Nat) : Nat := n + 1

@[implemented_by implFn]
public def specFn (n : Nat) : Nat := n + 1
"]
        (fixture/compile! compiler authored authored-src)
        (let [res (run-scope-check search authored #{authored})
              kinds (set (map :kind (:violations res)))]
          (is (false? (:ok res)))
          (is (contains? kinds :disallowed-project-implemented-by))))
      ;; 2. Programmatic Lean.Compiler.setImplementedBy registration
      (let [prog "Purelib.ExecCov.ProgrammaticImpl"
            prog-src "module
meta import Lean.Compiler.ImplementedByAttr
meta import Lean.Elab.Command

public def targetFn (n : Nat) : Nat := n + 2
public def sourceFn (n : Nat) : Nat := n + 2

run_meta do
  let env ← Lean.getEnv
  match Lean.Compiler.setImplementedBy env `sourceFn `targetFn with
  | .ok env' => Lean.setEnv env'
  | .error msg => throwError msg
"]
        (fixture/compile! compiler prog prog-src)
        (let [res (run-scope-check search prog #{prog})
              kinds (set (map :kind (:violations res)))]
          (is (false? (:ok res)))
          (is (contains? kinds :disallowed-project-implemented-by)))))))

(deftest ^{:memory-gib 4 :heap-mib 1536} rejects-unadmitted-extern-unsafe-partial-and-math-diagnostic-trace
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (let [ext-mod "Purelib.ExecCov.BadExtern"
            unsafe-mod "Purelib.ExecCov.BadUnsafe"
            partial-mod "Purelib.ExecCov.BadPartial"
            bad-trace "Purelib.ExecCov.BadTrace"
            ok-trace "TestPurelib.ExecCov.OkTrace"
            trace-src "module
public def traced (n : Nat) : Nat := dbgTrace \"hello\" (fun _ => n + 1)
"]
        (fixture/compile-all! compiler
          [[ext-mod "module
@[extern \"purelib_custom_c_symbol\"]
public opaque badExtern (n : Nat) : Nat

public def useBadExtern (n : Nat) : Nat := badExtern n
"]
           [unsafe-mod "module
public unsafe def badUnsafe (n : Nat) : Nat := n + 1
"]
           [partial-mod "module
public partial def badPartial (n : Nat) : Nat :=
  if n == 0 then 0 else badPartial (n + 1)
"]
           [bad-trace trace-src]
           [ok-trace trace-src]])
        (let [context (imports/context search)
              env (imports/environment context [ext-mod unsafe-mod partial-mod bad-trace] true)
              metadata (obs/root-metadata env)
              check-mod (fn [e m mod]
                          (let [requests (mapv (fn [name] {:module mod :name name})
                                               (obs/mathematical-roots e m mod (obs/inventory e mod)))]
                            (coverage/check-scope! e m requests [mod] [] #{mod})))
              ext-res (check-mod env metadata ext-mod)
              unsafe-res (check-mod env metadata unsafe-mod)
              partial-res (check-mod env metadata partial-mod)
              bad-res (check-mod env metadata bad-trace)
              ok-ctx (imports/context search)
              ok-env (imports/environment ok-ctx [ok-trace] true)
              ok-meta (obs/root-metadata ok-env)
              ok-res (check-mod ok-env ok-meta ok-trace)]
          (imports/verify! context)
          (imports/verify! ok-ctx)
          (is (false? (:ok ext-res)))
          (is (contains? (set (map :kind (:violations ext-res))) :unadmitted-extern))
          (is (false? (:ok unsafe-res)))
          (is (contains? (set (map :kind (:violations unsafe-res))) :unadmitted-unsafe))
          (is (false? (:ok partial-res)))
          (is (contains? (set (map :kind (:violations partial-res))) :disallowed-partial))
          (is (false? (:ok bad-res)))
          (is (contains? (set (map :kind (:violations bad-res))) :disallowed-diagnostic-trace))
          (is (true? (:ok ok-res)) (pr-str (:violations ok-res))))))))

(deftest ^{:memory-gib 4 :heap-mib 1536} rejects-tampered-runtime-pins-and-quotient-without-soundness
  (fixture/with-compiler!
    (fn [{:keys [root search] :as compiler}]
      ;; 1. Tampered lean.h in a synthetic sysroot copy fails runtime pin check
      (let [^Path fake-sdk (.resolve ^Path root "tampered-sdk")
            ^Path inc (.resolve fake-sdk "include/lean")
            binding (inputs/bindings)]
        (Files/createDirectories inc (make-array java.nio.file.attribute.FileAttribute 0))
        (spit (str (.resolve inc "lean.h")) "/* tampered */\n")
        (let [pins (coverage/observe-runtime-pins! binding (str fake-sdk))]
          (is (false? (:verified pins)))
          (is (= "runtime-pin-mismatch" (:reason pins)))
          (is (seq (:mismatches pins)))))
      ;; 2. Missing sysroot fails closed
      (let [pins (coverage/observe-runtime-pins! (inputs/bindings) nil)]
        (is (false? (:verified pins)))
        (is (= "missing-sysroot" (:reason pins))))
      ;; 3. Quotient primitive without Quot.sound is still rejected by construction rules
      (let [quot-mod "Purelib.ExecCov.BadQuot"
            quot-src "module
public def badQuot (n : Nat) : Quot (fun (a b : Nat) => a = b) := Quot.mk _ n
"]
        (fixture/compile! compiler quot-mod quot-src)
        (let [context (imports/context search)
              env (imports/environment context [quot-mod] true)
              metadata (obs/root-metadata env)
              requests (mapv (fn [name] {:module quot-mod :name name})
                             (obs/mathematical-roots env metadata quot-mod (obs/inventory env quot-mod)))
              findings (constructions/findings env requests [constructions/quotient-violations])]
          (imports/verify! context)
          (is (seq findings))
          (is (some #(= "quotient-primitive-exclusion-v1" (:rule %)) findings)))))))

(defn- check-module-in-env [env metadata module project-owners]
  (let [requests (mapv (fn [name] {:module module :name name})
                       (obs/mathematical-roots env metadata module (obs/inventory env module)))]
    (coverage/check-scope! env metadata requests [module] [] project-owners)))

(deftest ^{:memory-gib 4 :heap-mib 1536} rejects-noncomputable-and-audits-safe-opaque
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (let [nc-mod "Purelib.ExecCov.BadNoncomp"
            op-mod "Purelib.ExecCov.GoodOpaque"]
        (fixture/compile-all! compiler
          [[nc-mod "module
public noncomputable def badNc (n : Nat) : Nat := n + 1
"]
           [op-mod "module
public opaque goodOpaque (n : Nat) : Nat := n + 1
"]])
        (let [context (imports/context search)
              env (imports/environment context [nc-mod op-mod] true)
              metadata (obs/root-metadata env)
              nc-res (check-module-in-env env metadata nc-mod #{nc-mod})
              op-res (check-module-in-env env metadata op-mod #{op-mod})]
          (imports/verify! context)
          (is (false? (:ok nc-res)))
          (is (contains? (set (map :kind (:violations nc-res))) :disallowed-noncomputable))
          (is (true? (:ok op-res)) (pr-str (:violations op-res)))
          (is (pos? (:visited_ir_nodes op-res))))))))

(deftest ^{:memory-gib 4 :heap-mib 1536} scopes-pure-math-panic-host-io-and-core-partials
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      ;; Pure-math panicCore, host-IO, and Core partial are rejected; allowed in Examples/TestPurelib
      (let [bad-mod "Purelib.ExecCov.BadPureMath"
            ok-ex "Purelib.Examples.ExecCov.OkExample"
            ok-test "TestPurelib.ExecCov.OkHarness"]
        (fixture/compile-all! compiler
          [[bad-mod "module
public import Init.System.IO
public def boomBad (n : Nat) : Nat := panic! \"boom\"
public def readEnvBad : IO (Option String) := IO.getEnv \"HOME\"
public def mkDirsBad (p : System.FilePath) : IO Unit := IO.FS.createDirAll p
"]
           [ok-ex "module
public import Init.System.IO
public def readEnvEx : IO (Option String) := IO.getEnv \"HOME\"
"]
           [ok-test "module
public import Init.System.IO
public def boomTest (n : Nat) : Nat := panic! \"boom\"
public def readEnvTest : IO (Option String) := IO.getEnv \"HOME\"
public def mkDirsTest (p : System.FilePath) : IO Unit := IO.FS.createDirAll p
"]])
        ;; Load Init.System.IO once across all three modules
        (let [context (imports/context search)
              env (imports/environment context [bad-mod ok-ex ok-test] true)
              metadata (obs/root-metadata env)
              bad-res (check-module-in-env env metadata bad-mod #{bad-mod})
              bad-kinds (set (map :kind (:violations bad-res)))
              ex-res (check-module-in-env env metadata ok-ex #{ok-ex})
              test-res (check-module-in-env env metadata ok-test #{ok-test})]
          (imports/verify! context)
          (is (false? (:ok bad-res)))
          (is (contains? bad-kinds :disallowed-runtime-panic))
          (is (contains? bad-kinds :disallowed-host-io))
          (is (contains? bad-kinds :disallowed-partial))
          (is (true? (:ok ex-res)) (pr-str (:violations ex-res)))
          (is (true? (:ok test-res)) (pr-str (:violations test-res))))))))

(deftest ^{:memory-gib 4 :heap-mib 1536} rejects-private-acc-infinity-namespace-and-axiom-csimp
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (let [acc-mod "Purelib.ExecCov.PrivateAcc"
            inf-mod "Purelib.ExecCov.BadStream"
            csimp-mod "Purelib.ExecCov.BadCsimp"]
        (fixture/compile-all! compiler
          [[acc-mod "module
public inductive MyAcc {α : Type} (r : α → α → Prop) : α → Prop where
  | intro (x : α) (h : ∀ y, r y x → MyAcc r y) : MyAcc r x

public def useMyAcc {α : Type} {r : α → α → Prop} {x : α} : MyAcc r x → Nat
  | .intro _ _ => 0
"]
           [inf-mod "module
public import Init.Data.Stream
public def nextStream [Stream ρ α] (s : ρ) : Option (α × ρ) := Stream.next? s
"]
           [csimp-mod "module
public def f (n : Nat) : Nat := n + 1
public def g (n : Nat) : Nat := n + 1
@[csimp] public theorem f_eq_g : @f = @g := funext (fun _ => rfl)
public def useF (n : Nat) : Nat := f n
"]])
        (let [context (imports/context search)
              env (imports/environment context [acc-mod inf-mod csimp-mod] true)
              metadata (obs/root-metadata env)
              acc-reqs (mapv (fn [name] {:module acc-mod :name name})
                             (obs/mathematical-roots env metadata acc-mod (obs/inventory env acc-mod)))
              inf-reqs (mapv (fn [name] {:module inf-mod :name name})
                             (obs/mathematical-roots env metadata inf-mod (obs/inventory env inf-mod)))
              acc-findings (constructions/findings env acc-reqs
                             [(constructions/large-eliminating-recursive-prop-obligations env)])
              inf-findings (constructions/findings env inf-reqs
                             [(constructions/infinity-namespace-exclusions env)])
              csimp-res (check-module-in-env env metadata csimp-mod #{csimp-mod})]
          (imports/verify! context)
          (is (some #(= "large-eliminating-recursive-prop-v1" (:rule %)) acc-findings)
              (pr-str acc-findings))
          (is (some #(= "infinity-namespace-exclusion-v1" (:rule %)) inf-findings)
              (pr-str inf-findings))
          (is (false? (:ok csimp-res)))
          (is (some #(and (= :invalid-csimp-proof (:kind %))
                          (= "csimp-proof-uses-axioms" (:reason %)))
                    (:violations csimp-res))
              (pr-str (:violations csimp-res))))))))
