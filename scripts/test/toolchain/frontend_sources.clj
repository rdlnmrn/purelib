(ns purelib.test.frontend-sources)

(def examples
  {"SharedProof" "module
import Lean
public section
namespace FrontendRegression
/-- Reflexivity at an arbitrary finite input. -/
theorem same (n : Nat) : n = n := rfl
/-- Retain the original proof application at a computed input. -/
@[expose] def retained (n : Nat) : { value : Nat // value = value } :=
  ⟨n + 1, same (n + 1)⟩
end FrontendRegression
open Lean in
run_meta do
  if (← getEnv).contains `FrontendRegression.retained._proof_1 then
    throwError \"redundant theorem application was abstracted again\"
  Meta.withLetDecl `computed (mkConst ``Nat) (mkNatLit 1) fun computed => do
    let proof := mkApp (mkConst ``FrontendRegression.same)
      (mkApp2 (mkConst ``Nat.add) computed (mkNatLit 1))
    unless (← Meta.AbstractNestedProofs.isNonTrivialProof proof) do
      throwError \"dependent let scope lost its proof-abstraction boundary\"
    let independent := mkApp (mkConst ``FrontendRegression.same)
      (mkApp2 (mkConst ``Nat.add) (mkNatLit 1) (mkNatLit 1))
    if ← Meta.AbstractNestedProofs.isNonTrivialProof independent then
      throwError \"unrelated local let disabled theorem sharing\"
  let first := Expr.forallE `first (mkConst ``Nat) (mkConst ``Nat) .default
  let second := Expr.forallE `second (mkConst ``Nat) (mkConst ``Nat) .implicit
  let converted ← Compiler.LCNF.toLCNFType (mkApp2 (mkConst ``Prod [0, 0]) first second)
  let args := converted.getAppArgs
  unless args.size == 2 do throwError \"conversion lost product arguments\"
  match args[0]!, args[1]! with
  | .forallE `first _ _ .default, .forallE `second _ _ .implicit => pure ()
  | _, _ => throwError \"conversion cache lost binder metadata\"
  let borrowed := Expr.forallE `value (markBorrowed (mkConst ``Nat)) (mkConst ``Nat) .default
  let ordinary := Expr.forallE `value (mkConst ``Nat) (mkConst ``Nat) .default
  let converted ← Compiler.LCNF.toLCNFType (mkApp2 (mkConst ``Prod [0, 0]) borrowed ordinary)
  let args := converted.getAppArgs
  unless isMarkedBorrowed args[0]!.bindingDomain! && !isMarkedBorrowed args[1]!.bindingDomain! do
    throwError \"conversion cache changed argument ownership annotations\"
  let bad : Declaration := .defnDecl {
    name := `FrontendRegression.invalid, levelParams := [], type := mkConst ``Nat,
    value := mkConst ``Bool.true, hints := .opaque, safety := .safe }
  let env ← getEnv
  match env.toKernelEnv.addDecl (← getOptions) bad with
  | .ok _ => throwError \"kernel accepted a malformed declaration\"
  | .error _ => pure ()
end
"

   "HiddenType" "module
public section
/-- An intentionally unexposed type body for the rejection control. -/
def Carrier : Type := Nat
/-- This runtime interface requires reduction unavailable in the public scope. -/
def identity (value : Carrier) : Carrier := value
end
"})
