module

public import Purelib.Tactic.OperationalEquivalence
-- Generated client proofs retain sharp channel congruence and arithmetic readback laws.
public import Purelib.Calculus.Analytic.ComplexVal.CCL -- shake: keep
meta import Lean.Elab.Tactic.Basic
meta import Lean.Elab.Tactic.ElabTerm
meta import Lean.Meta.AppBuilder

/-! Operational polynomial comparisons for sharp analytic values through their original CCL channels. -/

meta section
namespace Purelib.Calculus.Analytic.ComplexVal.OperationalEquivalence

open Lean Meta Elab Tactic
open Purelib.Calculus.Analytic
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- An operational expression and a sharp comparison of its zero-bit reading with the original term. -/
private structure Reading where
  /-- The original coherent expression after translating its arithmetic operations. -/
  channel : Expr
  /-- Sharp equality of the translated reading with the supplied analytic term. -/
  agreement : Expr

/-- A directed sharp comparison supplied by the caller, with its original endpoints and proof. -/
private structure Rewrite where
  /-- The sharp expression to replace. -/
  left : Expr
  /-- The supplied replacement expression. -/
  right : Expr
  /-- The checked sharp comparison of the two endpoints. -/
  proof : Expr

private def transitive (first second : Expr) : MetaM Expr :=
  mkAppM ``ComplexVal.eqv_trans #[first, second]

/-- Translate sharp arithmetic one constructor at a time. An unknown source stays an original channel atom. -/
private partial def reading (rewrites : List Rewrite) (value : Expr) : MetaM Reading := do
  let value := value.consumeMData
  if let some step ← rewrites.findM? (fun step => do
      if step.left == value then return true
      unless step.left.getAppFn == value.getAppFn do return false
      withReducible (isDefEq step.left value)) then
    let next ← reading (rewrites.filter fun rule => rule.left != step.left) step.right
    return ⟨next.channel, ← transitive next.agreement (← mkAppM ``ComplexVal.eqv_symm #[step.proof])⟩
  let bits := mkNatLit 0
  let fn := value.getAppFn
  let args := value.getAppArgs
  if value.isAppOfArity ``ComplexVal.sub 2 then
    let negative ← mkAppM ``ComplexVal.neg #[args[1]!]
    let sum ← reading rewrites (← mkAppM ``ComplexVal.add #[args[0]!, negative])
    let sub ← mkAppM ``ComplexVal.sub_eqv_add_neg args
    return ⟨sum.channel, ← transitive sum.agreement (← mkAppM ``ComplexVal.eqv_symm #[sub])⟩
  if args.size == 2 && (fn.isConstOf ``ComplexVal.add || fn.isConstOf ``ComplexVal.mul) then
    let add := fn.isConstOf ``ComplexVal.add
    let l ← reading rewrites args[0]!
    let r ← reading rewrites args[1]!
    let channel ← mkAppM (if add then ``CoherentNamed.add else ``CoherentNamed.mul) #[l.channel, r.channel]
    let law ← mkAppM (if add then ``ComplexVal.ofChannel_add else ``ComplexVal.ofChannel_mul)
      #[l.channel, r.channel, bits, bits, bits]
    let same ← mkAppM (if add then ``ComplexVal.add_congr else ``ComplexVal.mul_congr) #[l.agreement, r.agreement]
    return ⟨channel, ← transitive law same⟩
  if args.size == 1 && (fn.isConstOf ``ComplexVal.neg || fn.isConstOf ``ComplexVal.conj) then
    let neg := fn.isConstOf ``ComplexVal.neg
    let x ← reading rewrites args[0]!
    let channel ← mkAppM (if neg then ``CoherentNamed.neg else ``CoherentNamed.conj) #[x.channel]
    let law ← mkAppM (if neg then ``ComplexVal.ofChannel_neg else ``ComplexVal.ofChannel_conj) #[x.channel, bits, bits]
    let same ← mkAppM (if neg then ``ComplexVal.neg_congr else ``ComplexVal.conj_congr) #[x.agreement]
    return ⟨channel, ← transitive law same⟩
  if value.isAppOfArity ``ComplexVal.ofChannel 2 then
    let name ← mkAppM ``CoherentNamed.name #[args[0]!]
    let same ← mkAppM ``NamedEquivalent.refl #[name]
    return ⟨args[0]!, ← mkAppM ``ComplexVal.ofChannel_congr #[same, bits, args[1]!]⟩
  if fn.isConstOf ``ComplexVal.zero || fn.isConstOf ``ComplexVal.one || value.isAppOfArity ``ComplexVal.ofRat 1 then
    if let some unfolded ← unfoldDefinition? value then return ← reading rewrites unfolded
  if value.isAppOfArity ``ComplexVal.ofGaussian 1 && !args[0]!.hasFVar then
    let channel ← mkAppM ``CoherentNamed.Coherence.exact #[args[0]!]
    let sharp ← mkAppM ``NamedEquivalent.symm #[← mkAppM ``ComplexVal.toChannel_ofGaussian args]
    return ⟨channel, ← mkAppM ``ComplexVal.ofChannel_eqv #[sharp, bits]⟩
  return ⟨← mkAppM ``ComplexVal.toChannel #[value], ← mkAppM ``ComplexVal.ofChannel_toChannel #[value, bits]⟩

/-- Transport the operational normalizer's checked result back to the two original sharp terms. -/
private def compareSharp (hints : Array Term) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``ComplexVal.Eqv 2 do throwUnsupportedSyntax
  let mut rewrites := #[]
  let mut evidence := #[]
  for hint in hints do
    let proof ← instantiateMVars (← elabTerm hint none)
    let ty := (← inferType proof).consumeMData
    if ty.isAppOfArity ``ComplexVal.Eqv 2 then
      rewrites := rewrites.push (⟨ty.getAppArgs[0]!.consumeMData, ty.getAppArgs[1]!, proof⟩ : Rewrite)
    else evidence := evidence.push hint
  let left ← reading rewrites.toList target.getAppArgs[0]!
  let right ← reading rewrites.toList target.getAppArgs[1]!
  let channelName (x : Reading) := mkAppM ``CoherentNamed.name #[x.channel]
  let same ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``NamedEquivalent #[← channelName left, ← channelName right])
  let bridge ← mkAppM ``ComplexVal.ofChannel_congr #[same, mkNatLit 0, mkNatLit 0]
  let proof ← transitive (← mkAppM ``ComplexVal.eqv_symm #[left.agreement]) (← transitive bridge right.agreement)
  goal.assign proof
  replaceMainGoal [same.mvarId!]
  evalTactic (← `(tactic| ccl_equiv [$evidence,*]))

elab_rules : tactic
  | `(tactic| ccl_equiv) => compareSharp #[]
  | `(tactic| ccl_equiv [$hints:term,*]) => compareSharp hints.getElems

end Purelib.Calculus.Analytic.ComplexVal.OperationalEquivalence
end
