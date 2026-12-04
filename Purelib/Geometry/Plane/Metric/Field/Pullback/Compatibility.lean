module

public import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.RationalFunctions.Multivariate.Identity
public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.FilterMap
import Purelib.Data.List.OfFn.Basic

/-! # Checked compatibility of the original source and pulled-back metric coefficients -/

namespace Purelib.Geometry.Plane.Metric.Field

open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Read the two diagonal coefficients and their shared mixed coefficient in matrix order. -/
public def coefficient (field : Field) (slot : Fin 3) : RationalFunction 2 :=
  if slot = 0 then field.xx else if slot = 1 then field.xy else field.yy

/-- The three exact coefficient identities required by the original metric cache comparison. -/
public abbrev CoefficientIdentities (source target : Field) :=
  source.xx.Identity target.xx ∧ source.xy.Identity target.xy ∧ source.yy.Identity target.yy

/-- Each retained check concerns one exact pair of original rational coefficient expressions. -/
public abbrev CoefficientChecks (source target : Field) := DependentVector fun slot : Fin 3 =>
  Decidable ((source.coefficient slot).Identity (target.coefficient slot))

namespace CoefficientChecks

variable {source target : Field}

/-- Select a witnessed mismatch from the retained test of the same original coefficient. -/
private def unmatchedAt (checks : CoefficientChecks source target) (slot : Fin 3) :
    Option ((index : Fin 3) × PLift (¬ (source.coefficient index).Identity (target.coefficient index))) :=
  match checks.get slot with
  | .isTrue _ => none
  | .isFalse failed => some ⟨slot, ⟨failed⟩⟩

/-- Read every failed coefficient test in the original matrix order. -/
public def unmatched (checks : CoefficientChecks source target) :
    List ((index : Fin 3) × PLift (¬ (source.coefficient index).Identity (target.coefficient index))) :=
  (List.ofFn (fun slot : Fin 3 => slot)).filterMap checks.unmatchedAt

/-- An empty mismatch inventory certifies the identity for the original slot. -/
private theorem identity (checks : CoefficientChecks source target) (complete : checks.unmatched = [])
    (slot : Fin 3) : (source.coefficient slot).Identity (target.coefficient slot) := by
  cases original : checks.get slot with
  | isTrue accepted => exact accepted
  | isFalse failed =>
    have occurs : ⟨slot, ⟨failed⟩⟩ ∈ checks.unmatched :=
      FilterMap.mem_filterMap.mpr ⟨slot, OfFn.Basic.mem_ofFn.mpr ⟨slot, rfl⟩, by rw [unmatchedAt, original]⟩
    rw [complete] at occurs
    nomatch occurs

end CoefficientChecks

set_option genInjectivity false in
/-- A symbolic identity test compares the original coefficient tables.

An inconclusive result keeps all three tests and every failed identity.
Pointwise equality on a smaller chart overlap can still hold when a
symbolic identity fails.
-/
public inductive CoefficientComparison (source target : Field) where
  /-- The complete original coefficient identities hold. -/
  | certified (same : CoefficientIdentities source target)
  /-- The checks retained at least one unsuccessful global identity test. -/
  | inconclusive (checks : CoefficientChecks source target) (unresolved : checks.unmatched ≠ [])

/-- Check the three exact finite cross-product tables once in their original order. -/
public def compareCoefficients (source target : Field) : CoefficientComparison source target :=
  let checks : CoefficientChecks source target := DependentVector.ofFn fun slot =>
    inferInstanceAs (Decidable ((source.coefficient slot).Identity (target.coefficient slot)))
  if complete : checks.unmatched = [] then
    .certified ⟨checks.identity complete 0, checks.identity complete 1, checks.identity complete 2⟩
  else
    .inconclusive checks complete

namespace Pullback

/-- Prepare the original rational pullback and compare its coefficients to the selected source chart field.

The saved pullback supplies the comparison operands and remains available
for the pointwise cache law. Transition domain and Jacobian conditions
are used when applying that law to actual chart samples.
-/
public def prepareCompatibility (source target : Field) {map : RationalMap}
    (expressions : RationalMap.Expressions map) :
    (pullback : Pullback target expressions) × CoefficientComparison source pullback.source :=
  let pullback := Pullback.ofMap target expressions
  ⟨pullback, compareCoefficients source pullback.source⟩

/-- The bounded compatibility check retains the literal pullback of its original target metric and map. -/
public theorem prepareCompatibility_pullback (source target : Field) {map : RationalMap}
    (expressions : RationalMap.Expressions map) :
    (prepareCompatibility source target expressions).1 = ofMap target expressions := (rfl)

end Pullback

end Purelib.Geometry.Plane.Metric.Field
