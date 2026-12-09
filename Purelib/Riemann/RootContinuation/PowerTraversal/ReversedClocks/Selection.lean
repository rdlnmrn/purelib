module

public import Purelib.Riemann.RootContinuation.PowerTraversal.ReversedClocks.Polynomial
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport.Named
public import Purelib.Data.Vector.Dependent

/-! # Localized names at the actual paid occurrences of a reverse chord -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian.Provenance.Power (PowerIdentity)

namespace MovePointPath

variable {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
  {first : UnitVertex.Prepared source degree degreeTwo} {last : UnitVertex.Prepared target degree degreeTwo}
  {move : Unit.Move.Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
    first.frame last.canonical last.frame}
  {roots : Unit.Move.Path.Preparation.Prepared.Roots move last.roots}
  {label : Fin degree.value} {leftStart rightStart : Nat}
  {packet : EdgeMoveEndpoints first last move roots label leftStart rightStart}
  {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
  {requested : Rational} {initial rootTargetStart rootSourceStart targetStart sourceStart : Nat}
  {clocks : EdgeMoveClocks first last move roots label leftStart rightStart packet
    denominator apart anchor requested initial}

/-- One complete numerical fibre and the name selected there by this original carried program. -/
@[expose] public def ReversedPointSelection
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    {floor ceiling : Rational} (budget : ParameterBudget floor ceiling degree) (anchorParameter : Canonical)
    (lower : ∀ time, 0 ≤ time ∧ time ≤ 1 → floor ≤ normSq (reverseParameter source target anchorParameter time))
    (position : Fin path.clockWord.val.length) :=
  (fibre : ParameterBudget.Fibre budget (reverseParameter source target anchorParameter)
    lower (path.clockWord.get position)) ×
    RootOwnerFrames.NameSelection (fun index => (fibre.preparedCache index).approximation.val.toNamed)
      (path.pointAt position.rev).2.2.2.2.val.name

/-- Localize the same original carried program at this bounded reverse occurrence.

The coefficient and power equation come from the original paid point
and its mirrored ordinal. The selected name and complete fibre reuse one
owned local preparation.
-/
public def prepareReversedPointSelection
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    {floor ceiling : Rational} (budget : ParameterBudget floor ceiling degree) (anchorParameter : Canonical)
    (lower : ∀ time, 0 ≤ time ∧ time ≤ 1 → floor ≤ normSq (reverseParameter source target anchorParameter time))
    (position : Fin path.clockWord.val.length)
    (upper : normSq (reverseParameter source target anchorParameter (path.clockWord.get position).parameter) ≤
      budget.upper)
    (denominatorUnit : PowerIdentity denominator degree.value 1)
    (anchorEquation : PowerIdentity anchor degree.value anchorParameter) :
    path.ReversedPointSelection budget anchorParameter lower position := by
  let clock := path.clockWord.get position
  let parameter := reverseParameter source target anchorParameter clock.parameter
  let paid := lower clock.parameter clock.inside
  have positive : 0 < normSq parameter :=
    ((congrArg (fun amount : Rational => 0 < amount) budget.lower_eq).mp budget.lower_positive).trans_le paid
  have nonzero : parameter ≠ 0 := by
    intro zero
    exact (positive.trans_eq ((congrArg normSq zero).trans normSq_zero)).2
      (Rat.Fraction.Order.Basic.le_refl 0)
  let carried := (path.pointAt position.rev).2.2.2.2.val
  exact ParameterBudget.FibreAt.prepareNamed budget parameter paid upper nonzero degreeTwo carried
    (path.reversedPointPower position denominatorUnit anchorParameter anchorEquation)

/-- Materialize the carried name at every actual reverse occurrence, reusing both complete endpoint caches.

The two previously prepared endpoint selections are kept verbatim.
Each interior occurrence is localized from its original carried program
and this same scaled affine coefficient, with its own retained ordinal.
-/
public def prepareReversedPointSelections
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    {floor ceiling : Rational} (budget : ParameterBudget floor ceiling degree) (anchorParameter : Canonical)
    (lower : ∀ time, 0 ≤ time ∧ time ≤ 1 → floor ≤ normSq (reverseParameter source target anchorParameter time))
    (upper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      normSq (reverseParameter source target anchorParameter time) ≤ budget.upper)
    (denominatorUnit : PowerIdentity denominator degree.value 1)
    (anchorEquation : PowerIdentity anchor degree.value anchorParameter)
    (firstCached : path.ReversedPointSelection budget anchorParameter lower path.clockWord.first)
    (lastCached : path.ReversedPointSelection budget anchorParameter lower path.clockWord.last) :
    let family := path.ReversedPointSelection budget anchorParameter lower
    {values : DependentVector family //
      values.get path.clockWord.first = firstCached ∧ values.get path.clockWord.last = lastCached} := by
  let word := path.clockWord
  let family := path.ReversedPointSelection budget anchorParameter lower
  let choose (position : Fin word.val.length) : family position :=
    if equal : position = word.first then
      Eq.mpr (congrArg family equal) firstCached
    else if equal : position = word.last then
      Eq.mpr (congrArg family equal) lastCached
    else
      let clock := word.get position
      path.prepareReversedPointSelection budget anchorParameter lower position (upper clock.parameter clock.inside)
        denominatorUnit anchorEquation
  have distinct : word.last ≠ word.first :=
    Ne.symm (word.first_ne_last fun same =>
      (show (0 : Rational) ≠ 1 by decide) (congrArg Subdivision.Endpoint.parameter same))
  have firstRead : choose word.first = firstCached := by
    dsimp only [choose]
    rewrite [dite_eq_left rfl]
    rfl
  have lastRead : choose word.last = lastCached := by
    dsimp only [choose]
    rewrite [dite_eq_right distinct, dite_eq_left rfl]
    rfl
  exact ⟨DependentVector.ofFn choose,
    (DependentVector.ofFn_get choose word.first).trans firstRead,
    (DependentVector.ofFn_get choose word.last).trans lastRead⟩

end MovePointPath

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
