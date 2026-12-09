module

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.List.Permutation
import Purelib.Data.Vector.Basic

/-!
# Retained productive source heads under occurrence reordering

The same two supplied productive heads and their materialized sampling
views feed two differently ordered whole folds. One head occurs twice;
the operational comparison retains both complete folds and views.
-/

namespace TestPurelib.Approximation.Gaussian.CoherentSum

open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Enclosure (Ball)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)

/-- The original occurrence budget is available for arbitrary ordered words. -/
example {Index : Type} (epsilon : Rational) (positive : 0 < epsilon) (word : List Index) :
    (word.length : Rational) * ((word.length : Rational) * Sum.occurrenceTarget epsilon word) ≤ epsilon / 16 :=
  Sum.occurrenceTarget_paid epsilon positive word

/-- Repeated occurrences read distinct positions of the actual nested sum state. -/
example (first last : CoherentNamed)
    (state : (Sum.sumList [first, last, first]).name.process.State) :
    let retained := Sum.splitState [first, last, first] state
    retained.get [first, last, first] 0 = state.1 ∧
      retained.get [first, last, first] 1 = state.2.1 ∧
      retained.get [first, last, first] 2 = state.2.2.1 :=
  ⟨rfl, rfl, rfl⟩

/-- The empty sum keeps its original zero-tail state under the round trip. -/
example (state : (Sum.sumList []).name.process.State) :
    Sum.joinState [] (Sum.splitState [] state) = state :=
  Sum.joinState_splitState [] state

/-- Adoption reads the saved whole state through its original sum equation. -/
example (first last whole : CoherentNamed) (original : whole = Sum.sumList [first, last])
    (state : whole.name.process.State) :
    Sum.joinState [first, last] (Sum.splitStateOfOriginal [first, last] whole original state) =
      original ▸ state :=
  Sum.joinState_splitState [first, last] (original ▸ state)

/-- Independent states of one process are compared through their actual cached balls. -/
example (whole : CoherentNamed) (first last : whole.name.process.State)
    (target : Rational) (positive : 0 < target) :
    let firstBall := whole.name.process.ball first
    let lastBall := whole.name.process.ball last
    let payment := Sum.centerPayment whole first last firstBall lastBall rfl rfl target positive
    payment.residual = firstBall.center - lastBall.center ∧
      whole.coherent.allowance payment.firstSide.refined < target ∧
      whole.coherent.allowance payment.lastSide.refined < target := by
  let payment := Sum.centerPayment whole first last (whole.name.process.ball first)
    (whole.name.process.ball last) rfl rfl target positive
  exact ⟨payment.residual_eq, payment.firstSide.paid, payment.lastSide.paid⟩

/-- Three cached balls keep both occurrences of the first process and their separate states. -/
example (first last : CoherentNamed)
    (one three : first.name.process.State) (two : last.name.process.State)
    (oneBall twoBall threeBall : Ball)
    (oneOriginal : oneBall = first.name.process.ball one)
    (twoOriginal : twoBall = last.name.process.ball two)
    (threeOriginal : threeBall = first.name.process.ball three) :
    let rows : Sum.BallSpine [first, last, first] :=
      ⟨one, ⟨oneBall, oneOriginal⟩, two, ⟨twoBall, twoOriginal⟩, three, ⟨threeBall, threeOriginal⟩, ()⟩
    (rows.ball [first, last, first]).center = oneBall.center + (twoBall.center + (threeBall.center + 0)) := by
  rfl

/-- Both original productive folds and finite sampling folds remain actual stored objects with their comparison. -/
private def Reordered :=
  (first : CoherentNamed) × (last : CoherentNamed) ×
  (_firstGeometric : GeometricApproximation) × (_lastGeometric : GeometricApproximation) ×
  NamedEquivalent first.name last.name

/-- Construct the two distinct ordered folds from the same supplied heads, retaining the repeated occurrence. -/
private def repeated (first last : CoherentNamed) : Reordered := by
  let heads : VectorData CoherentNamed 2 := vectorOfFn fun index => if index.val = 0 then first else last
  let views : VectorData GeometricApproximation 2 :=
    vectorOfFn fun index => GeometricApproximation.ofNamed (heads index).name
  have original (index : Fin 2) : views index = GeometricApproximation.ofNamed (heads index).name :=
    vectorOfFn_apply _ index
  let before : List (Fin 2) := [0, 1, 0]
  let after : List (Fin 2) := [1, 0, 0]
  have order : List.Perm before after := .swap 1 0 [0]
  let firstOutput := Sum.sumList (before.map heads)
  let lastOutput := Sum.sumList (after.map heads)
  let firstGeometric := Sum.geometricList (before.map views)
  let lastGeometric := Sum.geometricList (after.map views)
  let relation := Sum.reordering_ofObservations heads views original order firstOutput lastOutput
    firstGeometric lastGeometric rfl rfl rfl rfl
  exact ⟨firstOutput, lastOutput, firstGeometric, lastGeometric, relation⟩

/-- Every pair of actual productive inputs constructs the retained ordered comparison without an equivalence premise. -/
example (first last : CoherentNamed) : Nonempty Reordered := ⟨repeated first last⟩

/-- Actual signed exact heads exercise the repeated-occurrence constructor without changing its original banks. -/
example : Nonempty Reordered :=
  ⟨repeated (CoherentNamed.Coherence.exact 2) (CoherentNamed.Coherence.exact (-1))⟩

/-- Empty source words adopt one actual empty output and geometric fold on both sides. -/
private def empty : Reordered := by
  let heads : Unit → CoherentNamed := fun _ => CoherentNamed.Coherence.exact 7
  let views := fun index => GeometricApproximation.ofNamed (heads index).name
  let word : List Unit := []
  let output := Sum.sumList (word.map heads)
  let geometric := Sum.geometricList (word.map views)
  let relation := Sum.reordering_ofObservations heads views (fun _ => rfl) (List.Perm.nil)
    output output geometric geometric rfl rfl rfl rfl
  exact ⟨output, output, geometric, geometric, relation⟩

/-- The actual empty comparison retains its supplied whole folds without a head occurrence. -/
example : Nonempty Reordered := ⟨empty⟩

end TestPurelib.Approximation.Gaussian.CoherentSum
