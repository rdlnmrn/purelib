module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps.Chords.Movement
import Purelib.Data.List.DependentProduct
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring

/-! # Accumulate original parameter movement along the retained native trace -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
namespace ComponentPoint

open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}

/-- The last original native parameter program, read from the actual retained point spine. -/
@[expose] public def lastBoundaryParameter :
    (current : Subdivision.Endpoint) →
    ComponentPoint saved payment source coordinates sheet requested current →
    (targets : List Subdivision.Endpoint) →
    WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets → GeometricApproximation
  | _, entry, [], _ => entry.boundaryParameter
  | _, _, next :: remaining, entries => lastBoundaryParameter next entries.1 remaining entries.2

/-- The coordinate length of the same two endpoint differences satisfies the triangle bound. -/
public theorem coordinate_triangle (first middle last : Canonical) :
    coordinateLength (first - last) ≤ coordinateLength (first - middle) + coordinateLength (middle - last) := by
  have real : first.re - last.re = (first.re - middle.re) + (middle.re - last.re) := by ring1
  have imag : first.im - last.im = (first.im - middle.im) + (middle.im - last.im) := by ring1
  change Fraction.abs (first.re - last.re) + Fraction.abs (first.im - last.im) ≤ _
  rw [real, imag]
  have realBound := Bounds.Abs.abs_add_le_direct (first.re - middle.re) (middle.re - last.re)
  have imagBound := Bounds.Abs.abs_add_le_direct (first.im - middle.im) (middle.im - last.im)
  have bounded := Arithmetic.add_le_add_direct realBound imagBound
  refine bounded.trans_eq ?_
  change (Fraction.abs (first.re - middle.re) + Fraction.abs (middle.re - last.re)) +
    (Fraction.abs (first.im - middle.im) + Fraction.abs (middle.im - last.im)) =
    (Fraction.abs (first.re - middle.re) + Fraction.abs (first.im - middle.im)) +
      (Fraction.abs (middle.re - last.re) + Fraction.abs (middle.im - last.im))
  ring1

/-- Read a parameter program at its bounded index in the original point spine, including its anchor.

Index zero reads the given current point. The successor positions read
the original stored target word without rebuilding a point or a clock.
-/
@[expose] public def boundaryParameterAt (current : Subdivision.Endpoint)
    (entry : ComponentPoint saved payment source coordinates sheet requested current)
    (targets : List Subdivision.Endpoint)
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets)
    (index : Fin (targets.length + 1)) : GeometricApproximation :=
  let word : WordEntries (saved := saved) (payment := payment) (source := source)
    (coordinates := coordinates) (sheet := sheet) (requested := requested) (current :: targets) := ⟨entry, entries⟩
  (List.DependentProduct.get (current :: targets) word index).boundaryParameter

/-- Reindexing the original point spine preserves the exact parameter program at the same ordinal. -/
public theorem boundaryParameterAt_castWord {first last : List Subdivision.Endpoint} (same : first = last)
    (current : Subdivision.Endpoint)
    (entry : ComponentPoint saved payment source coordinates sheet requested current)
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) first)
    (index : Fin (first.length + 1)) :
    boundaryParameterAt current entry last (castWord same entries)
      (Fin.cast (congrArg (fun word : List Subdivision.Endpoint => word.length + 1) same) index) =
      boundaryParameterAt current entry first entries index := by
  cases same
  rfl

/-- Accumulate a consecutive bounded coordinate span by the original adjacent increments. -/
private theorem coordinate_span {size : Nat} (point : Fin (size + 1) → Canonical)
    (time : Fin (size + 1) → Rational) (rate error : Rational)
    (paid : ∀ index : Fin size,
      coordinateLength (point index.castSucc - point index.succ) ≤
        2 * (rate * (time index.succ - time index.castSucc) + error))
    (left : Fin (size + 1)) : ∀ (count : Nat) (bound : left.val + count < size + 1),
    let right : Fin (size + 1) := ⟨left.val + count, bound⟩
    coordinateLength (point left - point right) ≤
      2 * (rate * (time right - time left) + (count : Rational) * error)
  | 0, bound => by
      let right : Fin (size + 1) := ⟨left.val + 0, bound⟩
      have read : right = left := Fin.ext (Nat.add_zero left.val)
      change coordinateLength (point left - point right) ≤ 2 * (rate * (time right - time left) + 0 * error)
      rw [read, Gaussian.Basic.sub_self]
      change (0 : Rational) ≤ 2 * (rate * (time left - time left) + 0 * error)
      exact (show (0 : Rational) = 2 * (rate * (time left - time left) + 0 * error) by ring1).le
  | count + 1, bound => by
      let index : Fin size := ⟨left.val + count, Nat.lt_of_succ_lt_succ bound⟩
      let middle := index.castSucc
      let right := index.succ
      have before : left.val + count < size + 1 := middle.isLt
      have previous : coordinateLength (point left - point middle) ≤
          2 * (rate * (time middle - time left) + (count : Rational) * error) :=
        coordinate_span point time rate error paid left count before
      have head := coordinate_triangle (point left) (point middle) (point right)
      have joined := head.trans (Arithmetic.add_le_add_direct previous (paid index))
      change coordinateLength (point left - point right) ≤
        2 * (rate * (time right - time left) + ((count + 1 : Nat) : Rational) * error)
      have scalar : ((count + 1 : Nat) : Rational) = (count : Rational) + 1 :=
        Fraction.Cast.natCast_add_direct count 1
      exact joined.trans_eq (by
        change 2 * (rate * (time middle - time left) + (count : Rational) * error) +
          2 * (rate * (time right - time middle) + error) = _
        rw [scalar]
        ring1)

namespace NativeSteps.Chords

set_option cleanup.letToHave false in
/-- All paid original steps bound the same endpoint program gap over the complete retained trace.

Spatial widths telescope through the same ordered clocks. Only the
independent comparison allowance is multiplied by the actual trace count.
The same proof applies to any retained cut or subspan given that subspan's
ordered word and original movement certificate.
-/
public theorem endpointMovement_le
    (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    (rate error : Rational) (stage : Nat) :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current) →
    (trace : ParameterBudget.Trace budget parameterAt parameterLower current fibre) →
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) trace.targets) →
    MovementAt degree budget parameterAt parameterLower rate error stage current entry fibre trace entries →
    coordinateLength (entry.boundaryParameter.sample stage -
      (lastBoundaryParameter current entry trace.targets entries).sample stage) ≤
      2 * (rate * (trace.endpoint.parameter - current.parameter) + (trace.length : Rational) * error)
  | current, entry, _fibre, .nil _ _, _entries, _paid => by
      let value := entry.boundaryParameter.sample stage
      let time := current.parameter
      change coordinateLength (value - value) ≤ 2 * (rate * (time - time) + (0 : Rational) * error)
      have zero : value - value = 0 := Gaussian.Basic.sub_self _
      rw [zero]
      change (0 : Rational) ≤ _
      exact (show (0 : Rational) = 2 * (rate * (time - time) + (0 : Rational) * error) by ring1).le
  | current, entry, _fibre, .cons next nextFibre _ _ _ remaining, entries, paid => by
      let first := entry.boundaryParameter.sample stage
      let second := entries.1.boundaryParameter.sample stage
      let last := (lastBoundaryParameter next entries.1 remaining.targets entries.2).sample stage
      have span := endpointMovement_le degree budget parameterAt parameterLower rate error stage
        next entries.1 nextFibre remaining entries.2 paid.2
      have combined := (coordinate_triangle first second last).trans (Arithmetic.add_le_add_direct paid.1 span)
      have count : ((remaining.length + 1 : Nat) : Rational) = (remaining.length : Rational) + 1 :=
        Fraction.Cast.natCast_add_direct remaining.length 1
      exact combined.trans_eq (by
        change 2 * (rate * (next.parameter - current.parameter) + error) +
          2 * (rate * (remaining.endpoint.parameter - next.parameter) + (remaining.length : Rational) * error) =
          2 * (rate * (remaining.endpoint.parameter - current.parameter) +
            ((remaining.length + 1 : Nat) : Rational) * error)
        rw [count]
        ring1)

set_option cleanup.letToHave false in
/-- Each bounded native chord reads its original consecutive programs and ordered affine clocks.

The index belongs to the actual q trace's target list. Its two point reads
belong to the same dependent word as the constructed common observation
stage, so the whole source can be restricted to bounded original subspans.
-/
public theorem indexedStepMovement_le
    (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    (rate error : Rational) (stage : Nat) :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current) →
    (trace : ParameterBudget.Trace budget parameterAt parameterLower current fibre) →
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) trace.targets) →
    MovementAt degree budget parameterAt parameterLower rate error stage current entry fibre trace entries →
    (index : Fin trace.targets.length) →
    let word := current :: trace.targets
    let point := boundaryParameterAt current entry trace.targets entries
    coordinateLength ((point index.castSucc).sample stage - (point index.succ).sample stage) ≤
      2 * (rate * ((word.get index.succ).parameter - (word.get index.castSucc).parameter) + error)
  | _, _, _, .nil _ _, _, _, index => Fin.elim0 index
  | current, entry, _fibre, .cons next nextFibre _ordered _small _move remaining, entries, paid, index => by
      refine Fin.cases ?_ (fun child => ?_) index
      · exact paid.1
      · exact indexedStepMovement_le degree budget parameterAt parameterLower rate error stage
          next entries.1 nextFibre remaining entries.2 paid.2 child

set_option cleanup.letToHave false in
/-- Any bounded consecutive span reads its actual original point programs at the common stage.

The two retained target-word indices select the displayed endpoint
observations. The spatial bound telescopes within this span, and only
its own native step count spends the selected comparison error.
-/
public theorem indexedSpanMovement_le
    (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    (rate error : Rational) (stage : Nat)
    (current : Subdivision.Endpoint)
    (entry : ComponentPoint saved payment source coordinates sheet requested current)
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current)
    (trace : ParameterBudget.Trace budget parameterAt parameterLower current fibre)
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) trace.targets)
    (paid : MovementAt degree budget parameterAt parameterLower rate error stage current entry fibre trace entries)
    (left : Fin (trace.targets.length + 1)) (count : Nat) (bound : left.val + count < trace.targets.length + 1) :
    let word := current :: trace.targets
    let point := boundaryParameterAt current entry trace.targets entries
    let right : Fin (trace.targets.length + 1) := ⟨left.val + count, bound⟩
    coordinateLength ((point left).sample stage - (point right).sample stage) ≤
      2 * (rate * ((word.get right).parameter - (word.get left).parameter) + (count : Rational) * error) := by
  intro word point right
  let observed (index : Fin (trace.targets.length + 1)) := (point index).sample stage
  let time (index : Fin (trace.targets.length + 1)) := (word.get index).parameter
  have each := indexedStepMovement_le degree budget parameterAt parameterLower rate error stage
    current entry fibre trace entries paid
  exact coordinate_span observed time rate error each left count bound

end NativeSteps.Chords
end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
