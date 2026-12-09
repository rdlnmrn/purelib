module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps.Chords
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Movement
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Curves.Superelliptic.Charts.Infinity.Variation.ParameterChord.Preparation
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Pay one common observation stage for all original steps of a retained point trace -/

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

open NativeStep (PaidParameterChord)
open Purelib.Data.Rat.Fraction.Order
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

namespace NativeSteps.Chords

/-- The common radius-normalized parameter length rate of this exact original affine source. -/
@[expose] public def movementRate (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) : Rational :=
  let key := (saved.occurrences.get source).key
  64 * saved.framed.bank.radius⁻¹ * coordinateLength (key.2 - key.1)

set_option cleanup.letToHave false in
/-- The original point trace pays each affine width and one chosen reading error at the common stage.

The certificate follows the actual q trace and retained point spine.
Every head uses that old occurrence's chart parameters; the tail starts
at the same saved Point. Stationary steps remain in their original place.
-/
@[expose] public def MovementAt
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
    WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) trace.targets → Prop
  | _current, _entry, _fibre, .nil _ _, _entries => True
  | current, entry, _fibre, .cons next nextFibre _ _ _ remaining, entries =>
      let width := next.parameter - current.parameter
      (coordinateLength (entry.boundaryParameter.sample stage - entries.1.boundaryParameter.sample stage) ≤
        2 * (rate * width + error)) ∧
      MovementAt degree budget parameterAt parameterLower rate error stage next entries.1 nextFibre remaining entries.2

/-- Prepare one finite observation stage for every original native endpoint comparison.

The computation follows the already retained comparison spine. Each step
repays its same pair of named programs at the requested radius-scaled
accuracy, and the maximum of those actual stages pays the whole trace.
-/
public def prepareMovement
    (anchor : ComponentPoint saved payment source coordinates sheet requested Subdivision.Endpoint.first)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameterRead : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    (allowance error : Rational) (positive : 0 < error)
    (firstStart sourceStart continuedStart lastStart : Nat) :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current) →
    (trace : ParameterBudget.Trace budget parameterAt parameterLower current fibre) →
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) trace.targets) →
    (steps : NativeSteps anchor degree degree_eq budget parameterAt parameterLower current entry fibre trace entries) →
    NativeSteps.Chords anchor degree degree_eq budget parameterAt parameterLower allowance
      firstStart sourceStart continuedStart lastStart current entry fibre trace entries steps →
    {floor : Nat // ∀ stage, floor ≤ stage →
      MovementAt degree budget parameterAt parameterLower (movementRate saved source) error stage
        current entry fibre trace entries}
  | _current, _entry, _fibre, .nil _ _, _entries, _steps, _chords => ⟨0, fun _ _ => True.intro⟩
  | current, entry, fibre, .cons next nextFibre ordered _ move remaining, entries, steps, chords =>
      let target := PaidParameterChord.movementTolerance saved.framed.bank.radius error
      let targetPositive := PaidParameterChord.movementTolerance_pos saved.framed.bank.radius positive
      let paid := chords.1.val.repay target targetPositive
      let initial := paid.2.coveredFloor
      let rest := prepareMovement anchor degree degree_eq budget parameterAt parameterRead parameterLower
        allowance error positive firstStart sourceStart continuedStart lastStart
        next entries.1 nextFibre remaining entries.2 steps.2 chords.2
      let floor := Nat.max initial rest.val
      ⟨floor, fun stage later => by
        have firstLater : initial ≤ stage := (Nat.Order.le_max_left _ _).trans later
        have restLater : rest.val ≤ stage := (Nat.Order.le_max_right _ _).trans later
        have paidAt := paid.2.coveredFloor_covers
        have covered : paid.2.CoveredAt stage := ⟨paidAt.1.trans firstLater, paidAt.2.1.trans firstLater,
          paidAt.2.2.1.trans firstLater, paidAt.2.2.2.trans firstLater⟩
        have read := selected_parameterLength_le entry entries.1 fibre nextFibre move
          (entry.nativeIndex degree ((entry.roots.degree_eq anchor.roots).trans degree_eq))
          (parameterRead current.parameter) (parameterRead next.parameter) error positive.le paid stage covered
        have width : Rat.Fraction.abs (current.parameter - next.parameter) = next.parameter - current.parameter :=
          (Rat.Bounds.Abs.abs_sub_comm_direct current.parameter next.parameter).trans
            (Rat.Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct ordered))
        let rate := movementRate saved source
        let key := (saved.occurrences.get source).key
        let length := coordinateLength (key.2 - key.1)
        let before := Rat.Fraction.abs (current.parameter - next.parameter)
        let after := next.parameter - current.parameter
        have scale : 64 * saved.framed.bank.radius⁻¹ * (length * before) = rate * after :=
          (Rat.Fraction.Field.mul_assoc _ _ _).symm.trans (congrArg (rate * ·) width)
        let charge (value : Rational) := 2 * (value + error)
        have measured := read.trans_eq (congrArg charge scale)
        change coordinateLength (entry.boundaryParameter.sample stage - entries.1.boundaryParameter.sample stage) ≤
          2 * (rate * after + error) ∧ _
        exact ⟨measured, rest.property stage restLater⟩⟩

end NativeSteps.Chords
end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
