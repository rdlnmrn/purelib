module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.ParameterChord.Length
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial
import Purelib.Curves.Superelliptic.Charts.Infinity.Variation.ParameterChord.Preparation
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Length
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Margin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates

/-! # Normalized movement of a retained signed rim step -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection
  (coordinateLength coordinateLength_nonnegative normSq_le_coordinateLength_sq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame (Move)
open Purelib.RootIsolation.Power.Frame.Preparation (Budget)
open NativeStep (PaidParameterChord)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}
  {firstEndpoint lastEndpoint : Subdivision.Endpoint}
  {degree : Nat.Positive.RootDegree}
  {budget : Budget saved.framed.bank.ambient.normSqBound⁻¹ (saved.framed.bank.radius ^ 2)⁻¹ degree}
  {firstParameter lastParameter : Canonical}
  {firstLower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq firstParameter}
  {lastLower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq lastParameter}

set_option cleanup.letToHave false in
/-- Bound the actual selected native parameter samples by the held affine spatial span and the paid reading error.

The source occurrence, its two dyadic clocks and the held W programs are
those of the same original signed step. Its reciprocal floor and move
margin both come from the original enclosing square.
-/
public theorem selected_parameterLength_le
    (first : ComponentPoint saved payment source coordinates sheet requested firstEndpoint)
    (last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint)
    (firstFibre : Budget.FibreAt budget firstParameter firstLower)
    (lastFibre : Budget.FibreAt budget lastParameter lastLower)
    (move : Move firstFibre.frame lastFibre.frame) (index : Fin degree.value)
    (firstRead : firstParameter = ((saved.occurrences.get source).point firstEndpoint.parameter)⁻¹)
    (lastRead : lastParameter = ((saved.occurrences.get source).point lastEndpoint.parameter)⁻¹)
    {firstStart sourceStart continuedStart lastStart : Nat}
    (error : Rational) (nonnegative : 0 ≤ error)
    (paid : PaidParameterChord first.boundaryParameter last.boundaryParameter firstFibre lastFibre move index
      (PaidParameterChord.movementTolerance saved.framed.bank.radius error)
      firstStart sourceStart continuedStart lastStart) (stage : Nat) (covered : paid.2.CoveredAt stage) :
    let retainedOccurrence := saved.occurrences.get source
    let width := Rat.Fraction.abs (firstEndpoint.parameter - lastEndpoint.parameter)
    let distance := coordinateLength (retainedOccurrence.key.2 - retainedOccurrence.key.1) * width
    coordinateLength (first.boundaryParameter.sample stage - last.boundaryParameter.sample stage) ≤
      2 * (64 * saved.framed.bank.radius⁻¹ * distance + error) := by
  intro retainedOccurrence width distance
  let bank := saved.framed.bank
  have distanceNonnegative : 0 ≤ distance := Arithmetic.mul_nonneg_direct
    (coordinateLength_nonnegative (retainedOccurrence.key.2 - retainedOccurrence.key.1))
    (Arithmetic.abs_nonneg_direct (firstEndpoint.parameter - lastEndpoint.parameter))
  have margin := (Budget.FibreAt.inverseSeparation_margin firstFibre index).trans (bank.reciprocal_margin budget)
  have reciprocal := saved.occurrences.reciprocal_chord_sq_le source firstEndpoint.inside lastEndpoint.inside
  have normalized := (congrArg₂ (fun left right : Canonical => normSq (left - right))
    firstRead lastRead).trans_le reciprocal
  have qRead : normSq (firstParameter - lastParameter) ≤ (2 * (bank.radius ^ 2)⁻¹ * distance) ^ 2 :=
    normalized.trans_eq (congrArg (· ^ 2) (Rat.Fraction.Field.mul_assoc _ _ _))
  exact PaidParameterChord.gap_coordinateLength_le firstFibre lastFibre move index
    bank.radius distance error bank.radius_positive distanceNonnegative nonnegative margin qRead paid stage covered

set_option cleanup.letToHave false in
/-- Bound the quadrance of the original ordered q samples with a squared reading allowance.

The same paid selected chord gives one radius-normalized affine rate
for the exact signed source. The retained observation error is charged
separately at this stage, even when the two clocks coincide.
-/
public theorem selected_parameterNormSq_le
    (first : ComponentPoint saved payment source coordinates sheet requested firstEndpoint)
    (last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint)
    (firstFibre : Budget.FibreAt budget firstParameter firstLower)
    (lastFibre : Budget.FibreAt budget lastParameter lastLower)
    (move : Move firstFibre.frame lastFibre.frame) (index : Fin degree.value)
    (firstRead : firstParameter = ((saved.occurrences.get source).point firstEndpoint.parameter)⁻¹)
    (lastRead : lastParameter = ((saved.occurrences.get source).point lastEndpoint.parameter)⁻¹)
    {firstStart sourceStart continuedStart lastStart : Nat}
    (error : Rational) (nonnegative : 0 ≤ error)
    (paid : PaidParameterChord first.boundaryParameter last.boundaryParameter firstFibre lastFibre move index
      (PaidParameterChord.movementTolerance saved.framed.bank.radius error)
      firstStart sourceStart continuedStart lastStart) (stage : Nat) (covered : paid.2.CoveredAt stage) :
    let retainedOccurrence := saved.occurrences.get source
    let width := firstEndpoint.parameter - lastEndpoint.parameter
    let rate := 64 * saved.framed.bank.radius⁻¹ * coordinateLength (retainedOccurrence.key.2 - retainedOccurrence.key.1)
    normSq (first.boundaryParameter.sample stage - last.boundaryParameter.sample stage) ≤
      (8 * rate ^ 2) * width ^ 2 + 8 * error ^ 2 := by
  intro retainedOccurrence width rate
  let value := first.boundaryParameter.sample stage - last.boundaryParameter.sample stage
  let direction := coordinateLength (retainedOccurrence.key.2 - retainedOccurrence.key.1)
  let spatial := rate * Rat.Fraction.abs width
  have scale : 64 * saved.framed.bank.radius⁻¹ * (direction * Rat.Fraction.abs width) = spatial :=
    (Rat.Fraction.Field.mul_assoc _ _ _).symm
  have linear : coordinateLength value ≤ 2 * (spatial + error) :=
    (selected_parameterLength_le first last firstFibre lastFibre move index firstRead lastRead
      error nonnegative paid stage covered).trans_eq (congrArg (fun span => 2 * (span + error)) scale)
  have square := Arithmetic.pow_le_pow_direct (coordinateLength_nonnegative value) linear 2
  have split := Arithmetic.mul_le_mul_of_nonneg_left_direct (Rat.Bounds.Square.add_sq_le_two spatial error)
    (by decide : (0 : Rational) ≤ 4)
  have regroup : 4 * (2 * (spatial ^ 2 + error ^ 2)) = (8 * rate ^ 2) * width ^ 2 + 8 * error ^ 2 := by
    have spatialSquare : spatial ^ 2 = rate ^ 2 * width ^ 2 :=
      (Rat.Fraction.Field.mul_pow_direct rate (Rat.Fraction.abs width) 2).trans
        (congrArg (rate ^ 2 * ·) (Rat.Bounds.Abs.abs_sq_direct width))
    rewrite [spatialSquare]
    ring1
  exact (normSq_le_coordinateLength_sq value).trans
    ((square.trans_eq (show (2 * (spatial + error)) ^ 2 = 4 * (spatial + error) ^ 2 by ring1)).trans
      (split.trans_eq regroup))

set_option cleanup.letToHave false in
/-- Choose one floor for the original selected q samples at the requested reading error.

The preparation repays the retained native chord and its same four
observations. Its affine width and radius factor stay fixed at every
later stage.
-/
public def prepareSelectedParameterMovement
    (first : ComponentPoint saved payment source coordinates sheet requested firstEndpoint)
    (last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint)
    (firstFibre : Budget.FibreAt budget firstParameter firstLower)
    (lastFibre : Budget.FibreAt budget lastParameter lastLower)
    (move : Move firstFibre.frame lastFibre.frame) (index : Fin degree.value)
    (firstRead : firstParameter = ((saved.occurrences.get source).point firstEndpoint.parameter)⁻¹)
    (lastRead : lastParameter = ((saved.occurrences.get source).point lastEndpoint.parameter)⁻¹)
    {firstStart sourceStart continuedStart lastStart : Nat}
    {allowance : Rational}
    (chord : PaidParameterChord first.boundaryParameter last.boundaryParameter firstFibre lastFibre move index
      allowance firstStart sourceStart continuedStart lastStart)
    (error : Rational) (positive : 0 < error) :
    let retainedOccurrence := saved.occurrences.get source
    let width := firstEndpoint.parameter - lastEndpoint.parameter
    let rate := 64 * saved.framed.bank.radius⁻¹ * coordinateLength (retainedOccurrence.key.2 - retainedOccurrence.key.1)
    {floor : Nat // ∀ stage, floor ≤ stage →
      normSq (first.boundaryParameter.sample stage - last.boundaryParameter.sample stage) ≤
        (8 * rate ^ 2) * width ^ 2 + 8 * error ^ 2} :=
  let target := PaidParameterChord.movementTolerance saved.framed.bank.radius error
  let paid := chord.repay target (PaidParameterChord.movementTolerance_pos saved.framed.bank.radius positive)
  let floor := paid.2.coveredFloor
  ⟨floor, fun stage later => by
    have original := paid.2.coveredFloor_covers
    have covered : paid.2.CoveredAt stage :=
      ⟨original.1.trans later, original.2.1.trans later, original.2.2.1.trans later, original.2.2.2.trans later⟩
    exact selected_parameterNormSq_le first last firstFibre lastFibre move index firstRead lastRead
      error positive.le paid stage covered⟩

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
