module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Parameters.Bounds
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Parameters
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Separation
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Localization

/-!
# Payments for a selected retained parameter root

The selected original localization retains its named comparison and pays
the sample floor or box inclusion at the supplied independent starts.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power (Frame)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section ParameterFrameHeaders

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

namespace ComponentPoint.CacheHeader

/-- The positive clipped reciprocal quadrance of the original header point. -/
def parameterFloor (header : CacheHeader saved payment source requested endpoint) : Rational :=
  min 1 (normSq header.point.val⁻¹ / 4)

/-- The original exterior point supplies a positive clipped parameter floor. -/
theorem parameterFloor_positive (header : CacheHeader saved payment source requested endpoint) :
    0 < header.parameterFloor := by
  have nonzero : header.point.val ≠ 0 := (payment.reciprocal_bound header.point.property.2).1
  have inversePositive : 0 < normSq header.point.val⁻¹ :=
    Gaussian.Norm.Basic.normSq_pos (Gaussian.Field.inv_ne_zero_direct nonzero)
  exact Fraction.Order.Basic.lt_min (by decide)
    (Fraction.Order.Field.div_pos_direct inversePositive (by decide))

/-- The selected program's paid comparison and the resulting sample floor.

The selected localization entry determines the original bank stream. The
comparison is paid from the retained named equivalence at both supplied
starts, and the floor applies to each later sample of the selected program.
-/
@[expose] def Selection.PaidSampleFloor
    (header : CacheHeader saved payment source requested endpoint)
    (program : GeometricApproximation) (selection : header.Selection program)
    (programStart rootStart : Nat) :=
  let roots := selection.roots.val
  let index := Power.Localization.ownerIndex selection.selected
  let reference := roots.parameter index
  let equivalent := GeometricApproximation.equivalent_of_named program reference selection.equivalent
  let target := header.parameterFloor / 4
  let positive := Fraction.Order.Field.div_pos_direct header.parameterFloor_positive (by decide)
  {paid : Comparison program.toApproximation reference.toApproximation programStart rootStart target //
    paid = equivalent.compare programStart rootStart target positive ∧
      ∀ stage, paid.leftIndex ≤ stage → header.parameterFloor / 4 ≤ normSq (program.sample stage)}

/-- Pay a sample floor through a comparison to an original bounded reference stream.

The reference supplies its positive floor at every observation stage.
The original requested starts determine the paid comparison and its
left index gives the floor on later samples of the supplied program.
-/
private def Selection.paySampleFloor
    (program reference : GeometricApproximation)
    (equivalent : Equivalence.Equivalent program.toApproximation reference.toApproximation)
    (floor : Rational) (floorPositive : 0 < floor)
    (referenceLower : ∀ stage, floor ≤ normSq (reference.sample stage))
    (programStart rootStart : Nat) :
    let target := floor / 4
    let positive := Fraction.Order.Field.div_pos_direct floorPositive (by decide)
    {paid : Comparison program.toApproximation reference.toApproximation programStart rootStart target //
      paid = equivalent.compare programStart rootStart target positive ∧
        ∀ stage, paid.leftIndex ≤ stage → floor / 4 ≤ normSq (program.sample stage)} := by
  let target := floor / 4
  have positive : 0 < target := Fraction.Order.Field.div_pos_direct floorPositive (by decide)
  let comparison := equivalent.compare programStart rootStart target positive
  refine ⟨comparison, rfl, ?_⟩
  intro stage later
  have retainedLower : floor ≤ normSq (reference.sample comparison.rightIndex) :=
    referenceLower comparison.rightIndex
  have quarterLower : floor / 4 ≤ normSq (reference.sample comparison.rightIndex) / 4 :=
    Fraction.Order.Field.divide_mono retainedLower (by decide)
  have close := comparison.close later (Nat.le_refl comparison.rightIndex)
  change normSq (program.sample stage - reference.sample comparison.rightIndex) < floor / 4 at close
  have reversed : normSq (reference.sample comparison.rightIndex - program.sample stage) ≤
      floor / 4 :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le close.le
  have closeQuarter : normSq (reference.sample comparison.rightIndex - program.sample stage) ≤
      normSq (reference.sample comparison.rightIndex) / 4 := reversed.trans quarterLower
  exact quarterLower.trans
    (Gaussian.Norm.Bounds.quarter_normSq_le_of_close (reference.sample comparison.rightIndex)
      (program.sample stage) closeQuarter)

/-- Prepare the selected program's finite comparison and its paid tail floor.

The original header, selected root bank and localization are supplied as
values. The floor comes from their actual exterior affine point, and the
comparison retains the selected named equivalence at the independent starts.
-/
def Selection.prepareSampleFloor
    (header : CacheHeader saved payment source requested endpoint)
    (program : GeometricApproximation) (selection : header.Selection program)
    (programStart rootStart : Nat) : Selection.PaidSampleFloor header program selection programStart rootStart := by
  let roots := selection.roots.val
  let index := Power.Localization.ownerIndex selection.selected
  let reference := roots.parameter index
  let equivalent := GeometricApproximation.equivalent_of_named program reference selection.equivalent
  exact paySampleFloor program reference equivalent header.parameterFloor header.parameterFloor_positive
    (roots.sample_lower index) programStart rootStart

/-- The same selected reference stream pays the header's original parameter floor at every stage. -/
theorem Selection.reference_sample_lower
    (header : CacheHeader saved payment source requested endpoint)
    (program : GeometricApproximation) (selection : header.Selection program) (stage : Nat) :
    let roots := selection.roots.val
    let index := Power.Localization.ownerIndex selection.selected
    header.parameterFloor ≤ normSq ((roots.parameter index).sample stage) :=
  selection.roots.val.sample_lower (Power.Localization.ownerIndex selection.selected) stage

end ComponentPoint.CacheHeader

end ParameterFrameHeaders

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
