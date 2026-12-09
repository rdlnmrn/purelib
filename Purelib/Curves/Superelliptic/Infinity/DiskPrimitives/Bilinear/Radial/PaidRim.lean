module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Bilinear.Radial.Request
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Ceiling
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Bilinear.Radial.Correction
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Bilinear.Radial
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Quadrance
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Bound the original installed paired wedge with one radial depth and its own rim movement -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace DiskRimPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Geometry.Rational
open Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary (verticalBoundary)
open Purelib.Integration.Path.Dyadic
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Clearance.Box.Boundary.Basic.BoundaryClearance (normSq_add_lt_of_quarters)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint edgeArea triangleWedgeArea triangleWedgeSum)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
  {disk : Disk component word} {chart : Fin prepared.components.components.length}
  {firstCoefficients lastCoefficients : GaussianVector curve.differentialDimension}
  {firstRows : curve.RowPolynomials firstCoefficients} {lastRows : curve.RowPolynomials lastCoefficients}
  {firstStart lastStart : Nat}
  {firstRetained : ReciprocalPreparation charts firstRows firstStart}
  {lastRetained : ReciprocalPreparation charts lastRows lastStart}
  {firstRim : Fin word.length → ChartParameter firstRetained chart}
  {lastRim : Fin word.length → ChartParameter lastRetained chart}
  {observationStage firstModelStage lastModelStage : Nat}

/-- A squared correction with nonnegative native scale below the unit and reserve caps fits the reserve. -/
private theorem square_lt_of_capped_payment {scale reserve : Rational}
    (nonnegative : 0 ≤ scale) (paid : scale < min 1 reserve) : scale ^ 2 < reserve := by
  have unit := (paid.trans_le (Basic.min_le_left _ _)).le
  have square : scale ^ 2 ≤ scale :=
    (pow_two scale).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct unit nonnegative).trans_eq
        (Rat.Fraction.Field.mul_one_direct scale))
  exact square.trans_lt (paid.trans_le (Basic.min_le_right _ _))

set_option cleanup.letToHave false in
/-- The whole original oriented wedge fits the requested target on the retained sampled rim.

The same observed starts feed both original primitive models. Their
chosen radial mesh pays the refined wedge. The ordered native chord
maximum and the original rim length pay the coarse-to-refined change.
-/
public theorem pairedAreaSum_lt_at_paid_rim
    (left : firstRetained.DiskRimPreparation chart disk firstRim observationStage firstModelStage)
    (right : lastRetained.DiskRimPreparation chart disk lastRim observationStage lastModelStage)
    (samePrograms : ∀ position, (lastRim position).val = (firstRim position).val)
    (positive : 0 < word.length) {floor : Nat} {target maximum : Rational}
    (depthPaid : RefinedPairedAreaSelection left right floor (target / 4))
    (maximumNonnegative : 0 ≤ maximum)
    (chords : ∀ position : Fin word.length,
      coordinateLength ((firstRim position).val.sample observationStage -
        (firstRim (cyclicSuccessor positive position)).val.sample observationStage) ≤ maximum)
    (lengthPaid : left.rimLength ≤ (sheets : Rational) * 1024 + 1)
    (maximumPaid :
      2 * max (firstRetained.stagePrimitiveCeiling firstModelStage)
          (lastRetained.stagePrimitiveCeiling lastModelStage) *
        maximum * ((sheets : Rational) * 1024 + 1) < min 1 (target / 4)) :
    let area (face : Fin disk.1.length) :=
      let pair (corner : Fin 3) : PrimitivePoint := ⟨left.2.2.2.val face corner, right.2.2.2.val face corner⟩
      triangleWedgeArea (pair 0) (pair 1) (pair 2)
    normSq (sumFin area) < target := by
  intro area
  let depth := depthPaid.stage
  let parameters := RadialTriangles.Parameters.build depth
  let mesh := parameters.mesh.mesh
  let vertex (position : Fin word.length) := (left.2.1.val (Fin.cast disk.word_length.symm position)).val
  let apex := charts.site.val.center
  let first := left.2.2.1.1.val.primitive.value
  let last := right.2.2.1.1.val.primitive.value
  let value (point : Canonical) : PrimitivePoint :=
    ⟨first.eval point - first.eval apex, last.eval point - last.eval apex⟩
  let sector (position : Fin word.length) (clock : Canonical) :=
    value (Affine.Triangle.point apex (vertex (cyclicSuccessor positive position))
      (vertex position) clock.re clock.im)
  let fine := sumFin fun position =>
    triangleWedgeSum (fun index => sector position (mesh.coordinate index)) mesh.triangulation.faces
  let correction := sumFin fun position =>
    edgeArea (value (vertex (cyclicSuccessor positive position))) (value (vertex position)) -
      verticalBoundary (sector position) depth 0 1 1
  let quadrance (position : Fin word.length) := normSq (vertex position - vertex (cyclicSuccessor positive position))
  let localSlope := max left.primitiveLipschitzBound right.primitiveLipschitzBound
  let ceiling := max (firstRetained.stagePrimitiveCeiling firstModelStage)
    (lastRetained.stagePrimitiveCeiling lastModelStage)
  let lengthCap := (sheets : Rational) * 1024 + 1
  let amount := 2 * ceiling * maximum * lengthCap
  have localSlopeNonnegative : 0 ≤ localSlope :=
    left.primitiveLipschitzBound_pos.le.trans (Basic.le_max_left _ _)
  have slopePaid : localSlope ≤ ceiling := Basic.max_le
    (left.primitiveLipschitzBound_le_stageCeiling.trans (Basic.le_max_left _ _))
    (right.primitiveLipschitzBound_le_stageCeiling.trans (Basic.le_max_right _ _))
  have quadranceNonnegative : 0 ≤ sumFin quadrance := weight_sum_nonnegative quadrance (fun _ => normSq_nonneg _)
  have totalPaid : sumFin quadrance ≤ maximum * lengthCap :=
    (left.rimQuadrance_eq_saved positive).symm.trans_le
      ((left.rimQuadrance_le_mul_rimLength chords).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct lengthPaid maximumNonnegative))
  have lengthNonnegative := left.rimLength_nonnegative.trans lengthPaid
  have amountNonnegative : 0 ≤ amount := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide) (localSlopeNonnegative.trans slopePaid))
      maximumNonnegative) lengthNonnegative
  have exactCorrection : normSq correction ≤ (4 * localSlope ^ 2) * (sumFin quadrance) ^ 2 :=
    left.pairedRimCorrectionSum_le right samePrograms depth positive
  have scaled : 2 * localSlope * sumFin quadrance ≤ amount :=
    (Arithmetic.mul_le_mul_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct slopePaid (by decide : (0 : Rational) ≤ 2))
      totalPaid quadranceNonnegative
      (Arithmetic.mul_nonneg_direct (by decide) (localSlopeNonnegative.trans slopePaid))).trans_eq (by
        dsimp only [amount]
        ring1)
  have square : normSq correction ≤ amount ^ 2 := exactCorrection.trans
    ((show (4 * localSlope ^ 2) * (sumFin quadrance) ^ 2 = (2 * localSlope * sumFin quadrance) ^ 2 by
      ring1).trans_le (Arithmetic.pow_le_pow_direct
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.mul_nonneg_direct (by decide) localSlopeNonnegative) quadranceNonnegative)
        scaled 2))
  have correctionPaid : normSq correction < target / 4 :=
    square.trans_lt (square_lt_of_capped_payment amountNonnegative maximumPaid)
  have refinedPaid : normSq fine < target / 4 :=
    left.refinedPairedArea_lt_at_selection right samePrograms positive depthPaid
  have transfer : sumFin area = fine + correction :=
    left.pairedAreaSum_eq_radial_with_rim_correction right samePrograms parameters positive
  exact (congrArg normSq transfer).trans_lt (normSq_add_lt_of_quarters refinedPaid correctionPaid.le)

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
