module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordInverse
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordTangent
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.GaussMapProjective
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Frame
import Purelib.Tactic.Ring

/-! # Original signed section curvature and the inverse fan at its exact projected rays -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings

open GaussMap (NormalEquations NamedPreimage projectionScale projectiveCoordinates projectiveGraphJacobian
  projectiveAreaSlice outwardProjectiveJacobian projectiveJacobian_eq_projectionScale outwardProjectiveJacobian_eq)
open GaussMap.Census (Named)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
variable {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureObservation seed spatialDepth extraDepth quarter} {row column : Fin original.cells.length}
variable {depth : Nat} {ray : Point Rational} {system : NormalEquations equation ray}
variable {census : Named system input.partition} {continued : Named.Continuation census}
variable {name : NamedPreimage system (input.partition.leaves.get (divNat seed.cell))}
variable {same : census.leaf (divNat seed.cell) = .inr name} {request : Rational}
variable {corners : CornerCrossings original row column depth}

namespace InverseCorners

/-- The factor of the signed doubled physical inverse area at the original retained section sample.

The actual original graph Jacobian, hemisphere sign and retained
projective quarter values use the same original spatial tag. Division by
two converts the signed doubled chord area to area.
-/
public def quarterFactor (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) : Rational :=
  let sample := (original.samples.get row).get column
  let gradient := PolynomialJet.gradient original.first 2 sample.crossing.point
  let hemisphere : Rational := if 0 < gradient.s then 1 else -1
  let jacobian := projectiveGraphJacobian gradient (original.jet.hessian 2 sample.crossing.point)
  let area := Cell.taggedReading quarter.cells (projectiveAreaSlice (projectiveCoordinates gradient))
  (hemisphere * jacobian * area) / 2

/-- The original physical inverse fan at the matching projected corner rays, in the original auxiliary quarter units. -/
public def quarterTerm (saved : InverseCorners corners continued same request) : Rational :=
  saved.physicalArea * quarterFactor original row column

/-- The inverse fan pays the actual original finite signed section term.

The same original period interval pays the conversion to projective
area. The original chord-tangent and original inverse-position errors
then pay the signed physical area discrepancy at the same source rays.
-/
public theorem abs_term_sub_quarterTerm_le (saved : InverseCorners corners continued same request)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = 2)
    (positive : 0 < image.pivotFloor)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ depth)
    (paid : 0 < request) (domain : Bounds) (domainPositive : 0 < domain.lower) (unit : domain.Contains 1)
    (sourceIn : let sample := (original.samples.get row).get column
      let time := sample.crossing.bracket.interval.lower
      let g := PolynomialJet.gradient original.first 2 sample.crossing.point
      domain.Contains (Transversal.gram g sample.lift.clockDirection
        (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time)).determinant)
    (targetIn : let sample := (original.samples.get row).get column
      domain.Contains (GaussMap.projectiveQuadrance
        (projectiveCoordinates (PolynomialJet.gradient original.first 2 sample.crossing.point)))) :
    let sample := (original.samples.get row).get column
    ratAbs (sample.term - saved.quarterTerm) ≤
      original.spatialWeight row column * sample.projectiveAllowance domain +
        (saved.areaAllowance + corners.tangentAreaAllowance) * ratAbs (quarterFactor original row column) := by
  let sample := (original.samples.get row).get column
  let time := sample.crossing.bracket.interval.lower
  let g := PolynomialJet.gradient original.first 2 sample.crossing.point
  let h := original.jet.hessian 2 sample.crossing.point
  let clock := sample.lift.clockDirection
  let a := sample.lift.chartTangent 0 time
  let b := sample.lift.chartTangent 1 time
  let radial := original.spatialWeight row column
  let scale := projectionScale g clock a b
  let density := Cell.taggedReading quarter.cells (projectiveAreaSlice (projectiveCoordinates g))
  let jacobian := projectiveGraphJacobian g h
  let hemisphere : Rational := if 0 < g.s then 1 else -1
  let factor := quarterFactor original row column
  have regular : g.s ≠ 0 := by
    have nonzero := image.anchorPivot_ne_zero positive
    rw [sameAxis, image.anchor_eq] at nonzero
    exact nonzero
  have signed : outwardProjectiveJacobian g clock a b h = hemisphere * (scale * jacobian) := by
    have interior := sample.crossing.clock_interior (Nat.le_add_right sample.lift.interiorDepth extraDepth)
    rw [outwardProjectiveJacobian_eq g clock a b h regular sample.gradient_clock_pos
      (sample.lift.chartFrame_pos time interior.1 interior.2), projectiveJacobian_eq_projectionScale _ _ _ _ _
        regular sample.gradient_clock_pos.ne']
    by_cases upper : 0 < g.s
    · rw [ite_eq_left upper]
      dsimp only [hemisphere]
      rw [ite_eq_left upper, one_mul]
    · rw [ite_eq_right upper]
      dsimp only [hemisphere]
      rw [ite_eq_right upper]
      ring1
  have projectiveTerm : radial * sample.projectiveQuarter = (scale * (2 * radial)) * factor := by
    rw [sample.projectiveQuarter_factor]
    change radial * (outwardProjectiveJacobian g clock a b h * density) = _
    rw [signed]
    have cancelled : ((hemisphere * jacobian * density) / 2) * 2 = hemisphere * jacobian * density :=
      Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
    calc
      _ = radial * scale * (hemisphere * jacobian * density) := by ring1
      _ = radial * scale * (factor * 2) := by
        change _ = radial * scale * (((hemisphere * jacobian * density) / 2) * 2)
        rw [cancelled]
      _ = _ := by ring1
  have quarterPaid := sample.quarterRead_sub_projective_le domain domainPositive unit regular sourceIn targetIn
  have radialPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct quarterPaid (original.spatialWeight_nonneg row column)
  rw [← Bounds.Abs.abs_of_nonnegative (original.spatialWeight_nonneg row column),
    ← Bounds.Abs.abs_mul_direct, mul_sub, ← original.term_eq_spatialWeight, projectiveTerm] at radialPaid
  rw [Bounds.Abs.abs_of_nonnegative (original.spatialWeight_nonneg row column)] at radialPaid
  have paired := saved.abs_physicalArea_sub_le image sameAxis positive ((Nat.le_add_right _ _).trans late) paid
  have tangent := corners.abs_physicalArea_sub_spatial_le early late
  have total : ratAbs (saved.physicalArea - scale * (2 * radial)) ≤
      saved.areaAllowance + corners.tangentAreaAllowance := by
    rw [show saved.physicalArea - scale * (2 * radial) =
      (saved.physicalArea - corners.physicalArea) + (corners.physicalArea - scale * (2 * radial)) by ring1]
    exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct paired tangent)
  have weighted := Arithmetic.mul_le_mul_of_nonneg_right_direct total (Arithmetic.abs_nonneg_direct factor)
  rw [← Bounds.Abs.abs_mul_direct, sub_mul, Bounds.Abs.abs_sub_comm_direct] at weighted
  change ratAbs (sample.term - saved.physicalArea * factor) ≤ _
  rw [show sample.term - saved.physicalArea * factor =
      (sample.term - (scale * (2 * radial)) * factor) +
        ((scale * (2 * radial)) * factor - saved.physicalArea * factor) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct radialPaid weighted)

end InverseCorners
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings
