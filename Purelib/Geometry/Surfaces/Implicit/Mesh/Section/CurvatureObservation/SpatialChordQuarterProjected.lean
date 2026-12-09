module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordQuarterCyclic
public import Purelib.Topology.Mesh.CoordinateTriangulation
public import Purelib.Integration.Energy.AffineTriangle
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Compare the original signed source term with its actual projected triangles -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings

namespace ChartedCorners

open GaussMap
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureObservation seed spatialDepth extraDepth quarter}
  {row column : Fin original.cells.length} {depth : Nat}
  {corners : CornerCrossings original row column depth} {axis : Fin 3}

/-- The actual projected source triangle at its original radial fan slot in the selected chart. -/
@[expose] public def projectedTriangle (source : ChartedCorners corners axis) (slot : Fin 4) : CoordinateTriangle :=
  let tag := source.projectedTag
  let first := source.ray slot
  let last := source.ray (next slot)
  ⟨⟨tag.x, tag.y⟩, ⟨first.x, first.y⟩, ⟨last.x, last.y⟩⟩

/-- The projected signed quarter term uses the actual source fan and the actual original tag. -/
public def projectedQuarterTerm (source : ChartedCorners corners axis) : Rational :=
  source.projectedArea * (source.projectedCoefficient / 2)

/-- The projected quarter term is exactly the weighted sum of all four actual original projected triangles. -/
public theorem projectedQuarterTerm_eq_sum (source : ChartedCorners corners axis) :
    source.projectedQuarterTerm = sumFin (fun slot : Fin 4 =>
      let triangle := source.projectedTriangle slot
      coordinateTriangleArea triangle.first triangle.second triangle.third * source.projectedCoefficient) := by
  let tag := source.projectedTag
  let chord (point : Point Rational) : Point Rational := ⟨point.x - tag.x, point.y - tag.y⟩
  let doubled := fun slot : Fin 4 => chordDeterminant (chord (source.ray slot)) (chord (source.ray (next slot)))
  let factor := source.projectedCoefficient
  have area : source.projectedArea = sumFin doubled := source.projectedArea_eq
  unfold projectedQuarterTerm
  rw [area]
  change sumFin doubled * (factor / 2) = _
  rw [← sumFin_mul_right]
  apply sumFin_congr
  intro slot
  change doubled slot * (factor / 2) =
    coordinateTriangleArea (source.projectedTriangle slot).first (source.projectedTriangle slot).second
      (source.projectedTriangle slot).third * factor
  dsimp only [doubled, chord, projectedTriangle, coordinateTriangleArea, chordDeterminant]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original projected fan and its scaled linearized fan bound their spatial discrepancy. -/
private def spatialEnvelopeWithJacobian (source : ChartedCorners corners axis) (jacobian : Rational) :
    Rational :=
  let linear := (frame original row column axis).determinant * (2 * original.spatialWeight row column)
  ratAbs source.projectedArea + ratAbs (jacobian * linear)

/-- Pay the original finite spatial discrepancy directly from its endpoint areas. -/
public def spatialEnvelope (source : ChartedCorners corners axis) : Rational :=
  source.spatialEnvelopeWithJacobian source.jacobian

/-- Bound the spatial discrepancy using the original Taylor estimate and the measured fan areas.

The two-step Taylor estimate compares through the original physical fan.
The direct area bound compares the same projected and linearized endpoints
after the physical fan cancels, using the exact original Jacobian.
-/
public def spatialAllowance (source : ChartedCorners corners axis) (image : ProjectiveImage original row column) :
    Rational :=
  let jacobian := source.jacobian
  min (source.allowance image + source.tangentAreaAllowance * ratAbs jacobian)
    (source.spatialEnvelopeWithJacobian jacobian)

/-- The sharper spatial allowance retains the original Taylor and tangent upper bound. -/
public theorem spatialAllowance_le_analytic (source : ChartedCorners corners axis)
    (image : ProjectiveImage original row column) :
    source.spatialAllowance image ≤ source.allowance image + source.tangentAreaAllowance * ratAbs source.jacobian :=
  Basic.min_le_left _ _

/-- The direct spatial envelope bounds the allowance on the same original source and target fans. -/
public theorem spatialAllowance_le_envelope (source : ChartedCorners corners axis)
    (image : ProjectiveImage original row column) :
    source.spatialAllowance image ≤ source.spatialEnvelope :=
  Basic.min_le_right _ _

/-- The actual original signed sample is paid by its projected source fan.

The original period calibration pays the radial term. Either the
Taylor and tangent errors or the magnitudes of the original endpoint
areas pay the spatial correction in the same retained chart.
-/
public theorem abs_term_sub_projectedQuarter_le (source : ChartedCorners corners axis)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ depth)
    (domain : Bounds) (domainPositive : 0 < domain.lower) (unit : domain.Contains 1)
    (sourceIn : let sample := (original.samples.get row).get column
      let time := sample.crossing.bracket.interval.lower
      let g := PolynomialJet.gradient original.first 2 sample.crossing.point
      domain.Contains (Transversal.gram g sample.lift.clockDirection
        (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time)).determinant)
    (targetIn : let sample := (original.samples.get row).get column
      domain.Contains (projectiveQuadrance (projectiveCoordinates
        (chartPoint axis (PolynomialJet.gradient original.first 2 sample.crossing.point))))) :
    let sample := (original.samples.get row).get column
    ratAbs (sample.term - source.projectedQuarterTerm) ≤
      original.spatialWeight row column * source.projectiveAllowance domain +
        source.spatialAllowance image * ratAbs (source.projectedCoefficient / 2) := by
  let sample := (original.samples.get row).get column
  let radial := original.spatialWeight row column
  let linear := (frame original row column axis).determinant * (2 * radial)
  let physical := source.physicalArea
  let projected := source.projectedArea
  let jacobian := source.jacobian
  let factor := source.projectedCoefficient / 2
  let error := source.allowance image
  have paid := source.abs_term_sub_radialQuarter_le image sameAxis positive domain domainPositive unit sourceIn targetIn
  have tangent := source.abs_physicalArea_sub_spatial_le early late
  have area := source.abs_projectedArea_sub_jacobian_le image sameAxis positive
    ((Nat.le_add_right _ _).trans early) ((Nat.le_add_right _ _).trans late)
  have tangentJacobian : ratAbs (jacobian * physical - jacobian * linear) ≤
      source.tangentAreaAllowance * ratAbs jacobian := by
    have product := Arithmetic.mul_le_mul_of_nonneg_left_direct tangent (Arithmetic.abs_nonneg_direct jacobian)
    rw [← Bounds.Abs.abs_mul_direct, mul_sub] at product
    exact product.trans_eq (by ring1)
  have total : ratAbs (projected - jacobian * linear) ≤ error + source.tangentAreaAllowance * ratAbs jacobian := by
    rw [show projected - jacobian * linear =
      (projected - jacobian * physical) + (jacobian * physical - jacobian * linear) by ring1]
    exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct area tangentJacobian)
  have magnitude : ratAbs (projected - jacobian * linear) ≤
      ratAbs projected + ratAbs (jacobian * linear) := by
    calc
      _ = ratAbs (projected + -(jacobian * linear)) :=
        congrArg ratAbs (by ring1)
      _ ≤ ratAbs projected + ratAbs (-(jacobian * linear)) := Bounds.Abs.abs_add_le_direct _ _
      _ = _ := by rw [Bounds.Abs.abs_neg_direct]
  have spatial : ratAbs (projected - jacobian * linear) ≤ source.spatialAllowance image :=
    Basic.le_min total magnitude
  have weighted := Arithmetic.mul_le_mul_of_nonneg_right_direct spatial (Arithmetic.abs_nonneg_direct factor)
  rw [← Bounds.Abs.abs_mul_direct, sub_mul, Bounds.Abs.abs_sub_comm_direct] at weighted
  rw [source.quarterFactor_eq_projected] at paid
  change ratAbs (sample.term - projected * factor) ≤ _
  rw [show sample.term - projected * factor =
    (sample.term - linear * (jacobian * factor)) + (jacobian * linear * factor - projected * factor) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct paid weighted)

end ChartedCorners

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings
