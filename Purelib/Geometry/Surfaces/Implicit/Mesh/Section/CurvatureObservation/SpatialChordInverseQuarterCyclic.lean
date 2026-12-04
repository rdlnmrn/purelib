module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordQuarterCyclic
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordInverseQuarter
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Actual original signed section terms against the inverse fan in any cyclic chart -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings

open GaussMap
open GaussMap.Census (Named)
open CrossingSample (reweightTangentRate)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_sub)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureObservation seed spatialDepth extraDepth quarter}
  {row column : Fin original.cells.length} {depth : Nat}
  {corners : CornerCrossings original row column depth} {axis : Fin 3}

namespace ChartedInverse

variable {base : Point Rational} {system : NormalEquations (chartEquation axis equation) base}
  {census : Named system (chartPartition axis input.partition).partition}
  {continued : Named.Continuation census} {name : NamedPreimage system (chartLeaf seed axis)}
  {same : census.leaf (chartLeafIndex seed axis) = .inr name} {request : Rational}
  {source : ChartedCorners corners axis}

/-- Read the actual charted inverse fan in the unchanged original signed quarter units. -/
public def quarterTerm (saved : ChartedInverse source continued same request) : Rational :=
  saved.physicalArea * source.quarterFactor

/-- The original signed source term is paid by the actual inverse fan in any selected cyclic normal chart.

The period payment uses the actual source Gram determinant, preserved
by rotation of the original sample's gradient, Hessian and frame. The
physical area discrepancy uses the original two tangent-axis bounds
and the exact retained nonlinear inverse position bounds.
-/
public theorem abs_term_sub_quarterTerm_le (saved : ChartedInverse source continued same request)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ depth)
    (paid : 0 < request) (domain : Bounds) (domainPositive : 0 < domain.lower) (unit : domain.Contains 1)
    (sourceIn : let sample := (original.samples.get row).get column
      let time := sample.crossing.bracket.interval.lower
      let g := PolynomialJet.gradient original.first 2 sample.crossing.point
      domain.Contains (Transversal.gram g sample.lift.clockDirection
        (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time)).determinant)
    (targetIn : let sample := (original.samples.get row).get column
      domain.Contains (projectiveQuadrance (projectiveCoordinates
        (chartPoint axis (PolynomialJet.gradient original.first 2 sample.crossing.point))))) :
    let sample := (original.samples.get row).get column
    ratAbs (sample.term - saved.quarterTerm) ≤
      original.spatialWeight row column * source.projectiveAllowance domain +
        (saved.areaAllowance + source.tangentAreaAllowance) * ratAbs source.quarterFactor := by
  let sample := (original.samples.get row).get column
  let radial := original.spatialWeight row column
  let scale := (ChartedCorners.frame original row column axis).determinant
  let factor := source.quarterFactor
  have radialPaid := source.abs_term_sub_radialQuarter_le image sameAxis positive
    domain domainPositive unit sourceIn targetIn
  have paired := saved.abs_physicalArea_sub_le image sameAxis positive ((Nat.le_add_right _ _).trans late) paid
  have tangent := source.abs_physicalArea_sub_spatial_le early late
  have total : ratAbs (saved.physicalArea - scale * (2 * radial)) ≤
      saved.areaAllowance + source.tangentAreaAllowance := by
    rw [show saved.physicalArea - scale * (2 * radial) =
      (saved.physicalArea - source.physicalArea) + (source.physicalArea - scale * (2 * radial)) by ring1]
    exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct paired tangent)
  have weighted := Arithmetic.mul_le_mul_of_nonneg_right_direct total (Arithmetic.abs_nonneg_direct factor)
  rw [← Bounds.Abs.abs_mul_direct, sub_mul, Bounds.Abs.abs_sub_comm_direct] at weighted
  change ratAbs (sample.term - saved.physicalArea * factor) ≤ _
  rw [show sample.term - saved.physicalArea * factor =
      (sample.term - (scale * (2 * radial)) * factor) +
        ((scale * (2 * radial)) * factor - saved.physicalArea * factor) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct radialPaid weighted)

end ChartedInverse
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings
