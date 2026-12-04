module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Retag
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Transversal
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Differential
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.GaussMap
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Frame
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Signed graph pullbacks at the retained native radial tags -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.Sample

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights}
  {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
  {jet : PolynomialJet first} {quarter : QuarterPeriod.Quadrature} {extraDepth : Nat} {scale chord : Cell}
  {graphBox : Box} {normal : Fin 3} {graphRanges : DerivativeRanges equation graphBox}

/-- The signed Jacobian from the retained native triangle frame to the chosen graph coordinates. -/
public def graphJacobian (sample : Sample seed jet quarter extraDepth scale chord) (normal : Fin 3) : Rational :=
  let time := sample.crossing.bracket.interval.lower
  Graph.projectedFrameJacobian (PolynomialJet.gradient first 2 sample.crossing.point)
    sample.lift.clockDirection (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time) normal

/-- The signed Jacobian reads the actual graph minor of the original corrected tangent pair.

The orientation factor uses the original frame determinant and the
positive native clock derivative at this same retained crossing.
-/
public theorem graphJacobian_eq (sample : Sample seed jet quarter extraDepth scale chord) (normal : Fin 3) :
    let time := sample.crossing.bracket.interval.lower
    let g := PolynomialJet.gradient first 2 sample.crossing.point
    let v := sample.lift.clockDirection
    let a := sample.lift.chartTangent 0 time
    let b := sample.lift.chartTangent 1 time
    let ratio := Vector3.determinant a b v / g.dot v
    sample.graphJacobian normal = (Fraction.abs ratio / ratio) *
      spatialCoordinate ((Transversal.tangent g v a).cross (Transversal.tangent g v b)) normal := by
  have enough := Nat.le_add_right sample.lift.interiorDepth extraDepth
  have interior := sample.crossing.clock_interior enough
  exact Graph.projectedFrameJacobian_eq _ _ _ _ _ sample.gradient_clock_pos.ne'
    (sample.lift.chartFrame_ne_zero _ interior.1 interior.2)

/-- The original radial rectangle weight times the signed graph Jacobian and original graph density. -/
public def graphTerm (sample : Sample seed jet quarter extraDepth scale chord)
    (patch : Graph.Patch equation graphBox normal) (graphJet : PolynomialJet graphRanges) : Rational :=
  scale.signedLength * chord.signedLength * sample.parameter.x *
    (sample.graphJacobian normal * patch.orientedFullTurnAt graphJet quarter sample.crossing.point)

/-- Compare the cached native contribution with the graph density pulled back at that exact crossing.

The allowance adds the original frame's finite calibration bound and
the graph frame's evaluated period defect. Both use the very same
quarter grid and original ambient jet evaluations. The radial
rectangle weight is the one used in the cached native contribution.
-/
public def graphAllowance (sample : Sample seed jet quarter extraDepth scale chord)
    (patch : Graph.Patch equation graphBox normal) (graphJet : PolynomialJet graphRanges)
    (inside : graphBox.Contains sample.crossing.point) :
    {fee : Rational // Fraction.abs (sample.term / quarter.fullTurnDenominator -
      sample.graphTerm patch graphJet) ≤ fee} := by
  let point := sample.crossing.point
  let time := sample.crossing.bracket.interval.lower
  let g := PolynomialJet.gradient first 2 point
  let h := jet.hessian 2 point
  let v := sample.lift.clockDirection
  let a := sample.lift.chartTangent 0 time
  let b := sample.lift.chartTangent 1 time
  let area := Transversal.frameAreaScale g v a b
  let jacobian := sample.graphJacobian normal
  let common := area * Transversal.normalQuarter quarter g h
  let denominator := quarter.fullTurnDenominator
  let weight := scale.signedLength * chord.signedLength * sample.parameter.x
  let fee := Transversal.normalQuarterAllowance quarter g v a b h
  let graphDefect := patch.orientedFullTurnDefectAt graphJet point inside quarter
  refine ⟨Fraction.abs weight * (fee / denominator + Fraction.abs jacobian * Fraction.abs graphDefect.val), ?_⟩
  have enough := Nat.le_add_right sample.lift.interiorDepth extraDepth
  have interior := sample.crossing.clock_interior enough
  have frame := sample.lift.chartFrame_ne_zero time interior.1 interior.2
  have nativeBound : Fraction.abs (sample.quarterRead - common) ≤ fee := by
    have same := Cell.taggedReading_congr quarter.cells (first := sample.period)
      (last := Transversal.periodDensity g v a b h) (fun cell _ => sample.period_eq cell.start)
    rw [sample.quarterRead_eq, same]
    exact Transversal.frameQuarter_sub_normalQuarter_le quarter g v a b h sample.gradient_clock_pos.ne' frame
  have gradRead : spatialCoordinate g normal = (equation.coordinateDerivative normal).eval point := by
    unfold g
    exact Graph.Patch.gradient_coordinate first point normal
  have pivot : spatialCoordinate g normal ≠ 0 := by
    rw [gradRead]
    exact patch.orientation.ne_zero ((patch.tests.secants normal).derivative_contains inside)
  have sameGradient : PolynomialJet.gradient graphRanges 2 point = g := by
    unfold g
    rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  have sameHessian : graphJet.hessian 2 point = h := by
    unfold h
    rw [PolynomialJet.hessian_original, PolynomialJet.hessian_original]
  let graphCommon := Graph.Patch.orientedQuarterAt graphJet normal point quarter
  let graphValue := patch.orientedFullTurnAt graphJet quarter point
  have pullback : jacobian * graphCommon = common := by
    unfold jacobian graphJacobian graphCommon
    rw [Graph.Patch.orientedQuarterAt_eq, sameGradient, sameHessian]
    exact Graph.projectedFrameJacobian_quarter_eq quarter g v a b h normal pivot
  have defect : graphValue - graphCommon / denominator = graphDefect.val := by
    unfold graphValue
    rw [patch.orientedFullTurnAt_eq graphJet quarter inside]
    exact graphDefect.property
  have positive : 0 < denominator :=
    (show (0 : Rational) < 4 by decide +kernel).trans_le quarter.four_le_fullTurnDenominator
  rw [sample.term_factor]
  change Fraction.abs (weight * sample.quarterRead / denominator - weight * (jacobian * graphValue)) ≤ _
  have difference : weight * sample.quarterRead / denominator - weight * (jacobian * graphValue) =
      weight * ((sample.quarterRead - common) / denominator + -(jacobian * graphDefect.val)) := by
    rw [← pullback, ← defect]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [difference, abs_mul_direct]
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (Arithmetic.abs_nonneg_direct _)
  refine (abs_add_le_direct _ _).trans ?_
  rw [abs_neg_direct, abs_mul_direct, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct,
    abs_of_nonnegative (Field.inv_pos_direct positive).le, Fraction.Field.div_eq_mul_inv_direct fee]
  exact Arithmetic.add_le_add_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct nativeBound (Field.inv_pos_direct positive).le) _

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.Sample
