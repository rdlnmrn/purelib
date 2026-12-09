module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Differential
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Retag
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Chord
public import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch
public import Purelib.Integration.Energy.AffineTriangle
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Signed chord areas of an overlap between implicit graph charts -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_of_nonnegative abs_sub_comm_direct abs_mul_direct abs_add_le_direct)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open GaussMap
  (chordDeterminant chordDeterminantAllowance abs_chordDeterminant_sub_le chordDeterminant_hessianPrediction)

variable {equation : Sparse Rational 3} {sourceBox targetBox : Box} {source target : Fin 3}

/-- The finite ambient chord read in the two transverse coordinates of an original chart. -/
@[expose] public def projectedChord (patch : Patch equation sourceBox source)
    (first last : Fin 3 → Rational) : Point Rational :=
  ⟨(patch.project last).x - (patch.project first).x, (patch.project last).y - (patch.project first).y⟩

/-- The original graph height error affects only the target slots that read the source's normal. -/
private def projectedHeightAllowance (source target : Fin 3) (error : Rational) : Point Rational :=
  ⟨if (graphAxes target).t = source then error else 0, if (graphAxes target).r = source then error else 0⟩

/-- The two original signed planar areas use the same three original ambient points. -/
public def projectedTriangle (patch : Patch equation sourceBox source)
    (anchor first last : Fin 3 → Rational) : CoordinateTriangle :=
  let point := fun ambient => let tag := patch.project ambient; (⟨tag.x, tag.y⟩ : Canonical)
  ⟨point anchor, point first, point last⟩

/-- All three projected triangle vertices are the original chart's exact coordinate projections. -/
public theorem projectedTriangle_eq (patch : Patch equation sourceBox source)
    (anchor first last : Fin 3 → Rational) :
    patch.projectedTriangle anchor first last =
      ⟨⟨(patch.project anchor).x, (patch.project anchor).y⟩,
        ⟨(patch.project first).x, (patch.project first).y⟩, ⟨(patch.project last).x, (patch.project last).y⟩⟩ := (rfl)

/-- The original signed projected triangle area is half the corresponding finite chord determinant. -/
public theorem projectedTriangle_area (patch : Patch equation sourceBox source)
    (anchor first last : Fin 3 → Rational) :
    let triangle := patch.projectedTriangle anchor first last
    coordinateTriangleArea triangle.first triangle.second triangle.third =
      chordDeterminant (patch.projectedChord anchor first) (patch.projectedChord anchor last) / 2 := by
  dsimp only [projectedTriangle, coordinateTriangleArea, projectedChord, chordDeterminant]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Pay the finite signed area discrepancy of the same three points in the two original chart planes.

The tangent matrix acts at the original anchor. The two scalar height
remainders use the original source graph; its transverse coordinates
have zero remainder. The returned allowance retains this sparsity in the
target chart's own cyclic order.
-/
public def transitionChordAllowance (first : Patch equation sourceBox source)
    (last : Patch equation targetBox target) (ranges : DerivativeRanges equation sourceBox)
    (anchor left right : Fin 3 → Rational) (leftError rightError : Rational) : Rational :=
  let J := transitionAt ranges source target anchor
  let u := first.projectedChord anchor left
  let v := first.projectedChord anchor right
  chordDeterminantAllowance (last.projectedChord anchor left) (last.projectedChord anchor right)
    (hessianPrediction J u.x u.y) (hessianPrediction J v.x v.y)
    (projectedHeightAllowance source target leftError) (projectedHeightAllowance source target rightError) / 2

/-- The original projected chord area differs from the signed differential prediction by the two height budgets. -/
public theorem abs_projectedTriangle_area_sub_le (first : Patch equation sourceBox source)
    (last : Patch equation targetBox target) (ranges : DerivativeRanges equation sourceBox)
    (anchor left right : Fin 3 → Rational) {leftError rightError : Rational}
    (leftPaid : Fraction.abs (sampleError ranges source anchor left) ≤ leftError)
    (rightPaid : Fraction.abs (sampleError ranges source anchor right) ≤ rightError) :
    let sourceTriangle := first.projectedTriangle anchor left right
    let targetTriangle := last.projectedTriangle anchor left right
    let J := transitionAt ranges source target anchor
    Fraction.abs (coordinateTriangleArea targetTriangle.first targetTriangle.second targetTriangle.third -
      J.determinant * coordinateTriangleArea sourceTriangle.first sourceTriangle.second sourceTriangle.third) ≤
      first.transitionChordAllowance last ranges anchor left right leftError rightError := by
  let J := transitionAt ranges source target anchor
  have chordPaid (tip : Fin 3 → Rational) {error : Rational}
      (paid : Fraction.abs (sampleError ranges source anchor tip) ≤ error) :
      let u := first.projectedChord anchor tip
      let v := last.projectedChord anchor tip
      let predicted := hessianPrediction J u.x u.y
      let budget := projectedHeightAllowance source target error
      (Fraction.abs (v.x - predicted.x) ≤ budget.x) ∧ (Fraction.abs (v.y - predicted.y) ≤ budget.y) := by
    dsimp only [projectedChord, project, hessianPrediction, projectedHeightAllowance]
    have read := transitionAt_chord ranges source target anchor tip
    constructor
    · rw [read.1]
      by_cases same : (graphAxes target).t = source
      · rw [ite_eq_left same, ite_eq_left same]
        exact paid
      · rw [ite_eq_right same, ite_eq_right same, abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)]
    · rw [read.2]
      by_cases same : (graphAxes target).r = source
      · rw [ite_eq_left same, ite_eq_left same]
        exact paid
      · rw [ite_eq_right same, ite_eq_right same, abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)]
  have lhs := chordPaid left leftPaid
  have rhs := chordPaid right rightPaid
  let u := first.projectedChord anchor left
  let v := first.projectedChord anchor right
  let a := last.projectedChord anchor left
  let b := last.projectedChord anchor right
  let paid := abs_chordDeterminant_sub_le lhs.1 lhs.2 rhs.1 rhs.2
  have determinant := chordDeterminant_hessianPrediction J u v
  have positive : (0 : Rational) ≤ 1 / 2 := by decide +kernel
  rw [determinant] at paid
  dsimp only
  rw [projectedTriangle_area, projectedTriangle_area]
  change Fraction.abs (chordDeterminant a b / 2 - J.determinant * (chordDeterminant u v / 2)) ≤ _
  rw [show chordDeterminant a b / 2 - J.determinant * (chordDeterminant u v / 2) =
    (chordDeterminant a b - J.determinant * chordDeterminant u v) * (1 / 2) by
    simp only [Fraction.Field.div_eq_mul_inv_direct, one_mul]; ring1,
    abs_mul_direct, abs_of_nonnegative positive]
  unfold transitionChordAllowance
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct paid positive).trans_eq (by
    simp only [Fraction.Field.div_eq_mul_inv_direct, one_mul]
    rfl)

/-- The signed area of a triangle given by its original displayed parameter vertices. -/
@[expose] public def triangleArea (triangle : CoordinateTriangle) : Rational :=
  coordinateTriangleArea triangle.first triangle.second triangle.third

/-- The finite original curvature terms on the two chart projections of one ambient triangle.

The first tag stays at its original anchor. The last tag uses the
actual last chart's finite bracket on the projection of that anchor.
The signed term includes the area of the corresponding chart triangle.
The three allowances are the moved-tag fee, the two exact finite
auxiliary defects, and the discrepancy of the signed planar areas.
-/
public theorem abs_projectedTriangle_curvature_sub_le (first : Patch equation sourceBox source)
    (last : Patch equation targetBox target) {sourceRanges : DerivativeRanges equation sourceBox}
    {targetRanges : DerivativeRanges equation targetBox} (firstJet : PolynomialJet sourceRanges)
    (lastJet : PolynomialJet targetRanges) (variation : PolynomialJet.PeriodVariation lastJet target)
    (grid : QuarterPeriod.Quadrature) (anchor left right : Fin 3 → Rational)
    (inFirst : sourceBox.Contains anchor) (inLast : targetBox.Contains anchor)
    {leftError rightError : Rational} (leftPaid : Fraction.abs (sampleError sourceRanges source anchor left) ≤
      leftError) (rightPaid : Fraction.abs (sampleError sourceRanges source anchor right) ≤ rightError)
    {residual : Rational} (small : Fraction.abs (equation.eval anchor) ≤ residual) (lastDepth : Nat)
    {movement : Rational} (movementNonnegative : 0 ≤ movement)
    (movementPaid : variation.spatial * last.liftAtAllowance residual lastDepth target ^ 2 ≤
      (grid.fullTurnDenominator * movement) ^ 2) :
    let firstArea := triangleArea (first.projectedTriangle anchor left right)
    let lastArea := triangleArea (last.projectedTriangle anchor left right)
    let firstDefect := (first.orientedFullTurnDefectAt firstJet anchor inFirst grid).val
    let lastDefect := (last.orientedFullTurnDefectAt lastJet anchor inLast grid).val
    let lastValue := last.orientedFullTurnAt lastJet grid anchor
    let moved := last.liftAt (last.project anchor) (last.project_inside inLast) lastDepth
    let areaFee := first.transitionChordAllowance last sourceRanges anchor left right leftError rightError
    Fraction.abs (lastArea * last.orientedFullTurnAt lastJet grid moved -
      firstArea * first.orientedFullTurnAt firstJet grid anchor) ≤
      Fraction.abs lastArea * (movement + Fraction.abs lastDefect) +
        areaFee * Fraction.abs (lastValue - lastDefect) + Fraction.abs firstArea * Fraction.abs firstDefect := by
  intro firstArea lastArea firstDefect lastDefect lastValue moved areaFee
  let J := (transitionAt sourceRanges source target anchor).determinant
  let firstValue := first.orientedFullTurnAt firstJet grid anchor
  let movedValue := last.orientedFullTurnAt lastJet grid moved
  have exactForm : J * (lastValue - lastDefect) = firstValue - firstDefect := by
    unfold J lastValue firstValue
    rw [last.orientedFullTurnAt_eq lastJet grid inLast, first.orientedFullTurnAt_eq firstJet grid inFirst]
    exact fullTurnValue_transition_corrected first last firstJet lastJet anchor inFirst inLast grid
  have areaBound : Fraction.abs (lastArea - J * firstArea) ≤ areaFee :=
    abs_projectedTriangle_area_sub_le first last sourceRanges anchor left right leftPaid rightPaid
  have movementBound : Fraction.abs (movedValue - lastValue) ≤ movement :=
    last.orientedFullTurnAt_projected_abs_sub_le lastJet variation grid inLast small lastDepth
      movementNonnegative movementPaid
  have split : lastArea * movedValue - firstArea * firstValue =
      lastArea * ((movedValue - lastValue) + lastDefect) +
        (lastArea - J * firstArea) * (lastValue - lastDefect) - firstArea * firstDefect := by
    calc
      _ = lastArea * ((movedValue - lastValue) + lastDefect) +
          lastArea * (lastValue - lastDefect) - firstArea * (firstValue - firstDefect) -
            firstArea * firstDefect := by ring1
      _ = _ := by rw [← exactForm]; ring1
  change Fraction.abs (lastArea * movedValue - firstArea * firstValue) ≤ _
  rw [split, sub_eq_add_neg]
  apply (abs_add_le_direct _ _).trans
  apply Arithmetic.add_le_add_direct
  · apply (abs_add_le_direct _ _).trans
    rw [abs_mul_direct, abs_mul_direct]
    exact Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct movementBound le_rfl))
        (Arithmetic.abs_nonneg_direct _))
      (Arithmetic.mul_le_mul_of_nonneg_right_direct areaBound (Arithmetic.abs_nonneg_direct _))
  · rw [Bounds.Abs.abs_neg_direct, abs_mul_direct]

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
