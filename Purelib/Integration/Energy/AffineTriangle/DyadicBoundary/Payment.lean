module

public import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary.Lower
import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary.Stokes
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Tactic.Ring

/-! # Boundary quadratic loss on an actual positively oriented triangulation -/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order
open Purelib.Approximation.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow quarterRadius_antitone)
open Purelib.Data
open Purelib.Data.Rat
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Energy
open Purelib.Polynomial.Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Primitive.Certificate (DensePrimitive)
open Purelib.Topology.Polygon
open Stokes (OrientedEdge Triangulation)

/-- Two half-step indices equal the source quarter-radius index. -/
private theorem half_even (depth : Nat) :
    (1 / 2 : Rational) ^ (depth + depth) = (1 / 4 : Rational) ^ depth := by
  rw [pow_add]
  exact (by rw [← pow_two]; exact Dyadic.half_pow_sq depth)

/-- The finite quarter-radius selection eventually pays the original unit-span threshold. -/
private theorem tail_unit (factor span : Rational) (nonnegative : 0 ≤ factor * span) :
    ∃ start : Nat, ∀ index, start ≤ index → factor * (span * (1 / 2 : Rational) ^ (index + index)) ≤ 1 := by
  let start := Geometric.Search.firstQuarterBelow (factor * span) 0 1
  have paid : quarterRadius (factor * span) start < 1 :=
    Geometric.Search.firstQuarterBelow_accurate _ nonnegative 0 1 (by decide)
  refine ⟨start, fun index later => ?_⟩
  have same : factor * (span * (1 / 2 : Rational) ^ (index + index)) =
      quarterRadius (factor * span) index := by
    rw [half_even, quarterRadius_eq_mul_pow]
    ring1
  exact same.trans_le ((quarterRadius_antitone nonnegative later).trans paid.le)

/-- The signed original corner sum pays a quadratic loss on its actual exposed boundary.

The same verified incidence cancels all interior dyadic readings. The
auxiliary midpoint losses on the positive triangles shrink by a finite
quarter-radius request. Only the original boundary's quadratic wedge
correction is charged to the original native corner sum.
-/
public theorem triangleEnergy_sum_lower_of_boundary_quadrance {polynomial : CoefficientPolynomial} {box : Box}
    (primitive : DensePrimitive polynomial box) {vertices faces count : Nat}
    (mesh : Triangulation vertices faces) (coordinates : Fin vertices → Canonical)
    (edges : Fin count → OrientedEdge vertices)
    (boundary : mesh.boundary = (List.ofFn edges).reverse.map OrientedEdge.reverse)
    {span : Rational} (nonnegative : 0 ≤ span)
    (triangle : ∀ index : Fin faces,
      let face := mesh.faces index
      OrientedTriangleSpan box (coordinates face.first) (coordinates face.second) (coordinates face.third) span)
    (inside : ∀ index : Fin count,
      box.Contains (coordinates (edges index).start) ∧ box.Contains (coordinates (edges index).finish)) :
    let read := fun point => Polygon.energyPrimitivePoint (primitive.value.eval point)
    let slope := Bounds.Box.denseLipschitzBound primitive.value box
    let charge (index : Fin count) := normSq (coordinates (edges index).start - coordinates (edges index).finish)
    show Prop from -(2 * slope * sumFin charge) ≤
      sumFin (fun index => triangleEnergy (fun vertex => read (coordinates vertex)) (mesh.faces index)) := by
  intro read slope charge
  let native := sumFin (fun index => triangleEnergy (fun vertex => read (coordinates vertex)) (mesh.faces index))
  let factor := 1 + 2 * primitive.remainderBound
  let loss := factor * (2 * Bounds.Box.denseEvalNormMajorant polynomial box + 3)
  let auxiliaryScale := (faces : Rational) * (loss * span ^ 3)
  let pay := 2 * slope * sumFin charge
  let faceRead (depth : Nat) (index : Fin faces) :=
    let face := mesh.faces index
    dyadicTriangleBoundaryEnergy read (coordinates face.first) (coordinates face.second) (coordinates face.third)
      depth
  let rimRead (depth : Nat) (index : Fin count) :=
    let edge := edges index
    dyadicEdgeEnergy read (coordinates edge.finish) (coordinates edge.start) depth
  have factorNonnegative : 0 ≤ factor :=
    add_nonneg (by decide)
      (Arithmetic.mul_nonneg_direct (by decide) primitive.remainderBound_nonnegative)
  have lossNonnegative : 0 ≤ loss := Arithmetic.mul_nonneg_direct factorNonnegative
    ((Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct (by decide) (Bounds.Box.denseEvalNormMajorant_pos polynomial box).le)
      (show (0 : Rational) < 3 by decide)).le)
  have auxNonnegative : 0 ≤ auxiliaryScale :=
    Arithmetic.mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (m := 0) (n := faces) (Nat.zero_le _))
      (Arithmetic.mul_nonneg_direct lossNonnegative (Arithmetic.pow_nonneg_direct nonnegative 3))
  have stokes (depth : Nat) : sumFin (faceRead depth) = sumFin (rimRead depth) :=
    dyadicTriangleBoundaryEnergy_sum_eq_reversed_boundary mesh coordinates read depth edges boundary
  have zero : sumFin (rimRead 0) = native :=
    (stokes 0).symm.trans (sumFin_congr fun index =>
      let face := mesh.faces index
      dyadicTriangleBoundaryEnergy_zero read (coordinates face.first) (coordinates face.second)
        (coordinates face.third))
  obtain ⟨start, laterUnit⟩ := tail_unit factor span (Arithmetic.mul_nonneg_direct factorNonnegative nonnegative)
  have eventual (index : Nat) (later : start ≤ index) :
      -native ≤ pay + quarterRadius auxiliaryScale index := by
    let depth := index + index
    let decay := -(loss * span ^ 3 * (1 / 2 : Rational) ^ depth)
    have pointwise (face : Fin faces) : decay ≤ faceRead depth face :=
      dyadicTriangleBoundaryEnergy_lower primitive nonnegative (triangle face) depth (laterUnit index later)
    have allFaces : -(quarterRadius auxiliaryScale index) ≤ sumFin (faceRead depth) := by
      have constant : sumFin (fun _ : Fin faces => decay) = -(quarterRadius auxiliaryScale index) := by
        rw [Purelib.Algebra.FiniteSum.Fin.Rational.sum_constant]
        dsimp only [decay, depth, auxiliaryScale]
        rw [half_even, quarterRadius_eq_mul_pow]
        ring1
      exact constant.symm.trans_le (IndexedBudget.sumFin_le pointwise)
    have rimPoint (position : Fin count) :
        rimRead depth position ≤ rimRead 0 position + 2 * slope * charge position :=
      dyadicEdgeEnergy_le_corner_add_quadrance primitive.value box (inside position).2 (inside position).1 depth
    have allEdges : sumFin (rimRead depth) ≤ native + pay :=
      (IndexedBudget.sumFin_le rimPoint).trans_eq
        ((sumFin_add _ _).trans (congrArg₂ (· + ·) zero (sumFin_mul_left _ _)))
    have compared := allFaces.trans ((stokes depth).le.trans allEdges)
    have subtract := Arithmetic.sub_le_sub_right_direct compared pay
    have rearranged : -(pay + quarterRadius auxiliaryScale index) ≤ native :=
      (show -(pay + quarterRadius auxiliaryScale index) = -quarterRadius auxiliaryScale index - pay by
        ring1).trans_le (subtract.trans_eq (by ring1))
    exact (Arithmetic.neg_le_neg_direct rearranged).trans_eq (by ring1)
  have bound := Geometric.Search.le_of_later_add_quarterRadius auxNonnegative start eventual
  exact (show -pay ≤ -(-native) from Arithmetic.neg_le_neg_direct bound).trans_eq (by ring1)

end Purelib.Integration.Energy.AffineTriangle
