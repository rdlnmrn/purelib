module

public import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary.Payment
import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary.Stokes
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Tactic.Ring

/-! # Depth-independent Lipschitz boundary quadratic loss on oriented triangulations

Extends the dyadic boundary energy estimates from explicit `denseLipschitzBound`
constants to any nonnegative box Lipschitz bound on the primitive evaluation.
-/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order
open Purelib.Approximation.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow quarterRadius_antitone)
open Purelib.Data
open Purelib.Data.Rat
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Energy
open Purelib.Polynomial.Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Primitive.Certificate (DensePrimitive)
open Purelib.Topology.Polygon
open Stokes (OrientedEdge PrimitivePoint Triangulation)

/-- Two half-step indices equal the source quarter-radius index. -/
private theorem half_even_lipschitz (depth : Nat) :
    (1 / 2 : Rational) ^ (depth + depth) = (1 / 4 : Rational) ^ depth := by
  rw [pow_add]
  exact (by rw [← pow_two]; exact Dyadic.half_pow_sq depth)

/-- Swapping the two outer vertices reverses the signed triangle wedge. -/
private theorem reverse_triangle_lipschitz (first middle last : PrimitivePoint) :
    primitiveTriangleEnergy last middle first = -primitiveTriangleEnergy first middle last := by
  have wedge : Stokes.triangleWedgeArea last middle first = -Stokes.triangleWedgeArea first middle last := by
    unfold Stokes.triangleWedgeArea
    ring1
  unfold primitiveTriangleEnergy
  rw [wedge]
  simp only [Gaussian.Basic.neg_im, Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The signed correction at one midpoint is the exact original midpoint triangle energy. -/
private theorem edge_split_energy_lipschitz (read : Canonical → PrimitivePoint) (first last : Canonical) :
    let middle := segmentMidpoint first last
    dyadicEdgeEnergy read first middle 0 + dyadicEdgeEnergy read middle last 0 =
      dyadicEdgeEnergy read first last 0 + primitiveTriangleEnergy (read first) (read middle) (read last) := by
  intro middle
  let ab := dyadicEdgeEnergy read first middle 0
  let bc := dyadicEdgeEnergy read middle last 0
  let ac := dyadicEdgeEnergy read first last 0
  have triangle := dyadicTriangleBoundaryEnergy_zero read first middle last
  have reversed := dyadicEdgeEnergy_reverse read first last 0
  have signed : ab + bc + -ac = primitiveTriangleEnergy (read first) (read middle) (read last) :=
    (congrArg (fun closing => ab + bc + closing) reversed).symm.trans triangle
  calc
    _ = ac + (ab + bc + -ac) := by ring1
    _ = _ := congrArg (ac + ·) signed

/-- Bound the signed energy of three box evaluations by any nonnegative Lipschitz bound and common span. -/
public theorem energy_lower_of_span_of_lipschitz (eval : Canonical → Canonical) (box : Box)
    {slope : Rational} (slopeNonneg : 0 ≤ slope)
    (lipschitz : ∀ {a b : Canonical}, box.Contains a → box.Contains b →
      normSq (eval a - eval b) ≤ slope * normSq (a - b))
    {first second third : Canonical} (firstInside : box.Contains first)
    (secondInside : box.Contains second) (thirdInside : box.Contains third)
    {span : Rational} (secondSpan : normSq (second - first) ≤ span)
    (thirdSpan : normSq (third - first) ≤ span) :
    -(slope * span) ≤
      primitiveTriangleEnergy (Polygon.energyPrimitivePoint (eval first))
        (Polygon.energyPrimitivePoint (eval second))
        (Polygon.energyPrimitivePoint (eval third)) := by
  let budget := slope * span
  let firstIncrement := eval second - eval first
  let secondIncrement := eval third - eval first
  have spanNonneg : 0 ≤ span := (normSq_nonneg _).trans secondSpan
  have budgetNonneg : 0 ≤ budget := Arithmetic.mul_nonneg_direct slopeNonneg spanNonneg
  have firstBound : normSq firstIncrement ≤ budget :=
    (lipschitz secondInside firstInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct secondSpan slopeNonneg)
  have secondBound : normSq secondIncrement ≤ budget :=
    (lipschitz thirdInside firstInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct thirdSpan slopeNonneg)
  have product := Arithmetic.mul_le_mul_direct firstBound secondBound (normSq_nonneg _) budgetNonneg
  have productNonneg : 0 ≤ normSq firstIncrement * normSq secondIncrement :=
    Arithmetic.mul_nonneg_direct (normSq_nonneg _) (normSq_nonneg _)
  have productBound : normSq firstIncrement * normSq secondIncrement / 4 ≤ budget ^ 2 :=
    (Field.divide_le_self productNonneg (by decide)).trans (product.trans_eq (by ring1))
  exact (neg_budget_le_crossEnergy firstIncrement secondIncrement budget budgetNonneg productBound).trans_eq
    (primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy (eval first) (eval second) (eval third)).symm

/-- Bound the signed energy of three box evaluations by separate short and long spans and a Lipschitz bound. -/
public theorem energy_lower_of_squared_spans_of_lipschitz (eval : Canonical → Canonical) (box : Box)
    {slope : Rational} (slopeNonneg : 0 ≤ slope)
    (lipschitz : ∀ {a b : Canonical}, box.Contains a → box.Contains b →
      normSq (eval a - eval b) ≤ slope * normSq (a - b))
    {first second third : Canonical} (firstInside : box.Contains first)
    (secondInside : box.Contains second) (thirdInside : box.Contains third)
    {short long : Rational} (shortNonneg : 0 ≤ short) (longNonneg : 0 ≤ long)
    (shortSpan : normSq (second - first) ≤ short ^ 2) (longSpan : normSq (third - first) ≤ long ^ 2) :
    -(slope * short * long) ≤
      primitiveTriangleEnergy (Polygon.energyPrimitivePoint (eval first))
        (Polygon.energyPrimitivePoint (eval second))
        (Polygon.energyPrimitivePoint (eval third)) := by
  let budget := slope * short * long
  let firstIncrement := eval second - eval first
  let secondIncrement := eval third - eval first
  have budgetNonneg : 0 ≤ budget :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct slopeNonneg shortNonneg) longNonneg
  have firstBound : normSq firstIncrement ≤ slope * short ^ 2 :=
    (lipschitz secondInside firstInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct shortSpan slopeNonneg)
  have secondBound : normSq secondIncrement ≤ slope * long ^ 2 :=
    (lipschitz thirdInside firstInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct longSpan slopeNonneg)
  have firstRhsNonneg : 0 ≤ slope * short ^ 2 :=
    Arithmetic.mul_nonneg_direct slopeNonneg (Arithmetic.sq_nonneg_direct short)
  have product := Arithmetic.mul_le_mul_direct firstBound secondBound (normSq_nonneg _) firstRhsNonneg
  have productNonneg : 0 ≤ normSq firstIncrement * normSq secondIncrement :=
    Arithmetic.mul_nonneg_direct (normSq_nonneg _) (normSq_nonneg _)
  have productBound : normSq firstIncrement * normSq secondIncrement / 4 ≤ budget ^ 2 :=
    (Field.divide_le_self productNonneg (by decide)).trans (product.trans_eq (by dsimp only [budget]; ring1))
  exact (neg_budget_le_crossEnergy firstIncrement secondIncrement budget budgetNonneg productBound).trans_eq
    (primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy (eval first) (eval second) (eval third)).symm

/-- Bound the full dyadic edge wedge correction using any nonnegative box Lipschitz bound. -/
public theorem dyadicEdgeEnergy_le_corner_add_quadrance_of_lipschitz (eval : Canonical → Canonical) (box : Box)
    {slope : Rational} (slopeNonneg : 0 ≤ slope)
    (lipschitz : ∀ {a b : Canonical}, box.Contains a → box.Contains b →
      normSq (eval a - eval b) ≤ slope * normSq (a - b))
    {first last : Canonical} (firstInside : box.Contains first) (lastInside : box.Contains last)
    (depth : Nat) :
    let read := fun point => Polygon.energyPrimitivePoint (eval point)
    dyadicEdgeEnergy read first last depth ≤
      dyadicEdgeEnergy read first last 0 + 2 * slope * normSq (last - first) := by
  intro read
  induction depth generalizing first last with
  | zero =>
    have charge : 0 ≤ 2 * slope * normSq (last - first) :=
      Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) slopeNonneg) (normSq_nonneg _)
    exact (show dyadicEdgeEnergy read first last 0 = dyadicEdgeEnergy read first last 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) charge)
  | succ depth previous =>
    let middle := segmentMidpoint first last
    have middleInside : box.Contains middle :=
      Geometry.Rational.Box.contains_line firstInside lastInside (by decide)
    let quadrance := normSq (last - first)
    have firstQuarter : normSq (middle - first) = (1 / 4 : Rational) * quadrance :=
      segmentMidpoint_normSq_left first last
    have lastQuarter : normSq (last - middle) = (1 / 4 : Rational) * quadrance :=
      segmentMidpoint_normSq_right first last
    have middleBound : normSq (middle - last) ≤ quadrance :=
      (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le (lastQuarter.trans_le
        ((Arithmetic.mul_le_mul_of_nonneg_right_direct (show (1 / 4 : Rational) ≤ 1 by decide)
          (normSq_nonneg _)).trans_eq (Rat.Fraction.Field.one_mul _)))
    have fullBound : normSq (first - last) ≤ quadrance :=
      (Gaussian.Norm.Bounds.normSq_sub_symm first last).le
    have lower := energy_lower_of_span_of_lipschitz eval box slopeNonneg lipschitz
      lastInside middleInside firstInside middleBound fullBound
    have correction : primitiveTriangleEnergy (read first) (read middle) (read last) ≤ slope * quadrance := by
      have actual := Arithmetic.neg_le_neg_direct lower
      exact ((congrArg Neg.neg (reverse_triangle_lipschitz (read first) (read middle) (read last))).trans
        (by ring1)).symm.le.trans (actual.trans_eq (by ring1))
    have firstHalf := previous firstInside middleInside
    have lastHalf := previous middleInside lastInside
    change dyadicEdgeEnergy read first middle depth + dyadicEdgeEnergy read middle last depth ≤ _
    calc
      _ ≤ (dyadicEdgeEnergy read first middle 0 + 2 * slope * normSq (middle - first)) +
          (dyadicEdgeEnergy read middle last 0 + 2 * slope * normSq (last - middle)) :=
        Arithmetic.add_le_add_direct firstHalf lastHalf
      _ = (dyadicEdgeEnergy read first middle 0 + dyadicEdgeEnergy read middle last 0) + slope * quadrance := by
        rw [firstQuarter, lastQuarter]
        have halves : (2 : Rational) * (1 / 4) + 2 * (1 / 4) = 1 := by decide
        calc
          _ = (dyadicEdgeEnergy read first middle 0 + dyadicEdgeEnergy read middle last 0) +
              (2 * (1 / 4) + 2 * (1 / 4)) * slope * quadrance := by ring1
          _ = _ := by rw [halves]; ring1
      _ = dyadicEdgeEnergy read first last 0 +
          primitiveTriangleEnergy (read first) (read middle) (read last) + slope * quadrance :=
        congrArg (· + slope * quadrance) (edge_split_energy_lipschitz read first last)
      _ ≤ (dyadicEdgeEnergy read first last 0 + slope * quadrance) + slope * quadrance :=
        Arithmetic.add_le_add_right_direct (Arithmetic.add_le_add_direct (Basic.le_refl _) correction) _
      _ = _ := by
        change _ = dyadicEdgeEnergy read first last 0 + 2 * slope * quadrance
        ring1

/-- The finite quarter-radius selection eventually pays the original unit-span threshold. -/
private theorem tail_unit_lipschitz (factor span : Rational) (nonnegative : 0 ≤ factor * span) :
    ∃ start : Nat, ∀ index, start ≤ index → factor * (span * (1 / 2 : Rational) ^ (index + index)) ≤ 1 := by
  let start := Geometric.Search.firstQuarterBelow (factor * span) 0 1
  have paid : quarterRadius (factor * span) start < 1 :=
    Geometric.Search.firstQuarterBelow_accurate _ nonnegative 0 1 (by decide)
  refine ⟨start, fun index later => ?_⟩
  have same : factor * (span * (1 / 2 : Rational) ^ (index + index)) =
      quarterRadius (factor * span) index := by
    rw [half_even_lipschitz, quarterRadius_eq_mul_pow]
    ring1
  exact same.trans_le ((quarterRadius_antitone nonnegative later).trans paid.le)

/-- Bound the signed corner sum on an oriented triangulation using any nonnegative box Lipschitz bound. -/
public theorem triangleEnergy_sum_lower_of_boundary_quadrance_of_lipschitz {polynomial : CoefficientPolynomial}
    {box : Box} (primitive : DensePrimitive polynomial box)
    {slope : Rational} (slopeNonneg : 0 ≤ slope)
    (lipschitz : ∀ {a b : Canonical}, box.Contains a → box.Contains b →
      normSq (primitive.value.eval a - primitive.value.eval b) ≤ slope * normSq (a - b))
    {vertices faces count : Nat}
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
    let charge (index : Fin count) := normSq (coordinates (edges index).start - coordinates (edges index).finish)
    show Prop from -(2 * slope * sumFin charge) ≤
      sumFin (fun index => triangleEnergy (fun vertex => read (coordinates vertex)) (mesh.faces index)) := by
  intro read charge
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
  have factorNonneg : 0 ≤ factor :=
    add_nonneg (by decide)
      (Arithmetic.mul_nonneg_direct (by decide) primitive.remainderBound_nonnegative)
  have lossNonneg : 0 ≤ loss := Arithmetic.mul_nonneg_direct factorNonneg
    ((Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct (by decide) (Bounds.Box.denseEvalNormMajorant_pos polynomial box).le)
      (show (0 : Rational) < 3 by decide)).le)
  have auxNonneg : 0 ≤ auxiliaryScale :=
    Arithmetic.mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (m := 0) (n := faces) (Nat.zero_le _))
      (Arithmetic.mul_nonneg_direct lossNonneg (Arithmetic.pow_nonneg_direct nonnegative 3))
  have stokes (depth : Nat) : sumFin (faceRead depth) = sumFin (rimRead depth) :=
    dyadicTriangleBoundaryEnergy_sum_eq_reversed_boundary mesh coordinates read depth edges boundary
  have zero : sumFin (rimRead 0) = native :=
    (stokes 0).symm.trans (sumFin_congr fun index =>
      let face := mesh.faces index
      dyadicTriangleBoundaryEnergy_zero read (coordinates face.first) (coordinates face.second)
        (coordinates face.third))
  obtain ⟨start, laterUnit⟩ := tail_unit_lipschitz factor span (Arithmetic.mul_nonneg_direct factorNonneg nonnegative)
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
        rw [half_even_lipschitz, quarterRadius_eq_mul_pow]
        ring1
      exact constant.symm.trans_le (IndexedBudget.sumFin_le pointwise)
    have rimPoint (position : Fin count) :
        rimRead depth position ≤ rimRead 0 position + 2 * slope * charge position :=
      dyadicEdgeEnergy_le_corner_add_quadrance_of_lipschitz primitive.value.eval box slopeNonneg lipschitz
        (inside position).2 (inside position).1 depth
    have allEdges : sumFin (rimRead depth) ≤ native + pay :=
      (IndexedBudget.sumFin_le rimPoint).trans_eq
        ((sumFin_add _ _).trans (congrArg₂ (· + ·) zero (sumFin_mul_left _ _)))
    have compared := allFaces.trans ((stokes depth).le.trans allEdges)
    have subtract := Arithmetic.sub_le_sub_right_direct compared pay
    have rearranged : -(pay + quarterRadius auxiliaryScale index) ≤ native :=
      (show -(pay + quarterRadius auxiliaryScale index) = -quarterRadius auxiliaryScale index - pay by
        ring1).trans_le (subtract.trans_eq (by ring1))
    exact (Arithmetic.neg_le_neg_direct rearranged).trans_eq (by ring1)
  have bound := Geometric.Search.le_of_later_add_quarterRadius auxNonneg start eventual
  exact (show -pay ≤ -(-native) from Arithmetic.neg_le_neg_direct bound).trans_eq (by ring1)

end Purelib.Integration.Energy.AffineTriangle
