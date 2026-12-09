module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.Linearity
public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Topology.Surface.Sewing.SewnEnergyBoundary
public import Purelib.Topology.Surface.Sewing.SewnEnergyCombination
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Comparison
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Dense primitive and spanning-tree sewing linearity

Establishes segment-increment linearity of arbitrary `DensePrimitive` objects,
transports local corner-increment linearity across spanning-tree sewing, and
derives Cauchy-Schwarz bounds on contacts and spans.
-/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib Purelib.Algebra.FiniteSum.Fin Purelib.Data Purelib.Data.Rat.Fraction.Order
  Purelib.Geometry.Rational Purelib.Polynomial.Dense.Gaussian Purelib.Topology.Surface.Sewing
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection
  (coordinateLength coordinateLength_le_of_normSq_le coordinateLength_nonnegative normSq_le_coordinateLength_sq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Antiderivative (denseAntiderivative denseAntiderivative_eval_linear)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle PrimitivePoint)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing.CutPatch.Assembly (sample)
open Purelib.Topology.Surface.Sewing.SewnEnergyCombination (EnergySurfaces combinedValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank SourceContact SourceEdge)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

/-- Any dense primitive has the exact same segment increment as `denseAntiderivative`. -/
public theorem densePrimitive_increment_eq_antiderivative {density : CoefficientPolynomial} {box : Box}
    (prim : DensePrimitive density box) {first last : Canonical}
    (firstIn : box.Contains first) (lastIn : box.Contains last) :
    prim.value.eval last - prim.value.eval first =
      (denseAntiderivative density).eval last - (denseAntiderivative density).eval first := by
  let canonical := DensePrimitive.ofPolynomial density box
  let interval : Purelib.Data.Rat.Interval.Bounds := ⟨0, 1, by decide⟩
  have lineIn (t : Rational) (ht : interval.Contains t) :
      box.Contains (Affine.line first (last - first) t) :=
    Box.contains_line firstIn lastIn ht
  have diff :=
    Primitive.Segment.Comparison.DensePrimitive.difference_increment_le
      prim canonical (1 : Canonical) first (last - first) Gaussian.Norm.Basic.normSq_one
      interval lineIn lineIn 0
      (fun t _ => by
        rw [Gaussian.Basic.one_mul, Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero])
      (first := 1) (last := 0) (by decide) (by decide)
  rw [Affine.line_one, Affine.line_zero, Gaussian.Basic.one_mul] at diff
  have zeroLe :
      normSq ((prim.value.eval last - prim.value.eval first) -
        (canonical.value.eval last - canonical.value.eval first)) ≤ 0 :=
    diff.trans_eq (by ring1)
  have zeroEq :
      normSq ((prim.value.eval last - prim.value.eval first) -
        (canonical.value.eval last - canonical.value.eval first)) = 0 :=
    Basic.le_antisymm _ _ zeroLe (normSq_nonneg _)
  have subZero := Gaussian.Norm.Basic.normSq_eq_zero.mp zeroEq
  calc
    prim.value.eval last - prim.value.eval first
      = ((prim.value.eval last - prim.value.eval first) -
          (canonical.value.eval last - canonical.value.eval first)) +
          (canonical.value.eval last - canonical.value.eval first) := by ring1
    _ = 0 + (canonical.value.eval last - canonical.value.eval first) :=
        congrArg (· + (canonical.value.eval last - canonical.value.eval first)) subZero
    _ = canonical.value.eval last - canonical.value.eval first := by ring1

/-- Segment increments of any dense primitive depend linearly on its density polynomial. -/
public theorem densePrimitive_increment_linear {dim : Nat} {box : Box}
    {coeffs : Fin dim → Canonical} {density : CoefficientPolynomial}
    {basisDensities : Fin dim → CoefficientPolynomial}
    (prim : DensePrimitive density box)
    (basisPrims : ∀ j, DensePrimitive (basisDensities j) box)
    (linear : ∀ z, density.eval z = sumFin (fun j => coeffs j * (basisDensities j).eval z))
    {first last : Canonical} (firstIn : box.Contains first) (lastIn : box.Contains last) :
    prim.value.eval last - prim.value.eval first =
      sumFin (fun j => coeffs j * ((basisPrims j).value.eval last - (basisPrims j).value.eval first)) := by
  rw [densePrimitive_increment_eq_antiderivative prim firstIn lastIn]
  have bEq (j : Fin dim) :
      (basisPrims j).value.eval last - (basisPrims j).value.eval first =
        (denseAntiderivative (basisDensities j)).eval last -
          (denseAntiderivative (basisDensities j)).eval first :=
    densePrimitive_increment_eq_antiderivative (basisPrims j) firstIn lastIn
  have linLast := denseAntiderivative_eval_linear coeffs density basisDensities linear last
  have linFirst := denseAntiderivative_eval_linear coeffs density basisDensities linear first
  rw [linLast, linFirst, ← sumFin_sub]
  exact sumFin_congr fun j => by
    rw [bEq j]
    ring1

/-- Constructive reduction of `dite` when the condition holds. -/
private theorem dite_true_eq {P : Prop} [d : Decidable P] {α : Type} {t : P → α} {e : ¬P → α} (h : P) :
    (if hp : P then t hp else e hp) = t h := by
  cases d with
  | isTrue _ => rfl
  | isFalse nh => exact False.elim (nh h)

/-- Constructive reduction of `dite` when the condition fails. -/
private theorem dite_false_eq {P : Prop} [d : Decidable P] {α : Type} {t : P → α} {e : ¬P → α} (h : ¬P) :
    (if hp : P then t hp else e hp) = e h := by
  cases d with
  | isTrue ph => exact False.elim (h ph)
  | isFalse _ => rfl

/-- Spanning-tree sewing preserves increment linearity across every pair of cut vertices. -/
public theorem assembly_sewn_increment_linear {dim vertexCount faceCount : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount}
    {indices : List (Fin faceCount)} {boundary : List (OrientedEdge vertexCount)}
    {patch : CutPatch faces indices boundary} (assembly : CutPatch.Assembly faces patch)
    (coeffs : Fin dim → Canonical)
    (values : Fin faceCount → PrimitiveValues 3)
    (basisValues : Fin dim → Fin faceCount → PrimitiveValues 3)
    (localLin : ∀ face first last,
      values face last - values face first =
        sumFin (fun j => coeffs j * (basisValues j face last - basisValues j face first)))
    (start finish : Fin patch.count) :
    (sample values assembly).values finish - (sample values assembly).values start =
      sumFin (fun j =>
        coeffs j * ((sample (basisValues j) assembly).values finish -
          (sample (basisValues j) assembly).values start)) := by
  induction assembly with
  | triangle index =>
    exact localLin index start finish
  | @sew _ _ _ _ leftPatch rightPatch left right firstBase secondBase opposite seam ihLeft ihRight =>
    let lVal := (sample values left).values
    let rVal := (sample values right).values
    let lCount := leftPatch.count
    let fEdge := seam.firstLift.split.edge
    let sEdge := seam.secondLift.split.edge
    let shift := lVal fEdge.finish - rVal sEdge.start
    have evalAt (vals : Fin faceCount → PrimitiveValues 3)
        (idx : Fin (leftPatch.sew rightPatch firstBase secondBase opposite seam).count) :
        (sample vals (CutPatch.Assembly.sew left right firstBase secondBase opposite seam)).values idx =
          if h : idx.val < lCount then
            (sample vals left).values ⟨idx.val, h⟩
          else
            (sample vals right).values ⟨idx.val - lCount, by
              have hlt : idx.val < lCount + rightPatch.count := idx.isLt
              omega0⟩ +
              ((sample vals left).values fEdge.finish -
                (sample vals right).values sEdge.start) := by
      change PrimitiveSewing.EndpointGluing.concatenate (sample vals left).values (sample vals right).values _ idx = _
      unfold PrimitiveSewing.EndpointGluing.concatenate
      exact Data.Vector.Basic.vectorOfFn_apply _ idx
    have evalLeft (vals : Fin faceCount → PrimitiveValues 3)
        (idx : Fin (leftPatch.sew rightPatch firstBase secondBase opposite seam).count)
        (h : idx.val < lCount) :
        (sample vals (CutPatch.Assembly.sew left right firstBase secondBase opposite seam)).values idx =
          (sample vals left).values ⟨idx.val, h⟩ :=
      (evalAt vals idx).trans (dite_true_eq h)
    have evalRight (vals : Fin faceCount → PrimitiveValues 3)
        (idx : Fin (leftPatch.sew rightPatch firstBase secondBase opposite seam).count)
        (h : ¬idx.val < lCount) :
        (sample vals (CutPatch.Assembly.sew left right firstBase secondBase opposite seam)).values idx =
          (sample vals right).values ⟨idx.val - lCount, by
            have hlt : idx.val < lCount + rightPatch.count := idx.isLt
            omega0⟩ +
            ((sample vals left).values fEdge.finish -
              (sample vals right).values sEdge.start) :=
      (evalAt vals idx).trans (dite_false_eq h)
    match Nat.decLt finish.val lCount, Nat.decLt start.val lCount with
    | isTrue hf, isTrue hs =>
      rw [evalLeft values finish hf, evalLeft values start hs]
      refine (ihLeft ⟨start.val, hs⟩ ⟨finish.val, hf⟩).trans (sumFin_congr fun j => ?_)
      rw [evalLeft (basisValues j) finish hf, evalLeft (basisValues j) start hs]
    | isFalse hf, isFalse hs =>
      rw [evalRight values finish hf, evalRight values start hs]
      have hFinLt : finish.val < lCount + rightPatch.count := finish.isLt
      have hStartLt : start.val < lCount + rightPatch.count := start.isLt
      have lhsEq :
          rVal ⟨finish.val - lCount, by omega0⟩ + shift - (rVal ⟨start.val - lCount, by omega0⟩ + shift) =
            rVal ⟨finish.val - lCount, by omega0⟩ - rVal ⟨start.val - lCount, by omega0⟩ := by ring1
      rw [lhsEq]
      refine (ihRight ⟨start.val - lCount, by omega0⟩ ⟨finish.val - lCount, by omega0⟩).trans
        (sumFin_congr fun j => ?_)
      rw [evalRight (basisValues j) finish hf, evalRight (basisValues j) start hs]
      ring1
    | isTrue hf, isFalse hs =>
      rw [evalLeft values finish hf, evalRight values start hs]
      have hStartLt : start.val < lCount + rightPatch.count := start.isLt
      have splitLhs :
          lVal ⟨finish.val, hf⟩ - (rVal ⟨start.val - lCount, by omega0⟩ + shift) =
            (lVal ⟨finish.val, hf⟩ - lVal fEdge.finish) +
              (rVal sEdge.start - rVal ⟨start.val - lCount, by omega0⟩) := by
        dsimp only [shift]; ring1
      rw [splitLhs, ihLeft fEdge.finish ⟨finish.val, hf⟩,
        ihRight ⟨start.val - lCount, by omega0⟩ sEdge.start, ← sumFin_add]
      exact sumFin_congr fun j => by
        rw [evalLeft (basisValues j) finish hf, evalRight (basisValues j) start hs]
        ring1
    | isFalse hf, isTrue hs =>
      rw [evalRight values finish hf, evalLeft values start hs]
      have hFinLt : finish.val < lCount + rightPatch.count := finish.isLt
      have splitLhs :
          rVal ⟨finish.val - lCount, by omega0⟩ + shift - lVal ⟨start.val, hs⟩ =
            (rVal ⟨finish.val - lCount, by omega0⟩ - rVal sEdge.start) +
              (lVal fEdge.finish - lVal ⟨start.val, hs⟩) := by
        dsimp only [shift]; ring1
      rw [splitLhs, ihRight sEdge.start ⟨finish.val - lCount, by omega0⟩,
        ihLeft ⟨start.val, hs⟩ fEdge.finish, ← sumFin_add]
      exact sumFin_congr fun j => by
        rw [evalRight (basisValues j) finish hf, evalLeft (basisValues j) start hs]
        ring1

/-- Conjugation distributes over subtraction of Gaussian rationals. -/
private theorem conj_sub_eq (a b : Canonical) :
    Gaussian.Basic.conj a - Gaussian.Basic.conj b = Gaussian.Basic.conj (a - b) := by
  refine Gaussian.Basic.Canonical.ext ?_ ?_
  · change a.re - b.re = a.re - b.re
    rfl
  · change (-a.im) - (-b.im) = -(a.im - b.im)
    ring1

/-- Centered `CachedSample.energyValues` matches `combinedValues (EnergySurfaces.build ...)` identically. -/
public theorem cachedSample_energyValues_sub_anchor_eq_combined {dim vertexCount faceCount : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount}
    (patch : SewnPatch faces) (coeffs : Fin dim → Canonical)
    (values : Fin faceCount → PrimitiveValues 3)
    (basisValues : Fin dim → Fin faceCount → PrimitiveValues 3)
    (localLin : ∀ face first last,
      values face last - values face first =
        sumFin (fun j => coeffs j * (basisValues j face last - basisValues j face first)))
    (vertex : Fin patch.cut.count) :
    let cached := CachedSample.build patch values
    let surfaces := EnergySurfaces.build patch basisValues
    ((cached.energyValues vertex).sub (cached.energyValues patch.cut.anchor)) =
      combinedValues surfaces coeffs vertex := by
  intro cached surfaces
  have hSewn :
      cached.sewn.values vertex - cached.sewn.values patch.cut.anchor =
        sumFin (fun j => coeffs j * ((surfaces.get j).sewn.values vertex -
          (surfaces.get j).sewn.values patch.cut.anchor)) := by
    have lin := assembly_sewn_increment_linear patch.assembly coeffs values basisValues localLin
      patch.cut.anchor vertex
    refine lin.trans (sumFin_congr fun j => ?_)
    have hGet : surfaces.get j = CachedSample.build patch (basisValues j) :=
      Data.Vector.DependentVector.ofFn_get _ j
    rw [hGet]
    rfl
  have hRight :
      (cached.energyValues vertex).right - (cached.energyValues patch.cut.anchor).right =
        sumFin (fun j => coeffs j * ((surfaces.get j).sewn.values vertex -
          (surfaces.get j).sewn.values patch.cut.anchor)) := by
    rw [cached.energyValues_eq vertex, cached.energyValues_eq patch.cut.anchor]
    exact hSewn
  have hLeft :
      (cached.energyValues vertex).left - (cached.energyValues patch.cut.anchor).left =
        Gaussian.Basic.conj (sumFin (fun j => coeffs j * ((surfaces.get j).sewn.values vertex -
          (surfaces.get j).sewn.values patch.cut.anchor))) := by
    rw [cached.energyValues_eq vertex, cached.energyValues_eq patch.cut.anchor]
    exact (conj_sub_eq _ _).trans (congrArg Gaussian.Basic.conj hSewn)
  rw [SewnEnergyBoundary.combinedValues_energy]
  exact congrArg₂ PrimitivePoint.mk hLeft hRight

/-- Cauchy-Schwarz contact mismatch bound for any normalized linear combination of basis corner tables. -/
public theorem contactMismatch_linear_le {dim faceCount vertexCount : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount}
    {coeffs : GaussianVector dim} (bounded : ∀ j, normSq (coeffs j) ≤ 2)
    (values : Fin faceCount → PrimitiveValues 3)
    (basisValues : Fin dim → Fin faceCount → PrimitiveValues 3)
    (localLin : ∀ face first last,
      values face last - values face first =
        sumFin (fun j => coeffs j * (basisValues j face last - basisValues j face first)))
    (contact : SourceContact faces) :
    contact.mismatch values ≤ 2 * (dim : Rational) * sumFin (fun j => contact.mismatch (basisValues j)) := by
  have lin :
      contact.left.increment values + contact.right.increment values =
        sumFin (fun j => coeffs j * (contact.left.increment (basisValues j) +
          contact.right.increment (basisValues j))) := by
    change (values contact.left.source contact.left.last - values contact.left.source contact.left.first) +
        (values contact.right.source contact.right.last - values contact.right.source contact.right.first) = _
    rw [localLin contact.left.source contact.left.first contact.left.last,
      localLin contact.right.source contact.right.first contact.right.last, ← sumFin_add]
    exact sumFin_congr fun j => by dsimp only [SourceEdge.increment]; ring1
  exact normalized_linear_density_bound bounded _ _ (fun j => contact.mismatch (basisValues j)) lin
    (fun _ => Basic.le_refl _)

/-- A contact bank's total mismatch falls below `target` once the weighted basis totals pay `perContactAllowance`. -/
public theorem totalMismatch_linear_lt {dim vertexCount faceCount : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount}
    {indices : List (Fin faceCount)} {boundary : List (OrientedEdge vertexCount)}
    {patch : CutPatch faces indices boundary} {assembly : CutPatch.Assembly faces patch}
    (bank : ContactBank assembly)
    {coeffs : GaussianVector dim} (bounded : ∀ j, normSq (coeffs j) ≤ 2)
    (values : Fin faceCount → PrimitiveValues 3)
    (basisValues : Fin dim → Fin faceCount → PrimitiveValues 3)
    (localLin : ∀ face first last,
      values face last - values face first =
        sumFin (fun j => coeffs j * (basisValues j face last - basisValues j face first)))
    {target : Rational} (targetPos : 0 < target)
    (paid : 2 * (dim : Rational) * sumFin (fun j => bank.totalMismatch (basisValues j)) ≤
      bank.perContactAllowance target) :
    bank.totalMismatch values < target := by
  have scaleNonneg : 0 ≤ 2 * (dim : Rational) :=
    Arithmetic.mul_nonneg_direct (by decide) (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le dim))
  have eachPaid (ct : SourceContact faces) (mem : ct ∈ bank.entries) :
      ct.mismatch values ≤ bank.perContactAllowance target := by
    have eachBasis (j : Fin dim) : ct.mismatch (basisValues j) ≤ bank.totalMismatch (basisValues j) :=
      bank.mismatch_le_totalMismatch (basisValues j) ct mem
    have sumLe : sumFin (fun j => ct.mismatch (basisValues j)) ≤
        sumFin (fun j => bank.totalMismatch (basisValues j)) :=
      Algebra.FiniteSum.Rational.Order.Positivity.sumFin_mono _ _ eachBasis
    exact (contactMismatch_linear_le bounded values basisValues localLin ct).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct sumLe scaleNonneg).trans paid)
  have totalLe := bank.totalMismatch_le values (fun _ => bank.perContactAllowance target) eachPaid
  have sumLt := bank.allowanceSum_lt targetPos (fun _ => bank.perContactAllowance target) (fun _ _ => Basic.le_refl _)
  exact totalLe.trans_lt sumLt

/-- Coordinate length bound for any normalized linear combination from per-basis length ceilings. -/
public theorem coordinateLength_linear_le {dim : Nat} {coeffs : GaussianVector dim}
    (bounded : ∀ j, normSq (coeffs j) ≤ 2)
    (value : Canonical) (basisValues : Fin dim → Canonical) (basisSpans : Fin dim → Rational)
    (linear : value = sumFin (fun j => coeffs j * basisValues j))
    (eachSpan : ∀ j, coordinateLength (basisValues j) ≤ basisSpans j) :
    coordinateLength value ≤ 1 + 4 * (dim : Rational) * sumFin (fun j => basisSpans j ^ 2) := by
  have eachSq (j : Fin dim) : normSq (basisValues j) ≤ basisSpans j ^ 2 := by
    have hLen := eachSpan j
    have hNonneg := coordinateLength_nonnegative (basisValues j)
    have hSq : coordinateLength (basisValues j) ^ 2 ≤ basisSpans j ^ 2 := by
      rw [pow_two, pow_two]
      exact Arithmetic.mul_le_mul_direct hLen hLen hNonneg (hNonneg.trans hLen)
    exact (normSq_le_coordinateLength_sq (basisValues j)).trans hSq
  have hNorm := normalized_linear_density_bound bounded value basisValues (fun j => basisSpans j ^ 2) linear eachSq
  exact (coordinateLength_le_of_normSq_le value hNorm).trans_eq (by ring1)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
