module
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Division.Cancellation
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Apart
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Sequence
public import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
public import Purelib.Data.Gaussian.Norm.Sum.Basic
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Affine
public import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Name
import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
public import Purelib.Integration.Periods.FastTaylorPrimitive
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
public import Purelib.Curves.Hyperelliptic.Periods.PeriodTheorem
import Purelib.Tactic.Ring

/-!
# Period-matrix equivalence between `riemann_period_theorem` and fast Taylor evaluation

Proves:
1. Local `DensePrimitive` telescoping bounds connecting any `TaylorSubsegmentCert`
   (from `FastTaylorPrimitive`) to arbitrary fine Riemann sums along the matching
   square-root sheet.
2. Tail-closeness equivalence between any coherent fast period stream and a
   `RefinementProgram` output (preserving exact cycle and period ownership).
3. Full normalized-period equivalence `MatrixEquivalent (normalize fastA fastB fastInv) result.omega`
   for any `PeriodTheorem.Result curve` (including `riemann_period_theorem curve` and
   `riemann_period_theorem_of_retained_bank`), with direct symmetry and rational-ball
   positivity transfer.
-/

namespace Purelib.Curves.Hyperelliptic.Periods.FastPeriodEquivalence

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Division.Cancellation
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast.Path (ofCoordinate)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_two)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.Periods.FastTaylorPrimitive
  (TaylorSubsegmentCert normSq_inv_sub_le ofCoordinate_mem_unitRealBox subsegmentHalfVec)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
  (MatrixEquivalent NamedMatrix ScaledInverseCertificate ScalarTailSeparationCertificate
   inverseScalar matrixMul matrixMul_respects normalize normalize_apply scaleIdentity)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.ScaledInverseCertificate
  (matrixMul_assoc matrixMul_scaleIdentity scaleIdentity_mul scalarMul scalarMul_apply)

/-! ## Part 1: Local Taylor-antiderivative telescoping error bound -/

/-- Exact displacement identity along an affine subsegment parameterized on `u ∈ [-1, 1]`. -/
public theorem pointAt_sub_eq (start finish : Canonical) (u v : Rational) :
    TaylorSubsegmentCert.pointAt start finish v - TaylorSubsegmentCert.pointAt start finish u =
      subsegmentHalfVec start finish * (ofCoordinate v - ofCoordinate u) := by
  apply Basic.ext <;>
    simp only [TaylorSubsegmentCert.pointAt, Purelib.Geometry.Rational.Affine.line,
      Basic.sub_re, Basic.sub_im, Basic.add_re, Basic.add_im,
      Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;>
    ring1

/-- Single-step error between the `DensePrimitive` increment of a `TaylorSubsegmentCert` and the
exact Riemann-sum term `(z^k / y) * (z_v - z_u)` on the matching sheet. -/
public theorem subsegment_riemann_step_error {f : CoefficientPolynomial}
    {start finish : Canonical} {delta : Rational}
    (cert : TaylorSubsegmentCert f start finish delta) (k : Nat)
    {u v : Rational} (huLo : -1 ≤ u) (huHi : u ≤ 1) (hvLo : -1 ≤ v) (hvHi : v ≤ 1)
    {y : Canonical}
    (hsq : y * y = f.eval (TaylorSubsegmentCert.pointAt start finish u))
    (hne : y ≠ 0)
    (hsheet : 1 / 2 < (y * cert.invRoot.eval (ofCoordinate u)).re) :
    let prim := cert.primitive k
    let zu := TaylorSubsegmentCert.pointAt start finish u
    let zv := TaylorSubsegmentCert.pointAt start finish v
    let du := ofCoordinate v - ofCoordinate u
    normSq ((prim.value.eval (ofCoordinate v) - prim.value.eval (ofCoordinate u)) -
        (zu ^ k * Canonical.inv y) * (zv - zu)) ≤
      2 * (prim.remainderBound * normSq du ^ 2 +
        normSq (subsegmentHalfVec start finish) * normSq (zu ^ k) *
          ((4 / 9) * (delta / normSq y)) * normSq du) := by
  intro prim zu zv du
  have hTaylor := prim.increment_bound (ofCoordinate_mem_unitRealBox huLo huHi)
    (ofCoordinate_mem_unitRealBox hvLo hvHi)
  have hInv : normSq (cert.invRoot.eval (ofCoordinate u) - Canonical.inv y) ≤
      (4 / 9) * (delta / normSq y) :=
    normSq_inv_sub_le hsq hne (cert.residual_at huLo huHi) hsheet
  have hStepEq :
      (prim.value.eval (ofCoordinate v) - prim.value.eval (ofCoordinate u)) -
        (zu ^ k * Canonical.inv y) * (zv - zu) =
      ((prim.value.eval (ofCoordinate v) - prim.value.eval (ofCoordinate u)) -
        (cert.integrandPoly k).eval (ofCoordinate u) * du) +
      (subsegmentHalfVec start finish * zu ^ k *
        (cert.invRoot.eval (ofCoordinate u) - Canonical.inv y) * du) := by
    rw [cert.eval_integrandPoly k u, show zv - zu = subsegmentHalfVec start finish * du from
      pointAt_sub_eq start finish u v]
    ring1
  have hSecond :
      normSq (subsegmentHalfVec start finish * zu ^ k *
        (cert.invRoot.eval (ofCoordinate u) - Canonical.inv y) * du) ≤
      normSq (subsegmentHalfVec start finish) * normSq (zu ^ k) *
        ((4 / 9) * (delta / normSq y)) * normSq du := by
    rw [Norm.Basic.normSq_mul, Norm.Basic.normSq_mul, Norm.Basic.normSq_mul]
    have hNonneg1 : 0 ≤ normSq (subsegmentHalfVec start finish) * normSq (zu ^ k) :=
      Arithmetic.mul_nonneg_direct (Norm.Basic.normSq_nonneg _) (Norm.Basic.normSq_nonneg _)
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hInv hNonneg1) (Norm.Basic.normSq_nonneg _)
  rw [hStepEq]
  have hTri := normSq_add_le_two
    ((prim.value.eval (ofCoordinate v) - prim.value.eval (ofCoordinate u)) -
      (cert.integrandPoly k).eval (ofCoordinate u) * du)
    (subsegmentHalfVec start finish * zu ^ k *
      (cert.invRoot.eval (ofCoordinate u) - Canonical.inv y) * du)
  exact hTri.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct hTaylor hSecond) (by decide))

/-- Telescoping identity: summing `P(u_{i+1}) - P(u_i)` over a contiguous partition list
equals `P(last) - P(first)`. -/
public theorem telescoping_sum {α : Type} (val : α → Canonical) :
    ∀ (first last : α) (pts : List α),
      let pairs : List (α × α) := match pts with
        | [] => [(first, last)]
        | p :: ps => (first, p) :: List.zip (p :: ps) (ps ++ [last])
      gaussianSum (pairs.map (fun pr => val pr.2 - val pr.1)) = val last - val first
  | first, last, [] => by
      change (val last - val first) + 0 = val last - val first
      ring1
  | first, last, p :: ps => by
      have ih := telescoping_sum val p last ps
      cases ps with
      | nil =>
          change (val p - val first) + ((val last - val p) + 0) = val last - val first
          ring1
      | cons q qs =>
          change (val p - val first) +
            gaussianSum
              (((p, q) :: List.zip (q :: qs) (qs ++ [last])).map (fun pr => val pr.2 - val pr.1)) =
            val last - val first
          change gaussianSum
              (((p, q) :: List.zip (q :: qs) (qs ++ [last])).map (fun pr => val pr.2 - val pr.1)) =
            val last - val p at ih
          rw [ih]
          ring1

/-! ## Part 2: Tail-closeness equivalence between any coherent fast stream and a `RefinementProgram` -/

/-- If a coherent fast period `fast` and a `RefinementProgram` `program` have arbitrarily close
tails, then `NamedEquivalent fast.name program.output.name`. -/
public def coherentNamed_equivalent_refinementProgram
    (fast : CoherentNamed) (program : RefinementProgram)
    (tailClose : ∀ (leftStart rightStart : Nat) (target : Rational), 0 < target →
      { indices : Nat × Nat //
        leftStart ≤ indices.1 ∧ rightStart ≤ indices.2 ∧
        ∀ (i j : Nat), indices.1 ≤ i → indices.2 ≤ j →
          normSq ((Name.Sampling.approximation fast.name).sample i -
            (program.model j).integralSample) < target }) :
    NamedEquivalent fast.name program.output.name := by
  have hApprox : Equivalent (Name.Sampling.approximation fast.name) program.approximation := by
    refine ⟨fun leftStart rightStart target positive => ?_⟩
    let found := tailClose leftStart rightStart target positive
    refine ⟨found.val.1, found.val.2, found.property.1, found.property.2.1, ?_⟩
    intro i j hi hj
    have hSample : program.approximation.sample j = (program.model j).integralSample :=
      program.certifiedView_sample j
    rw [hSample]
    exact found.property.2.2 i j hi hj
  exact Equivalent.trans hApprox (Equivalent.symm (Equivalent.toNamed_sampling program.approximation))

/-! ## Part 3: Normalized period-matrix equivalence (`Ω₁ ≈ Ω₂`) and `riemann_period_theorem` transfer -/

/-- Multiplying `(x * d⁻¹)` on the left by `d` cancels to `x` for an apart scalar `d`. -/
private def mul_left_cancel_reciprocal (x d : CoherentNamed) (apart : Name.Basic.Named.Apart d.name) :
    NamedEquivalent
      (CoherentNamed.mul d (CoherentNamed.mul x (CoherentNamed.div (CoherentNamed.Coherence.exact 1) d apart))).name
      x.name := by
  let invD := CoherentNamed.div (CoherentNamed.Coherence.exact 1) d apart
  have h1 : NamedEquivalent (CoherentNamed.mul d (CoherentNamed.mul x invD)).name
      (CoherentNamed.mul (CoherentNamed.mul d x) invD).name :=
    NamedEquivalent.symm (Laws.coherentMul_assoc d x invD)
  have h2 : NamedEquivalent (CoherentNamed.mul (CoherentNamed.mul d x) invD).name
      (CoherentNamed.mul (CoherentNamed.mul x d) invD).name :=
    Congruence.coherentMul_respects _ _ invD invD (Laws.coherentMul_comm d x) (NamedEquivalent.refl _)
  have h3 : NamedEquivalent (CoherentNamed.mul (CoherentNamed.mul x d) invD).name
      (CoherentNamed.mul x (CoherentNamed.mul d invD)).name :=
    Laws.coherentMul_assoc x d invD
  have h4 : NamedEquivalent (CoherentNamed.mul d invD).name (CoherentNamed.Coherence.exact 1).name :=
    NamedEquivalent.trans (Laws.coherentMul_comm d invD) (reciprocal_mul_cancel d apart)
  have h5 : NamedEquivalent (CoherentNamed.mul x (CoherentNamed.mul d invD)).name
      (CoherentNamed.mul x (CoherentNamed.Coherence.exact 1)).name :=
    Congruence.coherentMul_respects x x _ _ (NamedEquivalent.refl _) h4
  have h6 : NamedEquivalent (CoherentNamed.mul x (CoherentNamed.Coherence.exact 1)).name x.name :=
    NamedEquivalent.trans (Laws.coherentMul_comm x _) (Mul.coherentMul_one_left x)
  exact NamedEquivalent.trans h1 (NamedEquivalent.trans h2
    (NamedEquivalent.trans h3 (NamedEquivalent.trans h5 h6)))

/-- Cross-multiplication identity `d2 · (j1 * b1) ≈ d1 · (j2 * b2)` for equivalent period pairs. -/
private def normalize_cross_identity {size : Nat}
    (a1 b1 a2 b2 : NamedMatrix size)
    (hA : MatrixEquivalent a1 a2) (hB : MatrixEquivalent b1 b2)
    (inv1 : ScaledInverseCertificate a1) (inv2 : ScaledInverseCertificate a2) :
    MatrixEquivalent
      (scalarMul inv2.scalar (matrixMul inv1.adjugate b1))
      (scalarMul inv1.scalar (matrixMul inv2.adjugate b2)) :=
  let j1 := inv1.adjugate
  let j2 := inv2.adjugate
  let d1 := inv1.scalar
  let d2 := inv2.scalar
  let hJ1A2 : MatrixEquivalent (matrixMul j1 a2) (scaleIdentity d1) :=
    MatrixEquivalent.trans
      (matrixMul_respects j1 j1 a2 a1 (MatrixEquivalent.refl j1) (MatrixEquivalent.symm hA))
      inv1.left_identity
  let hLeftChain : MatrixEquivalent (matrixMul (matrixMul j1 a2) (matrixMul j2 b2))
      (scalarMul d1 (matrixMul j2 b2)) :=
    MatrixEquivalent.trans
      (matrixMul_respects _ _ _ _ hJ1A2 (MatrixEquivalent.refl _))
      (scaleIdentity_mul d1 (matrixMul j2 b2))
  let hRightMid : MatrixEquivalent (matrixMul j1 (matrixMul (matrixMul a2 j2) b2))
      (matrixMul j1 (matrixMul (scaleIdentity d2) b2)) :=
    matrixMul_respects j1 j1 _ _ (MatrixEquivalent.refl j1)
      (matrixMul_respects _ _ b2 b2 inv2.right_identity (MatrixEquivalent.refl b2))
  let hRightSwap : MatrixEquivalent (matrixMul j1 (matrixMul (scaleIdentity d2) b2))
      (matrixMul (matrixMul j1 (scaleIdentity d2)) b2) :=
    MatrixEquivalent.symm (matrixMul_assoc j1 (scaleIdentity d2) b2)
  let hJ1D2 : MatrixEquivalent (matrixMul j1 (scaleIdentity d2)) (matrixMul (scaleIdentity d2) j1) :=
    MatrixEquivalent.trans (matrixMul_scaleIdentity j1 d2) (MatrixEquivalent.symm (scaleIdentity_mul d2 j1))
  let hRightPull : MatrixEquivalent (matrixMul (matrixMul j1 (scaleIdentity d2)) b2)
      (scalarMul d2 (matrixMul j1 b1)) :=
    MatrixEquivalent.trans
      (matrixMul_respects _ _ b2 b1 hJ1D2 (MatrixEquivalent.symm hB))
      (MatrixEquivalent.trans (matrixMul_assoc (scaleIdentity d2) j1 b1)
        (scaleIdentity_mul d2 (matrixMul j1 b1)))
  let hRightChain : MatrixEquivalent (matrixMul j1 (matrixMul (matrixMul a2 j2) b2))
      (scalarMul d2 (matrixMul j1 b1)) :=
    MatrixEquivalent.trans hRightMid (MatrixEquivalent.trans hRightSwap hRightPull)
  let hAssoc : MatrixEquivalent (matrixMul (matrixMul j1 a2) (matrixMul j2 b2))
      (matrixMul j1 (matrixMul (matrixMul a2 j2) b2)) :=
    MatrixEquivalent.trans
      (matrixMul_assoc j1 a2 (matrixMul j2 b2))
      (matrixMul_respects j1 j1 _ _ (MatrixEquivalent.refl j1)
        (MatrixEquivalent.symm (matrixMul_assoc a2 j2 b2)))
  MatrixEquivalent.trans (MatrixEquivalent.symm hRightChain)
    (MatrixEquivalent.trans (MatrixEquivalent.symm hAssoc) hLeftChain)

/-- Scalar cancellation helper: from `d1 * o1 ≈ m1`, `d2 * o2 ≈ m2`, and `d2 * m1 ≈ d1 * m2`
with both `d1` and `d2` apart from zero, conclude `o1 ≈ o2`. -/
private def cancel_cross_products (d1 d2 o1 o2 m1 m2 : CoherentNamed)
    (hApart1 : Name.Basic.Named.Apart d1.name)
    (hApart2 : Name.Basic.Named.Apart d2.name)
    (hScale1 : NamedEquivalent (CoherentNamed.mul d1 o1).name m1.name)
    (hScale2 : NamedEquivalent (CoherentNamed.mul d2 o2).name m2.name)
    (hCross : NamedEquivalent (CoherentNamed.mul d2 m1).name (CoherentNamed.mul d1 m2).name) :
    NamedEquivalent o1.name o2.name :=
  let hD2D1 : NamedEquivalent
      (CoherentNamed.mul d2 (CoherentNamed.mul d1 o1)).name
      (CoherentNamed.mul d1 (CoherentNamed.mul d2 o2)).name :=
    NamedEquivalent.trans
      (Congruence.coherentMul_respects d2 d2 (CoherentNamed.mul d1 o1) m1
        (NamedEquivalent.refl d2.name) hScale1)
      (NamedEquivalent.trans hCross
        (NamedEquivalent.symm
          (Congruence.coherentMul_respects d1 d1 (CoherentNamed.mul d2 o2) m2
            (NamedEquivalent.refl d1.name) hScale2)))
  let hSwapD : NamedEquivalent
      (CoherentNamed.mul d1 (CoherentNamed.mul d2 o2)).name
      (CoherentNamed.mul d2 (CoherentNamed.mul d1 o2)).name :=
    NamedEquivalent.trans
      (NamedEquivalent.symm (Laws.coherentMul_assoc d1 d2 o2))
      (NamedEquivalent.trans
        (Congruence.coherentMul_respects (CoherentNamed.mul d1 d2) (CoherentNamed.mul d2 d1) o2 o2
          (Laws.coherentMul_comm d1 d2) (NamedEquivalent.refl o2.name))
        (Laws.coherentMul_assoc d2 d1 o2))
  let hCancelD2 : NamedEquivalent (CoherentNamed.mul d1 o1).name (CoherentNamed.mul d1 o2).name :=
    coherentMul_cancel_left d2 (CoherentNamed.mul d1 o1) (CoherentNamed.mul d1 o2) hApart2
      (NamedEquivalent.trans hD2D1 hSwapD)
  coherentMul_cancel_left d1 o1 o2 hApart1 hCancelD2

/-- Entrywise equivalence of unnormalized period matrices `(A₁, B₁) ≈ (A₂, B₂)` implies
entrywise equivalence of normalized period matrices `normalize A₁ B₁ inv₁ ≈ normalize A₂ B₂ inv₂`,
for ANY two valid `ScaledInverseCertificate`s (e.g., direct observed ball clearance vs surface coercivity). -/
public def normalize_equivalent {size : Nat}
    (a1 b1 a2 b2 : NamedMatrix size)
    (hA : MatrixEquivalent a1 a2) (hB : MatrixEquivalent b1 b2)
    (inv1 : ScaledInverseCertificate a1) (inv2 : ScaledInverseCertificate a2) :
    MatrixEquivalent (normalize a1 b1 inv1) (normalize a2 b2 inv2) := fun row column => by
  have hCross := normalize_cross_identity a1 b1 a2 b2 hA hB inv1 inv2 row column
  rw [scalarMul_apply, scalarMul_apply] at hCross
  have hScale1 : NamedEquivalent
      (CoherentNamed.mul inv1.scalar (normalize a1 b1 inv1 row column)).name
      (matrixMul inv1.adjugate b1 row column).name := by
    rw [normalize_apply a1 b1 inv1 row column, inverseScalar]
    exact mul_left_cancel_reciprocal (matrixMul inv1.adjugate b1 row column) inv1.scalar inv1.scalarApart
  have hScale2 : NamedEquivalent
      (CoherentNamed.mul inv2.scalar (normalize a2 b2 inv2 row column)).name
      (matrixMul inv2.adjugate b2 row column).name := by
    rw [normalize_apply a2 b2 inv2 row column, inverseScalar]
    exact mul_left_cancel_reciprocal (matrixMul inv2.adjugate b2 row column) inv2.scalar inv2.scalarApart
  exact cancel_cross_products inv1.scalar inv2.scalar
    (normalize a1 b1 inv1 row column) (normalize a2 b2 inv2 row column)
    (matrixMul inv1.adjugate b1 row column) (matrixMul inv2.adjugate b2 row column)
    inv1.scalarApart inv2.scalarApart hScale1 hScale2 hCross

/-- Equivalence to any `PeriodTheorem.Result curve`: if `(fastA, fastB)` are entrywise equivalent
to `result.periodData.{aMatrix, bMatrix}` and `fastInv` certifies invertibility of `fastA`
(e.g. via `scalarTailSeparationAt?`), then `normalize fastA fastB fastInv.toScaledInverseCertificate`
is entrywise equivalent to `result.omega`. -/
public def fastOmega_equivalent_result {genus : Nat}
    {curve : HyperellipticCurve genus}
    (result : PeriodTheorem.Result curve)
    (fastA fastB : NamedMatrix genus)
    (hA : MatrixEquivalent fastA result.periodData.aMatrix)
    (hB : MatrixEquivalent fastB result.periodData.bMatrix)
    (fastInv : ScalarTailSeparationCertificate fastA) :
    MatrixEquivalent
      (normalize fastA fastB fastInv.toScaledInverseCertificate)
      result.omega := fun row column => by
  have hEquiv := normalize_equivalent fastA fastB
    result.periodData.aMatrix result.periodData.bMatrix
    hA hB fastInv.toScaledInverseCertificate result.analytic.normalized.aInverse row column
  have hOmegaEq : result.omega row column =
      (normalize result.periodData.aMatrix result.periodData.bMatrix
        result.analytic.normalized.aInverse) row column := by
    rw [PeriodTheorem.Result.omega, result.normalization.omega_readback row column]
    rfl
  rw [hOmegaEq]
  exact hEquiv

/-- Direct specialization to `PeriodTheorem.riemann_period_theorem curve`: any fast period matrices
equivalent to `(riemann_period_theorem curve).periodData.{aMatrix, bMatrix}` produce a fast
normalized period matrix entrywise equivalent to `(riemann_period_theorem curve).omega`. -/
public def fastOmega_equivalent_riemann_period_theorem {genus : Nat}
    (curve : HyperellipticCurve genus)
    (fastA fastB : NamedMatrix genus)
    (hA : MatrixEquivalent fastA (PeriodTheorem.riemann_period_theorem curve).periodData.aMatrix)
    (hB : MatrixEquivalent fastB (PeriodTheorem.riemann_period_theorem curve).periodData.bMatrix)
    (fastInv : ScalarTailSeparationCertificate fastA) :
    MatrixEquivalent
      (normalize fastA fastB fastInv.toScaledInverseCertificate)
      (PeriodTheorem.riemann_period_theorem curve).omega :=
  fastOmega_equivalent_result (PeriodTheorem.riemann_period_theorem curve) fastA fastB hA hB fastInv

/-- Symmetry of the fast normalized period matrix transported directly from `result.omega_symmetric`. -/
public def fastOmega_symmetric_of_result {genus : Nat}
    {curve : HyperellipticCurve genus}
    (result : PeriodTheorem.Result curve)
    (fastA fastB : NamedMatrix genus)
    (hA : MatrixEquivalent fastA result.periodData.aMatrix)
    (hB : MatrixEquivalent fastB result.periodData.bMatrix)
    (fastInv : ScalarTailSeparationCertificate fastA)
    (row column : Fin genus) :
    NamedEquivalent
      (normalize fastA fastB fastInv.toScaledInverseCertificate row column).name
      (normalize fastA fastB fastInv.toScaledInverseCertificate column row).name :=
  let hEq := fastOmega_equivalent_result result fastA fastB hA hB fastInv
  NamedEquivalent.trans (hEq row column)
    (NamedEquivalent.trans (result.omega_symmetric row column) (NamedEquivalent.symm (hEq column row)))

end Purelib.Curves.Hyperelliptic.Periods.FastPeriodEquivalence
