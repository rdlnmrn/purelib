module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.SturmMesh.Clearance
public import Purelib.LinearAlgebra.SpectralFlow.Crossings.HigherOrder
import Purelib.Polynomial.Dense.Rational.Roots.Extension
import Purelib.Polynomial.Dense.Rational.Linear.Translated
import Purelib.Data.Gaussian.Power
import Purelib.Tactic.Ring

/-! Algebraic regularity of the determinant in polynomial Schur crossing certificates. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Crossings

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Galois
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul)
open Purelib.Data.Gaussian.Power (normSq_pow)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Conjugation (rationalNormPolynomial eval_rationalNormPolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Roots (eval_over_of_eq_on_interval eval_power_over)
open Clusters (realEventPolynomial realEventPolynomial_eval)

/-- The quadrance identity for one rational Schur step holds at any ordered algebraic parameter.
All matrix determinants are evaluated in the original real event polynomials. -/
theorem schur_identity_at_root {n k d m : Nat} (p : RawPiece n) (red : RawPiece k) (comp : RawPiece d)
    (scalar factor : Poly) {q : CoordinatePolynomial} {c : Interval.Proper.Cell}
    (r : RationalOrderedRoot q c.interval.lower c.interval.upper)
    (identity : ∀ t, c.interval.Contains t →
      (scalar.eval ⟨t, 0⟩) ^ k * scalarDeterminant n (p.eval t) =
        (factor.eval ⟨t, 0⟩) ^ m * scalarDeterminant k (red.eval t) * scalarDeterminant d (comp.eval t)) :
    let ev := fun f => evalPolyRing r.embedding.ringMap f r.point
    ev (rationalNormPolynomial scalar) ^ k * ev (realEventPolynomial p) =
      ev (rationalNormPolynomial factor) ^ m * ev (realEventPolynomial red) * ev (realEventPolynomial comp) := by
  let a := Power.power (rationalNormPolynomial scalar) k * realEventPolynomial p
  let b := Power.power (rationalNormPolynomial factor) m * realEventPolynomial red * realEventPolynomial comp
  have eq := eval_over_of_eq_on_interval (p := a) (q := b) r.embedding.ringMap c.proper (fun t l u => by
    unfold a b
    simp only [DensePolynomial.eval_mul, Power.eval_power, eval_rationalNormPolynomial, realEventPolynomial_eval]
    have norm := congrArg normSq (identity t ⟨l.le, u.le⟩)
    simpa only [normSq_mul, normSq_pow] using norm) r.point
  unfold a b at eq
  simpa only [evalPolyRing_mul charZero_rational, eval_power_over] using eq

/-- At a point where the crossing factor is regular, every layer of a peeled model is regular,
including its original determinant. -/
theorem PeeledCrossingModel.regular_at_root {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p}
    {l u : Rational} {ord : l ≤ u} {factor : Poly} {real : IsRealPoly factor} {rising : Bool} {signs : _}
    (model : PeeledCrossingModel p h l u ord factor real rising signs)
    {q : CoordinatePolynomial} {c : Interval.Proper.Cell} (nz : q.isZero = false)
    (r : RationalOrderedRoot q c.interval.lower c.interval.upper) (fits : l ≤ c.interval.lower ∧ c.interval.upper ≤ u)
    (reg : evalPolyRing r.embedding.ringMap (rationalNormPolynomial factor) r.point ≠ 0) :
    evalPolyRing r.embedding.ringMap (realEventPolynomial p) r.point ≠ 0 := by
  induction model with
  | clear cert => exact cert.determinant_regular_at_root fits nz r
  | @peel n p h l u ord f real rising signs step rest ih =>
    let red : RawPiece step.schur.multiplicity := ⟨p.start, p.stop, step.reduced⟩
    let comp : RawPiece step.schur.complement :=
      ⟨p.start, p.stop, blockBB (polyPermute step.schur.bijection p.entries)⟩
    have identity := schur_identity_at_root p red comp step.schur.invData.scalar f r
      (m := step.order * step.schur.multiplicity) (fun t ti => by
        have pos := step.scalarPos.pos_at t ⟨fits.1.trans ti.1, ti.2.trans fits.2⟩
        have sn : step.schur.invData.scalar.eval ⟨t, 0⟩ ≠ 0 := fun z => pos.ne' (congrArg Canonical.re z)
        exact eval_determinant_pow_factor step.schur.bijection step.schur.dim_eq p.entries step.schur.invData
          step.schur.invProducts step.exactDiv _ sn)
    intro zero
    dsimp only at identity
    rw [zero, mul_zero] at identity
    exact ExplicitField.mul_ne_zero (ExplicitField.mul_ne_zero (ExplicitField.pow_ne_zero_of_ne_zero reg _)
      (ih fits reg)) (step.schur.complementClear.determinant_regular_at_root fits nz r) identity.symm

/-- On a certified join side the only possible algebraic determinant root is the rational join parameter itself. -/
theorem JoinCrossingSide.point_eq_of_root {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p}
    {split : JoinBlockSplit n} {atJoin l u : Rational} {ord : l ≤ u}
    (side : JoinCrossingSide p h split atJoin l u ord) {c : Interval.Proper.Cell}
    (fits : l ≤ c.interval.lower ∧ c.interval.upper ≤ u) (nz : (realEventPolynomial p).isZero = false)
    (r : RationalOrderedRoot (realEventPolynomial p) c.interval.lower c.interval.upper) :
    r.point = r.embedding.ringMap.toFun atJoin := by
  let red : RawPiece split.multiplicity := ⟨p.start, p.stop, side.reduced⟩
  let comp : RawPiece split.complement := ⟨p.start, p.stop, blockBB (polyPermute split.bijection p.entries)⟩
  let f := linearRealFactor atJoin
  have identity := schur_identity_at_root p red comp side.invData.scalar f r (m := split.multiplicity)
    (fun t ti => side.determinant_factor t ⟨fits.1.trans ti.1, ti.2.trans fits.2⟩)
  dsimp only at identity
  rw [show evalPolyRing r.embedding.ringMap (realEventPolynomial p) r.point = 0 from r.is_root, mul_zero] at identity
  let lin := Purelib.Polynomial.Dense.Rational.Linear.Translated.affineVariable atJoin
  have eq (t : Rational) : (rationalNormPolynomial f).eval t = (lin * lin).eval t := by
    rw [eval_rationalNormPolynomial, DensePolynomial.eval_mul,
      show lin.eval t = t - atJoin from Purelib.Polynomial.Dense.Rational.Linear.Translated.affineVariable_eval _ _,
      show f.eval ⟨t, 0⟩ = _ from eval_linearRealFactor atJoin ⟨t, 0⟩,
      Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical]
    change (t - atJoin) * (t - atJoin) + (0 - 0) * (0 - 0) = _
    ring1
  by_cases same : r.point = r.embedding.ringMap.toFun atJoin
  · exact same
  · have reg : evalPolyRing r.embedding.ringMap lin r.point ≠ 0 := by
      rw [show evalPolyRing r.embedding.ringMap lin r.point = _ from
        Purelib.Polynomial.Dense.Rational.Roots.eval_affine r.embedding.ringMap atJoin r.point]
      exact fun z => same (Purelib.Algebra.Group.eq_of_sub_eq_zero z)
    have factor : evalPolyRing r.embedding.ringMap (rationalNormPolynomial f) r.point ≠ 0 := by
      rw [evalPolyRing_eval_congr charZero_rational r.embedding.ringMap r.point eq, evalPolyRing_mul charZero_rational]
      exact ExplicitField.mul_ne_zero reg reg
    exact (ExplicitField.mul_ne_zero
      (ExplicitField.mul_ne_zero (ExplicitField.pow_ne_zero_of_ne_zero factor _)
        (side.reducedClear.determinant_regular_at_root fits nz r))
      (side.complementClear.determinant_regular_at_root fits nz r) identity.symm).elim

end Purelib.LinearAlgebra.SpectralFlow.Crossings

end
