module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.Embedding
public import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Group.Negation
public import Purelib.Curves.Elliptic.Weierstrass
public import Purelib.Curves.Elliptic.GroupLaw
import Purelib.Curves.Elliptic.Associativity
import Purelib.Curves.Elliptic.Isomorphism
public import Purelib.Geometry.Projective.Plane.Basic
public import Purelib.Geometry.Projective.Plane.Conic
import Purelib.Geometry.Projective.Plane.Parametrization
public import Purelib.Geometry.Poncelet.Flags
public import Purelib.Geometry.Poncelet.PencilCubic
public import Purelib.Geometry.Poncelet.Biquadratic
import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Tactic.Ring

/-!
# Poncelet translation theorem and Poncelet's Closure Theorem (Porism)

Proves the pure algebraic involution laws `toElliptic (f.sigma2) = -Q_R - toElliptic f` and
`toElliptic (f.sigma1) = -(Q_R + Q_1) - toElliptic f` on `BiqChart K` (via collinearity and the
parabolic 4-point lemma on `WeierstrassCurve K`), deduces the exact translation law
`toElliptic (f.step) = toElliptic f + Q_1`, and lifts it along the exact scaling isomorphism
to the intrinsic pencil curve `pencilCurve C D` to prove **Poncelet's Closure Theorem (Porism)**
over any explicit field `K` (`2 ≠ 0`) and arbitrary field extensions `L / K`.
-/

namespace Purelib.Geometry.Poncelet

open Purelib.Algebra.Field (ExplicitField Embedding)
open Purelib.Curves.Elliptic (WeierstrassCurve Point cubicDisc)
open Purelib.Geometry.Projective.Plane
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vec3

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

variable {K : Type*} [ExplicitField K]

/-! ## Helper Vieta relations for `quadOtherRoot` -/

/-- Helper: `(4 : K) ≠ 0` from `(2 : K) ≠ 0`. -/
private theorem four_ne_zero (hTwo : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h22 := ExplicitField.mul_ne_zero hTwo hTwo
  rwa [show (2 : K) * 2 = 4 by ring1] at h22

/-- Helper: `(1 : K) ≠ 0` from `(2 : K) ≠ 0`. -/
private theorem one_ne_zero (hTwo : (2 : K) ≠ 0) : (1 : K) ≠ 0 := fun h =>
  hTwo (by calc (2 : K) = 1 + 1 := by ring1
    _ = 0 + 0 := by rw [h]
    _ = 0 := by ring1)

/-- Affine Vieta relations for `quadOtherRoot A B C` when `A ≠ 0` and both roots have `u1 ≠ 0`
(expressed in affine coordinate `t = u0 / u1`). -/
private theorem quadOtherRoot_vieta_div1 [DecidableEq K] {A B C : K} (hA : A ≠ 0)
    (hNZ : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) (p : P1Point K)
    (hRoot : A * p.u0 ^ 2 + B * p.u0 * p.u1 + C * p.u1 ^ 2 = 0) :
    let q := quadOtherRoot A B C hNZ p hRoot
    p.u1 ≠ 0 ∧ q.u1 ≠ 0 ∧
      (p.u0 / p.u1) + (q.u0 / q.u1) = -(B / A) ∧
      (p.u0 / p.u1) * (q.u0 / q.u1) = C / A := by
  have hp1 : p.u1 ≠ 0 := by
    intro hp1
    have hp0 : p.u0 ≠ 0 := by
      rcases p.nonzero with h0 | h1
      · exact h0
      · exact False.elim (h1 hp1)
    rw [hp1] at hRoot
    have h0 : A * p.u0 ^ 2 = 0 := by
      calc A * p.u0 ^ 2 = A * p.u0 ^ 2 + B * p.u0 * 0 + C * 0 ^ 2 := by ring1
        _ = 0 := hRoot
    exact hA (ExplicitField.eq_zero_of_mul_eq_zero_right (ExplicitField.square_nonzero_of_nonzero hp0) h0)
  set q := quadOtherRoot A B C hNZ p hRoot
  have hqRoot : A * q.u0 ^ 2 + B * q.u0 * q.u1 + C * q.u1 ^ 2 = 0 := quadOtherRoot_root A B C hNZ p hRoot
  have hq1 : q.u1 ≠ 0 := by
    intro hq1
    have hq0 : q.u0 ≠ 0 := by
      rcases q.nonzero with h0 | h1
      · exact h0
      · exact False.elim (h1 hq1)
    rw [hq1] at hqRoot
    have h0 : A * q.u0 ^ 2 = 0 := by
      calc A * q.u0 ^ 2 = A * q.u0 ^ 2 + B * q.u0 * 0 + C * 0 ^ 2 := by ring1
        _ = 0 := hqRoot
    exact hA (ExplicitField.eq_zero_of_mul_eq_zero_right (ExplicitField.square_nonzero_of_nonzero hq0) h0)
  refine ⟨hp1, hq1, ?_, ?_⟩
  · -- Show A * (t1 + t2) = -B by unfolding quadOtherRoot on p.u0 ≠ 0 vs p.u0 = 0!
    have hSum : A * (p.u0 / p.u1 + q.u0 / q.u1) = -B := by
      dsimp only [q, quadOtherRoot] at hq1 ⊢
      by_cases hp0 : p.u0 ≠ 0
      · rw [dite_eq_left hp0] at hq1 ⊢
        dsimp only at hq1 ⊢
        have hDen : p.u1 * (B * p.u0 + C * p.u1) ≠ 0 := ExplicitField.mul_ne_zero hp1 hq1
        apply ExplicitField.eq_of_mul_eq_mul_right hDen
        have h1 : p.u0 / p.u1 * p.u1 = p.u0 := ExplicitField.div_mul_cancel _ hp1
        have h2 : -(C * p.u0) / (B * p.u0 + C * p.u1) * (B * p.u0 + C * p.u1) = -(C * p.u0) :=
          ExplicitField.div_mul_cancel _ hq1
        calc A * (p.u0 / p.u1 + -(C * p.u0) / (B * p.u0 + C * p.u1)) * (p.u1 * (B * p.u0 + C * p.u1))
            = A * (p.u0 / p.u1 * p.u1) * (B * p.u0 + C * p.u1) +
              A * (-(C * p.u0) / (B * p.u0 + C * p.u1) * (B * p.u0 + C * p.u1)) * p.u1 := by ring1
          _ = A * p.u0 * (B * p.u0 + C * p.u1) + A * -(C * p.u0) * p.u1 := by rw [h1, h2]
          _ = B * (A * p.u0 ^ 2 + B * p.u0 * p.u1 + C * p.u1 ^ 2) -
                B * (p.u1 * (B * p.u0 + C * p.u1)) := by ring1
          _ = B * 0 - B * (p.u1 * (B * p.u0 + C * p.u1)) := by rw [hRoot]
          _ = -B * (p.u1 * (B * p.u0 + C * p.u1)) := by ring1
      · rw [dite_eq_right hp0] at hq1 ⊢
        dsimp only at hq1 ⊢
        have hp0z : p.u0 = 0 := by
          by_cases h0 : p.u0 = 0
          · exact h0
          · exact False.elim (hp0 h0)
        rw [hp0z, show (0 : K) / p.u1 = 0 by rw [ExplicitField.div_eq_mul_inv]; ring1]
        have h2 : B / -A * -A = B := ExplicitField.div_mul_cancel _ hq1
        calc A * (0 + B / -A) = -(B / -A * -A) := by ring1
          _ = -B := by rw [h2]
    apply ExplicitField.eq_of_mul_eq_mul_left hA
    rw [hSum]
    calc -B = -(B / A * A) := by rw [ExplicitField.div_mul_cancel _ hA]
      _ = A * -(B / A) := by ring1
  · have hProd : A * ((p.u0 / p.u1) * (q.u0 / q.u1)) = C := by
      dsimp only [q, quadOtherRoot] at hq1 ⊢
      by_cases hp0 : p.u0 ≠ 0
      · rw [dite_eq_left hp0] at hq1 ⊢
        dsimp only at hq1 ⊢
        have hDen : p.u1 * (B * p.u0 + C * p.u1) ≠ 0 := ExplicitField.mul_ne_zero hp1 hq1
        apply ExplicitField.eq_of_mul_eq_mul_right hDen
        have h1 : p.u0 / p.u1 * p.u1 = p.u0 := ExplicitField.div_mul_cancel _ hp1
        have h2 : -(C * p.u0) / (B * p.u0 + C * p.u1) * (B * p.u0 + C * p.u1) = -(C * p.u0) :=
          ExplicitField.div_mul_cancel _ hq1
        calc A * (p.u0 / p.u1 * (-(C * p.u0) / (B * p.u0 + C * p.u1))) * (p.u1 * (B * p.u0 + C * p.u1))
            = A * (p.u0 / p.u1 * p.u1) *
                (-(C * p.u0) / (B * p.u0 + C * p.u1) * (B * p.u0 + C * p.u1)) := by ring1
          _ = A * p.u0 * -(C * p.u0) := by rw [h1, h2]
          _ = C * (p.u1 * (B * p.u0 + C * p.u1)) -
                C * (A * p.u0 ^ 2 + B * p.u0 * p.u1 + C * p.u1 ^ 2) := by ring1
          _ = C * (p.u1 * (B * p.u0 + C * p.u1)) - C * 0 := by rw [hRoot]
          _ = C * (p.u1 * (B * p.u0 + C * p.u1)) := by ring1
      · rw [dite_eq_right hp0] at hq1 ⊢
        dsimp only at hq1 ⊢
        have hp0z : p.u0 = 0 := by
          by_cases h0 : p.u0 = 0
          · exact h0
          · exact False.elim (hp0 h0)
        rw [hp0z] at hRoot ⊢
        have hC0 : C * p.u1 ^ 2 = 0 := by
          calc C * p.u1 ^ 2 = A * 0 ^ 2 + B * 0 * p.u1 + C * p.u1 ^ 2 := by ring1
            _ = 0 := hRoot
        have hC : C = 0 :=
          ExplicitField.eq_zero_of_mul_eq_zero_right (ExplicitField.square_nonzero_of_nonzero hp1) hC0
        rw [hC, show (0 : K) / p.u1 = 0 by rw [ExplicitField.div_eq_mul_inv]; ring1]; ring1
    apply ExplicitField.eq_of_mul_eq_mul_left hA
    rw [hProd]
    calc C = C / A * A := (ExplicitField.div_mul_cancel _ hA).symm
      _ = A * (C / A) := by ring1

/-- Affine Vieta relations for `quadOtherRoot A B C` when `C ≠ 0` and both roots have `u0 ≠ 0`
(expressed in reciprocal affine coordinate `Z = u1 / u0`). -/
private theorem quadOtherRoot_vieta_div0 [DecidableEq K] {A B C : K} (hC : C ≠ 0)
    (hNZ : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) (p : P1Point K)
    (hRoot : A * p.u0 ^ 2 + B * p.u0 * p.u1 + C * p.u1 ^ 2 = 0) :
    let q := quadOtherRoot A B C hNZ p hRoot
    p.u0 ≠ 0 ∧ q.u0 ≠ 0 ∧
      C * ((p.u1 / p.u0) + (q.u1 / q.u0)) = -B ∧
      C * ((p.u1 / p.u0) * (q.u1 / q.u0)) = A := by
  have hp0 : p.u0 ≠ 0 := by
    intro hp0
    have hp1 : p.u1 ≠ 0 := by
      rcases p.nonzero with h0 | h1
      · exact False.elim (h0 hp0)
      · exact h1
    rw [hp0] at hRoot
    have h0 : C * p.u1 ^ 2 = 0 := by
      calc C * p.u1 ^ 2 = A * 0 ^ 2 + B * 0 * p.u1 + C * p.u1 ^ 2 := by ring1
        _ = 0 := hRoot
    exact hC (ExplicitField.eq_zero_of_mul_eq_zero_right (ExplicitField.square_nonzero_of_nonzero hp1) h0)
  set q := quadOtherRoot A B C hNZ p hRoot
  have hqEq : q.u0 = -(C * p.u0) ∧ q.u1 = B * p.u0 + C * p.u1 := by
    dsimp only [q, quadOtherRoot]
    rw [dite_eq_left hp0]; exact ⟨rfl, rfl⟩
  have hq0 : q.u0 ≠ 0 := by
    rw [hqEq.1]; exact ExplicitField.neg_ne_zero_of_ne_zero (ExplicitField.mul_ne_zero hC hp0)
  refine ⟨hp0, hq0, ?_, ?_⟩
  · have hDen : p.u0 * q.u0 ≠ 0 := ExplicitField.mul_ne_zero hp0 hq0
    apply ExplicitField.eq_of_mul_eq_mul_right hDen
    have h1 : p.u1 / p.u0 * p.u0 = p.u1 := ExplicitField.div_mul_cancel _ hp0
    have h2 : q.u1 / q.u0 * q.u0 = q.u1 := ExplicitField.div_mul_cancel _ hq0
    calc C * (p.u1 / p.u0 + q.u1 / q.u0) * (p.u0 * q.u0)
        = C * (p.u1 / p.u0 * p.u0) * q.u0 + C * (q.u1 / q.u0 * q.u0) * p.u0 := by ring1
      _ = C * p.u1 * -(C * p.u0) + C * (B * p.u0 + C * p.u1) * p.u0 := by rw [h1, h2, hqEq.1, hqEq.2]
      _ = -B * (p.u0 * -(C * p.u0)) := by ring1
      _ = -B * (p.u0 * q.u0) := by rw [hqEq.1]
  · have hDen : p.u0 * q.u0 ≠ 0 := ExplicitField.mul_ne_zero hp0 hq0
    apply ExplicitField.eq_of_mul_eq_mul_right hDen
    have h1 : p.u1 / p.u0 * p.u0 = p.u1 := ExplicitField.div_mul_cancel _ hp0
    have h2 : q.u1 / q.u0 * q.u0 = q.u1 := ExplicitField.div_mul_cancel _ hq0
    calc C * (p.u1 / p.u0 * (q.u1 / q.u0)) * (p.u0 * q.u0)
        = C * (p.u1 / p.u0 * p.u0) * (q.u1 / q.u0 * q.u0) := by ring1
      _ = C * p.u1 * (B * p.u0 + C * p.u1) := by rw [h1, h2, hqEq.2]
      _ = C * (A * p.u0 ^ 2 + B * p.u0 * p.u1 + C * p.u1 ^ 2) + A * (p.u0 * -(C * p.u0)) := by ring1
      _ = C * 0 + A * (p.u0 * q.u0) := by rw [hRoot, hqEq.1]
      _ = A * (p.u0 * q.u0) := by ring1

/-! ## Pure algebraic involution laws on `BiqChart K` -/

namespace BiqChart

/-- Core generic-branch line-collinearity lemma for `σ₂`: if `(Zc, sc₁)` and `(Zc, sc₂)` are the
two `sc`-roots on the chart curve at fixed `Zc`, then `biqQR`, `P(Zc, sc₁)`, and `P(Zc, sc₂)` are
collinear on `ch.biqCurve`, giving `P(Zc, sc₂) = (-biqQR) - P(Zc, sc₁)`. -/
private theorem generic_line_sigma2 [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K)
    (ha0 : ch.a0 ≠ 0) (Zc sc1 sc2 : K)
    (hSum : sc1 + sc2 = -(ch.a2 + ch.a1 * Zc + ch.a0 * Zc ^ 2))
    (hProd : sc1 * sc2 = ch.b2 * Zc + ch.b1 * Zc ^ 2 + ch.b0 * Zc ^ 3) :
    let c3 := ch.a0 ^ 2
    let d3 := ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1
    let c2 := ch.a0 * ch.a1 - 2 * ch.b0
    let d2 := ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0
    let S1 := ch.a0 * sc1 + ch.b0 * Zc
    let S2 := ch.a0 * sc2 + ch.b0 * Zc
    let X1 := -(c3 * S1)
    let Y1 := c3 * ((c3 * S1 + d3) * Zc) + (-c2 * X1 + c3 * d2) / 2
    let X2 := -(c3 * S2)
    let Y2 := c3 * ((c3 * S2 + d3) * Zc) + (-c2 * X2 + c3 * d2) / 2
    ∀ (hOn1 : Y1 ^ 2 = (ch.biqCurve hTwo).evalCubic X1)
      (hOn2 : Y2 ^ 2 = (ch.biqCurve hTwo).evalCubic X2),
      Point.affine X2 Y2 hOn2 = Point.add (ch.biqQR hTwo).neg (Point.affine X1 Y1 hOn1).neg := by
  intro c3 d3 c2 d2 S1 S2 X1 Y1 X2 Y2 hOn1 hOn2
  have h4 := four_ne_zero hTwo
  rcases ch.biqCurve_eq_generic hTwo ha0 with ⟨hB2, hB4, _, _⟩
  let lam := -(c3 * Zc) - c2 / 2
  let nu := c3 * d3 * Zc + c3 * d2 / 2
  have hQRDef : ∃ hOnQR, ch.biqQR hTwo = Point.affine d3 ((-c2 * d3 + c3 * d2) / 2) hOnQR := by
    unfold biqQR; rw [dite_eq_left ha0]; exact ⟨_, rfl⟩
  rcases hQRDef with ⟨hOnQR, hQREq⟩
  have hSumAdd : Point.add (Point.affine d3 ((-c2 * d3 + c3 * d2) / 2) hOnQR)
      (Point.affine X1 Y1 hOn1) = (Point.affine X2 Y2 hOn2).neg := by
    apply Point.add_eq_neg_of_line_factor hTwo (lam := lam) (nu := nu)
    · dsimp only [lam, nu]
      rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
    · dsimp only [lam, nu, Y1, X1]
      rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
    · dsimp only [lam, nu, Y2, X2]
      rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
    · rw [hB2]
      apply ExplicitField.eq_of_mul_eq_mul_right h4
      have h2m : c2 / 2 * 2 = c2 := ExplicitField.div_mul_cancel _ hTwo
      have h4m : c2 ^ 2 / 4 * 4 = c2 ^ 2 := ExplicitField.div_mul_cancel _ h4
      calc (d3 + X1 + X2) * 4
          = 4 * d3 - 4 * c3 * (ch.a0 * (sc1 + sc2) + 2 * ch.b0 * Zc) := by dsimp only [X1, X2, S1, S2]; ring1
        _ = 4 * d3 - 4 * c3 * (ch.a0 * -(ch.a2 + ch.a1 * Zc + ch.a0 * Zc ^ 2) + 2 * ch.b0 * Zc) := by
              rw [hSum]
        _ = (4 * c3 ^ 2 * Zc ^ 2 + 4 * c3 * Zc * (c2 / 2 * 2) + (c2 / 2 * 2) ^ 2) -
              (-d3 - ch.a0 * ch.a2 * c3) * 4 - (c2 ^ 2 / 4 * 4) := by
              rw [h2m, h4m]; dsimp only [c3, d3, c2]; ring1
        _ = (lam ^ 2 - (-d3 - ch.a0 * ch.a2 * c3 + c2 ^ 2 / 4)) * 4 := by dsimp only [lam]; ring1
    · rw [hB4]
      apply ExplicitField.eq_of_mul_eq_mul_right hTwo
      have h2m : c2 / 2 * 2 = c2 := ExplicitField.div_mul_cancel _ hTwo
      have h2d : c3 * d2 / 2 * 2 = c3 * d2 := ExplicitField.div_mul_cancel _ hTwo
      have h2b4 : c2 * c3 * d2 / 2 * 2 = c2 * c3 * d2 := ExplicitField.div_mul_cancel _ hTwo
      calc (d3 * X1 + X1 * X2 + X2 * d3) * 2
          = -2 * d3 * c3 * (ch.a0 * (sc1 + sc2) + 2 * ch.b0 * Zc) +
            2 * c3 ^ 2 * (ch.a0 ^ 2 * (sc1 * sc2) + ch.a0 * ch.b0 * Zc * (sc1 + sc2) + ch.b0 ^ 2 * Zc ^ 2) := by
              dsimp only [X1, X2, S1, S2]; ring1
        _ = -2 * d3 * c3 * (ch.a0 * -(ch.a2 + ch.a1 * Zc + ch.a0 * Zc ^ 2) + 2 * ch.b0 * Zc) +
            2 * c3 ^ 2 * (ch.a0 ^ 2 * (ch.b2 * Zc + ch.b1 * Zc ^ 2 + ch.b0 * Zc ^ 3) +
              ch.a0 * ch.b0 * Zc * -(ch.a2 + ch.a1 * Zc + ch.a0 * Zc ^ 2) + ch.b0 ^ 2 * Zc ^ 2) := by
              rw [hSum, hProd]
        _ = 2 * d3 * (ch.a0 * ch.a2) * c3 - (c2 * c3 * d2 / 2 * 2) +
              4 * c3 ^ 2 * d3 * Zc ^ 2 + 2 * c3 * Zc * (c3 * d2 / 2 * 2) +
              2 * c3 * d3 * Zc * (c2 / 2 * 2) + (c2 / 2 * 2) * (c3 * d2 / 2 * 2) := by
              rw [h2m, h2d, h2b4]; dsimp only [c3, d3, c2, d2]; ring1
        _ = (d3 * (ch.a0 * ch.a2) * c3 - c2 * c3 * d2 / 2 - 2 * lam * nu) * 2 := by
              dsimp only [lam, nu]; ring1
  -- Negate both sides using Point.neg_add!
  rw [hQREq, ← Point.neg_add, hSumAdd, Point.neg_neg]

/-- **Second involution law (`σ₂`)**: on any aligned biquadratic chart `ch`,
`toElliptic (f.sigma2) = (-Q_R) - toElliptic f`. -/
theorem toElliptic_sigma2 [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K)
    (f : BiqFlag ch.mat) :
    ch.toElliptic hTwo (f.sigma2 ch.mat_det_ne_zero) =
      Point.add (ch.biqQR hTwo).neg (ch.toElliptic hTwo f).neg := by
  set f' := f.sigma2 ch.mat_det_ne_zero
  have huEq : f'.u = f.u := rfl
  -- Compute v = ch.mat.mulVec f.u.veronese explicitly:
  set v := ch.mat.mulVec f.u.veronese
  have hvEq : v = ⟨f.u.u0 * f.u.u1,
      ch.a2 * f.u.u0 ^ 2 + ch.a1 * f.u.u0 * f.u.u1 + ch.a0 * f.u.u1 ^ 2,
      ch.b2 * f.u.u0 ^ 2 + ch.b1 * f.u.u0 * f.u.u1 + ch.b0 * f.u.u1 ^ 2⟩ := by
    unfold v mat P1Point.veronese Mat3.mulVec
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  have hDetHt := ch.detHt_ne_zero
  by_cases ha0 : ch.a0 ≠ 0
  · -- Generic branch: a₀ ≠ 0
    by_cases hu0 : f.u.u0 = 0
    · -- Subcase u0 = 0: u = [0:1], v = (0, a0 u1², b0 u1²), roots are [1:0] and [-b0:a0]!
      have hu1 : f.u.u1 ≠ 0 := by
        rcases f.u.nonzero with h0 | h1
        · exact False.elim (h0 hu0)
        · exact h1
      have hvt : v.t = 0 := by rw [hvEq, hu0]; ring1
      have hvr : v.r = ch.a0 * f.u.u1 ^ 2 := by rw [hvEq, hu0]; ring1
      have hvs : v.s = ch.b0 * f.u.u1 ^ 2 := by rw [hvEq, hu0]; ring1
      have hvrNe : v.r ≠ 0 := by
        rw [hvr]; exact ExplicitField.mul_ne_zero ha0 (ExplicitField.square_nonzero_of_nonzero hu1)
      by_cases hs1 : f.s.u1 = 0
      · -- f = σ₁(q₀) → .zero; f' has s'1 ≠ 0, u0 = 0 → -Q_R!
        have hs0 : f.s.u0 ≠ 0 := by
          rcases f.s.nonzero with h0 | h1
          · exact h0
          · exact False.elim (h1 hs1)
        have hs1' : f'.s.u1 ≠ 0 := by
          unfold f' BiqFlag.sigma2 quadOtherRoot; dsimp only
          rw [dite_eq_left hs0]; dsimp only
          rw [hs1, mul_zero, add_zero]
          exact ExplicitField.mul_ne_zero hvrNe hs0
        have hu0f' : f'.u.u0 = 0 := hu0
        unfold toElliptic
        rw [dite_eq_left ha0, dite_eq_left ha0, dite_eq_right hs1', dite_eq_left hu0f',
          dite_eq_left hs1, dite_eq_right hu1]
        change (ch.biqQR hTwo).neg = Point.add (ch.biqQR hTwo).neg .zero
        rw [Point.add_zero]
      · -- f = R → -Q_R; f' has s'1 = 0, u1 ≠ 0 → .zero!
        have hLin : v.r * f.s.u0 + v.s * f.s.u1 = 0 := by
          have hB := f.onBiq
          rw [evalBiq_chart, hu0] at hB
          have hFac : f.s.u1 * (v.r * f.s.u0 + v.s * f.s.u1) = 0 := by
            rw [hvr, hvs]
            calc f.s.u1 * (ch.a0 * f.u.u1 ^ 2 * f.s.u0 + ch.b0 * f.u.u1 ^ 2 * f.s.u1)
                = f.s.u0 ^ 2 * (0 * f.u.u1) +
                  f.s.u0 * f.s.u1 * (ch.a2 * 0 ^ 2 + ch.a1 * 0 * f.u.u1 + ch.a0 * f.u.u1 ^ 2) +
                  f.s.u1 ^ 2 * (ch.b2 * 0 ^ 2 + ch.b1 * 0 * f.u.u1 + ch.b0 * f.u.u1 ^ 2) := by ring1
              _ = 0 := hB
          exact ExplicitField.eq_zero_of_mul_eq_zero_left hs1 hFac
        have hs1' : f'.s.u1 = 0 := by
          unfold f' BiqFlag.sigma2 quadOtherRoot; dsimp only
          by_cases hs0 : f.s.u0 ≠ 0
          · rw [dite_eq_left hs0]; exact hLin
          · rw [dite_eq_right hs0]; dsimp only; rw [hvt]; ring1
        have hu1f' : f'.u.u1 ≠ 0 := hu1
        unfold toElliptic
        rw [dite_eq_left ha0, dite_eq_left ha0, dite_eq_left hs1', dite_eq_right hu1f',
          dite_eq_right hs1, dite_eq_left hu0, Point.neg_neg, Point.neg_add_cancel]
    · -- Subcase u0 ≠ 0: split on u1 = 0 vs u1 ≠ 0!
      by_cases hu1 : f.u.u1 = 0
      · -- u = [1:0], v = (0, a2 u0², b2 u0²)!
        have hvt : v.t = 0 := by rw [hvEq, hu1]; ring1
        have hvr : v.r = ch.a2 * f.u.u0 ^ 2 := by rw [hvEq, hu1]; ring1
        have hvs : v.s = ch.b2 * f.u.u0 ^ 2 := by rw [hvEq, hu1]; ring1
        by_cases ha2 : ch.a2 = 0
        · -- Double root at s1 = 0: both f and f' are q₀ (Zc = 0, sc = 0 = -a2)!
          have hb2 : ch.b2 ≠ 0 := by
            intro hb2; apply hDetHt; rw [ha2, hb2]; ring1
          have hs1 : f.s.u1 = 0 := by
            have hB := f.onBiq
            rw [evalBiq_chart, hu1, ha2] at hB
            have hProd : (ch.b2 * f.u.u0 ^ 2) * f.s.u1 ^ 2 = 0 := by
              calc (ch.b2 * f.u.u0 ^ 2) * f.s.u1 ^ 2
                  = f.s.u0 ^ 2 * (f.u.u0 * 0) +
                    f.s.u0 * f.s.u1 * (0 * f.u.u0 ^ 2 + ch.a1 * f.u.u0 * 0 + ch.a0 * 0 ^ 2) +
                    f.s.u1 ^ 2 * (ch.b2 * f.u.u0 ^ 2 + ch.b1 * f.u.u0 * 0 + ch.b0 * 0 ^ 2) := by ring1
                _ = 0 := hB
            have hSq := ExplicitField.eq_zero_of_mul_eq_zero_left
              (ExplicitField.mul_ne_zero hb2 (ExplicitField.square_nonzero_of_nonzero hu0)) hProd
            by_cases h0 : f.s.u1 = 0
            · exact h0
            · exact False.elim (ExplicitField.square_nonzero_of_nonzero h0 hSq)
          have hs1' : f'.s.u1 = 0 := by
            have hB := f'.onBiq
            rw [evalBiq_chart, huEq, hu1, ha2] at hB
            have hProd : (ch.b2 * f.u.u0 ^ 2) * f'.s.u1 ^ 2 = 0 := by
              calc (ch.b2 * f.u.u0 ^ 2) * f'.s.u1 ^ 2
                  = f'.s.u0 ^ 2 * (f.u.u0 * 0) +
                    f'.s.u0 * f'.s.u1 * (0 * f.u.u0 ^ 2 + ch.a1 * f.u.u0 * 0 + ch.a0 * 0 ^ 2) +
                    f'.s.u1 ^ 2 * (ch.b2 * f.u.u0 ^ 2 + ch.b1 * f.u.u0 * 0 + ch.b0 * 0 ^ 2) := by ring1
                _ = 0 := hB
            have hSq := ExplicitField.eq_zero_of_mul_eq_zero_left
              (ExplicitField.mul_ne_zero hb2 (ExplicitField.square_nonzero_of_nonzero hu0)) hProd
            by_cases h0 : f'.s.u1 = 0
            · exact h0
            · exact False.elim (ExplicitField.square_nonzero_of_nonzero h0 hSq)
          have hu1f' : f'.u.u1 = 0 := hu1
          unfold toElliptic
          rw [dite_eq_left ha0, dite_eq_left ha0, dite_eq_left hs1', dite_eq_left hu1f',
            dite_eq_left hs1, dite_eq_left hu1]
          have hGen := ch.generic_line_sigma2 hTwo ha0 0 0 0 (by rw [ha2]; ring1) (by ring1)
          have hP : Point.affine (ch.a0 ^ 2 * (ch.a0 * ch.a2))
              ((-(ch.a0 * ch.a1 - 2 * ch.b0) * (ch.a0 ^ 2 * (ch.a0 * ch.a2)) +
                  ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2)
                (by
                  have h := ch.generic_affine_onCurve hTwo ha0 (Zc := 0) (sc := 0) (by ring1)
                  dsimp only at h
                  have hX : -(ch.a0 ^ 2 * (ch.a0 * 0 + ch.b0 * 0)) = ch.a0 ^ 2 * (ch.a0 * ch.a2) := by
                    rw [ha2]; ring1
                  have hY : ch.a0 ^ 2 * ((ch.a0 ^ 2 * (ch.a0 * 0 + ch.b0 * 0) +
                      (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * 0) +
                      (-(ch.a0 * ch.a1 - 2 * ch.b0) * (ch.a0 ^ 2 * (ch.a0 * ch.a2)) +
                        ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2 =
                      (-(ch.a0 * ch.a1 - 2 * ch.b0) * (ch.a0 ^ 2 * (ch.a0 * ch.a2)) +
                        ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2 := by ring1
                  rw [hX, hY] at h; exact h) =
              Point.affine (-(ch.a0 ^ 2 * (ch.a0 * 0 + ch.b0 * 0)))
                (ch.a0 ^ 2 * ((ch.a0 ^ 2 * (ch.a0 * 0 + ch.b0 * 0) +
                  (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * 0) +
                  (-(ch.a0 * ch.a1 - 2 * ch.b0) * -(ch.a0 ^ 2 * (ch.a0 * 0 + ch.b0 * 0)) +
                    ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2)
                (ch.generic_affine_onCurve hTwo ha0 (Zc := 0) (sc := 0) (by ring1)) := by
            apply Point.affine_ext
            · rw [ha2]; ring1
            · rw [ha2, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
          have hGoal := hGen (ch.generic_affine_onCurve hTwo ha0 (Zc := 0) (sc := 0) (by ring1))
            (ch.generic_affine_onCurve hTwo ha0 (Zc := 0) (sc := 0) (by ring1))
          dsimp only
          rw [← hP] at hGoal
          exact hGoal
        · -- a₂ ≠ 0: two distinct roots s = [1:0] (q₀, sc = -a₂) and s = [-b₂:a₂] (affine, Zc = 0, sc = 0)!
          have hvrNe : v.r ≠ 0 := by
            rw [hvr]; exact ExplicitField.mul_ne_zero ha2 (ExplicitField.square_nonzero_of_nonzero hu0)
          by_cases hs1 : f.s.u1 = 0
          · have hs0 : f.s.u0 ≠ 0 := by
              rcases f.s.nonzero with h0 | h1
              · exact h0
              · exact False.elim (h1 hs1)
            have hs1' : f'.s.u1 ≠ 0 := by
              unfold f' BiqFlag.sigma2 quadOtherRoot; dsimp only
              rw [dite_eq_left hs0]; dsimp only
              rw [hs1, mul_zero, add_zero]
              exact ExplicitField.mul_ne_zero hvrNe hs0
            have hu0f' : ¬ f'.u.u0 = 0 := hu0
            unfold toElliptic
            rw [dite_eq_left ha0, dite_eq_left ha0, dite_eq_right hs1', dite_eq_right hu0f',
              dite_eq_left hs1, dite_eq_left hu1]
            have hGen := ch.generic_line_sigma2 hTwo ha0 0 (-ch.a2) 0 (by ring1) (by ring1)
            have hZ0 : f'.u.u1 / f'.u.u0 = 0 := by
              rw [huEq, hu1, ExplicitField.div_eq_mul_inv]; ring1
            have hEq1 : ∀ hOn, Point.affine (ch.a0 ^ 2 * (ch.a0 * ch.a2))
                ((-(ch.a0 * ch.a1 - 2 * ch.b0) * (ch.a0 ^ 2 * (ch.a0 * ch.a2)) +
                    ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2) hOn =
                Point.affine (-(ch.a0 ^ 2 * (ch.a0 * -ch.a2 + ch.b0 * 0)))
                  (ch.a0 ^ 2 * ((ch.a0 ^ 2 * (ch.a0 * -ch.a2 + ch.b0 * 0) +
                    (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * 0) +
                    (-(ch.a0 * ch.a1 - 2 * ch.b0) * -(ch.a0 ^ 2 * (ch.a0 * -ch.a2 + ch.b0 * 0)) +
                      ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2)
                  (ch.generic_affine_onCurve hTwo ha0 (Zc := 0) (sc := -ch.a2) (by ring1)) := by
              intro hOn
              apply Point.affine_ext
              · ring1
              · rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
            have hEq2 : Point.affine (-(ch.a0 ^ 2 * (ch.a0 * (f'.s.u0 / f'.s.u1 * (f'.u.u1 / f'.u.u0)) +
                    ch.b0 * (f'.u.u1 / f'.u.u0))))
                  (ch.a0 ^ 2 * ((ch.a0 ^ 2 * (ch.a0 * (f'.s.u0 / f'.s.u1 * (f'.u.u1 / f'.u.u0)) +
                    ch.b0 * (f'.u.u1 / f'.u.u0)) +
                    (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * (f'.u.u1 / f'.u.u0)) +
                    (-(ch.a0 * ch.a1 - 2 * ch.b0) *
                      -(ch.a0 ^ 2 * (ch.a0 * (f'.s.u0 / f'.s.u1 * (f'.u.u1 / f'.u.u0)) +
                        ch.b0 * (f'.u.u1 / f'.u.u0))) +
                      ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2)
                  (ch.generic_affine_onCurve hTwo ha0 (ch.affine_chart_eq f' hu0 hs1')) =
                Point.affine (-(ch.a0 ^ 2 * (ch.a0 * 0 + ch.b0 * 0)))
                  (ch.a0 ^ 2 * ((ch.a0 ^ 2 * (ch.a0 * 0 + ch.b0 * 0) +
                    (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * 0) +
                    (-(ch.a0 * ch.a1 - 2 * ch.b0) * -(ch.a0 ^ 2 * (ch.a0 * 0 + ch.b0 * 0)) +
                      ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2)
                  (ch.generic_affine_onCurve hTwo ha0 (Zc := 0) (sc := 0) (by ring1)) := by
              apply Point.affine_ext
              · rw [hZ0]; ring1
              · rw [hZ0, mul_zero, ExplicitField.div_eq_mul_inv _ (2 : K),
                  ExplicitField.div_eq_mul_inv _ (2 : K)]; ring1
            dsimp only
            rw [hEq1, hEq2]
            exact hGen _ _
          · -- f is affine (Zc = 0, sc = 0) and f' is q₀ (s'1 = 0, u1 = 0)!
            have hLin : v.r * f.s.u0 + v.s * f.s.u1 = 0 := by
              have hB := f.onBiq
              rw [evalBiq_chart, hu1] at hB
              have hFac : f.s.u1 * (v.r * f.s.u0 + v.s * f.s.u1) = 0 := by
                rw [hvr, hvs]
                calc f.s.u1 * (ch.a2 * f.u.u0 ^ 2 * f.s.u0 + ch.b2 * f.u.u0 ^ 2 * f.s.u1)
                    = f.s.u0 ^ 2 * (f.u.u0 * 0) +
                      f.s.u0 * f.s.u1 * (ch.a2 * f.u.u0 ^ 2 + ch.a1 * f.u.u0 * 0 + ch.a0 * 0 ^ 2) +
                      f.s.u1 ^ 2 * (ch.b2 * f.u.u0 ^ 2 + ch.b1 * f.u.u0 * 0 + ch.b0 * 0 ^ 2) := by ring1
                  _ = 0 := hB
              exact ExplicitField.eq_zero_of_mul_eq_zero_left hs1 hFac
            have hs1' : f'.s.u1 = 0 := by
              unfold f' BiqFlag.sigma2 quadOtherRoot; dsimp only
              by_cases hs0 : f.s.u0 ≠ 0
              · rw [dite_eq_left hs0]; exact hLin
              · rw [dite_eq_right hs0]; dsimp only; rw [hvt]; ring1
            have hu1f' : f'.u.u1 = 0 := hu1
            unfold toElliptic
            rw [dite_eq_left ha0, dite_eq_left ha0, dite_eq_left hs1', dite_eq_left hu1f',
              dite_eq_right hs1, dite_eq_right hu0]
            have hGen := ch.generic_line_sigma2 hTwo ha0 0 0 (-ch.a2) (by ring1) (by ring1)
            have hZ0 : f.u.u1 / f.u.u0 = 0 := by
              rw [hu1, ExplicitField.div_eq_mul_inv]; ring1
            have hEq1 : Point.affine (-(ch.a0 ^ 2 * (ch.a0 * (f.s.u0 / f.s.u1 * (f.u.u1 / f.u.u0)) +
                    ch.b0 * (f.u.u1 / f.u.u0))))
                  (ch.a0 ^ 2 * ((ch.a0 ^ 2 * (ch.a0 * (f.s.u0 / f.s.u1 * (f.u.u1 / f.u.u0)) +
                    ch.b0 * (f.u.u1 / f.u.u0)) +
                    (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * (f.u.u1 / f.u.u0)) +
                    (-(ch.a0 * ch.a1 - 2 * ch.b0) *
                      -(ch.a0 ^ 2 * (ch.a0 * (f.s.u0 / f.s.u1 * (f.u.u1 / f.u.u0)) +
                        ch.b0 * (f.u.u1 / f.u.u0))) +
                      ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2)
                  (ch.generic_affine_onCurve hTwo ha0 (ch.affine_chart_eq f hu0 hs1)) =
                Point.affine (-(ch.a0 ^ 2 * (ch.a0 * 0 + ch.b0 * 0)))
                  (ch.a0 ^ 2 * ((ch.a0 ^ 2 * (ch.a0 * 0 + ch.b0 * 0) +
                    (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * 0) +
                    (-(ch.a0 * ch.a1 - 2 * ch.b0) * -(ch.a0 ^ 2 * (ch.a0 * 0 + ch.b0 * 0)) +
                      ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2)
                  (ch.generic_affine_onCurve hTwo ha0 (Zc := 0) (sc := 0) (by ring1)) := by
              apply Point.affine_ext
              · rw [hZ0]; ring1
              · rw [hZ0, mul_zero, ExplicitField.div_eq_mul_inv _ (2 : K),
                  ExplicitField.div_eq_mul_inv _ (2 : K)]; ring1
            have hEq2 : ∀ hOn, Point.affine (ch.a0 ^ 2 * (ch.a0 * ch.a2))
                ((-(ch.a0 * ch.a1 - 2 * ch.b0) * (ch.a0 ^ 2 * (ch.a0 * ch.a2)) +
                    ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2) hOn =
                Point.affine (-(ch.a0 ^ 2 * (ch.a0 * -ch.a2 + ch.b0 * 0)))
                  (ch.a0 ^ 2 * ((ch.a0 ^ 2 * (ch.a0 * -ch.a2 + ch.b0 * 0) +
                    (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * 0) +
                    (-(ch.a0 * ch.a1 - 2 * ch.b0) * -(ch.a0 ^ 2 * (ch.a0 * -ch.a2 + ch.b0 * 0)) +
                      ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2)
                  (ch.generic_affine_onCurve hTwo ha0 (Zc := 0) (sc := -ch.a2) (by ring1)) := by
              intro hOn
              apply Point.affine_ext
              · ring1
              · rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
            dsimp only
            rw [hEq1, hEq2]
            exact hGen _ _
      · -- General affine subcase: u0 ≠ 0 and u1 ≠ 0, so v.t = u0 * u1 ≠ 0!
        have hvtNe : v.t ≠ 0 := by rw [hvEq]; exact ExplicitField.mul_ne_zero hu0 hu1
        have hRootV : v.t * f.s.u0 ^ 2 + v.r * f.s.u0 * f.s.u1 + v.s * f.s.u1 ^ 2 = 0 := by
          have hB := f.onBiq
          unfold evalBiq P1Point.veronese Vec3.dot at hB; dsimp only at hB
          calc v.t * f.s.u0 ^ 2 + v.r * f.s.u0 * f.s.u1 + v.s * f.s.u1 ^ 2
              = f.s.u0 ^ 2 * v.t + f.s.u0 * f.s.u1 * v.r + f.s.u1 ^ 2 * v.s := by ring1
            _ = 0 := hB
        have hVieta := quadOtherRoot_vieta_div1 hvtNe (Or.inl hvtNe) f.s hRootV
        have hs1 : f.s.u1 ≠ 0 := hVieta.1
        have hs1' : f'.s.u1 ≠ 0 := hVieta.2.1
        set Zc := f.u.u1 / f.u.u0
        set sc1 := (f.s.u0 / f.s.u1) * Zc
        set sc2 := (f'.s.u0 / f'.s.u1) * Zc
        have hSum : sc1 + sc2 = -(ch.a2 + ch.a1 * Zc + ch.a0 * Zc ^ 2) := by
          have hS : f.s.u0 / f.s.u1 + f'.s.u0 / f'.s.u1 = -(v.r / v.t) := hVieta.2.2.1
          apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.square_nonzero_of_nonzero hu0)
          have hZmul : Zc * f.u.u0 = f.u.u1 := ExplicitField.div_mul_cancel _ hu0
          have hD : v.r / v.t * (f.u.u0 * f.u.u1) = v.r := by
            have : v.t = f.u.u0 * f.u.u1 := by rw [hvEq]
            rw [← this]; exact ExplicitField.div_mul_cancel _ hvtNe
          calc (sc1 + sc2) * f.u.u0 ^ 2
              = (f.s.u0 / f.s.u1 + f'.s.u0 / f'.s.u1) * (Zc * f.u.u0) * f.u.u0 := by
                  dsimp only [sc1, sc2]; ring1
            _ = -(v.r / v.t * (f.u.u0 * f.u.u1)) := by rw [hS, hZmul]; ring1
            _ = -v.r := by rw [hD]
            _ = -(ch.a2 * f.u.u0 ^ 2 + ch.a1 * f.u.u0 * (Zc * f.u.u0) + ch.a0 * (Zc * f.u.u0) ^ 2) := by
                  rw [hvEq, hZmul]
            _ = -(ch.a2 + ch.a1 * Zc + ch.a0 * Zc ^ 2) * f.u.u0 ^ 2 := by ring1
        have hProd : sc1 * sc2 = ch.b2 * Zc + ch.b1 * Zc ^ 2 + ch.b0 * Zc ^ 3 := by
          have hP : (f.s.u0 / f.s.u1) * (f'.s.u0 / f'.s.u1) = v.s / v.t := hVieta.2.2.2
          apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.pow_ne_zero_of_ne_zero hu0 3)
          have hZmul : Zc * f.u.u0 = f.u.u1 := ExplicitField.div_mul_cancel _ hu0
          have hD : v.s / v.t * (f.u.u0 * f.u.u1) = v.s := by
            have : v.t = f.u.u0 * f.u.u1 := by rw [hvEq]
            rw [← this]; exact ExplicitField.div_mul_cancel _ hvtNe
          calc (sc1 * sc2) * f.u.u0 ^ 3
              = (f.s.u0 / f.s.u1 * (f'.s.u0 / f'.s.u1)) * (Zc * f.u.u0) * (Zc * f.u.u0) * f.u.u0 := by
                  dsimp only [sc1, sc2]; ring1
            _ = (v.s / v.t * (f.u.u0 * f.u.u1)) * f.u.u1 := by rw [hP, hZmul]; ring1
            _ = v.s * f.u.u1 := by rw [hD]
            _ = (ch.b2 * f.u.u0 ^ 2 + ch.b1 * f.u.u0 * (Zc * f.u.u0) + ch.b0 * (Zc * f.u.u0) ^ 2) *
                  (Zc * f.u.u0) := by rw [hvEq, hZmul]
            _ = (ch.b2 * Zc + ch.b1 * Zc ^ 2 + ch.b0 * Zc ^ 3) * f.u.u0 ^ 3 := by ring1
        have hu0f' : ¬ f'.u.u0 = 0 := hu0
        unfold toElliptic
        rw [dite_eq_left ha0, dite_eq_left ha0, dite_eq_right hs1', dite_eq_right hu0f',
          dite_eq_right hs1, dite_eq_right hu0]
        exact ch.generic_line_sigma2 hTwo ha0 Zc sc1 sc2 hSum hProd _ _
  · -- Inflection branch: a₀ = 0 (so biqQR = .zero, a₂ ≠ 0, b₀ ≠ 0!)
    have ha0' : ch.a0 = 0 := by
      by_cases h : ch.a0 = 0
      · exact h
      · exact False.elim (ha0 h)
    have hAb : ch.a2 * ch.b0 ≠ 0 := by
      intro h0; apply hDetHt; rw [ha0']
      calc 0 * ch.b2 - ch.a2 * ch.b0 = -(ch.a2 * ch.b0) := by ring1
        _ = -0 := by rw [h0]
        _ = 0 := by ring1
    have ha2Ne : ch.a2 ≠ 0 := fun h => hAb (by rw [h, zero_mul])
    have hb0Ne : ch.b0 ≠ 0 := fun h => hAb (by rw [h, mul_zero])
    have hQRZero : ch.biqQR hTwo = .zero := by unfold biqQR; rw [dite_eq_right ha0]
    rw [hQRZero]
    change ch.toElliptic hTwo f' = (ch.toElliptic hTwo f).neg
    by_cases hu0 : f.u.u0 = 0
    · -- u0 = 0 => b0 * s1² * u1² = 0 => s1 = 0 and s'1 = 0 => both .zero!
      have hu1 : f.u.u1 ≠ 0 := by
        rcases f.u.nonzero with h0 | h1
        · exact False.elim (h0 hu0)
        · exact h1
      have hForced : ∀ g : BiqFlag ch.mat, g.u = f.u → g.s.u1 = 0 := by
        intro g hgu
        have hB := g.onBiq
        rw [evalBiq_chart, hgu, hu0, ha0'] at hB
        have hProd : (ch.b0 * f.u.u1 ^ 2) * g.s.u1 ^ 2 = 0 := by
          calc (ch.b0 * f.u.u1 ^ 2) * g.s.u1 ^ 2
              = g.s.u0 ^ 2 * (0 * f.u.u1) +
                g.s.u0 * g.s.u1 * (ch.a2 * 0 ^ 2 + ch.a1 * 0 * f.u.u1 + 0 * f.u.u1 ^ 2) +
                g.s.u1 ^ 2 * (ch.b2 * 0 ^ 2 + ch.b1 * 0 * f.u.u1 + ch.b0 * f.u.u1 ^ 2) := by ring1
            _ = 0 := hB
        have hSq := ExplicitField.eq_zero_of_mul_eq_zero_left
          (ExplicitField.mul_ne_zero hb0Ne (ExplicitField.square_nonzero_of_nonzero hu1)) hProd
        by_cases h0 : g.s.u1 = 0
        · exact h0
        · exact False.elim (ExplicitField.square_nonzero_of_nonzero h0 hSq)
      have hs1 := hForced f rfl
      have hs1' := hForced f' huEq
      have hu1f' : ¬ f'.u.u1 = 0 := hu1
      unfold toElliptic
      rw [dite_eq_right ha0, dite_eq_right ha0, dite_eq_left hs1', dite_eq_right hu1f',
        dite_eq_left hs1, dite_eq_right hu1]; rfl
    · by_cases hu1 : f.u.u1 = 0
      · -- u = [1:0], v = (0, a2 u0², b2 u0²) with a2 ≠ 0: swaps [1:0] ↔ [-b2:a2]!
        have hvt : v.t = 0 := by rw [hvEq, hu1]; ring1
        have hvr : v.r = ch.a2 * f.u.u0 ^ 2 := by rw [hvEq, hu1]; ring1
        have hvs : v.s = ch.b2 * f.u.u0 ^ 2 := by rw [hvEq, hu1]; ring1
        have hvrNe : v.r ≠ 0 := by
          rw [hvr]; exact ExplicitField.mul_ne_zero ha2Ne (ExplicitField.square_nonzero_of_nonzero hu0)
        rcases ch.biqCurve_eq_inflection hTwo ha0' with ⟨_, _, _, hOnQ1, hQ1Eq⟩
        by_cases hs1 : f.s.u1 = 0
        · have hs0 : f.s.u0 ≠ 0 := by
            rcases f.s.nonzero with h0 | h1
            · exact h0
            · exact False.elim (h1 hs1)
          have hs1' : f'.s.u1 ≠ 0 := by
            unfold f' BiqFlag.sigma2 quadOtherRoot; dsimp only
            rw [dite_eq_left hs0]; dsimp only
            rw [hs1, mul_zero, add_zero]
            exact ExplicitField.mul_ne_zero hvrNe hs0
          unfold toElliptic
          rw [dite_eq_right ha0, dite_eq_right ha0, dite_eq_right hs1',
            dite_eq_left hs1, dite_eq_left hu1, Point.neg_neg, hQ1Eq]
          have hZ0 : f'.u.u1 / f'.u.u0 = 0 := by
            rw [huEq, hu1, ExplicitField.div_eq_mul_inv]; ring1
          apply Point.affine_ext
          · rw [hZ0]; ring1
          · rw [hZ0, mul_zero, zero_add, show ch.a2 + ch.a1 * 0 = ch.a2 by ring1,
              ExplicitField.div_eq_mul_inv ch.a2 2, ExplicitField.div_eq_mul_inv (ch.b0 * ch.a2) 2]
            ring1
        · have hLin : v.r * f.s.u0 + v.s * f.s.u1 = 0 := by
            have hB := f.onBiq
            rw [evalBiq_chart, hu1] at hB
            have hFac : f.s.u1 * (v.r * f.s.u0 + v.s * f.s.u1) = 0 := by
              rw [hvr, hvs]
              calc f.s.u1 * (ch.a2 * f.u.u0 ^ 2 * f.s.u0 + ch.b2 * f.u.u0 ^ 2 * f.s.u1)
                  = f.s.u0 ^ 2 * (f.u.u0 * 0) +
                    f.s.u0 * f.s.u1 * (ch.a2 * f.u.u0 ^ 2 + ch.a1 * f.u.u0 * 0 + ch.a0 * 0 ^ 2) +
                    f.s.u1 ^ 2 * (ch.b2 * f.u.u0 ^ 2 + ch.b1 * f.u.u0 * 0 + ch.b0 * 0 ^ 2) := by ring1
                _ = 0 := hB
            exact ExplicitField.eq_zero_of_mul_eq_zero_left hs1 hFac
          have hs1' : f'.s.u1 = 0 := by
            unfold f' BiqFlag.sigma2 quadOtherRoot; dsimp only
            by_cases hs0 : f.s.u0 ≠ 0
            · rw [dite_eq_left hs0]; exact hLin
            · rw [dite_eq_right hs0]; dsimp only; rw [hvt]; ring1
          have hu1f' : f'.u.u1 = 0 := hu1
          unfold toElliptic
          rw [dite_eq_right ha0, dite_eq_right ha0, dite_eq_left hs1', dite_eq_left hu1f',
            dite_eq_right hs1, hQ1Eq]
          have hZ0 : f.u.u1 / f.u.u0 = 0 := by rw [hu1, ExplicitField.div_eq_mul_inv]; ring1
          apply Point.affine_ext
          · rw [hZ0]; ring1
          · rw [hZ0, mul_zero, zero_add, show ch.a2 + ch.a1 * 0 = ch.a2 by ring1,
              ExplicitField.div_eq_mul_inv ch.a2 2, ExplicitField.div_eq_mul_inv (ch.b0 * ch.a2) 2]
            ring1
      · -- General affine inflection subcase: u0 ≠ 0, u1 ≠ 0, v.t = u0 * u1 ≠ 0!
        have hvtNe : v.t ≠ 0 := by rw [hvEq]; exact ExplicitField.mul_ne_zero hu0 hu1
        have hRootV : v.t * f.s.u0 ^ 2 + v.r * f.s.u0 * f.s.u1 + v.s * f.s.u1 ^ 2 = 0 := by
          have hB := f.onBiq
          unfold evalBiq P1Point.veronese Vec3.dot at hB; dsimp only at hB
          calc v.t * f.s.u0 ^ 2 + v.r * f.s.u0 * f.s.u1 + v.s * f.s.u1 ^ 2
              = f.s.u0 ^ 2 * v.t + f.s.u0 * f.s.u1 * v.r + f.s.u1 ^ 2 * v.s := by ring1
            _ = 0 := hB
        have hVieta := quadOtherRoot_vieta_div1 hvtNe (Or.inl hvtNe) f.s hRootV
        have hs1 : f.s.u1 ≠ 0 := hVieta.1
        have hs1' : f'.s.u1 ≠ 0 := hVieta.2.1
        set Zc := f.u.u1 / f.u.u0
        have hSum : (f.s.u0 / f.s.u1) * Zc + (f'.s.u0 / f'.s.u1) * Zc = -(ch.a2 + ch.a1 * Zc) := by
          have hS : f.s.u0 / f.s.u1 + f'.s.u0 / f'.s.u1 = -(v.r / v.t) := hVieta.2.2.1
          apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.square_nonzero_of_nonzero hu0)
          have hZmul : Zc * f.u.u0 = f.u.u1 := ExplicitField.div_mul_cancel _ hu0
          have hD : v.r / v.t * (f.u.u0 * f.u.u1) = v.r := by
            have : v.t = f.u.u0 * f.u.u1 := by rw [hvEq]
            rw [← this]; exact ExplicitField.div_mul_cancel _ hvtNe
          calc ((f.s.u0 / f.s.u1) * Zc + (f'.s.u0 / f'.s.u1) * Zc) * f.u.u0 ^ 2
              = (f.s.u0 / f.s.u1 + f'.s.u0 / f'.s.u1) * (Zc * f.u.u0) * f.u.u0 := by ring1
            _ = -(v.r / v.t * (f.u.u0 * f.u.u1)) := by rw [hS, hZmul]; ring1
            _ = -v.r := by rw [hD]
            _ = -(ch.a2 * f.u.u0 ^ 2 + ch.a1 * f.u.u0 * (Zc * f.u.u0) + 0 * (Zc * f.u.u0) ^ 2) := by
                  rw [hvEq, ha0', hZmul]
            _ = -(ch.a2 + ch.a1 * Zc) * f.u.u0 ^ 2 := by ring1
        unfold toElliptic
        rw [dite_eq_right ha0, dite_eq_right ha0, dite_eq_right hs1', dite_eq_right hs1]
        apply Point.affine_ext
        · rfl
        · change ch.b0 * (f'.s.u0 / f'.s.u1 * Zc + (ch.a2 + ch.a1 * Zc) / 2) =
            -(ch.b0 * (f.s.u0 / f.s.u1 * Zc + (ch.a2 + ch.a1 * Zc) / 2))
          have h2 : (ch.a2 + ch.a1 * Zc) / 2 + (ch.a2 + ch.a1 * Zc) / 2 = ch.a2 + ch.a1 * Zc := by
            apply ExplicitField.eq_of_mul_eq_mul_right hTwo
            calc ((ch.a2 + ch.a1 * Zc) / 2 + (ch.a2 + ch.a1 * Zc) / 2) * 2
                = 2 * ((ch.a2 + ch.a1 * Zc) / 2 * 2) := by ring1
              _ = (ch.a2 + ch.a1 * Zc) * 2 := by rw [ExplicitField.div_mul_cancel _ hTwo]; ring1
          calc ch.b0 * (f'.s.u0 / f'.s.u1 * Zc + (ch.a2 + ch.a1 * Zc) / 2)
              = ch.b0 * ((f.s.u0 / f.s.u1 * Zc + f'.s.u0 / f'.s.u1 * Zc) +
                  ((ch.a2 + ch.a1 * Zc) / 2 + (ch.a2 + ch.a1 * Zc) / 2)) -
                ch.b0 * (f.s.u0 / f.s.u1 * Zc + (ch.a2 + ch.a1 * Zc) / 2) := by ring1
            _ = ch.b0 * (-(ch.a2 + ch.a1 * Zc) + (ch.a2 + ch.a1 * Zc)) -
                ch.b0 * (f.s.u0 / f.s.u1 * Zc + (ch.a2 + ch.a1 * Zc) / 2) := by rw [hSum, h2]
            _ = -(ch.b0 * (f.s.u0 / f.s.u1 * Zc + (ch.a2 + ch.a1 * Zc) / 2)) := by ring1

/-- Core generic-branch parabola lemma for `σ₁`: when `a₀ ≠ 0` and `m = a₀ t + b₀ ≠ 0`, the four
points `(Q₁, Q_R, P(Z₁, t Z₁), P(Z₂, t Z₂))` lie on the parabola `Y = (1/m) X² + (-d₃/m - c₂/2) X + c₃ d₂ / 2`,
giving `P(Z₂, t Z₂) = -(Q_R + Q₁) - P(Z₁, t Z₁)`. -/
private theorem generic_parabola_sigma1 [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K)
    (ha0 : ch.a0 ≠ 0) (t Z1 Z2 : K)
    (hm : ch.a0 * t + ch.b0 ≠ 0)
    (hSum : (ch.a0 * t + ch.b0) * (Z1 + Z2) = -(t ^ 2 + ch.a1 * t + ch.b1))
    (hProd : (ch.a0 * t + ch.b0) * (Z1 * Z2) = ch.a2 * t + ch.b2) :
    let c3 := ch.a0 ^ 2
    let d3 := ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1
    let c2 := ch.a0 * ch.a1 - 2 * ch.b0
    let d2 := ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0
    let S1 := (ch.a0 * t + ch.b0) * Z1
    let S2 := (ch.a0 * t + ch.b0) * Z2
    let X1 := -(c3 * S1)
    let Y1 := c3 * ((c3 * S1 + d3) * Z1) + (-c2 * X1 + c3 * d2) / 2
    let X2 := -(c3 * S2)
    let Y2 := c3 * ((c3 * S2 + d3) * Z2) + (-c2 * X2 + c3 * d2) / 2
    ∀ (hOn1 : Y1 ^ 2 = (ch.biqCurve hTwo).evalCubic X1)
      (hOn2 : Y2 ^ 2 = (ch.biqCurve hTwo).evalCubic X2),
      Point.affine X2 Y2 hOn2 =
        Point.add (Point.add (ch.biqQR hTwo) (ch.biqQ1 hTwo)).neg (Point.affine X1 Y1 hOn1).neg := by
  intro c3 d3 c2 d2 S1 S2 X1 Y1 X2 Y2 hOn1 hOn2
  set m := ch.a0 * t + ch.b0
  have h4 := four_ne_zero hTwo
  have hm2 : m ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hm
  rcases ch.biqCurve_eq_generic hTwo ha0 with ⟨hB2, hB4, _, hOnQ1, hQ1Eq⟩
  have hQRDef : ∃ hOnQR, ch.biqQR hTwo = Point.affine d3 ((-c2 * d3 + c3 * d2) / 2) hOnQR := by
    unfold biqQR; rw [dite_eq_left ha0]; exact ⟨_, rfl⟩
  rcases hQRDef with ⟨hOnQR, hQREq⟩
  let α := 1 / m
  let β := -(d3 / m) - c2 / 2
  let γ := c3 * d2 / 2
  have hαNe : α ≠ 0 := ExplicitField.div_ne_zero (one_ne_zero hTwo) hm
  have h1m : α * m = 1 := ExplicitField.div_mul_cancel _ hm
  have hd3m : (d3 / m) * m = d3 := ExplicitField.div_mul_cancel _ hm
  have hX12Sum : X1 + X2 = c3 * (t ^ 2 + ch.a1 * t + ch.b1) := by
    calc X1 + X2 = -(c3 * (m * (Z1 + Z2))) := by dsimp only [X1, X2, S1, S2, m]; ring1
      _ = -(c3 * -(t ^ 2 + ch.a1 * t + ch.b1)) := by rw [hSum]
      _ = c3 * (t ^ 2 + ch.a1 * t + ch.b1) := by ring1
  have hX12Prod : X1 * X2 = c3 ^ 2 * m * (ch.a2 * t + ch.b2) := by
    calc X1 * X2 = c3 ^ 2 * m * (m * (Z1 * Z2)) := by dsimp only [X1, X2, S1, S2, m]; ring1
      _ = c3 ^ 2 * m * (ch.a2 * t + ch.b2) := by rw [hProd]
  have hQuadSum : Point.add
      (Point.add (Point.affine 0 (c3 * d2 / 2) hOnQ1) (Point.affine d3 ((-c2 * d3 + c3 * d2) / 2) hOnQR))
      (Point.add (Point.affine X1 Y1 hOn1) (Point.affine X2 Y2 hOn2)) = .zero := by
    apply Point.parabola_four_points_sum_zero hTwo (α := α) (β := β) (γ := γ) hαNe
    · dsimp only [γ]; ring1
    · apply ExplicitField.eq_of_mul_eq_mul_right hm
      calc (-c2 * d3 + c3 * d2) / 2 * m
          = -(c2 / 2 * d3 * m) + c3 * d2 / 2 * m := by
              rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
                ExplicitField.div_eq_mul_inv]; ring1
        _ = (α * m) * d3 ^ 2 - (d3 / m * m) * d3 - c2 / 2 * d3 * m + c3 * d2 / 2 * m := by
              rw [h1m, hd3m]; ring1
        _ = (α * d3 ^ 2 + β * d3 + γ) * m := by dsimp only [β, γ]; ring1
    · apply ExplicitField.eq_of_mul_eq_mul_right hm
      calc Y1 * m
          = c3 * (c3 * (m * Z1) + d3) * (m * Z1) + (-c2 * X1 + c3 * d2) / 2 * m := by
              dsimp only [Y1, S1, m]; ring1
        _ = (α * m) * X1 ^ 2 - (d3 / m * m) * X1 - c2 / 2 * X1 * m + c3 * d2 / 2 * m := by
              rw [h1m, hd3m, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
                ExplicitField.div_eq_mul_inv]
              dsimp only [X1, S1, m]; ring1
        _ = (α * X1 ^ 2 + β * X1 + γ) * m := by dsimp only [β, γ]; ring1
    · apply ExplicitField.eq_of_mul_eq_mul_right hm
      calc Y2 * m
          = c3 * (c3 * (m * Z2) + d3) * (m * Z2) + (-c2 * X2 + c3 * d2) / 2 * m := by
              dsimp only [Y2, S2, m]; ring1
        _ = (α * m) * X2 ^ 2 - (d3 / m * m) * X2 - c2 / 2 * X2 * m + c3 * d2 / 2 * m := by
              rw [h1m, hd3m, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
                ExplicitField.div_eq_mul_inv]
              dsimp only [X2, S2, m]; ring1
        _ = (α * X2 ^ 2 + β * X2 + γ) * m := by dsimp only [β, γ]; ring1
    · -- hV3: 2 * α * β - 1 = -(α² * (0 + d3 + X1 + X2))
      apply ExplicitField.eq_of_mul_eq_mul_right hm2
      calc (2 * α * β - 1) * m ^ 2
          = -(2 * (α * m) * (d3 / m * m) + (α * m) * (c2 / 2 * 2) * m + m ^ 2) := by
              dsimp only [β]; ring1
        _ = -(2 * 1 * d3 + 1 * c2 * m + m ^ 2) := by
              rw [h1m, hd3m, ExplicitField.div_mul_cancel _ hTwo]
        _ = -(1 ^ 2 * (0 + d3 + c3 * (t ^ 2 + ch.a1 * t + ch.b1))) := by
              dsimp only [c3, d3, c2, m]; ring1
        _ = -((α * m) ^ 2 * (0 + d3 + (X1 + X2))) := by rw [h1m, hX12Sum]
        _ = -(α ^ 2 * (0 + d3 + X1 + X2)) * m ^ 2 := by ring1
    · -- hV2: β² + 2 * α * γ - b2 = α² * (0*d3 + X1*X2 + (0 + d3)*(X1 + X2))
      rw [hB2]
      apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.mul_ne_zero h4 hm2)
      have h2c : c2 / 2 * 2 = c2 := ExplicitField.div_mul_cancel _ hTwo
      have h4c : c2 ^ 2 / 4 * 4 = c2 ^ 2 := ExplicitField.div_mul_cancel _ h4
      have h2g : c3 * d2 / 2 * 2 = c3 * d2 := ExplicitField.div_mul_cancel _ hTwo
      calc (β ^ 2 + 2 * α * γ - (-d3 - ch.a0 * ch.a2 * c3 + c2 ^ 2 / 4)) * (4 * m ^ 2)
          = 4 * (d3 / m * m) ^ 2 + 4 * (d3 / m * m) * (c2 / 2 * 2) * m + (c2 / 2 * 2) ^ 2 * m ^ 2 +
            4 * (α * m) * (c3 * d2 / 2 * 2) * m + 4 * d3 * m ^ 2 + 4 * ch.a0 * ch.a2 * c3 * m ^ 2 -
            (c2 ^ 2 / 4 * 4) * m ^ 2 := by dsimp only [β, γ]; ring1
        _ = 4 * d3 ^ 2 + 4 * d3 * c2 * m + c2 ^ 2 * m ^ 2 + 4 * 1 * (c3 * d2) * m +
            4 * d3 * m ^ 2 + 4 * ch.a0 * ch.a2 * c3 * m ^ 2 - c2 ^ 2 * m ^ 2 := by
              rw [hd3m, h2c, h4c, h1m, h2g]
        _ = 4 * 1 ^ 2 * (c3 ^ 2 * m * (ch.a2 * t + ch.b2) + d3 * (c3 * (t ^ 2 + ch.a1 * t + ch.b1))) := by
              dsimp only [c3, d3, c2, d2, m]; ring1
        _ = 4 * (α * m) ^ 2 * (X1 * X2 + d3 * (X1 + X2)) := by rw [h1m, hX12Prod, hX12Sum]
        _ = α ^ 2 * (0 * d3 + X1 * X2 + (0 + d3) * (X1 + X2)) * (4 * m ^ 2) := by ring1
    · -- hV1: 2 * β * γ - b4 = -(α² * (0*d3*(X1 + X2) + X1*X2*(0 + d3)))
      rw [hB4]
      apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.mul_ne_zero hTwo hm2)
      have h2c : c2 / 2 * 2 = c2 := ExplicitField.div_mul_cancel _ hTwo
      have h2g : c3 * d2 / 2 * 2 = c3 * d2 := ExplicitField.div_mul_cancel _ hTwo
      have h2b4 : c2 * c3 * d2 / 2 * 2 = c2 * c3 * d2 := ExplicitField.div_mul_cancel _ hTwo
      calc (2 * β * γ - (d3 * (ch.a0 * ch.a2) * c3 - c2 * c3 * d2 / 2)) * (2 * m ^ 2)
          = -(2 * (d3 / m * m) * (c3 * d2 / 2 * 2) * m) - (c2 / 2 * 2) * (c3 * d2 / 2 * 2) * m ^ 2 -
            2 * d3 * ch.a0 * ch.a2 * c3 * m ^ 2 + (c2 * c3 * d2 / 2 * 2) * m ^ 2 := by
              dsimp only [β, γ]; ring1
        _ = -(2 * d3 * (c3 * d2) * m) - c2 * (c3 * d2) * m ^ 2 -
            2 * d3 * ch.a0 * ch.a2 * c3 * m ^ 2 + (c2 * c3 * d2) * m ^ 2 := by
              rw [hd3m, h2c, h2g, h2b4]
        _ = -(2 * 1 ^ 2 * (c3 ^ 2 * m * (ch.a2 * t + ch.b2) * d3)) := by
              dsimp only [c3, d3, d2, m]; ring1
        _ = -(2 * (α * m) ^ 2 * (X1 * X2 * d3)) := by rw [h1m, hX12Prod]
        _ = -(α ^ 2 * (0 * d3 * (X1 + X2) + X1 * X2 * (0 + d3))) * (2 * m ^ 2) := by ring1
  -- Rearrange (Q1 + QR) + (P1 + P2) = 0 to P2 = -(QR + Q1) + (-P1)!
  rw [← hQ1Eq, ← hQREq, Point.add_comm (ch.biqQ1 hTwo) (ch.biqQR hTwo)] at hQuadSum
  set A := Point.add (ch.biqQR hTwo) (ch.biqQ1 hTwo)
  set P1 := Point.affine X1 Y1 hOn1
  set P2 := Point.affine X2 Y2 hOn2
  have h1 : Point.add (Point.add A P1) P2 = .zero := by
    rw [Point.add_assoc hTwo]; exact hQuadSum
  have h2 := congrArg (Point.add (Point.add A P1).neg) h1
  rw [← Point.add_assoc hTwo, Point.neg_add_cancel, Point.zero_add, Point.add_zero] at h2
  rw [h2, Point.neg_add]

/-- Core generic-branch identity `toElliptic q₀ = -(Q_R + Q₁)` when `a₀ ≠ 0`. -/
private theorem generic_q0_eq_neg_add [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K)
    (ha0 : ch.a0 ≠ 0) :
    let c3 := ch.a0 ^ 2
    let c2 := ch.a0 * ch.a1 - 2 * ch.b0
    let d2 := ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0
    let X := c3 * (ch.a0 * ch.a2)
    let Y := (-c2 * X + c3 * d2) / 2
    ∀ hOn : Y ^ 2 = (ch.biqCurve hTwo).evalCubic X,
      Point.affine X Y hOn = (Point.add (ch.biqQR hTwo) (ch.biqQ1 hTwo)).neg := by
  intro c3 c2 d2 X Y hOn
  have hGen := ch.generic_line_sigma2 hTwo ha0 0 0 (-ch.a2) (by ring1) (by ring1)
  rcases ch.biqCurve_eq_generic hTwo ha0 with ⟨_, _, _, hOnQ1, hQ1Eq⟩
  have hEq1 : Point.affine (-(ch.a0 ^ 2 * (ch.a0 * 0 + ch.b0 * 0)))
      (ch.a0 ^ 2 * ((ch.a0 ^ 2 * (ch.a0 * 0 + ch.b0 * 0) +
        (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * 0) +
        (-(ch.a0 * ch.a1 - 2 * ch.b0) * -(ch.a0 ^ 2 * (ch.a0 * 0 + ch.b0 * 0)) +
          ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2)
      (ch.generic_affine_onCurve hTwo ha0 (Zc := 0) (sc := 0) (by ring1)) = ch.biqQ1 hTwo := by
    rw [hQ1Eq]; apply Point.affine_ext
    · ring1
    · rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
  have hEq2 : Point.affine (-(ch.a0 ^ 2 * (ch.a0 * -ch.a2 + ch.b0 * 0)))
      (ch.a0 ^ 2 * ((ch.a0 ^ 2 * (ch.a0 * -ch.a2 + ch.b0 * 0) +
        (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * 0) +
        (-(ch.a0 * ch.a1 - 2 * ch.b0) * -(ch.a0 ^ 2 * (ch.a0 * -ch.a2 + ch.b0 * 0)) +
          ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2)
      (ch.generic_affine_onCurve hTwo ha0 (Zc := 0) (sc := -ch.a2) (by ring1)) =
      Point.affine X Y hOn := by
    apply Point.affine_ext
    · dsimp only [X, c3]; ring1
    · dsimp only [Y, X, c3, c2, d2]
      rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
  have hGoal := hGen (ch.generic_affine_onCurve hTwo ha0 (Zc := 0) (sc := 0) (by ring1))
    (ch.generic_affine_onCurve hTwo ha0 (Zc := 0) (sc := -ch.a2) (by ring1))
  rw [hEq1, hEq2, ← Point.neg_add] at hGoal
  exact hGoal

/-- **First involution law (`σ₁`)**: on any aligned biquadratic chart `ch`,
`toElliptic (f.sigma1) = -(Q_R + Q_1) - toElliptic f`. -/
theorem toElliptic_sigma1 [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K)
    (f : BiqFlag ch.mat) :
    ch.toElliptic hTwo (f.sigma1 ch.mat_det_ne_zero) =
      Point.add (Point.add (ch.biqQR hTwo) (ch.biqQ1 hTwo)).neg (ch.toElliptic hTwo f).neg := by
  set f' := f.sigma1 ch.mat_det_ne_zero
  have hsEq : f'.s = f.s := rfl
  set w := ch.mat.transpose.mulVec f.s.veronese
  have hwEq : w = ⟨f.s.u1 * (ch.a2 * f.s.u0 + ch.b2 * f.s.u1),
      f.s.u0 ^ 2 + ch.a1 * f.s.u0 * f.s.u1 + ch.b1 * f.s.u1 ^ 2,
      f.s.u1 * (ch.a0 * f.s.u0 + ch.b0 * f.s.u1)⟩ := by
    unfold w mat P1Point.veronese Mat3.transpose Mat3.mulVec
    exact Vec3.ext (by ring1) (by ring1) (by ring1)
  have hDetHt := ch.detHt_ne_zero
  by_cases ha0 : ch.a0 ≠ 0
  · -- Generic branch: a₀ ≠ 0
    by_cases hs1 : f.s.u1 = 0
    · -- Subcase s1 = 0: w = (0, s0², 0), swaps [1:0] (q₀) ↔ [0:1] (σ₁(q₀) → .zero)!
      have hs0 : f.s.u0 ≠ 0 := by
        rcases f.s.nonzero with h0 | h1
        · exact h0
        · exact False.elim (h1 hs1)
      have hwt : w.t = 0 := by rw [hwEq, hs1]; ring1
      have hwr : w.r = f.s.u0 ^ 2 := by rw [hwEq, hs1]; ring1
      have hws : w.s = 0 := by rw [hwEq, hs1]; ring1
      have hwrNe : w.r ≠ 0 := by rw [hwr]; exact ExplicitField.square_nonzero_of_nonzero hs0
      have hs1f' : f'.s.u1 = 0 := by rw [hsEq]; exact hs1
      by_cases hu1 : f.u.u1 = 0
      · -- f = q₀, f' = σ₁(q₀) → .zero!
        have hu0 : f.u.u0 ≠ 0 := by
          rcases f.u.nonzero with h0 | h1
          · exact h0
          · exact False.elim (h1 hu1)
        have hu1' : f'.u.u1 ≠ 0 := by
          unfold f' BiqFlag.sigma1 BiqFlag.sigma2 BiqFlag.swap quadOtherRoot; dsimp only
          rw [dite_eq_left hu0]; dsimp only
          rw [hws, zero_mul, add_zero]
          exact ExplicitField.mul_ne_zero hwrNe hu0
        unfold toElliptic
        rw [dite_eq_left ha0, dite_eq_left ha0, dite_eq_left hs1f', dite_eq_right hu1',
          dite_eq_left hs1, dite_eq_left hu1]
        dsimp only
        rw [ch.generic_q0_eq_neg_add hTwo ha0, Point.neg_neg, Point.neg_add_cancel]
      · -- f = σ₁(q₀) → .zero, f' = q₀!
        have hu0 : f.u.u0 = 0 := by
          have hB := f.onBiq; rw [evalBiq_chart, hs1] at hB
          have hProd : (f.s.u0 ^ 2 * f.u.u1) * f.u.u0 = 0 := by
            calc (f.s.u0 ^ 2 * f.u.u1) * f.u.u0
                = f.s.u0 ^ 2 * (f.u.u0 * f.u.u1) +
                  f.s.u0 * 0 * (ch.a2 * f.u.u0 ^ 2 + ch.a1 * f.u.u0 * f.u.u1 + ch.a0 * f.u.u1 ^ 2) +
                  0 ^ 2 * (ch.b2 * f.u.u0 ^ 2 + ch.b1 * f.u.u0 * f.u.u1 + ch.b0 * f.u.u1 ^ 2) := by ring1
              _ = 0 := hB
          exact ExplicitField.eq_zero_of_mul_eq_zero_left
            (ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hs0) hu1) hProd
        have hu1' : f'.u.u1 = 0 := by
          unfold f' BiqFlag.sigma1 BiqFlag.sigma2 BiqFlag.swap quadOtherRoot; dsimp only
          rw [dite_eq_right (fun h => h hu0)]; dsimp only
          rw [hwt]; ring1
        unfold toElliptic
        rw [dite_eq_left ha0, dite_eq_left ha0, dite_eq_left hs1f', dite_eq_left hu1',
          dite_eq_left hs1, dite_eq_right hu1]
        dsimp only
        rw [ch.generic_q0_eq_neg_add hTwo ha0]
        change (Point.add (ch.biqQR hTwo) (ch.biqQ1 hTwo)).neg =
          Point.add (Point.add (ch.biqQR hTwo) (ch.biqQ1 hTwo)).neg .zero
        rw [Point.add_zero]
    · -- s1 ≠ 0: let t = s0/s1, m = a0*t + b0!
      set t := f.s.u0 / f.s.u1
      set m := ch.a0 * t + ch.b0
      by_cases hm : m = 0
      · -- Special case m = 0 (s = [-b0 : a0]): w.s = 0, w.t = s1² * d2/c3 ≠ 0, w.r = s1² * d3/c3!
        set c3 := ch.a0 ^ 2
        set d3 := ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1
        set c2 := ch.a0 * ch.a1 - 2 * ch.b0
        set d2 := ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0
        have hc3 : c3 ≠ 0 := ExplicitField.square_nonzero_of_nonzero ha0
        have hd2Ne : d2 ≠ 0 := by
          have : d2 = ch.a0 * (ch.a0 * ch.b2 - ch.a2 * ch.b0) := by dsimp only [d2]; ring1
          rw [this]; exact ExplicitField.mul_ne_zero ha0 hDetHt
        have htEq : ch.a0 * f.s.u0 + ch.b0 * f.s.u1 = 0 := by
          calc ch.a0 * f.s.u0 + ch.b0 * f.s.u1
              = (ch.a0 * (f.s.u0 / f.s.u1) + ch.b0) * f.s.u1 := by
                  have h1 : f.s.u0 / f.s.u1 * f.s.u1 = f.s.u0 := ExplicitField.div_mul_cancel _ hs1
                  calc ch.a0 * f.s.u0 + ch.b0 * f.s.u1
                      = ch.a0 * (f.s.u0 / f.s.u1 * f.s.u1) + ch.b0 * f.s.u1 := by rw [h1]
                    _ = (ch.a0 * (f.s.u0 / f.s.u1) + ch.b0) * f.s.u1 := by ring1
            _ = 0 * f.s.u1 := by change m * f.s.u1 = 0 * f.s.u1; rw [hm]
            _ = 0 := by ring1
        have hws : w.s = 0 := by rw [hwEq, htEq]; ring1
        have hwtEq : c3 * w.t = f.s.u1 ^ 2 * d2 := by
          rw [hwEq]; dsimp only [c3, d2]
          calc ch.a0 ^ 2 * (f.s.u1 * (ch.a2 * f.s.u0 + ch.b2 * f.s.u1))
              = ch.a0 * ch.a2 * f.s.u1 * (ch.a0 * f.s.u0 + ch.b0 * f.s.u1) +
                f.s.u1 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0) := by ring1
            _ = ch.a0 * ch.a2 * f.s.u1 * 0 + _ := by rw [htEq]
            _ = _ := by ring1
        have hwrEq : c3 * w.r = f.s.u1 ^ 2 * d3 := by
          rw [hwEq]; dsimp only [c3, d3]
          calc ch.a0 ^ 2 * (f.s.u0 ^ 2 + ch.a1 * f.s.u0 * f.s.u1 + ch.b1 * f.s.u1 ^ 2)
              = (ch.a0 * f.s.u0 - ch.b0 * f.s.u1 + ch.a0 * ch.a1 * f.s.u1) *
                  (ch.a0 * f.s.u0 + ch.b0 * f.s.u1) +
                f.s.u1 ^ 2 * (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1) := by ring1
            _ = _ * 0 + _ := by rw [htEq]
            _ = _ := by ring1
        have hOtherEqNegQ1 : ∀ (g : BiqFlag ch.mat), g.s = f.s → g.u.u0 ≠ 0 →
            ch.toElliptic hTwo g = (ch.biqQ1 hTwo).neg := by
          intro g hgs hgu0
          have hgs1 : ¬ g.s.u1 = 0 := by rw [hgs]; exact hs1
          rcases ch.biqCurve_eq_generic hTwo ha0 with ⟨_, _, _, hOnQ1, hQ1Eq⟩
          unfold toElliptic
          rw [dite_eq_left ha0, dite_eq_right hgs1, dite_eq_right hgu0, hQ1Eq]
          set Zg := g.u.u1 / g.u.u0
          have hSg0 : ch.a0 * (t * Zg) + ch.b0 * Zg = 0 := by
            calc ch.a0 * (t * Zg) + ch.b0 * Zg = m * Zg := by dsimp only [m]; ring1
              _ = 0 * Zg := by rw [hm]
              _ = 0 := by ring1
          have hd3Zg : d3 * Zg = -d2 := by
            have hB := g.onBiq
            rw [← evalBiq_transpose, hgs] at hB
            have hQuad : w.t * g.u.u0 ^ 2 + w.r * g.u.u0 * g.u.u1 = 0 := by
              have h0 : g.u.u0 ^ 2 * w.t + g.u.u0 * g.u.u1 * w.r + g.u.u1 ^ 2 * w.s = 0 := hB
              rw [hws] at h0
              calc w.t * g.u.u0 ^ 2 + w.r * g.u.u0 * g.u.u1
                  = g.u.u0 ^ 2 * w.t + g.u.u0 * g.u.u1 * w.r + g.u.u1 ^ 2 * 0 := by ring1
                _ = 0 := h0
            have hProd : (f.s.u1 ^ 2 * g.u.u0 ^ 2) * (d3 * Zg + d2) = 0 := by
              have hZmul : Zg * g.u.u0 = g.u.u1 := ExplicitField.div_mul_cancel _ hgu0
              calc (f.s.u1 ^ 2 * g.u.u0 ^ 2) * (d3 * Zg + d2)
                  = (f.s.u1 ^ 2 * d3) * g.u.u0 * (Zg * g.u.u0) + (f.s.u1 ^ 2 * d2) * g.u.u0 ^ 2 := by ring1
                _ = (c3 * w.r) * g.u.u0 * g.u.u1 + (c3 * w.t) * g.u.u0 ^ 2 := by
                      rw [hZmul, hwrEq, hwtEq]
                _ = c3 * (w.t * g.u.u0 ^ 2 + w.r * g.u.u0 * g.u.u1) := by ring1
                _ = c3 * 0 := by rw [hQuad]
                _ = 0 := by ring1
            have hSum0 := ExplicitField.eq_zero_of_mul_eq_zero_left
              (ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hs1)
                (ExplicitField.square_nonzero_of_nonzero hgu0)) hProd
            calc d3 * Zg = (d3 * Zg + d2) - d2 := by ring1
              _ = 0 - d2 := by rw [hSum0]
              _ = -d2 := by ring1
          apply Point.affine_ext
          · change -(c3 * (ch.a0 * (g.s.u0 / g.s.u1 * Zg) + ch.b0 * Zg)) = 0
            rw [hgs]; change -(c3 * (ch.a0 * (t * Zg) + ch.b0 * Zg)) = 0
            rw [hSg0]; ring1
          · change c3 * ((c3 * (ch.a0 * (g.s.u0 / g.s.u1 * Zg) + ch.b0 * Zg) + d3) * Zg) +
                (-c2 * -(c3 * (ch.a0 * (g.s.u0 / g.s.u1 * Zg) + ch.b0 * Zg)) + c3 * d2) / 2 = -(c3 * d2 / 2)
            rw [hgs]
            change c3 * ((c3 * (ch.a0 * (t * Zg) + ch.b0 * Zg) + d3) * Zg) +
                (-c2 * -(c3 * (ch.a0 * (t * Zg) + ch.b0 * Zg)) + c3 * d2) / 2 = -(c3 * d2 / 2)
            rw [hSg0]
            calc c3 * ((c3 * 0 + d3) * Zg) + (-c2 * -(c3 * 0) + c3 * d2) / 2
                = c3 * (d3 * Zg) + (0 + c3 * d2) / 2 := by
                    rw [ExplicitField.div_eq_mul_inv _ (2 : K), ExplicitField.div_eq_mul_inv _ (2 : K)]; ring1
              _ = c3 * -d2 + c3 * d2 / 2 := by
                    rw [hd3Zg, show (0 : K) + c3 * d2 = c3 * d2 by ring1]
              _ = -(c3 * d2 / 2 * 2) + c3 * d2 / 2 := by
                    rw [ExplicitField.div_mul_cancel _ hTwo]; ring1
              _ = -(c3 * d2 / 2) := by ring1
        have hGrp1 : Point.add (Point.add (ch.biqQR hTwo) (ch.biqQ1 hTwo)).neg (ch.biqQR hTwo).neg.neg =
            (ch.biqQ1 hTwo).neg := by
          rw [Point.neg_neg, Point.neg_add, Point.add_comm (ch.biqQR hTwo).neg,
            Point.add_assoc hTwo, Point.neg_add_cancel, Point.add_zero]
        have hGrp2 : Point.add (Point.add (ch.biqQR hTwo) (ch.biqQ1 hTwo)).neg (ch.biqQ1 hTwo).neg.neg =
            (ch.biqQR hTwo).neg := by
          rw [Point.neg_neg, Point.neg_add, Point.add_assoc hTwo, Point.neg_add_cancel, Point.add_zero]
        have hs1f' : ¬ f'.s.u1 = 0 := by rw [hsEq]; exact hs1
        by_cases hu0 : f.u.u0 = 0
        · have hfVal : ch.toElliptic hTwo f = (ch.biqQR hTwo).neg := by
            unfold toElliptic; rw [dite_eq_left ha0, dite_eq_right hs1, dite_eq_left hu0]
          rw [hfVal, hGrp1]
          by_cases hd3 : d3 = 0
          · have hwr0 : w.r = 0 := by
              apply ExplicitField.eq_zero_of_mul_eq_zero_left hc3
              rw [hwrEq, hd3]; ring1
            have hu0' : f'.u.u0 = 0 := by
              unfold f' BiqFlag.sigma1 BiqFlag.sigma2 BiqFlag.swap quadOtherRoot; dsimp only
              rw [dite_eq_right (fun h => h hu0)]; exact hwr0
            have hf'Val : ch.toElliptic hTwo f' = (ch.biqQR hTwo).neg := by
              unfold toElliptic; rw [dite_eq_left ha0, dite_eq_right hs1f', dite_eq_left hu0']
            rw [hf'Val]
            rcases ch.biqCurve_eq_generic hTwo ha0 with ⟨_, _, _, hOnQ1, hQ1Eq⟩
            have hQREqQ1 : ch.biqQR hTwo = ch.biqQ1 hTwo := by
              unfold biqQR; rw [dite_eq_left ha0, hQ1Eq]
              dsimp only [d3] at hd3
              apply Point.affine_ext
              · exact hd3
              · rw [hd3, show -(ch.a0 * ch.a1 - 2 * ch.b0) * 0 + ch.a0 ^ 2 *
                  (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0) =
                  ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0) by ring1]
            rw [hQREqQ1]
          · have hwrNe : w.r ≠ 0 := by
              intro h0
              have hP : f.s.u1 ^ 2 * d3 = 0 := by rw [← hwrEq, h0, mul_zero]
              exact ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hs1) hd3 hP
            have hu0' : f'.u.u0 ≠ 0 := by
              unfold f' BiqFlag.sigma1 BiqFlag.sigma2 BiqFlag.swap quadOtherRoot; dsimp only
              rw [dite_eq_right (fun h => h hu0)]; exact hwrNe
            exact hOtherEqNegQ1 f' hsEq hu0'
        · have hfVal : ch.toElliptic hTwo f = (ch.biqQ1 hTwo).neg := hOtherEqNegQ1 f rfl hu0
          have hu0' : f'.u.u0 = 0 := by
            unfold f' BiqFlag.sigma1 BiqFlag.sigma2 BiqFlag.swap quadOtherRoot; dsimp only
            rw [dite_eq_left hu0]; dsimp only; rw [hws]; ring1
          have hf'Val : ch.toElliptic hTwo f' = (ch.biqQR hTwo).neg := by
            unfold toElliptic; rw [dite_eq_left ha0, dite_eq_right hs1f', dite_eq_left hu0']
          rw [hfVal, hf'Val, hGrp2]
      · -- General case m ≠ 0: w.s = s1² * m ≠ 0, so u0 ≠ 0 and u'0 ≠ 0, apply generic_parabola_sigma1!
        have hwsNe : w.s ≠ 0 := by
          rw [hwEq]
          have hEq : f.s.u1 * (ch.a0 * f.s.u0 + ch.b0 * f.s.u1) = f.s.u1 ^ 2 * m := by
            have h1 : f.s.u0 / f.s.u1 * f.s.u1 = f.s.u0 := ExplicitField.div_mul_cancel _ hs1
            dsimp only [m, t]
            calc f.s.u1 * (ch.a0 * f.s.u0 + ch.b0 * f.s.u1)
                = f.s.u1 * (ch.a0 * (f.s.u0 / f.s.u1 * f.s.u1) + ch.b0 * f.s.u1) := by rw [h1]
              _ = f.s.u1 ^ 2 * (ch.a0 * (f.s.u0 / f.s.u1) + ch.b0) := by ring1
          rw [hEq]
          exact ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hs1) hm
        have hVieta := quadOtherRoot_vieta_div0 hwsNe (Or.inr (Or.inr hwsNe)) f.u (by
          have hB := f.onBiq; rw [← evalBiq_transpose] at hB
          have h0 : f.u.u0 ^ 2 * w.t + f.u.u0 * f.u.u1 * w.r + f.u.u1 ^ 2 * w.s = 0 := hB
          calc w.t * f.u.u0 ^ 2 + w.r * f.u.u0 * f.u.u1 + w.s * f.u.u1 ^ 2
              = f.u.u0 ^ 2 * w.t + f.u.u0 * f.u.u1 * w.r + f.u.u1 ^ 2 * w.s := by ring1
            _ = 0 := h0)
        have hu0 : f.u.u0 ≠ 0 := hVieta.1
        have hu0' : f'.u.u0 ≠ 0 := hVieta.2.1
        set Z1 := f.u.u1 / f.u.u0
        set Z2 := f'.u.u1 / f'.u.u0
        have hwsEq : w.s = f.s.u1 ^ 2 * m := by
          rw [hwEq]; dsimp only [m, t]
          have h1 : f.s.u0 / f.s.u1 * f.s.u1 = f.s.u0 := ExplicitField.div_mul_cancel _ hs1
          calc f.s.u1 * (ch.a0 * f.s.u0 + ch.b0 * f.s.u1)
              = f.s.u1 * (ch.a0 * (f.s.u0 / f.s.u1 * f.s.u1) + ch.b0 * f.s.u1) := by rw [h1]
            _ = f.s.u1 ^ 2 * (ch.a0 * (f.s.u0 / f.s.u1) + ch.b0) := by ring1
        have hwrEq : w.r = f.s.u1 ^ 2 * (t ^ 2 + ch.a1 * t + ch.b1) := by
          rw [hwEq]; dsimp only [t]
          have h1 : f.s.u0 / f.s.u1 * f.s.u1 = f.s.u0 := ExplicitField.div_mul_cancel _ hs1
          calc f.s.u0 ^ 2 + ch.a1 * f.s.u0 * f.s.u1 + ch.b1 * f.s.u1 ^ 2
              = (f.s.u0 / f.s.u1 * f.s.u1) ^ 2 + ch.a1 * (f.s.u0 / f.s.u1 * f.s.u1) * f.s.u1 +
                  ch.b1 * f.s.u1 ^ 2 := by rw [h1]
            _ = f.s.u1 ^ 2 * ((f.s.u0 / f.s.u1) ^ 2 + ch.a1 * (f.s.u0 / f.s.u1) + ch.b1) := by ring1
        have hwtEq : w.t = f.s.u1 ^ 2 * (ch.a2 * t + ch.b2) := by
          rw [hwEq]; dsimp only [t]
          have h1 : f.s.u0 / f.s.u1 * f.s.u1 = f.s.u0 := ExplicitField.div_mul_cancel _ hs1
          calc f.s.u1 * (ch.a2 * f.s.u0 + ch.b2 * f.s.u1)
              = f.s.u1 * (ch.a2 * (f.s.u0 / f.s.u1 * f.s.u1) + ch.b2 * f.s.u1) := by rw [h1]
            _ = f.s.u1 ^ 2 * (ch.a2 * (f.s.u0 / f.s.u1) + ch.b2) := by ring1
        have hSum : m * (Z1 + Z2) = -(t ^ 2 + ch.a1 * t + ch.b1) := by
          have hS : w.s * (Z1 + Z2) = -w.r := hVieta.2.2.1
          rw [hwsEq, hwrEq] at hS
          apply ExplicitField.eq_of_mul_eq_mul_left (ExplicitField.square_nonzero_of_nonzero hs1)
          calc f.s.u1 ^ 2 * (m * (Z1 + Z2)) = f.s.u1 ^ 2 * m * (Z1 + Z2) := by ring1
            _ = -(f.s.u1 ^ 2 * (t ^ 2 + ch.a1 * t + ch.b1)) := hS
            _ = f.s.u1 ^ 2 * -(t ^ 2 + ch.a1 * t + ch.b1) := by ring1
        have hProd : m * (Z1 * Z2) = ch.a2 * t + ch.b2 := by
          have hP : w.s * (Z1 * Z2) = w.t := hVieta.2.2.2
          rw [hwsEq, hwtEq] at hP
          apply ExplicitField.eq_of_mul_eq_mul_left (ExplicitField.square_nonzero_of_nonzero hs1)
          calc f.s.u1 ^ 2 * (m * (Z1 * Z2)) = f.s.u1 ^ 2 * m * (Z1 * Z2) := by ring1
            _ = f.s.u1 ^ 2 * (ch.a2 * t + ch.b2) := hP
        have hs1f' : ¬ f'.s.u1 = 0 := by rw [hsEq]; exact hs1
        unfold toElliptic
        rw [dite_eq_left ha0, dite_eq_left ha0, dite_eq_right hs1f', dite_eq_right hu0',
          dite_eq_right hs1, dite_eq_right hu0]
        have hPar := ch.generic_parabola_sigma1 hTwo ha0 t Z1 Z2 hm hSum hProd
        have hEq1 : Point.affine (-(ch.a0 ^ 2 * (ch.a0 * (t * Z1) + ch.b0 * Z1)))
            (ch.a0 ^ 2 * ((ch.a0 ^ 2 * (ch.a0 * (t * Z1) + ch.b0 * Z1) +
              (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * Z1) +
              (-(ch.a0 * ch.a1 - 2 * ch.b0) *
                -(ch.a0 ^ 2 * (ch.a0 * (t * Z1) + ch.b0 * Z1)) +
                ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2)
            (ch.generic_affine_onCurve hTwo ha0 (ch.affine_chart_eq f hu0 hs1)) =
            Point.affine (-(ch.a0 ^ 2 * ((ch.a0 * t + ch.b0) * Z1)))
              (ch.a0 ^ 2 * ((ch.a0 ^ 2 * ((ch.a0 * t + ch.b0) * Z1) +
                (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * Z1) +
                (-(ch.a0 * ch.a1 - 2 * ch.b0) *
                  -(ch.a0 ^ 2 * ((ch.a0 * t + ch.b0) * Z1)) +
                  ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2)
              (by
                have h := ch.generic_affine_onCurve hTwo ha0 (ch.affine_chart_eq f hu0 hs1)
                dsimp only at h ⊢
                have hS : ch.a0 * (t * Z1) + ch.b0 * Z1 = (ch.a0 * t + ch.b0) * Z1 := by ring1
                rw [hS] at h; exact h) := by
          apply Point.affine_ext
          · ring1
          · rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
        have hEq2 : Point.affine (-(ch.a0 ^ 2 * (ch.a0 * (f'.s.u0 / f'.s.u1 * Z2) + ch.b0 * Z2)))
            (ch.a0 ^ 2 * ((ch.a0 ^ 2 * (ch.a0 * (f'.s.u0 / f'.s.u1 * Z2) + ch.b0 * Z2) +
              (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * Z2) +
              (-(ch.a0 * ch.a1 - 2 * ch.b0) *
                -(ch.a0 ^ 2 * (ch.a0 * (f'.s.u0 / f'.s.u1 * Z2) + ch.b0 * Z2)) +
                ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2)
            (ch.generic_affine_onCurve hTwo ha0 (ch.affine_chart_eq f' hu0' hs1f')) =
            Point.affine (-(ch.a0 ^ 2 * ((ch.a0 * t + ch.b0) * Z2)))
              (ch.a0 ^ 2 * ((ch.a0 ^ 2 * ((ch.a0 * t + ch.b0) * Z2) +
                (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * Z2) +
                (-(ch.a0 * ch.a1 - 2 * ch.b0) *
                  -(ch.a0 ^ 2 * ((ch.a0 * t + ch.b0) * Z2)) +
                  ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2)
              (by
                have h := ch.generic_affine_onCurve hTwo ha0 (ch.affine_chart_eq f' hu0' hs1f')
                dsimp only at h ⊢
                rw [hsEq] at h
                have hS : ch.a0 * (t * Z2) + ch.b0 * Z2 = (ch.a0 * t + ch.b0) * Z2 := by ring1
                rw [hS] at h; exact h) := by
          apply Point.affine_ext
          · rw [hsEq]; ring1
          · rw [hsEq]
            change ch.a0 ^ 2 * ((ch.a0 ^ 2 * (ch.a0 * (t * Z2) + ch.b0 * Z2) +
                (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * Z2) +
                (-(ch.a0 * ch.a1 - 2 * ch.b0) *
                  -(ch.a0 ^ 2 * (ch.a0 * (t * Z2) + ch.b0 * Z2)) +
                  ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2 =
              ch.a0 ^ 2 * ((ch.a0 ^ 2 * ((ch.a0 * t + ch.b0) * Z2) +
                (ch.b0 ^ 2 - ch.a0 * ch.a1 * ch.b0 + ch.a0 ^ 2 * ch.b1)) * Z2) +
                (-(ch.a0 * ch.a1 - 2 * ch.b0) *
                  -(ch.a0 ^ 2 * ((ch.a0 * t + ch.b0) * Z2)) +
                  ch.a0 ^ 2 * (ch.a0 ^ 2 * ch.b2 - ch.a0 * ch.a2 * ch.b0)) / 2
            rw [ExplicitField.div_eq_mul_inv _ (2 : K), ExplicitField.div_eq_mul_inv _ (2 : K)]; ring1
        dsimp only
        rw [hEq1, hEq2]
        exact hPar _ _
  · -- Inflection branch: a₀ = 0 (biqQR = .zero, b₀ ≠ 0!)
    have ha0' : ch.a0 = 0 := by
      by_cases h : ch.a0 = 0
      · exact h
      · exact False.elim (ha0 h)
    have hAb : ch.a2 * ch.b0 ≠ 0 := by
      intro h0; apply hDetHt; rw [ha0']
      calc 0 * ch.b2 - ch.a2 * ch.b0 = -(ch.a2 * ch.b0) := by ring1
        _ = -0 := by rw [h0]
        _ = 0 := by ring1
    have hb0Ne : ch.b0 ≠ 0 := fun h => hAb (by rw [h, mul_zero])
    have hQRZero : ch.biqQR hTwo = .zero := by unfold biqQR; rw [dite_eq_right ha0]
    rw [hQRZero, Point.zero_add]
    by_cases hs1 : f.s.u1 = 0
    · -- w = (0, s0², 0), swaps [1:0] (q₀ → -Q₁) ↔ [0:1] (σ₁(q₀) → .zero)!
      have hs0 : f.s.u0 ≠ 0 := by
        rcases f.s.nonzero with h0 | h1
        · exact h0
        · exact False.elim (h1 hs1)
      have hwt : w.t = 0 := by rw [hwEq, hs1]; ring1
      have hwr : w.r = f.s.u0 ^ 2 := by rw [hwEq, hs1]; ring1
      have hws : w.s = 0 := by rw [hwEq, hs1]; ring1
      have hwrNe : w.r ≠ 0 := by rw [hwr]; exact ExplicitField.square_nonzero_of_nonzero hs0
      have hs1f' : f'.s.u1 = 0 := by rw [hsEq]; exact hs1
      by_cases hu1 : f.u.u1 = 0
      · have hu0 : f.u.u0 ≠ 0 := by
          rcases f.u.nonzero with h0 | h1
          · exact h0
          · exact False.elim (h1 hu1)
        have hu1' : f'.u.u1 ≠ 0 := by
          unfold f' BiqFlag.sigma1 BiqFlag.sigma2 BiqFlag.swap quadOtherRoot; dsimp only
          rw [dite_eq_left hu0]; dsimp only
          rw [hws, zero_mul, add_zero]
          exact ExplicitField.mul_ne_zero hwrNe hu0
        unfold toElliptic
        rw [dite_eq_right ha0, dite_eq_right ha0, dite_eq_left hs1f', dite_eq_right hu1',
          dite_eq_left hs1, dite_eq_left hu1, Point.neg_neg, Point.neg_add_cancel]
      · have hu0 : f.u.u0 = 0 := by
          have hB := f.onBiq; rw [evalBiq_chart, hs1] at hB
          have hProd : (f.s.u0 ^ 2 * f.u.u1) * f.u.u0 = 0 := by
            calc (f.s.u0 ^ 2 * f.u.u1) * f.u.u0
                = f.s.u0 ^ 2 * (f.u.u0 * f.u.u1) +
                  f.s.u0 * 0 * (ch.a2 * f.u.u0 ^ 2 + ch.a1 * f.u.u0 * f.u.u1 + ch.a0 * f.u.u1 ^ 2) +
                  0 ^ 2 * (ch.b2 * f.u.u0 ^ 2 + ch.b1 * f.u.u0 * f.u.u1 + ch.b0 * f.u.u1 ^ 2) := by ring1
              _ = 0 := hB
          exact ExplicitField.eq_zero_of_mul_eq_zero_left
            (ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero hs0) hu1) hProd
        have hu1' : f'.u.u1 = 0 := by
          unfold f' BiqFlag.sigma1 BiqFlag.sigma2 BiqFlag.swap quadOtherRoot; dsimp only
          rw [dite_eq_right (fun h => h hu0)]; dsimp only
          rw [hwt]; ring1
        unfold toElliptic
        rw [dite_eq_right ha0, dite_eq_right ha0, dite_eq_left hs1f', dite_eq_left hu1',
          dite_eq_left hs1, dite_eq_right hu1]; rfl
    · -- Inflection s1 ≠ 0: w.s = b0 * s1² ≠ 0, line Y = -(t + a1/2) X + b0*a2/2 through (Q₁, P₁, P₂)!
      have hwsEq : w.s = ch.b0 * f.s.u1 ^ 2 := by rw [hwEq, ha0']; ring1
      have hwsNe : w.s ≠ 0 := by
        rw [hwsEq]; exact ExplicitField.mul_ne_zero hb0Ne (ExplicitField.square_nonzero_of_nonzero hs1)
      have hVieta := quadOtherRoot_vieta_div0 hwsNe (Or.inr (Or.inr hwsNe)) f.u (by
        have hB := f.onBiq; rw [← evalBiq_transpose] at hB
        have h0 : f.u.u0 ^ 2 * w.t + f.u.u0 * f.u.u1 * w.r + f.u.u1 ^ 2 * w.s = 0 := hB
        calc w.t * f.u.u0 ^ 2 + w.r * f.u.u0 * f.u.u1 + w.s * f.u.u1 ^ 2
            = f.u.u0 ^ 2 * w.t + f.u.u0 * f.u.u1 * w.r + f.u.u1 ^ 2 * w.s := by ring1
          _ = 0 := h0)
      set t := f.s.u0 / f.s.u1
      set Z1 := f.u.u1 / f.u.u0
      set Z2 := f'.u.u1 / f'.u.u0
      have hwrEq : w.r = f.s.u1 ^ 2 * (t ^ 2 + ch.a1 * t + ch.b1) := by
        rw [hwEq]; dsimp only [t]
        have h1 : f.s.u0 / f.s.u1 * f.s.u1 = f.s.u0 := ExplicitField.div_mul_cancel _ hs1
        calc f.s.u0 ^ 2 + ch.a1 * f.s.u0 * f.s.u1 + ch.b1 * f.s.u1 ^ 2
            = (f.s.u0 / f.s.u1 * f.s.u1) ^ 2 + ch.a1 * (f.s.u0 / f.s.u1 * f.s.u1) * f.s.u1 +
                ch.b1 * f.s.u1 ^ 2 := by rw [h1]
          _ = f.s.u1 ^ 2 * ((f.s.u0 / f.s.u1) ^ 2 + ch.a1 * (f.s.u0 / f.s.u1) + ch.b1) := by ring1
      have hwtEq : w.t = f.s.u1 ^ 2 * (ch.a2 * t + ch.b2) := by
        rw [hwEq]; dsimp only [t]
        have h1 : f.s.u0 / f.s.u1 * f.s.u1 = f.s.u0 := ExplicitField.div_mul_cancel _ hs1
        calc f.s.u1 * (ch.a2 * f.s.u0 + ch.b2 * f.s.u1)
            = f.s.u1 * (ch.a2 * (f.s.u0 / f.s.u1 * f.s.u1) + ch.b2 * f.s.u1) := by rw [h1]
          _ = f.s.u1 ^ 2 * (ch.a2 * (f.s.u0 / f.s.u1) + ch.b2) := by ring1
      have hSum : ch.b0 * (Z1 + Z2) = -(t ^ 2 + ch.a1 * t + ch.b1) := by
        have hS : w.s * (Z1 + Z2) = -w.r := hVieta.2.2.1
        rw [hwsEq, hwrEq] at hS
        apply ExplicitField.eq_of_mul_eq_mul_left (ExplicitField.square_nonzero_of_nonzero hs1)
        calc f.s.u1 ^ 2 * (ch.b0 * (Z1 + Z2)) = ch.b0 * f.s.u1 ^ 2 * (Z1 + Z2) := by ring1
          _ = -(f.s.u1 ^ 2 * (t ^ 2 + ch.a1 * t + ch.b1)) := hS
          _ = f.s.u1 ^ 2 * -(t ^ 2 + ch.a1 * t + ch.b1) := by ring1
      have hProd : ch.b0 * (Z1 * Z2) = ch.a2 * t + ch.b2 := by
        have hP : w.s * (Z1 * Z2) = w.t := hVieta.2.2.2
        rw [hwsEq, hwtEq] at hP
        apply ExplicitField.eq_of_mul_eq_mul_left (ExplicitField.square_nonzero_of_nonzero hs1)
        calc f.s.u1 ^ 2 * (ch.b0 * (Z1 * Z2)) = ch.b0 * f.s.u1 ^ 2 * (Z1 * Z2) := by ring1
          _ = f.s.u1 ^ 2 * (ch.a2 * t + ch.b2) := hP
      rcases ch.biqCurve_eq_inflection hTwo ha0' with ⟨hB2, hB4, _, hOnQ1, hQ1Eq⟩
      have h4 := four_ne_zero hTwo
      have hs1f' : ¬ f'.s.u1 = 0 := by rw [hsEq]; exact hs1
      unfold toElliptic
      rw [dite_eq_right ha0, dite_eq_right ha0, dite_eq_right hs1f', dite_eq_right hs1, hQ1Eq]
      dsimp only
      rw [← Point.neg_add]
      have hF'Eq : ∀ hOn, Point.affine (-(ch.b0 * Z2))
            (ch.b0 * (f'.s.u0 / f'.s.u1 * Z2 + (ch.a2 + ch.a1 * Z2) / 2)) hOn =
          Point.affine (-(ch.b0 * Z2))
            (ch.b0 * (t * Z2 + (ch.a2 + ch.a1 * Z2) / 2))
            (by
              have h := ch.inflection_affine_onCurve hTwo ha0' (Zc := Z2) (sc := f'.s.u0 / f'.s.u1 * Z2)
                (by
                  have hE := ch.affine_chart_eq f' hVieta.2.1 hs1f'
                  rw [ha0'] at hE
                  calc (f'.s.u0 / f'.s.u1 * Z2) ^ 2 + (ch.a2 + ch.a1 * Z2) * (f'.s.u0 / f'.s.u1 * Z2) +
                        (ch.b2 * Z2 + ch.b1 * Z2 ^ 2 + ch.b0 * Z2 ^ 3)
                      = (f'.s.u0 / f'.s.u1 * Z2) ^ 2 + (ch.a2 + ch.a1 * Z2 + 0 * Z2 ^ 2) *
                          (f'.s.u0 / f'.s.u1 * Z2) + (ch.b2 * Z2 + ch.b1 * Z2 ^ 2 + ch.b0 * Z2 ^ 3) := by ring1
                    _ = 0 := hE)
              rw [hsEq] at h; exact h) := by
        intro hOn; apply Point.affine_ext rfl; rw [hsEq]
      rw [hF'Eq]
      have hCol : ∀ hOn1 hOn2, Point.add (Point.affine 0 (ch.b0 * ch.a2 / 2) hOnQ1)
          (Point.affine (-(ch.b0 * Z1)) (ch.b0 * (t * Z1 + (ch.a2 + ch.a1 * Z1) / 2)) hOn1) =
          (Point.affine (-(ch.b0 * Z2)) (ch.b0 * (t * Z2 + (ch.a2 + ch.a1 * Z2) / 2)) hOn2).neg := by
        intro hOn1 hOn2
        apply Point.add_eq_neg_of_line_factor hTwo (lam := -(t + ch.a1 / 2)) (nu := ch.b0 * ch.a2 / 2)
        · ring1
        · rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
            ExplicitField.div_eq_mul_inv]; ring1
        · rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
            ExplicitField.div_eq_mul_inv]; ring1
        · rw [hB2]
          apply ExplicitField.eq_of_mul_eq_mul_right h4
          have h2a : ch.a1 / 2 * 2 = ch.a1 := ExplicitField.div_mul_cancel _ hTwo
          have h4a : ch.a1 ^ 2 / 4 * 4 = ch.a1 ^ 2 := ExplicitField.div_mul_cancel _ h4
          calc (0 + -(ch.b0 * Z1) + -(ch.b0 * Z2)) * 4
              = -4 * (ch.b0 * (Z1 + Z2)) := by ring1
            _ = -4 * -(t ^ 2 + ch.a1 * t + ch.b1) := by rw [hSum]
            _ = 4 * t ^ 2 + 4 * t * (ch.a1 / 2 * 2) + (ch.a1 / 2 * 2) ^ 2 -
                  (ch.a1 ^ 2 / 4 * 4) + 4 * ch.b1 := by rw [h2a, h4a]; ring1
            _ = ((-(t + ch.a1 / 2)) ^ 2 - (ch.a1 ^ 2 / 4 - ch.b1)) * 4 := by ring1
        · rw [hB4]
          apply ExplicitField.eq_of_mul_eq_mul_right hTwo
          have h2a : ch.a1 / 2 * 2 = ch.a1 := ExplicitField.div_mul_cancel _ hTwo
          have h2b : ch.b0 * ch.a2 / 2 * 2 = ch.b0 * ch.a2 := ExplicitField.div_mul_cancel _ hTwo
          have h2a12 : ch.a1 * ch.a2 / 2 * 2 = ch.a1 * ch.a2 := ExplicitField.div_mul_cancel _ hTwo
          calc (0 * -(ch.b0 * Z1) + -(ch.b0 * Z1) * -(ch.b0 * Z2) + -(ch.b0 * Z2) * 0) * 2
              = 2 * ch.b0 * (ch.b0 * (Z1 * Z2)) := by ring1
            _ = 2 * ch.b0 * (ch.a2 * t + ch.b2) := by rw [hProd]
            _ = -ch.b0 * (ch.a1 * ch.a2 / 2 * 2 - 2 * ch.b2) +
                  2 * t * (ch.b0 * ch.a2 / 2 * 2) + (ch.a1 / 2 * 2) * (ch.b0 * ch.a2 / 2 * 2) := by
                  rw [h2a, h2b, h2a12]; ring1
            _ = (-ch.b0 * (ch.a1 * ch.a2 / 2 - ch.b2) -
                  2 * -(t + ch.a1 / 2) * (ch.b0 * ch.a2 / 2)) * 2 := by ring1
      rw [hCol, Point.neg_neg]

/-- **Poncelet Translation Theorem on `BiqChart`**:
`toElliptic (f.step) = toElliptic f + Q₁`. -/
theorem toElliptic_step [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K)
    (f : BiqFlag ch.mat) :
    ch.toElliptic hTwo (f.step ch.mat_det_ne_zero) =
      Point.add (ch.toElliptic hTwo f) (ch.biqQ1 hTwo) := by
  unfold BiqFlag.step
  rw [ch.toElliptic_sigma2 hTwo, ch.toElliptic_sigma1 hTwo, Point.neg_add,
    Point.neg_neg, Point.neg_neg]
  calc Point.add (ch.biqQR hTwo).neg
        (Point.add (Point.add (ch.biqQR hTwo) (ch.biqQ1 hTwo)) (ch.toElliptic hTwo f))
      = Point.add (Point.add (ch.biqQR hTwo).neg (Point.add (ch.biqQR hTwo) (ch.biqQ1 hTwo)))
          (ch.toElliptic hTwo f) := (Point.add_assoc hTwo _ _ _).symm
    _ = Point.add (Point.add (Point.add (ch.biqQR hTwo).neg (ch.biqQR hTwo)) (ch.biqQ1 hTwo))
          (ch.toElliptic hTwo f) := by rw [← Point.add_assoc hTwo (ch.biqQR hTwo).neg]
    _ = Point.add (ch.biqQ1 hTwo) (ch.toElliptic hTwo f) := by
          rw [Point.neg_add_cancel, Point.zero_add]
    _ = Point.add (ch.toElliptic hTwo f) (ch.biqQ1 hTwo) := Point.add_comm _ _

/-- **Inverse Poncelet Translation Theorem on `BiqChart`**:
`toElliptic (f.stepInv) = toElliptic f - Q₁`. -/
theorem toElliptic_stepInv [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K)
    (f : BiqFlag ch.mat) :
    ch.toElliptic hTwo (f.stepInv ch.mat_det_ne_zero) =
      Point.add (ch.toElliptic hTwo f) (ch.biqQ1 hTwo).neg := by
  unfold BiqFlag.stepInv
  rw [ch.toElliptic_sigma1 hTwo, ch.toElliptic_sigma2 hTwo, Point.neg_add, Point.neg_add,
    Point.neg_neg, Point.neg_neg]
  -- (-(QR) + (-Q1)) + (QR + P) = P + (-Q1)
  calc Point.add (Point.add (ch.biqQR hTwo).neg (ch.biqQ1 hTwo).neg)
        (Point.add (ch.biqQR hTwo) (ch.toElliptic hTwo f))
      = Point.add (ch.biqQ1 hTwo).neg
          (Point.add (ch.biqQR hTwo).neg (Point.add (ch.biqQR hTwo) (ch.toElliptic hTwo f))) := by
            rw [Point.add_comm (ch.biqQR hTwo).neg (ch.biqQ1 hTwo).neg, Point.add_assoc hTwo]
    _ = Point.add (ch.biqQ1 hTwo).neg
          (Point.add (Point.add (ch.biqQR hTwo).neg (ch.biqQR hTwo)) (ch.toElliptic hTwo f)) := by
            rw [Point.add_assoc hTwo]
    _ = Point.add (ch.biqQ1 hTwo).neg (ch.toElliptic hTwo f) := by
            rw [Point.neg_add_cancel, Point.zero_add]
    _ = Point.add (ch.toElliptic hTwo f) (ch.biqQ1 hTwo).neg := Point.add_comm _ _

end BiqChart

/-! ## Iterated biquadratic steps and lifting to `PonceletFlag C D` -/

namespace BiqFlag

/-- Iterated forward biquadratic step `Tⁿ(f)`. -/
private def iterateStep [DecidableEq K] {H : Mat3 K} (hDet : H.det ≠ 0) :
    Nat → BiqFlag H → BiqFlag H
  | 0, f => f
  | n + 1, f => (iterateStep hDet n f).step hDet

/-- Iterated inverse biquadratic step `T⁻ⁿ(f)`. -/
private def iterateStepInv [DecidableEq K] {H : Mat3 K} (hDet : H.det ≠ 0) :
    Nat → BiqFlag H → BiqFlag H
  | 0, f => f
  | n + 1, f => (iterateStepInv hDet n f).stepInv hDet

/-- `BiqFlag.sigma2` respects `BiqFlag.Eq`. -/
private theorem sigma2_congr [DecidableEq K] {H : Mat3 K} (hDet : H.det ≠ 0)
    {f₁ f₂ : BiqFlag H} (h : f₁.Eq f₂) :
    (f₁.sigma2 hDet).Eq (f₂.sigma2 hDet) := by
  refine ⟨h.1, ?_⟩
  rcases P1Point.projEq_veronese_of_eq h.1 with ⟨c, hc, hvu⟩
  set v₁ := H.mulVec f₁.u.veronese
  set v₂ := H.mulVec f₂.u.veronese
  have hvEq : v₁ = Vec3.scale c v₂ := by
    dsimp only [v₁, v₂]; rw [hvu, Mat3.mulVec_scale]
  have hNZ₂ : v₂.t ≠ 0 ∨ v₂.r ≠ 0 ∨ v₂.s ≠ 0 := by
    have huNe : f₂.u.veronese ≠ Vec3.zero := by
      intro h0
      rcases f₂.u.nonzero with h1 | h2
      · exact ExplicitField.square_nonzero_of_nonzero h1 (congrArg Vec3.t h0)
      · exact ExplicitField.square_nonzero_of_nonzero h2 (congrArg Vec3.s h0)
    exact vec_ne_zero_cases (Mat3.mulVec_ne_zero hDet huNe)
  have hRootOf : ∀ (s : P1Point K), evalBiq H f₂.u s = 0 →
      v₂.t * s.u0 ^ 2 + v₂.r * s.u0 * s.u1 + v₂.s * s.u1 ^ 2 = 0 := by
    intro s hs
    unfold evalBiq P1Point.veronese Vec3.dot at hs; dsimp only at hs
    calc v₂.t * s.u0 ^ 2 + v₂.r * s.u0 * s.u1 + v₂.s * s.u1 ^ 2
        = s.u0 ^ 2 * v₂.t + s.u0 * s.u1 * v₂.r + s.u1 ^ 2 * v₂.s := by ring1
      _ = 0 := hs
  have hRoot2 := hRootOf f₂.s f₂.onBiq
  have hRoot1' : v₂.t * (f₁.sigma2 hDet).s.u0 ^ 2 + v₂.r * (f₁.sigma2 hDet).s.u0 * (f₁.sigma2 hDet).s.u1 +
      v₂.s * (f₁.sigma2 hDet).s.u1 ^ 2 = 0 :=
    hRootOf (f₁.sigma2 hDet).s (evalBiq_eq_zero_of_eq h.1 (P1Point.eq_refl _) (f₁.sigma2 hDet).onBiq)
  rcases quadOtherRoot_unique v₂.t v₂.r v₂.s hNZ₂ hRoot2 hRoot1' with hEq2 | hEqOther
  · -- (f₁.sigma2).s ≃₁ f₂.s ≃₁ f₁.s, so disc(v₁) = 0, so disc(v₂) = 0, so (f₂.sigma2).s ≃₁ f₂.s!
    have hFix1 : (f₁.sigma2 hDet).s.Eq f₁.s := P1Point.eq_trans hEq2 (P1Point.eq_symm h.2)
    have hDisc1 : v₁.r ^ 2 - 4 * v₁.t * v₁.s = 0 := by
      unfold BiqFlag.sigma2 at hFix1; dsimp only at hFix1
      exact (quadOtherRoot_fixed_iff v₁.t v₁.r v₁.s _ f₁.s _).mp hFix1
    have hDisc2 : v₂.r ^ 2 - 4 * v₂.t * v₂.s = 0 := by
      rw [hvEq] at hDisc1
      unfold Vec3.scale at hDisc1; dsimp only at hDisc1
      have hFac : c ^ 2 * (v₂.r ^ 2 - 4 * v₂.t * v₂.s) = 0 := by
        calc c ^ 2 * (v₂.r ^ 2 - 4 * v₂.t * v₂.s) = (c * v₂.r) ^ 2 - 4 * (c * v₂.t) * (c * v₂.s) := by ring1
          _ = 0 := hDisc1
      exact ExplicitField.eq_zero_of_mul_eq_zero_left (ExplicitField.square_nonzero_of_nonzero hc) hFac
    have hFix2 : (f₂.sigma2 hDet).s.Eq f₂.s :=
      (quadOtherRoot_fixed_iff v₂.t v₂.r v₂.s hNZ₂ f₂.s hRoot2).mpr hDisc2
    exact P1Point.eq_trans hEq2 (P1Point.eq_symm hFix2)
  · exact hEqOther

/-- `BiqFlag.sigma1` respects `BiqFlag.Eq`. -/
private theorem sigma1_congr [DecidableEq K] {H : Mat3 K} (hDet : H.det ≠ 0)
    {f₁ f₂ : BiqFlag H} (h : f₁.Eq f₂) :
    (f₁.sigma1 hDet).Eq (f₂.sigma1 hDet) := by
  have hDetT : H.transpose.det ≠ 0 := by rw [Mat3.det_transpose]; exact hDet
  have hS := sigma2_congr hDetT (f₁ := f₁.swap) (f₂ := f₂.swap) ⟨h.2, h.1⟩
  exact ⟨hS.2, hS.1⟩

/-- `BiqFlag.step` respects `BiqFlag.Eq`. -/
private theorem step_congr [DecidableEq K] {H : Mat3 K} (hDet : H.det ≠ 0)
    {f₁ f₂ : BiqFlag H} (h : f₁.Eq f₂) :
    (f₁.step hDet).Eq (f₂.step hDet) :=
  sigma2_congr hDet (sigma1_congr hDet h)

/-- `BiqFlag.stepInv` respects `BiqFlag.Eq`. -/
private theorem stepInv_congr [DecidableEq K] {H : Mat3 K} (hDet : H.det ≠ 0)
    {f₁ f₂ : BiqFlag H} (h : f₁.Eq f₂) :
    (f₁.stepInv hDet).Eq (f₂.stepInv hDet) :=
  sigma1_congr hDet (sigma2_congr hDet h)

/-- `BiqFlag.swap` intertwines `iterateStep` with `iterateStepInv`. -/
private theorem swap_iterateStep [DecidableEq K] {H : Mat3 K} (hDet : H.det ≠ 0) :
    ∀ (n : Nat) (f : BiqFlag H),
      (f.iterateStep hDet n).swap.Eq
        (f.swap.iterateStepInv (by rw [Mat3.det_transpose]; exact hDet) n)
  | 0, f => eq_refl f.swap
  | n + 1, f => by
      have hDetT : H.transpose.det ≠ 0 := by rw [Mat3.det_transpose]; exact hDet
      have ih := swap_iterateStep hDet n f
      set g := f.iterateStep hDet n
      -- (g.step).swap = ((g.sigma1).sigma2).swap ≃ (g.sigma1).swap.sigma1 = (g.swap.sigma2).sigma1 = g.swap.stepInv
      have h1 : (g.step hDet).swap.Eq ((g.sigma1 hDet).swap.sigma1 hDetT) :=
        swap_sigma2 hDet (g.sigma1 hDet)
      have h2 : ((g.sigma1 hDet).swap.sigma1 hDetT).Eq (g.swap.stepInv hDetT) := eq_refl _
      exact eq_trans h1 (eq_trans h2 (stepInv_congr hDetT ih))

end BiqFlag

/-- `biqToFlag` intertwines `BiqFlag.iterateStep` with `PonceletFlag.iterateStep`. -/
private theorem biqToFlag_iterateStep [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (cp : ConicParam C) (dp : ConicParam D.dual) :
    ∀ (n : Nat) (f : BiqFlag (dp.mat.transpose.mul cp.mat)),
      (biqToFlag hTwo cp dp (f.iterateStep (incidence_det_ne_zero hTwo cp dp) n)).Eq
        ((biqToFlag hTwo cp dp f).iterateStep hTwo n)
  | 0, _ => PonceletFlag.Eq.refl _
  | n + 1, f => by
      have ih := biqToFlag_iterateStep hTwo cp dp n f
      have hStep := biqToFlag_step hTwo cp dp (f.iterateStep (incidence_det_ne_zero hTwo cp dp) n)
      exact PonceletFlag.Eq.trans hStep (PonceletFlag.step_congr hTwo ih)

/-- `BiqChart.toElliptic` intertwines `BiqFlag.iterateStep` with `Point.nsmul`. -/
private theorem BiqChart.toElliptic_iterateStep [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K) :
    ∀ (n : Nat) (f : BiqFlag ch.mat),
      ch.toElliptic hTwo (f.iterateStep ch.mat_det_ne_zero n) =
        Point.add (ch.toElliptic hTwo f) (Point.nsmul n (ch.biqQ1 hTwo))
  | 0, f => by dsimp only [BiqFlag.iterateStep, Point.nsmul]; rw [Point.add_zero]
  | n + 1, f => by
      dsimp only [BiqFlag.iterateStep, Point.nsmul]
      rw [ch.toElliptic_step hTwo, ch.toElliptic_iterateStep hTwo n f,
        Point.add_assoc hTwo, Point.add_comm (Point.nsmul n (ch.biqQ1 hTwo))]

/-- `BiqChart.toElliptic` intertwines `BiqFlag.iterateStepInv` with `Point.nsmul` of `-Q₁`. -/
private theorem BiqChart.toElliptic_iterateStepInv [DecidableEq K] (hTwo : (2 : K) ≠ 0) (ch : BiqChart K) :
    ∀ (n : Nat) (f : BiqFlag ch.mat),
      ch.toElliptic hTwo (f.iterateStepInv ch.mat_det_ne_zero n) =
        Point.add (ch.toElliptic hTwo f) (Point.nsmul n (ch.biqQ1 hTwo).neg)
  | 0, f => by dsimp only [BiqFlag.iterateStepInv, Point.nsmul]; rw [Point.add_zero]
  | n + 1, f => by
      dsimp only [BiqFlag.iterateStepInv, Point.nsmul]
      rw [ch.toElliptic_stepInv hTwo, ch.toElliptic_iterateStepInv hTwo n f,
        Point.add_assoc hTwo, Point.add_comm (Point.nsmul n (ch.biqQ1 hTwo).neg)]

/-- `BiqChart.alignFlag` intertwines `BiqFlag.iterateStep`. -/
private theorem BiqChart.alignFlag_iterateStep [DecidableEq K] (hTwo : (2 : K) ≠ 0) (H : Mat3 K)
    (h00 : H.a00 = 0) (h01 : H.a01 ≠ 0) (hDet : H.det ≠ 0)
    (hSm :
      let KH := gramOfIncidence H
      cubicDisc (pencilDelta2 (stdJPos K) KH / KH.det)
        ((pencilDelta1 (stdJPos K) KH / KH.det) * (pencilDelta3 (stdJPos K) KH / KH.det))
        ((pencilDelta3 (stdJPos K) KH / KH.det) ^ 2) ≠ 0) :
    ∀ (n : Nat) (f : BiqFlag H),
      (BiqChart.alignFlag hTwo H h00 h01 hDet hSm (f.iterateStep hDet n)).Eq
        ((BiqChart.alignFlag hTwo H h00 h01 hDet hSm f).iterateStep
          (BiqChart.ofIncidence hTwo H h00 h01 hDet hSm).mat_det_ne_zero n)
  | 0, _ => BiqFlag.eq_refl _
  | n + 1, f => by
      set ch := BiqChart.ofIncidence hTwo H h00 h01 hDet hSm
      have ih := BiqChart.alignFlag_iterateStep hTwo H h00 h01 hDet hSm n f
      set g := f.iterateStep hDet n
      have h1 := BiqChart.alignFlag_sigma1 hTwo H h00 h01 hDet hSm g
      have h2 := BiqChart.alignFlag_sigma2 hTwo H h00 h01 hDet hSm (g.sigma1 hDet)
      have hStep : (BiqChart.alignFlag hTwo H h00 h01 hDet hSm (g.step hDet)).Eq
          ((BiqChart.alignFlag hTwo H h00 h01 hDet hSm g).step ch.mat_det_ne_zero) :=
        BiqFlag.eq_trans h2 (BiqFlag.sigma2_congr ch.mat_det_ne_zero h1)
      exact BiqFlag.eq_trans hStep (BiqFlag.step_congr ch.mat_det_ne_zero ih)

/-- `BiqChart.alignFlag` intertwines `BiqFlag.iterateStepInv`. -/
private theorem BiqChart.alignFlag_iterateStepInv [DecidableEq K] (hTwo : (2 : K) ≠ 0) (H : Mat3 K)
    (h00 : H.a00 = 0) (h01 : H.a01 ≠ 0) (hDet : H.det ≠ 0)
    (hSm :
      let KH := gramOfIncidence H
      cubicDisc (pencilDelta2 (stdJPos K) KH / KH.det)
        ((pencilDelta1 (stdJPos K) KH / KH.det) * (pencilDelta3 (stdJPos K) KH / KH.det))
        ((pencilDelta3 (stdJPos K) KH / KH.det) ^ 2) ≠ 0) :
    ∀ (n : Nat) (f : BiqFlag H),
      (BiqChart.alignFlag hTwo H h00 h01 hDet hSm (f.iterateStepInv hDet n)).Eq
        ((BiqChart.alignFlag hTwo H h00 h01 hDet hSm f).iterateStepInv
          (BiqChart.ofIncidence hTwo H h00 h01 hDet hSm).mat_det_ne_zero n)
  | 0, _ => BiqFlag.eq_refl _
  | n + 1, f => by
      set ch := BiqChart.ofIncidence hTwo H h00 h01 hDet hSm
      have ih := BiqChart.alignFlag_iterateStepInv hTwo H h00 h01 hDet hSm n f
      set g := f.iterateStepInv hDet n
      have h2 := BiqChart.alignFlag_sigma2 hTwo H h00 h01 hDet hSm g
      have h1 := BiqChart.alignFlag_sigma1 hTwo H h00 h01 hDet hSm (g.sigma2 hDet)
      have hStep : (BiqChart.alignFlag hTwo H h00 h01 hDet hSm (g.stepInv hDet)).Eq
          ((BiqChart.alignFlag hTwo H h00 h01 hDet hSm g).stepInv ch.mat_det_ne_zero) :=
        BiqFlag.eq_trans h1 (BiqFlag.sigma1_congr ch.mat_det_ne_zero h2)
      exact BiqFlag.eq_trans hStep (BiqFlag.stepInv_congr ch.mat_det_ne_zero ih)

/-- Helper: transport `Point.nsmul n _ = .zero` across `WeierstrassCurve` equality. -/
private theorem cast_nsmul_eq_zero_iff [DecidableEq K] {E₁ E₂ : WeierstrassCurve K}
    (hE : E₁ = E₂) (n : Nat) (P : Point E₁) :
    Point.nsmul n (cast (congrArg Point hE) P) = .zero ↔ Point.nsmul n P = .zero := by
  subst hE; exact Iff.rfl

/-! ## Poncelet's Closure Theorem (Porism) over `K` and arbitrary extensions `L / K` -/

/-- **Intrinsic Pencil Closure Theorem**: for any smooth conic pair `(C, D)` with smooth pencil
cubic and ANY Poncelet flag `q : PonceletFlag C D`, the `n`-step Poncelet iterate closes back at `q`
if and only if `n • (pencilPoint C D hSm) = 𝒪` on the intrinsic pencil elliptic curve
`pencilCurve C D hSm`. -/
theorem poncelet_closure_iff_pencil_torsion [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} (hSm : PencilSmooth C D) (q : PonceletFlag C D) (n : Nat) :
    (q.iterateStep hTwo n).Eq q ↔ Point.nsmul n (pencilPoint C D hSm) = .zero := by
  let cp := ConicParam.ofPoint hTwo C q.point q.onOuter
  let dp := ConicParam.ofPoint hTwo D.dual q.line.toDual q.tangentInner
  let H := dp.mat.transpose.mul cp.mat
  have h00 : H.a00 = 0 := by
    have h0 : H.a00 = Vec3.dot dp.p0 cp.p0 := by
      unfold H ConicParam.mat Mat3.ofCols Mat3.transpose Mat3.mul Mat3.a00 Vec3.dot; ring1
    rw [h0, Vec3.dot_comm]
    exact q.incident
  have hDet : H.det ≠ 0 := incidence_det_ne_zero hTwo cp dp
  let f := flagToBiq hTwo cp dp q
  -- First show (q.iterateStep n).Eq q ↔ (f.iterateStep hDet n).Eq f!
  have hFlagBiq : (q.iterateStep hTwo n).Eq q ↔ (f.iterateStep hDet n).Eq f := by
    have hRT : (biqToFlag hTwo cp dp f).Eq q := biqToFlag_flagToBiq hTwo cp dp q
    have hIterEq : (biqToFlag hTwo cp dp (f.iterateStep hDet n)).Eq (q.iterateStep hTwo n) :=
      PonceletFlag.Eq.trans (biqToFlag_iterateStep hTwo cp dp n f) (PonceletFlag.iterateStep_congr hTwo n hRT)
    have hBiqEqIff : ∀ (g₁ g₂ : BiqFlag H),
        (biqToFlag hTwo cp dp g₁).Eq (biqToFlag hTwo cp dp g₂) ↔ g₁.Eq g₂ := by
      intro g₁ g₂
      constructor
      · intro hEq
        have hFromEval : ∀ {E : SmoothConic K} (ep : ConicParam E) {p₁ p₂ : P1Point K},
            (ep.eval hTwo p₁.u0 p₁.u1 p₁.nonzero).Eq (ep.eval hTwo p₂.u0 p₂.u1 p₂.nonzero) →
              p₁.Eq p₂ := by
          intro E ep p₁ p₂ hE
          apply P1Point.eq_of_projEq_veronese
          rcases hE with ⟨c, hc, hVec⟩
          refine ⟨c, hc, ?_⟩
          have hM : ep.mat.mulVec p₁.veronese = ep.mat.mulVec (Vec3.scale c p₂.veronese) := by
            rw [Mat3.mulVec_scale]; exact hVec
          have hInv := congrArg ep.mat.adj.mulVec hM
          rw [← Mat3.mulVec_mul, ← Mat3.mulVec_mul, Mat3.adj_mul, Mat3.mulVec_scale_one,
            Mat3.mulVec_scale_one] at hInv
          have hD := ep.det_ne_zero hTwo
          have hEq1 := congrArg (Vec3.scale ep.mat.det⁻¹) hInv
          rw [Vec3.scale_scale, Vec3.scale_scale,
            show ep.mat.det⁻¹ * ep.mat.det = ep.mat.det * ep.mat.det⁻¹ from mul_comm _ _,
            ExplicitField.mul_inv_cancel _ hD, scale_one, scale_one] at hEq1
          exact hEq1
        exact ⟨hFromEval cp hEq.1, hFromEval dp hEq.2⟩
      · intro hEq
        have hToEval : ∀ {E : SmoothConic K} (ep : ConicParam E) {p₁ p₂ : P1Point K},
            p₁.Eq p₂ →
              (ep.eval hTwo p₁.u0 p₁.u1 p₁.nonzero).Eq (ep.eval hTwo p₂.u0 p₂.u1 p₂.nonzero) := by
          intro E ep p₁ p₂ hp
          rcases P1Point.projEq_veronese_of_eq hp with ⟨c, hc, hVec⟩
          refine ⟨c, hc, ?_⟩
          change ep.mat.mulVec p₁.veronese = Vec3.scale c (ep.mat.mulVec p₂.veronese)
          rw [hVec, Mat3.mulVec_scale]
        exact ⟨hToEval cp hEq.1, hToEval dp hEq.2⟩
    constructor
    · intro hClose
      exact (hBiqEqIff _ _).mp (PonceletFlag.Eq.trans hIterEq (PonceletFlag.Eq.trans hClose hRT.symm))
    · intro hClose
      have hB := (hBiqEqIff _ _).mpr hClose
      exact PonceletFlag.Eq.trans hIterEq.symm (PonceletFlag.Eq.trans hB hRT)
  -- Split on H.a01 ≠ 0 vs H.a10 ≠ 0 (guaranteed by smoothness of the pencil!)
  rcases incidence_h01_or_h10_ne_zero hTwo hSm cp dp h00 with h01 | h10
  · -- Branch 1: H.a01 ≠ 0
    have hScale := BiqChart.ofIncidence_scale_from_pencil hTwo hSm cp dp h00 h01
    dsimp only at hScale
    rcases hScale with ⟨_, hCurveEq, hPtEq⟩
    -- Extract the chart ch and relate BiqFlag closure to ch.biqQ1 torsion!
    set hSmH :
        let KH := gramOfIncidence H
        cubicDisc (pencilDelta2 (stdJPos K) KH / KH.det)
          ((pencilDelta1 (stdJPos K) KH / KH.det) * (pencilDelta3 (stdJPos K) KH / KH.det))
          ((pencilDelta3 (stdJPos K) KH / KH.det) ^ 2) ≠ 0 := by
      rcases pencilA_eq_gram_scaled hTwo cp dp with ⟨_, hA1, hA2, hA3⟩
      dsimp only; intro h0; unfold PencilSmooth at hSm; apply hSm; rw [hA1, hA2, hA3]
      set κ := cp.alpha * dp.alpha / D.mat.det
      have hSc : cubicDisc (κ ^ 2 * (pencilDelta2 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det))
          (κ * (pencilDelta1 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det) *
            (κ ^ 3 * (pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det)))
          ((κ ^ 3 * (pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det)) ^ 2) =
          κ ^ 12 * cubicDisc (pencilDelta2 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det)
            ((pencilDelta1 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det) *
              (pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det))
            ((pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det) ^ 2) := by
        unfold cubicDisc; ring1
      rw [hSc, h0, mul_zero]
    set ch := BiqChart.ofIncidence hTwo H h00 h01 hDet hSmH
    set fa := BiqChart.alignFlag hTwo H h00 h01 hDet hSmH f
    have hStep1 : (f.iterateStep hDet n).Eq f ↔ (fa.iterateStep ch.mat_det_ne_zero n).Eq fa := by
      have hAl := BiqChart.alignFlag_iterateStep hTwo H h00 h01 hDet hSmH n f
      have hAlIff : ∀ g₁ g₂ : BiqFlag H,
          (BiqChart.alignFlag hTwo H h00 h01 hDet hSmH g₁).Eq
            (BiqChart.alignFlag hTwo H h00 h01 hDet hSmH g₂) ↔ g₁.Eq g₂ := fun g₁ g₂ =>
        ⟨fun h => ⟨(BiqChart.alignP1_eq_iff h01 H.a02 _ _).mp h.1, h.2⟩,
         fun h => ⟨(BiqChart.alignP1_eq_iff h01 H.a02 _ _).mpr h.1, h.2⟩⟩
      constructor
      · intro hC
        exact BiqFlag.eq_trans (BiqFlag.eq_symm hAl) ((hAlIff _ _).mpr hC)
      · intro hC
        exact (hAlIff _ _).mp (BiqFlag.eq_trans hAl hC)
    have hStep2 : (fa.iterateStep ch.mat_det_ne_zero n).Eq fa ↔
        Point.nsmul n (ch.biqQ1 hTwo) = .zero := by
      constructor
      · intro hC
        have hE := ch.toElliptic_congr hTwo hC
        rw [ch.toElliptic_iterateStep hTwo n fa] at hE
        exact (Point.add_eq_left_iff hTwo _ _).mp hE
      · intro hT
        apply ch.toElliptic_injective hTwo
        rw [ch.toElliptic_iterateStep hTwo n fa, hT, Point.add_zero]
    have hStep3 : Point.nsmul n (ch.biqQ1 hTwo) = .zero ↔ Point.nsmul n ch.pencilPoint = .zero :=
      Point.scale_nsmul_eq_zero_iff ch.scaleU (ch.scaleU_ne_zero hTwo) n ch.pencilPoint
    have hStep4 : Point.nsmul n ch.pencilPoint = .zero ↔ Point.nsmul n (pencilPoint C D hSm) = .zero := by
      refine Iff.trans (cast_nsmul_eq_zero_iff hCurveEq n ch.pencilPoint).symm ?_
      rw [hPtEq]
      exact Point.scale_nsmul_eq_zero_iff _ _ n (pencilPoint C D hSm)
    exact Iff.trans hFlagBiq (Iff.trans hStep1 (Iff.trans hStep2 (Iff.trans hStep3 hStep4)))
  · -- Branch 2: H.a10 ≠ 0 (work on Hᵀ via BiqFlag.swap, which turns iterateStep into iterateStepInv!)
    have hScale := BiqChart.ofIncidence_transpose_scale_from_pencil hTwo hSm cp dp h00 h10
    dsimp only at hScale
    rcases hScale with ⟨_, hCurveEq, hPtEq⟩
    let HT := H.transpose
    have h00T : HT.a00 = 0 := h00
    have h01T : HT.a01 ≠ 0 := h10
    have hDetT : HT.det ≠ 0 := by dsimp only [HT]; rw [Mat3.det_transpose]; exact hDet
    set hSmHT :
        let KHT := gramOfIncidence HT
        cubicDisc (pencilDelta2 (stdJPos K) KHT / KHT.det)
          ((pencilDelta1 (stdJPos K) KHT / KHT.det) * (pencilDelta3 (stdJPos K) KHT / KHT.det))
          ((pencilDelta3 (stdJPos K) KHT / KHT.det) ^ 2) ≠ 0 := by
      rcases pencilA_eq_gram_scaled hTwo cp dp with ⟨_, hA1, hA2, hA3⟩
      rcases gram_transpose_pencilDelta_eq hTwo H with ⟨hd0, hd1, hd2⟩
      dsimp only; rw [hd0, hd1, hd2]
      intro h0; unfold PencilSmooth at hSm; apply hSm; rw [hA1, hA2, hA3]
      set κ := cp.alpha * dp.alpha / D.mat.det
      have hSc : cubicDisc (κ ^ 2 * (pencilDelta2 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det))
          (κ * (pencilDelta1 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det) *
            (κ ^ 3 * (pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det)))
          ((κ ^ 3 * (pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det)) ^ 2) =
          κ ^ 12 * cubicDisc (pencilDelta2 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det)
            ((pencilDelta1 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det) *
              (pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det))
            ((pencilDelta3 (stdJPos K) (gramOfIncidence H) / (gramOfIncidence H).det) ^ 2) := by
        unfold cubicDisc; ring1
      have hd3 : pencilDelta3 (stdJPos K) (gramOfIncidence HT) =
          pencilDelta3 (stdJPos K) (gramOfIncidence H) := rfl
      rw [hd3] at h0
      rw [hSc, h0, mul_zero]
    set ch := BiqChart.ofIncidence hTwo HT h00T h01T hDetT hSmHT
    set fa := BiqChart.alignFlag hTwo HT h00T h01T hDetT hSmHT f.swap
    have hSwapIff : (f.iterateStep hDet n).Eq f ↔ (f.swap.iterateStepInv hDetT n).Eq f.swap := by
      have hSw := BiqFlag.swap_iterateStep hDet n f
      constructor
      · intro hC
        exact BiqFlag.eq_trans (BiqFlag.eq_symm hSw) ⟨hC.2, hC.1⟩
      · intro hC
        have hP := BiqFlag.eq_trans hSw hC
        exact ⟨hP.2, hP.1⟩
    have hStep1 : (f.swap.iterateStepInv hDetT n).Eq f.swap ↔
        (fa.iterateStepInv ch.mat_det_ne_zero n).Eq fa := by
      have hAl := BiqChart.alignFlag_iterateStepInv hTwo HT h00T h01T hDetT hSmHT n f.swap
      have hAlIff : ∀ g₁ g₂ : BiqFlag HT,
          (BiqChart.alignFlag hTwo HT h00T h01T hDetT hSmHT g₁).Eq
            (BiqChart.alignFlag hTwo HT h00T h01T hDetT hSmHT g₂) ↔ g₁.Eq g₂ := fun g₁ g₂ =>
        ⟨fun h => ⟨(BiqChart.alignP1_eq_iff h01T HT.a02 _ _).mp h.1, h.2⟩,
         fun h => ⟨(BiqChart.alignP1_eq_iff h01T HT.a02 _ _).mpr h.1, h.2⟩⟩
      constructor
      · intro hC
        exact BiqFlag.eq_trans (BiqFlag.eq_symm hAl) ((hAlIff _ _).mpr hC)
      · intro hC
        exact (hAlIff _ _).mp (BiqFlag.eq_trans hAl hC)
    have hStep2 : (fa.iterateStepInv ch.mat_det_ne_zero n).Eq fa ↔
        Point.nsmul n (ch.biqQ1 hTwo) = .zero := by
      have hNegZero : Point.nsmul n (ch.biqQ1 hTwo).neg = .zero ↔
          Point.nsmul n (ch.biqQ1 hTwo) = .zero := by
        rw [Point.nsmul_neg]
        constructor
        · intro h; calc Point.nsmul n (ch.biqQ1 hTwo) = (Point.nsmul n (ch.biqQ1 hTwo)).neg.neg :=
                (Point.neg_neg _).symm
            _ = Point.zero.neg := by rw [h]
            _ = .zero := rfl
        · intro h; rw [h]; rfl
      refine Iff.trans ?_ hNegZero
      constructor
      · intro hC
        have hE := ch.toElliptic_congr hTwo hC
        rw [ch.toElliptic_iterateStepInv hTwo n fa] at hE
        exact (Point.add_eq_left_iff hTwo _ _).mp hE
      · intro hT
        apply ch.toElliptic_injective hTwo
        rw [ch.toElliptic_iterateStepInv hTwo n fa, hT, Point.add_zero]
    have hStep3 : Point.nsmul n (ch.biqQ1 hTwo) = .zero ↔ Point.nsmul n ch.pencilPoint = .zero :=
      Point.scale_nsmul_eq_zero_iff ch.scaleU (ch.scaleU_ne_zero hTwo) n ch.pencilPoint
    have hStep4 : Point.nsmul n ch.pencilPoint = .zero ↔ Point.nsmul n (pencilPoint C D hSm) = .zero := by
      refine Iff.trans (cast_nsmul_eq_zero_iff hCurveEq n ch.pencilPoint).symm ?_
      rw [hPtEq]
      exact Point.scale_nsmul_eq_zero_iff _ _ n (pencilPoint C D hSm)
    exact Iff.trans hFlagBiq
      (Iff.trans hSwapIff (Iff.trans hStep1 (Iff.trans hStep2 (Iff.trans hStep3 hStep4))))

/-- **Poncelet's Closure Theorem (Poncelet's Porism)** over an explicit field `K` (`2 ≠ 0`):
if a Poncelet polygon inscribed in `C` and circumscribed about `D` closes in `n` steps from one
starting flag `q₁`, then it closes in `n` steps from **EVERY** starting flag `q₂`! -/
theorem poncelet_porism [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (hSm : PencilSmooth C D) (q₁ q₂ : PonceletFlag C D) (n : Nat) :
    (q₁.iterateStep hTwo n).Eq q₁ ↔ (q₂.iterateStep hTwo n).Eq q₂ :=
  Iff.trans (poncelet_closure_iff_pencil_torsion hTwo hSm q₁ n)
    (poncelet_closure_iff_pencil_torsion hTwo hSm q₂ n).symm

/-- **Poncelet's Porism across arbitrary field extensions `φ : Embedding K L`**:
closure at step `n` for one flag `q₁` over `K` is equivalent to closure at step `n` for EVERY
flag `q₂` over `L`! -/
theorem poncelet_porism_extension {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (hTwoK : (2 : K) ≠ 0) {C D : SmoothConic K}
    (hSm : PencilSmooth C D) (q₁ : PonceletFlag C D)
    (q₂ : PonceletFlag (C.map φ) (D.map φ)) (n : Nat) :
    let hTwoL : (2 : L) ≠ 0 := by
      have h2 : φ.toFun (2 : K) = (2 : L) := by
        rw [show (2 : K) = 1 + 1 by ring1, φ.map_add, φ.map_one]; ring1
      intro h0; apply hTwoK; exact (φ.map_zero_iff 2).mp (by rw [h2]; exact h0)
    (q₁.iterateStep hTwoK n).Eq q₁ ↔ (q₂.iterateStep hTwoL n).Eq q₂ := by
  intro hTwoL
  have hSmL : PencilSmooth (C.map φ) (D.map φ) := pencilSmooth_map φ hSm
  have hCEq : pencilCurve (C.map φ) (D.map φ) hSmL = (pencilCurve C D hSm).map φ :=
    pencilCurve_map_eq φ hSm
  have hPEq : cast (congrArg Point hCEq) (pencilPoint (C.map φ) (D.map φ) hSmL) =
      (pencilPoint C D hSm).map φ := by
    unfold pencilPoint Point.map; dsimp only
    rw [Point.cast_affine hCEq]
    exact Point.affine_ext φ.map_zero.symm (pencilA3_map φ C D)
  refine Iff.trans (poncelet_closure_iff_pencil_torsion hTwoK hSm q₁ n) ?_
  refine Iff.trans ?_ (poncelet_closure_iff_pencil_torsion hTwoL hSmL q₂ n).symm
  refine Iff.trans (Point.map_nsmul_eq_zero_iff φ n (pencilPoint C D hSm)).symm ?_
  refine Iff.trans ?_ (cast_nsmul_eq_zero_iff hCEq n (pencilPoint (C.map φ) (D.map φ) hSmL))
  rw [hPEq]

/-- **Point-and-Square-Root Porism Corollary**: given ANY closed Poncelet `n`-gon `q₁` over `K`,
and ANY point `P` on `C` over an extension `L / K` together with a square root `r` of
`tangentDisc (D.map φ) P`, the explicit flag `PonceletFlag.ofPointAndSqrt P hOn r hr` closes in
exactly `n` steps! -/
theorem poncelet_porism_from_point_and_sqrt {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (hTwoK : (2 : K) ≠ 0) {C D : SmoothConic K}
    (hSm : PencilSmooth C D) (q₁ : PonceletFlag C D) (n : Nat)
    (hClose : (q₁.iterateStep hTwoK n).Eq q₁)
    (P : P2Point L) (hOn : (C.map φ).contains P)
    (r : L) (hr : r ^ 2 = PonceletFlag.tangentDisc (D.map φ) P) :
    let hTwoL : (2 : L) ≠ 0 := by
      have h2 : φ.toFun (2 : K) = (2 : L) := by
        rw [show (2 : K) = 1 + 1 by ring1, φ.map_add, φ.map_one]; ring1
      intro h0; apply hTwoK; exact (φ.map_zero_iff 2).mp (by rw [h2]; exact h0)
    ((PonceletFlag.ofPointAndSqrt P hOn r hr).iterateStep hTwoL n).Eq
      (PonceletFlag.ofPointAndSqrt P hOn r hr) :=
  (poncelet_porism_extension φ hTwoK hSm q₁ (PonceletFlag.ofPointAndSqrt P hOn r hr) n).mp hClose

/-- **Minimal-Period Porism over `K`**: any two flags `q₁, q₂ ∈ ℰ(C, D)(K)` have the exact same
minimal positive closure period `n`. -/
theorem poncelet_minimal_period_porism [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (hSm : PencilSmooth C D) (q₁ q₂ : PonceletFlag C D) (n : Nat) :
    ((q₁.iterateStep hTwo n).Eq q₁ ∧ ∀ k, 1 ≤ k → k < n → ¬ (q₁.iterateStep hTwo k).Eq q₁) ↔
      ((q₂.iterateStep hTwo n).Eq q₂ ∧ ∀ k, 1 ≤ k → k < n → ¬ (q₂.iterateStep hTwo k).Eq q₂) := by
  constructor
  · rintro ⟨hC, hMin⟩
    exact ⟨(poncelet_porism hTwo hSm q₁ q₂ n).mp hC,
      fun k hk1 hkn h2 => hMin k hk1 hkn ((poncelet_porism hTwo hSm q₁ q₂ k).mpr h2)⟩
  · rintro ⟨hC, hMin⟩
    exact ⟨(poncelet_porism hTwo hSm q₁ q₂ n).mpr hC,
      fun k hk1 hkn h1 => hMin k hk1 hkn ((poncelet_porism hTwo hSm q₁ q₂ k).mp h1)⟩

/-- **Minimal-Period Porism across field extensions `φ : Embedding K L`**: minimal positive
closure periods are invariant across arbitrary field extensions. -/
theorem poncelet_minimal_period_porism_extension {L : Type*} [DecidableEq K] [ExplicitField L]
    [DecidableEq L] (φ : Embedding K L) (hTwoK : (2 : K) ≠ 0) {C D : SmoothConic K}
    (hSm : PencilSmooth C D) (q₁ : PonceletFlag C D)
    (q₂ : PonceletFlag (C.map φ) (D.map φ)) (n : Nat) :
    let hTwoL : (2 : L) ≠ 0 := by
      have h2 : φ.toFun (2 : K) = (2 : L) := by
        rw [show (2 : K) = 1 + 1 by ring1, φ.map_add, φ.map_one]; ring1
      intro h0; apply hTwoK; exact (φ.map_zero_iff 2).mp (by rw [h2]; exact h0)
    ((q₁.iterateStep hTwoK n).Eq q₁ ∧ ∀ k, 1 ≤ k → k < n → ¬ (q₁.iterateStep hTwoK k).Eq q₁) ↔
      ((q₂.iterateStep hTwoL n).Eq q₂ ∧ ∀ k, 1 ≤ k → k < n → ¬ (q₂.iterateStep hTwoL k).Eq q₂) := by
  intro hTwoL
  constructor
  · rintro ⟨hC, hMin⟩
    exact ⟨(poncelet_porism_extension φ hTwoK hSm q₁ q₂ n).mp hC,
      fun k hk1 hkn h2 => hMin k hk1 hkn ((poncelet_porism_extension φ hTwoK hSm q₁ q₂ k).mpr h2)⟩
  · rintro ⟨hC, hMin⟩
    exact ⟨(poncelet_porism_extension φ hTwoK hSm q₁ q₂ n).mpr hC,
      fun k hk1 hkn h1 => hMin k hk1 hkn ((poncelet_porism_extension φ hTwoK hSm q₁ q₂ k).mp h1)⟩

/-- **Divisibility closure**: if a smooth conic pair closes in `d` steps and `d ∣ n`, then every
flag closes in `n` steps. -/
theorem poncelet_closure_of_dvd [DecidableEq K] (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K}
    (hSm : PencilSmooth C D) {q₁ : PonceletFlag C D} (q₂ : PonceletFlag C D) {d n : Nat}
    (hDvd : d ∣ n) (hClose : (q₁.iterateStep hTwo d).Eq q₁) :
    (q₂.iterateStep hTwo n).Eq q₂ := by
  have hTorD := (poncelet_closure_iff_pencil_torsion hTwo hSm q₁ d).mp hClose
  exact (poncelet_closure_iff_pencil_torsion hTwo hSm q₂ n).mpr
    (Point.nsmul_eq_zero_of_dvd hTwo hDvd hTorD)

/-- **Exact Period-Divisibility Theorem**: if `d ≥ 1` is the minimal positive closure period at
one flag `q₁`, then for EVERY flag `q₂` and EVERY `n : Nat`,
`(q₂.iterateStep hTwo n).Eq q₂ ↔ d ∣ n`. -/
theorem poncelet_closure_iff_dvd_of_minimal [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {C D : SmoothConic K} (hSm : PencilSmooth C D) {q₁ : PonceletFlag C D}
    (q₂ : PonceletFlag C D) {d : Nat} (hd1 : 1 ≤ d)
    (hClose : (q₁.iterateStep hTwo d).Eq q₁)
    (hMin : ∀ k, 1 ≤ k → k < d → ¬ (q₁.iterateStep hTwo k).Eq q₁) (n : Nat) :
    (q₂.iterateStep hTwo n).Eq q₂ ↔ d ∣ n := by
  have hTorD := (poncelet_closure_iff_pencil_torsion hTwo hSm q₁ d).mp hClose
  have hTorMin : ∀ k, 1 ≤ k → k < d → Point.nsmul k (pencilPoint C D hSm) ≠ .zero :=
    fun k hk1 hkd h0 => hMin k hk1 hkd ((poncelet_closure_iff_pencil_torsion hTwo hSm q₁ k).mpr h0)
  exact Iff.trans (poncelet_closure_iff_pencil_torsion hTwo hSm q₂ n)
    (Point.nsmul_eq_zero_iff_dvd_of_minimal hTwo hd1 hTorD hTorMin n)

end

end Purelib.Geometry.Poncelet
