module

import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Group.Negation
public import Purelib.Curves.Elliptic.Weierstrass
public import Purelib.Curves.Elliptic.GroupLaw
import Purelib.Data.Nat.Division
import Purelib.Tactic.Ring

/-!
# Constructive associativity of the Weierstrass elliptic-curve group law

Proves `(P + Q) + R = P + (Q + R)` over any explicit field `K` with `(2 : K) ≠ 0` (zero axioms,
zero `Quot`/`PicardGroup`) via two parabolic interpolation lemmas (Lagrange interpolation for
pairwise distinct `x`-coordinates, Hermite tangent interpolation for `P = Q`) combined with
`parabola_four_points_sum_zero` and `add_neg_add_cancel`.
-/

namespace Purelib.Curves.Elliptic

open Purelib.Algebra.Field (ExplicitField)

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

namespace Point

variable {K : Type*} [ExplicitField K] {E : WeierstrassCurve K}

/-! ## Cancellation `(P + Q) + (-Q) = P` -/

/-- Cancellation law `(P + Q) + (-Q) = P` on any smooth Weierstrass curve (`2 ≠ 0`). -/
theorem add_neg_add_cancel [DecidableEq K] (hTwo : (2 : K) ≠ 0) (P Q : Point E) :
    add (add P Q) Q.neg = P := by
  cases P with
  | zero => rw [zero_add, add_neg_cancel]
  | affine x1 y1 h1 =>
      cases Q with
      | zero => rw [add_zero, neg_zero, add_zero]
      | affine x2 y2 h2 =>
          by_cases hx : x1 = x2
          · by_cases hy : y1 + y2 = 0
            · have hSum : add (.affine x1 y1 h1) (.affine x2 y2 h2) = .zero := by
                dsimp only [add]; rw [dite_eq_left hx, dite_eq_left hy]
              rw [hSum, zero_add]
              apply affine_ext hx.symm
              calc -y2 = y1 - (y1 + y2) := by ring1
                _ = y1 - 0 := by rw [hy]
                _ = y1 := by ring1
            · have hy1 : y1 = y2 := y_eq_of_x_eq_of_add_ne_zero h1 h2 hx hy
              subst hx; subst hy1
              rcases add_double_eq h1 hy with ⟨hOn3, hAdd⟩
              rw [hAdd]
              have h2y : 2 * y1 ≠ 0 := by
                intro h0; apply hy
                calc y1 + y1 = 2 * y1 := by ring1
                  _ = 0 := h0
              set lam := E.evalDeriv x1 / (2 * y1)
              set nu := y1 - lam * x1
              set x3 := lam ^ 2 - E.b2 - 2 * x1
              set y3 := lam * (x1 - x3) - y1
              have hLamMul : lam * (2 * y1) = E.evalDeriv x1 :=
                ExplicitField.div_mul_cancel _ h2y
              have hMid : x1 * x3 + x3 * x1 + x1 * x1 = E.b4 - 2 * lam * nu := by
                have hD : E.b4 = 2 * lam * y1 - 3 * x1 ^ 2 - 2 * E.b2 * x1 := by
                  unfold WeierstrassCurve.evalDeriv at hLamMul
                  calc E.b4 = (3 * x1 ^ 2 + 2 * E.b2 * x1 + E.b4) - 3 * x1 ^ 2 - 2 * E.b2 * x1 := by ring1
                    _ = lam * (2 * y1) - 3 * x1 ^ 2 - 2 * E.b2 * x1 := by rw [← hLamMul]
                    _ = 2 * lam * y1 - 3 * x1 ^ 2 - 2 * E.b2 * x1 := by ring1
                rw [hD]; dsimp only [x3, nu]; ring1
              -- Apply add_eq_neg_of_line_factor to (P, -S, P) on the tangent line y = lam x + nu
              have hCol : add (.affine x1 y1 h1) (Point.affine x3 y3 hOn3).neg =
                  (Point.affine x1 y1 h1).neg :=
                add_eq_neg_of_line_factor hTwo
                  (by dsimp only [nu]; ring1)
                  (by dsimp only [y3, nu]; ring1)
                  (by dsimp only [nu]; ring1)
                  (by dsimp only [x3]; ring1)
                  hMid
              have hNeg := congrArg Point.neg hCol
              rw [neg_add, neg_neg, neg_neg, add_comm] at hNeg
              exact hNeg
          · rcases add_secant_eq h1 h2 hx with ⟨hOn3, hAdd⟩
            rw [hAdd]
            have hNe : x2 - x1 ≠ 0 := ExplicitField.sub_ne_zero_of_ne (fun h => hx h.symm)
            set lam := (y2 - y1) / (x2 - x1)
            set nu := y1 - lam * x1
            set x3 := lam ^ 2 - E.b2 - x1 - x2
            set y3 := lam * (x1 - x3) - y1
            have hLamMul : lam * (x2 - x1) = y2 - y1 := ExplicitField.div_mul_cancel _ hNe
            have hMid : x2 * x3 + x3 * x1 + x1 * x2 = E.b4 - 2 * lam * nu := by
              have hDiff : (x2 - x1) *
                  (lam * (y1 + y2) - (x2 ^ 2 + x1 * x2 + x1 ^ 2 + E.b2 * (x1 + x2) + E.b4)) = 0 := by
                unfold WeierstrassCurve.evalCubic at h1 h2
                calc (x2 - x1) * (lam * (y1 + y2) - (x2 ^ 2 + x1 * x2 + x1 ^ 2 + E.b2 * (x1 + x2) + E.b4))
                    = (lam * (x2 - x1)) * (y1 + y2) -
                        ((x2 ^ 3 + E.b2 * x2 ^ 2 + E.b4 * x2 + E.b6) -
                          (x1 ^ 3 + E.b2 * x1 ^ 2 + E.b4 * x1 + E.b6)) := by ring1
                  _ = (y2 - y1) * (y1 + y2) - (y2 ^ 2 - y1 ^ 2) := by rw [hLamMul, ← h1, ← h2]
                  _ = 0 := by ring1
              have h0 := ExplicitField.eq_zero_of_mul_eq_zero_left hNe hDiff
              have hB4 : E.b4 = lam * (y1 + y2) - (x2 ^ 2 + x1 * x2 + x1 ^ 2 + E.b2 * (x1 + x2)) := by
                calc E.b4 = lam * (y1 + y2) - (x2 ^ 2 + x1 * x2 + x1 ^ 2 + E.b2 * (x1 + x2)) -
                      (lam * (y1 + y2) - (x2 ^ 2 + x1 * x2 + x1 ^ 2 + E.b2 * (x1 + x2) + E.b4)) := by ring1
                  _ = _ - 0 := by rw [h0]
                  _ = _ := by ring1
              have hy2' : y2 = lam * x2 + nu := by
                dsimp only [nu]
                calc y2 = (y2 - y1) + y1 := by ring1
                  _ = lam * (x2 - x1) + y1 := by rw [← hLamMul]
                  _ = lam * x2 + (y1 - lam * x1) := by ring1
              rw [hB4, hy2']; dsimp only [x3, nu]; ring1
            have hy2' : y2 = lam * x2 + nu := by
              dsimp only [nu]
              calc y2 = (y2 - y1) + y1 := by ring1
                _ = lam * (x2 - x1) + y1 := by rw [← hLamMul]
                _ = lam * x2 + (y1 - lam * x1) := by ring1
            have hCol : add (.affine x2 y2 h2) (Point.affine x3 y3 hOn3).neg =
                (Point.affine x1 y1 h1).neg :=
              add_eq_neg_of_line_factor hTwo
                hy2'
                (by dsimp only [y3, nu]; ring1)
                (by dsimp only [nu]; ring1)
                (by dsimp only [x3]; ring1)
                hMid
            have hNeg := congrArg Point.neg hCol
            rw [neg_add, neg_neg, neg_neg, add_comm] at hNeg
            exact hNeg

/-- Left cancellation: if `P + Q = 𝒪`, then `P = -Q`. -/
theorem eq_neg_of_add_eq_zero [DecidableEq K] (hTwo : (2 : K) ≠ 0) {P Q : Point E}
    (h : add P Q = .zero) : P = Q.neg := by
  have h1 := congrArg (fun S => add S Q.neg) h
  rw [add_neg_add_cancel hTwo, zero_add] at h1
  exact h1

/-- Solving `(P + Q) + (R + S) = 𝒪` gives `(P + Q) + R = -S`. -/
private theorem add_eq_neg_of_pair_sum_zero [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {P Q R S : Point E} (h : add (add P Q) (add R S) = .zero) :
    add (add P Q) R = S.neg := by
  have h1 : add P Q = (add R S).neg := eq_neg_of_add_eq_zero hTwo h
  rw [h1, neg_add, add_comm R.neg S.neg]
  have h2 := add_neg_add_cancel hTwo S.neg R.neg
  rw [neg_neg] at h2
  exact h2

/-! ## Two-lemma quadratic vanishing (Vandermonde and double-root) -/

/-- A degree-`≤ 2` polynomial vanishing at three pairwise distinct points vanishes identically. -/
private theorem quad_coeffs_zero_of_three_roots {c2 c1 c0 x1 x2 x3 : K}
    (h12 : x1 - x2 ≠ 0) (h23 : x2 - x3 ≠ 0) (h31 : x3 - x1 ≠ 0)
    (e1 : c2 * x1 ^ 2 + c1 * x1 + c0 = 0)
    (e2 : c2 * x2 ^ 2 + c1 * x2 + c0 = 0)
    (e3 : c2 * x3 ^ 2 + c1 * x3 + c0 = 0) :
    c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have d12 : c2 * (x1 + x2) + c1 = 0 := by
    apply ExplicitField.eq_zero_of_mul_eq_zero_left h12
    calc (x1 - x2) * (c2 * (x1 + x2) + c1)
        = (c2 * x1 ^ 2 + c1 * x1 + c0) - (c2 * x2 ^ 2 + c1 * x2 + c0) := by ring1
      _ = 0 - 0 := by rw [e1, e2]
      _ = 0 := by ring1
  have d23 : c2 * (x2 + x3) + c1 = 0 := by
    apply ExplicitField.eq_zero_of_mul_eq_zero_left h23
    calc (x2 - x3) * (c2 * (x2 + x3) + c1)
        = (c2 * x2 ^ 2 + c1 * x2 + c0) - (c2 * x3 ^ 2 + c1 * x3 + c0) := by ring1
      _ = 0 - 0 := by rw [e2, e3]
      _ = 0 := by ring1
  have hc2 : c2 = 0 := by
    apply ExplicitField.eq_zero_of_mul_eq_zero_left h31
    calc (x3 - x1) * c2 = (c2 * (x2 + x3) + c1) - (c2 * (x1 + x2) + c1) := by ring1
      _ = 0 - 0 := by rw [d23, d12]
      _ = 0 := by ring1
  have hc1 : c1 = 0 := by
    rw [hc2] at d12
    calc c1 = 0 * (x1 + x2) + c1 := by ring1
      _ = 0 := d12
  have hc0 : c0 = 0 := by
    rw [hc2, hc1] at e1
    calc c0 = 0 * x1 ^ 2 + 0 * x1 + c0 := by ring1
      _ = 0 := e1
  exact ⟨hc2, hc1, hc0⟩

/-- A degree-`≤ 2` polynomial with a double root at `x₁` and another root at `x₃ ≠ x₁` vanishes identically. -/
private theorem quad_coeffs_zero_of_double_and_root {c2 c1 c0 x1 x3 : K}
    (h13 : x3 - x1 ≠ 0)
    (e1 : c2 * x1 ^ 2 + c1 * x1 + c0 = 0)
    (ed : 2 * c2 * x1 + c1 = 0)
    (e3 : c2 * x3 ^ 2 + c1 * x3 + c0 = 0) :
    c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have hc2 : c2 = 0 := by
    apply ExplicitField.eq_zero_of_mul_eq_zero_left (ExplicitField.square_nonzero_of_nonzero h13)
    calc (x3 - x1) ^ 2 * c2
        = (c2 * x3 ^ 2 + c1 * x3 + c0) - (c2 * x1 ^ 2 + c1 * x1 + c0) -
            (x3 - x1) * (2 * c2 * x1 + c1) := by ring1
      _ = 0 - 0 - (x3 - x1) * 0 := by rw [e3, e1, ed]
      _ = 0 := by ring1
  have hc1 : c1 = 0 := by
    rw [hc2] at ed
    calc c1 = 2 * 0 * x1 + c1 := by ring1
      _ = 0 := ed
  have hc0 : c0 = 0 := by
    rw [hc2, hc1] at e1
    calc c0 = 0 * x1 ^ 2 + 0 * x1 + c0 := by ring1
      _ = 0 := e1
  exact ⟨hc2, hc1, hc0⟩

/-! ## Case 1: Pairwise distinct `x`-coordinates (Lagrange parabola) -/

/-- Associativity for three affine points with pairwise distinct `x`-coordinates. -/
private theorem add_assoc_distinct [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {x1 y1 x2 y2 x3 y3 : K}
    (h1 : y1 ^ 2 = E.evalCubic x1) (h2 : y2 ^ 2 = E.evalCubic x2) (h3 : y3 ^ 2 = E.evalCubic x3)
    (h12 : x1 ≠ x2) (h23 : x2 ≠ x3) (h31 : x3 ≠ x1) :
    add (add (.affine x1 y1 h1) (.affine x2 y2 h2)) (.affine x3 y3 h3) =
      add (.affine x1 y1 h1) (add (.affine x2 y2 h2) (.affine x3 y3 h3)) := by
  have hd12 : x1 - x2 ≠ 0 := ExplicitField.sub_ne_zero_of_ne h12
  have hd23 : x2 - x3 ≠ 0 := ExplicitField.sub_ne_zero_of_ne h23
  have hd31 : x3 - x1 ≠ 0 := ExplicitField.sub_ne_zero_of_ne h31
  have hd21 : x2 - x1 ≠ 0 := ExplicitField.sub_ne_zero_of_ne (fun h => h12 h.symm)
  have hDen : (x1 - x2) * (x2 - x3) * (x3 - x1) ≠ 0 :=
    ExplicitField.mul_ne_zero (ExplicitField.mul_ne_zero hd12 hd23) hd31
  let α := -(y1 * (x2 - x3) + y2 * (x3 - x1) + y3 * (x1 - x2)) / ((x1 - x2) * (x2 - x3) * (x3 - x1))
  let β := (y2 - y1) / (x2 - x1) - α * (x1 + x2)
  let γ := y1 - α * x1 ^ 2 - β * x1
  have hαMul : α * ((x1 - x2) * (x2 - x3) * (x3 - x1)) =
      -(y1 * (x2 - x3) + y2 * (x3 - x1) + y3 * (x1 - x2)) :=
    ExplicitField.div_mul_cancel _ hDen
  have hβMul : (β + α * (x1 + x2)) * (x2 - x1) = y2 - y1 := by
    have hEq : β + α * (x1 + x2) = (y2 - y1) / (x2 - x1) := by dsimp only [β]; ring1
    rw [hEq]
    exact ExplicitField.div_mul_cancel _ hd21
  have hy1 : y1 = α * x1 ^ 2 + β * x1 + γ := by dsimp only [γ]; ring1
  have hy2 : y2 = α * x2 ^ 2 + β * x2 + γ := by
    dsimp only [γ]
    calc y2 = (y2 - y1) + y1 := by ring1
      _ = (β + α * (x1 + x2)) * (x2 - x1) + y1 := by rw [← hβMul]
      _ = α * x2 ^ 2 + β * x2 + (y1 - α * x1 ^ 2 - β * x1) := by ring1
  have hy3 : y3 = α * x3 ^ 2 + β * x3 + γ := by
    apply ExplicitField.eq_of_mul_eq_mul_left hd12
    have hD : (x1 - x2) * (y3 - (α * x3 ^ 2 + β * x3 + γ)) = 0 := by
      calc (x1 - x2) * (y3 - (α * x3 ^ 2 + β * x3 + γ))
          = (x1 - x2) * y3 - (x1 - x2) * (α * (x3 ^ 2 - x1 ^ 2) + β * (x3 - x1) + y1) := by
              dsimp only [γ]; ring1
        _ = (x1 - x2) * y3 - (x1 - x2) * y1 + (x3 - x1) * ((β + α * (x1 + x2)) * (x2 - x1)) +
              α * ((x1 - x2) * (x2 - x3) * (x3 - x1)) := by ring1
        _ = (x1 - x2) * y3 - (x1 - x2) * y1 + (x3 - x1) * (y2 - y1) +
              -(y1 * (x2 - x3) + y2 * (x3 - x1) + y3 * (x1 - x2)) := by rw [hβMul, hαMul]
        _ = 0 := by ring1
    calc (x1 - x2) * y3
        = (x1 - x2) * (y3 - (α * x3 ^ 2 + β * x3 + γ)) + (x1 - x2) * (α * x3 ^ 2 + β * x3 + γ) := by ring1
      _ = 0 + _ := by rw [hD]
      _ = _ := by ring1
  by_cases hα : α = 0
  · -- Collinear case: y_i = β x_i + γ
    rw [hα] at hy1 hy2 hy3
    have hy1' : y1 = β * x1 + γ := by rw [hy1]; ring1
    have hy2' : y2 = β * x2 + γ := by rw [hy2]; ring1
    have hy3' : y3 = β * x3 + γ := by rw [hy3]; ring1
    -- Monic cubic E.evalCubic X - (β X + γ)^2 - (X - x1)(X - x2)(X - x3) has degree ≤ 2 and 3 roots!
    let c2 := E.b2 - β ^ 2 + (x1 + x2 + x3)
    let c1 := E.b4 - 2 * β * γ - (x1 * x2 + x2 * x3 + x3 * x1)
    let c0 := E.b6 - γ ^ 2 + x1 * x2 * x3
    have hEval : ∀ X Y : K, Y = β * X + γ → Y ^ 2 = E.evalCubic X →
        (X - x1) * (X - x2) * (X - x3) = 0 →
        c2 * X ^ 2 + c1 * X + c0 = 0 := by
      intro X Y hY hOn hFac
      unfold WeierstrassCurve.evalCubic at hOn
      dsimp only [c2, c1, c0]
      calc (E.b2 - β ^ 2 + (x1 + x2 + x3)) * X ^ 2 +
            (E.b4 - 2 * β * γ - (x1 * x2 + x2 * x3 + x3 * x1)) * X +
            (E.b6 - γ ^ 2 + x1 * x2 * x3)
          = (X ^ 3 + E.b2 * X ^ 2 + E.b4 * X + E.b6) - (β * X + γ) ^ 2 -
              (X - x1) * (X - x2) * (X - x3) := by ring1
        _ = Y ^ 2 - Y ^ 2 - 0 := by rw [← hOn, ← hY, hFac]
        _ = 0 := by ring1
    have hCoeffs := quad_coeffs_zero_of_three_roots hd12 hd23 hd31
      (hEval x1 y1 hy1' h1 (by ring1))
      (hEval x2 y2 hy2' h2 (by ring1))
      (hEval x3 y3 hy3' h3 (by ring1))
    have hSum : x1 + x2 + x3 = β ^ 2 - E.b2 := by
      calc x1 + x2 + x3 = c2 + (β ^ 2 - E.b2) := by dsimp only [c2]; ring1
        _ = 0 + (β ^ 2 - E.b2) := by rw [hCoeffs.1]
        _ = β ^ 2 - E.b2 := by ring1
    have hMid : x1 * x2 + x2 * x3 + x3 * x1 = E.b4 - 2 * β * γ := by
      calc x1 * x2 + x2 * x3 + x3 * x1 = (E.b4 - 2 * β * γ) - c1 := by dsimp only [c1]; ring1
        _ = (E.b4 - 2 * β * γ) - 0 := by rw [hCoeffs.2.1]
        _ = E.b4 - 2 * β * γ := by ring1
    have h12_eq : add (.affine x1 y1 h1) (.affine x2 y2 h2) = (Point.affine x3 y3 h3).neg :=
      add_eq_neg_of_line_factor hTwo hy1' hy2' hy3' hSum hMid
    have h23_eq : add (.affine x2 y2 h2) (.affine x3 y3 h3) = (Point.affine x1 y1 h1).neg :=
      add_eq_neg_of_line_factor hTwo hy2' hy3' hy1'
        (by rw [← hSum]; ring1) (by rw [← hMid]; ring1)
    rw [h12_eq, h23_eq, neg_add_cancel, add_neg_cancel]
  · -- Parabolic case α ≠ 0: fourth intersection x4, y4!
    have hα2 : α ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hα
    let x4 := (1 - 2 * α * β) / α ^ 2 - x1 - x2 - x3
    let y4 := α * x4 ^ 2 + β * x4 + γ
    have hV3 : 2 * α * β - 1 = -(α ^ 2 * (x1 + x2 + x3 + x4)) := by
      have hMul : α ^ 2 * (x1 + x2 + x3 + x4) = 1 - 2 * α * β := by
        calc α ^ 2 * (x1 + x2 + x3 + x4)
            = (1 - 2 * α * β) / α ^ 2 * α ^ 2 := by dsimp only [x4]; ring1
          _ = 1 - 2 * α * β := ExplicitField.div_mul_cancel _ hα2
      rw [hMul]; ring1
    let c2 := β ^ 2 + 2 * α * γ - E.b2 - α ^ 2 * (x1 * x2 + x3 * x4 + (x1 + x2) * (x3 + x4))
    let c1 := 2 * β * γ - E.b4 + α ^ 2 * (x1 * x2 * (x3 + x4) + x3 * x4 * (x1 + x2))
    let c0 := γ ^ 2 - E.b6 - α ^ 2 * (x1 * x2 * x3 * x4)
    have hPoly : ∀ X : K,
        (α * X ^ 2 + β * X + γ) ^ 2 - E.evalCubic X -
          α ^ 2 * (X - x1) * (X - x2) * (X - x3) * (X - x4) =
        c2 * X ^ 2 + c1 * X + c0 := by
      intro X
      unfold WeierstrassCurve.evalCubic
      dsimp only [c2, c1, c0]
      have h3c : 2 * α * β - 1 + α ^ 2 * (x1 + x2 + x3 + x4) = 0 := by rw [hV3]; ring1
      calc (α * X ^ 2 + β * X + γ) ^ 2 - (X ^ 3 + E.b2 * X ^ 2 + E.b4 * X + E.b6) -
            α ^ 2 * (X - x1) * (X - x2) * (X - x3) * (X - x4)
          = (2 * α * β - 1 + α ^ 2 * (x1 + x2 + x3 + x4)) * X ^ 3 +
            ((β ^ 2 + 2 * α * γ - E.b2 - α ^ 2 * (x1 * x2 + x3 * x4 + (x1 + x2) * (x3 + x4))) * X ^ 2 +
             (2 * β * γ - E.b4 + α ^ 2 * (x1 * x2 * (x3 + x4) + x3 * x4 * (x1 + x2))) * X +
             (γ ^ 2 - E.b6 - α ^ 2 * (x1 * x2 * x3 * x4))) := by ring1
        _ = 0 * X ^ 3 + _ := by rw [h3c]
        _ = _ := by ring1
    have hRoot : ∀ X Y : K, Y = α * X ^ 2 + β * X + γ → Y ^ 2 = E.evalCubic X →
        (X - x1) * (X - x2) * (X - x3) * (X - x4) = 0 →
        c2 * X ^ 2 + c1 * X + c0 = 0 := by
      intro X Y hY hOn hFac
      rw [← hPoly X, ← hY, hOn]
      calc E.evalCubic X - E.evalCubic X - α ^ 2 * (X - x1) * (X - x2) * (X - x3) * (X - x4)
          = -(α ^ 2 * ((X - x1) * (X - x2) * (X - x3) * (X - x4))) := by ring1
        _ = -(α ^ 2 * 0) := by rw [hFac]
        _ = 0 := by ring1
    have hCoeffs := quad_coeffs_zero_of_three_roots hd12 hd23 hd31
      (hRoot x1 y1 hy1 h1 (by ring1))
      (hRoot x2 y2 hy2 h2 (by ring1))
      (hRoot x3 y3 hy3 h3 (by ring1))
    have h4 : y4 ^ 2 = E.evalCubic x4 := by
      have hAt4 := hPoly x4
      rw [hCoeffs.1, hCoeffs.2.1, hCoeffs.2.2] at hAt4
      have hDiff0 : y4 ^ 2 - E.evalCubic x4 = 0 := by
        dsimp only [y4]
        calc (α * x4 ^ 2 + β * x4 + γ) ^ 2 - E.evalCubic x4
            = ((α * x4 ^ 2 + β * x4 + γ) ^ 2 - E.evalCubic x4 -
                α ^ 2 * (x4 - x1) * (x4 - x2) * (x4 - x3) * (x4 - x4)) := by ring1
          _ = 0 * x4 ^ 2 + 0 * x4 + 0 := hAt4
          _ = 0 := by ring1
      calc y4 ^ 2 = (y4 ^ 2 - E.evalCubic x4) + E.evalCubic x4 := by ring1
        _ = 0 + E.evalCubic x4 := by rw [hDiff0]
        _ = E.evalCubic x4 := by ring1
    have hV2 : β ^ 2 + 2 * α * γ - E.b2 =
        α ^ 2 * (x1 * x2 + x3 * x4 + (x1 + x2) * (x3 + x4)) := by
      calc β ^ 2 + 2 * α * γ - E.b2
          = c2 + α ^ 2 * (x1 * x2 + x3 * x4 + (x1 + x2) * (x3 + x4)) := by dsimp only [c2]; ring1
        _ = 0 + _ := by rw [hCoeffs.1]
        _ = _ := by ring1
    have hV1 : 2 * β * γ - E.b4 =
        -(α ^ 2 * (x1 * x2 * (x3 + x4) + x3 * x4 * (x1 + x2))) := by
      calc 2 * β * γ - E.b4
          = c1 - α ^ 2 * (x1 * x2 * (x3 + x4) + x3 * x4 * (x1 + x2)) := by dsimp only [c1]; ring1
        _ = 0 - _ := by rw [hCoeffs.2.1]
        _ = _ := by ring1
    -- Apply parabola_four_points_sum_zero in both pairings!
    have hPair1 := parabola_four_points_sum_zero (E := E) hTwo hα hy1 hy2 hy3 (rfl : y4 = _)
      hV3 hV2 hV1 (h1 := h1) (h2 := h2) (h3 := h3) (h4 := h4)
    have hPair2 := parabola_four_points_sum_zero (E := E) hTwo hα hy2 hy3 hy1 (rfl : y4 = _)
      (by rw [hV3]; ring1) (by rw [hV2]; ring1) (by rw [hV1]; ring1)
      (h1 := h2) (h2 := h3) (h3 := h1) (h4 := h4)
    have hLHS := add_eq_neg_of_pair_sum_zero hTwo hPair1
    have hRHS := add_eq_neg_of_pair_sum_zero hTwo hPair2
    rw [hLHS, add_comm (.affine x1 y1 h1), hRHS]

/-! ## Case 2: Repeated first point `P = Q` with `x₁ ≠ x₃` (Hermite tangent parabola) -/

/-- Associativity for a repeated affine point `(P + P) + R = P + (P + R)` with `x₁ ≠ x₃`. -/
private theorem add_assoc_double [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {x1 y1 x3 y3 : K}
    (h1 : y1 ^ 2 = E.evalCubic x1) (h3 : y3 ^ 2 = E.evalCubic x3)
    (h13 : x1 ≠ x3) :
    add (add (.affine x1 y1 h1) (.affine x1 y1 h1)) (.affine x3 y3 h3) =
      add (.affine x1 y1 h1) (add (.affine x1 y1 h1) (.affine x3 y3 h3)) := by
  by_cases hy0 : y1 + y1 = 0
  · -- 2-torsion point: P = -P, so (P + P) + R = R and P + (P + R) = (-P) + (P + R) = R!
    have hNegP : (Point.affine x1 y1 h1).neg = .affine x1 y1 h1 := by
      apply affine_ext rfl
      calc -y1 = y1 - (y1 + y1) := by ring1
        _ = y1 - 0 := by rw [hy0]
        _ = y1 := by ring1
    have hPP : add (.affine x1 y1 h1) (.affine x1 y1 h1) = .zero := by
      dsimp only [add]; rw [dite_eq_left rfl, dite_eq_left hy0]
    rw [hPP, zero_add]
    have hCancel := add_neg_add_cancel hTwo (.affine x3 y3 h3) (.affine x1 y1 h1)
    rw [hNegP, add_comm (.affine x3 y3 h3), add_comm (add (.affine x1 y1 h1) (.affine x3 y3 h3))] at hCancel
    exact hCancel.symm
  · have h2y : 2 * y1 ≠ 0 := by
      intro h0; apply hy0
      calc y1 + y1 = 2 * y1 := by ring1
        _ = 0 := h0
    have hd31 : x3 - x1 ≠ 0 := ExplicitField.sub_ne_zero_of_ne (fun h => h13 h.symm)
    have hd31Sq : (x3 - x1) ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hd31
    let lamP := E.evalDeriv x1 / (2 * y1)
    have hLamP : lamP * (2 * y1) = E.evalDeriv x1 := ExplicitField.div_mul_cancel _ h2y
    let α := (y3 - y1 - lamP * (x3 - x1)) / (x3 - x1) ^ 2
    let β := lamP - 2 * α * x1
    let γ := y1 - α * x1 ^ 2 - β * x1
    have hαMul : α * (x3 - x1) ^ 2 = y3 - y1 - lamP * (x3 - x1) :=
      ExplicitField.div_mul_cancel _ hd31Sq
    have hy1 : y1 = α * x1 ^ 2 + β * x1 + γ := by dsimp only [γ]; ring1
    have hSlope1 : 2 * α * x1 + β = lamP := by dsimp only [β]; ring1
    have hy3 : y3 = α * x3 ^ 2 + β * x3 + γ := by
      dsimp only [γ, β]
      calc y3 = (y3 - y1 - lamP * (x3 - x1)) + y1 + lamP * (x3 - x1) := by ring1
        _ = α * (x3 - x1) ^ 2 + y1 + lamP * (x3 - x1) := by rw [← hαMul]
        _ = α * x3 ^ 2 + (lamP - 2 * α * x1) * x3 + (y1 - α * x1 ^ 2 - (lamP - 2 * α * x1) * x1) := by ring1
    by_cases hα : α = 0
    · -- R lies on the tangent line to E at P: P + P = -R!
      rw [hα] at hy1 hy3 hSlope1
      have hβEq : β = lamP := by rw [← hSlope1]; ring1
      have hy1' : y1 = lamP * x1 + γ := by rw [hy1, hβEq]; ring1
      have hy3' : y3 = lamP * x3 + γ := by rw [hy3, hβEq]; ring1
      let c2 := E.b2 - lamP ^ 2 + (2 * x1 + x3)
      let c1 := E.b4 - 2 * lamP * γ - (x1 ^ 2 + 2 * x1 * x3)
      let c0 := E.b6 - γ ^ 2 + x1 ^ 2 * x3
      have hPoly : ∀ X : K,
          E.evalCubic X - (lamP * X + γ) ^ 2 - (X - x1) ^ 2 * (X - x3) =
          c2 * X ^ 2 + c1 * X + c0 := by
        intro X; unfold WeierstrassCurve.evalCubic; dsimp only [c2, c1, c0]; ring1
      have he1 : c2 * x1 ^ 2 + c1 * x1 + c0 = 0 := by
        rw [← hPoly x1, ← hy1', h1]; ring1
      have he3 : c2 * x3 ^ 2 + c1 * x3 + c0 = 0 := by
        rw [← hPoly x3, ← hy3', h3]; ring1
      have hed : 2 * c2 * x1 + c1 = 0 := by
        dsimp only [c2, c1]
        calc 2 * (E.b2 - lamP ^ 2 + (2 * x1 + x3)) * x1 +
              (E.b4 - 2 * lamP * γ - (x1 ^ 2 + 2 * x1 * x3))
            = (3 * x1 ^ 2 + 2 * E.b2 * x1 + E.b4) - 2 * lamP * (lamP * x1 + γ) := by ring1
          _ = E.evalDeriv x1 - 2 * lamP * y1 := by rw [← hy1']; rfl
          _ = lamP * (2 * y1) - 2 * lamP * y1 := by rw [← hLamP]
          _ = 0 := by ring1
      have hCoeffs := quad_coeffs_zero_of_double_and_root hd31 he1 hed he3
      have hSum : x1 + x1 + x3 = lamP ^ 2 - E.b2 := by
        calc x1 + x1 + x3 = c2 + (lamP ^ 2 - E.b2) := by dsimp only [c2]; ring1
          _ = 0 + _ := by rw [hCoeffs.1]
          _ = _ := by ring1
      have hMid : x1 * x1 + x1 * x3 + x3 * x1 = E.b4 - 2 * lamP * γ := by
        calc x1 * x1 + x1 * x3 + x3 * x1 = (E.b4 - 2 * lamP * γ) - c1 := by dsimp only [c1]; ring1
          _ = _ - 0 := by rw [hCoeffs.2.1]
          _ = _ := by ring1
      have hPP : add (.affine x1 y1 h1) (.affine x1 y1 h1) = (Point.affine x3 y3 h3).neg :=
        add_eq_neg_of_line_factor hTwo hy1' hy1' hy3' hSum hMid
      have hPR : add (.affine x1 y1 h1) (.affine x3 y3 h3) = (Point.affine x1 y1 h1).neg :=
        add_eq_neg_of_line_factor hTwo hy1' hy3' hy1'
          (by rw [← hSum]; ring1) (by rw [← hMid]; ring1)
      rw [hPP, hPR, neg_add_cancel, add_neg_cancel]
    · -- Hermite parabola α ≠ 0: fourth intersection (x4, y4)!
      have hα2 : α ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hα
      let x4 := (1 - 2 * α * β) / α ^ 2 - 2 * x1 - x3
      let y4 := α * x4 ^ 2 + β * x4 + γ
      have hV3 : 2 * α * β - 1 = -(α ^ 2 * (x1 + x1 + x3 + x4)) := by
        have hMul : α ^ 2 * (x1 + x1 + x3 + x4) = 1 - 2 * α * β := by
          calc α ^ 2 * (x1 + x1 + x3 + x4)
              = (1 - 2 * α * β) / α ^ 2 * α ^ 2 := by dsimp only [x4]; ring1
            _ = 1 - 2 * α * β := ExplicitField.div_mul_cancel _ hα2
        rw [hMul]; ring1
      let c2 := β ^ 2 + 2 * α * γ - E.b2 - α ^ 2 * (x1 * x1 + x3 * x4 + (x1 + x1) * (x3 + x4))
      let c1 := 2 * β * γ - E.b4 + α ^ 2 * (x1 * x1 * (x3 + x4) + x3 * x4 * (x1 + x1))
      let c0 := γ ^ 2 - E.b6 - α ^ 2 * (x1 * x1 * x3 * x4)
      have hPoly : ∀ X : K,
          (α * X ^ 2 + β * X + γ) ^ 2 - E.evalCubic X -
            α ^ 2 * (X - x1) * (X - x1) * (X - x3) * (X - x4) =
          c2 * X ^ 2 + c1 * X + c0 := by
        intro X
        unfold WeierstrassCurve.evalCubic
        dsimp only [c2, c1, c0]
        have h3c : 2 * α * β - 1 + α ^ 2 * (x1 + x1 + x3 + x4) = 0 := by rw [hV3]; ring1
        calc (α * X ^ 2 + β * X + γ) ^ 2 - (X ^ 3 + E.b2 * X ^ 2 + E.b4 * X + E.b6) -
              α ^ 2 * (X - x1) * (X - x1) * (X - x3) * (X - x4)
            = (2 * α * β - 1 + α ^ 2 * (x1 + x1 + x3 + x4)) * X ^ 3 +
              ((β ^ 2 + 2 * α * γ - E.b2 - α ^ 2 * (x1 * x1 + x3 * x4 + (x1 + x1) * (x3 + x4))) * X ^ 2 +
               (2 * β * γ - E.b4 + α ^ 2 * (x1 * x1 * (x3 + x4) + x3 * x4 * (x1 + x1))) * X +
               (γ ^ 2 - E.b6 - α ^ 2 * (x1 * x1 * x3 * x4))) := by ring1
          _ = 0 * X ^ 3 + _ := by rw [h3c]
          _ = _ := by ring1
      have he1 : c2 * x1 ^ 2 + c1 * x1 + c0 = 0 := by
        rw [← hPoly x1, ← hy1, h1]; ring1
      have he3 : c2 * x3 ^ 2 + c1 * x3 + c0 = 0 := by
        rw [← hPoly x3, ← hy3, h3]; ring1
      have hed : 2 * c2 * x1 + c1 = 0 := by
        dsimp only [c2, c1]
        have h3c : 2 * α * β - 1 + α ^ 2 * (x1 + x1 + x3 + x4) = 0 := by rw [hV3]; ring1
        calc 2 * (β ^ 2 + 2 * α * γ - E.b2 - α ^ 2 * (x1 * x1 + x3 * x4 + (x1 + x1) * (x3 + x4))) * x1 +
              (2 * β * γ - E.b4 + α ^ 2 * (x1 * x1 * (x3 + x4) + x3 * x4 * (x1 + x1)))
            = 2 * (2 * α * x1 + β) * (α * x1 ^ 2 + β * x1 + γ) -
                (3 * x1 ^ 2 + 2 * E.b2 * x1 + E.b4) -
                3 * (2 * α * β - 1 + α ^ 2 * (x1 + x1 + x3 + x4)) * x1 ^ 2 := by ring1
          _ = 2 * lamP * y1 - E.evalDeriv x1 - 3 * 0 * x1 ^ 2 := by rw [hSlope1, ← hy1, h3c]; rfl
          _ = lamP * (2 * y1) - E.evalDeriv x1 := by ring1
          _ = E.evalDeriv x1 - E.evalDeriv x1 := by rw [hLamP]
          _ = 0 := by ring1
      have hCoeffs := quad_coeffs_zero_of_double_and_root hd31 he1 hed he3
      have h4 : y4 ^ 2 = E.evalCubic x4 := by
        have hAt4 := hPoly x4
        rw [hCoeffs.1, hCoeffs.2.1, hCoeffs.2.2] at hAt4
        have hDiff0 : y4 ^ 2 - E.evalCubic x4 = 0 := by
          dsimp only [y4]
          calc (α * x4 ^ 2 + β * x4 + γ) ^ 2 - E.evalCubic x4
              = ((α * x4 ^ 2 + β * x4 + γ) ^ 2 - E.evalCubic x4 -
                  α ^ 2 * (x4 - x1) * (x4 - x1) * (x4 - x3) * (x4 - x4)) := by ring1
            _ = 0 * x4 ^ 2 + 0 * x4 + 0 := hAt4
            _ = 0 := by ring1
        calc y4 ^ 2 = (y4 ^ 2 - E.evalCubic x4) + E.evalCubic x4 := by ring1
          _ = 0 + E.evalCubic x4 := by rw [hDiff0]
          _ = E.evalCubic x4 := by ring1
      have hV2 : β ^ 2 + 2 * α * γ - E.b2 =
          α ^ 2 * (x1 * x1 + x3 * x4 + (x1 + x1) * (x3 + x4)) := by
        calc β ^ 2 + 2 * α * γ - E.b2
            = c2 + α ^ 2 * (x1 * x1 + x3 * x4 + (x1 + x1) * (x3 + x4)) := by dsimp only [c2]; ring1
          _ = 0 + _ := by rw [hCoeffs.1]
          _ = _ := by ring1
      have hV1 : 2 * β * γ - E.b4 =
          -(α ^ 2 * (x1 * x1 * (x3 + x4) + x3 * x4 * (x1 + x1))) := by
        calc 2 * β * γ - E.b4
            = c1 - α ^ 2 * (x1 * x1 * (x3 + x4) + x3 * x4 * (x1 + x1)) := by dsimp only [c1]; ring1
          _ = 0 - _ := by rw [hCoeffs.2.1]
          _ = _ := by ring1
      have hPair1 := parabola_four_points_sum_zero (E := E) hTwo hα hy1 hy1 hy3 (rfl : y4 = _)
        hV3 hV2 hV1 (h1 := h1) (h2 := h1) (h3 := h3) (h4 := h4)
      have hPair2 := parabola_four_points_sum_zero (E := E) hTwo hα hy1 hy3 hy1 (rfl : y4 = _)
        (by rw [hV3]; ring1) (by rw [hV2]; ring1) (by rw [hV1]; ring1)
        (h1 := h1) (h2 := h3) (h3 := h1) (h4 := h4)
      have hLHS := add_eq_neg_of_pair_sum_zero hTwo hPair1
      have hRHS := add_eq_neg_of_pair_sum_zero hTwo hPair2
      rw [hLHS, add_comm (.affine x1 y1 h1) (add _ _), hRHS]

/-! ## Full constructive associativity `(P + Q) + R = P + (Q + R)` -/

/-- Two affine points with equal `x`-coordinates are either equal or negations of each other. -/
private theorem affine_eq_or_eq_neg_of_x_eq [DecidableEq K] {x1 y1 x2 y2 : K}
    {h1 : y1 ^ 2 = E.evalCubic x1} {h2 : y2 ^ 2 = E.evalCubic x2} (hx : x1 = x2) :
    Point.affine x1 y1 h1 = Point.affine x2 y2 h2 ∨
      Point.affine x1 y1 h1 = (Point.affine x2 y2 h2).neg := by
  have hSq : (y1 - y2) * (y1 + y2) = 0 := by
    calc (y1 - y2) * (y1 + y2) = y1 ^ 2 - y2 ^ 2 := by ring1
      _ = E.evalCubic x1 - E.evalCubic x2 := by rw [h1, h2]
      _ = 0 := by rw [hx]; ring1
  by_cases hSub : y1 - y2 = 0
  · left
    apply affine_ext hx
    calc y1 = (y1 - y2) + y2 := by ring1
      _ = 0 + y2 := by rw [hSub]
      _ = y2 := by ring1
  · right
    have hAdd0 := ExplicitField.eq_zero_of_mul_eq_zero_left hSub hSq
    apply affine_ext hx
    calc y1 = (y1 + y2) - y2 := by ring1
      _ = 0 - y2 := by rw [hAdd0]
      _ = -y2 := by ring1

/-- **Associativity of elliptic curve addition**: `(P + Q) + R = P + (Q + R)` for all `P, Q, R`
on any smooth 3-parameter Weierstrass curve `E` over any explicit field `K` with `(2 : K) ≠ 0`. -/
theorem add_assoc [DecidableEq K] (hTwo : (2 : K) ≠ 0) (P Q R : Point E) :
    add (add P Q) R = add P (add Q R) := by
  cases P with
  | zero => rw [zero_add, zero_add]
  | affine x1 y1 h1 =>
      cases Q with
      | zero => rw [add_zero, zero_add]
      | affine x2 y2 h2 =>
          cases R with
          | zero => rw [add_zero, add_zero]
          | affine x3 y3 h3 =>
              by_cases h12 : x1 = x2
              · rcases affine_eq_or_eq_neg_of_x_eq (h1 := h1) (h2 := h2) h12 with hEq | hNeg
                · rw [hEq]
                  by_cases h23 : x2 = x3
                  · rcases affine_eq_or_eq_neg_of_x_eq (h1 := h2) (h2 := h3) h23 with hEq23 | hNeg23
                    · rw [hEq23, add_comm]
                    · rw [hNeg23, neg_add_cancel, add_zero]
                      have hC := add_neg_add_cancel hTwo (Point.affine x3 y3 h3).neg (Point.affine x3 y3 h3).neg
                      rw [neg_neg] at hC
                      exact hC
                  · exact add_assoc_double hTwo h2 h3 h23
                · rw [hNeg, neg_add_cancel, zero_add, add_comm (Point.affine x2 y2 h2),
                    add_comm (Point.affine x2 y2 h2).neg, add_neg_add_cancel hTwo]
              · by_cases h23 : x2 = x3
                · rcases affine_eq_or_eq_neg_of_x_eq (h1 := h2) (h2 := h3) h23 with hEq23 | hNeg23
                  · rw [hEq23]
                    have h31 : x3 ≠ x1 := fun h => h12 (h.symm.trans h23.symm)
                    have hD := add_assoc_double hTwo h3 h1 h31
                    rw [add_comm (.affine x3 y3 h3) (.affine x1 y1 h1),
                      add_comm (add (.affine x3 y3 h3) (.affine x3 y3 h3)) (.affine x1 y1 h1),
                      add_comm (.affine x3 y3 h3) (add (.affine x1 y1 h1) (.affine x3 y3 h3))] at hD
                    exact hD.symm
                  · rw [hNeg23, neg_add_cancel, add_zero]
                    have hC := add_neg_add_cancel hTwo (.affine x1 y1 h1) (Point.affine x3 y3 h3).neg
                    rw [neg_neg] at hC
                    exact hC
                · by_cases h31 : x3 = x1
                  · rcases affine_eq_or_eq_neg_of_x_eq (h1 := h3) (h2 := h1) h31 with hEq31 | hNeg31
                    · rw [hEq31, add_comm (add (.affine x1 y1 h1) (.affine x2 y2 h2)),
                        add_comm (.affine x2 y2 h2)]
                    · rw [hNeg31, add_comm (.affine x1 y1 h1) (.affine x2 y2 h2),
                        add_neg_add_cancel hTwo, add_comm (.affine x2 y2 h2),
                        add_comm (.affine x1 y1 h1) (add _ _)]
                      have hC := add_neg_add_cancel hTwo (.affine x2 y2 h2) (Point.affine x1 y1 h1).neg
                      rw [neg_neg, add_comm (.affine x2 y2 h2)] at hC
                      exact hC.symm
                  · exact add_assoc_distinct hTwo h1 h2 h3 h12 h23 h31

/-! ## Abelian-group corollaries for `nsmul`, `zsmul`, and `sub` -/

/-- `P + Q = P + R → Q = R`. -/
theorem add_left_cancel [DecidableEq K] (hTwo : (2 : K) ≠ 0) {P Q R : Point E}
    (h : add P Q = add P R) : Q = R := by
  have h1 := congrArg (fun S => add S P.neg) h
  rw [add_comm P Q, add_comm P R, add_neg_add_cancel hTwo, add_neg_add_cancel hTwo] at h1
  exact h1

/-- `P + Q = P ↔ Q = 𝒪`. -/
theorem add_eq_left_iff [DecidableEq K] (hTwo : (2 : K) ≠ 0) (P Q : Point E) :
    add P Q = P ↔ Q = .zero :=
  ⟨fun h => add_left_cancel hTwo (h.trans (add_zero P).symm),
   fun h => by rw [h, add_zero]⟩

/-- `(m + n) • P = m • P + n • P`. -/
theorem nsmul_add [DecidableEq K] (hTwo : (2 : K) ≠ 0) :
    ∀ (m n : Nat) (P : Point E),
      nsmul (m + n) P = add (nsmul m P) (nsmul n P)
  | m, 0, P => by rw [Nat.add_zero]; exact (add_zero _).symm
  | m, n + 1, P => by
      change add (nsmul (m + n) P) P = add (nsmul m P) (add (nsmul n P) P)
      rw [nsmul_add hTwo m n P, add_assoc hTwo]

/-- `(m * n) • P = m • (n • P)`. -/
theorem nsmul_mul [DecidableEq K] (hTwo : (2 : K) ≠ 0) :
    ∀ (m n : Nat) (P : Point E),
      nsmul (m * n) P = nsmul m (nsmul n P)
  | 0, _, _ => by rw [Nat.zero_mul]; rfl
  | m + 1, n, P => by
      rw [Nat.succ_mul, nsmul_add hTwo (m * n) n P, nsmul_mul hTwo m n P]
      rfl

/-- `n • (-P) = -(n • P)`. -/
theorem nsmul_neg [DecidableEq K] :
    ∀ (n : Nat) (P : Point E), nsmul n P.neg = (nsmul n P).neg
  | 0, _ => rfl
  | n + 1, P => by
      change add (nsmul n P.neg) P.neg = (add (nsmul n P) P).neg
      rw [nsmul_neg n P, ← neg_add]

/-- `n • (P + Q) = n • P + n • Q`. -/
theorem nsmul_add_point [DecidableEq K] (hTwo : (2 : K) ≠ 0) :
    ∀ (n : Nat) (P Q : Point E),
      nsmul n (add P Q) = add (nsmul n P) (nsmul n Q)
  | 0, _, _ => rfl
  | n + 1, P, Q => by
      change add (nsmul n (add P Q)) (add P Q) = add (add (nsmul n P) P) (add (nsmul n Q) Q)
      rw [nsmul_add_point hTwo n P Q, add_assoc hTwo, ← add_assoc hTwo (nsmul n Q),
        add_comm (nsmul n Q) P, add_assoc hTwo P (nsmul n Q), ← add_assoc hTwo]

/-- `n • 𝒪 = 𝒪` for every `n : Nat`. -/
theorem nsmul_zero [DecidableEq K] : ∀ (n : Nat), nsmul n (.zero : Point E) = .zero
  | 0 => rfl
  | n + 1 => by
      change add (nsmul n (.zero : Point E)) .zero = .zero
      rw [nsmul_zero n]; rfl

/-- If `d ∣ n` and `d • P = 𝒪`, then `n • P = 𝒪`. -/
theorem nsmul_eq_zero_of_dvd [DecidableEq K] (hTwo : (2 : K) ≠ 0) {P : Point E} {d n : Nat}
    (hDvd : d ∣ n) (hd : nsmul d P = .zero) : nsmul n P = .zero := by
  rcases hDvd with ⟨k, rfl⟩
  rw [Nat.mul_comm, nsmul_mul hTwo, hd]
  exact nsmul_zero k

/-- Remainder closure: if `m • P = 𝒪` and `n • P = 𝒪`, then `(m % n) • P = 𝒪`. -/
theorem nsmul_mod_eq_zero [DecidableEq K] (hTwo : (2 : K) ≠ 0) {P : Point E} {m n : Nat}
    (hm : nsmul m P = .zero) (hn : nsmul n P = .zero) : nsmul (m % n) P = .zero := by
  have hDM : m % n + n * (m / n) = m := Purelib.Data.Nat.Division.mod_add_div m n
  have hAdd := nsmul_add hTwo (m % n) (n * (m / n)) P
  rw [hDM, hm, Nat.mul_comm n (m / n), nsmul_mul hTwo, hn, nsmul_zero, add_zero] at hAdd
  exact hAdd.symm

/-- Exact divisibility characterization of torsion multiples: if `d ≥ 1` is the minimal positive
order of `P` (`d • P = 𝒪` and `k • P ≠ 𝒪` for all `1 ≤ k < d`), then for every `n : Nat`,
`n • P = 𝒪 ↔ d ∣ n`. -/
theorem nsmul_eq_zero_iff_dvd_of_minimal [DecidableEq K] (hTwo : (2 : K) ≠ 0) {P : Point E}
    {d : Nat} (hd1 : 1 ≤ d) (hd : nsmul d P = .zero)
    (hMin : ∀ k, 1 ≤ k → k < d → nsmul k P ≠ .zero) (n : Nat) :
    nsmul n P = .zero ↔ d ∣ n := by
  constructor
  · intro hn
    have hRem : nsmul (n % d) P = .zero := nsmul_mod_eq_zero hTwo hn hd
    cases hMod : n % d with
    | zero =>
        refine ⟨n / d, ?_⟩
        have hDM := Purelib.Data.Nat.Division.mod_add_div n d
        rw [hMod, Nat.zero_add] at hDM
        exact hDM.symm
    | succ r =>
        have hLt : r + 1 < d := hMod ▸ Nat.mod_lt n hd1
        have hGe : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
        rw [hMod] at hRem
        exact False.elim (hMin (r + 1) hGe hLt hRem)
  · intro hDvd
    exact nsmul_eq_zero_of_dvd hTwo hDvd hd

end Point

end

end Purelib.Curves.Elliptic
