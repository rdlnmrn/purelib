module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Group.Negation
public import Purelib.Curves.Elliptic.Weierstrass
import Purelib.Tactic.Ring

/-!
# Chord-and-tangent group operations and collinearity on Weierstrass curves

Implements executable negation `neg`, chord-and-tangent addition `add`, subtraction `sub`,
scalar multiples `nsmul` and `zsmul`, proves basic group axioms (`zero_add`, `add_zero`,
`add_comm`, `add_neg_cancel`, `neg_add`), and proves the unified line-intersection theorem
`add_eq_neg_of_line_factor` handling both secants and tangents in a single statement.
-/

namespace Purelib.Curves.Elliptic

open Purelib.Algebra.Field (ExplicitField)

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

namespace Point

variable {K : Type*} [ExplicitField K] {E : WeierstrassCurve K}

/-- Negation `-P` on `E` (reflection across the `x`-axis). -/
@[expose] def neg : Point E → Point E
  | .zero => .zero
  | .affine x y hOn => .affine x (-y) (by
      calc (-y) ^ 2 = y ^ 2 := by ring1
        _ = E.evalCubic x := hOn)

/-- Negation is involutive: `-(-P) = P`. -/
theorem neg_neg : ∀ P : Point E, P.neg.neg = P
  | .zero => rfl
  | .affine _ _ _ => affine_ext rfl (by ring1)

/-- Negation of `zero` is `zero`. -/
theorem neg_zero : (Point.zero : Point E).neg = .zero := rfl

/-- Negation is injective. -/
theorem neg_injective {P Q : Point E} (h : P.neg = Q.neg) : P = Q := by
  have h2 := congrArg Point.neg h
  rw [neg_neg, neg_neg] at h2
  exact h2

/-- Core affine addition curve-equation identity for a secant line `y = λ x + ν` through
`(x₁, y₁)` and `(x₂, y₂)` with `x₁ ≠ x₂`. -/
theorem secant_onCurve (E : WeierstrassCurve K) (x1 y1 x2 y2 lam : K)
    (h1 : y1 ^ 2 = E.evalCubic x1)
    (h2 : y2 ^ 2 = E.evalCubic x2)
    (hLam : lam * (x2 - x1) = y2 - y1) (hNe : x2 - x1 ≠ 0) :
    (lam * (x1 - (lam ^ 2 - E.b2 - x1 - x2)) - y1) ^ 2 =
      E.evalCubic (lam ^ 2 - E.b2 - x1 - x2) := by
  unfold WeierstrassCurve.evalCubic at h1 h2 ⊢
  -- Subtract h1 from h2: (y2 - y1)(y2 + y1) = (x2 - x1)(x2^2 + x1 x2 + x1^2 + b2(x1 + x2) + b4)
  have hDiff : (x2 - x1) * (lam * (y1 + y2) - (x2 ^ 2 + x1 * x2 + x1 ^ 2 + E.b2 * (x1 + x2) + E.b4)) = 0 := by
    calc (x2 - x1) * (lam * (y1 + y2) - (x2 ^ 2 + x1 * x2 + x1 ^ 2 + E.b2 * (x1 + x2) + E.b4))
        = (lam * (x2 - x1)) * (y1 + y2) -
            ((x2 ^ 3 + E.b2 * x2 ^ 2 + E.b4 * x2 + E.b6) - (x1 ^ 3 + E.b2 * x1 ^ 2 + E.b4 * x1 + E.b6)) := by ring1
      _ = (y2 - y1) * (y1 + y2) - (y2 ^ 2 - y1 ^ 2) := by rw [hLam, ← h1, ← h2]
      _ = 0 := by ring1
  have hLin : lam * (y1 + y2) = x2 ^ 2 + x1 * x2 + x1 ^ 2 + E.b2 * (x1 + x2) + E.b4 := by
    have h0 := ExplicitField.eq_zero_of_mul_eq_zero_left hNe hDiff
    calc lam * (y1 + y2)
        = (lam * (y1 + y2) - (x2 ^ 2 + x1 * x2 + x1 ^ 2 + E.b2 * (x1 + x2) + E.b4)) +
            (x2 ^ 2 + x1 * x2 + x1 ^ 2 + E.b2 * (x1 + x2) + E.b4) := by ring1
      _ = 0 + _ := by rw [h0]
      _ = _ := by ring1
  have h2y1 : 2 * lam * y1 = x2 ^ 2 + x1 * x2 + x1 ^ 2 + E.b2 * (x1 + x2) + E.b4 - lam ^ 2 * (x2 - x1) := by
    calc 2 * lam * y1 = lam * (y1 + y2) - lam * (y2 - y1) := by ring1
      _ = (x2 ^ 2 + x1 * x2 + x1 ^ 2 + E.b2 * (x1 + x2) + E.b4) - lam * (lam * (x2 - x1)) := by
          rw [hLin, ← hLam]
      _ = x2 ^ 2 + x1 * x2 + x1 ^ 2 + E.b2 * (x1 + x2) + E.b4 - lam ^ 2 * (x2 - x1) := by ring1
  set x3 := lam ^ 2 - E.b2 - x1 - x2
  calc (lam * (x1 - x3) - y1) ^ 2
      = lam ^ 2 * (x1 - x3) ^ 2 - (2 * lam * y1) * (x1 - x3) + y1 ^ 2 := by ring1
    _ = lam ^ 2 * (x1 - x3) ^ 2 -
          (x2 ^ 2 + x1 * x2 + x1 ^ 2 + E.b2 * (x1 + x2) + E.b4 - lam ^ 2 * (x2 - x1)) * (x1 - x3) +
          (x1 ^ 3 + E.b2 * x1 ^ 2 + E.b4 * x1 + E.b6) := by rw [h2y1, h1]
    _ = x3 ^ 3 + E.b2 * x3 ^ 2 + E.b4 * x3 + E.b6 := by dsimp only [x3]; ring1

/-- Core affine doubling curve-equation identity for a tangent line at `(x₁, y₁)` with `2 y₁ ≠ 0`. -/
theorem tangent_onCurve (E : WeierstrassCurve K) (x1 y1 lam : K)
    (h1 : y1 ^ 2 = E.evalCubic x1)
    (hLam : lam * (2 * y1) = E.evalDeriv x1) :
    (lam * (x1 - (lam ^ 2 - E.b2 - 2 * x1)) - y1) ^ 2 =
      E.evalCubic (lam ^ 2 - E.b2 - 2 * x1) := by
  unfold WeierstrassCurve.evalCubic at h1 ⊢
  unfold WeierstrassCurve.evalDeriv at hLam
  set x3 := lam ^ 2 - E.b2 - 2 * x1
  calc (lam * (x1 - x3) - y1) ^ 2
      = lam ^ 2 * (x1 - x3) ^ 2 - (lam * (2 * y1)) * (x1 - x3) + y1 ^ 2 := by ring1
    _ = lam ^ 2 * (x1 - x3) ^ 2 - (3 * x1 ^ 2 + 2 * E.b2 * x1 + E.b4) * (x1 - x3) +
          (x1 ^ 3 + E.b2 * x1 ^ 2 + E.b4 * x1 + E.b6) := by rw [hLam, h1]
    _ = x3 ^ 3 + E.b2 * x3 ^ 2 + E.b4 * x3 + E.b6 := by dsimp only [x3]; ring1

/-- Two affine points on `E` with equal `x`-coordinates and `y₁ + y₂ ≠ 0` have `y₁ = y₂`. -/
theorem y_eq_of_x_eq_of_add_ne_zero {x1 y1 x2 y2 : K}
    (h1 : y1 ^ 2 = E.evalCubic x1) (h2 : y2 ^ 2 = E.evalCubic x2)
    (hx : x1 = x2) (hy : y1 + y2 ≠ 0) : y1 = y2 := by
  have hSq : (y1 - y2) * (y1 + y2) = 0 := by
    calc (y1 - y2) * (y1 + y2) = y1 ^ 2 - y2 ^ 2 := by ring1
      _ = E.evalCubic x1 - E.evalCubic x2 := by rw [h1, h2]
      _ = 0 := by rw [hx]; ring1
  have hSub : y1 - y2 = 0 :=
    ExplicitField.eq_zero_of_mul_eq_zero_left hy (by rw [mul_comm]; exact hSq)
  calc y1 = (y1 - y2) + y2 := by ring1
    _ = 0 + y2 := by rw [hSub]
    _ = y2 := by ring1

/-- Executable chord-and-tangent addition `P + Q` on a smooth Weierstrass curve `E`. -/
@[expose] def add [DecidableEq K] : Point E → Point E → Point E
  | .zero, Q => Q
  | P, .zero => P
  | .affine x1 y1 h1, .affine x2 y2 h2 =>
      if hx : x1 = x2 then
        if hy : y1 + y2 = 0 then
          .zero
        else
          have hy1 : y1 = y2 := y_eq_of_x_eq_of_add_ne_zero h1 h2 hx hy
          have h2y : 2 * y1 ≠ 0 := by
            intro h0; apply hy
            calc y1 + y2 = 2 * y1 := by rw [← hy1]; ring1
              _ = 0 := h0
          let lam := E.evalDeriv x1 / (2 * y1)
          let x3 := lam ^ 2 - E.b2 - 2 * x1
          let y3 := lam * (x1 - x3) - y1
          .affine x3 y3 (tangent_onCurve E x1 y1 lam h1
            (ExplicitField.div_mul_cancel (E.evalDeriv x1) h2y))
      else
        have hNe : x2 - x1 ≠ 0 := ExplicitField.sub_ne_zero_of_ne (fun h => hx h.symm)
        let lam := (y2 - y1) / (x2 - x1)
        let x3 := lam ^ 2 - E.b2 - x1 - x2
        let y3 := lam * (x1 - x3) - y1
        .affine x3 y3 (secant_onCurve E x1 y1 x2 y2 lam h1 h2
          (ExplicitField.div_mul_cancel (y2 - y1) hNe) hNe)

/-- Subtraction `P - Q := P + (-Q)` on `E`. -/
@[expose] def sub [DecidableEq K] (P Q : Point E) : Point E :=
  add P Q.neg

/-- Natural scalar multiplication `n • P` on `E`. -/
@[expose] def nsmul [DecidableEq K] : Nat → Point E → Point E
  | 0, _ => .zero
  | n + 1, P => add (nsmul n P) P

/-- Integer scalar multiplication `k • P` on `E`. -/
@[expose] def zsmul [DecidableEq K] : Int → Point E → Point E
  | Int.ofNat n, P => nsmul n P
  | Int.negSucc n, P => (nsmul (n + 1) P).neg

/-- Specification of `add` when doubling a point with `2 y₁ ≠ 0`. -/
theorem add_double_eq [DecidableEq K]
    {x1 y1 : K} (h1 : y1 ^ 2 = E.evalCubic x1) (hy : y1 + y1 ≠ 0) :
    ∃ hOn, add (.affine x1 y1 h1) (.affine x1 y1 h1) =
      .affine ((E.evalDeriv x1 / (2 * y1)) ^ 2 - E.b2 - 2 * x1)
        ((E.evalDeriv x1 / (2 * y1)) * (x1 - ((E.evalDeriv x1 / (2 * y1)) ^ 2 - E.b2 - 2 * x1)) - y1)
        hOn := by
  dsimp only [add]
  rw [dite_eq_left rfl, dite_eq_right hy]
  exact ⟨_, rfl⟩

/-- Specification of `add` for two affine points with distinct `x`-coordinates `x₁ ≠ x₂`. -/
theorem add_secant_eq [DecidableEq K]
    {x1 y1 x2 y2 : K} (h1 : y1 ^ 2 = E.evalCubic x1) (h2 : y2 ^ 2 = E.evalCubic x2)
    (hx : x1 ≠ x2) :
    ∃ hOn, add (.affine x1 y1 h1) (.affine x2 y2 h2) =
      .affine (((y2 - y1) / (x2 - x1)) ^ 2 - E.b2 - x1 - x2)
        (((y2 - y1) / (x2 - x1)) * (x1 - (((y2 - y1) / (x2 - x1)) ^ 2 - E.b2 - x1 - x2)) - y1)
        hOn := by
  dsimp only [add]
  rw [dite_eq_right hx]
  exact ⟨_, rfl⟩

/-- Left identity: `𝒪 + P = P`. -/
theorem zero_add [DecidableEq K] (P : Point E) :
    add .zero P = P := rfl

/-- Right identity: `P + 𝒪 = P`. -/
theorem add_zero [DecidableEq K] (P : Point E) :
    add P .zero = P := by
  cases P <;> rfl

/-- Left inverse: `(-P) + P = 𝒪`. -/
theorem neg_add_cancel [DecidableEq K] (P : Point E) :
    add P.neg P = .zero := by
  cases P with
  | zero => rfl
  | affine x y h =>
      dsimp only [neg, add]
      have hSum : -y + y = 0 := by ring1
      rw [dite_eq_left rfl, dite_eq_left hSum]

/-- Right inverse: `P + (-P) = 𝒪`. -/
theorem add_neg_cancel [DecidableEq K] (P : Point E) :
    add P P.neg = .zero := by
  cases P with
  | zero => rfl
  | affine x y h =>
      dsimp only [neg, add]
      have hSum : y + -y = 0 := by ring1
      rw [dite_eq_left rfl, dite_eq_left hSum]

/-- Commutativity: `P + Q = Q + P`. -/
theorem add_comm [DecidableEq K] (P Q : Point E) :
    add P Q = add Q P := by
  cases P with
  | zero => rw [zero_add, add_zero]
  | affine x1 y1 h1 =>
      cases Q with
      | zero => rw [zero_add, add_zero]
      | affine x2 y2 h2 =>
          dsimp only [add]
          by_cases hx : x1 = x2
          · have hx' : x2 = x1 := hx.symm
            rw [dite_eq_left hx, dite_eq_left hx']
            by_cases hy : y1 + y2 = 0
            · have hy' : y2 + y1 = 0 := by rw [_root_.add_comm y2 y1]; exact hy
              rw [dite_eq_left hy, dite_eq_left hy']
            · have hy' : ¬ (y2 + y1 = 0) := fun h => hy (by rw [_root_.add_comm y1 y2]; exact h)
              rw [dite_eq_right hy, dite_eq_right hy']
              have hy1 : y1 = y2 := y_eq_of_x_eq_of_add_ne_zero h1 h2 hx hy
              subst hx; subst hy1; rfl
          · have hx' : ¬ (x2 = x1) := fun h => hx h.symm
            rw [dite_eq_right hx, dite_eq_right hx']
            have hNe1 : x2 - x1 ≠ 0 := ExplicitField.sub_ne_zero_of_ne hx'
            have hNe2 : x1 - x2 ≠ 0 := ExplicitField.sub_ne_zero_of_ne hx
            have hLamEq : (y2 - y1) / (x2 - x1) = (y1 - y2) / (x1 - x2) := by
              apply ExplicitField.eq_of_mul_eq_mul_right hNe1
              rw [ExplicitField.div_mul_cancel _ hNe1]
              apply ExplicitField.eq_of_mul_eq_mul_right hNe2
              calc (y2 - y1) * (x1 - x2) = -(y1 - y2) * (x1 - x2) := by ring1
                _ = (y1 - y2) * (-(x1 - x2)) := by ring1
                _ = (y1 - y2) * (x2 - x1) := by ring1
                _ = ((y1 - y2) / (x1 - x2) * (x1 - x2)) * (x2 - x1) := by
                    rw [ExplicitField.div_mul_cancel _ hNe2]
                _ = (y1 - y2) / (x1 - x2) * (x2 - x1) * (x1 - x2) := by ring1
            apply affine_ext
            · rw [hLamEq]; ring1
            · rw [hLamEq]
              set lam := (y1 - y2) / (x1 - x2)
              have hSlope : lam * (x1 - x2) = y1 - y2 := ExplicitField.div_mul_cancel _ hNe2
              calc lam * (x1 - (lam ^ 2 - E.b2 - x1 - x2)) - y1
                  = lam * (x2 - (lam ^ 2 - E.b2 - x2 - x1)) + lam * (x1 - x2) - y1 := by ring1
                _ = lam * (x2 - (lam ^ 2 - E.b2 - x2 - x1)) + (y1 - y2) - y1 := by rw [hSlope]
                _ = lam * (x2 - (lam ^ 2 - E.b2 - x2 - x1)) - y2 := by ring1

/-- Negation distributes over addition: `-(P + Q) = (-P) + (-Q)`. -/
theorem neg_add [DecidableEq K] (P Q : Point E) :
    (add P Q).neg = add P.neg Q.neg := by
  cases P with
  | zero => rfl
  | affine x1 y1 h1 =>
      cases Q with
      | zero => rfl
      | affine x2 y2 h2 =>
          dsimp only [add, neg]
          by_cases hx : x1 = x2
          · rw [dite_eq_left hx, dite_eq_left hx]
            by_cases hy : y1 + y2 = 0
            · have hy' : -y1 + -y2 = 0 := by
                calc -y1 + -y2 = -(y1 + y2) := by ring1
                  _ = -0 := by rw [hy]
                  _ = 0 := by ring1
              rw [dite_eq_left hy, dite_eq_left hy']
            · have hy' : ¬ (-y1 + -y2 = 0) := fun h => hy (by
                calc y1 + y2 = -(-y1 + -y2) := by ring1
                  _ = -0 := by rw [h]
                  _ = 0 := by ring1)
              rw [dite_eq_right hy, dite_eq_right hy']
              have hLam : E.evalDeriv x1 / (2 * -y1) = -(E.evalDeriv x1 / (2 * y1)) := by
                rw [show (2 : K) * -y1 = -(2 * y1) by ring1, ExplicitField.div_neg]
              apply affine_ext
              · rw [hLam]; ring1
              · rw [hLam]; ring1
          · rw [dite_eq_right hx, dite_eq_right hx]
            have hLam : (-y2 - -y1) / (x2 - x1) = -((y2 - y1) / (x2 - x1)) := by
              rw [show -y2 - -y1 = -(y2 - y1) by ring1,
                ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
              ring1
            apply affine_ext
            · rw [hLam]; ring1
            · rw [hLam]; ring1

/-- **Unified line-intersection theorem** (handles both secants `x₁ ≠ x₂` and tangents `x₁ = x₂`):
if three affine points `P₁, P₂, P₃` lie on `y = λ x + ν` and satisfy the cubic factor Vieta
identities of `E.evalCubic X - (λ X + ν)² = (X - x₁)(X - x₂)(X - x₃)`, then `P₁ + P₂ = -P₃`. -/
theorem add_eq_neg_of_line_factor [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {x1 y1 x2 y2 x3 y3 lam nu : K}
    {h1 : y1 ^ 2 = E.evalCubic x1} {h2 : y2 ^ 2 = E.evalCubic x2} {h3 : y3 ^ 2 = E.evalCubic x3}
    (hy1 : y1 = lam * x1 + nu) (hy2 : y2 = lam * x2 + nu) (hy3 : y3 = lam * x3 + nu)
    (hSum : x1 + x2 + x3 = lam ^ 2 - E.b2)
    (hMid : x1 * x2 + x2 * x3 + x3 * x1 = E.b4 - 2 * lam * nu) :
    add (.affine x1 y1 h1) (.affine x2 y2 h2) = (Point.affine x3 y3 h3).neg := by
  dsimp only [add, neg]
  by_cases hx : x1 = x2
  · rw [dite_eq_left hx]
    subst hx
    have hyEq : y1 = y2 := by rw [hy1, hy2]
    subst hyEq
    -- Differentiating f(X) - (lam X + nu)^2 = (X - x1)^2 (X - x3) at x1 gives f'(x1) = 2 lam y1
    have hDeriv : E.evalDeriv x1 = 2 * lam * y1 := by
      unfold WeierstrassCurve.evalDeriv
      have h1' : E.b2 = lam ^ 2 - (2 * x1 + x3) := by
        calc E.b2 = lam ^ 2 - (2 * x1 + x3) + ((x1 + x1 + x3) - (lam ^ 2 - E.b2)) := by ring1
          _ = lam ^ 2 - (2 * x1 + x3) + ((lam ^ 2 - E.b2) - (lam ^ 2 - E.b2)) := by rw [hSum]
          _ = lam ^ 2 - (2 * x1 + x3) := by ring1
      have h2' : E.b4 = x1 ^ 2 + 2 * x1 * x3 + 2 * lam * nu := by
        calc E.b4 = (x1 ^ 2 + 2 * x1 * x3) + 2 * lam * nu -
              ((x1 * x1 + x1 * x3 + x3 * x1) - (E.b4 - 2 * lam * nu)) := by ring1
          _ = (x1 ^ 2 + 2 * x1 * x3) + 2 * lam * nu - ((E.b4 - 2 * lam * nu) - (E.b4 - 2 * lam * nu)) := by rw [hMid]
          _ = x1 ^ 2 + 2 * x1 * x3 + 2 * lam * nu := by ring1
      rw [h1', h2', hy1]; ring1
    have h2yNe : y1 + y1 ≠ 0 := by
      intro h0
      have hy0 : y1 = 0 := ExplicitField.eq_zero_of_mul_eq_zero_left hTwo
        (by calc 2 * y1 = y1 + y1 := by ring1
              _ = 0 := h0)
      have hf0 : E.evalCubic x1 = 0 := by rw [← h1, hy0]; ring1
      have hfp0 : E.evalDeriv x1 = 0 := by rw [hDeriv, hy0]; ring1
      exact E.evalDeriv_ne_zero_of_evalCubic_eq_zero hf0 hfp0
    rw [dite_eq_right h2yNe]
    have h2yNe' : 2 * y1 ≠ 0 := by
      intro h0; apply h2yNe
      calc y1 + y1 = 2 * y1 := by ring1
        _ = 0 := h0
    have hLamEq : E.evalDeriv x1 / (2 * y1) = lam := by
      apply ExplicitField.eq_of_mul_eq_mul_right h2yNe'
      rw [ExplicitField.div_mul_cancel _ h2yNe', hDeriv]; ring1
    apply affine_ext
    · rw [hLamEq]
      calc lam ^ 2 - E.b2 - 2 * x1 = (x1 + x1 + x3) - 2 * x1 := by rw [← hSum]
        _ = x3 := by ring1
    · rw [hLamEq]
      have hx3Eq : lam ^ 2 - E.b2 - 2 * x1 = x3 := by
        calc lam ^ 2 - E.b2 - 2 * x1 = (x1 + x1 + x3) - 2 * x1 := by rw [← hSum]
          _ = x3 := by ring1
      rw [hx3Eq, hy1, hy3]; ring1
  · rw [dite_eq_right hx]
    have hNe : x2 - x1 ≠ 0 := ExplicitField.sub_ne_zero_of_ne (fun h => hx h.symm)
    have hLamEq : (y2 - y1) / (x2 - x1) = lam := by
      apply ExplicitField.eq_of_mul_eq_mul_right hNe
      rw [ExplicitField.div_mul_cancel _ hNe, hy1, hy2]; ring1
    apply affine_ext
    · rw [hLamEq]
      calc lam ^ 2 - E.b2 - x1 - x2 = (x1 + x2 + x3) - x1 - x2 := by rw [← hSum]
        _ = x3 := by ring1
    · rw [hLamEq]
      have hx3Eq : lam ^ 2 - E.b2 - x1 - x2 = x3 := by
        calc lam ^ 2 - E.b2 - x1 - x2 = (x1 + x2 + x3) - x1 - x2 := by rw [← hSum]
          _ = x3 := by ring1
      rw [hx3Eq, hy1, hy3]; ring1

/-- **Parabolic 4-point lemma**: if four affine points `P₁, P₂, P₃, P₄` on `E` lie on a parabola
`y = α x² + β x + γ` (`α ≠ 0`) satisfying the two leading Vieta identities of
`(α X² + β X + γ)² - E.evalCubic X = α² (X - x₁)(X - x₂)(X - x₃)(X - x₄)`, then
`(P₁ + P₂) + (P₃ + P₄) = 𝒪`. Works unconditionally even when points coincide! -/
theorem parabola_four_points_sum_zero [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {x1 y1 x2 y2 x3 y3 x4 y4 α β γ : K}
    {h1 : y1 ^ 2 = E.evalCubic x1} {h2 : y2 ^ 2 = E.evalCubic x2}
    {h3 : y3 ^ 2 = E.evalCubic x3} {h4 : y4 ^ 2 = E.evalCubic x4}
    (hα : α ≠ 0)
    (hy1 : y1 = α * x1 ^ 2 + β * x1 + γ) (hy2 : y2 = α * x2 ^ 2 + β * x2 + γ)
    (hy3 : y3 = α * x3 ^ 2 + β * x3 + γ) (hy4 : y4 = α * x4 ^ 2 + β * x4 + γ)
    (hV3 : 2 * α * β - 1 = -(α ^ 2 * (x1 + x2 + x3 + x4)))
    (hV2 : β ^ 2 + 2 * α * γ - E.b2 =
      α ^ 2 * (x1 * x2 + x3 * x4 + (x1 + x2) * (x3 + x4)))
    (hV1 : 2 * β * γ - E.b4 =
      -(α ^ 2 * (x1 * x2 * (x3 + x4) + x3 * x4 * (x1 + x2)))) :
    add (add (.affine x1 y1 h1) (.affine x2 y2 h2))
      (add (.affine x3 y3 h3) (.affine x4 y4 h4)) = .zero := by
  -- Define the two secant/tangent lines L₁₂ and L₃₄ through (P₁, P₂) and (P₃, P₄)
  let lam12 := α * (x1 + x2) + β
  let nu12 := γ - α * x1 * x2
  let lam34 := α * (x3 + x4) + β
  let nu34 := γ - α * x3 * x4
  -- Key identity: α * (lam12 + lam34) = 1
  have hSumLam : α * (lam12 + lam34) = 1 := by
    dsimp only [lam12, lam34]
    calc α * (α * (x1 + x2) + β + (α * (x3 + x4) + β))
        = α ^ 2 * (x1 + x2 + x3 + x4) + 2 * α * β := by ring1
      _ = -(2 * α * β - 1) + 2 * α * β := by
          have hNeg : α ^ 2 * (x1 + x2 + x3 + x4) = -(2 * α * β - 1) := by
            rw [hV3]; ring1
          rw [hNeg]
      _ = 1 := by ring1
  -- Common third intersection point (x*, y*) with x* = lam12² - b2 - x1 - x2 = lam34² - b2 - x3 - x4
  let xs := lam12 ^ 2 - E.b2 - x1 - x2
  let ys := -(lam12 * xs + nu12)
  have hxs : lam34 ^ 2 - E.b2 - x3 - x4 = xs := by
    apply ExplicitField.eq_of_mul_eq_mul_left hα
    have hD : α * (lam34 ^ 2 - E.b2 - x3 - x4) - α * xs = 0 := by
      dsimp only [xs]
      calc α * (lam34 ^ 2 - E.b2 - x3 - x4) - α * (lam12 ^ 2 - E.b2 - x1 - x2)
          = (α * (lam12 + lam34)) * (lam34 - lam12) - α * ((x3 + x4) - (x1 + x2)) := by ring1
        _ = 1 * (lam34 - lam12) - α * ((x3 + x4) - (x1 + x2)) := by rw [hSumLam]
        _ = 0 := by dsimp only [lam12, lam34]; ring1
    calc α * (lam34 ^ 2 - E.b2 - x3 - x4) = (α * (lam34 ^ 2 - E.b2 - x3 - x4) - α * xs) + α * xs := by ring1
      _ = 0 + α * xs := by rw [hD]
      _ = α * xs := by ring1
  -- Show (lam12 * xs + nu12) + (lam34 * xs + nu34) = 0, i.e., lam34 * xs + nu34 = ys
  have hys : lam34 * xs + nu34 = ys := by
    apply ExplicitField.eq_of_mul_eq_mul_left hα
    have hSumY : α * ((lam12 * xs + nu12) + (lam34 * xs + nu34)) = 0 := by
      calc α * ((lam12 * xs + nu12) + (lam34 * xs + nu34))
          = (α * (lam12 + lam34)) * xs + α * (nu12 + nu34) := by ring1
        _ = 1 * xs + α * (nu12 + nu34) := by rw [hSumLam]
        _ = (lam12 ^ 2 - E.b2 - x1 - x2) + α * (2 * γ - α * (x1 * x2 + x3 * x4)) := by
            dsimp only [xs, nu12, nu34]; ring1
        _ = (α ^ 2 * (x1 + x2) ^ 2 + 2 * α * β * (x1 + x2) - (x1 + x2)) +
              (β ^ 2 + 2 * α * γ - E.b2) - α ^ 2 * (x1 * x2 + x3 * x4) := by
            dsimp only [lam12]; ring1
        _ = (α ^ 2 * (x1 + x2) ^ 2 + (2 * α * β - 1) * (x1 + x2)) +
              (α ^ 2 * (x1 * x2 + x3 * x4 + (x1 + x2) * (x3 + x4))) -
              α ^ 2 * (x1 * x2 + x3 * x4) := by rw [hV2]; ring1
        _ = α ^ 2 * (x1 + x2) ^ 2 + (-(α ^ 2 * (x1 + x2 + x3 + x4))) * (x1 + x2) +
              α ^ 2 * ((x1 + x2) * (x3 + x4)) := by rw [hV3]; ring1
        _ = 0 := by ring1
    dsimp only [ys]
    calc α * (lam34 * xs + nu34)
        = α * ((lam12 * xs + nu12) + (lam34 * xs + nu34)) + α * -(lam12 * xs + nu12) := by ring1
      _ = 0 + α * -(lam12 * xs + nu12) := by rw [hSumY]
      _ = α * -(lam12 * xs + nu12) := by ring1
  -- Common Vieta substitutions for hMid12 and hMid34:
  have hV3' : 2 * α * β = 1 - α ^ 2 * (x1 + x2 + x3 + x4) := by
    calc 2 * α * β = (2 * α * β - 1) + 1 := by ring1
      _ = -(α ^ 2 * (x1 + x2 + x3 + x4)) + 1 := by rw [hV3]
      _ = 1 - α ^ 2 * (x1 + x2 + x3 + x4) := by ring1
  have hV2' : E.b2 = β ^ 2 + 2 * α * γ - α ^ 2 * (x1 * x2 + x3 * x4 + (x1 + x2) * (x3 + x4)) := by
    calc E.b2 = (β ^ 2 + 2 * α * γ) - (β ^ 2 + 2 * α * γ - E.b2) := by ring1
      _ = _ := by rw [hV2]
  have hV1' : E.b4 = 2 * β * γ + α ^ 2 * (x1 * x2 * (x3 + x4) + x3 * x4 * (x1 + x2)) := by
    calc E.b4 = 2 * β * γ - (2 * β * γ - E.b4) := by ring1
      _ = 2 * β * γ - -(α ^ 2 * (x1 * x2 * (x3 + x4) + x3 * x4 * (x1 + x2))) := by rw [hV1]
      _ = _ := by ring1
  have hxsSimple : xs = α ^ 2 * (x1 * x2 + x3 * x4) - 2 * α * γ := by
    dsimp only [xs, lam12]
    calc (α * (x1 + x2) + β) ^ 2 - E.b2 - x1 - x2
        = α ^ 2 * (x1 + x2) ^ 2 + (2 * α * β) * (x1 + x2) + β ^ 2 - E.b2 - (x1 + x2) := by ring1
      _ = α ^ 2 * (x1 + x2) ^ 2 + (1 - α ^ 2 * (x1 + x2 + x3 + x4)) * (x1 + x2) + β ^ 2 -
            (β ^ 2 + 2 * α * γ - α ^ 2 * (x1 * x2 + x3 * x4 + (x1 + x2) * (x3 + x4))) -
            (x1 + x2) := by rw [hV3', hV2']
      _ = α ^ 2 * (x1 * x2 + x3 * x4) - 2 * α * γ := by ring1
  -- Verify hMid12: x1*x2 + (x1 + x2)*xs = b4 - 2*lam12*nu12
  have hMid12 : x1 * x2 + x2 * xs + xs * x1 = E.b4 - 2 * lam12 * nu12 := by
    apply ExplicitField.eq_of_mul_eq_mul_left hα
    rw [hxsSimple, hV1']
    dsimp only [lam12, nu12]
    calc α * (x1 * x2 + x2 * (α ^ 2 * (x1 * x2 + x3 * x4) - 2 * α * γ) +
            (α ^ 2 * (x1 * x2 + x3 * x4) - 2 * α * γ) * x1)
        = α * x1 * x2 + α ^ 3 * (x1 * x2 + x3 * x4) * (x1 + x2) - 2 * α ^ 2 * γ * (x1 + x2) := by ring1
      _ = α * (2 * β * γ + α ^ 2 * (x1 * x2 * (x3 + x4) + x3 * x4 * (x1 + x2))) -
            2 * α * (α * (x1 + x2) + β) * (γ - α * x1 * x2) +
            (1 - 2 * α * β - α ^ 2 * (x1 + x2 + x3 + x4)) * (α * x1 * x2) := by ring1
      _ = α * (2 * β * γ + α ^ 2 * (x1 * x2 * (x3 + x4) + x3 * x4 * (x1 + x2)) -
            2 * (α * (x1 + x2) + β) * (γ - α * x1 * x2)) := by
          have h0 : 1 - 2 * α * β - α ^ 2 * (x1 + x2 + x3 + x4) = 0 := by rw [hV3']; ring1
          rw [h0]; ring1
  -- Symmetrically hMid34:
  have hMid34 : x3 * x4 + x4 * xs + xs * x3 = E.b4 - 2 * lam34 * nu34 := by
    apply ExplicitField.eq_of_mul_eq_mul_left hα
    rw [hxsSimple, hV1']
    dsimp only [lam34, nu34]
    calc α * (x3 * x4 + x4 * (α ^ 2 * (x1 * x2 + x3 * x4) - 2 * α * γ) +
            (α ^ 2 * (x1 * x2 + x3 * x4) - 2 * α * γ) * x3)
        = α * x3 * x4 + α ^ 3 * (x1 * x2 + x3 * x4) * (x3 + x4) - 2 * α ^ 2 * γ * (x3 + x4) := by ring1
      _ = α * (2 * β * γ + α ^ 2 * (x1 * x2 * (x3 + x4) + x3 * x4 * (x1 + x2))) -
            2 * α * (α * (x3 + x4) + β) * (γ - α * x3 * x4) +
            (1 - 2 * α * β - α ^ 2 * (x1 + x2 + x3 + x4)) * (α * x3 * x4) := by ring1
      _ = α * (2 * β * γ + α ^ 2 * (x1 * x2 * (x3 + x4) + x3 * x4 * (x1 + x2)) -
            2 * (α * (x3 + x4) + β) * (γ - α * x3 * x4)) := by
          have h0 : 1 - 2 * α * β - α ^ 2 * (x1 + x2 + x3 + x4) = 0 := by rw [hV3']; ring1
          rw [h0]; ring1
  -- Verify (xs, ys) lies on E!
  have hOnS : ys ^ 2 = E.evalCubic xs := by
    have hNeg : ys ^ 2 = (lam12 * xs + nu12) ^ 2 := by dsimp only [ys]; ring1
    rw [hNeg]
    -- Use E.evalCubic X - (lam12 X + nu12)^2 = (X - x1)(X - x2)(X - xs) + (E.evalCubic x1 - y1^2)
    have hCubic : ∀ X : K,
        E.evalCubic X - (lam12 * X + nu12) ^ 2 =
          (X - x1) * (X - x2) * (X - xs) + (E.evalCubic x1 - (lam12 * x1 + nu12) ^ 2) := by
      intro X
      unfold WeierstrassCurve.evalCubic
      have hS1 : E.b2 = lam12 ^ 2 - (x1 + x2 + xs) := by dsimp only [xs]; ring1
      have hS2 : E.b4 = x1 * x2 + x2 * xs + xs * x1 + 2 * lam12 * nu12 := by
        calc E.b4 = (E.b4 - 2 * lam12 * nu12) + 2 * lam12 * nu12 := by ring1
          _ = x1 * x2 + x2 * xs + xs * x1 + 2 * lam12 * nu12 := by rw [← hMid12]
      rw [hS1, hS2]; ring1
    have hAtS := hCubic xs
    have hy1' : lam12 * x1 + nu12 = y1 := by dsimp only [lam12, nu12]; rw [hy1]; ring1
    rw [hy1', h1] at hAtS
    have hZero : E.evalCubic xs - (lam12 * xs + nu12) ^ 2 = 0 := by
      rw [hAtS]; ring1
    calc (lam12 * xs + nu12) ^ 2
        = E.evalCubic xs - (E.evalCubic xs - (lam12 * xs + nu12) ^ 2) := by ring1
      _ = E.evalCubic xs - 0 := by rw [hZero]
      _ = E.evalCubic xs := by ring1
  -- Apply add_eq_neg_of_line_factor to (P₁, P₂, -S) and (P₃, P₄, S)!
  have h12 : add (.affine x1 y1 h1) (.affine x2 y2 h2) = .affine xs ys hOnS := by
    have hNegS : (Point.affine xs (-ys) (by rw [show (-ys) ^ 2 = ys ^ 2 by ring1]; exact hOnS)).neg =
        .affine xs ys hOnS := affine_ext rfl (by ring1)
    rw [← hNegS]
    exact add_eq_neg_of_line_factor hTwo
      (by dsimp only [lam12, nu12]; rw [hy1]; ring1)
      (by dsimp only [lam12, nu12]; rw [hy2]; ring1)
      (by dsimp only [ys]; ring1)
      (by dsimp only [xs]; ring1)
      hMid12
  have h34 : add (.affine x3 y3 h3) (.affine x4 y4 h4) = (Point.affine xs ys hOnS).neg :=
    add_eq_neg_of_line_factor hTwo
      (by dsimp only [lam34, nu34]; rw [hy3]; ring1)
      (by dsimp only [lam34, nu34]; rw [hy4]; ring1)
      hys.symm
      (by rw [← hxs]; ring1)
      hMid34
  rw [h12, h34, add_neg_cancel]

end Point

end

end Purelib.Curves.Elliptic
