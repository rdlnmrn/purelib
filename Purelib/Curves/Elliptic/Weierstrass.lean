module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.Embedding
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Smooth 3-parameter Weierstrass elliptic curves over explicit fields

Represents smooth elliptic curves `Y² = X³ + b₂ X² + b₄ X + b₆` over any explicit field `K`
with `(2 : K) ≠ 0` (including characteristic `3`), with an explicit cubic discriminant witness
`disc ≠ 0`, quotient-free affine-plus-infinity points `Point E`, square completion from long
Weierstrass equations `ofLongForm`, and field-embedding base change.
-/

namespace Purelib.Curves.Elliptic

open Purelib.Algebra.Field (ExplicitField Embedding)

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

/-- Cubic discriminant `Δ = -4 b₂³ b₆ + b₂² b₄² + 18 b₂ b₄ b₆ - 4 b₄³ - 27 b₆²` of
`X³ + b₂ X² + b₄ X + b₆`. -/
@[expose] def cubicDisc {K : Type*} [ExplicitField K] (b2 b4 b6 : K) : K :=
  -4 * b2 ^ 3 * b6 + b2 ^ 2 * b4 ^ 2 + 18 * b2 * b4 * b6 - 4 * b4 ^ 3 - 27 * b6 ^ 2

/-- Exact integer Bézout identity linking `f(x) = x³ + b₂ x² + b₄ x + b₆`, its derivative
`f'(x) = 3 x² + 2 b₂ x + b₄`, and `cubicDisc b2 b4 b6` (valid in every characteristic). -/
theorem cubicDisc_bezout {K : Type*} [ExplicitField K] (b2 b4 b6 x : K) :
    ((18 * b4 - 6 * b2 ^ 2) * x + (15 * b2 * b4 - 4 * b2 ^ 3 - 27 * b6)) *
        (x ^ 3 + b2 * x ^ 2 + b4 * x + b6) +
      ((2 * b2 ^ 2 - 6 * b4) * x ^ 2 + (2 * b2 ^ 3 - 7 * b2 * b4 + 9 * b6) * x +
        (b2 ^ 2 * b4 - 4 * b4 ^ 2 + 3 * b2 * b6)) *
        (3 * x ^ 2 + 2 * b2 * x + b4) =
      cubicDisc b2 b4 b6 := by
  unfold cubicDisc
  ring1

set_option genInjectivity false in
/-- A smooth 3-parameter Weierstrass elliptic curve `Y² = X³ + b₂ X² + b₄ X + b₆` over `K`. -/
@[ext]
structure WeierstrassCurve (K : Type*) [ExplicitField K] where
  /-- Quadratic coefficient `b₂`. -/ b2 : K
  /-- Linear coefficient `b₄`. -/ b4 : K
  /-- Constant coefficient `b₆`. -/ b6 : K
  /-- Nonzero cubic discriminant witness certifying smoothness. -/
  disc_ne_zero : cubicDisc b2 b4 b6 ≠ 0

constructive_injectivity WeierstrassCurve

namespace WeierstrassCurve

variable {K : Type*} [ExplicitField K]

/-- Evaluate the cubic RHS `f(x) = x³ + b₂ x² + b₄ x + b₆`. -/
@[expose] def evalCubic (E : WeierstrassCurve K) (x : K) : K :=
  x ^ 3 + E.b2 * x ^ 2 + E.b4 * x + E.b6

/-- Evaluate the formal derivative `f'(x) = 3 x² + 2 b₂ x + b₄`. -/
@[expose] def evalDeriv (E : WeierstrassCurve K) (x : K) : K :=
  3 * x ^ 2 + 2 * E.b2 * x + E.b4

/-- Smoothness: no root of `f(x) = 0` is a root of `f'(x) = 0`. -/
theorem evalDeriv_ne_zero_of_evalCubic_eq_zero (E : WeierstrassCurve K) {x : K}
    (hf : E.evalCubic x = 0) : E.evalDeriv x ≠ 0 := by
  intro hfp
  apply E.disc_ne_zero
  have hB := cubicDisc_bezout E.b2 E.b4 E.b6 x
  change _ * E.evalCubic x + _ * E.evalDeriv x = cubicDisc E.b2 E.b4 E.b6 at hB
  rw [hf, hfp] at hB
  calc cubicDisc E.b2 E.b4 E.b6 = _ * 0 + _ * 0 := hB.symm
    _ = 0 := by ring1

/-- Construct a 3-parameter `WeierstrassCurve K` by completing the square on a long Weierstrass
equation `Y² + a₁ X Y + a₃ Y = X³ + a₂ X² + a₄ X + a₆` (when `2 ≠ 0`). -/
@[expose] def ofLongForm (a1 a2 a3 a4 a6 : K)
    (hDisc : cubicDisc (a2 + a1 ^ 2 / 4) (a4 + a1 * a3 / 2) (a6 + a3 ^ 2 / 4) ≠ 0) :
    WeierstrassCurve K where
  b2 := a2 + a1 ^ 2 / 4
  b4 := a4 + a1 * a3 / 2
  b6 := a6 + a3 ^ 2 / 4
  disc_ne_zero := hDisc

/-- Square-completion identity for `ofLongForm`. -/
theorem ofLongForm_eq_iff (hTwo : (2 : K) ≠ 0) (a1 a2 a3 a4 a6 x y : K) :
    (y + (a1 * x + a3) / 2) ^ 2 =
      x ^ 3 + (a2 + a1 ^ 2 / 4) * x ^ 2 + (a4 + a1 * a3 / 2) * x + (a6 + a3 ^ 2 / 4) ↔
    y ^ 2 + a1 * x * y + a3 * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6 := by
  have h4 : (4 : K) ≠ 0 := by
    have h22 := ExplicitField.mul_ne_zero hTwo hTwo
    rwa [show (2 : K) * 2 = 4 by ring1] at h22
  have hInv2 : (2 : K)⁻¹ * 2 = 1 := by
    rw [mul_comm]; exact ExplicitField.mul_inv_cancel 2 hTwo
  have hInv4 : (4 : K)⁻¹ = (2 : K)⁻¹ * (2 : K)⁻¹ := by
    apply ExplicitField.eq_of_mul_eq_mul_right h4
    rw [show (4 : K)⁻¹ * 4 = 4 * (4 : K)⁻¹ from mul_comm _ _, ExplicitField.mul_inv_cancel 4 h4]
    calc (1 : K) = 1 * 1 := (one_mul 1).symm
      _ = ((2 : K)⁻¹ * 2) * ((2 : K)⁻¹ * 2) := by rw [hInv2]
      _ = (2 : K)⁻¹ * (2 : K)⁻¹ * 4 := by ring1
  have hDiff :
      (y + (a1 * x + a3) / 2) ^ 2 -
        (x ^ 3 + (a2 + a1 ^ 2 / 4) * x ^ 2 + (a4 + a1 * a3 / 2) * x + (a6 + a3 ^ 2 / 4)) =
      (y ^ 2 + a1 * x * y + a3 * y) - (x ^ 3 + a2 * x ^ 2 + a4 * x + a6) := by
    rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
      ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv, hInv4]
    have h2m : ∀ z : K, z * (2 : K)⁻¹ * 2 = z := fun z => by
      calc z * (2 : K)⁻¹ * 2 = z * ((2 : K)⁻¹ * 2) := by ring1
        _ = z * 1 := by rw [hInv2]
        _ = z := mul_one z
    have hL : (y + (a1 * x + a3) * (2 : K)⁻¹) ^ 2 =
        y ^ 2 + (a1 * x + a3) * y + (a1 * x + a3) ^ 2 * ((2 : K)⁻¹ * (2 : K)⁻¹) := by
      calc (y + (a1 * x + a3) * (2 : K)⁻¹) ^ 2
          = y ^ 2 + ((a1 * x + a3) * (2 : K)⁻¹ * 2) * y +
              (a1 * x + a3) ^ 2 * ((2 : K)⁻¹ * (2 : K)⁻¹) := by ring1
        _ = y ^ 2 + (a1 * x + a3) * y + (a1 * x + a3) ^ 2 * ((2 : K)⁻¹ * (2 : K)⁻¹) := by
            rw [h2m]
    rw [hL]
    have hMid : a1 * a3 * (2 : K)⁻¹ = 2 * a1 * a3 * ((2 : K)⁻¹ * (2 : K)⁻¹) := by
      calc a1 * a3 * (2 : K)⁻¹ = a1 * a3 * (2 : K)⁻¹ * 1 := (mul_one _).symm
        _ = a1 * a3 * (2 : K)⁻¹ * ((2 : K)⁻¹ * 2) := by rw [hInv2]
        _ = 2 * a1 * a3 * ((2 : K)⁻¹ * (2 : K)⁻¹) := by ring1
    rw [hMid]
    ring1
  constructor
  · intro h
    have h0 : (y ^ 2 + a1 * x * y + a3 * y) - (x ^ 3 + a2 * x ^ 2 + a4 * x + a6) = 0 := by
      rw [← hDiff, h]; ring1
    calc y ^ 2 + a1 * x * y + a3 * y
        = ((y ^ 2 + a1 * x * y + a3 * y) - (x ^ 3 + a2 * x ^ 2 + a4 * x + a6)) +
            (x ^ 3 + a2 * x ^ 2 + a4 * x + a6) := by ring1
      _ = 0 + (x ^ 3 + a2 * x ^ 2 + a4 * x + a6) := by rw [h0]
      _ = x ^ 3 + a2 * x ^ 2 + a4 * x + a6 := by ring1
  · intro h
    have h0 : (y + (a1 * x + a3) / 2) ^ 2 -
        (x ^ 3 + (a2 + a1 ^ 2 / 4) * x ^ 2 + (a4 + a1 * a3 / 2) * x + (a6 + a3 ^ 2 / 4)) = 0 := by
      rw [hDiff, h]; ring1
    calc (y + (a1 * x + a3) / 2) ^ 2
        = ((y + (a1 * x + a3) / 2) ^ 2 -
            (x ^ 3 + (a2 + a1 ^ 2 / 4) * x ^ 2 + (a4 + a1 * a3 / 2) * x + (a6 + a3 ^ 2 / 4))) +
            (x ^ 3 + (a2 + a1 ^ 2 / 4) * x ^ 2 + (a4 + a1 * a3 / 2) * x + (a6 + a3 ^ 2 / 4)) := by
            ring1
      _ = 0 + _ := by rw [h0]
      _ = _ := by ring1

/-- Scale a Weierstrass curve by `u ∈ Kˣ`: `(b₂, b₄, b₆) ↦ (u² b₂, u⁴ b₄, u⁶ b₆)`. -/
@[expose] def scale (E : WeierstrassCurve K) (u : K) (hu : u ≠ 0) : WeierstrassCurve K where
  b2 := u ^ 2 * E.b2
  b4 := u ^ 4 * E.b4
  b6 := u ^ 6 * E.b6
  disc_ne_zero := by
    have hD : cubicDisc (u ^ 2 * E.b2) (u ^ 4 * E.b4) (u ^ 6 * E.b6) =
        u ^ 12 * cubicDisc E.b2 E.b4 E.b6 := by
      unfold cubicDisc; ring1
    rw [hD]
    exact ExplicitField.mul_ne_zero (ExplicitField.pow_ne_zero_of_ne_zero hu 12) E.disc_ne_zero

/-- Map a Weierstrass curve along a field embedding `φ : Embedding K L`. -/
@[expose] def map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (E : WeierstrassCurve K) : WeierstrassCurve L where
  b2 := φ.toFun E.b2
  b4 := φ.toFun E.b4
  b6 := φ.toFun E.b6
  disc_ne_zero := by
    have hPow : ∀ (a : K) (n : Nat), φ.toFun (a ^ n) = (φ.toFun a) ^ n := by
      intro a n
      induction n with
      | zero => rw [pow_zero, pow_zero]; exact φ.map_one
      | succ k ih =>
          rw [pow_succ, pow_succ, φ.map_mul, ih]
    have hNat : ∀ n : Nat, φ.toFun (n : K) = (n : L) := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero, Nat.cast_zero]; exact φ.map_zero
      | succ k ih =>
          rw [Nat.cast_succ, Nat.cast_succ, φ.map_add, ih, φ.map_one]
    have hDisc : cubicDisc (φ.toFun E.b2) (φ.toFun E.b4) (φ.toFun E.b6) =
        φ.toFun (cubicDisc E.b2 E.b4 E.b6) := by
      unfold cubicDisc
      rw [φ.map_sub, φ.map_sub, φ.map_add, φ.map_add,
        φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul,
        φ.map_neg, hPow, hPow, hPow, hPow, hPow,
        show (4 : K) = ((4 : Nat) : K) by ring1,
        show (18 : K) = ((18 : Nat) : K) by ring1,
        show (27 : K) = ((27 : Nat) : K) by ring1,
        show (4 : L) = ((4 : Nat) : L) by ring1,
        show (18 : L) = ((18 : Nat) : L) by ring1,
        show (27 : L) = ((27 : Nat) : L) by ring1,
        hNat 4, hNat 18, hNat 27]
    rw [hDisc]
    intro h0
    exact E.disc_ne_zero ((φ.map_zero_iff _).mp h0)

end WeierstrassCurve

/-! ## Quotient-free points `Point E` -/

set_option genInjectivity false in
/-- A `K`-rational point on a smooth Weierstrass curve `E`: either the point at infinity `zero`
or an affine point `(x, y)` satisfying `y² = E.evalCubic x`. -/
inductive Point {K : Type*} [ExplicitField K] (E : WeierstrassCurve K) where
  /-- The point at infinity `𝒪` (group identity). -/
  | zero : Point E
  /-- An affine point `(x, y)` on `E`. -/
  | affine (x y : K) (onCurve : y ^ 2 = E.evalCubic x) : Point E

constructive_injectivity Point

namespace Point

variable {K : Type*} [ExplicitField K] {E : WeierstrassCurve K}

/-- Extensionality for affine points on `E`. -/
theorem affine_ext {x₁ y₁ x₂ y₂ : K}
    {h₁ : y₁ ^ 2 = E.evalCubic x₁} {h₂ : y₂ ^ 2 = E.evalCubic x₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    Point.affine x₁ y₁ h₁ = Point.affine x₂ y₂ h₂ := by
  subst hx; subst hy; rfl

/-- Zero-axiom decidable equality on `Point E`. -/
instance instDecidableEq [DecidableEq K] : DecidableEq (Point E) := fun P Q =>
  match P, Q with
  | .zero, .zero => isTrue rfl
  | .zero, .affine _ _ _ => isFalse (fun h => by cases h)
  | .affine _ _ _, .zero => isFalse (fun h => by cases h)
  | .affine x₁ y₁ _, .affine x₂ y₂ _ =>
      match decEq x₁ x₂ with
      | isFalse hne => isFalse (fun h => hne (Point.affine.inj h).1)
      | isTrue hx =>
          match decEq y₁ y₂ with
          | isFalse hne => isFalse (fun h => hne (Point.affine.inj h).2)
          | isTrue hy => isTrue (affine_ext hx hy)

/-- Map a point `P : Point E` along a field embedding `φ : Embedding K L`. -/
@[expose] def map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) : Point E → Point (E.map φ)
  | .zero => .zero
  | .affine x y hOn =>
      .affine (φ.toFun x) (φ.toFun y) (by
        have hPow : ∀ (a : K) (n : Nat), φ.toFun (a ^ n) = (φ.toFun a) ^ n := by
          intro a n
          induction n with
          | zero => rw [pow_zero, pow_zero]; exact φ.map_one
          | succ k ih => rw [pow_succ, pow_succ, φ.map_mul, ih]
        unfold WeierstrassCurve.evalCubic WeierstrassCurve.map
        dsimp only
        rw [← hPow y 2, hOn]
        unfold WeierstrassCurve.evalCubic
        rw [φ.map_add, φ.map_add, φ.map_add, φ.map_mul, φ.map_mul, hPow x 3, hPow x 2])

/-- `Point.map φ` is injective. -/
theorem map_injective {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) {P Q : Point E} (h : P.map φ = Q.map φ) : P = Q := by
  cases P with
  | zero =>
      cases Q with
      | zero => rfl
      | affine _ _ _ => cases h
  | affine x₁ y₁ h₁ =>
      cases Q with
      | zero => cases h
      | affine x₂ y₂ h₂ =>
          have hInj := Point.affine.inj h
          exact affine_ext (φ.injective hInj.1) (φ.injective hInj.2)

/-- `P.map φ = .zero ↔ P = .zero`. -/
theorem map_eq_zero_iff {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (P : Point E) : P.map φ = .zero ↔ P = .zero :=
  ⟨fun h => map_injective φ h, fun h => by rw [h]; rfl⟩

/-- Casting an affine point across a curve equality `hE : E₁ = E₂` preserves coordinates. -/
theorem cast_affine {E₁ E₂ : WeierstrassCurve K} (hE : E₁ = E₂) (x y : K)
    (h1 : y ^ 2 = E₁.evalCubic x) :
    cast (congrArg Point hE) (Point.affine x y h1) =
      Point.affine x y (by rw [← hE]; exact h1) := by
  subst hE; rfl

end Point

end

end Purelib.Curves.Elliptic
