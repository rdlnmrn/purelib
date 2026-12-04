module

import Mathlib.Algebra.Ring.Defs
import Purelib.Algebra.Field.Embedding
import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Field.Finite.Five
public import Purelib.Algebra.Field.Finite.Seven
public import Purelib.Algebra.Field.Finite.Eleven
public import Purelib.Algebra.Field.Finite.Thirteen
import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Projective.Plane.Basic
import Purelib.Geometry.Projective.Plane.Conic
public import Purelib.Geometry.Poncelet
import Purelib.NumberTheory.SquareClass.Rational.Nonsquare
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Worked constructive Poncelet closure examples

Concrete, kernel-checked demonstrations of the Poncelet formalization across:
- exact rational Euler bicentric triangles (`n = 3`) from multiple starting flags;
- exact rational and `ℚ(√2)` quadratic-extension Fuss bicentric quadrilaterals (`n = 4`)
  with irrational inradius `r = 12/√13`, plus Fuss `n = 5, 6` certificates;
- exact rational (`n = 4`) and `ℚ(√2)` (`n = 3, 6`) confocal elliptic billiard trajectories
  with Wildberger equal-spread reflection;
- exact finite-field Cayley-determinant period certificates over `𝔽₅`, `𝔽₇`, `𝔽₁₁`, and `𝔽₁₃`
  verified by kernel `decide`.
-/

namespace Purelib.Examples.Geometry.Poncelet.WorkedExamples

open Purelib.Algebra.Field (ExplicitField Embedding)
open Purelib.Algebra.Field.Finite
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Projective.Plane
open Purelib.Geometry.Poncelet
open Purelib.NumberTheory.SquareClass.Rational

public section

/-! ## Explicit quadratic field `ℚ(√2)` for quadratic-extension flags -/

set_option genInjectivity false in
/-- Exact scalar `re + im · √2` in the explicit quadratic field `ℚ(√2)`. -/
structure QuadSqrt2 where
  /-- Rational part. -/
  re : Rational
  /-- Coefficient of `√2`. -/
  im : Rational

constructive_injectivity QuadSqrt2

/-- Decidable equality on `QuadSqrt2`. -/
instance instDecidableEqQuadSqrt2 : DecidableEq QuadSqrt2 := fun x y =>
  if hr : x.re = y.re then
    if hi : x.im = y.im then
      isTrue (by cases x; cases y; cases hr; cases hi; rfl)
    else
      isFalse fun h => hi (congrArg QuadSqrt2.im h)
  else
    isFalse fun h => hr (congrArg QuadSqrt2.re h)

/-- Extensionality for `QuadSqrt2`. -/
theorem QuadSqrt2.ext {x y : QuadSqrt2} (hr : x.re = y.re) (hi : x.im = y.im) : x = y := by
  cases x; cases y; cases hr; cases hi; rfl

/-- Zero in `ℚ(√2)`. -/
instance : Zero QuadSqrt2 := ⟨⟨0, 0⟩⟩
/-- Unit in `ℚ(√2)`. -/
instance : One QuadSqrt2 := ⟨⟨1, 0⟩⟩
/-- Addition in `ℚ(√2)`. -/
instance : Add QuadSqrt2 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
/-- Negation in `ℚ(√2)`. -/
instance : Neg QuadSqrt2 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
/-- Subtraction in `ℚ(√2)`. -/
instance : Sub QuadSqrt2 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
/-- Multiplication in `ℚ(√2)` via `(a + b√2)(c + d√2) = (ac + 2bd) + (ad + bc)√2`. -/
instance : Mul QuadSqrt2 :=
  ⟨fun x y => ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
/-- Natural cast into `ℚ(√2)`. -/
instance : NatCast QuadSqrt2 := ⟨fun n => ⟨(n : Rational), 0⟩⟩
/-- Integer cast into `ℚ(√2)`. -/
instance : IntCast QuadSqrt2 := ⟨fun z => ⟨(z : Rational), 0⟩⟩
/-- `OfNat` instance on `ℚ(√2)`. -/
instance (n : Nat) : OfNat QuadSqrt2 n := ⟨⟨(n : Rational), 0⟩⟩
/-- Structural natural power on `ℚ(√2)`. -/
@[expose] def QuadSqrt2.pow (x : QuadSqrt2) : Nat → QuadSqrt2
  | 0 => 1
  | n + 1 => QuadSqrt2.pow x n * x
/-- Power instance on `ℚ(√2)`. -/
instance : Pow QuadSqrt2 Nat := ⟨QuadSqrt2.pow⟩

/-- Galois norm `N(a + b√2) = a² - 2 b² ∈ ℚ`. -/
@[expose] def QuadSqrt2.norm (x : QuadSqrt2) : Rational :=
  x.re ^ 2 - 2 * x.im ^ 2

/-- Every nonzero element of `ℚ(√2)` has nonzero norm (by `Nonsquare.square_ne_two`). -/
theorem QuadSqrt2.norm_ne_zero {x : QuadSqrt2} (hx : x ≠ 0) : x.norm ≠ 0 := by
  intro hN
  unfold QuadSqrt2.norm at hN
  by_cases hi : x.im = 0
  · have hr2 : x.re ^ 2 = 0 := by
      rw [hi] at hN
      calc x.re ^ 2 = x.re ^ 2 - 2 * 0 ^ 2 := by ring1
        _ = 0 := hN
    have hr : x.re = 0 := by
      by_cases h0 : x.re = 0
      · exact h0
      · exact False.elim (ExplicitField.square_nonzero_of_nonzero h0 hr2)
    exact hx (QuadSqrt2.ext hr hi)
  · apply Nonsquare.square_ne_two (x.re / x.im)
    have hMul : (x.re / x.im) ^ 2 * x.im ^ 2 = 2 * x.im ^ 2 := by
      have hCancel := ExplicitField.div_mul_cancel x.re hi
      calc (x.re / x.im) ^ 2 * x.im ^ 2 = (x.re / x.im * x.im) ^ 2 := by ring1
        _ = x.re ^ 2 := by rw [hCancel]
        _ = (x.re ^ 2 - 2 * x.im ^ 2) + 2 * x.im ^ 2 := by ring1
        _ = 0 + 2 * x.im ^ 2 := by rw [hN]
        _ = 2 * x.im ^ 2 := by ring1
    exact ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.square_nonzero_of_nonzero hi) hMul

/-- Total inverse in `ℚ(√2)`: `(a + b√2)⁻¹ = (a - b√2) / (a² - 2 b²)`. -/
@[expose] def QuadSqrt2.inv (x : QuadSqrt2) : QuadSqrt2 :=
  let n := x.norm
  ⟨x.re / n, -x.im / n⟩

/-- Inversion instance on `ℚ(√2)`. -/
instance : Inv QuadSqrt2 := ⟨QuadSqrt2.inv⟩
/-- Division instance on `ℚ(√2)`. -/
instance : Div QuadSqrt2 := ⟨fun x y => x * y⁻¹⟩

/-- Commutative ring instance on `ℚ(√2)`. -/
instance instCommRingQuadSqrt2 : CommRing QuadSqrt2 where
  add := (· + ·)
  add_assoc a b c := QuadSqrt2.ext (by change (a.re + b.re) + c.re = a.re + (b.re + c.re); ring1)
    (by change (a.im + b.im) + c.im = a.im + (b.im + c.im); ring1)
  zero := 0
  zero_add a := QuadSqrt2.ext (by change 0 + a.re = a.re; ring1) (by change 0 + a.im = a.im; ring1)
  add_zero a := QuadSqrt2.ext (by change a.re + 0 = a.re; ring1) (by change a.im + 0 = a.im; ring1)
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := QuadSqrt2.ext (by change a.re - b.re = a.re + -b.re; ring1)
    (by change a.im - b.im = a.im + -b.im; ring1)
  zsmul := zsmulRec
  neg_add_cancel a := QuadSqrt2.ext (by change -a.re + a.re = 0; ring1)
    (by change -a.im + a.im = 0; ring1)
  add_comm a b := QuadSqrt2.ext (by change a.re + b.re = b.re + a.re; ring1)
    (by change a.im + b.im = b.im + a.im; ring1)
  mul := (· * ·)
  left_distrib a b c := QuadSqrt2.ext
    (by change a.re * (b.re + c.re) + 2 * a.im * (b.im + c.im) =
          (a.re * b.re + 2 * a.im * b.im) + (a.re * c.re + 2 * a.im * c.im); ring1)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring1)
  right_distrib a b c := QuadSqrt2.ext
    (by change (a.re + b.re) * c.re + 2 * (a.im + b.im) * c.im =
          (a.re * c.re + 2 * a.im * c.im) + (b.re * c.re + 2 * b.im * c.im); ring1)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
          (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring1)
  zero_mul a := QuadSqrt2.ext (by change 0 * a.re + 2 * 0 * a.im = 0; ring1)
    (by change 0 * a.im + 0 * a.re = 0; ring1)
  mul_zero a := QuadSqrt2.ext (by change a.re * 0 + 2 * a.im * 0 = 0; ring1)
    (by change a.re * 0 + a.im * 0 = 0; ring1)
  mul_assoc a b c := QuadSqrt2.ext
    (by change (a.re * b.re + 2 * a.im * b.im) * c.re + 2 * (a.re * b.im + a.im * b.re) * c.im =
          a.re * (b.re * c.re + 2 * b.im * c.im) + 2 * a.im * (b.re * c.im + b.im * c.re); ring1)
    (by change (a.re * b.re + 2 * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + 2 * b.im * c.im); ring1)
  one := 1
  one_mul a := QuadSqrt2.ext (by change 1 * a.re + 2 * 0 * a.im = a.re; ring1)
    (by change 1 * a.im + 0 * a.re = a.im; ring1)
  mul_one a := QuadSqrt2.ext (by change a.re * 1 + 2 * a.im * 0 = a.re; ring1)
    (by change a.re * 0 + a.im * 1 = a.im; ring1)
  natCast n := ⟨(n : Rational), 0⟩
  natCast_zero := QuadSqrt2.ext AddMonoidWithOne.natCast_zero rfl
  natCast_succ n := QuadSqrt2.ext (AddMonoidWithOne.natCast_succ n)
    (by change (0 : Rational) = 0 + 0; ring1)
  intCast z := ⟨(z : Rational), 0⟩
  intCast_ofNat n := QuadSqrt2.ext (AddGroupWithOne.intCast_ofNat n) rfl
  intCast_negSucc n := QuadSqrt2.ext (AddGroupWithOne.intCast_negSucc n)
    (by change (0 : Rational) = -(0 : Rational); ring1)
  npow n x := QuadSqrt2.pow x n
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_comm a b := QuadSqrt2.ext
    (by change a.re * b.re + 2 * a.im * b.im = b.re * a.re + 2 * b.im * a.im; ring1)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring1)

/-- Multiplicativity of the Galois norm on `ℚ(√2)`. -/
theorem QuadSqrt2.norm_mul (x y : QuadSqrt2) : (x * y).norm = x.norm * y.norm := by
  change (x.re * y.re + 2 * x.im * y.im) ^ 2 - 2 * (x.re * y.im + x.im * y.re) ^ 2 =
    (x.re ^ 2 - 2 * x.im ^ 2) * (y.re ^ 2 - 2 * y.im ^ 2)
  ring1

/-- `ExplicitField` instance on `ℚ(√2)`. -/
instance instExplicitFieldQuadSqrt2 : ExplicitField QuadSqrt2 where
  div_eq_mul_inv _ _ := rfl
  mul_inv_cancel x hx := by
    have hN : x.norm ≠ 0 := QuadSqrt2.norm_ne_zero hx
    apply QuadSqrt2.ext
    · change x.re * (x.re / x.norm) + 2 * x.im * (-x.im / x.norm) = 1
      apply ExplicitField.eq_of_mul_eq_mul_right hN
      calc (x.re * (x.re / x.norm) + 2 * x.im * (-x.im / x.norm)) * x.norm
          = x.re * (x.re / x.norm * x.norm) + 2 * x.im * (-x.im / x.norm * x.norm) := by ring1
        _ = x.re * x.re + 2 * x.im * -x.im := by
              rw [ExplicitField.div_mul_cancel _ hN, ExplicitField.div_mul_cancel _ hN]
        _ = 1 * x.norm := by unfold QuadSqrt2.norm; ring1
    · change x.re * (-x.im / x.norm) + x.im * (x.re / x.norm) = 0
      rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
  mul_ne_zero {x y} hx hy hZ := by
    have hNZ : (x * y).norm = 0 := by
      rw [hZ]; unfold QuadSqrt2.norm; change (0 : Rational) ^ 2 - 2 * 0 ^ 2 = 0; ring1
    rw [QuadSqrt2.norm_mul] at hNZ
    exact ExplicitField.mul_ne_zero (QuadSqrt2.norm_ne_zero hx) (QuadSqrt2.norm_ne_zero hy) hNZ
  inv_ne_zero {x} hx hInv := by
    have hN := QuadSqrt2.norm_ne_zero hx
    have hRe : x.re / x.norm = 0 := congrArg QuadSqrt2.re hInv
    have hIm : -x.im / x.norm = 0 := congrArg QuadSqrt2.im hInv
    have hr : x.re = 0 := by
      calc x.re = x.re / x.norm * x.norm := (ExplicitField.div_mul_cancel _ hN).symm
        _ = 0 * x.norm := by rw [hRe]
        _ = 0 := by ring1
    have hi : x.im = 0 := by
      have hNeg : -x.im = 0 := by
        calc -x.im = -x.im / x.norm * x.norm := (ExplicitField.div_mul_cancel _ hN).symm
          _ = 0 * x.norm := by rw [hIm]
          _ = 0 := by ring1
      calc x.im = -(-x.im) := by ring1
        _ = -0 := by rw [hNeg]
        _ = 0 := by ring1
    exact hx (QuadSqrt2.ext hr hi)
  inv_neg x := by
    have hN : (-x).norm = x.norm := by
      change (-x.re) ^ 2 - 2 * (-x.im) ^ 2 = x.re ^ 2 - 2 * x.im ^ 2; ring1
    apply QuadSqrt2.ext
    · change -x.re / (-x).norm = -(x.re / x.norm)
      rw [hN, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1
    · change -(-x.im) / (-x).norm = -(-x.im / x.norm)
      rw [hN, ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]; ring1

/-- Canonical field embedding `ℚ ↪ ℚ(√2)`. -/
@[expose] def quadSqrt2Embed : Embedding Rational QuadSqrt2 where
  toFun q := ⟨q, 0⟩
  injective _ _ h := congrArg QuadSqrt2.re h
  map_zero := rfl
  map_one := rfl
  map_add a b := QuadSqrt2.ext rfl (by change (0 : Rational) = 0 + 0; ring1)
  map_neg a := QuadSqrt2.ext rfl (by change (0 : Rational) = -(0 : Rational); ring1)
  map_mul a b := QuadSqrt2.ext
    (by change a * b = a * b + 2 * 0 * 0; ring1)
    (by change (0 : Rational) = a * 0 + 0 * b; ring1)
  map_inv a := by
    apply QuadSqrt2.ext
    · change a⁻¹ = a / (a ^ 2 - 2 * 0 ^ 2)
      by_cases ha : a = 0
      · subst ha
        have h0 : ((0 : Rational) ^ 2 - 2 * 0 ^ 2) = 0 := by ring1
        rw [h0, ExplicitField.div_eq_mul_inv, zero_mul]
        decide +kernel
      · apply ExplicitField.eq_of_mul_eq_mul_right ha
        have ha2 : a ^ 2 - 2 * (0 : Rational) ^ 2 ≠ 0 := by
          rw [show a ^ 2 - 2 * (0 : Rational) ^ 2 = a ^ 2 by ring1]
          exact ExplicitField.square_nonzero_of_nonzero ha
        have hEq : a / (a ^ 2 - 2 * (0 : Rational) ^ 2) * a = 1 := by
          apply ExplicitField.eq_of_mul_eq_mul_right ha2
          calc a / (a ^ 2 - 2 * (0 : Rational) ^ 2) * a * (a ^ 2 - 2 * 0 ^ 2)
              = a / (a ^ 2 - 2 * (0 : Rational) ^ 2) * (a ^ 2 - 2 * 0 ^ 2) * a := by ring1
            _ = a * a := by rw [ExplicitField.div_mul_cancel _ ha2]
            _ = 1 * (a ^ 2 - 2 * 0 ^ 2) := by ring1
        rw [hEq, mul_comm, ExplicitField.mul_inv_cancel a ha]
    · change (0 : Rational) = -(0 : Rational) / (a ^ 2 - 2 * 0 ^ 2)
      rw [ExplicitField.div_eq_mul_inv]; ring1

/-- The explicit element `√2 ∈ ℚ(√2)`. -/
@[expose] def sqrt2 : QuadSqrt2 := ⟨0, 1⟩

/-- `(√2)² = 2` in `ℚ(√2)`. -/
theorem sqrt2_sq : sqrt2 ^ 2 = quadSqrt2Embed.toFun 2 := by decide +kernel

/-- `(2 : Rational) ≠ 0`. -/
theorem twoNeQ : (2 : Rational) ≠ 0 := by decide +kernel

/-- `(2 : QuadSqrt2) ≠ 0`. -/
theorem twoNeQuadSqrt2 : (2 : QuadSqrt2) ≠ 0 := by decide +kernel

/-! ## Example 1: Exact rational `n = 3` Euler bicentric triangles -/

/-- Outer circle `x² + y² = 25` (`R = 5`). -/
@[expose] def euler3Outer : SmoothConic Rational := outerCircle 25 (by decide +kernel)

/-- Inner circle `(x - 3)² + y² = 64/25` (`r = 8/5`, `d = 3`, satisfying `R² - d² = 2 R r`). -/
@[expose] def euler3Inner : SmoothConic Rational := innerCircle (64 / 25) (by decide +kernel) 3

/-- The Euler `(5, 8/5, 3)` circle pencil is smooth. -/
theorem euler3Smooth : PencilSmooth euler3Outer euler3Inner := by
  unfold PencilSmooth; decide +kernel

/-- First rational starting point `P₁ = [5 : 0 : 1]` on `x² + y² = 25`. -/
@[expose] def euler3P1 : P2Point Rational := ⟨⟨5, 0, 1⟩, by decide +kernel⟩

/-- Second rational starting point `P₂ = [7/5 : 24/5 : 1]` on `x² + y² = 25`. -/
@[expose] def euler3P2 : P2Point Rational := ⟨⟨7 / 5, 24 / 5, 1⟩, by decide +kernel⟩

/-- Third rational starting point `P₃ = [7/5 : -24/5 : 1]` on `x² + y² = 25`. -/
@[expose] def euler3P3 : P2Point Rational := ⟨⟨7 / 5, -24 / 5, 1⟩, by decide +kernel⟩

/-- Starting flag 1 at `(5, 0)` with tangent-discriminant root `s = 48/25`. -/
@[expose] def euler3Flag1 : PonceletFlag euler3Outer euler3Inner :=
  PonceletFlag.ofPointAndSqrt euler3P1 (by unfold SmoothConic.contains; decide +kernel)
    (48 / 25) (by decide +kernel)

/-- Opposite-orientation starting flag at `(5, 0)` with root `s = -48/25`. -/
@[expose] def euler3Flag1Rev : PonceletFlag euler3Outer euler3Inner :=
  PonceletFlag.ofPointAndSqrt euler3P1 (by unfold SmoothConic.contains; decide +kernel)
    (-(48 / 25)) (by decide +kernel)

/-- Starting flag 2 at `(7/5, 24/5)` with root `s = 192/25`. -/
@[expose] def euler3Flag2 : PonceletFlag euler3Outer euler3Inner :=
  PonceletFlag.ofPointAndSqrt euler3P2 (by unfold SmoothConic.contains; decide +kernel)
    (192 / 25) (by decide +kernel)

/-- Starting flag 3 at `(7/5, -24/5)` with root `s = 192/25`. -/
@[expose] def euler3Flag3 : PonceletFlag euler3Outer euler3Inner :=
  PonceletFlag.ofPointAndSqrt euler3P3 (by unfold SmoothConic.contains; decide +kernel)
    (192 / 25) (by decide +kernel)

/-- Helper: a nonzero division polynomial implies boolean non-closure `(q.iterateStep k).beq q = false`. -/
private theorem beq_iterateStep_false_of_divPoly_ne_zero {K : Type*} [ExplicitField K] [DecidableEq K]
    (hTwo : (2 : K) ≠ 0) {C D : SmoothConic K} (hSm : PencilSmooth C D)
    (q : PonceletFlag C D) (k : Nat) (hNe : ponceletDivPoly C D hSm k ≠ 0) :
    (q.iterateStep hTwo k).beq q = false := by
  cases h : (q.iterateStep hTwo k).beq q
  · rfl
  · exact False.elim (hNe ((poncelet_closure_iff_divPoly hTwo hSm q k).mp
      ((PonceletFlag.beq_eq_true_iff _ _).mp h)))

/-- All four starting flags close in exactly 3 steps and do not close at steps 1 or 2. -/
theorem euler3_direct_closure :
    (euler3Flag1.iterateStep twoNeQ 3).beq euler3Flag1 = true ∧
    (euler3Flag1.iterateStep twoNeQ 1).beq euler3Flag1 = false ∧
    (euler3Flag1.iterateStep twoNeQ 2).beq euler3Flag1 = false ∧
    (euler3Flag1Rev.iterateStep twoNeQ 3).beq euler3Flag1Rev = true ∧
    (euler3Flag2.iterateStep twoNeQ 3).beq euler3Flag2 = true ∧
    (euler3Flag3.iterateStep twoNeQ 3).beq euler3Flag3 = true := by
  have hPor : ∀ q : PonceletFlag euler3Outer euler3Inner,
      (q.iterateStep twoNeQ 3).beq q = true := fun q =>
    (PonceletFlag.beq_eq_true_iff _ _).mpr
      ((euler_bicentric_porism twoNeQ euler3Smooth q).mpr (by decide +kernel))
  exact ⟨hPor _,
    beq_iterateStep_false_of_divPoly_ne_zero twoNeQ euler3Smooth euler3Flag1 1
      (ponceletDivPoly_one_ne_zero twoNeQ _ _ euler3Smooth),
    beq_iterateStep_false_of_divPoly_ne_zero twoNeQ euler3Smooth euler3Flag1 2
      (ponceletDivPoly_two_ne_zero twoNeQ _ _ euler3Smooth),
    hPor _, hPor _, hPor _⟩

/-- The three vertices of the Euler triangle starting at `(5, 0)` are projectively
`[5 : 0 : 1]`, `[7/5 : 24/5 : 1]`, and `[7/5 : -24/5 : 1]`. -/
theorem euler3_orbit_vertices :
    (euler3Flag1.iterateStep twoNeQ 1).point.beq euler3P2 = true ∧
    (euler3Flag1.iterateStep twoNeQ 2).point.beq euler3P3 = true ∧
    (euler3Flag1.iterateStep twoNeQ 3).point.beq euler3P1 = true := by
  have hP1 : euler3Flag1.point.Eq euler3P1 := (P2Point.beq_eq_true_iff _ _).mp (by decide +kernel)
  have h3 : (euler3Flag1.iterateStep twoNeQ 3).point.beq euler3P1 = true :=
    (P2Point.beq_eq_true_iff _ _).mpr
      (((euler_bicentric_porism twoNeQ euler3Smooth euler3Flag1).mpr
        (by decide +kernel)).1.trans hP1)
  exact ⟨by decide +kernel, by decide +kernel, h3⟩

/-- Every flag on `(euler3Outer, euler3Inner)` closes in 3 steps. -/
theorem euler3_universal_porism (q : PonceletFlag euler3Outer euler3Inner) :
    (q.iterateStep twoNeQ 3).Eq q :=
  (euler_bicentric_porism twoNeQ euler3Smooth q).mpr (by decide +kernel)

/-- Both the division polynomial and Cayley's determinant vanish at `n = 3` for `(5, 8/5, 3)`. -/
theorem euler3_criteria :
    ponceletDivPoly euler3Outer euler3Inner euler3Smooth 3 = 0 ∧
    ponceletCayleyDet euler3Outer euler3Inner 3 = 0 := by
  have hDiv : ponceletDivPoly euler3Outer euler3Inner euler3Smooth 3 = 0 :=
    (euler_bicentric_divPoly_iff euler3Smooth).mpr (by decide +kernel)
  exact ⟨hDiv, (ponceletDivPoly_eq_zero_iff_cayleyDet_eq_zero twoNeQ euler3Smooth
    (Nat.le_refl 3)).mp hDiv⟩

/-! ## Example 2: Fuss `n = 4` (irrational radius `12/√13`, rational & `ℚ(√2)` flags) and `n = 5, 6` -/

/-- Inner circle `(x - 1)² + y² = 144/13` with irrational inradius `r = 12/√13` but exact
rational conic matrix (`Q_R = 25`, `Q_r = 144/13`, `d = 1` satisfies Fuss's 1794 law). -/
@[expose] def fuss4Inner : SmoothConic Rational := innerCircle (144 / 13) (by decide +kernel) 1

/-- Smoothness of the Fuss `n = 4` circle pencil. -/
theorem fuss4Smooth : PencilSmooth euler3Outer fuss4Inner :=
  (bicentric_pencilSmooth_iff (25 : Rational) (144 / 13) 1 (by decide +kernel)
    (by decide +kernel)).mpr (by decide +kernel)

/-- Purely rational starting flag on `(euler3Outer, fuss4Inner)` at `P = [5 : 0 : 1]`
(tangent-discriminant root `s = 96/13 ∈ ℚ` despite irrational inradius!). -/
@[expose] def fuss4FlagRat : PonceletFlag euler3Outer fuss4Inner :=
  PonceletFlag.ofPointAndSqrt euler3P1 (by unfold SmoothConic.contains; decide +kernel)
    (96 / 13) (by decide +kernel)

/-- The rational starting flag closes in exactly 4 steps and does not close at steps 1, 2, or 3. -/
theorem fuss4_rat_direct_closure :
    (fuss4FlagRat.iterateStep twoNeQ 4).beq fuss4FlagRat = true ∧
    (fuss4FlagRat.iterateStep twoNeQ 1).beq fuss4FlagRat = false ∧
    (fuss4FlagRat.iterateStep twoNeQ 2).beq fuss4FlagRat = false ∧
    (fuss4FlagRat.iterateStep twoNeQ 3).beq fuss4FlagRat = false := by
  have h4 : (fuss4FlagRat.iterateStep twoNeQ 4).beq fuss4FlagRat = true :=
    (PonceletFlag.beq_eq_true_iff _ _).mpr
      ((fuss4_bicentric_porism twoNeQ fuss4Smooth (by decide +kernel) fuss4FlagRat).mpr
        (by decide +kernel))
  have hNo3 : (fuss4FlagRat.iterateStep twoNeQ 3).beq fuss4FlagRat = false := by
    cases h : (fuss4FlagRat.iterateStep twoNeQ 3).beq fuss4FlagRat
    · rfl
    · have hE := (euler_bicentric_porism twoNeQ fuss4Smooth fuss4FlagRat).mp
        ((PonceletFlag.beq_eq_true_iff _ _).mp h)
      exact False.elim ((by decide +kernel : ((25 : Rational) - 1 ^ 2) ^ 2 ≠ 4 * 25 * (144 / 13)) hE)
  exact ⟨h4,
    beq_iterateStep_false_of_divPoly_ne_zero twoNeQ fuss4Smooth fuss4FlagRat 1
      (ponceletDivPoly_one_ne_zero twoNeQ _ _ fuss4Smooth),
    beq_iterateStep_false_of_divPoly_ne_zero twoNeQ fuss4Smooth fuss4FlagRat 2
      (ponceletDivPoly_two_ne_zero twoNeQ _ _ fuss4Smooth),
    hNo3⟩

/-- Rational outer point `P = [33/13 : 56/13 : 1]` on `x² + y² = 25` whose tangent lines to
`fuss4Inner` require the quadratic extension `ℚ(√2)` (`δ(P) = 2 · (96/13)²`). -/
@[expose] def fuss4PExt : P2Point QuadSqrt2 :=
  (⟨⟨33 / 13, 56 / 13, 1⟩, by decide +kernel⟩ : P2Point Rational).map quadSqrt2Embed

/-- Explicit quadratic-extension flag over `ℚ(√2)` starting at `[33/13 : 56/13 : 1]` with
`s = (96/13) √2`. -/
@[expose] def fuss4FlagSqrt2 :
    PonceletFlag (euler3Outer.map quadSqrt2Embed) (fuss4Inner.map quadSqrt2Embed) :=
  PonceletFlag.ofPointAndSqrt fuss4PExt (by unfold SmoothConic.contains; decide +kernel)
    ⟨0, 96 / 13⟩ (by decide +kernel)

/-- The `ℚ(√2)` quadratic-extension flag closes in exactly 4 steps (certified via
`poncelet_porism_from_point_and_sqrt`). -/
theorem fuss4_sqrt2_closure :
    (fuss4FlagSqrt2.iterateStep twoNeQuadSqrt2 4).beq fuss4FlagSqrt2 = true ∧
    (fuss4FlagSqrt2.iterateStep twoNeQuadSqrt2 4).Eq fuss4FlagSqrt2 := by
  have hEq : (fuss4FlagSqrt2.iterateStep twoNeQuadSqrt2 4).Eq fuss4FlagSqrt2 :=
    poncelet_porism_from_point_and_sqrt quadSqrt2Embed twoNeQ fuss4Smooth fuss4FlagRat 4
      ((fuss4_bicentric_porism twoNeQ fuss4Smooth (by decide +kernel) fuss4FlagRat).mpr
        (by decide +kernel))
      fuss4PExt (by unfold SmoothConic.contains; decide +kernel) ⟨0, 96 / 13⟩ (by decide +kernel)
  exact ⟨(PonceletFlag.beq_eq_true_iff _ _).mpr hEq, hEq⟩

/-- Fuss `n = 5` rational bicentric pentagon pair `(Q_R, Q_r, d) = (24, 25/24, 3)`. -/
@[expose] def fuss5Outer : SmoothConic Rational := outerCircle 24 (by decide +kernel)
/-- Inner circle for Fuss `n = 5`. -/
@[expose] def fuss5Inner : SmoothConic Rational := innerCircle (25 / 24) (by decide +kernel) 3
/-- Smoothness of the Fuss `n = 5` pencil. -/
theorem fuss5Smooth : PencilSmooth fuss5Outer fuss5Inner :=
  (bicentric_pencilSmooth_iff (24 : Rational) (25 / 24) 3 (by decide +kernel)
    (by decide +kernel)).mpr (by decide +kernel)

/-- Both `ponceletDivPoly` and `ponceletCayleyDet` certify exact minimal period 5 for
`(24, 25/24, 3)`. -/
theorem fuss5_criteria :
    ponceletDivPoly fuss5Outer fuss5Inner fuss5Smooth 5 = 0 ∧
    ponceletDivPoly fuss5Outer fuss5Inner fuss5Smooth 3 ≠ 0 ∧
    ponceletDivPoly fuss5Outer fuss5Inner fuss5Smooth 4 ≠ 0 ∧
    ponceletCayleyDet fuss5Outer fuss5Inner 5 = 0 := by
  have h5 : ponceletDivPoly fuss5Outer fuss5Inner fuss5Smooth 5 = 0 :=
    (fuss5_bicentric_divPoly_iff fuss5Smooth).mpr (by decide +kernel)
  have h3 : ponceletDivPoly fuss5Outer fuss5Inner fuss5Smooth 3 ≠ 0 := fun h =>
    (by decide +kernel : ((24 : Rational) - 3 ^ 2) ^ 2 ≠ 4 * 24 * (25 / 24))
      ((euler_bicentric_divPoly_iff fuss5Smooth).mp h)
  have h4 : ponceletDivPoly fuss5Outer fuss5Inner fuss5Smooth 4 ≠ 0 := fun h =>
    (by decide +kernel : ((24 : Rational) - 3 ^ 2) *
        (((24 : Rational) - 3 ^ 2) ^ 2 - 2 * (25 / 24) * (24 + 3 ^ 2)) ≠ 0)
      ((fuss4_bicentric_divPoly_iff twoNeQ fuss5Smooth).mp h)
  exact ⟨h5, h3, h4,
    (ponceletDivPoly_eq_zero_iff_cayleyDet_eq_zero twoNeQ fuss5Smooth (by decide)).mp h5⟩

/-- Fuss `n = 6` rational bicentric hexagon pair `(Q_R, Q_r, d) = (6, 25/12, 1)`. -/
@[expose] def fuss6Outer : SmoothConic Rational := outerCircle 6 (by decide +kernel)
/-- Inner circle for Fuss `n = 6`. -/
@[expose] def fuss6Inner : SmoothConic Rational := innerCircle (25 / 12) (by decide +kernel) 1
/-- Smoothness of the Fuss `n = 6` pencil. -/
theorem fuss6Smooth : PencilSmooth fuss6Outer fuss6Inner :=
  (bicentric_pencilSmooth_iff (6 : Rational) (25 / 12) 1 (by decide +kernel)
    (by decide +kernel)).mpr (by decide +kernel)

/-- Exact minimal period 6 certification for `(6, 25/12, 1)`. -/
theorem fuss6_criteria :
    ponceletDivPoly fuss6Outer fuss6Inner fuss6Smooth 6 = 0 ∧
    ponceletDivPoly fuss6Outer fuss6Inner fuss6Smooth 3 ≠ 0 ∧
    ponceletDivPoly fuss6Outer fuss6Inner fuss6Smooth 4 ≠ 0 ∧
    ponceletDivPoly fuss6Outer fuss6Inner fuss6Smooth 5 ≠ 0 ∧
    ponceletCayleyDet fuss6Outer fuss6Inner 6 = 0 := by
  have h6 : ponceletDivPoly fuss6Outer fuss6Inner fuss6Smooth 6 = 0 :=
    (fuss6_bicentric_divPoly_iff twoNeQ fuss6Smooth).mpr (Or.inr (Or.inr (by decide +kernel)))
  have h3 : ponceletDivPoly fuss6Outer fuss6Inner fuss6Smooth 3 ≠ 0 := fun h =>
    (by decide +kernel : ((6 : Rational) - 1 ^ 2) ^ 2 ≠ 4 * 6 * (25 / 12))
      ((euler_bicentric_divPoly_iff fuss6Smooth).mp h)
  have h4 : ponceletDivPoly fuss6Outer fuss6Inner fuss6Smooth 4 ≠ 0 := fun h =>
    (by decide +kernel : ((6 : Rational) - 1 ^ 2) *
        (((6 : Rational) - 1 ^ 2) ^ 2 - 2 * (25 / 12) * (6 + 1 ^ 2)) ≠ 0)
      ((fuss4_bicentric_divPoly_iff twoNeQ fuss6Smooth).mp h)
  have h5 : ponceletDivPoly fuss6Outer fuss6Inner fuss6Smooth 5 ≠ 0 := fun h =>
    (by decide +kernel : fuss5Poly (6 : Rational) (25 / 12) (1 ^ 2) ≠ 0)
      ((fuss5_bicentric_divPoly_iff fuss6Smooth).mp h)
  exact ⟨h6, h3, h4, h5,
    (ponceletDivPoly_eq_zero_iff_cayleyDet_eq_zero twoNeQ fuss6Smooth (by decide)).mp h6⟩

/-! ## Example 3: Confocal elliptic billiards (`n = 3, 4, 6` over `ℚ`/`ℚ(√2)`, `n = 5` over `𝔽₁₃`) -/

/-- Period-3 confocal ellipse pair `(a, b, λ) = (9, 45/8, 5)` (satisfying
`(a b - (a + b) λ)² = 4 a b (a - λ)(b - λ)` with rational major vertex `(3, 0)`). -/
@[expose] def billiard3Outer : SmoothConic Rational :=
  confocalOuter 9 (45 / 8) (by decide +kernel) (by decide +kernel)
/-- Caustic for the period-3 confocal billiard `(9, 45/8, 5)`. -/
@[expose] def billiard3Inner : SmoothConic Rational :=
  confocalInner 9 (45 / 8) 5 (by decide +kernel) (by decide +kernel)
/-- Smoothness of the period-3 confocal pencil. -/
theorem billiard3Smooth : PencilSmooth billiard3Outer billiard3Inner :=
  (confocal_pencilSmooth_iff (a := (9 : Rational)) (b := 45 / 8) (lam := 5)
    (ha := by decide +kernel) (hb := by decide +kernel)
    (hal := by decide +kernel) (hbl := by decide +kernel)).mpr (by decide +kernel)

/-- Explicit 3-periodic billiard flag over `ℚ(√2)` at rational major vertex `(3, 0)` on
`(9, 45/8, 5)` with exact tangent-discriminant root `s = (25/8) √2`. -/
@[expose] def billiard3Flag :
    PonceletFlag (billiard3Outer.map quadSqrt2Embed) (billiard3Inner.map quadSqrt2Embed) :=
  PonceletFlag.ofPointAndSqrt
    ((⟨⟨3, 0, 1⟩, by decide +kernel⟩ : P2Point Rational).map quadSqrt2Embed)
    (by unfold SmoothConic.contains; decide +kernel)
    ⟨0, 25 / 8⟩ (by decide +kernel)

/-- The period-3 confocal billiard closes in exactly 3 bounces and satisfies both
`ponceletDivPoly = 0` and `ponceletCayleyDet = 0` over `ℚ`. -/
theorem billiard3_closure :
    (billiard3Flag.iterateStep twoNeQuadSqrt2 3).beq billiard3Flag = true ∧
    (billiard3Flag.iterateStep twoNeQuadSqrt2 1).beq billiard3Flag = false ∧
    (billiard3Flag.iterateStep twoNeQuadSqrt2 2).beq billiard3Flag = false ∧
    ponceletDivPoly billiard3Outer billiard3Inner billiard3Smooth 3 = 0 ∧
    ponceletCayleyDet billiard3Outer billiard3Inner 3 = 0 := by
  have hDiv : ponceletDivPoly billiard3Outer billiard3Inner billiard3Smooth 3 = 0 :=
    (confocal_billiard_three_iff billiard3Smooth).mpr (by decide +kernel)
  have hSmExt : PencilSmooth (billiard3Outer.map quadSqrt2Embed) (billiard3Inner.map quadSqrt2Embed) :=
    pencilSmooth_map quadSqrt2Embed billiard3Smooth
  have hDivExt : ponceletDivPoly (billiard3Outer.map quadSqrt2Embed)
      (billiard3Inner.map quadSqrt2Embed) hSmExt 3 = 0 := by
    rw [ponceletDivPoly_map quadSqrt2Embed billiard3Smooth 3, hDiv]; rfl
  have h3 : (billiard3Flag.iterateStep twoNeQuadSqrt2 3).beq billiard3Flag = true :=
    (PonceletFlag.beq_eq_true_iff _ _).mpr
      ((poncelet_closure_iff_divPoly twoNeQuadSqrt2 hSmExt billiard3Flag 3).mpr hDivExt)
  exact ⟨h3,
    beq_iterateStep_false_of_divPoly_ne_zero twoNeQuadSqrt2 hSmExt billiard3Flag 1
      (ponceletDivPoly_one_ne_zero twoNeQuadSqrt2 _ _ hSmExt),
    beq_iterateStep_false_of_divPoly_ne_zero twoNeQuadSqrt2 hSmExt billiard3Flag 2
      (ponceletDivPoly_two_ne_zero twoNeQuadSqrt2 _ _ hSmExt),
    hDiv,
    (ponceletDivPoly_eq_zero_iff_cayleyDet_eq_zero twoNeQ billiard3Smooth (Nat.le_refl 3)).mp hDiv⟩

/-- Period-4 confocal ellipse pair `(a, b, λ) = (4, 1, 4/5)` (`λ (a + b) = a b`). -/
@[expose] def billiard4Outer : SmoothConic Rational :=
  confocalOuter 4 1 (by decide +kernel) (by decide +kernel)
/-- Caustic for the period-4 rational billiard. -/
@[expose] def billiard4Inner : SmoothConic Rational :=
  confocalInner 4 1 (4 / 5) (by decide +kernel) (by decide +kernel)
/-- Smoothness of the period-4 confocal pencil. -/
theorem billiard4Smooth : PencilSmooth billiard4Outer billiard4Inner :=
  (confocal_pencilSmooth_iff (a := (4 : Rational)) (b := 1) (lam := 4 / 5)
    (ha := by decide +kernel) (hb := by decide +kernel)
    (hal := by decide +kernel) (hbl := by decide +kernel)).mpr (by decide +kernel)

/-- Rational period-4 billiard trajectory starting at major vertex `(2, 0)`. -/
@[expose] def billiard4FlagX : PonceletFlag billiard4Outer billiard4Inner :=
  PonceletFlag.ofPointAndSqrt ⟨⟨2, 0, 1⟩, by decide +kernel⟩
    (by unfold SmoothConic.contains; decide +kernel) (32 / 125) (by decide +kernel)

/-- Rational period-4 billiard trajectory starting at minor vertex `(0, 1)`. -/
@[expose] def billiard4FlagY : PonceletFlag billiard4Outer billiard4Inner :=
  PonceletFlag.ofPointAndSqrt ⟨⟨0, 1, 1⟩, by decide +kernel⟩
    (by unfold SmoothConic.contains; decide +kernel) (128 / 125) (by decide +kernel)

/-- Both rational trajectories close in exactly 4 bounces, and the incoming/outgoing billiard rays
at the bounce point make exact equal rational spread with the ellipse normal. -/
theorem billiard4_closure_and_spread :
    (billiard4FlagX.iterateStep twoNeQ 4).beq billiard4FlagX = true ∧
    (billiard4FlagX.iterateStep twoNeQ 2).beq billiard4FlagX = false ∧
    (billiard4FlagY.iterateStep twoNeQ 4).beq billiard4FlagY = true ∧
    lineNormalSpread billiard4FlagX.line.coords.t billiard4FlagX.line.coords.r
        (confocalNormal (4 : Rational) 1 2 0).1 (confocalNormal (4 : Rational) 1 2 0).2 =
      lineNormalSpread (billiard4FlagX.sigma2 twoNeQ).line.coords.t
        (billiard4FlagX.sigma2 twoNeQ).line.coords.r
        (confocalNormal (4 : Rational) 1 2 0).1 (confocalNormal (4 : Rational) 1 2 0).2 := by
  have hDiv4 : ponceletDivPoly billiard4Outer billiard4Inner billiard4Smooth 4 = 0 :=
    (confocal_billiard_four_iff twoNeQ billiard4Smooth).mpr (by decide +kernel)
  have hX4 : (billiard4FlagX.iterateStep twoNeQ 4).beq billiard4FlagX = true :=
    (PonceletFlag.beq_eq_true_iff _ _).mpr
      ((poncelet_closure_iff_divPoly twoNeQ billiard4Smooth billiard4FlagX 4).mpr hDiv4)
  have hY4 : (billiard4FlagY.iterateStep twoNeQ 4).beq billiard4FlagY = true :=
    (PonceletFlag.beq_eq_true_iff _ _).mpr
      ((poncelet_closure_iff_divPoly twoNeQ billiard4Smooth billiard4FlagY 4).mpr hDiv4)
  have hSpr := confocal_reflection_spread_eq twoNeQ (a := (4 : Rational)) (b := 1)
    (lam := 4 / 5) (ha := by decide +kernel) (hb := by decide +kernel)
    (hal := by decide +kernel) (hbl := by decide +kernel) billiard4FlagX (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hx : billiard4FlagX.point.coords.t / billiard4FlagX.point.coords.s = 2 := by decide +kernel
  have hy : billiard4FlagX.point.coords.r / billiard4FlagX.point.coords.s = 0 := by decide +kernel
  rw [hx, hy] at hSpr
  exact ⟨hX4,
    beq_iterateStep_false_of_divPoly_ne_zero twoNeQ billiard4Smooth billiard4FlagX 2
      (ponceletDivPoly_two_ne_zero twoNeQ _ _ billiard4Smooth),
    hY4, hSpr⟩

/-- Period-6 confocal ellipse pair `(a, b, λ) = (4, 1, 4/9)` (purely rational closure certificate
plus explicit 6-periodic trajectory over `ℚ(√2)` starting at `(0, 1)`). -/
@[expose] def billiard6Outer : SmoothConic Rational :=
  confocalOuter 4 1 (by decide +kernel) (by decide +kernel)
/-- Caustic for the period-6 confocal billiard. -/
@[expose] def billiard6Inner : SmoothConic Rational :=
  confocalInner 4 1 (4 / 9) (by decide +kernel) (by decide +kernel)
/-- Smoothness of the period-6 confocal pencil. -/
theorem billiard6Smooth : PencilSmooth billiard6Outer billiard6Inner :=
  (confocal_pencilSmooth_iff (a := (4 : Rational)) (b := 1) (lam := 4 / 9)
    (ha := by decide +kernel) (hb := by decide +kernel)
    (hal := by decide +kernel) (hbl := by decide +kernel)).mpr (by decide +kernel)

/-- Exact minimal period 6 certification over `ℚ`. -/
theorem billiard6_criteria :
    ponceletDivPoly billiard6Outer billiard6Inner billiard6Smooth 6 = 0 ∧
    ponceletDivPoly billiard6Outer billiard6Inner billiard6Smooth 3 ≠ 0 ∧
    ponceletDivPoly billiard6Outer billiard6Inner billiard6Smooth 4 ≠ 0 ∧
    ponceletDivPoly billiard6Outer billiard6Inner billiard6Smooth 5 ≠ 0 ∧
    ponceletCayleyDet billiard6Outer billiard6Inner 6 = 0 := by
  have h6 : ponceletDivPoly billiard6Outer billiard6Inner billiard6Smooth 6 = 0 := by
    decide +kernel
  have h3 : ponceletDivPoly billiard6Outer billiard6Inner billiard6Smooth 3 ≠ 0 := fun h =>
    (by decide +kernel : ((4 : Rational) * 1 - (4 + 1) * (4 / 9)) ^ 2 ≠
        4 * 4 * 1 * (4 - 4 / 9) * (1 - 4 / 9))
      ((confocal_billiard_three_iff billiard6Smooth).mp h)
  have h4 : ponceletDivPoly billiard6Outer billiard6Inner billiard6Smooth 4 ≠ 0 := fun h =>
    (by decide +kernel : ((4 : Rational) * 1 - (4 + 1) * (4 / 9)) *
        ((4 : Rational) * 1 - (4 - 1) * (4 / 9)) *
        ((4 : Rational) * 1 + (4 - 1) * (4 / 9)) ≠ 0)
      ((confocal_billiard_four_iff twoNeQ billiard6Smooth).mp h)
  have h5 : ponceletDivPoly billiard6Outer billiard6Inner billiard6Smooth 5 ≠ 0 := by
    decide +kernel
  exact ⟨h6, h3, h4, h5,
    (ponceletDivPoly_eq_zero_iff_cayleyDet_eq_zero twoNeQ billiard6Smooth (by decide)).mp h6⟩

/-- Explicit 6-periodic billiard flag over `ℚ(√2)` starting at minor vertex `(0, 1)`
(`s = (1280/729) √2`). -/
@[expose] def billiard6FlagSqrt2 :
    PonceletFlag (billiard6Outer.map quadSqrt2Embed) (billiard6Inner.map quadSqrt2Embed) :=
  PonceletFlag.ofPointAndSqrt
    ((⟨⟨0, 1, 1⟩, by decide +kernel⟩ : P2Point Rational).map quadSqrt2Embed)
    (by unfold SmoothConic.contains; decide +kernel) ⟨0, 1280 / 729⟩ (by decide +kernel)

/-- The `ℚ(√2)` billiard trajectory closes in exactly 6 bounces and does not close at step 3. -/
theorem billiard6_sqrt2_closure :
    (billiard6FlagSqrt2.iterateStep twoNeQuadSqrt2 6).beq billiard6FlagSqrt2 = true ∧
    (billiard6FlagSqrt2.iterateStep twoNeQuadSqrt2 3).beq billiard6FlagSqrt2 = false := by
  have hSmExt : PencilSmooth (billiard6Outer.map quadSqrt2Embed) (billiard6Inner.map quadSqrt2Embed) :=
    pencilSmooth_map quadSqrt2Embed billiard6Smooth
  have hDivExt : ponceletDivPoly (billiard6Outer.map quadSqrt2Embed)
      (billiard6Inner.map quadSqrt2Embed) hSmExt 6 = 0 := by
    rw [ponceletDivPoly_map quadSqrt2Embed billiard6Smooth 6, billiard6_criteria.1]; rfl
  have h6 : (billiard6FlagSqrt2.iterateStep twoNeQuadSqrt2 6).beq billiard6FlagSqrt2 = true :=
    (PonceletFlag.beq_eq_true_iff _ _).mpr
      ((poncelet_closure_iff_divPoly twoNeQuadSqrt2 hSmExt billiard6FlagSqrt2 6).mpr hDivExt)
  have hNo3 : (billiard6FlagSqrt2.iterateStep twoNeQuadSqrt2 3).beq billiard6FlagSqrt2 = false := by
    cases h : (billiard6FlagSqrt2.iterateStep twoNeQuadSqrt2 3).beq billiard6FlagSqrt2
    · rfl
    · have hDiv3Ext := (poncelet_closure_iff_divPoly twoNeQuadSqrt2 hSmExt billiard6FlagSqrt2 3).mp
        ((PonceletFlag.beq_eq_true_iff _ _).mp h)
      rw [ponceletDivPoly_map quadSqrt2Embed billiard6Smooth 3] at hDiv3Ext
      exact False.elim (billiard6_criteria.2.1 ((quadSqrt2Embed.map_zero_iff _).mp hDiv3Ext))
  exact ⟨h6, hNo3⟩

/-! ## Example 4: Exact finite-field Cayley-determinant period certificates over `𝔽₅`, `𝔽₇`, `𝔽₁₁`, `𝔽₁₃` -/

/-- Period-4 confocal pair `(1, 2, 3)` over `𝔽₅`. -/
@[expose] def f5Outer : SmoothConic Five.Element :=
  confocalOuter 1 2 (by decide +kernel) (by decide +kernel)
/-- Inner conic for `𝔽₅` period-4 example. -/
@[expose] def f5Inner : SmoothConic Five.Element :=
  confocalInner 1 2 3 (by decide +kernel) (by decide +kernel)

/-- Period-3 confocal pair `(1, 3, 4)` over `𝔽₇`. -/
@[expose] def f7Outer : SmoothConic Seven.Element :=
  confocalOuter 1 3 (by decide +kernel) (by decide +kernel)
/-- Inner conic for `𝔽₇` period-3 example. -/
@[expose] def f7Inner : SmoothConic Seven.Element :=
  confocalInner 1 3 4 (by decide +kernel) (by decide +kernel)

/-- Period-6 confocal pair `(1, 3, 2)` over `𝔽₁₁`. -/
@[expose] def f11Outer : SmoothConic Eleven.Element :=
  confocalOuter 1 3 (by decide +kernel) (by decide +kernel)
/-- Inner conic for `𝔽₁₁` period-6 example. -/
@[expose] def f11Inner : SmoothConic Eleven.Element :=
  confocalInner 1 3 2 (by decide +kernel) (by decide +kernel)

/-- Period-5 confocal billiard pair `(1, 3, 2)` over `𝔽₁₃` (note: confocal ellipses always have
full 2-torsion `ℤ/2 × ℤ/2`, so period-5 confocal billiards live over extensions or finite fields
such as `𝔽₁₃`). -/
@[expose] def f13Outer : SmoothConic Thirteen.Element :=
  confocalOuter 1 3 (by decide +kernel) (by decide +kernel)
/-- Inner conic for `𝔽₁₃` period-5 example. -/
@[expose] def f13Inner : SmoothConic Thirteen.Element :=
  confocalInner 1 3 2 (by decide +kernel) (by decide +kernel)

/-- Kernel-checked minimal periods across `𝔽₅` (`n = 4`), `𝔽₇` (`n = 3`), `𝔽₁₁` (`n = 6`),
and `𝔽₁₃` (`n = 5`), via `ponceletCayleyDet`. -/
theorem finite_field_periods :
    ponceletCayleyDet f5Outer f5Inner 4 = 0 ∧ ponceletCayleyDet f5Outer f5Inner 3 ≠ 0 ∧
    ponceletCayleyDet f7Outer f7Inner 3 = 0 ∧
    ponceletCayleyDet f11Outer f11Inner 6 = 0 ∧ ponceletCayleyDet f11Outer f11Inner 3 ≠ 0 ∧
    ponceletCayleyDet f13Outer f13Inner 5 = 0 ∧
      ponceletCayleyDet f13Outer f13Inner 3 ≠ 0 ∧
      ponceletCayleyDet f13Outer f13Inner 4 ≠ 0 := by
  decide +kernel

end

end Purelib.Examples.Geometry.Poncelet.WorkedExamples
