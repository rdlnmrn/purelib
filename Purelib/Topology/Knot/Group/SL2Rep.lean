module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.LinearAlgebra.Coordinates2.Matrix
public import Purelib.Topology.Knot.Invariants.Quandle
public import Purelib.Topology.Knot.Tangle.Rational
import Purelib.Algebra.Ring.Basic
import Purelib.Data.Int.Arithmetic
public import Purelib.Data.Int.Division
import Purelib.Data.Int.Order
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Algebraic `SL₂` representations, parabolic quandles, Riley polynomials, Ptolemy, and A-polynomials

Implements purely rational and algebraic `SL₂` representation theory for knot groups without
transcendental invariants or real/complex analysis:

- Exact modular residue rings `ModP p hPos` (`ℤ/pℤ`), the Eisenstein quadratic integer ring
  `EisensteinInt` (`ℤ[ω]`, `ω² + ω + 1 = 0`), and parametric `2 × 2` matrices `Mat2 R` over any
  commutative ring `R` (including `ℤ/pℤ`, `ℚ`, `ℚ(i)`, and `ℤ[ω]`).
- Constructive **parabolic `SL₂(ℤ/pℤ)` conjugation quandle** `parabolicSL2Quandle p hp hGe` of
  size `(p² - 1) / 2` for every odd modulus `p ≥ 3` via symplectic transvections on
  `(ℤ/pℤ)² \ {0} / {±1}`, with an exact matrix conjugation homomorphism and **full Markov
  invariance** `parabolicSL2Count_markov` via `Quandle.coloringCount_markov`.
- Exact integer **Riley polynomials** `rileyPoly p q : IntPoly` (and `rileyPolyFromCF` from
  Conway continued fractions) for all 2-bridge knots `K(p/q)`, with a universal zero-axiom
  palindromic matrix-symmetry proof `rileyPoly_spec` that every root `y` in any commutative ring
  `R` yields a certified parabolic `SL₂(R)` representation of `π₁(S³ \ K(p/q))` (non-abelian
  whenever `y ≠ 0`).
- Certified algebraic hyperbolic witnesses for the **figure-eight knot `4₁`**: exact Ptolemy /
  Thurston gluing equations `z₁ z₂ (1 - z₁)(1 - z₂) = 1` and Riley roots solved over `ℤ[ω]` and
  finite fields `𝔽₇`, `𝔽₁₃`, `𝔽₁₉`.
- Universal algebraic **A-polynomial** vanishing theorems `trefoil_sl2_aPoly_zero` and
  `figureEight_sl2_aPoly_zero` over any commutative ring `R`, verifying that the meridian and
  preferred-longitude eigenvalue pairs `(M, L)` of genuine `SL₂(R)` representations vanish on
  `A_{3₁}(M, L)` and `A_{4₁}(M, L)`.
-/

namespace Purelib.Topology.Knot.Group.SL2Rep

open Purelib.Algebra
open Purelib.Data
open Purelib.Data.Gaussian.Basic
open Purelib.Data.Int
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Invariants.Quandle
open Purelib.Topology.Knot.Tangle.Rational

public section

/-! ## Modular integer congruence helpers -/

private theorem int_mul_nat_nonneg (a b : Nat) : (0 : Int) ≤ (a : Int) * (b : Int) := by
  rw [← Int.natCast_mul]
  exact Int.le.intro (a * b) (by change (0 : Int) + Int.ofNat (a * b) = Int.ofNat (a * b); ring1)

private theorem nat_sub_cast {a b : Nat} (h : b ≤ a) :
    ((a - b : Nat) : Int) = (a : Int) - (b : Int) := by
  have hAdd : (a - b) + b = a := Nat.sub_add_cancel h
  have hC : (((a - b) + b : Nat) : Int) = (a : Int) := congrArg Int.ofNat hAdd
  rw [Int.natCast_add] at hC
  have hEq : ((a - b : Nat) : Int) = (((a - b : Nat) : Int) + (b : Int)) - (b : Int) := by ring1
  rw [hEq, hC]

private theorem int_emod_eq_iff_exists_mul {p : Nat} (hPos : 0 < p) (x y : Int) :
    x % (p : Int) = y % (p : Int) ↔ ∃ k : Int, x - y = (p : Int) * k := by
  have hx := Int.Division.ediv_add_remNat x hPos
  have hy := Int.Division.ediv_add_remNat y hPos
  have hrx : x % (p : Int) = (Int.Division.remNat x p : Int) := Int.Division.remNat_cast x hPos
  have hry : y % (p : Int) = (Int.Division.remNat y p : Int) := Int.Division.remNat_cast y hPos
  have hLtx := Int.Division.remNat_lt x hPos
  have hLty := Int.Division.remNat_lt y hPos
  constructor
  · intro hEq
    refine ⟨x / (p : Int) - y / (p : Int), ?_⟩
    have hRemEq : (Int.Division.remNat x p : Int) = (Int.Division.remNat y p : Int) := by
      rw [← hrx, ← hry, hEq]
    have hDiff : x - y = ((p : Int) * (x / (p : Int)) + (Int.Division.remNat x p : Int)) -
        ((p : Int) * (y / (p : Int)) + (Int.Division.remNat y p : Int)) := by
      rw [hx, hy]
    rw [hDiff, hRemEq]
    ring1
  · rintro ⟨k, hk⟩
    have hDiffRem : (Int.Division.remNat x p : Int) - (Int.Division.remNat y p : Int) =
        (p : Int) * (k + y / (p : Int) - x / (p : Int)) := by
      have h1 : (Int.Division.remNat x p : Int) = x - (p : Int) * (x / (p : Int)) := by
        have hSub := congrArg (· - (p : Int) * (x / (p : Int))) hx
        have hL : (p : Int) * (x / (p : Int)) + (Int.Division.remNat x p : Int) -
            (p : Int) * (x / (p : Int)) = (Int.Division.remNat x p : Int) := by ring1
        rw [← hL, hSub]
      have h2 : (Int.Division.remNat y p : Int) = y - (p : Int) * (y / (p : Int)) := by
        have hSub := congrArg (· - (p : Int) * (y / (p : Int))) hy
        have hL : (p : Int) * (y / (p : Int)) + (Int.Division.remNat y p : Int) -
            (p : Int) * (y / (p : Int)) = (Int.Division.remNat y p : Int) := by ring1
        rw [← hL, hSub]
      rw [h1, h2]
      have h3 : (x - (p : Int) * (x / (p : Int))) - (y - (p : Int) * (y / (p : Int))) =
          (x - y) + (p : Int) * (y / (p : Int) - x / (p : Int)) := by ring1
      rw [h3, hk]
      ring1
    let q := k + y / (p : Int) - x / (p : Int)
    have hqZero : q = 0 := by
      have hEqQ : (Int.Division.remNat x p : Int) - (Int.Division.remNat y p : Int) =
          (p : Int) * q := hDiffRem
      cases hq : q with
      | ofNat n =>
          rw [hq] at hEqQ
          cases n with
          | zero => rfl
          | succ m =>
              have h1 : (p : Int) * Int.ofNat (m + 1) = (p : Int) + (p : Int) * (m : Int) := by
                change (p : Int) * ((m : Int) + 1) = (p : Int) + (p : Int) * (m : Int)
                ring1
              have hNonneg : (0 : Int) ≤ (p : Int) * (m : Int) :=
                int_mul_nat_nonneg p m
              rw [h1] at hEqQ
              clear hx hy hrx hry hk hDiffRem hq
              omega0
      | negSucc m =>
          rw [hq] at hEqQ
          have h1 : (p : Int) * Int.negSucc m = -((p : Int) + (p : Int) * (m : Int)) := by
            change (p : Int) * -((m : Int) + 1) = -((p : Int) + (p : Int) * (m : Int))
            ring1
          have hNonneg : (0 : Int) ≤ (p : Int) * (m : Int) :=
            int_mul_nat_nonneg p m
          rw [h1] at hEqQ
          clear hx hy hrx hry hk hDiffRem hq
          omega0
    have hZero : (Int.Division.remNat x p : Int) - (Int.Division.remNat y p : Int) = 0 := by
      change (Int.Division.remNat x p : Int) - (Int.Division.remNat y p : Int) = (p : Int) * q at hDiffRem
      rw [hqZero] at hDiffRem
      have hm0 : (p : Int) * 0 = 0 := by ring1
      exact hDiffRem.trans hm0
    have hRemEq : (Int.Division.remNat x p : Int) = (Int.Division.remNat y p : Int) := by
      have h1 : (Int.Division.remNat x p : Int) =
          ((Int.Division.remNat x p : Int) - (Int.Division.remNat y p : Int)) +
          (Int.Division.remNat y p : Int) := by ring1
      rw [h1, hZero]; ring1
    rw [hrx, hry, hRemEq]

private theorem int_emod_add_congr {p : Nat} (hPos : 0 < p) {x₁ x₂ y₁ y₂ : Int}
    (hx : x₁ % (p : Int) = x₂ % (p : Int)) (hy : y₁ % (p : Int) = y₂ % (p : Int)) :
    (x₁ + y₁) % (p : Int) = (x₂ + y₂) % (p : Int) := by
  rcases (int_emod_eq_iff_exists_mul hPos x₁ x₂).mp hx with ⟨kx, hkx⟩
  rcases (int_emod_eq_iff_exists_mul hPos y₁ y₂).mp hy with ⟨ky, hky⟩
  refine (int_emod_eq_iff_exists_mul hPos _ _).mpr ⟨kx + ky, ?_⟩
  have h1 : (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) := by ring1
  rw [h1, hkx, hky]
  ring1

private theorem int_emod_sub_congr {p : Nat} (hPos : 0 < p) {x₁ x₂ y₁ y₂ : Int}
    (hx : x₁ % (p : Int) = x₂ % (p : Int)) (hy : y₁ % (p : Int) = y₂ % (p : Int)) :
    (x₁ - y₁) % (p : Int) = (x₂ - y₂) % (p : Int) := by
  rcases (int_emod_eq_iff_exists_mul hPos x₁ x₂).mp hx with ⟨kx, hkx⟩
  rcases (int_emod_eq_iff_exists_mul hPos y₁ y₂).mp hy with ⟨ky, hky⟩
  refine (int_emod_eq_iff_exists_mul hPos _ _).mpr ⟨kx - ky, ?_⟩
  have h1 : (x₁ - y₁) - (x₂ - y₂) = (x₁ - x₂) - (y₁ - y₂) := by ring1
  rw [h1, hkx, hky]
  ring1

private theorem int_emod_neg_congr {p : Nat} (hPos : 0 < p) {x₁ x₂ : Int}
    (hx : x₁ % (p : Int) = x₂ % (p : Int)) :
    (-x₁) % (p : Int) = (-x₂) % (p : Int) := by
  rcases (int_emod_eq_iff_exists_mul hPos x₁ x₂).mp hx with ⟨kx, hkx⟩
  refine (int_emod_eq_iff_exists_mul hPos _ _).mpr ⟨-kx, ?_⟩
  have h1 : (-x₁) - (-x₂) = -(x₁ - x₂) := by ring1
  rw [h1, hkx]
  ring1

private theorem int_emod_mul_congr {p : Nat} (hPos : 0 < p) {x₁ x₂ y₁ y₂ : Int}
    (hx : x₁ % (p : Int) = x₂ % (p : Int)) (hy : y₁ % (p : Int) = y₂ % (p : Int)) :
    (x₁ * y₁) % (p : Int) = (x₂ * y₂) % (p : Int) := by
  rcases (int_emod_eq_iff_exists_mul hPos x₁ x₂).mp hx with ⟨kx, hkx⟩
  rcases (int_emod_eq_iff_exists_mul hPos y₁ y₂).mp hy with ⟨ky, hky⟩
  refine (int_emod_eq_iff_exists_mul hPos _ _).mpr ⟨kx * y₁ + x₂ * ky, ?_⟩
  have h1 : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) := by ring1
  rw [h1, hkx, hky]
  ring1

private theorem int_emod_self_emod {p : Nat} (hPos : 0 < p) (x : Int) :
    (x % (p : Int)) % (p : Int) = x % (p : Int) := by
  refine (int_emod_eq_iff_exists_mul hPos _ _).mpr ⟨-(x / (p : Int)), ?_⟩
  have hx := Int.Division.ediv_add_remNat x hPos
  have hr : x % (p : Int) = (Int.Division.remNat x p : Int) := Int.Division.remNat_cast x hPos
  rw [hr]
  have h1 : (Int.Division.remNat x p : Int) = x - (p : Int) * (x / (p : Int)) := by
    have hSub := congrArg (· - (p : Int) * (x / (p : Int))) hx
    have hL : (p : Int) * (x / (p : Int)) + (Int.Division.remNat x p : Int) -
        (p : Int) * (x / (p : Int)) = (Int.Division.remNat x p : Int) := by ring1
    rw [← hL, hSub]
  rw [h1]
  ring1

private theorem int_emod_ofNat_lt {p n : Nat} (hLt : n < p) :
    (n : Int) % (p : Int) = (n : Int) := by
  change Int.ofNat (n % p) = Int.ofNat n
  exact congrArg Int.ofNat (Nat.mod_eq_of_lt hLt)

private theorem remNat_eq_iff_emod_eq {p : Nat} (hPos : 0 < p) (x y : Int) :
    Int.Division.remNat x p = Int.Division.remNat y p ↔ x % (p : Int) = y % (p : Int) := by
  rw [Int.Division.remNat_cast x hPos, Int.Division.remNat_cast y hPos]
  constructor
  · intro h; exact congrArg Int.ofNat h
  · intro h; exact Int.ofNat.inj h

/-! ## Exact modular residue ring `ModP p hPos` (`ℤ/pℤ`) -/

set_option genInjectivity false in
/-- Exact modular residue class in `ℤ/pℤ` for a positive modulus `p > 0`, represented by its
canonical natural remainder `val < p`. -/
structure ModP (p : Nat) (hPos : 0 < p) where
  /-- Canonical residue representative in `{0, ..., p - 1}`. -/
  val : Nat
  /-- Strict upper bound `val < p`. -/
  isLt : val < p

namespace ModP

/-- Extensionality for `ModP p hPos`. -/
theorem ext {p : Nat} {hPos : 0 < p} {x y : ModP p hPos} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Decidable equality on `ModP p hPos`. -/
instance {p : Nat} {hPos : 0 < p} : DecidableEq (ModP p hPos) :=
  fun x y =>
    match decEq x.val y.val with
    | isTrue h => isTrue (ext h)
    | isFalse h => isFalse (fun hEq => h (congrArg ModP.val hEq))

/-- Construct a residue class in `ModP p hPos` from a natural number. -/
@[expose] def ofNat {p : Nat} (hPos : 0 < p) (n : Nat) : ModP p hPos :=
  ⟨n % p, Nat.mod_lt n hPos⟩

/-- Construct a residue class in `ModP p hPos` from an integer via Euclidean remainder. -/
@[expose] def ofInt {p : Nat} (hPos : 0 < p) (x : Int) : ModP p hPos :=
  ⟨Int.Division.remNat x p, Int.Division.remNat_lt x hPos⟩

private theorem val_int_emod {p : Nat} {hPos : 0 < p} (x : ModP p hPos) :
    (x.val : Int) % (p : Int) = (x.val : Int) :=
  int_emod_ofNat_lt x.isLt

private theorem ofInt_val_int {p : Nat} (hPos : 0 < p) (x : Int) :
    ((ofInt hPos x).val : Int) = x % (p : Int) :=
  (Int.Division.remNat_cast x hPos).symm

private theorem ofInt_eq_of_emod {p : Nat} (hPos : 0 < p) {x y : Int}
    (h : x % (p : Int) = y % (p : Int)) :
    ofInt hPos x = ofInt hPos y :=
  ext ((remNat_eq_iff_emod_eq hPos x y).mpr h)

private theorem ofInt_val {p : Nat} {hPos : 0 < p} (x : ModP p hPos) :
    ofInt hPos (x.val : Int) = x := by
  apply ext
  have hCast : ((ofInt hPos (x.val : Int)).val : Int) = (x.val : Int) := by
    rw [ofInt_val_int, val_int_emod]
  exact Int.ofNat.inj hCast

/-- Zero residue `0 ∈ ℤ/pℤ`. -/
instance {p : Nat} {hPos : 0 < p} : Zero (ModP p hPos) :=
  ⟨⟨0, hPos⟩⟩

/-- Unit residue `1 mod p ∈ ℤ/pℤ`. -/
instance {p : Nat} {hPos : 0 < p} : One (ModP p hPos) :=
  ⟨ofNat hPos 1⟩

/-- Addition modulo `p`. -/
instance {p : Nat} {hPos : 0 < p} : Add (ModP p hPos) :=
  ⟨fun x y => ofInt hPos ((x.val : Int) + (y.val : Int))⟩

/-- Negation modulo `p`. -/
instance {p : Nat} {hPos : 0 < p} : Neg (ModP p hPos) :=
  ⟨fun x => ofInt hPos (-(x.val : Int))⟩

/-- Subtraction modulo `p`. -/
instance {p : Nat} {hPos : 0 < p} : Sub (ModP p hPos) :=
  ⟨fun x y => ofInt hPos ((x.val : Int) - (y.val : Int))⟩

/-- Multiplication modulo `p`. -/
instance {p : Nat} {hPos : 0 < p} : Mul (ModP p hPos) :=
  ⟨fun x y => ofInt hPos ((x.val : Int) * (y.val : Int))⟩

/-- Commutative ring structure on `ModP p hPos` (`ℤ/pℤ`), strictly zero-axiom. -/
instance instCommRing {p : Nat} {hPos : 0 < p} : CommRing (ModP p hPos) :=
  Ring.commRingOfAxioms
    (fun a b c => by
      apply ofInt_eq_of_emod hPos
      have h1 : (((a + b).val : Int) + (c.val : Int)) % (p : Int) =
          (((a.val : Int) + (b.val : Int)) + (c.val : Int)) % (p : Int) := by
        change ((ofInt hPos ((a.val : Int) + (b.val : Int))).val + (c.val : Int)) % (p : Int) = _
        rw [ofInt_val_int]
        exact int_emod_add_congr hPos (int_emod_self_emod hPos _) rfl
      have h2 : ((a.val : Int) + ((b + c).val : Int)) % (p : Int) =
          ((a.val : Int) + ((b.val : Int) + (c.val : Int))) % (p : Int) := by
        change ((a.val : Int) + (ofInt hPos ((b.val : Int) + (c.val : Int))).val) % (p : Int) = _
        rw [ofInt_val_int]
        exact int_emod_add_congr hPos rfl (int_emod_self_emod hPos _)
      rw [h1, h2]
      exact congrArg (· % (p : Int)) (by ring1))
    (fun a => by
      change ofInt hPos ((0 : Int) + (a.val : Int)) = a
      have h0 : (0 : Int) + (a.val : Int) = (a.val : Int) := by ring1
      rw [h0]
      exact ofInt_val a)
    (fun a => by
      have hEq : ofInt hPos ((-(a.val : Int)) % (p : Int) + (a.val : Int)) = ofInt hPos 0 := by
        apply ofInt_eq_of_emod hPos
        have h1 := int_emod_add_congr hPos (int_emod_self_emod hPos (-(a.val : Int)))
          (rfl : (a.val : Int) % (p : Int) = (a.val : Int) % (p : Int))
        rw [h1]
        have h0 : -(a.val : Int) + (a.val : Int) = 0 := by ring1
        rw [h0]
      change ofInt hPos (((ofInt hPos (-(a.val : Int))).val : Int) + (a.val : Int)) = ⟨0, hPos⟩
      rw [ofInt_val_int, hEq]
      apply ext
      change Int.Division.remNat 0 p = 0
      rfl)
    (fun a b c => by
      apply ofInt_eq_of_emod hPos
      have h1 : (((a * b).val : Int) * (c.val : Int)) % (p : Int) =
          (((a.val : Int) * (b.val : Int)) * (c.val : Int)) % (p : Int) := by
        change ((ofInt hPos ((a.val : Int) * (b.val : Int))).val * (c.val : Int)) % (p : Int) = _
        rw [ofInt_val_int]
        exact int_emod_mul_congr hPos (int_emod_self_emod hPos _) rfl
      have h2 : ((a.val : Int) * ((b * c).val : Int)) % (p : Int) =
          ((a.val : Int) * ((b.val : Int) * (c.val : Int))) % (p : Int) := by
        change ((a.val : Int) * (ofInt hPos ((b.val : Int) * (c.val : Int))).val) % (p : Int) = _
        rw [ofInt_val_int]
        exact int_emod_mul_congr hPos rfl (int_emod_self_emod hPos _)
      rw [h1, h2]
      exact congrArg (· % (p : Int)) (by ring1))
    (fun a b => by
      apply ofInt_eq_of_emod hPos
      exact congrArg (· % (p : Int)) (by ring1))
    (fun a => by
      have hEq : ofInt hPos (((1 % p : Nat) : Int) * (a.val : Int)) = ofInt hPos (a.val : Int) := by
        apply ofInt_eq_of_emod hPos
        have h1 : (((1 % p : Nat) : Int)) % (p : Int) = (1 : Int) % (p : Int) :=
          int_emod_self_emod hPos 1
        have h2 := int_emod_mul_congr hPos h1 (rfl : (a.val : Int) % (p : Int) = (a.val : Int) % (p : Int))
        rw [h2]
        have hOne : (1 : Int) * (a.val : Int) = (a.val : Int) := by ring1
        rw [hOne]
      exact hEq.trans (ofInt_val a))
    (fun a b c => by
      apply ofInt_eq_of_emod hPos
      have h1 : ((a.val : Int) * ((b + c).val : Int)) % (p : Int) =
          ((a.val : Int) * ((b.val : Int) + (c.val : Int))) % (p : Int) := by
        change ((a.val : Int) * (ofInt hPos ((b.val : Int) + (c.val : Int))).val) % (p : Int) = _
        rw [ofInt_val_int]
        exact int_emod_mul_congr hPos rfl (int_emod_self_emod hPos _)
      have h2 : (((a * b).val : Int) + ((a * c).val : Int)) % (p : Int) =
          ((a.val : Int) * (b.val : Int) + (a.val : Int) * (c.val : Int)) % (p : Int) := by
        change ((ofInt hPos ((a.val : Int) * (b.val : Int))).val +
            (ofInt hPos ((a.val : Int) * (c.val : Int))).val) % (p : Int) = _
        rw [ofInt_val_int, ofInt_val_int]
        exact int_emod_add_congr hPos (int_emod_self_emod hPos _) (int_emod_self_emod hPos _)
      rw [h1, h2]
      exact congrArg (· % (p : Int)) (by ring1))
    (fun a b => ofInt hPos ((a.val : Int) - (b.val : Int)))
    (fun a b => by
      apply ofInt_eq_of_emod hPos
      change ((a.val : Int) - (b.val : Int)) % (p : Int) =
        ((a.val : Int) + ((ofInt hPos (-(b.val : Int))).val : Int)) % (p : Int)
      rw [ofInt_val_int]
      have h1 := int_emod_add_congr hPos
        (rfl : (a.val : Int) % (p : Int) = (a.val : Int) % (p : Int))
        (int_emod_self_emod hPos (-(b.val : Int)))
      rw [h1]
      exact congrArg (· % (p : Int)) (by ring1))

/-- `ofInt` preserves addition in `ModP p hPos`. -/
theorem ofInt_add {p : Nat} (hPos : 0 < p) (x y : Int) :
    ofInt hPos (x + y) = ofInt hPos x + ofInt hPos y := by
  apply ofInt_eq_of_emod hPos
  rw [ofInt_val_int, ofInt_val_int]
  exact (int_emod_add_congr hPos (int_emod_self_emod hPos x) (int_emod_self_emod hPos y)).symm

/-- `ofInt` preserves subtraction in `ModP p hPos`. -/
theorem ofInt_sub {p : Nat} (hPos : 0 < p) (x y : Int) :
    ofInt hPos (x - y) = ofInt hPos x - ofInt hPos y := by
  apply ofInt_eq_of_emod hPos
  rw [ofInt_val_int, ofInt_val_int]
  exact (int_emod_sub_congr hPos (int_emod_self_emod hPos x) (int_emod_self_emod hPos y)).symm

/-- `ofInt` preserves negation in `ModP p hPos`. -/
theorem ofInt_neg {p : Nat} (hPos : 0 < p) (x : Int) :
    ofInt hPos (-x) = -(ofInt hPos x) := by
  apply ofInt_eq_of_emod hPos
  rw [ofInt_val_int]
  exact (int_emod_neg_congr hPos (int_emod_self_emod hPos x)).symm

/-- `ofInt` preserves multiplication in `ModP p hPos`. -/
theorem ofInt_mul {p : Nat} (hPos : 0 < p) (x y : Int) :
    ofInt hPos (x * y) = ofInt hPos x * ofInt hPos y := by
  apply ofInt_eq_of_emod hPos
  rw [ofInt_val_int, ofInt_val_int]
  exact (int_emod_mul_congr hPos (int_emod_self_emod hPos x) (int_emod_self_emod hPos y)).symm

/-- `ofInt hPos 0 = 0`. -/
theorem ofInt_zero {p : Nat} (hPos : 0 < p) : ofInt hPos 0 = 0 := by
  apply ext
  change Int.Division.remNat 0 p = 0
  rfl

/-- `ofInt hPos 1 = 1`. -/
theorem ofInt_one {p : Nat} (hPos : 0 < p) : ofInt hPos 1 = 1 := by
  apply ext
  change Int.Division.remNat 1 p = 1 % p
  rfl

end ModP

/-! ## Exact Eisenstein integer ring `ℤ[ω]` (`ω² + ω + 1 = 0`) -/

set_option genInjectivity false in
/-- Exact Eisenstein integer `re + im · ω ∈ ℤ[ω]` where `ω² + ω + 1 = 0`, the trace and
shape field ring of the hyperbolic figure-eight knot `4₁`. -/
structure EisensteinInt where
  /-- Rational integer coefficient of `1`. -/
  re : Int
  /-- Rational integer coefficient of `ω`. -/
  im : Int

namespace EisensteinInt

/-- Extensionality for `EisensteinInt`. -/
theorem ext {x y : EisensteinInt} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; cases hre; cases him; rfl

/-- Decidable equality on `EisensteinInt`. -/
instance : DecidableEq EisensteinInt :=
  fun x y =>
    match decEq x.re y.re, decEq x.im y.im with
    | isTrue h1, isTrue h2 => isTrue (ext h1 h2)
    | isFalse h1, _ => isFalse (fun h => h1 (congrArg EisensteinInt.re h))
    | _, isFalse h2 => isFalse (fun h => h2 (congrArg EisensteinInt.im h))

/-- Embed an integer `n` into `ℤ[ω]` as `n + 0·ω`. -/
@[expose] def ofInt (n : Int) : EisensteinInt := ⟨n, 0⟩

/-- Primitive cube root of unity `ω = 0 + 1·ω ∈ ℤ[ω]`. -/
@[expose] def omega : EisensteinInt := ⟨0, 1⟩

/-- Algebraic norm `N(a + bω) = a² - ab + b²`. -/
@[expose] def norm (x : EisensteinInt) : Int :=
  x.re * x.re - x.re * x.im + x.im * x.im

/-- Zero `0 ∈ ℤ[ω]`. -/
instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩

/-- Unit `1 ∈ ℤ[ω]`. -/
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩

/-- Addition in `ℤ[ω]`. -/
instance : Add EisensteinInt :=
  ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩

/-- Negation in `ℤ[ω]`. -/
instance : Neg EisensteinInt :=
  ⟨fun x => ⟨-x.re, -x.im⟩⟩

/-- Subtraction in `ℤ[ω]`. -/
instance : Sub EisensteinInt :=
  ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩

/-- Multiplication in `ℤ[ω]` using `ω² = -1 - ω`. -/
instance : Mul EisensteinInt :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

/-- Commutative ring structure on `ℤ[ω]`, strictly zero-axiom. -/
instance instCommRing : CommRing EisensteinInt :=
  Ring.commRingOfAxioms
    (fun a b c => ext (by change a.re + b.re + c.re = a.re + (b.re + c.re); ring1)
      (by change a.im + b.im + c.im = a.im + (b.im + c.im); ring1))
    (fun a => ext (by change 0 + a.re = a.re; ring1) (by change 0 + a.im = a.im; ring1))
    (fun a => ext (by change -a.re + a.re = 0; ring1) (by change -a.im + a.im = 0; ring1))
    (fun a b c => ext
      (by
        change (a.re * b.re - a.im * b.im) * c.re -
            (a.re * b.im + a.im * b.re - a.im * b.im) * c.im =
          a.re * (b.re * c.re - b.im * c.im) -
            a.im * (b.re * c.im + b.im * c.re - b.im * c.im)
        ring1)
      (by
        change (a.re * b.re - a.im * b.im) * c.im +
            (a.re * b.im + a.im * b.re - a.im * b.im) * c.re -
            (a.re * b.im + a.im * b.re - a.im * b.im) * c.im =
          a.re * (b.re * c.im + b.im * c.re - b.im * c.im) +
            a.im * (b.re * c.re - b.im * c.im) -
            a.im * (b.re * c.im + b.im * c.re - b.im * c.im)
        ring1))
    (fun a b => ext
      (by change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring1)
      (by
        change a.re * b.im + a.im * b.re - a.im * b.im =
          b.re * a.im + b.im * a.re - b.im * a.im
        ring1))
    (fun a => ext
      (by change 1 * a.re - 0 * a.im = a.re; ring1)
      (by change 1 * a.im + 0 * a.re - 0 * a.im = a.im; ring1))
    (fun a b c => ext
      (by
        change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
          (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
        ring1)
      (by
        change a.re * (b.im + c.im) + a.im * (b.re + c.re) - a.im * (b.im + c.im) =
          (a.re * b.im + a.im * b.re - a.im * b.im) +
            (a.re * c.im + a.im * c.re - a.im * c.im)
        ring1))
    (fun x y => ⟨x.re - y.re, x.im - y.im⟩)
    (fun x y => ext
      (by change x.re - y.re = x.re + -y.re; ring1)
      (by change x.im - y.im = x.im + -y.im; ring1))

/-- Defining minimal polynomial of `ω`: `ω² + ω + 1 = 0`. -/
theorem omega_sq : omega * omega + omega + 1 = 0 := by
  decide

/-- Multiplicativity of the Eisenstein norm: `N(x · y) = N(x) · N(y)`. -/
theorem norm_mul (x y : EisensteinInt) : (x * y).norm = x.norm * y.norm := by
  unfold norm
  change (x.re * y.re - x.im * y.im) * (x.re * y.re - x.im * y.im) -
      (x.re * y.re - x.im * y.im) * (x.re * y.im + x.im * y.re - x.im * y.im) +
      (x.re * y.im + x.im * y.re - x.im * y.im) * (x.re * y.im + x.im * y.re - x.im * y.im) =
    (x.re * x.re - x.re * x.im + x.im * x.im) * (y.re * y.re - y.re * y.im + y.im * y.im)
  ring1

/-- The Eisenstein norm `N(a + bω) = a² - ab + b²` is always non-negative. -/
theorem norm_nonneg (x : EisensteinInt) : (0 : Int) ≤ x.norm := by
  have h4 : 4 * x.norm = (2 * x.re - x.im) * (2 * x.re - x.im) + 3 * (x.im * x.im) := by
    unfold norm; ring1
  have h1 := Purelib.Data.Int.Order.mul_self_nonneg (2 * x.re - x.im)
  have h2 := Purelib.Data.Int.Order.mul_self_nonneg x.im
  omega0

/-- The Eisenstein norm vanishes if and only if `x = 0`. -/
theorem norm_eq_zero_iff (x : EisensteinInt) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h0
    have h4 : 4 * x.norm = (2 * x.re - x.im) * (2 * x.re - x.im) + 3 * (x.im * x.im) := by
      unfold norm; ring1
    have h1 := Purelib.Data.Int.Order.mul_self_nonneg (2 * x.re - x.im)
    have h2 := Purelib.Data.Int.Order.mul_self_nonneg x.im
    have hSqB : x.im * x.im = 0 := by omega0
    have hSqA : (2 * x.re - x.im) * (2 * x.re - x.im) = 0 := by omega0
    have hIntSqZero : ∀ a : Int, a * a = 0 → a = 0 := by
      intro a ha
      cases a with
      | ofNat n =>
          cases n with
          | zero => rfl
          | succ m =>
              have hPos : (1 : Int) ≤ Int.ofNat (m + 1) * Int.ofNat (m + 1) := by
                have hm := int_mul_nat_nonneg m m
                have hE : Int.ofNat (m + 1) * Int.ofNat (m + 1) =
                    ((m : Int) * (m : Int)) + 2 * (m : Int) + 1 := by
                  change ((m : Int) + 1) * ((m : Int) + 1) = _; ring1
                rw [hE]; omega0
              omega0
      | negSucc m =>
          have hPos : (1 : Int) ≤ Int.negSucc m * Int.negSucc m := by
            have hm := int_mul_nat_nonneg m m
            have hE : Int.negSucc m * Int.negSucc m =
                ((m : Int) * (m : Int)) + 2 * (m : Int) + 1 := by
              change (-((m : Int) + 1)) * (-((m : Int) + 1)) = _; ring1
            rw [hE]; omega0
          omega0
    have hb0 : x.im = 0 := hIntSqZero x.im hSqB
    have hab0 : 2 * x.re - x.im = 0 := hIntSqZero (2 * x.re - x.im) hSqA
    have ha0 : x.re = 0 := by omega0
    exact ext ha0 hb0
  · intro h0; rw [h0]; decide

end EisensteinInt

/-! ## Parametric `2 × 2` matrices `Mat2 R` and `SL₂(R)` algebra -/

/-- Exact `2 × 2` matrix `[[a, b], [c, d]]` over any coefficient ring `R`. -/
abbrev Mat2 (R : Type) := Matrix2 R

namespace Mat2

/-- Extensionality for `Mat2 R`. -/
theorem ext {R : Type} {x y : Mat2 R}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y :=
  Matrix2.ext ha hb hc hd

/-- Identity `2 × 2` matrix `I`. -/
abbrev id {R : Type} [Zero R] [One R] : Mat2 R := Matrix2.identity

/-- Determinant `a * d - b * c`. -/
abbrev det {R : Type} [Mul R] [Sub R] (m : Mat2 R) : R := m.determinant

/-- Trace `a + d`. -/
abbrev tr {R : Type} [Add R] (m : Mat2 R) : R := m.trace

/-- Matrix product `x * y`. -/
abbrev mul {R : Type} [Add R] [Mul R] (x y : Mat2 R) : Mat2 R := Matrix2.mul x y

/-- Classical adjugate `[[d, -b], [-c, a]]`, which is the exact inverse for `SL₂(R)`. -/
abbrev adj {R : Type} [Neg R] (m : Mat2 R) : Mat2 R := Matrix2.adjugate m

/-- Matrix transpose `[[a, c], [b, d]]`. -/
abbrev transpose {R : Type} (m : Mat2 R) : Mat2 R := Matrix2.transpose m

/-- Right conjugation `y⁻¹ * x * y` for `y ∈ SL₂(R)`. -/
@[expose] def conj {R : Type} [Add R] [Mul R] [Neg R] (x y : Mat2 R) : Mat2 R :=
  mul (mul (adj y) x) y

/-- Inverse right conjugation `y * x * y⁻¹` for `y ∈ SL₂(R)`. -/
@[expose] def invConj {R : Type} [Add R] [Mul R] [Neg R] (x y : Mat2 R) : Mat2 R :=
  mul (mul y x) (adj y)

/-- Predicate `m ∈ SL₂(R)` (`det m = 1`). -/
@[expose] def isSL2 {R : Type} [CommRing R] (m : Mat2 R) : Prop :=
  m.determinant = 1

/-- Parabolic meridian predicate in `SL₂(R)`: `det m = 1`, `tr m = 2`, and `m ≠ I`. -/
@[expose] def isParabolic {R : Type} [CommRing R] (m : Mat2 R) : Prop :=
  m.determinant = 1 ∧ m.trace = 1 + 1 ∧ m ≠ Mat2.id

/-- Non-commutativity predicate `x * y ≠ y * x`. -/
@[expose] def isNonAbelian {R : Type} [Add R] [Mul R] (x y : Mat2 R) : Prop :=
  mul x y ≠ mul y x

/-- Left identity `I * x = x`. -/
theorem id_mul {R : Type} [CommRing R] (x : Mat2 R) : mul id x = x :=
  ext (by change 1 * x.a + 0 * x.c = x.a; ring1)
      (by change 1 * x.b + 0 * x.d = x.b; ring1)
      (by change 0 * x.a + 1 * x.c = x.c; ring1)
      (by change 0 * x.b + 1 * x.d = x.d; ring1)

/-- Right identity `x * I = x`. -/
theorem mul_id {R : Type} [CommRing R] (x : Mat2 R) : mul x id = x :=
  ext (by change x.a * 1 + x.b * 0 = x.a; ring1)
      (by change x.a * 0 + x.b * 1 = x.b; ring1)
      (by change x.c * 1 + x.d * 0 = x.c; ring1)
      (by change x.c * 0 + x.d * 1 = x.d; ring1)

/-- Associativity `(x * y) * z = x * (y * z)`. -/
theorem mul_assoc {R : Type} [CommRing R] (x y z : Mat2 R) :
    mul (mul x y) z = mul x (mul y z) :=
  ext (by change (x.a * y.a + x.b * y.c) * z.a + (x.a * y.b + x.b * y.d) * z.c =
          x.a * (y.a * z.a + y.b * z.c) + x.b * (y.c * z.a + y.d * z.c); ring1)
      (by change (x.a * y.a + x.b * y.c) * z.b + (x.a * y.b + x.b * y.d) * z.d =
          x.a * (y.a * z.b + y.b * z.d) + x.b * (y.c * z.b + y.d * z.d); ring1)
      (by change (x.c * y.a + x.d * y.c) * z.a + (x.c * y.b + x.d * y.d) * z.c =
          x.c * (y.a * z.a + y.b * z.c) + x.d * (y.c * z.a + y.d * z.c); ring1)
      (by change (x.c * y.a + x.d * y.c) * z.b + (x.c * y.b + x.d * y.d) * z.d =
          x.c * (y.a * z.b + y.b * z.d) + x.d * (y.c * z.b + y.d * z.d); ring1)

/-- Multiplicativity of determinant `det (x * y) = det x * det y`. -/
theorem det_mul {R : Type} [CommRing R] (x y : Mat2 R) :
    (mul x y).determinant = x.determinant * y.determinant := by
  change (x.a * y.a + x.b * y.c) * (x.c * y.b + x.d * y.d) -
      (x.a * y.b + x.b * y.d) * (x.c * y.a + x.d * y.c) =
    (x.a * x.d - x.b * x.c) * (y.a * y.d - y.b * y.c)
  ring1

/-- Right adjugate inverse law for `SL₂(R)`. -/
theorem mul_adj_of_det_one {R : Type} [CommRing R] {x : Mat2 R} (hx : x.determinant = 1) :
    mul x (adj x) = id := by
  have hDet : x.a * x.d - x.b * x.c = 1 := hx
  apply ext
  · change x.a * x.d + x.b * (-x.c) = 1
    rw [← hDet]; ring1
  · change x.a * (-x.b) + x.b * x.a = 0; ring1
  · change x.c * x.d + x.d * (-x.c) = 0; ring1
  · change x.c * (-x.b) + x.d * x.a = 1
    rw [← hDet]; ring1

/-- Left adjugate inverse law for `SL₂(R)`. -/
theorem adj_mul_of_det_one {R : Type} [CommRing R] {x : Mat2 R} (hx : x.determinant = 1) :
    mul (adj x) x = id := by
  have hDet : x.a * x.d - x.b * x.c = 1 := hx
  apply ext
  · change x.d * x.a + (-x.b) * x.c = 1
    rw [← hDet]; ring1
  · change x.d * x.b + (-x.b) * x.d = 0; ring1
  · change (-x.c) * x.a + x.a * x.c = 0; ring1
  · change (-x.c) * x.b + x.a * x.d = 1
    rw [← hDet]; ring1

/-- Transpose of a product `(x * y)ᵀ = yᵀ * xᵀ`. -/
theorem transpose_mul {R : Type} [CommRing R] (x y : Mat2 R) :
    (mul x y).transpose = mul y.transpose x.transpose :=
  ext (by change x.a * y.a + x.b * y.c = y.a * x.a + y.c * x.b; ring1)
      (by change x.c * y.a + x.d * y.c = y.a * x.c + y.c * x.d; ring1)
      (by change x.a * y.b + x.b * y.d = y.b * x.a + y.d * x.b; ring1)
      (by change x.c * y.b + x.d * y.d = y.b * x.c + y.d * x.d; ring1)

/-- Determinant of the identity matrix `det I = 1`. -/
theorem det_id {R : Type} [CommRing R] : (id : Mat2 R).determinant = 1 := by
  change (1 : R) * 1 - 0 * 0 = 1; ring1

/-- Determinant of the adjugate equals the determinant: `det (adj x) = det x`. -/
theorem det_adj {R : Type} [CommRing R] (x : Mat2 R) : (adj x).determinant = x.determinant := by
  change x.d * x.a - (-x.b) * (-x.c) = x.a * x.d - x.b * x.c; ring1

/-- Determinant of the transpose equals the determinant: `det (xᵀ) = det x`. -/
theorem det_transpose {R : Type} [CommRing R] (x : Mat2 R) : x.transpose.determinant = x.determinant := by
  change x.a * x.d - x.c * x.b = x.a * x.d - x.b * x.c; ring1

/-- Cyclicity of trace: `tr (x * y) = tr (y * x)`. -/
theorem tr_mul_comm {R : Type} [CommRing R] (x y : Mat2 R) :
    (mul x y).trace = (mul y x).trace := by
  change (x.a * y.a + x.b * y.c) + (x.c * y.b + x.d * y.d) =
    (y.a * x.a + y.b * x.c) + (y.c * x.b + y.d * x.d)
  ring1

/-- Adjugate reverses products: `adj (x * y) = adj y * adj x`. -/
theorem adj_mul {R : Type} [CommRing R] (x y : Mat2 R) :
    adj (mul x y) = mul (adj y) (adj x) :=
  ext (by change x.c * y.b + x.d * y.d = y.d * x.d + (-y.b) * (-x.c); ring1)
      (by change -(x.a * y.b + x.b * y.d) = y.d * (-x.b) + (-y.b) * x.a; ring1)
      (by change -(x.c * y.a + x.d * y.c) = (-y.c) * x.d + y.a * (-x.c); ring1)
      (by change x.a * y.a + x.b * y.c = (-y.c) * (-x.b) + y.a * x.a; ring1)

/-- Adjugate is an involution: `adj (adj x) = x`. -/
theorem adj_adj {R : Type} [CommRing R] (x : Mat2 R) : adj (adj x) = x :=
  ext rfl (by change -(-x.b) = x.b; ring1) (by change -(-x.c) = x.c; ring1) rfl

/-- Determinant of conjugation `det (y⁻¹ x y) = det x · (det y)²`. -/
theorem det_conj {R : Type} [CommRing R] (x y : Mat2 R) :
    (conj x y).determinant = x.determinant * y.determinant * y.determinant := by
  unfold conj
  rw [det_mul, det_mul, det_adj]; ring1

/-- Conjugation by `y ∈ SL₂(R)` preserves determinant. -/
theorem det_conj_of_det_one {R : Type} [CommRing R] (x y : Mat2 R) (hy : y.determinant = 1) :
    (conj x y).determinant = x.determinant := by
  rw [det_conj, hy]; ring1

/-- Conjugation by `y ∈ SL₂(R)` preserves trace. -/
theorem tr_conj_of_det_one {R : Type} [CommRing R] (x y : Mat2 R) (hy : y.determinant = 1) :
    (conj x y).trace = x.trace := by
  unfold conj
  rw [tr_mul_comm, ← mul_assoc, mul_adj_of_det_one hy, id_mul]

/-- Inverse conjugation cancels conjugation in `SL₂(R)`: `invConj (conj x y) y = x`. -/
theorem invConj_conj_of_det_one {R : Type} [CommRing R] (x y : Mat2 R) (hy : y.determinant = 1) :
    invConj (conj x y) y = x := by
  unfold invConj conj
  rw [← mul_assoc y (mul (adj y) x) y, ← mul_assoc y (adj y) x, mul_adj_of_det_one hy, id_mul,
      mul_assoc x y (adj y), mul_adj_of_det_one hy, mul_id]

/-- Conjugation cancels inverse conjugation in `SL₂(R)`: `conj (invConj x y) y = x`. -/
theorem conj_invConj_of_det_one {R : Type} [CommRing R] (x y : Mat2 R) (hy : y.determinant = 1) :
    conj (invConj x y) y = x := by
  unfold invConj conj
  rw [← mul_assoc (adj y) (mul y x) (adj y), ← mul_assoc (adj y) y x, adj_mul_of_det_one hy,
      id_mul, mul_assoc x (adj y) y, adj_mul_of_det_one hy, mul_id]

/-- Conjugation in `SL₂(R)` is right self-distributive (quandle axiom), requiring only
`z.determinant = 1`. -/
theorem conj_selfDist_of_det_one {R : Type} [CommRing R] (x y z : Mat2 R)
    (hz : z.determinant = 1) :
    conj (conj x y) z = conj (conj x z) (conj y z) := by
  unfold conj
  have hAdjConj : adj (mul (mul (adj z) y) z) = mul (mul (adj z) (adj y)) z := by
    rw [adj_mul, adj_mul, adj_adj, mul_assoc]
  rw [hAdjConj]
  calc
    mul (mul (adj z) (mul (mul (adj y) x) y)) z
        = mul (mul (adj z) (adj y)) (mul (mul x y) z) := by
            rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    _ = mul (mul (adj z) (adj y)) (mul (mul (mul (mul z (adj z)) x) (mul (mul z (adj z)) y)) z) := by
            rw [mul_adj_of_det_one hz, id_mul, id_mul]
    _ = mul (mul (mul (mul (adj z) (adj y)) z) (mul (mul (adj z) x) z))
          (mul (mul (adj z) y) z) := by
            rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
                mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc]

end Mat2

/-! ## Constructive parabolic `SL₂(ℤ/pℤ)` conjugation quandle and Markov invariance -/

/-- Cardinality `(p² - 1) / 2` of the parabolic conjugacy class of `[[1, 1], [0, 1]]` in
`SL₂(ℤ/pℤ)` for odd `p ≥ 3`. -/
@[expose] def parabolicClassSize (p : Nat) : Nat :=
  (p * p - 1) / 2

private theorem odd_half_mul_eq {p : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p) :
    ((p - 1) / 2) * (p + 1) = parabolicClassSize p := by
  let k := (p - 1) / 2
  have hpEq : p = 2 * k + 1 := by omega0
  have hSq : p * p - 1 = 2 * (k * (p + 1)) := by
    rw [hpEq]
    have h1 : (2 * k + 1) * (2 * k + 1) = 2 * (k * (2 * k + 1 + 1)) + 1 := by
      have hInt : (((2 * k + 1) * (2 * k + 1) : Nat) : Int) =
          (((2 * (k * (2 * k + 1 + 1)) + 1 : Nat) : Int)) := by
        rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_add,
            Int.natCast_mul, Int.natCast_mul, Int.natCast_add, Int.natCast_add, Int.natCast_mul]
        ring1
      exact Int.ofNat.inj hInt
    omega0
  change k * (p + 1) = (p * p - 1) / 2
  rw [hSq]
  omega0

/-- Decode an index `i : Fin ((p² - 1) / 2)` into its canonical vector `(u, v) ∈ (ℤ/pℤ)² \ {0}`:
indices `0 .. k - 1` give `(0, i + 1)` and indices `k + u' * p + v` give `(u' + 1, v)`
where `k = (p - 1) / 2`. -/
@[expose] def decodeParabolicVec (p : Nat) (i : Fin (parabolicClassSize p)) : Int × Int :=
  let k := (p - 1) / 2
  if i.val < k then
    (0, ((i.val + 1 : Nat) : Int))
  else
    let r := i.val - k
    (((r / p + 1 : Nat) : Int), ((r % p : Nat) : Int))

/-- Canonicalize any integer pair `(u, v)` modulo an odd modulus `p ≥ 3` into the canonical
half-set `H_p ⊂ {0, ..., p - 1}²` (up to `±1` mod `p`). -/
@[expose] def canonVecMod (p : Nat) (u v : Int) : Nat × Nat :=
  let k := (p - 1) / 2
  let ur := Int.Division.remNat u p
  let vr := Int.Division.remNat v p
  if ur = 0 then
    if vr ≤ k then (0, vr)
    else (0, Int.Division.remNat (-v) p)
  else if ur ≤ k then
    (ur, vr)
  else
    (Int.Division.remNat (-u) p, Int.Division.remNat (-v) p)

/-- Encode a canonical representative `(ur, vr)` back into `Fin ((p² - 1) / 2)`, defaulting to `0`
if `(ur, vr) = (0, 0)`. -/
@[expose] def encodeParabolicIdx (p : Nat) (hPos : 0 < parabolicClassSize p)
    (ur vr : Nat) : Fin (parabolicClassSize p) :=
  let k := (p - 1) / 2
  let idx :=
    if ur = 0 then
      vr - 1
    else
      k + (ur - 1) * p + vr
  if hLt : idx < parabolicClassSize p then ⟨idx, hLt⟩ else ⟨0, hPos⟩

/-- Symplectic transvection `T_{(x, y)}(u, v) = (u - (x v - y u) x, v - (x v - y u) y)` over `ℤ`. -/
@[expose] def sympTransvect (u v x y : Int) : Int × Int :=
  let w := x * v - y * u
  (u - w * x, v - w * y)

/-- Inverse symplectic transvection `T_{(x, y)}⁻¹(u, v) = (u + (x v - y u) x, v + (x v - y u) y)`. -/
@[expose] def sympInvTransvect (u v x y : Int) : Int × Int :=
  let w := x * v - y * u
  (u + w * x, v + w * y)

/-- Parabolic `SL₂(ℤ/pℤ)` matrix `[[1 - u v, u²], [-v², 1 + u v]]` associated to `(u, v)`. -/
@[expose] def parabolicVecToMat {p : Nat} (hPos : 0 < p) (u v : Int) : Mat2 (ModP p hPos) :=
  ⟨ModP.ofInt hPos (1 - u * v), ModP.ofInt hPos (u * u),
   ModP.ofInt hPos (-(v * v)), ModP.ofInt hPos (1 + u * v)⟩

/-- Every matrix `parabolicVecToMat hPos u v` has determinant `1` in `SL₂(ℤ/pℤ)`. -/
theorem parabolicVecToMat_det {p : Nat} (hPos : 0 < p) (u v : Int) :
    (parabolicVecToMat hPos u v).determinant = 1 := by
  dsimp only [parabolicVecToMat, Matrix2.determinant]
  rw [← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_sub, ← ModP.ofInt_one hPos]
  exact congrArg (ModP.ofInt hPos) (by ring1)

/-- Every matrix `parabolicVecToMat hPos u v` has trace `2` in `ℤ/pℤ`. -/
theorem parabolicVecToMat_tr {p : Nat} (hPos : 0 < p) (u v : Int) :
    (parabolicVecToMat hPos u v).trace = 1 + 1 := by
  dsimp only [parabolicVecToMat, Matrix2.trace]
  rw [← ModP.ofInt_add, ← ModP.ofInt_one hPos, ← ModP.ofInt_add]
  exact congrArg (ModP.ofInt hPos) (by ring1)

/-- Exact matrix conjugation law: symplectic transvection matches `SL₂` conjugation
`M(T_b(a)) = M(b)⁻¹ · M(a) · M(b)`. -/
theorem parabolicVecToMat_transvect {p : Nat} (hPos : 0 < p) (u v x y : Int) :
    parabolicVecToMat hPos (sympTransvect u v x y).1 (sympTransvect u v x y).2 =
      Mat2.conj (parabolicVecToMat hPos u v) (parabolicVecToMat hPos x y) := by
  let w := x * v - y * u
  apply Mat2.ext
  · change ModP.ofInt hPos (1 - (u - w * x) * (v - w * y)) =
      (ModP.ofInt hPos (1 + x * y) * ModP.ofInt hPos (1 - u * v) +
        -(ModP.ofInt hPos (x * x)) * ModP.ofInt hPos (-(v * v))) * ModP.ofInt hPos (1 - x * y) +
      (ModP.ofInt hPos (1 + x * y) * ModP.ofInt hPos (u * u) +
        -(ModP.ofInt hPos (x * x)) * ModP.ofInt hPos (1 + u * v)) * ModP.ofInt hPos (-(y * y))
    rw [← ModP.ofInt_neg, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_add]
    exact congrArg (ModP.ofInt hPos) (by dsimp only [w]; ring1)
  · change ModP.ofInt hPos ((u - w * x) * (u - w * x)) =
      (ModP.ofInt hPos (1 + x * y) * ModP.ofInt hPos (1 - u * v) +
        -(ModP.ofInt hPos (x * x)) * ModP.ofInt hPos (-(v * v))) * ModP.ofInt hPos (x * x) +
      (ModP.ofInt hPos (1 + x * y) * ModP.ofInt hPos (u * u) +
        -(ModP.ofInt hPos (x * x)) * ModP.ofInt hPos (1 + u * v)) * ModP.ofInt hPos (1 + x * y)
    rw [← ModP.ofInt_neg, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_add]
    exact congrArg (ModP.ofInt hPos) (by dsimp only [w]; ring1)
  · change ModP.ofInt hPos (-((v - w * y) * (v - w * y))) =
      (-(ModP.ofInt hPos (-(y * y))) * ModP.ofInt hPos (1 - u * v) +
        ModP.ofInt hPos (1 - x * y) * ModP.ofInt hPos (-(v * v))) * ModP.ofInt hPos (1 - x * y) +
      (-(ModP.ofInt hPos (-(y * y))) * ModP.ofInt hPos (u * u) +
        ModP.ofInt hPos (1 - x * y) * ModP.ofInt hPos (1 + u * v)) * ModP.ofInt hPos (-(y * y))
    rw [← ModP.ofInt_neg, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_add]
    exact congrArg (ModP.ofInt hPos) (by dsimp only [w]; ring1)
  · change ModP.ofInt hPos (1 + (u - w * x) * (v - w * y)) =
      (-(ModP.ofInt hPos (-(y * y))) * ModP.ofInt hPos (1 - u * v) +
        ModP.ofInt hPos (1 - x * y) * ModP.ofInt hPos (-(v * v))) * ModP.ofInt hPos (x * x) +
      (-(ModP.ofInt hPos (-(y * y))) * ModP.ofInt hPos (u * u) +
        ModP.ofInt hPos (1 - x * y) * ModP.ofInt hPos (1 + u * v)) * ModP.ofInt hPos (1 + x * y)
    rw [← ModP.ofInt_neg, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_add]
    exact congrArg (ModP.ofInt hPos) (by dsimp only [w]; ring1)

/-- Exact inverse conjugation law: `M(T_b⁻¹(a)) = M(b) · M(a) · M(b)⁻¹`. -/
theorem parabolicVecToMat_invTransvect {p : Nat} (hPos : 0 < p) (u v x y : Int) :
    parabolicVecToMat hPos (sympInvTransvect u v x y).1 (sympInvTransvect u v x y).2 =
      Mat2.invConj (parabolicVecToMat hPos u v) (parabolicVecToMat hPos x y) := by
  let w := x * v - y * u
  apply Mat2.ext
  · change ModP.ofInt hPos (1 - (u + w * x) * (v + w * y)) =
      (ModP.ofInt hPos (1 - x * y) * ModP.ofInt hPos (1 - u * v) +
        ModP.ofInt hPos (x * x) * ModP.ofInt hPos (-(v * v))) * ModP.ofInt hPos (1 + x * y) +
      (ModP.ofInt hPos (1 - x * y) * ModP.ofInt hPos (u * u) +
        ModP.ofInt hPos (x * x) * ModP.ofInt hPos (1 + u * v)) * -(ModP.ofInt hPos (-(y * y)))
    rw [← ModP.ofInt_neg, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_add]
    exact congrArg (ModP.ofInt hPos) (by dsimp only [w]; ring1)
  · change ModP.ofInt hPos ((u + w * x) * (u + w * x)) =
      (ModP.ofInt hPos (1 - x * y) * ModP.ofInt hPos (1 - u * v) +
        ModP.ofInt hPos (x * x) * ModP.ofInt hPos (-(v * v))) * -(ModP.ofInt hPos (x * x)) +
      (ModP.ofInt hPos (1 - x * y) * ModP.ofInt hPos (u * u) +
        ModP.ofInt hPos (x * x) * ModP.ofInt hPos (1 + u * v)) * ModP.ofInt hPos (1 - x * y)
    rw [← ModP.ofInt_neg, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_add]
    exact congrArg (ModP.ofInt hPos) (by dsimp only [w]; ring1)
  · change ModP.ofInt hPos (-((v + w * y) * (v + w * y))) =
      (ModP.ofInt hPos (-(y * y)) * ModP.ofInt hPos (1 - u * v) +
        ModP.ofInt hPos (1 + x * y) * ModP.ofInt hPos (-(v * v))) * ModP.ofInt hPos (1 + x * y) +
      (ModP.ofInt hPos (-(y * y)) * ModP.ofInt hPos (u * u) +
        ModP.ofInt hPos (1 + x * y) * ModP.ofInt hPos (1 + u * v)) * -(ModP.ofInt hPos (-(y * y)))
    rw [← ModP.ofInt_neg, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_add]
    exact congrArg (ModP.ofInt hPos) (by dsimp only [w]; ring1)
  · change ModP.ofInt hPos (1 + (u + w * x) * (v + w * y)) =
      (ModP.ofInt hPos (-(y * y)) * ModP.ofInt hPos (1 - u * v) +
        ModP.ofInt hPos (1 + x * y) * ModP.ofInt hPos (-(v * v))) * -(ModP.ofInt hPos (x * x)) +
      (ModP.ofInt hPos (-(y * y)) * ModP.ofInt hPos (u * u) +
        ModP.ofInt hPos (1 + x * y) * ModP.ofInt hPos (1 + u * v)) * ModP.ofInt hPos (1 - x * y)
    rw [← ModP.ofInt_neg, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_mul, ← ModP.ofInt_add,
        ← ModP.ofInt_mul, ← ModP.ofInt_add]
    exact congrArg (ModP.ofInt hPos) (by dsimp only [w]; ring1)

/-- Projective sign invariance of `parabolicVecToMat`: `M(-u, -v) = M(u, v)`. -/
theorem parabolicVecToMat_neg {p : Nat} (hPos : 0 < p) (u v : Int) :
    parabolicVecToMat hPos (-u) (-v) = parabolicVecToMat hPos u v := by
  unfold parabolicVecToMat
  apply Mat2.ext <;> exact congrArg (ModP.ofInt hPos) (by ring1)

/-- For every modulus `p ≥ 2`, `(p² - 1) / 2` is positive. -/
theorem parabolicClassSize_pos {p : Nat} (hGe : 2 ≤ p) :
    0 < parabolicClassSize p := by
  have hSq : 4 ≤ p * p := Nat.mul_le_mul hGe hGe
  change 0 < (p * p - 1) / 2
  omega0

private def vecEqPM (p : Nat) (a b : Int × Int) : Prop :=
  (a.1 % (p : Int) = b.1 % (p : Int) ∧ a.2 % (p : Int) = b.2 % (p : Int)) ∨
  (a.1 % (p : Int) = (-b.1) % (p : Int) ∧ a.2 % (p : Int) = (-b.2) % (p : Int))

private theorem vecEqPM_symm {p : Nat} (hPos : 0 < p) {a b : Int × Int}
    (h : vecEqPM p a b) : vecEqPM p b a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · refine Or.inr ⟨?_, ?_⟩
    · have hNeg := int_emod_neg_congr hPos h1
      have hNN : - -b.1 = b.1 := by ring1
      rw [hNN] at hNeg; exact hNeg.symm
    · have hNeg := int_emod_neg_congr hPos h2
      have hNN : - -b.2 = b.2 := by ring1
      rw [hNN] at hNeg; exact hNeg.symm

private theorem vecEqPM_trans {p : Nat} (hPos : 0 < p) {a b c : Int × Int}
    (hab : vecEqPM p a b) (hbc : vecEqPM p b c) : vecEqPM p a c := by
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hbc with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact Or.inl ⟨h1.trans g1, h2.trans g2⟩
    · exact Or.inr ⟨h1.trans g1, h2.trans g2⟩
  · rcases hbc with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact Or.inr ⟨h1.trans (int_emod_neg_congr hPos g1), h2.trans (int_emod_neg_congr hPos g2)⟩
    · refine Or.inl ⟨?_, ?_⟩
      · have hNeg := int_emod_neg_congr hPos g1
        have hNN : - -c.1 = c.1 := by ring1
        rw [hNN] at hNeg; exact h1.trans hNeg
      · have hNeg := int_emod_neg_congr hPos g2
        have hNN : - -c.2 = c.2 := by ring1
        rw [hNN] at hNeg; exact h2.trans hNeg

private theorem sympTransvect_congr_pm {p : Nat} (hPos : 0 < p)
    {a₁ a₂ b₁ b₂ : Int × Int} (ha : vecEqPM p a₁ a₂) (hb : vecEqPM p b₁ b₂) :
    vecEqPM p (sympTransvect a₁.1 a₁.2 b₁.1 b₁.2) (sympTransvect a₂.1 a₂.2 b₂.1 b₂.2) := by
  have hCong : ∀ (u₁ v₁ x₁ y₁ u₂ v₂ x₂ y₂ : Int),
      u₁ % (p : Int) = u₂ % (p : Int) → v₁ % (p : Int) = v₂ % (p : Int) →
      x₁ % (p : Int) = x₂ % (p : Int) → y₁ % (p : Int) = y₂ % (p : Int) →
      (sympTransvect u₁ v₁ x₁ y₁).1 % (p : Int) = (sympTransvect u₂ v₂ x₂ y₂).1 % (p : Int) ∧
      (sympTransvect u₁ v₁ x₁ y₁).2 % (p : Int) = (sympTransvect u₂ v₂ x₂ y₂).2 % (p : Int) := by
    intro u₁ v₁ x₁ y₁ u₂ v₂ x₂ y₂ hu hv hx hy
    have hw : (x₁ * v₁ - y₁ * u₁) % (p : Int) = (x₂ * v₂ - y₂ * u₂) % (p : Int) :=
      int_emod_sub_congr hPos (int_emod_mul_congr hPos hx hv) (int_emod_mul_congr hPos hy hu)
    exact ⟨int_emod_sub_congr hPos hu (int_emod_mul_congr hPos hw hx),
           int_emod_sub_congr hPos hv (int_emod_mul_congr hPos hw hy)⟩
  have hNegB : ∀ u v x y : Int,
      sympTransvect u v (-x) (-y) = sympTransvect u v x y := by
    intro u v x y
    unfold sympTransvect
    exact Prod.ext (by ring1) (by ring1)
  have hNegA : ∀ u v x y : Int,
      sympTransvect (-u) (-v) x y = (-(sympTransvect u v x y).1, -(sympTransvect u v x y).2) := by
    intro u v x y
    unfold sympTransvect
    exact Prod.ext (by ring1) (by ring1)
  rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
  · rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · exact Or.inl (hCong _ _ _ _ _ _ _ _ ha1 ha2 hb1 hb2)
    · have hC := hCong _ _ _ _ _ _ _ _ ha1 ha2 hb1 hb2
      rw [hNegB] at hC; exact Or.inl hC
  · rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · have hC := hCong _ _ _ _ _ _ _ _ ha1 ha2 hb1 hb2
      rw [hNegA] at hC; exact Or.inr hC
    · have hC := hCong _ _ _ _ _ _ _ _ ha1 ha2 hb1 hb2
      rw [hNegB, hNegA] at hC; exact Or.inr hC

private theorem sympInvTransvect_congr_pm {p : Nat} (hPos : 0 < p)
    {a₁ a₂ b₁ b₂ : Int × Int} (ha : vecEqPM p a₁ a₂) (hb : vecEqPM p b₁ b₂) :
    vecEqPM p (sympInvTransvect a₁.1 a₁.2 b₁.1 b₁.2) (sympInvTransvect a₂.1 a₂.2 b₂.1 b₂.2) := by
  have hCong : ∀ (u₁ v₁ x₁ y₁ u₂ v₂ x₂ y₂ : Int),
      u₁ % (p : Int) = u₂ % (p : Int) → v₁ % (p : Int) = v₂ % (p : Int) →
      x₁ % (p : Int) = x₂ % (p : Int) → y₁ % (p : Int) = y₂ % (p : Int) →
      (sympInvTransvect u₁ v₁ x₁ y₁).1 % (p : Int) = (sympInvTransvect u₂ v₂ x₂ y₂).1 % (p : Int) ∧
      (sympInvTransvect u₁ v₁ x₁ y₁).2 % (p : Int) = (sympInvTransvect u₂ v₂ x₂ y₂).2 % (p : Int) := by
    intro u₁ v₁ x₁ y₁ u₂ v₂ x₂ y₂ hu hv hx hy
    have hw : (x₁ * v₁ - y₁ * u₁) % (p : Int) = (x₂ * v₂ - y₂ * u₂) % (p : Int) :=
      int_emod_sub_congr hPos (int_emod_mul_congr hPos hx hv) (int_emod_mul_congr hPos hy hu)
    exact ⟨int_emod_add_congr hPos hu (int_emod_mul_congr hPos hw hx),
           int_emod_add_congr hPos hv (int_emod_mul_congr hPos hw hy)⟩
  have hNegB : ∀ u v x y : Int,
      sympInvTransvect u v (-x) (-y) = sympInvTransvect u v x y := by
    intro u v x y
    unfold sympInvTransvect
    exact Prod.ext (by ring1) (by ring1)
  have hNegA : ∀ u v x y : Int,
      sympInvTransvect (-u) (-v) x y =
        (-(sympInvTransvect u v x y).1, -(sympInvTransvect u v x y).2) := by
    intro u v x y
    unfold sympInvTransvect
    exact Prod.ext (by ring1) (by ring1)
  rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
  · rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · exact Or.inl (hCong _ _ _ _ _ _ _ _ ha1 ha2 hb1 hb2)
    · have hC := hCong _ _ _ _ _ _ _ _ ha1 ha2 hb1 hb2
      rw [hNegB] at hC; exact Or.inl hC
  · rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · have hC := hCong _ _ _ _ _ _ _ _ ha1 ha2 hb1 hb2
      rw [hNegA] at hC; exact Or.inr hC
    · have hC := hCong _ _ _ _ _ _ _ _ ha1 ha2 hb1 hb2
      rw [hNegB, hNegA] at hC; exact Or.inr hC

private theorem nat_add_le_half_lt {p a b : Nat} (hGe : 3 ≤ p)
    (ha : a ≤ (p - 1) / 2) (hb : b ≤ (p - 1) / 2) : a + b < p := by
  omega0

private theorem nat_div_unique_eq {p r₁ q₁ r₂ q₂ : Nat}
    (hr₁ : r₁ < p) (hr₂ : r₂ < p) (hEq : r₁ + p * q₁ = r₂ + p * q₂) : q₁ = q₂ := by
  cases Nat.decLt q₁ q₂ with
  | isTrue hLt =>
      have hM : p * (q₁ + 1) ≤ p * q₂ := Nat.mul_le_mul_left p hLt
      rw [Nat.mul_succ, Nat.add_comm (p * q₁) p] at hM
      have hLt1 : r₁ + p * q₁ < p + p * q₁ := Nat.add_lt_add_right hr₁ (p * q₁)
      have hLe2 : p + p * q₁ ≤ r₂ + p * q₂ := Nat.le_trans hM (Nat.le_add_left (p * q₂) r₂)
      have hContra : r₁ + p * q₁ < r₂ + p * q₂ := Nat.lt_of_lt_of_le hLt1 hLe2
      rw [hEq] at hContra
      exact False.elim (Nat.lt_irrefl _ hContra)
  | isFalse hNotLt =>
      cases Nat.decLt q₂ q₁ with
      | isTrue hGt =>
          have hM : p * (q₂ + 1) ≤ p * q₁ := Nat.mul_le_mul_left p hGt
          rw [Nat.mul_succ, Nat.add_comm (p * q₂) p] at hM
          have hLt1 : r₂ + p * q₂ < p + p * q₂ := Nat.add_lt_add_right hr₂ (p * q₂)
          have hLe2 : p + p * q₂ ≤ r₁ + p * q₁ := Nat.le_trans hM (Nat.le_add_left (p * q₁) r₁)
          have hContra : r₂ + p * q₂ < r₁ + p * q₁ := Nat.lt_of_lt_of_le hLt1 hLe2
          rw [← hEq] at hContra
          exact False.elim (Nat.lt_irrefl _ hContra)
      | isFalse hNotGt =>
          exact Nat.le_antisymm (Nat.le_of_not_lt hNotGt) (Nat.le_of_not_lt hNotLt)

private theorem nat_odd_sub_mod2 {q d : Nat} (hq : q % 2 = 1) (hd : d ≤ q - 1) :
    (q - 1 - d) % 2 = d % 2 := by
  omega0

private theorem nat_sub_half_bounds {p r : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p)
    (hGt : (p - 1) / 2 < r) (hrLt : r < p) :
    1 ≤ p - r ∧ p - r ≤ (p - 1) / 2 :=
  ⟨by omega0, by omega0⟩

private theorem nat_sub_lt_of_pos {p r : Nat} (hGt : 0 < r) (hrLt : r < p) :
    p - r < p := by
  omega0

private theorem nat_eq_zero_of_lt_and_eq_mul {p s : Nat} {q : Int}
    (hLt : s < p) (hEq : (s : Int) = (p : Int) * q) : s = 0 := by
  cases q with
  | ofNat n =>
      cases n with
      | zero =>
          have h0 : (p : Int) * Int.ofNat 0 = Int.ofNat 0 := by
            change Int.ofNat (p * 0) = Int.ofNat 0
            exact congrArg Int.ofNat (Nat.mul_zero p)
          rw [h0] at hEq
          exact Int.ofNat.inj hEq
      | succ m =>
          have hMul : (p : Int) * Int.ofNat (m + 1) = ((p * (m + 1) : Nat) : Int) :=
            (Int.natCast_mul p (m + 1)).symm
          rw [hMul] at hEq
          have hNat : s = p * (m + 1) := Int.ofNat.inj hEq
          have hLe : p ≤ p * m + p := Nat.le_add_left p (p * m)
          rw [← Nat.mul_succ, ← hNat] at hLe
          exact False.elim (Nat.not_lt_of_ge hLe hLt)
  | negSucc m =>
      have hpPos : 1 ≤ p := Nat.lt_of_le_of_lt (Nat.zero_le s) hLt
      have hMulPos : 1 ≤ p * (m + 1) := Nat.mul_le_mul hpPos (Nat.succ_pos m)
      have hNeg : (p : Int) * Int.negSucc m = Int.negOfNat (p * (m + 1)) := rfl
      rw [hNeg] at hEq
      cases hP : p * (m + 1) with
      | zero =>
          rw [hP] at hMulPos
          exact False.elim (Nat.not_succ_le_zero 0 hMulPos)
      | succ k =>
          rw [hP] at hEq
          exact False.elim (Int.noConfusion hEq)

private theorem nat_mul_lt_of_pos_right {a b c : Nat} (hLt : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have hLe : a + 1 ≤ b := hLt
  have hM := Nat.mul_le_mul_right c hLe
  rw [Nat.succ_mul] at hM
  omega0

private theorem remNat_neg_bounds {p : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p) (x : Int)
    (hGt : (p - 1) / 2 < Int.Division.remNat x p) :
    1 ≤ Int.Division.remNat (-x) p ∧ Int.Division.remNat (-x) p ≤ (p - 1) / 2 := by
  have hPos : 0 < p := by omega0
  let r := Int.Division.remNat x p
  have hrLt : r < p := Int.Division.remNat_lt x hPos
  have hSum : ((-x) + (r : Int)) % (p : Int) = 0 % (p : Int) := by
    have hrCast : (r : Int) = x % (p : Int) := (Int.Division.remNat_cast x hPos).symm
    have hModR : (r : Int) % (p : Int) = x % (p : Int) := by
      rw [hrCast]; exact int_emod_self_emod hPos x
    have hAdd := int_emod_add_congr hPos (rfl : (-x) % (p : Int) = (-x) % (p : Int)) hModR
    rw [hAdd]
    have h0 : -x + x = 0 := by ring1
    rw [h0]
  have hNegEq : (-x) % (p : Int) = ((p - r : Nat) : Int) % (p : Int) := by
    refine (int_emod_eq_iff_exists_mul hPos _ _).mpr ?_
    rcases (int_emod_eq_iff_exists_mul hPos _ _).mp hSum with ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    have hPR : ((p - r : Nat) : Int) = (p : Int) - (r : Int) := nat_sub_cast (Nat.le_of_lt hrLt)
    rw [hPR]
    have h1 : -x - ((p : Int) - (r : Int)) = ((-x) + (r : Int) - 0) - (p : Int) := by ring1
    rw [h1, hk]
    ring1
  have hRPos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hGt
  have hPRLt : p - r < p := nat_sub_lt_of_pos hRPos hrLt
  have hRemEq : Int.Division.remNat (-x) p = p - r := by
    have hC := (remNat_eq_iff_emod_eq hPos (-x) ((p - r : Nat) : Int)).mpr hNegEq
    have hR : Int.Division.remNat ((p - r : Nat) : Int) p = p - r := by
      have h1 := Int.Division.remNat_cast ((p - r : Nat) : Int) hPos
      rw [int_emod_ofNat_lt hPRLt] at h1
      exact (Int.ofNat.inj h1).symm
    exact hC.trans hR
  rw [hRemEq]
  exact nat_sub_half_bounds hp hGe hGt hrLt

private theorem canonVecMod_spec {p : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p) (u v : Int)
    (hNz : ¬ (u % (p : Int) = 0 ∧ v % (p : Int) = 0)) :
    let c := canonVecMod p u v
    c.1 < p ∧ c.2 < p ∧
    ((c.1 = 0 ∧ 1 ≤ c.2 ∧ c.2 ≤ (p - 1) / 2) ∨ (1 ≤ c.1 ∧ c.1 ≤ (p - 1) / 2)) ∧
    vecEqPM p ((c.1 : Int), (c.2 : Int)) (u, v) := by
  have hPos : 0 < p := by omega0
  let k := (p - 1) / 2
  let ur := Int.Division.remNat u p
  let vr := Int.Division.remNat v p
  have hurLt : ur < p := Int.Division.remNat_lt u hPos
  have hvrLt : vr < p := Int.Division.remNat_lt v hPos
  have hurCast : (ur : Int) = u % (p : Int) := (Int.Division.remNat_cast u hPos).symm
  have hvrCast : (vr : Int) = v % (p : Int) := (Int.Division.remNat_cast v hPos).symm
  have hurMod : (ur : Int) % (p : Int) = u % (p : Int) := by
    rw [hurCast]; exact int_emod_self_emod hPos u
  have hvrMod : (vr : Int) % (p : Int) = v % (p : Int) := by
    rw [hvrCast]; exact int_emod_self_emod hPos v
  cases decEq ur 0 with
  | isTrue hu0 =>
      have hvNe0 : vr ≠ 0 := by
        intro hv0
        apply hNz
        refine ⟨?_, ?_⟩
        · rw [← hurCast, hu0]; rfl
        · rw [← hvrCast, hv0]; rfl
      cases Nat.decLe vr k with
      | isTrue hvLe =>
          have hC : canonVecMod p u v = (0, vr) := by
            unfold canonVecMod; dsimp only
            rw [ite_eq_left hu0, ite_eq_left hvLe]
          rw [hC]
          refine ⟨hPos, hvrLt, Or.inl ⟨rfl, by omega0, hvLe⟩, Or.inl ⟨?_, hvrMod⟩⟩
          rw [← hu0]; exact hurMod
      | isFalse hvGt =>
          have hC : canonVecMod p u v = (0, Int.Division.remNat (-v) p) := by
            unfold canonVecMod; dsimp only
            rw [ite_eq_left hu0, ite_eq_right hvGt]
          rw [hC]
          have hB := remNat_neg_bounds hp hGe v (by omega0)
          refine ⟨hPos, Int.Division.remNat_lt (-v) hPos, Or.inl ⟨rfl, hB.1, hB.2⟩, Or.inr ⟨?_, ?_⟩⟩
          · have huZ : u % (p : Int) = 0 := by rw [← hurCast, hu0]; rfl
            have hNeg0 : (-u) % (p : Int) = (-0) % (p : Int) := int_emod_neg_congr hPos huZ
            exact hNeg0.symm
          · dsimp only
            have hrNV : (Int.Division.remNat (-v) p : Int) = (-v) % (p : Int) :=
              (Int.Division.remNat_cast (-v) hPos).symm
            rw [hrNV]
            exact int_emod_self_emod hPos (-v)
  | isFalse huNe0 =>
      cases Nat.decLe ur k with
      | isTrue huLe =>
          have hC : canonVecMod p u v = (ur, vr) := by
            unfold canonVecMod; dsimp only
            rw [ite_eq_right huNe0, ite_eq_left huLe]
          rw [hC]
          exact ⟨hurLt, hvrLt, Or.inr ⟨by omega0, huLe⟩, Or.inl ⟨hurMod, hvrMod⟩⟩
      | isFalse huGt =>
          have hC : canonVecMod p u v =
              (Int.Division.remNat (-u) p, Int.Division.remNat (-v) p) := by
            unfold canonVecMod; dsimp only
            rw [ite_eq_right huNe0, ite_eq_right huGt]
          rw [hC]
          have hB := remNat_neg_bounds hp hGe u (by omega0)
          refine ⟨Int.Division.remNat_lt (-u) hPos, Int.Division.remNat_lt (-v) hPos,
            Or.inr ⟨hB.1, hB.2⟩, Or.inr ⟨?_, ?_⟩⟩
          · dsimp only
            have hrNU : (Int.Division.remNat (-u) p : Int) = (-u) % (p : Int) :=
              (Int.Division.remNat_cast (-u) hPos).symm
            rw [hrNU]
            exact int_emod_self_emod hPos (-u)
          · dsimp only
            have hrNV : (Int.Division.remNat (-v) p : Int) = (-v) % (p : Int) :=
              (Int.Division.remNat_cast (-v) hPos).symm
            rw [hrNV]
            exact int_emod_self_emod hPos (-v)

private theorem mul_add_lt_parabolicSize {p ur vr : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p)
    (hu1 : 1 ≤ ur) (huK : ur ≤ (p - 1) / 2) (hv : vr < p) :
    (p - 1) / 2 + (ur - 1) * p + vr < parabolicClassSize p := by
  let k := (p - 1) / 2
  have hSize : k * (p + 1) = parabolicClassSize p := odd_half_mul_eq hp hGe
  have h1 : (ur - 1) * p + vr < k * p := by
    have hLe : (ur - 1) + 1 ≤ k := by omega0
    have hM := Nat.mul_le_mul_right p hLe
    rw [Nat.succ_mul] at hM
    omega0
  have h2 : k * (p + 1) = k + k * p := by
    rw [Nat.mul_succ, Nat.add_comm]
  omega0

private theorem decode_encode_canon {p : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p)
    (ur vr : Nat) (hvLt : vr < p)
    (hCanon : (ur = 0 ∧ 1 ≤ vr ∧ vr ≤ (p - 1) / 2) ∨ (1 ≤ ur ∧ ur ≤ (p - 1) / 2)) :
    decodeParabolicVec p (encodeParabolicIdx p (parabolicClassSize_pos (Nat.le_trans (by decide : 2 ≤ 3) hGe)) ur vr) =
      ((ur : Int), (vr : Int)) := by
  let k := (p - 1) / 2
  have hPosSize := parabolicClassSize_pos (Nat.le_trans (by decide : 2 ≤ 3) hGe)
  have hSize : k * (p + 1) = parabolicClassSize p := odd_half_mul_eq hp hGe
  rcases hCanon with ⟨hu0, hv1, hvK⟩ | ⟨hu1, huK⟩
  · have hIdxLt : vr - 1 < parabolicClassSize p := by
      have hkLe : k ≤ k * (p + 1) := by
        have h1 : 1 ≤ p + 1 := by omega0
        have := Nat.mul_le_mul_left k h1
        rw [Nat.mul_one] at this; exact this
      omega0
    have hEnc : (encodeParabolicIdx p hPosSize ur vr).val = vr - 1 := by
      unfold encodeParabolicIdx
      dsimp only
      rw [ite_eq_left hu0, dite_eq_left hIdxLt]
    unfold decodeParabolicVec
    dsimp only
    rw [hEnc, ite_eq_left (by omega0 : vr - 1 < k), hu0]
    exact Prod.ext rfl (congrArg Int.ofNat (by omega0))
  · have huNe0 : ur ≠ 0 := by omega0
    have hIdxLt := mul_add_lt_parabolicSize hp hGe hu1 huK hvLt
    have hEnc : (encodeParabolicIdx p hPosSize ur vr).val = k + (ur - 1) * p + vr := by
      unfold encodeParabolicIdx
      dsimp only
      rw [ite_eq_right huNe0, dite_eq_left hIdxLt]
    unfold decodeParabolicVec
    dsimp only
    rw [hEnc, ite_eq_right (by omega0 : ¬ k + (ur - 1) * p + vr < k)]
    have hSub : k + (ur - 1) * p + vr - k = vr + p * (ur - 1) := by
      rw [Nat.mul_comm p (ur - 1)]; omega0
    have hpPos : 0 < p := by omega0
    have hDiv : (vr + p * (ur - 1)) / p = ur - 1 := by
      have hDM := Nat.Division.mod_add_div (vr + p * (ur - 1)) p
      have hMod : (vr + p * (ur - 1)) % p = vr := by
        have hM1 : (vr + (ur - 1) * p) % p = vr % p := by
          have hE := (int_emod_eq_iff_exists_mul hpPos ((vr + (ur - 1) * p : Nat) : Int)
            (vr : Int)).mpr ⟨((ur - 1 : Nat) : Int), by rw [Int.natCast_add, Int.natCast_mul]; ring1⟩
          exact Int.ofNat.inj hE
        rw [Nat.mul_comm p (ur - 1), hM1, Nat.mod_eq_of_lt hvLt]
      rw [hMod] at hDM
      have hMulEq : p * ((vr + p * (ur - 1)) / p) = p * (ur - 1) := by omega0
      have hNotLt : ¬ (vr + p * (ur - 1)) / p < ur - 1 := by
        intro hLt
        have hLe : (vr + p * (ur - 1)) / p + 1 ≤ ur - 1 := hLt
        have hM := Nat.mul_le_mul_left p hLe
        rw [Nat.mul_succ] at hM; omega0
      have hNotGt : ¬ ur - 1 < (vr + p * (ur - 1)) / p := by
        intro hGt
        have hLe : (ur - 1) + 1 ≤ (vr + p * (ur - 1)) / p := hGt
        have hM := Nat.mul_le_mul_left p hLe
        rw [Nat.mul_succ] at hM; omega0
      omega0
    have hMod : (vr + p * (ur - 1)) % p = vr := by
      have hE := (int_emod_eq_iff_exists_mul hpPos ((vr + p * (ur - 1) : Nat) : Int)
        (vr : Int)).mpr ⟨((ur - 1 : Nat) : Int), by rw [Int.natCast_add, Int.natCast_mul]; ring1⟩
      have h1 : (vr + p * (ur - 1)) % p = vr % p := Int.ofNat.inj hE
      exact h1.trans (Nat.mod_eq_of_lt hvLt)
    rw [hSub, hDiv, hMod]
    exact Prod.ext (congrArg Int.ofNat (by omega0)) rfl

private theorem decodeParabolicVec_canon {p : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p)
    (i : Fin (parabolicClassSize p)) :
    let v := decodeParabolicVec p i
    ∃ ur vr : Nat, v = ((ur : Int), (vr : Int)) ∧ vr < p ∧
      ((ur = 0 ∧ 1 ≤ vr ∧ vr ≤ (p - 1) / 2) ∨ (1 ≤ ur ∧ ur ≤ (p - 1) / 2)) := by
  let k := (p - 1) / 2
  have hPos : 0 < p := by omega0
  have hSize : k * (p + 1) = parabolicClassSize p := odd_half_mul_eq hp hGe
  cases Nat.decLt i.val k with
  | isTrue hi =>
      refine ⟨0, i.val + 1, ?_, by omega0, Or.inl ⟨rfl, by omega0, by omega0⟩⟩
      unfold decodeParabolicVec; dsimp only; rw [ite_eq_left hi]
      exact Prod.ext rfl rfl
  | isFalse hi =>
      let r := i.val - k
      have hrLt : r < k * p := by
        have h2 : k * (p + 1) = k + k * p := by rw [Nat.mul_succ, Nat.add_comm]
        have := i.isLt
        omega0
      have hDivLt : r / p < k := by
        cases Nat.decLt (r / p) k with
        | isTrue hLt => exact hLt
        | isFalse hNotLt =>
            have hGeK : k ≤ r / p := by omega0
            have hM := Nat.mul_le_mul_right p hGeK
            have hDM := Nat.Division.mod_add_div r p
            rw [Nat.mul_comm p (r / p)] at hDM
            omega0
      have hDivLe : r / p + 1 ≤ k := Nat.succ_le_of_lt hDivLt
      refine ⟨r / p + 1, r % p, ?_, Nat.mod_lt r hPos, Or.inr ⟨Nat.succ_pos _, hDivLe⟩⟩
      unfold decodeParabolicVec; dsimp only; rw [ite_eq_right hi]

private theorem decode_inj_pm {p : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p)
    {i j : Fin (parabolicClassSize p)}
    (hEq : vecEqPM p (decodeParabolicVec p i) (decodeParabolicVec p j)) :
    i = j := by
  have hPos : 0 < p := by omega0
  let k := (p - 1) / 2
  rcases decodeParabolicVec_canon hp hGe i with ⟨u₁, v₁, hvi, hv1Lt, hc1⟩
  rcases decodeParabolicVec_canon hp hGe j with ⟨u₂, v₂, hvj, hv2Lt, hc2⟩
  rw [hvi, hvj] at hEq
  have hu1Lt : u₁ < p := by rcases hc1 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega0
  have hu2Lt : u₂ < p := by rcases hc2 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega0
  have hPairEq : u₁ = u₂ ∧ v₁ = v₂ := by
    rcases hEq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [int_emod_ofNat_lt hu1Lt, int_emod_ofNat_lt hu2Lt] at hu
      rw [int_emod_ofNat_lt hv1Lt, int_emod_ofNat_lt hv2Lt] at hv
      exact ⟨Int.ofNat.inj hu, Int.ofNat.inj hv⟩
    · exfalso
      have hNegU : ((u₁ + u₂ : Nat) : Int) % (p : Int) = 0 % (p : Int) := by
        have hA := int_emod_add_congr hPos hu
          (rfl : (u₂ : Int) % (p : Int) = (u₂ : Int) % (p : Int))
        have h1 : (-(u₂ : Int)) + (u₂ : Int) = 0 := by ring1
        rw [h1] at hA
        have h2 : ((u₁ + u₂ : Nat) : Int) = (u₁ : Int) + (u₂ : Int) := Int.natCast_add u₁ u₂
        rw [h2]; exact hA
      have hUZero : u₁ = 0 ∧ u₂ = 0 := by
        rcases (int_emod_eq_iff_exists_mul hPos _ _).mp hNegU with ⟨q, hq⟩
        have hu1Le : u₁ ≤ (p - 1) / 2 := by
          rcases hc1 with ⟨h1, _⟩ | ⟨_, h1⟩
          · rw [h1]; exact Nat.zero_le _
          · exact h1
        have hu2Le : u₂ ≤ (p - 1) / 2 := by
          rcases hc2 with ⟨h2, _⟩ | ⟨_, h2⟩
          · rw [h2]; exact Nat.zero_le _
          · exact h2
        have hLtP : u₁ + u₂ < p := nat_add_le_half_lt hGe hu1Le hu2Le
        have hEqZ : ((u₁ + u₂ : Nat) : Int) = (p : Int) * q := by
          have : ((u₁ + u₂ : Nat) : Int) - 0 = ((u₁ + u₂ : Nat) : Int) := by ring1
          rw [← this]; exact hq
        have hSum0 : u₁ + u₂ = 0 := nat_eq_zero_of_lt_and_eq_mul hLtP hEqZ
        exact Nat.eq_zero_of_add_eq_zero hSum0
      have hv1Bounds : 1 ≤ v₁ ∧ v₁ ≤ k := by
        rcases hc1 with ⟨_, h1, h2⟩ | ⟨h1, _⟩
        · exact ⟨h1, h2⟩
        · have h0 := hUZero.1; rw [h0] at h1; exact False.elim (Nat.not_succ_le_zero 0 h1)
      have hv2Bounds : 1 ≤ v₂ ∧ v₂ ≤ k := by
        rcases hc2 with ⟨_, h1, h2⟩ | ⟨h1, _⟩
        · exact ⟨h1, h2⟩
        · have h0 := hUZero.2; rw [h0] at h1; exact False.elim (Nat.not_succ_le_zero 0 h1)
      have hNegV : ((v₁ + v₂ : Nat) : Int) % (p : Int) = 0 % (p : Int) := by
        have hA := int_emod_add_congr hPos hv
          (rfl : (v₂ : Int) % (p : Int) = (v₂ : Int) % (p : Int))
        have h1 : (-(v₂ : Int)) + (v₂ : Int) = 0 := by ring1
        rw [h1] at hA
        have h2 : ((v₁ + v₂ : Nat) : Int) = (v₁ : Int) + (v₂ : Int) := Int.natCast_add v₁ v₂
        rw [h2]; exact hA
      rcases (int_emod_eq_iff_exists_mul hPos _ _).mp hNegV with ⟨q, hq⟩
      have hEqZ : ((v₁ + v₂ : Nat) : Int) = (p : Int) * q := by
        have : ((v₁ + v₂ : Nat) : Int) - 0 = ((v₁ + v₂ : Nat) : Int) := by ring1
        rw [← this]; exact hq
      have hLtP : v₁ + v₂ < p := nat_add_le_half_lt hGe hv1Bounds.2 hv2Bounds.2
      have hSum0 : v₁ + v₂ = 0 := nat_eq_zero_of_lt_and_eq_mul hLtP hEqZ
      have hv10 : v₁ = 0 := (Nat.eq_zero_of_add_eq_zero hSum0).1
      have h1Le : 1 ≤ v₁ := hv1Bounds.1
      rw [hv10] at h1Le
      exact Nat.not_succ_le_zero 0 h1Le
  -- Recover i.val = j.val from (u₁, v₁) = (u₂, v₂)
  have huEq : u₁ = u₂ := hPairEq.1
  have hvEq : v₁ = v₂ := hPairEq.2
  apply Fin.ext
  cases Nat.decLt i.val k with
  | isTrue hi =>
      have h1 : decodeParabolicVec p i = (0, ((i.val + 1 : Nat) : Int)) := by
        unfold decodeParabolicVec; dsimp only; rw [ite_eq_left hi]
      rw [hvi] at h1
      have hu1Z : u₁ = 0 := Int.ofNat.inj (congrArg Prod.fst h1)
      have hv1E : v₁ = i.val + 1 := Int.ofNat.inj (congrArg Prod.snd h1)
      cases Nat.decLt j.val k with
      | isTrue hj =>
          have h2 : decodeParabolicVec p j = (0, ((j.val + 1 : Nat) : Int)) := by
            unfold decodeParabolicVec; dsimp only; rw [ite_eq_left hj]
          rw [hvj] at h2
          have hv2E : v₂ = j.val + 1 := Int.ofNat.inj (congrArg Prod.snd h2)
          rw [hv1E, hv2E] at hvEq
          exact Nat.succ.inj hvEq
      | isFalse hj =>
          have h2 : decodeParabolicVec p j =
              ((((j.val - k) / p + 1 : Nat) : Int), (((j.val - k) % p : Nat) : Int)) := by
            unfold decodeParabolicVec; dsimp only; rw [ite_eq_right hj]
          rw [hvj] at h2
          have hu2E : u₂ = (j.val - k) / p + 1 := Int.ofNat.inj (congrArg Prod.fst h2)
          rw [hu1Z, hu2E] at huEq
          exact False.elim (Nat.noConfusion huEq)
  | isFalse hi =>
      have h1 : decodeParabolicVec p i =
          ((((i.val - k) / p + 1 : Nat) : Int), (((i.val - k) % p : Nat) : Int)) := by
        unfold decodeParabolicVec; dsimp only; rw [ite_eq_right hi]
      rw [hvi] at h1
      have hu1E : u₁ = (i.val - k) / p + 1 := Int.ofNat.inj (congrArg Prod.fst h1)
      have hv1E : v₁ = (i.val - k) % p := Int.ofNat.inj (congrArg Prod.snd h1)
      cases Nat.decLt j.val k with
      | isTrue hj =>
          have h2 : decodeParabolicVec p j = (0, ((j.val + 1 : Nat) : Int)) := by
            unfold decodeParabolicVec; dsimp only; rw [ite_eq_left hj]
          rw [hvj] at h2
          have hu2Z : u₂ = 0 := Int.ofNat.inj (congrArg Prod.fst h2)
          rw [hu1E, hu2Z] at huEq
          exact False.elim (Nat.succ_ne_zero _ huEq)
      | isFalse hj =>
          have h2 : decodeParabolicVec p j =
              ((((j.val - k) / p + 1 : Nat) : Int), (((j.val - k) % p : Nat) : Int)) := by
            unfold decodeParabolicVec; dsimp only; rw [ite_eq_right hj]
          rw [hvj] at h2
          have hu2E : u₂ = (j.val - k) / p + 1 := Int.ofNat.inj (congrArg Prod.fst h2)
          have hv2E : v₂ = (j.val - k) % p := Int.ofNat.inj (congrArg Prod.snd h2)
          have hDMi := Nat.Division.mod_add_div (i.val - k) p
          have hDMj := Nat.Division.mod_add_div (j.val - k) p
          have hDivEq : (i.val - k) / p = (j.val - k) / p := by
            rw [hu1E, hu2E] at huEq; exact Nat.succ.inj huEq
          have hModEq : (i.val - k) % p = (j.val - k) % p := by
            rw [hv1E, hv2E] at hvEq; exact hvEq
          rw [hDivEq, hModEq] at hDMi
          have hSubEq : i.val - k = j.val - k := hDMi.symm.trans hDMj
          have hiGe : k ≤ i.val := Nat.le_of_not_lt hi
          have hjGe : k ≤ j.val := Nat.le_of_not_lt hj
          rw [← Nat.sub_add_cancel hiGe, ← Nat.sub_add_cancel hjGe, hSubEq]

private theorem decodeParabolicVec_nonzero {p : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p)
    (i : Fin (parabolicClassSize p)) :
    ¬ ((decodeParabolicVec p i).1 % (p : Int) = 0 ∧ (decodeParabolicVec p i).2 % (p : Int) = 0) := by
  rcases decodeParabolicVec_canon hp hGe i with ⟨ur, vr, hv, hvLt, hc⟩
  rw [hv]
  have hurLt : ur < p := by rcases hc with ⟨h, _⟩ | ⟨_, h⟩ <;> omega0
  rw [int_emod_ofNat_lt hurLt, int_emod_ofNat_lt hvLt]
  rintro ⟨hu0, hv0⟩
  have hu : ur = 0 := Int.ofNat.inj hu0
  have hv : vr = 0 := Int.ofNat.inj hv0
  rcases hc with ⟨_, h1, _⟩ | ⟨h1, _⟩ <;> omega0

private theorem sympTransvect_nonzero {p : Nat} (hPos : 0 < p) (u v x y : Int)
    (hNz : ¬ (u % (p : Int) = 0 ∧ v % (p : Int) = 0)) :
    ¬ ((sympTransvect u v x y).1 % (p : Int) = 0 ∧ (sympTransvect u v x y).2 % (p : Int) = 0) := by
  rintro ⟨h1, h2⟩
  apply hNz
  have hInv : sympInvTransvect (sympTransvect u v x y).1 (sympTransvect u v x y).2 x y = (u, v) := by
    unfold sympInvTransvect sympTransvect
    exact Prod.ext (by ring1) (by ring1)
  have hC := sympInvTransvect_congr_pm hPos (a₁ := sympTransvect u v x y) (a₂ := (0, 0))
    (b₁ := (x, y)) (b₂ := (x, y)) (Or.inl ⟨h1, h2⟩) (Or.inl ⟨rfl, rfl⟩)
  rw [hInv] at hC
  have hZ : sympInvTransvect 0 0 x y = (0, 0) := by
    unfold sympInvTransvect; exact Prod.ext (by ring1) (by ring1)
  rw [hZ] at hC
  rcases hC with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨hu, hv⟩
  · exact ⟨hu, hv⟩

private theorem sympInvTransvect_nonzero {p : Nat} (hPos : 0 < p) (u v x y : Int)
    (hNz : ¬ (u % (p : Int) = 0 ∧ v % (p : Int) = 0)) :
    ¬ ((sympInvTransvect u v x y).1 % (p : Int) = 0 ∧
       (sympInvTransvect u v x y).2 % (p : Int) = 0) := by
  rintro ⟨h1, h2⟩
  apply hNz
  have hInv : sympTransvect (sympInvTransvect u v x y).1 (sympInvTransvect u v x y).2 x y = (u, v) := by
    unfold sympTransvect sympInvTransvect
    exact Prod.ext (by ring1) (by ring1)
  have hC := sympTransvect_congr_pm hPos (a₁ := sympInvTransvect u v x y) (a₂ := (0, 0))
    (b₁ := (x, y)) (b₂ := (x, y)) (Or.inl ⟨h1, h2⟩) (Or.inl ⟨rfl, rfl⟩)
  rw [hInv] at hC
  have hZ : sympTransvect 0 0 x y = (0, 0) := by
    unfold sympTransvect; exact Prod.ext (by ring1) (by ring1)
  rw [hZ] at hC
  rcases hC with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨hu, hv⟩
  · exact ⟨hu, hv⟩

/-- Right conjugation operation `a ▷ b` on the parabolic `SL₂(ℤ/pℤ)` class of size `(p² - 1) / 2`. -/
@[expose] def parabolicSL2Op (p : Nat) (_hp : p % 2 = 1) (hGe : 3 ≤ p)
    (a b : Fin (parabolicClassSize p)) : Fin (parabolicClassSize p) :=
  let va := decodeParabolicVec p a
  let vb := decodeParabolicVec p b
  let vt := sympTransvect va.1 va.2 vb.1 vb.2
  let c := canonVecMod p vt.1 vt.2
  encodeParabolicIdx p (parabolicClassSize_pos (Nat.le_trans (by decide : 2 ≤ 3) hGe)) c.1 c.2

/-- Inverse right conjugation `a ▷⁻¹ b` on the parabolic `SL₂(ℤ/pℤ)` class. -/
@[expose] def parabolicSL2InvOp (p : Nat) (_hp : p % 2 = 1) (hGe : 3 ≤ p)
    (a b : Fin (parabolicClassSize p)) : Fin (parabolicClassSize p) :=
  let va := decodeParabolicVec p a
  let vb := decodeParabolicVec p b
  let vt := sympInvTransvect va.1 va.2 vb.1 vb.2
  let c := canonVecMod p vt.1 vt.2
  encodeParabolicIdx p (parabolicClassSize_pos (Nat.le_trans (by decide : 2 ≤ 3) hGe)) c.1 c.2

private theorem decode_parabolicSL2Op {p : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p)
    (a b : Fin (parabolicClassSize p)) :
    vecEqPM p (decodeParabolicVec p (parabolicSL2Op p hp hGe a b))
      (sympTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
        (decodeParabolicVec p b).1 (decodeParabolicVec p b).2) := by
  have hPos : 0 < p := by omega0
  have hNz := sympTransvect_nonzero hPos _ _ (decodeParabolicVec p b).1 (decodeParabolicVec p b).2
    (decodeParabolicVec_nonzero hp hGe a)
  have hSpec := canonVecMod_spec hp hGe
    (sympTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
      (decodeParabolicVec p b).1 (decodeParabolicVec p b).2).1
    (sympTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
      (decodeParabolicVec p b).1 (decodeParabolicVec p b).2).2 hNz
  unfold parabolicSL2Op
  dsimp only
  rw [decode_encode_canon hp hGe _ _ hSpec.2.1 hSpec.2.2.1]
  exact hSpec.2.2.2

private theorem decode_parabolicSL2InvOp {p : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p)
    (a b : Fin (parabolicClassSize p)) :
    vecEqPM p (decodeParabolicVec p (parabolicSL2InvOp p hp hGe a b))
      (sympInvTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
        (decodeParabolicVec p b).1 (decodeParabolicVec p b).2) := by
  have hPos : 0 < p := by omega0
  have hNz := sympInvTransvect_nonzero hPos _ _ (decodeParabolicVec p b).1 (decodeParabolicVec p b).2
    (decodeParabolicVec_nonzero hp hGe a)
  have hSpec := canonVecMod_spec hp hGe
    (sympInvTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
      (decodeParabolicVec p b).1 (decodeParabolicVec p b).2).1
    (sympInvTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
      (decodeParabolicVec p b).1 (decodeParabolicVec p b).2).2 hNz
  unfold parabolicSL2InvOp
  dsimp only
  rw [decode_encode_canon hp hGe _ _ hSpec.2.1 hSpec.2.2.1]
  exact hSpec.2.2.2

/-- **Universal parabolic `SL₂(ℤ/pℤ)` conjugation quandle** of order `(p² - 1) / 2` for every odd
modulus `p ≥ 3`, proved constructively and algebraically with zero axioms. -/
@[expose] def parabolicSL2Quandle (p : Nat) (hp : p % 2 = 1) (hGe : 3 ≤ p) :
    FiniteQuandle (parabolicClassSize p) where
  op := parabolicSL2Op p hp hGe
  invOp := parabolicSL2InvOp p hp hGe
  idempotent a := by
    apply decode_inj_pm hp hGe
    have h := decode_parabolicSL2Op hp hGe a a
    have hId : sympTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
        (decodeParabolicVec p a).1 (decodeParabolicVec p a).2 = decodeParabolicVec p a := by
      unfold sympTransvect; exact Prod.ext (by ring1) (by ring1)
    rw [hId] at h; exact h
  inv_right a b := by
    have hPos : 0 < p := by omega0
    apply decode_inj_pm hp hGe
    have h1 := decode_parabolicSL2InvOp hp hGe (parabolicSL2Op p hp hGe a b) b
    have hBRefl : vecEqPM p (decodeParabolicVec p b) (decodeParabolicVec p b) := Or.inl ⟨rfl, rfl⟩
    have h2 := sympInvTransvect_congr_pm hPos (decode_parabolicSL2Op hp hGe a b) hBRefl
    have hCancel : sympInvTransvect
        (sympTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
          (decodeParabolicVec p b).1 (decodeParabolicVec p b).2).1
        (sympTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
          (decodeParabolicVec p b).1 (decodeParabolicVec p b).2).2
        (decodeParabolicVec p b).1 (decodeParabolicVec p b).2 = decodeParabolicVec p a := by
      unfold sympInvTransvect sympTransvect; exact Prod.ext (by ring1) (by ring1)
    rw [hCancel] at h2
    exact vecEqPM_trans hPos h1 h2
  right_inv a b := by
    have hPos : 0 < p := by omega0
    apply decode_inj_pm hp hGe
    have h1 := decode_parabolicSL2Op hp hGe (parabolicSL2InvOp p hp hGe a b) b
    have hBRefl : vecEqPM p (decodeParabolicVec p b) (decodeParabolicVec p b) := Or.inl ⟨rfl, rfl⟩
    have h2 := sympTransvect_congr_pm hPos (decode_parabolicSL2InvOp hp hGe a b) hBRefl
    have hCancel : sympTransvect
        (sympInvTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
          (decodeParabolicVec p b).1 (decodeParabolicVec p b).2).1
        (sympInvTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
          (decodeParabolicVec p b).1 (decodeParabolicVec p b).2).2
        (decodeParabolicVec p b).1 (decodeParabolicVec p b).2 = decodeParabolicVec p a := by
      unfold sympTransvect sympInvTransvect; exact Prod.ext (by ring1) (by ring1)
    rw [hCancel] at h2
    exact vecEqPM_trans hPos h1 h2
  selfDist a b c := by
    have hPos : 0 < p := by omega0
    apply decode_inj_pm hp hGe
    have hL1 := decode_parabolicSL2Op hp hGe (parabolicSL2Op p hp hGe a b) c
    have hCRefl : vecEqPM p (decodeParabolicVec p c) (decodeParabolicVec p c) := Or.inl ⟨rfl, rfl⟩
    have hL2 := sympTransvect_congr_pm hPos (decode_parabolicSL2Op hp hGe a b) hCRefl
    have hL := vecEqPM_trans hPos hL1 hL2
    have hR1 := decode_parabolicSL2Op hp hGe (parabolicSL2Op p hp hGe a c) (parabolicSL2Op p hp hGe b c)
    have hR2 := sympTransvect_congr_pm hPos (decode_parabolicSL2Op hp hGe a c)
      (decode_parabolicSL2Op hp hGe b c)
    have hR := vecEqPM_trans hPos hR1 hR2
    have hAlg :
        sympTransvect
          (sympTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
            (decodeParabolicVec p b).1 (decodeParabolicVec p b).2).1
          (sympTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
            (decodeParabolicVec p b).1 (decodeParabolicVec p b).2).2
          (decodeParabolicVec p c).1 (decodeParabolicVec p c).2 =
        sympTransvect
          (sympTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
            (decodeParabolicVec p c).1 (decodeParabolicVec p c).2).1
          (sympTransvect (decodeParabolicVec p a).1 (decodeParabolicVec p a).2
            (decodeParabolicVec p c).1 (decodeParabolicVec p c).2).2
          (sympTransvect (decodeParabolicVec p b).1 (decodeParabolicVec p b).2
            (decodeParabolicVec p c).1 (decodeParabolicVec p c).2).1
          (sympTransvect (decodeParabolicVec p b).1 (decodeParabolicVec p b).2
            (decodeParabolicVec p c).1 (decodeParabolicVec p c).2).2 := by
      unfold sympTransvect
      exact Prod.ext (by ring1) (by ring1)
    rw [hAlg] at hL
    exact vecEqPM_trans hPos hL (vecEqPM_symm hPos hR)

/-- Realize an element of `parabolicSL2Quandle p hp hGe` as an explicit parabolic matrix in
`SL₂(ℤ/pℤ)`. -/
@[expose] def parabolicSL2Mat {p : Nat} (hPos : 0 < p)
    (a : Fin (parabolicClassSize p)) : Mat2 (ModP p hPos) :=
  let v := decodeParabolicVec p a
  parabolicVecToMat hPos v.1 v.2

/-- Every realized matrix `parabolicSL2Mat hPos a` has determinant `1`. -/
theorem parabolicSL2Mat_det {p : Nat} (hPos : 0 < p) (a : Fin (parabolicClassSize p)) :
    (parabolicSL2Mat hPos a).determinant = 1 :=
  parabolicVecToMat_det hPos (decodeParabolicVec p a).1 (decodeParabolicVec p a).2

/-- Every realized matrix `parabolicSL2Mat hPos a` has trace `2`. -/
theorem parabolicSL2Mat_tr {p : Nat} (hPos : 0 < p) (a : Fin (parabolicClassSize p)) :
    (parabolicSL2Mat hPos a).trace = 1 + 1 :=
  parabolicVecToMat_tr hPos (decodeParabolicVec p a).1 (decodeParabolicVec p a).2

private theorem parabolicVecToMat_eq_of_vecEqPM {p : Nat} (hPos : 0 < p)
    {x y : Int × Int} (hxy : vecEqPM p x y) :
    parabolicVecToMat hPos x.1 x.2 = parabolicVecToMat hPos y.1 y.2 := by
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · unfold parabolicVecToMat
    apply Mat2.ext
    · exact ModP.ofInt_eq_of_emod hPos (int_emod_sub_congr hPos rfl (int_emod_mul_congr hPos h1 h2))
    · exact ModP.ofInt_eq_of_emod hPos (int_emod_mul_congr hPos h1 h1)
    · exact ModP.ofInt_eq_of_emod hPos (int_emod_neg_congr hPos (int_emod_mul_congr hPos h2 h2))
    · exact ModP.ofInt_eq_of_emod hPos (int_emod_add_congr hPos rfl (int_emod_mul_congr hPos h1 h2))
  · rw [← parabolicVecToMat_neg hPos y.1 y.2]
    unfold parabolicVecToMat
    apply Mat2.ext
    · exact ModP.ofInt_eq_of_emod hPos (int_emod_sub_congr hPos rfl (int_emod_mul_congr hPos h1 h2))
    · exact ModP.ofInt_eq_of_emod hPos (int_emod_mul_congr hPos h1 h1)
    · exact ModP.ofInt_eq_of_emod hPos (int_emod_neg_congr hPos (int_emod_mul_congr hPos h2 h2))
    · exact ModP.ofInt_eq_of_emod hPos (int_emod_add_congr hPos rfl (int_emod_mul_congr hPos h1 h2))

/-- Exact quandle-to-`SL₂(ℤ/pℤ)` conjugation homomorphism:
`M(a ▷ b) = M(b)⁻¹ · M(a) · M(b)`. -/
theorem parabolicSL2Mat_op {p : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p)
    (a b : Fin (parabolicClassSize p)) :
    parabolicSL2Mat (by omega0 : 0 < p) (parabolicSL2Op p hp hGe a b) =
      Mat2.conj (parabolicSL2Mat (by omega0 : 0 < p) a) (parabolicSL2Mat (by omega0 : 0 < p) b) :=
  (parabolicVecToMat_eq_of_vecEqPM (by omega0 : 0 < p) (decode_parabolicSL2Op hp hGe a b)).trans
    (parabolicVecToMat_transvect (by omega0 : 0 < p) _ _ _ _)

/-- Exact inverse quandle-to-`SL₂(ℤ/pℤ)` conjugation homomorphism:
`M(a ▷⁻¹ b) = M(b) · M(a) · M(b)⁻¹`. -/
theorem parabolicSL2Mat_invOp {p : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p)
    (a b : Fin (parabolicClassSize p)) :
    parabolicSL2Mat (by omega0 : 0 < p) (parabolicSL2InvOp p hp hGe a b) =
      Mat2.invConj (parabolicSL2Mat (by omega0 : 0 < p) a) (parabolicSL2Mat (by omega0 : 0 < p) b) :=
  (parabolicVecToMat_eq_of_vecEqPM (by omega0 : 0 < p) (decode_parabolicSL2InvOp hp hGe a b)).trans
    (parabolicVecToMat_invTransvect (by omega0 : 0 < p) _ _ _ _)

private theorem emod_eq_of_ofInt_eq {p : Nat} (hPos : 0 < p) {x y : Int}
    (h : ModP.ofInt hPos x = ModP.ofInt hPos y) : x % (p : Int) = y % (p : Int) :=
  (remNat_eq_iff_emod_eq hPos x y).mp (congrArg ModP.val h)

private theorem emod_eq_of_sub_emod_zero {p : Nat} (hPos : 0 < p) {x y : Int}
    (h : (x - y) % (p : Int) = 0) : x % (p : Int) = y % (p : Int) :=
  (int_emod_eq_iff_exists_mul hPos x y).mpr (by
    rcases (int_emod_eq_iff_exists_mul hPos (x - y) 0).mp h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hEq : x - y = (x - y) - 0 := by ring1
    rw [hEq, hk])

private theorem emod_sub_zero_of_eq {p : Nat} (hPos : 0 < p) {x y : Int}
    (h : x % (p : Int) = y % (p : Int)) : (x - y) % (p : Int) = 0 :=
  (int_emod_eq_iff_exists_mul hPos (x - y) 0).mpr (by
    rcases (int_emod_eq_iff_exists_mul hPos x y).mp h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hEq : (x - y) - 0 = x - y := by ring1
    rw [hEq, hk])

/-- For every odd prime modulus `p ≥ 3` (characterized by the integral-domain property
`p ∣ a · b → p ∣ a ∨ p ∣ b`), every element of `parabolicSL2Quandle` maps to a genuine
non-identity parabolic matrix `isParabolic` in `SL₂(𝔽_p)`. -/
theorem parabolicSL2Mat_isParabolic {p : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p)
    (hDom : ∀ a b : Int, (a * b) % (p : Int) = 0 → a % (p : Int) = 0 ∨ b % (p : Int) = 0)
    (a : Fin (parabolicClassSize p)) :
    Mat2.isParabolic (parabolicSL2Mat (by omega0 : 0 < p) a) := by
  have hPos : 0 < p := by omega0
  refine ⟨parabolicSL2Mat_det hPos a, parabolicSL2Mat_tr hPos a, ?_⟩
  intro hId
  let u := (decodeParabolicVec p a).1
  let v := (decodeParabolicVec p a).2
  have hb : ModP.ofInt hPos (u * u) = ModP.ofInt hPos 0 :=
    (congrArg Matrix2.b hId).trans (ModP.ofInt_zero hPos).symm
  have hc : ModP.ofInt hPos (-(v * v)) = ModP.ofInt hPos 0 :=
    (congrArg Matrix2.c hId).trans (ModP.ofInt_zero hPos).symm
  have hu2 : (u * u) % (p : Int) = 0 := emod_eq_of_ofInt_eq hPos hb
  have hv2Neg : (-(v * v)) % (p : Int) = 0 := emod_eq_of_ofInt_eq hPos hc
  have hv2 : (v * v) % (p : Int) = 0 := by
    have hv2Neg' : (-(v * v)) % (p : Int) = (0 : Int) % (p : Int) := hv2Neg
    have hN := int_emod_neg_congr hPos hv2Neg'
    have h1 : -(-(v * v)) = v * v := by ring1
    have h0 : (-0 : Int) % (p : Int) = 0 := rfl
    rw [h1, h0] at hN; exact hN
  have hu0 : u % (p : Int) = 0 := by rcases hDom u u hu2 with h | h <;> exact h
  have hv0 : v % (p : Int) = 0 := by rcases hDom v v hv2 with h | h <;> exact h
  exact decodeParabolicVec_nonzero hp hGe a ⟨hu0, hv0⟩

/-- For every odd prime modulus `p ≥ 3`, the realization `parabolicSL2Mat` from
`parabolicSL2Quandle` into `SL₂(𝔽_p)` is **injective** (an exact embedding of the quandle as a
conjugacy class of size `(p² - 1) / 2` in `SL₂(𝔽_p)`). -/
theorem parabolicSL2Mat_injective {p : Nat} (hp : p % 2 = 1) (hGe : 3 ≤ p)
    (hDom : ∀ a b : Int, (a * b) % (p : Int) = 0 → a % (p : Int) = 0 ∨ b % (p : Int) = 0)
    {a b : Fin (parabolicClassSize p)}
    (hEq : parabolicSL2Mat (by omega0 : 0 < p) a = parabolicSL2Mat (by omega0 : 0 < p) b) :
    a = b := by
  have hPos : 0 < p := by omega0
  let u₁ := (decodeParabolicVec p a).1
  let v₁ := (decodeParabolicVec p a).2
  let u₂ := (decodeParabolicVec p b).1
  let v₂ := (decodeParabolicVec p b).2
  have hA : (1 - u₁ * v₁) % (p : Int) = (1 - u₂ * v₂) % (p : Int) :=
    emod_eq_of_ofInt_eq hPos (congrArg Matrix2.a hEq)
  have hB : (u₁ * u₁) % (p : Int) = (u₂ * u₂) % (p : Int) :=
    emod_eq_of_ofInt_eq hPos (congrArg Matrix2.b hEq)
  have hC : (-(v₁ * v₁)) % (p : Int) = (-(v₂ * v₂)) % (p : Int) :=
    emod_eq_of_ofInt_eq hPos (congrArg Matrix2.c hEq)
  have hVsq : (v₁ * v₁) % (p : Int) = (v₂ * v₂) % (p : Int) := by
    have hN := int_emod_neg_congr hPos hC
    have h1 : -(-(v₁ * v₁)) = v₁ * v₁ := by ring1
    have h2 : -(-(v₂ * v₂)) = v₂ * v₂ := by ring1
    rw [h1, h2] at hN; exact hN
  have hUV : (u₁ * v₁) % (p : Int) = (u₂ * v₂) % (p : Int) := by
    have hSub := int_emod_sub_congr hPos (rfl : (1 : Int) % (p : Int) = 1 % (p : Int)) hA
    have h1 : 1 - (1 - u₁ * v₁) = u₁ * v₁ := by ring1
    have h2 : 1 - (1 - u₂ * v₂) = u₂ * v₂ := by ring1
    rw [h1, h2] at hSub; exact hSub
  have hUpm : u₁ % (p : Int) = u₂ % (p : Int) ∨ u₁ % (p : Int) = (-u₂) % (p : Int) := by
    have hDiff : ((u₁ - u₂) * (u₁ + u₂)) % (p : Int) = 0 := by
      have hF : (u₁ - u₂) * (u₁ + u₂) = u₁ * u₁ - u₂ * u₂ := by ring1
      rw [hF]; exact emod_sub_zero_of_eq hPos hB
    rcases hDom _ _ hDiff with h1 | h2
    · exact Or.inl (emod_eq_of_sub_emod_zero hPos h1)
    · refine Or.inr (emod_eq_of_sub_emod_zero hPos ?_)
      have hE : u₁ - -u₂ = u₁ + u₂ := by ring1
      rw [hE]; exact h2
  have hVpm : v₁ % (p : Int) = v₂ % (p : Int) ∨ v₁ % (p : Int) = (-v₂) % (p : Int) := by
    have hDiff : ((v₁ - v₂) * (v₁ + v₂)) % (p : Int) = 0 := by
      have hF : (v₁ - v₂) * (v₁ + v₂) = v₁ * v₁ - v₂ * v₂ := by ring1
      rw [hF]; exact emod_sub_zero_of_eq hPos hVsq
    rcases hDom _ _ hDiff with h1 | h2
    · exact Or.inl (emod_eq_of_sub_emod_zero hPos h1)
    · refine Or.inr (emod_eq_of_sub_emod_zero hPos ?_)
      have hE : v₁ - -v₂ = v₁ + v₂ := by ring1
      rw [hE]; exact h2
  have h2Ne : (2 : Int) % (p : Int) ≠ 0 := by
    have h2Lt : (2 : Nat) < p := by omega0
    change ((2 : Nat) : Int) % (p : Int) ≠ 0
    rw [int_emod_ofNat_lt h2Lt]; decide
  have hNeg0 : (-0 : Int) % (p : Int) = 0 := rfl
  apply decode_inj_pm hp hGe
  rcases hUpm with huP | huM
  · rcases hVpm with hvP | hvM
    · exact Or.inl ⟨huP, hvP⟩
    · have hProd : (2 * (u₂ * v₂)) % (p : Int) = 0 := by
        have hM := int_emod_mul_congr hPos huP hvM
        have hEq1 : (u₂ * -v₂) % (p : Int) = (u₂ * v₂) % (p : Int) := hM.symm.trans hUV
        have hSub := emod_sub_zero_of_eq hPos hEq1.symm
        have hF : u₂ * v₂ - u₂ * -v₂ = 2 * (u₂ * v₂) := by ring1
        rw [hF] at hSub; exact hSub
      have hUV0 : (u₂ * v₂) % (p : Int) = 0 := by
        rcases hDom 2 (u₂ * v₂) hProd with h20 | h0
        · exact False.elim (h2Ne h20)
        · exact h0
      rcases hDom u₂ v₂ hUV0 with hu20 | hv20
      · have hNegU2 : (-u₂) % (p : Int) = 0 := (int_emod_neg_congr hPos hu20).trans hNeg0
        exact Or.inr ⟨huP.trans (hu20.trans hNegU2.symm), hvM⟩
      · have hNegV2 : (-v₂) % (p : Int) = 0 := (int_emod_neg_congr hPos hv20).trans hNeg0
        exact Or.inl ⟨huP, hvM.trans (hNegV2.trans hv20.symm)⟩
  · rcases hVpm with hvP | hvM
    · have hProd : (2 * (u₂ * v₂)) % (p : Int) = 0 := by
        have hM := int_emod_mul_congr hPos huM hvP
        have hEq1 : ((-u₂) * v₂) % (p : Int) = (u₂ * v₂) % (p : Int) := hM.symm.trans hUV
        have hSub := emod_sub_zero_of_eq hPos hEq1.symm
        have hF : u₂ * v₂ - (-u₂) * v₂ = 2 * (u₂ * v₂) := by ring1
        rw [hF] at hSub; exact hSub
      have hUV0 : (u₂ * v₂) % (p : Int) = 0 := by
        rcases hDom 2 (u₂ * v₂) hProd with h20 | h0
        · exact False.elim (h2Ne h20)
        · exact h0
      rcases hDom u₂ v₂ hUV0 with hu20 | hv20
      · have hNegU2 : (-u₂) % (p : Int) = 0 := (int_emod_neg_congr hPos hu20).trans hNeg0
        exact Or.inl ⟨huM.trans (hNegU2.trans hu20.symm), hvP⟩
      · have hNegV2 : (-v₂) % (p : Int) = 0 := (int_emod_neg_congr hPos hv20).trans hNeg0
        exact Or.inr ⟨huM, hvP.trans (hv20.trans hNegV2.symm)⟩
    · exact Or.inr ⟨huM, hvM⟩

/-- Exact count of parabolic `SL₂(ℤ/pℤ)` Wirtinger representations of a braid closure `c`
(meridians mapped into the parabolic conjugacy class of `[[1, 1], [0, 1]]`). -/
@[expose] def parabolicSL2Count (p : Nat) (hp : p % 2 = 1) (hGe : 3 ≤ p) (c : Closure) : Nat :=
  coloringCount (parabolicSL2Quandle p hp hGe) c

/-- **Full Markov invariance** of parabolic `SL₂(ℤ/pℤ)` representation counts for every odd
modulus `p ≥ 3`. -/
theorem parabolicSL2Count_markov (p : Nat) (hp : p % 2 = 1) (hGe : 3 ≤ p)
    {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    parabolicSL2Count p hp hGe c₁ = parabolicSL2Count p hp hGe c₂ :=
  coloringCount_markov (parabolicSL2Quandle p hp hGe) hEq

/-- Constructive non-equivalence certificate from distinct parabolic `SL₂(ℤ/pℤ)` counts. -/
theorem not_markovEquivalent_of_parabolicSL2Count_ne (p : Nat) (hp : p % 2 = 1) (hGe : 3 ≤ p)
    {c₁ c₂ : Closure} (hNe : parabolicSL2Count p hp hGe c₁ ≠ parabolicSL2Count p hp hGe c₂) :
    ¬ Markov.Equivalent c₁ c₂ :=
  fun hEq => hNe (parabolicSL2Count_markov p hp hGe hEq)

/-- Parabolic `SL₂(𝔽₃)` conjugation quandle (size 4). -/
@[expose] def parabolicSL2Quandle3 : FiniteQuandle 4 :=
  parabolicSL2Quandle 3 (by decide) (by decide)

/-- Parabolic `SL₂(𝔽₅)` conjugation quandle (size 12). -/
@[expose] def parabolicSL2Quandle5 : FiniteQuandle 12 :=
  parabolicSL2Quandle 5 (by decide) (by decide)

/-- Parabolic `SL₂(𝔽₇)` conjugation quandle (size 24). -/
@[expose] def parabolicSL2Quandle7 : FiniteQuandle 24 :=
  parabolicSL2Quandle 7 (by decide) (by decide)

/-- Structural list lookup with default fallback for cached quandle tables. -/
@[expose] def listGetD {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: rest, k + 1 => listGetD d rest k

/-- Cached 12×12 table lookup for `parabolicSL2Quandle5`. -/
@[expose] def tableAt12 (tbl : List (List Nat)) (a b : Fin 12) : Fin 12 :=
  let v := listGetD 0 (listGetD [] tbl a.val) b.val
  if hv : v < 12 then ⟨v, hv⟩ else ⟨0, by decide⟩

/-- Cached right conjugation table for `parabolicSL2Quandle5` (`SL₂(𝔽₅)`). -/
@[expose] def parabolicSL2Op5Table : List (List Nat) :=
  [[0, 0, 6, 2, 3, 4, 5, 3, 6, 4, 2, 5],
   [1, 1, 10, 7, 9, 11, 8, 9, 10, 11, 7, 8],
   [3, 6, 2, 8, 8, 3, 0, 2, 11, 0, 11, 6],
   [4, 2, 0, 3, 10, 10, 4, 8, 2, 3, 8, 0],
   [5, 3, 5, 0, 4, 7, 7, 10, 0, 10, 3, 4],
   [6, 4, 9, 6, 0, 5, 9, 4, 5, 7, 0, 7],
   [2, 5, 11, 11, 2, 0, 6, 0, 9, 5, 6, 9],
   [9, 10, 7, 5, 5, 9, 1, 7, 4, 1, 4, 10],
   [10, 11, 3, 10, 1, 8, 3, 11, 8, 2, 1, 2],
   [11, 7, 1, 9, 6, 6, 11, 5, 7, 9, 5, 1],
   [7, 8, 4, 4, 7, 1, 10, 1, 3, 8, 10, 3],
   [8, 9, 8, 1, 11, 2, 2, 6, 1, 6, 9, 11]]

/-- Cached inverse conjugation table for `parabolicSL2Quandle5` (`SL₂(𝔽₅)`). -/
@[expose] def parabolicSL2InvOp5Table : List (List Nat) :=
  [[0, 0, 3, 4, 5, 6, 2, 6, 4, 2, 5, 3],
   [1, 1, 9, 11, 8, 10, 7, 10, 11, 7, 8, 9],
   [6, 3, 2, 0, 6, 11, 11, 2, 3, 8, 0, 8],
   [2, 4, 8, 3, 0, 2, 8, 0, 10, 3, 4, 10],
   [3, 5, 10, 10, 4, 0, 3, 5, 7, 0, 7, 4],
   [4, 6, 4, 7, 7, 5, 0, 9, 5, 6, 9, 0],
   [5, 2, 0, 5, 9, 9, 6, 11, 0, 11, 6, 2],
   [10, 9, 7, 1, 10, 4, 4, 7, 9, 5, 1, 5],
   [11, 10, 11, 2, 2, 8, 1, 3, 8, 10, 3, 1],
   [7, 11, 5, 9, 1, 7, 5, 1, 6, 9, 11, 6],
   [8, 7, 1, 8, 3, 3, 10, 4, 1, 4, 10, 7],
   [9, 8, 6, 6, 11, 1, 9, 8, 2, 1, 2, 11]]

/-- Certified pointwise agreement of `parabolicSL2Op5Table` with `parabolicSL2Quandle5.op`. -/
theorem tableAt12_op5_eq :
    ∀ a b : Fin 12, tableAt12 parabolicSL2Op5Table a b = parabolicSL2Quandle5.op a b := by
  decide +kernel

/-- Certified pointwise agreement of `parabolicSL2InvOp5Table` with `parabolicSL2Quandle5.invOp`. -/
theorem tableAt12_invOp5_eq :
    ∀ a b : Fin 12, tableAt12 parabolicSL2InvOp5Table a b = parabolicSL2Quandle5.invOp a b := by
  decide +kernel

/-- Cached table realization of `parabolicSL2Quandle5` (`SL₂(𝔽₅)`), with axioms transported
directly from the algebraic construction `parabolicSL2Quandle5`. -/
@[expose] def parabolicSL2Quandle5Cached : FiniteQuandle 12 where
  op a b := tableAt12 parabolicSL2Op5Table a b
  invOp a b := tableAt12 parabolicSL2InvOp5Table a b
  idempotent a := (tableAt12_op5_eq a a).trans (parabolicSL2Quandle5.idempotent a)
  inv_right a b := by
    rw [tableAt12_op5_eq, tableAt12_invOp5_eq]; exact parabolicSL2Quandle5.inv_right a b
  right_inv a b := by
    rw [tableAt12_invOp5_eq, tableAt12_op5_eq]; exact parabolicSL2Quandle5.right_inv a b
  selfDist a b c := by
    rw [tableAt12_op5_eq, tableAt12_op5_eq, tableAt12_op5_eq, tableAt12_op5_eq, tableAt12_op5_eq]
    exact parabolicSL2Quandle5.selfDist a b c

private theorem coloringCount_eq_of_op_eq {m : Nat} (Q₁ Q₂ : FiniteQuandle m)
    (hOp : ∀ a b : Fin m, Q₁.op a b = Q₂.op a b)
    (hInv : ∀ a b : Fin m, Q₁.invOp a b = Q₂.invOp a b) (c : Closure) :
    coloringCount Q₁ c = coloringCount Q₂ c := by
  have hGen : ∀ {strands : Nat} (g : Generator strands) (v₁ v₂ : Fin strands → Fin m),
      (∀ i, v₁ i = v₂ i) → ∀ i, actGenerator Q₁ g v₁ i = actGenerator Q₂ g v₂ i := by
    intro strands g v₁ v₂ hv i
    unfold actGenerator
    cases g.sign with
    | positive =>
        dsimp only
        cases decEq i g.left with
        | isTrue hL =>
            rw [ite_eq_left hL, ite_eq_left hL, hv g.right, hv g.left, hOp]
        | isFalse hL =>
            rw [ite_eq_right hL, ite_eq_right hL]
            cases decEq i g.right with
            | isTrue hR => rw [ite_eq_left hR, ite_eq_left hR, hv g.left]
            | isFalse hR => rw [ite_eq_right hR, ite_eq_right hR, hv i]
    | negative =>
        dsimp only
        cases decEq i g.left with
        | isTrue hL => rw [ite_eq_left hL, ite_eq_left hL, hv g.right]
        | isFalse hL =>
            rw [ite_eq_right hL, ite_eq_right hL]
            cases decEq i g.right with
            | isTrue hR => rw [ite_eq_left hR, ite_eq_left hR, hv g.left, hv g.right, hInv]
            | isFalse hR => rw [ite_eq_right hR, ite_eq_right hR, hv i]
  have hWord : ∀ {strands : Nat} (w : Word strands) (v₁ v₂ : Fin strands → Fin m),
      (∀ i, v₁ i = v₂ i) → ∀ i, actWord Q₁ w v₁ i = actWord Q₂ w v₂ i := by
    intro strands w
    induction w with
    | nil => intro v₁ v₂ hv i; exact hv i
    | cons g rest ih =>
        intro v₁ v₂ hv i
        exact ih (actGenerator Q₁ g v₁) (actGenerator Q₂ g v₂) (hGen g v₁ v₂ hv) i
  have hFix : ∀ (v : Fin c.strands → Fin m),
      isFixedTuple Q₁ c.word v = isFixedTuple Q₂ c.word v := by
    intro v
    have hGo : ∀ k : Nat, isFixedTuple.go Q₁ c.word v k = isFixedTuple.go Q₂ c.word v k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          unfold isFixedTuple.go
          cases Nat.decLt k c.strands with
          | isTrue hk =>
              rw [dite_eq_left hk, dite_eq_left hk, ih]
              have hEq : actWord Q₁ c.word v ⟨k, hk⟩ = actWord Q₂ c.word v ⟨k, hk⟩ :=
                hWord c.word v v (fun _ => rfl) ⟨k, hk⟩
              rw [hEq]
          | isFalse hk =>
              rw [dite_eq_right hk, dite_eq_right hk, ih]
    exact hGo c.strands
  unfold coloringCount
  exact countPred_eq_of_bijection
    (fun k hk => ⟨k, (hFix (decodeTuple c.strands k)).symm.trans hk⟩)
    (fun k hk => ⟨k, (hFix (decodeTuple c.strands k)).trans hk⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Certified cache equality for parabolic `SL₂(𝔽₅)` representation counts:
`parabolicSL2Count 5 _ _ c = coloringCount parabolicSL2Quandle5Cached c`. -/
theorem parabolicSL2Count_five_eq_cached (c : Closure) :
    parabolicSL2Count 5 (by decide) (by decide) c = coloringCount parabolicSL2Quandle5Cached c :=
  coloringCount_eq_of_op_eq parabolicSL2Quandle5 parabolicSL2Quandle5Cached
    (fun a b => (tableAt12_op5_eq a b).symm) (fun a b => (tableAt12_invOp5_eq a b).symm) c

/-! ## Exact univariate integer polynomials `IntPoly` and universal 2-bridge Riley polynomials -/

/-- Little-endian univariate integer polynomial `[c₀, c₁, ..., c_d]` representing `∑ c_k y^k`. -/
abbrev IntPoly := List Int

namespace IntPoly

/-- Remove trailing zero coefficients from an `IntPoly`. -/
@[expose] def trim : IntPoly → IntPoly
  | [] => []
  | c :: rest =>
      let r := trim rest
      match r with
      | [] => if c = 0 then [] else [c]
      | _ => c :: r

/-- Constant integer polynomial `c`. -/
@[expose] def const (c : Int) : IntPoly :=
  if c = 0 then [] else [c]

/-- Indeterminate `y = [0, 1]`. -/
@[expose] def varY : IntPoly := [0, 1]

/-- Negate all coefficients. -/
@[expose] def neg : IntPoly → IntPoly
  | [] => []
  | c :: rest => (-c) :: neg rest

/-- Coefficientwise addition of `IntPoly`. -/
@[expose] def add : IntPoly → IntPoly → IntPoly
  | [], q => q
  | p, [] => p
  | a :: pa, b :: pb => (a + b) :: add pa pb

/-- Coefficientwise subtraction of `IntPoly`. -/
@[expose] def sub (p q : IntPoly) : IntPoly :=
  trim (add p (neg q))

/-- Scale an `IntPoly` by an integer `s`. -/
@[expose] def scale (s : Int) : IntPoly → IntPoly
  | [] => []
  | c :: rest => (s * c) :: scale s rest

/-- Multiplication of two `IntPoly`s. -/
@[expose] def mul : IntPoly → IntPoly → IntPoly
  | [], _ => []
  | c :: rest, q => add (scale c q) (0 :: mul rest q)

/-- Structural natural-number cast into any commutative ring `R` (zero-axiom). -/
@[expose] def castNat {R : Type} [CommRing R] : Nat → R
  | 0 => 0
  | n + 1 => castNat n + 1

/-- Structural integer cast into any commutative ring `R` (zero-axiom). -/
@[expose] def castInt {R : Type} [CommRing R] : Int → R
  | Int.ofNat n => castNat n
  | Int.negSucc n => -(castNat (n + 1))

private theorem castNat_add {R : Type} [CommRing R] (a b : Nat) :
    (castNat (a + b) : R) = castNat a + castNat b := by
  induction b with
  | zero =>
      change (castNat a : R) = castNat a + 0; ring1
  | succ b ih =>
      change (castNat (a + b) : R) + 1 = castNat a + (castNat b + 1)
      rw [ih]; ring1

private theorem castNat_mul {R : Type} [CommRing R] (a b : Nat) :
    (castNat (a * b) : R) = castNat a * castNat b := by
  induction b with
  | zero =>
      change (0 : R) = castNat a * 0; ring1
  | succ b ih =>
      rw [Nat.mul_succ, castNat_add, ih]
      change (castNat a : R) * castNat b + castNat a = castNat a * (castNat b + 1)
      ring1

private theorem castInt_zero {R : Type} [CommRing R] : (castInt 0 : R) = 0 := rfl

private theorem castInt_one {R : Type} [CommRing R] : (castInt 1 : R) = 1 := by
  change (0 : R) + 1 = 1; ring1

private theorem castInt_neg {R : Type} [CommRing R] (a : Int) :
    (castInt (-a) : R) = -castInt a := by
  cases a with
  | ofNat n =>
      cases n with
      | zero => change (0 : R) = -(0 : R); ring1
      | succ m => rfl
  | negSucc m =>
      change (castNat (m + 1) : R) = -(-(castNat (m + 1)))
      ring1

private theorem castInt_subNatNat {R : Type} [CommRing R] (m n : Nat) :
    (castInt (Int.subNatNat m n) : R) = castNat m - castNat n := by
  cases Nat.decLe n m with
  | isTrue hLe =>
      have hSub : Int.subNatNat m n = Int.ofNat (m - n) := Int.Arithmetic.subNatNat_of_le hLe
      rw [hSub]
      have hAdd : (m - n) + n = m := Nat.sub_add_cancel hLe
      have hC := congrArg (castNat (R := R)) hAdd
      rw [castNat_add] at hC
      change (castNat (m - n) : R) = castNat m - castNat n
      rw [← hC]; ring1
  | isFalse hGt =>
      have hLt : m < n := by omega0
      have hSub : Int.subNatNat m n = Int.negSucc (n - m - 1) := by
        unfold Int.subNatNat
        have hNz : n - m ≠ 0 := by omega0
        cases hEq : n - m with
        | zero => exact False.elim (hNz hEq)
        | succ k => rfl
      rw [hSub]
      have hAdd : (n - m - 1 + 1) + m = n := by omega0
      have hC := congrArg (castNat (R := R)) hAdd
      rw [castNat_add] at hC
      change -(castNat (n - m - 1 + 1) : R) = castNat m - castNat n
      rw [← hC]; ring1

private theorem castInt_add {R : Type} [CommRing R] (a b : Int) :
    (castInt (a + b) : R) = castInt a + castInt b := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change (castNat (m + n) : R) = castNat m + castNat n
          exact castNat_add m n
      | negSucc n =>
          change (castInt (Int.subNatNat m (n + 1)) : R) = castNat m + -(castNat (n + 1))
          rw [castInt_subNatNat]; ring1
  | negSucc m =>
      cases b with
      | ofNat n =>
          change (castInt (Int.subNatNat n (m + 1)) : R) = -(castNat (m + 1)) + castNat n
          rw [castInt_subNatNat]; ring1
      | negSucc n =>
          change -(castNat (m + n + 1 + 1) : R) = -(castNat (m + 1)) + -(castNat (n + 1))
          have hEq : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega0
          rw [hEq, castNat_add]; ring1

private theorem castInt_mul {R : Type} [CommRing R] (a b : Int) :
    (castInt (a * b) : R) = castInt a * castInt b := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change (castNat (m * n) : R) = castNat m * castNat n
          exact castNat_mul m n
      | negSucc n =>
          change (castInt (Int.negOfNat (m * (n + 1))) : R) = castNat m * -(castNat (n + 1))
          cases hZ : m * (n + 1) with
          | zero =>
              have hC := congrArg (castNat (R := R)) hZ
              rw [castNat_mul] at hC
              change (0 : R) = castNat m * -(castNat (n + 1))
              have h1 : (castNat m : R) * -(castNat (n + 1)) = -(castNat m * castNat (n + 1)) := by ring1
              rw [h1, hC]; change (0 : R) = -(0 : R); ring1
          | succ k =>
              have hC := congrArg (castNat (R := R)) hZ
              rw [castNat_mul] at hC
              change -(castNat (k + 1) : R) = castNat m * -(castNat (n + 1))
              rw [← hC]; ring1
  | negSucc m =>
      cases b with
      | ofNat n =>
          change (castInt (Int.negOfNat ((m + 1) * n)) : R) = -(castNat (m + 1)) * castNat n
          cases hZ : (m + 1) * n with
          | zero =>
              have hC := congrArg (castNat (R := R)) hZ
              rw [castNat_mul] at hC
              change (0 : R) = -(castNat (m + 1)) * castNat n
              have h1 : -(castNat (m + 1) : R) * castNat n = -(castNat (m + 1) * castNat n) := by ring1
              rw [h1, hC]; change (0 : R) = -(0 : R); ring1
          | succ k =>
              have hC := congrArg (castNat (R := R)) hZ
              rw [castNat_mul] at hC
              change -(castNat (k + 1) : R) = -(castNat (m + 1)) * castNat n
              rw [← hC]; ring1
      | negSucc n =>
          change (castNat ((m + 1) * (n + 1)) : R) = -(castNat (m + 1)) * -(castNat (n + 1))
          rw [castNat_mul]; ring1

/-- Evaluate an `IntPoly` at `y : R` in any commutative ring `R` via Horner's rule. -/
@[expose] def eval {R : Type} [CommRing R] : IntPoly → R → R
  | [], _ => 0
  | c :: rest, y => castInt c + y * eval rest y

private theorem eval_cons {R : Type} [CommRing R] (c : Int) (rest : IntPoly) (y : R) :
    eval (c :: rest) y = castInt c + y * eval rest y := rfl

/-- Evaluation preserves `trim`. -/
theorem eval_trim {R : Type} [CommRing R] (p : IntPoly) (y : R) :
    eval (trim p) y = eval p y := by
  induction p with
  | nil => rfl
  | cons c rest ih =>
      change eval (match trim rest with | [] => if c = 0 then [] else [c] | _ => c :: trim rest) y =
        castInt c + y * eval rest y
      cases hT : trim rest with
      | nil =>
          have hRest : eval rest y = 0 := by rw [← ih, hT]; rfl
          rw [hRest]
          cases decEq c 0 with
          | isTrue hc =>
              rw [ite_eq_left hc, hc]
              change (0 : R) = castInt 0 + y * 0
              rw [castInt_zero]; ring1
          | isFalse hc =>
              rw [ite_eq_right hc]
              change castInt c + y * 0 = castInt c + y * 0
              rfl
      | cons r0 rs =>
          change castInt c + y * eval (r0 :: rs) y = castInt c + y * eval rest y
          rw [← hT, ih]

/-- Evaluation preserves `const`. -/
theorem eval_const {R : Type} [CommRing R] (c : Int) (y : R) :
    eval (const c) y = castInt c := by
  unfold const
  cases decEq c 0 with
  | isTrue hc =>
      rw [ite_eq_left hc, hc, castInt_zero]; rfl
  | isFalse hc =>
      rw [ite_eq_right hc]
      change castInt c + y * 0 = castInt c
      ring1

/-- Evaluation of `varY` is `y`. -/
theorem eval_varY {R : Type} [CommRing R] (y : R) :
    eval varY y = y := by
  change castInt 0 + y * (castInt 1 + y * 0) = y
  rw [castInt_zero, castInt_one]; ring1

/-- Evaluation preserves addition. -/
theorem eval_add {R : Type} [CommRing R] (p q : IntPoly) (y : R) :
    eval (add p q) y = eval p y + eval q y := by
  induction p generalizing q with
  | nil =>
      change eval q y = 0 + eval q y; ring1
  | cons a pa ih =>
      cases q with
      | nil =>
          change eval (a :: pa) y = eval (a :: pa) y + 0; ring1
      | cons b pb =>
          change castInt (a + b) + y * eval (add pa pb) y =
            (castInt a + y * eval pa y) + (castInt b + y * eval pb y)
          rw [ih pb, castInt_add]; ring1

/-- Evaluation preserves negation. -/
theorem eval_neg {R : Type} [CommRing R] (p : IntPoly) (y : R) :
    eval (neg p) y = -eval p y := by
  induction p with
  | nil =>
      change (0 : R) = -(0 : R); ring1
  | cons c rest ih =>
      change castInt (-c) + y * eval (neg rest) y = -(castInt c + y * eval rest y)
      rw [ih, castInt_neg]; ring1

/-- Evaluation preserves subtraction. -/
theorem eval_sub {R : Type} [CommRing R] (p q : IntPoly) (y : R) :
    eval (sub p q) y = eval p y - eval q y := by
  unfold sub
  rw [eval_trim, eval_add, eval_neg]; ring1

/-- Evaluation preserves integer scaling. -/
theorem eval_scale {R : Type} [CommRing R] (s : Int) (p : IntPoly) (y : R) :
    eval (scale s p) y = castInt s * eval p y := by
  induction p with
  | nil =>
      change (0 : R) = castInt s * 0; ring1
  | cons c rest ih =>
      change castInt (s * c) + y * eval (scale s rest) y =
        castInt s * (castInt c + y * eval rest y)
      rw [ih, castInt_mul]; ring1

/-- Evaluation preserves multiplication. -/
theorem eval_mul {R : Type} [CommRing R] (p q : IntPoly) (y : R) :
    eval (mul p q) y = eval p y * eval q y := by
  induction p with
  | nil =>
      change (0 : R) = 0 * eval q y; ring1
  | cons c rest ih =>
      change eval (add (scale c q) (0 :: mul rest q)) y =
        (castInt c + y * eval rest y) * eval q y
      rw [eval_add, eval_scale, eval_cons, ih, castInt_zero]
      ring1

end IntPoly

/-- Product of two `2 × 2` matrices over `IntPoly`, trimming output coefficients. -/
@[expose] def mat2PolyMul (x y : Mat2 IntPoly) : Mat2 IntPoly :=
  ⟨IntPoly.trim (IntPoly.add (IntPoly.mul x.a y.a) (IntPoly.mul x.b y.c)),
   IntPoly.trim (IntPoly.add (IntPoly.mul x.a y.b) (IntPoly.mul x.b y.d)),
   IntPoly.trim (IntPoly.add (IntPoly.mul x.c y.a) (IntPoly.mul x.d y.c)),
   IntPoly.trim (IntPoly.add (IntPoly.mul x.c y.b) (IntPoly.mul x.d y.d))⟩

/-- Evaluate a `2 × 2` polynomial matrix at `y : R`. -/
@[expose] def evalMat2Poly {R : Type} [CommRing R] (m : Mat2 IntPoly) (y : R) : Mat2 R :=
  ⟨IntPoly.eval m.a y, IntPoly.eval m.b y, IntPoly.eval m.c y, IntPoly.eval m.d y⟩

/-- Matrix evaluation preserves `mat2PolyMul`. -/
theorem evalMat2Poly_mul {R : Type} [CommRing R] (x y : Mat2 IntPoly) (r : R) :
    evalMat2Poly (mat2PolyMul x y) r = Mat2.mul (evalMat2Poly x r) (evalMat2Poly y r) := by
  apply Mat2.ext
  · change IntPoly.eval (IntPoly.trim (IntPoly.add (IntPoly.mul x.a y.a) (IntPoly.mul x.b y.c))) r =
      IntPoly.eval x.a r * IntPoly.eval y.a r + IntPoly.eval x.b r * IntPoly.eval y.c r
    rw [IntPoly.eval_trim, IntPoly.eval_add, IntPoly.eval_mul, IntPoly.eval_mul]
  · change IntPoly.eval (IntPoly.trim (IntPoly.add (IntPoly.mul x.a y.b) (IntPoly.mul x.b y.d))) r =
      IntPoly.eval x.a r * IntPoly.eval y.b r + IntPoly.eval x.b r * IntPoly.eval y.d r
    rw [IntPoly.eval_trim, IntPoly.eval_add, IntPoly.eval_mul, IntPoly.eval_mul]
  · change IntPoly.eval (IntPoly.trim (IntPoly.add (IntPoly.mul x.c y.a) (IntPoly.mul x.d y.c))) r =
      IntPoly.eval x.c r * IntPoly.eval y.a r + IntPoly.eval x.d r * IntPoly.eval y.c r
    rw [IntPoly.eval_trim, IntPoly.eval_add, IntPoly.eval_mul, IntPoly.eval_mul]
  · change IntPoly.eval (IntPoly.trim (IntPoly.add (IntPoly.mul x.c y.b) (IntPoly.mul x.d y.d))) r =
      IntPoly.eval x.c r * IntPoly.eval y.b r + IntPoly.eval x.d r * IntPoly.eval y.d r
    rw [IntPoly.eval_trim, IntPoly.eval_add, IntPoly.eval_mul, IntPoly.eval_mul]

/-- Standard upper-triangular parabolic generator `A = [[1, 1], [0, 1]] ∈ SL₂(R)`. -/
@[expose] def parabolicA {R : Type} [CommRing R] : Mat2 R := ⟨1, 1, 0, 1⟩

/-- Inverse upper-triangular generator `A⁻¹ = [[1, -1], [0, 1]] ∈ SL₂(R)`. -/
@[expose] def parabolicAInv {R : Type} [CommRing R] : Mat2 R := ⟨1, -1, 0, 1⟩

/-- Standard lower-triangular parabolic generator `B(y) = [[1, 0], [y, 1]] ∈ SL₂(R)`. -/
@[expose] def parabolicB {R : Type} [CommRing R] (y : R) : Mat2 R := ⟨1, 0, y, 1⟩

/-- Inverse lower-triangular generator `B(y)⁻¹ = [[1, 0], [-y, 1]] ∈ SL₂(R)`. -/
@[expose] def parabolicBInv {R : Type} [CommRing R] (y : R) : Mat2 R := ⟨1, 0, -y, 1⟩

/-- Single Riley generator matrix over `IntPoly`: `(isA, isPos)` selects `A, A⁻¹, B(y), B(y)⁻¹`. -/
@[expose] def rileyGenPoly (isA isPos : Bool) : Mat2 IntPoly :=
  match isA, isPos with
  | true, true => ⟨[1], [1], [], [1]⟩
  | true, false => ⟨[1], [-1], [], [1]⟩
  | false, true => ⟨[1], [], [0, 1], [1]⟩
  | false, false => ⟨[1], [], [0, -1], [1]⟩

/-- Single Riley generator matrix evaluated at `y : R`. -/
@[expose] def rileyGenEval {R : Type} [CommRing R] (y : R) (isA isPos : Bool) : Mat2 R :=
  match isA, isPos with
  | true, true => parabolicA
  | true, false => parabolicAInv
  | false, true => parabolicB y
  | false, false => parabolicBInv y

private theorem evalMat2Poly_gen {R : Type} [CommRing R] (y : R) (isA isPos : Bool) :
    evalMat2Poly (rileyGenPoly isA isPos) y = rileyGenEval y isA isPos := by
  have h1 : IntPoly.eval [1] y = (1 : R) := by
    change IntPoly.castInt 1 + y * 0 = 1; rw [IntPoly.castInt_one]; ring1
  have hm1 : IntPoly.eval [-1] y = (-1 : R) := by
    change IntPoly.castInt (-1) + y * 0 = -1; rw [IntPoly.castInt_neg, IntPoly.castInt_one]; ring1
  have hy : IntPoly.eval [0, 1] y = y := by
    change IntPoly.castInt 0 + y * (IntPoly.castInt 1 + y * 0) = y
    rw [IntPoly.castInt_zero, IntPoly.castInt_one]; ring1
  have hmy : IntPoly.eval [0, -1] y = -y := by
    change IntPoly.castInt 0 + y * (IntPoly.castInt (-1) + y * 0) = -y
    rw [IntPoly.castInt_zero, IntPoly.castInt_neg, IntPoly.castInt_one]; ring1
  cases isA with
  | true =>
      cases isPos with
      | true => exact Mat2.ext h1 h1 rfl h1
      | false => exact Mat2.ext h1 hm1 rfl h1
  | false =>
      cases isPos with
      | true => exact Mat2.ext h1 rfl hy h1
      | false => exact Mat2.ext h1 rfl hmy h1

/-- Sign bit `ε_i = (((i * q) / p) % 2 == 0)` for the `i`-th letter (`1 ≤ i ≤ p - 1`) of the
Schubert 2-bridge word for `K(p/q)`. -/
@[expose] def rileySignBit (p q i : Nat) : Bool :=
  (((i * q) / p) % 2 == 0)

/-- Construct the Schubert 2-bridge word `[(isA_1, ε_1), ..., (isA_{p-1}, ε_{p-1})]` for `K(p/q)`,
where `isA_i = (i % 2 == 1)` alternates between `A` and `B(y)`. -/
@[expose] def rileyWordAux (p q : Nat) : Nat → Nat → List (Bool × Bool)
  | 0, _ => []
  | rem + 1, i => (i % 2 == 1, rileySignBit p q i) :: rileyWordAux p q rem (i + 1)

/-- The Schubert 2-bridge word of length `p - 1` for `K(p/q)`. -/
@[expose] def rileyWord (p q : Nat) : List (Bool × Bool) :=
  rileyWordAux p q (p - 1) 1

/-- Multiply a word of Riley generators over `IntPoly`. -/
@[expose] def rileyWordPolyMat : List (Bool × Bool) → Mat2 IntPoly
  | [] => ⟨[1], [], [], [1]⟩
  | (isA, isPos) :: rest => mat2PolyMul (rileyGenPoly isA isPos) (rileyWordPolyMat rest)

/-- Multiply a word of Riley generators evaluated at `y : R`. -/
@[expose] def rileyWordEval {R : Type} [CommRing R] (y : R) : List (Bool × Bool) → Mat2 R
  | [] => Mat2.id
  | (isA, isPos) :: rest => Mat2.mul (rileyGenEval y isA isPos) (rileyWordEval y rest)

/-- The polynomial matrix `W(y) = A^{ε₁} B(y)^{ε₂} ⋯ B(y)^{ε_{p-1}}` of `K(p/q)`. -/
@[expose] def rileyMatrix (p q : Nat) : Mat2 IntPoly :=
  rileyWordPolyMat (rileyWord p q)

/-- Exact integer **Riley polynomial** `Φ_{p/q}(y) ∈ ℤ[y]` of the 2-bridge knot `K(p/q)`
(odd `p ≥ 3`, odd `q` with `1 ≤ q < p`, `gcd(p, q) = 1`), given by the top-left entry of `W(y)`. -/
@[expose] def rileyPoly (p q : Nat) : IntPoly :=
  IntPoly.trim (rileyMatrix p q).a

/-- Exact integer Riley polynomial computed directly from a Conway continued fraction `cf` via
`Tangle.Rational.cfFraction`, normalizing the denominator `q` to an odd representative in
`[1, p - 1]`. -/
@[expose] def rileyPolyFromCF (cf : List Int) : IntPoly :=
  let frac := cfFraction cf
  let p := frac.1.natAbs
  let qRaw := if p = 0 then 0 else Int.Division.remNat frac.2 p
  let qOdd := if qRaw % 2 = 1 then qRaw else p - qRaw
  rileyPoly p qOdd

/-- Evaluating the polynomial matrix `rileyWordPolyMat w` at `y` equals multiplying the evaluated
`SL₂(R)` generator matrices along `w`. -/
theorem evalMat2Poly_word {R : Type} [CommRing R] (y : R) (w : List (Bool × Bool)) :
    evalMat2Poly (rileyWordPolyMat w) y = rileyWordEval y w := by
  induction w with
  | nil =>
      dsimp only [rileyWordPolyMat, rileyWordEval, evalMat2Poly, Mat2.id, Matrix2.identity]
      apply Mat2.ext
      · change IntPoly.castInt 1 + y * 0 = 1; rw [IntPoly.castInt_one]; ring1
      · rfl
      · rfl
      · change IntPoly.castInt 1 + y * 0 = 1; rw [IntPoly.castInt_one]; ring1
  | cons g rest ih =>
      rcases g with ⟨isA, isPos⟩
      change evalMat2Poly (mat2PolyMul (rileyGenPoly isA isPos) (rileyWordPolyMat rest)) y =
        Mat2.mul (rileyGenEval y isA isPos) (rileyWordEval y rest)
      rw [evalMat2Poly_mul, evalMat2Poly_gen, ih]

private theorem rileyWordEval_append {R : Type} [CommRing R] (y : R)
    (w₁ w₂ : List (Bool × Bool)) :
    rileyWordEval y (w₁ ++ w₂) = Mat2.mul (rileyWordEval y w₁) (rileyWordEval y w₂) := by
  induction w₁ with
  | nil =>
      change rileyWordEval y w₂ = Mat2.mul Mat2.id (rileyWordEval y w₂)
      exact (Mat2.id_mul _).symm
  | cons g rest ih =>
      rcases g with ⟨isA, isPos⟩
      change Mat2.mul (rileyGenEval y isA isPos) (rileyWordEval y (rest ++ w₂)) =
        Mat2.mul (Mat2.mul (rileyGenEval y isA isPos) (rileyWordEval y rest)) (rileyWordEval y w₂)
      rw [ih, Mat2.mul_assoc]

/-- Palindromic sign-bit symmetry for every odd-odd coprime 2-bridge fraction `p / q`:
`rileySignBit p q (p - i) = rileySignBit p q i` for all `1 ≤ i ≤ p - 1`. -/
theorem rileySignBit_palindromic {p q i : Nat} (hqOdd : q % 2 = 1)
    (hCop : GCD.Scalar.gcd p q = 1) (hi1 : 1 ≤ i) (hiLt : i < p) :
    rileySignBit p q (p - i) = rileySignBit p q i := by
  have hpPos : 0 < p := by omega0
  have hModNe : (i * q) % p ≠ 0 := by
    intro hMod0
    have hDM0 := Nat.Division.mod_add_div (i * q) p
    let m := (i * q) / p
    have hm : i * q = p * m := by
      change (i * q) % p + p * m = i * q at hDM0
      rw [hMod0, Nat.zero_add] at hDM0
      exact hDM0.symm
    have hExt := GCD.Extended.compute_spec p q
    have hGcdEq : (GCD.Extended.compute p q).gcd = 1 := by
      rw [← GCD.Scalar.gcd_eq_compute]; exact hCop
    have hBez : (GCD.Extended.compute p q).left * (p : Int) +
        (GCD.Extended.compute p q).right * (q : Int) = 1 := by
      rw [← hExt.1, hGcdEq]; rfl
    have hMulI : (i : Int) = (p : Int) *
        ((GCD.Extended.compute p q).left * (i : Int) + (GCD.Extended.compute p q).right * (m : Int)) := by
      have hmInt : (i : Int) * (q : Int) = (p : Int) * (m : Int) := by
        have hC := congrArg Int.ofNat hm
        change ((i * q : Nat) : Int) = ((p * m : Nat) : Int) at hC
        rw [Int.natCast_mul, Int.natCast_mul] at hC
        exact hC
      calc
        (i : Int) = ((GCD.Extended.compute p q).left * (p : Int) +
            (GCD.Extended.compute p q).right * (q : Int)) * (i : Int) := by rw [hBez]; ring1
        _ = (GCD.Extended.compute p q).left * (p : Int) * (i : Int) +
            (GCD.Extended.compute p q).right * ((i : Int) * (q : Int)) := by ring1
        _ = (GCD.Extended.compute p q).left * (p : Int) * (i : Int) +
            (GCD.Extended.compute p q).right * ((p : Int) * (m : Int)) := by rw [hmInt]
        _ = (p : Int) * ((GCD.Extended.compute p q).left * (i : Int) +
            (GCD.Extended.compute p q).right * (m : Int)) := by ring1
    have hI0 : i = 0 := nat_eq_zero_of_lt_and_eq_mul hiLt hMulI
    rw [hI0] at hi1
    exact Nat.not_succ_le_zero 0 hi1
  have hDM := Nat.Division.mod_add_div (i * q) p
  have hModPos : 1 ≤ (i * q) % p := Nat.pos_of_ne_zero hModNe
  have hModLt : (i * q) % p < p := Nat.mod_lt (i * q) hpPos
  have hqPos : 0 < q := by
    cases q with
    | zero => exact False.elim (Nat.zero_ne_one hqOdd)
    | succ _ => exact Nat.zero_lt_succ _
  have hDivLt : (i * q) / p < q := by
    have hLt : i * q < p * q := nat_mul_lt_of_pos_right hiLt hqPos
    cases Nat.decLt ((i * q) / p) q with
    | isTrue h => exact h
    | isFalse hNot =>
        have hGe : q ≤ (i * q) / p := Nat.le_of_not_lt hNot
        have hM : p * q ≤ p * ((i * q) / p) := Nat.mul_le_mul_left p hGe
        have hLe : p * q ≤ i * q := by
          have hAdd := Nat.le_add_left (p * ((i * q) / p)) ((i * q) % p)
          rw [hDM] at hAdd
          exact Nat.le_trans hM hAdd
        exact False.elim (Nat.not_lt_of_ge hLe hLt)
  have hDivLeQ1 : (i * q) / p ≤ q - 1 := Nat.le_pred_of_lt hDivLt
  have hSubMul : (p - i) * q = p * (q - 1 - (i * q) / p) + (p - (i * q) % p) := by
    have h1 : (p - i) * q + i * q = p * q := by
      have hInt : (((p - i) * q + i * q : Nat) : Int) = ((p * q : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
            nat_sub_cast (Nat.le_of_lt hiLt)]
        ring1
      exact Int.ofNat.inj hInt
    have h2 : p * (q - 1 - (i * q) / p) + (p - (i * q) % p) +
        ((i * q) % p + p * ((i * q) / p)) = p * q := by
      have hSub1 : ((q - 1 - (i * q) / p : Nat) : Int) = (q : Int) - 1 - (((i * q) / p : Nat) : Int) := by
        rw [nat_sub_cast hDivLeQ1, nat_sub_cast hqPos]
        rfl
      have hSub2 : ((p - (i * q) % p : Nat) : Int) = (p : Int) - (((i * q) % p : Nat) : Int) :=
        nat_sub_cast (Nat.le_of_lt hModLt)
      have hInt : ((p * (q - 1 - (i * q) / p) + (p - (i * q) % p) +
          ((i * q) % p + p * ((i * q) / p)) : Nat) : Int) = ((p * q : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
            Int.natCast_mul, hSub1, hSub2]
        ring1
      exact Int.ofNat.inj hInt
    rw [hDM] at h2
    exact Nat.add_right_cancel (h1.trans h2.symm)
  have hDivEq : ((p - i) * q) / p = q - 1 - (i * q) / p := by
    have hDM2 := Nat.Division.mod_add_div ((p - i) * q) p
    have hRemLt2 : p - (i * q) % p < p := nat_sub_lt_of_pos hModPos hModLt
    have hModLt2 : ((p - i) * q) % p < p := Nat.mod_lt _ hpPos
    have hEq2 : ((p - i) * q) % p + p * (((p - i) * q) / p) =
        (p - (i * q) % p) + p * (q - 1 - (i * q) / p) :=
      hDM2.trans (hSubMul.trans (Nat.add_comm _ _))
    exact nat_div_unique_eq hModLt2 hRemLt2 hEq2
  unfold rileySignBit
  rw [hDivEq, nat_odd_sub_mod2 hqOdd hDivLeQ1]

private theorem rileyGenEval_symm {R : Type} [CommRing R] (y : R) (isA isPos : Bool) :
    let S : Mat2 R := ⟨1, 0, 0, y⟩
    Mat2.mul (rileyGenEval y isA isPos) S = Mat2.mul S (rileyGenEval y (!isA) isPos).transpose := by
  cases isA with
  | true =>
      cases isPos with
      | true =>
          change Mat2.mul ⟨1, 1, 0, 1⟩ ⟨1, 0, 0, y⟩ = Mat2.mul ⟨1, 0, 0, y⟩ ⟨1, y, 0, 1⟩
          apply Mat2.ext <;> (dsimp only [Mat2.mul, Matrix2.mul]; ring1)
      | false =>
          change Mat2.mul ⟨1, -1, 0, 1⟩ ⟨1, 0, 0, y⟩ = Mat2.mul ⟨1, 0, 0, y⟩ ⟨1, -y, 0, 1⟩
          apply Mat2.ext <;> (dsimp only [Mat2.mul, Matrix2.mul]; ring1)
  | false =>
      cases isPos with
      | true =>
          change Mat2.mul ⟨1, 0, y, 1⟩ ⟨1, 0, 0, y⟩ = Mat2.mul ⟨1, 0, 0, y⟩ ⟨1, 0, 1, 1⟩
          apply Mat2.ext <;> (dsimp only [Mat2.mul, Matrix2.mul]; ring1)
      | false =>
          change Mat2.mul ⟨1, 0, -y, 1⟩ ⟨1, 0, 0, y⟩ = Mat2.mul ⟨1, 0, 0, y⟩ ⟨1, 0, -1, 1⟩
          apply Mat2.ext <;> (dsimp only [Mat2.mul, Matrix2.mul]; ring1)

private theorem rileyWordAux_split (p q : Nat) (k start : Nat) :
    rileyWordAux p q (2 * k + 2) start =
      [(start % 2 == 1, rileySignBit p q start)] ++
      rileyWordAux p q (2 * k) (start + 1) ++
      [((start + 2 * k + 1) % 2 == 1, rileySignBit p q (start + 2 * k + 1))] := by
  have hStep : ∀ m s : Nat,
      rileyWordAux p q (m + 1) s =
        rileyWordAux p q m s ++ [((s + m) % 2 == 1, rileySignBit p q (s + m))] := by
    intro m
    induction m with
    | zero =>
        intro s; change [(s % 2 == 1, rileySignBit p q s)] = [(s % 2 == 1, rileySignBit p q s)]
        rfl
    | succ m ih =>
        intro s
        change (s % 2 == 1, rileySignBit p q s) :: rileyWordAux p q (m + 1) (s + 1) =
          (s % 2 == 1, rileySignBit p q s) ::
            (rileyWordAux p q m (s + 1) ++ [((s + (m + 1)) % 2 == 1, rileySignBit p q (s + (m + 1)))])
        rw [ih (s + 1)]
        have hEq : s + 1 + m = s + (m + 1) := by omega0
        rw [hEq]
  have hHead : rileyWordAux p q (2 * k + 2) start =
      (start % 2 == 1, rileySignBit p q start) :: rileyWordAux p q (2 * k + 1) (start + 1) := rfl
  rw [hHead, hStep (2 * k) (start + 1)]
  have hEq : start + 1 + 2 * k = start + 2 * k + 1 := by omega0
  rw [hEq]
  rfl

private theorem rileyWordAux_symm {R : Type} [CommRing R] (y : R) {p q : Nat}
    (hqOdd : q % 2 = 1) (hCop : GCD.Scalar.gcd p q = 1) :
    ∀ k start : Nat,
      1 ≤ start → start + (2 * k - 1) < p → 2 * start + 2 * k - 1 = p →
      let W := rileyWordEval y (rileyWordAux p q (2 * k) start)
      let S : Mat2 R := ⟨1, 0, 0, y⟩
      Mat2.mul W S = Mat2.mul S W.transpose := by
  intro k
  induction k with
  | zero =>
      intro start _ _ _
      change Mat2.mul Mat2.id ⟨1, 0, 0, y⟩ = Mat2.mul ⟨1, 0, 0, y⟩ (Mat2.id : Mat2 R).transpose
      dsimp only [Mat2.mul, Matrix2.mul, Mat2.id, Matrix2.identity, Mat2.transpose, Matrix2.transpose]
      apply Mat2.ext <;> ring1
  | succ k ih =>
      intro start hS1 hSLt hSum
      have hLen : 2 * (k + 1) = 2 * k + 2 := by omega0
      rw [hLen, rileyWordAux_split]
      let gL := (start % 2 == 1, rileySignBit p q start)
      let mid := rileyWordAux p q (2 * k) (start + 1)
      let gR := ((start + 2 * k + 1) % 2 == 1, rileySignBit p q (start + 2 * k + 1))
      have hEndEq : start + 2 * k + 1 = p - start := by omega0
      have hSignEq : rileySignBit p q (start + 2 * k + 1) = rileySignBit p q start := by
        rw [hEndEq]
        exact rileySignBit_palindromic hqOdd hCop hS1 (by omega0)
      have hParityOpp : ((start + 2 * k + 1) % 2 == 1) = !(start % 2 == 1) := by
        cases hP : start % 2 with
        | zero =>
            have h1 : (start + 2 * k + 1) % 2 = 1 := by omega0
            rw [h1]; rfl
        | succ m =>
            have hm : m = 0 := by omega0
            have h1 : (start + 2 * k + 1) % 2 = 0 := by omega0
            rw [hm, h1]; rfl
      let S : Mat2 R := ⟨1, 0, 0, y⟩
      let L : Mat2 R := rileyGenEval y gL.1 gL.2
      let M : Mat2 R := rileyWordEval y mid
      let Rmat : Mat2 R := rileyGenEval y gR.1 gR.2
      have hEval : rileyWordEval y ([gL] ++ mid ++ [gR]) = Mat2.mul (Mat2.mul L M) Rmat := by
        rw [rileyWordEval_append, rileyWordEval_append]
        have h1 : rileyWordEval y [gL] = L := by
          change Mat2.mul L Mat2.id = L; exact Mat2.mul_id L
        have h2 : rileyWordEval y [gR] = Rmat := by
          change Mat2.mul Rmat Mat2.id = Rmat; exact Mat2.mul_id Rmat
        rw [h1, h2]
      have hMid : Mat2.mul M S = Mat2.mul S M.transpose :=
        ih (start + 1) (by omega0) (by omega0) (by omega0)
      have hRmatEq : Rmat = rileyGenEval y (!gL.1) gL.2 := by
        change rileyGenEval y ((start + 2 * k + 1) % 2 == 1) (rileySignBit p q (start + 2 * k + 1)) =
          rileyGenEval y (!(start % 2 == 1)) (rileySignBit p q start)
        rw [hParityOpp, hSignEq]
      have hSymR : Mat2.mul Rmat S = Mat2.mul S L.transpose := by
        rw [hRmatEq]
        have h := rileyGenEval_symm y (!gL.1) gL.2
        have hNot : (!!gL.1) = gL.1 := by cases gL.1 <;> rfl
        rw [hNot] at h
        exact h
      have hSymL : Mat2.mul L S = Mat2.mul S Rmat.transpose := by
        rw [hRmatEq]
        exact rileyGenEval_symm y gL.1 gL.2
      change Mat2.mul (rileyWordEval y ([gL] ++ mid ++ [gR])) S =
        Mat2.mul S (rileyWordEval y ([gL] ++ mid ++ [gR])).transpose
      rw [hEval, Mat2.mul_assoc (Mat2.mul L M) Rmat S, hSymR,
          Mat2.mul_assoc L M (Mat2.mul S L.transpose),
          ← Mat2.mul_assoc M S L.transpose, hMid,
          Mat2.mul_assoc S M.transpose L.transpose,
          ← Mat2.mul_assoc L S (Mat2.mul M.transpose L.transpose), hSymL,
          Mat2.mul_assoc S Rmat.transpose (Mat2.mul M.transpose L.transpose),
          ← Mat2.transpose_mul L M, ← Mat2.transpose_mul (Mat2.mul L M) Rmat]

/-- Every Riley generator matrix has determinant `1`. -/
theorem rileyGenEval_det {R : Type} [CommRing R] (y : R) (isA isPos : Bool) :
    (rileyGenEval y isA isPos).determinant = 1 := by
  cases isA <;> cases isPos <;>
    (unfold rileyGenEval parabolicA parabolicAInv parabolicB parabolicBInv Matrix2.determinant
     dsimp only; ring1)

/-- Every evaluated Riley word matrix `rileyWordEval y w` lies in `SL₂(R)` (`det = 1`). -/
theorem rileyWordEval_det {R : Type} [CommRing R] (y : R) (w : List (Bool × Bool)) :
    (rileyWordEval y w).determinant = 1 := by
  induction w with
  | nil => exact Mat2.det_id
  | cons g rest ih =>
      rcases g with ⟨isA, isPos⟩
      change (Mat2.mul (rileyGenEval y isA isPos) (rileyWordEval y rest)).determinant = 1
      rw [Mat2.det_mul, rileyGenEval_det, ih]; ring1

/-- Universal Riley matrix symmetry `W(y) · S = S · W(y)ᵀ`, hence `W.c = y * W.b`, for every
odd-odd coprime pair `(p, q)` over any commutative ring `R`. -/
theorem rileyMatrix_eval_c_eq {R : Type} [CommRing R] (y : R) {p q : Nat}
    (hpOdd : p % 2 = 1) (hqOdd : q % 2 = 1) (hCop : GCD.Scalar.gcd p q = 1) :
    let W := rileyWordEval y (rileyWord p q)
    W.c = y * W.b := by
  cases hK : (p - 1) / 2 with
  | zero =>
      have hp1 : p = 1 := by omega0
      have hWord0 : rileyWord p q = [] := by
        unfold rileyWord; rw [hp1]; rfl
      rw [hWord0]
      change (0 : R) = y * 0; ring1
  | succ k' =>
      let k := k' + 1
      have hpEq : p - 1 = 2 * k := by omega0
      have hSym : Mat2.mul (rileyWordEval y (rileyWordAux p q (2 * k) 1)) ⟨1, 0, 0, y⟩ =
          Mat2.mul ⟨1, 0, 0, y⟩ (rileyWordEval y (rileyWordAux p q (2 * k) 1)).transpose :=
        rileyWordAux_symm y hqOdd hCop k 1 (by omega0) (by omega0) (by omega0)
      have hWordEq : rileyWord p q = rileyWordAux p q (2 * k) 1 := by
        unfold rileyWord; rw [hpEq]
      rw [hWordEq]
      have hC := congrArg Matrix2.c hSym
      change (rileyWordEval y (rileyWordAux p q (2 * k) 1)).c * 1 +
          (rileyWordEval y (rileyWordAux p q (2 * k) 1)).d * 0 =
        0 * (rileyWordEval y (rileyWordAux p q (2 * k) 1)).a +
          y * (rileyWordEval y (rileyWordAux p q (2 * k) 1)).b at hC
      have hL : (rileyWordEval y (rileyWordAux p q (2 * k) 1)).c * 1 +
          (rileyWordEval y (rileyWordAux p q (2 * k) 1)).d * 0 =
          (rileyWordEval y (rileyWordAux p q (2 * k) 1)).c := by ring1
      have hR : 0 * (rileyWordEval y (rileyWordAux p q (2 * k) 1)).a +
          y * (rileyWordEval y (rileyWordAux p q (2 * k) 1)).b =
          y * (rileyWordEval y (rileyWordAux p q (2 * k) 1)).b := by ring1
      rw [hL, hR] at hC
      exact hC

/-- **Exact Bidirectional Riley Characterization (`rileyPoly_iff`)**: for any odd-odd coprime
pair `(p, q)` and any `y : R` in any commutative ring `R`,
1. `W(y) · A = B(y) · W(y) ↔ IntPoly.eval (rileyPoly p q) y = 0`, and
2. `Mat2.isNonAbelian A (B y) ↔ y ≠ 0`. -/
theorem rileyPoly_iff {R : Type} [CommRing R] {p q : Nat}
    (hpOdd : p % 2 = 1) (hqOdd : q % 2 = 1) (hCop : GCD.Scalar.gcd p q = 1) (y : R) :
    (Mat2.mul (rileyWordEval y (rileyWord p q)) parabolicA =
      Mat2.mul (parabolicB y) (rileyWordEval y (rileyWord p q)) ↔
      IntPoly.eval (rileyPoly p q) y = 0) ∧
    (Mat2.isNonAbelian parabolicA (parabolicB y) ↔ y ≠ 0) := by
  let W := rileyWordEval y (rileyWord p q)
  have hEvalA : IntPoly.eval (rileyPoly p q) y = W.a := by
    unfold rileyPoly
    rw [IntPoly.eval_trim]
    exact congrArg Matrix2.a (evalMat2Poly_word y (rileyWord p q))
  have hWc : W.c = y * W.b := rileyMatrix_eval_c_eq y hpOdd hqOdd hCop
  constructor
  · constructor
    · intro hRel
      have hB := congrArg Matrix2.b hRel
      change W.a * 1 + W.b * 1 = 1 * W.b + 0 * W.d at hB
      rw [hEvalA]
      have hEq : W.a = (W.a * 1 + W.b * 1) - (1 * W.b + 0 * W.d) := by ring1
      rw [hEq, hB]; ring1
    · intro hRoot
      have hWa : W.a = 0 := hEvalA.symm.trans hRoot
      apply Mat2.ext
      · change W.a * 1 + W.b * 0 = 1 * W.a + 0 * W.c; ring1
      · change W.a * 1 + W.b * 1 = 1 * W.b + 0 * W.d; rw [hWa]; ring1
      · change W.c * 1 + W.d * 0 = y * W.a + 1 * W.c; rw [hWa]; ring1
      · change W.c * 1 + W.d * 1 = y * W.b + 1 * W.d; rw [hWc]; ring1
  · constructor
    · intro hNA hy0
      apply hNA
      rw [hy0]
      apply Mat2.ext
      · change (1 : R) * 1 + 1 * 0 = 1 * 1 + 0 * 0; ring1
      · change (1 : R) * 0 + 1 * 1 = 1 * 1 + 0 * 1; ring1
      · change (0 : R) * 1 + 1 * 0 = 0 * 1 + 1 * 0; rfl
      · change (0 : R) * 0 + 1 * 1 = 0 * 1 + 1 * 1; ring1
    · intro hy hComm
      have hA := congrArg Matrix2.a hComm
      change (1 : R) * 1 + 1 * y = 1 * 1 + 0 * 0 at hA
      apply hy
      have h1 : y = ((1 : R) * 1 + 1 * y) - (1 * 1 + 0 * 0) := by ring1
      rw [h1, hA]; ring1

/-- **Universal Riley Polynomial Soundness Theorem (`rileyPoly_spec`)**:
For any odd-odd coprime pair `(p, q)`, any commutative ring `R`, and any root `y : R` of
`IntPoly.eval (rileyPoly p q) y = 0`, the parabolic `SL₂(R)` matrices `A = [[1, 1], [0, 1]]` and
`B(y) = [[1, 0], [y, 1]]` satisfy `W(y) · A = B(y) · W(y)`, with `A · B(y) ≠ B(y) · A` whenever
`y ≠ 0`. -/
theorem rileyPoly_spec {R : Type} [CommRing R] {p q : Nat}
    (hpOdd : p % 2 = 1) (hqOdd : q % 2 = 1) (hCop : GCD.Scalar.gcd p q = 1)
    {y : R} (hRoot : IntPoly.eval (rileyPoly p q) y = 0) :
    (parabolicA (R := R)).determinant = 1 ∧
    (parabolicB y).determinant = 1 ∧
    (parabolicA (R := R)).trace = 1 + 1 ∧
    (parabolicB y).trace = 1 + 1 ∧
    Mat2.mul (rileyWordEval y (rileyWord p q)) parabolicA =
      Mat2.mul (parabolicB y) (rileyWordEval y (rileyWord p q)) ∧
    (y ≠ 0 → Mat2.isNonAbelian parabolicA (parabolicB y)) := by
  have hIff := rileyPoly_iff hpOdd hqOdd hCop y
  refine ⟨?_, ?_, rfl, rfl, hIff.1.mpr hRoot, hIff.2.mpr⟩
  · change (1 : R) * 1 - 1 * 0 = 1; ring1
  · change (1 : R) * 1 - 0 * y = 1; ring1

/-! ## Concrete algebraic hyperbolic witnesses for the figure-eight knot `4₁` -/

/-- Exact Thurston / Ptolemy gluing equation for the two ideal tetrahedra of the figure-eight
knot complement `S³ \ 4₁`: `z₁ · z₂ · (1 - z₁) · (1 - z₂) = 1`. -/
@[expose] def ptolemyGluing41 {R : Type} [CommRing R] (z₁ z₂ : R) : Prop :=
  z₁ * z₂ * (1 - z₁) * (1 - z₂) = 1

/-- Exact Riley polynomial of the figure-eight knot `4₁ = K(5/3)`: `Φ_{5/3}(y) = 1 - y + y²`. -/
theorem rileyPoly_figureEight : rileyPoly 5 3 = [1, -1, 1] := by
  decide

/-- Exact Riley polynomial of the trefoil `3₁ = K(3/1)`: `Φ_{3/1}(y) = 1 + y`. -/
theorem rileyPoly_trefoil : rileyPoly 3 1 = [1, 1] := by
  decide

/-- Exact Riley polynomial of the cinquefoil `5₁ = K(5/1)`: `Φ_{5/1}(y) = 1 + 3y + y²`. -/
theorem rileyPoly_cinquefoil : rileyPoly 5 1 = [1, 3, 1] := by
  decide

/-- Exact Riley polynomial of the three-twist knot `5₂ = K(7/3)`: `Φ_{7/3}(y) = 1 + 2y + y² + y³`. -/
theorem rileyPoly_fiveTwo : rileyPoly 7 3 = [1, 2, 1, 1] := by
  decide

/-- Certified algebraic hyperbolic witness for `4₁` in the Eisenstein integer ring `ℤ[ω]`:
`z = -ω` solves BOTH the Ptolemy/Thurston gluing equation `z² (1 - z)² = 1` AND the figure-eight
Riley polynomial `Φ_{5/3}(-ω) = 0`, yielding a genuine non-abelian parabolic `SL₂(ℤ[ω])`
representation of `π₁(S³ \ 4₁)`. -/
theorem figureEight_eisenstein_witness :
    let z : EisensteinInt := -EisensteinInt.omega
    ptolemyGluing41 z z ∧
    IntPoly.eval (rileyPoly 5 3) z = 0 ∧
    Mat2.mul (rileyWordEval z (rileyWord 5 3)) parabolicA =
      Mat2.mul (parabolicB z) (rileyWordEval z (rileyWord 5 3)) ∧
    Mat2.isNonAbelian parabolicA (parabolicB z) := by
  let z : EisensteinInt := -EisensteinInt.omega
  have hPtol : ptolemyGluing41 z z := by unfold ptolemyGluing41; decide
  have hRoot : IntPoly.eval (rileyPoly 5 3) z = 0 := by decide
  have hNz : z ≠ 0 := by decide
  have hSpec := rileyPoly_spec (p := 5) (q := 3) (by decide) (by decide) (by decide) hRoot
  exact ⟨hPtol, hRoot, hSpec.2.2.2.2.1, hSpec.2.2.2.2.2 hNz⟩

/-- Certified finite-field hyperbolic witnesses for `4₁` over `𝔽₇`, `𝔽₁₃`, and `𝔽₁₉`:
`z = 3 ∈ 𝔽₇`, `z = 4 ∈ 𝔽₁₃`, and `z = 8 ∈ 𝔽₁₉` each solve BOTH `ptolemyGluing41 z z` and
`rileyPoly 5 3`, producing certified non-abelian parabolic `SL₂(𝔽_p)` representations of `4₁`. -/
theorem figureEight_finiteField_witnesses :
    (let z7 : ModP 7 (by decide) := ModP.ofNat (by decide) 3
     ptolemyGluing41 z7 z7 ∧ IntPoly.eval (rileyPoly 5 3) z7 = 0 ∧
     Mat2.mul (rileyWordEval z7 (rileyWord 5 3)) parabolicA =
       Mat2.mul (parabolicB z7) (rileyWordEval z7 (rileyWord 5 3)) ∧
     Mat2.isNonAbelian parabolicA (parabolicB z7)) ∧
    (let z13 : ModP 13 (by decide) := ModP.ofNat (by decide) 4
     ptolemyGluing41 z13 z13 ∧ IntPoly.eval (rileyPoly 5 3) z13 = 0 ∧
     Mat2.mul (rileyWordEval z13 (rileyWord 5 3)) parabolicA =
       Mat2.mul (parabolicB z13) (rileyWordEval z13 (rileyWord 5 3)) ∧
     Mat2.isNonAbelian parabolicA (parabolicB z13)) ∧
    (let z19 : ModP 19 (by decide) := ModP.ofNat (by decide) 8
     ptolemyGluing41 z19 z19 ∧ IntPoly.eval (rileyPoly 5 3) z19 = 0 ∧
     Mat2.mul (rileyWordEval z19 (rileyWord 5 3)) parabolicA =
       Mat2.mul (parabolicB z19) (rileyWordEval z19 (rileyWord 5 3)) ∧
     Mat2.isNonAbelian parabolicA (parabolicB z19)) := by
  refine ⟨?_, ?_, ?_⟩
  · let z7 : ModP 7 (by decide) := ModP.ofNat (by decide) 3
    have hP : ptolemyGluing41 z7 z7 := by unfold ptolemyGluing41; decide
    have hR : IntPoly.eval (rileyPoly 5 3) z7 = 0 := by decide
    have hNz : z7 ≠ 0 := by decide
    have hS := rileyPoly_spec (p := 5) (q := 3) (by decide) (by decide) (by decide) hR
    exact ⟨hP, hR, hS.2.2.2.2.1, hS.2.2.2.2.2 hNz⟩
  · let z13 : ModP 13 (by decide) := ModP.ofNat (by decide) 4
    have hP : ptolemyGluing41 z13 z13 := by unfold ptolemyGluing41; decide
    have hR : IntPoly.eval (rileyPoly 5 3) z13 = 0 := by decide
    have hNz : z13 ≠ 0 := by decide
    have hS := rileyPoly_spec (p := 5) (q := 3) (by decide) (by decide) (by decide) hR
    exact ⟨hP, hR, hS.2.2.2.2.1, hS.2.2.2.2.2 hNz⟩
  · let z19 : ModP 19 (by decide) := ModP.ofNat (by decide) 8
    have hP : ptolemyGluing41 z19 z19 := by unfold ptolemyGluing41; decide
    have hR : IntPoly.eval (rileyPoly 5 3) z19 = 0 := by decide
    have hNz : z19 ≠ 0 := by decide
    have hS := rileyPoly_spec (p := 5) (q := 3) (by decide) (by decide) (by decide) hR
    exact ⟨hP, hR, hS.2.2.2.2.1, hS.2.2.2.2.2 hNz⟩

/-! ## Exact A-polynomials `A_{3₁}(M, L)` and `A_{4₁}(M, L)` -/

/-- Exact A-polynomial of the right-handed trefoil `3₁`:
`A_{3₁}(M, L) = (L - 1) · (L · M⁶ + 1)`. -/
@[expose] def aPolyTrefoil {R : Type} [CommRing R] (M L : R) : R :=
  (L - 1) * (L * (M * M * M * M * M * M) + 1)

/-- Non-abelian component factor of the A-polynomial of the figure-eight knot `4₁`:
`-M⁴ + L · (1 - M² - 2 M⁴ - M⁶ + M⁸) - L² · M⁴`. -/
@[expose] def aPolyFigureEightFactor {R : Type} [CommRing R] (M L : R) : R :=
  let M2 := M * M
  let M4 := M2 * M2
  let M6 := M4 * M2
  let M8 := M4 * M4
  (-M4) + L * (1 - M2 - (1 + 1) * M4 - M6 + M8) - L * L * M4

/-- Exact A-polynomial of the figure-eight knot `4₁`:
`A_{4₁}(M, L) = (L - 1) · (-M⁴ + L · (1 - M² - 2 M⁴ - M⁶ + M⁸) - L² · M⁴)`. -/
@[expose] def aPolyFigureEight {R : Type} [CommRing R] (M L : R) : R :=
  (L - 1) * aPolyFigureEightFactor M L

/-- Non-parabolic upper-triangular meridian matrix `A(M, M⁻¹) = [[M, 1], [0, M⁻¹]]`. -/
@[expose] def meridianA {R : Type} [CommRing R] (M M_inv : R) : Mat2 R :=
  ⟨M, 1, 0, M_inv⟩

/-- Non-parabolic lower-triangular conjugate meridian matrix `B(M, M⁻¹, y) = [[M, 0], [y, M⁻¹]]`. -/
@[expose] def meridianB {R : Type} [CommRing R] (M M_inv y : R) : Mat2 R :=
  ⟨M, 0, y, M_inv⟩

/-- Matrix exponentiation `m^k` in `Mat2 R`. -/
@[expose] def mat2Pow {R : Type} [CommRing R] (m : Mat2 R) : Nat → Mat2 R
  | 0 => Mat2.id
  | k + 1 => Mat2.mul m (mat2Pow m k)

/-- **Universal Trefoil `SL₂` Representation & A-Polynomial Theorem**:
Over any commutative ring `R` and any invertible `M` (`M * M_inv = 1`), setting
`y = 1 - M² - M⁻¹²` yields a genuine `SL₂(R)` representation of `π₁(S³ \ 3₁) = ⟨a, b | aba = bab⟩`
whose preferred 0-framed longitude `ℓ = A⁻⁶ (A B A)²` preserves the meridian eigenvector `(1, 0)`
with eigenvalue `L = -M⁻⁶`, satisfying `aPolyTrefoil M L = 0` identically. -/
theorem trefoil_sl2_aPoly_zero {R : Type} [CommRing R] (M M_inv : R) (hInv : M * M_inv = 1) :
    let y := 1 - M * M - M_inv * M_inv
    let A := meridianA M M_inv
    let B := meridianB M M_inv y
    let ABA := Mat2.mul (Mat2.mul A B) A
    let BAB := Mat2.mul (Mat2.mul B A) B
    let longMat := Mat2.mul (mat2Pow (Mat2.adj A) 6) (Mat2.mul ABA ABA)
    A.determinant = 1 ∧ B.determinant = 1 ∧
    ABA = BAB ∧
    longMat.c = 0 ∧
    longMat.a = -(M_inv * M_inv * M_inv * M_inv * M_inv * M_inv) ∧
    aPolyTrefoil M longMat.a = 0 := by
  let y := 1 - M * M - M_inv * M_inv
  let A := meridianA M M_inv
  let B := meridianB M M_inv y
  let ABA := Mat2.mul (Mat2.mul A B) A
  let BAB := Mat2.mul (Mat2.mul B A) B
  let longMat := Mat2.mul (mat2Pow (Mat2.adj A) 6) (Mat2.mul ABA ABA)
  have hInv' : M_inv * M = 1 := by rw [_root_.mul_comm]; exact hInv
  have hDetA : A.determinant = 1 := by
    change M * M_inv - 1 * 0 = 1; rw [hInv]; ring1
  have hDetB : B.determinant = 1 := by
    change M * M_inv - 0 * y = 1; rw [hInv]; ring1
  have hY : M * M + y + M_inv * M_inv = 1 := by dsimp only [y]; ring1
  have hABA_eq : ABA = ⟨M * (M * M + y), 1, y, M_inv * (y + M_inv * M_inv)⟩ := by
    apply Mat2.ext
    · change (M * M + 1 * y) * M + (M * 0 + 1 * M_inv) * 0 = M * (M * M + y); ring1
    · change (M * M + 1 * y) * 1 + (M * 0 + 1 * M_inv) * M_inv = 1
      rw [← hY]; ring1
    · change (0 * M + M_inv * y) * M + (0 * 0 + M_inv * M_inv) * 0 = y
      have h1 : (0 * M + M_inv * y) * M + (0 * 0 + M_inv * M_inv) * 0 = (M_inv * M) * y := by ring1
      rw [h1, hInv']; ring1
    · change (0 * M + M_inv * y) * 1 + (0 * 0 + M_inv * M_inv) * M_inv = M_inv * (y + M_inv * M_inv)
      ring1
  have hBAB_eq : BAB = ⟨M * (M * M + y), 1, y, M_inv * (y + M_inv * M_inv)⟩ := by
    apply Mat2.ext
    · change (M * M + 0 * 0) * M + (M * 1 + 0 * M_inv) * y = M * (M * M + y); ring1
    · change (M * M + 0 * 0) * 0 + (M * 1 + 0 * M_inv) * M_inv = 1
      have h1 : (M * M + 0 * 0) * 0 + (M * 1 + 0 * M_inv) * M_inv = M * M_inv := by ring1
      rw [h1, hInv]
    · change (y * M + M_inv * 0) * M + (y * 1 + M_inv * M_inv) * y = y
      have h1 : (y * M + M_inv * 0) * M + (y * 1 + M_inv * M_inv) * y =
          y * (M * M + y + M_inv * M_inv) := by ring1
      rw [h1, hY]; ring1
    · change (y * M + M_inv * 0) * 0 + (y * 1 + M_inv * M_inv) * M_inv = M_inv * (y + M_inv * M_inv)
      ring1
  have hRel : ABA = BAB := hABA_eq.trans hBAB_eq.symm
  -- Compute (ABA)² = -I!
  have hABA_sq : Mat2.mul ABA ABA = ⟨-1, 0, 0, -1⟩ := by
    rw [hABA_eq]
    have hMMi : (M * M) * (M_inv * M_inv) = 1 := by
      have h1 : (M * M) * (M_inv * M_inv) = (M * M_inv) * (M * M_inv) := by ring1
      rw [h1, hInv]; ring1
    have hM2y : M * M + y = 1 - M_inv * M_inv := by dsimp only [y]; ring1
    have hMi2y : y + M_inv * M_inv = 1 - M * M := by dsimp only [y]; ring1
    apply Mat2.ext
    · change M * (M * M + y) * (M * (M * M + y)) + 1 * y = -1
      rw [hM2y]
      have h1 : M * (1 - M_inv * M_inv) * (M * (1 - M_inv * M_inv)) + 1 * y =
          M * M - (1 + 1) * ((M * M) * (M_inv * M_inv)) +
            ((M * M) * (M_inv * M_inv)) * (M_inv * M_inv) + (1 - M * M - M_inv * M_inv) := by
        dsimp only [y]; ring1
      rw [h1, hMMi]; ring1
    · change M * (M * M + y) * 1 + 1 * (M_inv * (y + M_inv * M_inv)) = 0
      rw [hM2y, hMi2y]
      have h1 : M * (1 - M_inv * M_inv) * 1 + 1 * (M_inv * (1 - M * M)) =
          M - (M * M_inv) * M_inv + M_inv - (M_inv * M) * M := by ring1
      rw [h1, hInv, hInv']; ring1
    · change y * (M * (M * M + y)) + M_inv * (y + M_inv * M_inv) * y = 0
      rw [hM2y, hMi2y]
      have h1 : y * (M * (1 - M_inv * M_inv)) + M_inv * (1 - M * M) * y =
          y * (M - (M * M_inv) * M_inv + M_inv - (M_inv * M) * M) := by ring1
      rw [h1, hInv, hInv']; ring1
    · change y * 1 + M_inv * (y + M_inv * M_inv) * (M_inv * (y + M_inv * M_inv)) = -1
      rw [hMi2y]
      have h1 : y * 1 + M_inv * (1 - M * M) * (M_inv * (1 - M * M)) =
          (1 - M * M - M_inv * M_inv) + M_inv * M_inv -
            (1 + 1) * ((M * M) * (M_inv * M_inv)) +
            ((M * M) * (M_inv * M_inv)) * (M * M) := by
        dsimp only [y]; ring1
      rw [h1, hMMi]; ring1
  -- Compute diagonal and bottom-left of (adj A)^6:
  have hPowDiag : ∀ n : Nat, (mat2Pow (Mat2.adj A) n).c = 0 ∧
      (mat2Pow (Mat2.adj A) n).a = M_inv ^ n := by
    intro n
    induction n with
    | zero =>
        refine ⟨rfl, ?_⟩
        change (1 : R) = M_inv ^ 0; ring1
    | succ n ih =>
        refine ⟨?_, ?_⟩
        · change (-0 : R) * (mat2Pow (Mat2.adj A) n).a + M * (mat2Pow (Mat2.adj A) n).c = 0
          rw [ih.1]; ring1
        · change M_inv * (mat2Pow (Mat2.adj A) n).a + (-1 : R) * (mat2Pow (Mat2.adj A) n).c =
            M_inv ^ (n + 1)
          rw [ih.1, ih.2]; ring1
  have hLC : longMat.c = 0 := by
    dsimp only [longMat]
    rw [hABA_sq]
    change (mat2Pow (Mat2.adj A) 6).c * (-1) + (mat2Pow (Mat2.adj A) 6).d * 0 = 0
    rw [(hPowDiag 6).1]; ring1
  have hLA : longMat.a = -(M_inv * M_inv * M_inv * M_inv * M_inv * M_inv) := by
    dsimp only [longMat]
    rw [hABA_sq]
    change (mat2Pow (Mat2.adj A) 6).a * (-1) + (mat2Pow (Mat2.adj A) 6).b * 0 = _
    rw [(hPowDiag 6).2]
    ring1
  have hAPoly : aPolyTrefoil M longMat.a = 0 := by
    unfold aPolyTrefoil
    rw [hLA]
    have hProd : (M_inv * M_inv * M_inv * M_inv * M_inv * M_inv) * (M * M * M * M * M * M) = 1 := by
      have h1 : (M_inv * M_inv * M_inv * M_inv * M_inv * M_inv) * (M * M * M * M * M * M) =
          (M_inv * M) * (M_inv * M) * (M_inv * M) * (M_inv * M) * (M_inv * M) * (M_inv * M) := by
        ring1
      rw [h1, hInv']; ring1
    have hFac : -(M_inv * M_inv * M_inv * M_inv * M_inv * M_inv) * (M * M * M * M * M * M) + 1 = 0 := by
      have h1 : -(M_inv * M_inv * M_inv * M_inv * M_inv * M_inv) * (M * M * M * M * M * M) + 1 =
          -((M_inv * M_inv * M_inv * M_inv * M_inv * M_inv) * (M * M * M * M * M * M)) + 1 := by ring1
      rw [h1, hProd]; ring1
    rw [hFac]; ring1
  exact ⟨hDetA, hDetB, hRel, hLC, hLA, hAPoly⟩

/-- **Universal Figure-Eight `SL₂` Representation & A-Polynomial Theorem**:
Over any commutative ring `R`, any invertible `M` (`M * M_inv = 1`), and any `y : R` solving the
bivariate figure-eight Riley relation `y² + (M² + M⁻¹² - 3)(y - 1) = 0`, the matrices
`A = [[M, 1], [0, M⁻¹]]` and `B = [[M, 0], [y, M⁻¹]]` form a genuine `SL₂(R)` representation of
`π₁(S³ \ 4₁) = ⟨a, b | w a = b w⟩` (`w = a b⁻¹ a⁻¹ b`), and the preferred 0-framed longitude
`ℓ = w_rev · w` (`w_rev = b a⁻¹ b⁻¹ a`) preserves the meridian eigenvector `(1, 0)` with
eigenvalue `L = ℓ.a`, satisfying `aPolyFigureEightFactor M L = 0` and `aPolyFigureEight M L = 0`
identically. -/
theorem figureEight_sl2_aPoly_zero {R : Type} [CommRing R] (M M_inv y : R)
    (hInv : M * M_inv = 1)
    (hRiley : y * y + (M * M + M_inv * M_inv - (1 + 1 + 1)) * (y - 1) = 0) :
    let A := meridianA M M_inv
    let B := meridianB M M_inv y
    let W := Mat2.mul (Mat2.mul A (Mat2.adj B)) (Mat2.mul (Mat2.adj A) B)
    let Wrev := Mat2.mul (Mat2.mul B (Mat2.adj A)) (Mat2.mul (Mat2.adj B) A)
    let longMat := Mat2.mul Wrev W
    A.determinant = 1 ∧ B.determinant = 1 ∧
    Mat2.mul W A = Mat2.mul B W ∧
    longMat.c = 0 ∧
    longMat.a = M_inv * M_inv * (1 - y) - 1 + M * M * (y - (1 + 1)) + M * M * M * M ∧
    aPolyFigureEightFactor M longMat.a = 0 ∧
    aPolyFigureEight M longMat.a = 0 := by
  let A := meridianA M M_inv
  let B := meridianB M M_inv y
  let W := Mat2.mul (Mat2.mul A (Mat2.adj B)) (Mat2.mul (Mat2.adj A) B)
  let Wrev := Mat2.mul (Mat2.mul B (Mat2.adj A)) (Mat2.mul (Mat2.adj B) A)
  let longMat := Mat2.mul Wrev W
  have hInv' : M_inv * M = 1 := by rw [_root_.mul_comm]; exact hInv
  have hMMi2 : (M * M) * (M_inv * M_inv) = 1 := by
    have h1 : (M * M) * (M_inv * M_inv) = (M * M_inv) * (M * M_inv) := by ring1
    rw [h1, hInv]; ring1
  have hDetA : A.determinant = 1 := by
    change M * M_inv - 1 * 0 = 1; rw [hInv]; ring1
  have hDetB : B.determinant = 1 := by
    change M * M_inv - 0 * y = 1; rw [hInv]; ring1
  -- Compact closed forms for A·B⁻¹, A⁻¹·B, W, and Wrev:
  have hABi : Mat2.mul A (Mat2.adj B) = ⟨1 - y, M, -M_inv * y, 1⟩ := by
    apply Mat2.ext
    · change M * M_inv + 1 * (-y) = 1 - y; rw [hInv]; ring1
    · change M * (-0) + 1 * M = M; ring1
    · change 0 * M_inv + M_inv * (-y) = -M_inv * y; ring1
    · change 0 * (-0) + M_inv * M = 1; rw [hInv']; ring1
  have hAiB : Mat2.mul (Mat2.adj A) B = ⟨1 - y, -M_inv, M * y, 1⟩ := by
    apply Mat2.ext
    · change M_inv * M + (-1) * y = 1 - y; rw [hInv']; ring1
    · change M_inv * 0 + (-1) * M_inv = -M_inv; ring1
    · change (-0) * M + M * y = M * y; ring1
    · change (-0) * 0 + M * M_inv = 1; rw [hInv]; ring1
  have hBAi : Mat2.mul B (Mat2.adj A) = ⟨1, -M, M_inv * y, 1 - y⟩ := by
    apply Mat2.ext
    · change M * M_inv + 0 * (-0) = 1; rw [hInv]; ring1
    · change M * (-1) + 0 * M = -M; ring1
    · change y * M_inv + M_inv * (-0) = M_inv * y; ring1
    · change y * (-1) + M_inv * M = 1 - y; rw [hInv']; ring1
  have hBiA : Mat2.mul (Mat2.adj B) A = ⟨1, M_inv, -M * y, 1 - y⟩ := by
    apply Mat2.ext
    · change M_inv * M + (-0) * 0 = 1; rw [hInv']; ring1
    · change M_inv * 1 + (-0) * M_inv = M_inv; ring1
    · change (-y) * M + M * 0 = -M * y; ring1
    · change (-y) * 1 + M * M_inv = 1 - y; rw [hInv]; ring1
  have hW : W = ⟨1 - (1 + 1) * y + y * y + M * M * y, -M_inv + M_inv * y + M,
      -M_inv * y + M_inv * y * y + M * y, M_inv * M_inv * y + 1⟩ := by
    dsimp only [W]; rw [hABi, hAiB]
    apply Mat2.ext <;> (dsimp only [Mat2.mul, Matrix2.mul]; ring1)
  have hWrev : Wrev = ⟨1 + M * M * y, M_inv - M + M * y,
      M_inv * y - M * y + M * y * y, M_inv * M_inv * y + 1 - (1 + 1) * y + y * y⟩ := by
    dsimp only [Wrev]; rw [hBAi, hBiA]
    apply Mat2.ext <;> (dsimp only [Mat2.mul, Matrix2.mul]; ring1)
  -- Check W * A = B * W using hRiley:
  have hRel : Mat2.mul W A = Mat2.mul B W := by
    rw [hW]
    apply Mat2.ext
    · change (1 - (1 + 1) * y + y * y + M * M * y) * M + (-M_inv + M_inv * y + M) * 0 =
        M * (1 - (1 + 1) * y + y * y + M * M * y) + 0 * (-M_inv * y + M_inv * y * y + M * y)
      ring1
    · change (1 - (1 + 1) * y + y * y + M * M * y) * 1 + (-M_inv + M_inv * y + M) * M_inv =
        M * (-M_inv + M_inv * y + M) + 0 * (M_inv * M_inv * y + 1)
      have h1 : (1 - (1 + 1) * y + y * y + M * M * y) * 1 + (-M_inv + M_inv * y + M) * M_inv -
          (M * (-M_inv + M_inv * y + M) + 0 * (M_inv * M_inv * y + 1)) =
          (y * y + (M * M + M_inv * M_inv - (1 + 1 + 1)) * (y - 1)) +
            (M * M_inv - 1) * ((1 + 1) - y) := by ring1
      have hZ : (1 - (1 + 1) * y + y * y + M * M * y) * 1 + (-M_inv + M_inv * y + M) * M_inv -
          (M * (-M_inv + M_inv * y + M) + 0 * (M_inv * M_inv * y + 1)) = 0 := by
        rw [h1, hRiley, hInv]; ring1
      have hEq : (1 - (1 + 1) * y + y * y + M * M * y) * 1 + (-M_inv + M_inv * y + M) * M_inv =
          ((1 - (1 + 1) * y + y * y + M * M * y) * 1 + (-M_inv + M_inv * y + M) * M_inv -
            (M * (-M_inv + M_inv * y + M) + 0 * (M_inv * M_inv * y + 1))) +
          (M * (-M_inv + M_inv * y + M) + 0 * (M_inv * M_inv * y + 1)) := by ring1
      rw [hEq, hZ]; ring1
    · change (-M_inv * y + M_inv * y * y + M * y) * M + (M_inv * M_inv * y + 1) * 0 =
        y * (1 - (1 + 1) * y + y * y + M * M * y) + M_inv * (-M_inv * y + M_inv * y * y + M * y)
      have h1 : (-M_inv * y + M_inv * y * y + M * y) * M + (M_inv * M_inv * y + 1) * 0 -
          (y * (1 - (1 + 1) * y + y * y + M * M * y) + M_inv * (-M_inv * y + M_inv * y * y + M * y)) =
          -y * (y * y + (M * M + M_inv * M_inv - (1 + 1 + 1)) * (y - 1)) +
            (M * M_inv - 1) * (y * y - (1 + 1) * y) := by ring1
      have hZ : (-M_inv * y + M_inv * y * y + M * y) * M + (M_inv * M_inv * y + 1) * 0 -
          (y * (1 - (1 + 1) * y + y * y + M * M * y) + M_inv * (-M_inv * y + M_inv * y * y + M * y)) = 0 := by
        rw [h1, hRiley, hInv]; ring1
      have hEq : (-M_inv * y + M_inv * y * y + M * y) * M + (M_inv * M_inv * y + 1) * 0 =
          ((-M_inv * y + M_inv * y * y + M * y) * M + (M_inv * M_inv * y + 1) * 0 -
            (y * (1 - (1 + 1) * y + y * y + M * M * y) + M_inv * (-M_inv * y + M_inv * y * y + M * y))) +
          (y * (1 - (1 + 1) * y + y * y + M * M * y) + M_inv * (-M_inv * y + M_inv * y * y + M * y)) := by
        ring1
      rw [hEq, hZ]; ring1
    · change (-M_inv * y + M_inv * y * y + M * y) * 1 + (M_inv * M_inv * y + 1) * M_inv =
        y * (-M_inv + M_inv * y + M) + M_inv * (M_inv * M_inv * y + 1)
      ring1
  -- Clear M_inv by multiplying by M^2 so polynomial identities are pure ring1!
  have hRileyM2 : M * M * (y * y) + (M * M * M * M - (1 + 1 + 1) * (M * M) + 1) * (y - 1) = 0 := by
    have h1 : M * M * (y * y + (M * M + M_inv * M_inv - (1 + 1 + 1)) * (y - 1)) =
        M * M * (y * y) + (M * M * M * M - (1 + 1 + 1) * (M * M) + (M * M) * (M_inv * M_inv)) * (y - 1) := by
      ring1
    rw [hMMi2] at h1
    rw [← h1, hRiley]; ring1
  -- Prove longMat.c = 0 by clearing M^3:
  have hLC : longMat.c = 0 := by
    have hM3 : M * M * M * longMat.c = 0 := by
      dsimp only [longMat]
      rw [hWrev, hW]
      change M * M * M * ((M_inv * y - M * y + M * y * y) * (1 - (1 + 1) * y + y * y + M * M * y) +
        (M_inv * M_inv * y + 1 - (1 + 1) * y + y * y) * (-M_inv * y + M_inv * y * y + M * y)) = 0
      -- Substitute M * M_inv = 1 by expanding M^3 into factors matching M_inv:
      have hStep : M * M * M * ((M_inv * y - M * y + M * y * y) * (1 - (1 + 1) * y + y * y + M * M * y) +
          (M_inv * M_inv * y + 1 - (1 + 1) * y + y * y) * (-M_inv * y + M_inv * y * y + M * y)) =
          (M * M * (M * M_inv * y - M * M * y + M * M * y * y)) * (1 - (1 + 1) * y + y * y + M * M * y) +
          ((M * M) * (M_inv * M_inv) * y + M * M * (1 - (1 + 1) * y + y * y)) *
            (-(M * M_inv) * y + (M * M_inv) * y * y + M * M * y) := by ring1
      rw [hStep, hInv, hMMi2]
      have hFac : (M * M * (1 * y - M * M * y + M * M * y * y)) * (1 - (1 + 1) * y + y * y + M * M * y) +
          (1 * y + M * M * (1 - (1 + 1) * y + y * y)) * (-1 * y + 1 * y * y + M * M * y) =
          (1 + M * M) * (y * y) *
            (M * M * (y * y) + (M * M * M * M - (1 + 1 + 1) * (M * M) + 1) * (y - 1)) := by ring1
      rw [hFac, hRileyM2]; ring1
    have hCancel : (M_inv * M_inv * M_inv) * (M * M * M * longMat.c) = longMat.c := by
      have h1 : (M_inv * M_inv * M_inv) * (M * M * M * longMat.c) =
          (M_inv * M) * (M_inv * M) * (M_inv * M) * longMat.c := by ring1
      rw [h1, hInv']; ring1
    rw [← hCancel, hM3]; ring1
  -- Prove longMat.a = L0 by clearing M^2:
  let L0 : R := M_inv * M_inv * (1 - y) - 1 + M * M * (y - (1 + 1)) + M * M * M * M
  have hLA : longMat.a = L0 := by
    have hM2 : M * M * (longMat.a - L0) = 0 := by
      dsimp only [longMat, L0]
      rw [hWrev, hW]
      change M * M * ((1 + M * M * y) * (1 - (1 + 1) * y + y * y + M * M * y) +
          (M_inv - M + M * y) * (-M_inv * y + M_inv * y * y + M * y) -
          (M_inv * M_inv * (1 - y) - 1 + M * M * (y - (1 + 1)) + M * M * M * M)) = 0
      have hStep : M * M * ((1 + M * M * y) * (1 - (1 + 1) * y + y * y + M * M * y) +
          (M_inv - M + M * y) * (-M_inv * y + M_inv * y * y + M * y) -
          (M_inv * M_inv * (1 - y) - 1 + M * M * (y - (1 + 1)) + M * M * M * M)) =
          M * M * (1 + M * M * y) * (1 - (1 + 1) * y + y * y + M * M * y) +
          ((M * M_inv) - M * M + M * M * y) * (-(M * M_inv) * y + (M * M_inv) * y * y + M * M * y) -
          ((M * M) * (M_inv * M_inv) * (1 - y) - M * M + M * M * M * M * (y - (1 + 1)) +
            M * M * M * M * M * M) := by ring1
      rw [hStep, hInv, hMMi2]
      have hFac : M * M * (1 + M * M * y) * (1 - (1 + 1) * y + y * y + M * M * y) +
          (1 - M * M + M * M * y) * (-1 * y + 1 * y * y + M * M * y) -
          (1 * (1 - y) - M * M + M * M * M * M * (y - (1 + 1)) + M * M * M * M * M * M) =
          (1 + y) * (1 + M * M) *
            (M * M * (y * y) + (M * M * M * M - (1 + 1 + 1) * (M * M) + 1) * (y - 1)) := by ring1
      rw [hFac, hRileyM2]; ring1
    have hDiff : longMat.a - L0 = 0 := by
      have hCancel : (M_inv * M_inv) * (M * M * (longMat.a - L0)) = longMat.a - L0 := by
        have h1 : (M_inv * M_inv) * (M * M * (longMat.a - L0)) =
            (M_inv * M) * (M_inv * M) * (longMat.a - L0) := by ring1
        rw [h1, hInv']; ring1
      rw [← hCancel, hM2]; ring1
    have hEq : longMat.a = (longMat.a - L0) + L0 := by ring1
    rw [hEq, hDiff]; ring1
  -- Prove aPolyFigureEightFactor M longMat.a = 0 by clearing M^4:
  have hAFac : aPolyFigureEightFactor M longMat.a = 0 := by
    rw [hLA]
    have hM2L0 : M * M * L0 = (1 - y) - M * M + M * M * M * M * (y - (1 + 1)) +
        M * M * M * M * M * M := by
      dsimp only [L0]
      have h1 : M * M * (M_inv * M_inv * (1 - y) - 1 + M * M * (y - (1 + 1)) + M * M * M * M) =
          (M * M) * (M_inv * M_inv) * (1 - y) - M * M + M * M * M * M * (y - (1 + 1)) +
            M * M * M * M * M * M := by ring1
      rw [h1, hMMi2]; ring1
    have hM4 : (M * M * M * M) * aPolyFigureEightFactor M L0 = 0 := by
      unfold aPolyFigureEightFactor
      dsimp only
      have hSub : (M * M * M * M) *
          (-(M * M * (M * M)) +
            L0 * (1 - M * M - (1 + 1) * (M * M * (M * M)) -
              M * M * (M * M) * (M * M) + M * M * (M * M) * (M * M * (M * M))) -
            L0 * L0 * (M * M * (M * M))) =
          -(M * M * M * M) * (M * M * M * M) +
          (M * M) * (M * M * L0) *
            (1 - M * M - (1 + 1) * (M * M * M * M) - M * M * M * M * M * M +
              M * M * M * M * M * M * M * M) -
          (M * M * L0) * (M * M * L0) * (M * M * M * M) := by ring1
      rw [hSub, hM2L0]
      have hId : -(M * M * M * M) * (M * M * M * M) +
          M * M * ((1 - y) - M * M + M * M * M * M * (y - (1 + 1)) + M * M * M * M * M * M) *
            (1 - M * M - (1 + 1) * (M * M * M * M) - M * M * M * M * M * M +
              M * M * M * M * M * M * M * M) -
          ((1 - y) - M * M + M * M * M * M * (y - (1 + 1)) + M * M * M * M * M * M) *
            ((1 - y) - M * M + M * M * M * M * (y - (1 + 1)) + M * M * M * M * M * M) *
            (M * M * M * M) =
          -(1 - M * M * M * M) * (1 - M * M * M * M) * (M * M) *
            (M * M * (y * y) + (M * M * M * M - (1 + 1 + 1) * (M * M) + 1) * (y - 1)) := by ring1
      rw [hId, hRileyM2]; ring1
    have hCancel : (M_inv * M_inv * M_inv * M_inv) *
        ((M * M * M * M) * aPolyFigureEightFactor M L0) = aPolyFigureEightFactor M L0 := by
      have h1 : (M_inv * M_inv * M_inv * M_inv) *
          ((M * M * M * M) * aPolyFigureEightFactor M L0) =
          (M_inv * M) * (M_inv * M) * (M_inv * M) * (M_inv * M) *
            aPolyFigureEightFactor M L0 := by ring1
      rw [h1, hInv']; ring1
    rw [← hCancel, hM4]; ring1
  have hAPoly : aPolyFigureEight M longMat.a = 0 := by
    unfold aPolyFigureEight
    rw [hAFac]; ring1
  exact ⟨hDetA, hDetB, hRel, hLC, hLA, hAFac, hAPoly⟩

/-- Exact commutativity characterization for non-parabolic meridian pairs `(A(M), B(M, y))`:
`A · B = B · A ↔ y = 0 ∧ M = M⁻¹` (hence `isNonAbelian A B ↔ ¬ (y = 0 ∧ M = M⁻¹)`). -/
theorem meridian_comm_iff {R : Type} [CommRing R] (M M_inv y : R) :
    Mat2.mul (meridianA M M_inv) (meridianB M M_inv y) =
      Mat2.mul (meridianB M M_inv y) (meridianA M M_inv) ↔
      (y = 0 ∧ M = M_inv) := by
  constructor
  · intro hComm
    have hA := congrArg Matrix2.a hComm
    have hB := congrArg Matrix2.b hComm
    change M * M + 1 * y = M * M + 0 * 0 at hA
    change M * 0 + 1 * M_inv = M * 1 + 0 * M_inv at hB
    refine ⟨?_, ?_⟩
    · have h1 : y = (M * M + 1 * y) - (M * M + 0 * 0) := by ring1
      rw [h1, hA]; ring1
    · have h1 : M = M * 1 + 0 * M_inv := by ring1
      have h2 : M_inv = M * 0 + 1 * M_inv := by ring1
      rw [h1, ← hB, ← h2]
  · rintro ⟨hy0, hMM⟩
    rw [hy0, ← hMM]
    apply Mat2.ext
    · change M * M + 1 * 0 = M * M + 0 * 0; ring1
    · change M * 0 + 1 * M = M * 1 + 0 * M; ring1
    · change 0 * M + M * 0 = 0 * M + M * 0; rfl
    · change 0 * 0 + M * M = 0 * 1 + M * M; ring1

/-- Exact bidirectional trefoil Wirtinger relation: over any commutative ring `R` with
`M * M_inv = 1`, `A B A = B A B ↔ y = 1 - M² - M⁻¹²`. -/
theorem trefoil_sl2_rel_iff {R : Type} [CommRing R] (M M_inv y : R) (hInv : M * M_inv = 1) :
    let A := meridianA M M_inv
    let B := meridianB M M_inv y
    Mat2.mul (Mat2.mul A B) A = Mat2.mul (Mat2.mul B A) B ↔
      y = 1 - M * M - M_inv * M_inv := by
  constructor
  · intro hRel
    have hB := congrArg Matrix2.b hRel
    change (M * M + 1 * y) * 1 + (M * 0 + 1 * M_inv) * M_inv =
      (M * M + 0 * 0) * 0 + (M * 1 + 0 * M_inv) * M_inv at hB
    have h1 : y = ((M * M + 1 * y) * 1 + (M * 0 + 1 * M_inv) * M_inv) -
        M * M - M_inv * M_inv := by ring1
    have h2 : (M * M + 0 * 0) * 0 + (M * 1 + 0 * M_inv) * M_inv = M * M_inv := by ring1
    rw [h1, hB, h2, hInv]
  · intro hy
    rw [hy]
    exact (trefoil_sl2_aPoly_zero M M_inv hInv).2.2.1

/-- Complete peripheral-subgroup & non-abelianness certificate for the trefoil `SL₂(R)`
representation: `det ℓ = 1`, `ℓ · A = A · ℓ`, `ℓ.a · ℓ.d = 1`, `ℓ.a · M⁶ + 1 = 0`, and
unconditional non-abelianness whenever `(1 : R) ≠ 0`. -/
theorem trefoil_sl2_peripheral {R : Type} [CommRing R] (M M_inv : R) (hInv : M * M_inv = 1) :
    let y := 1 - M * M - M_inv * M_inv
    let A := meridianA M M_inv
    let B := meridianB M M_inv y
    let ABA := Mat2.mul (Mat2.mul A B) A
    let longMat := Mat2.mul (mat2Pow (Mat2.adj A) 6) (Mat2.mul ABA ABA)
    longMat.determinant = 1 ∧
    Mat2.mul longMat A = Mat2.mul A longMat ∧
    longMat.a * longMat.d = 1 ∧
    longMat.a * (M * M * M * M * M * M) + 1 = 0 ∧
    ((1 : R) ≠ 0 → Mat2.isNonAbelian A B) := by
  let y := 1 - M * M - M_inv * M_inv
  let A := meridianA M M_inv
  let B := meridianB M M_inv y
  let ABA := Mat2.mul (Mat2.mul A B) A
  let longMat := Mat2.mul (mat2Pow (Mat2.adj A) 6) (Mat2.mul ABA ABA)
  have hT := trefoil_sl2_aPoly_zero M M_inv hInv
  have hDetA : A.determinant = 1 := hT.1
  have hDetB : B.determinant = 1 := hT.2.1
  have hDetPow : ∀ n : Nat, (mat2Pow (Mat2.adj A) n).determinant = 1 := by
    intro n
    induction n with
    | zero => exact Mat2.det_id
    | succ n ih =>
        change (Mat2.mul (Mat2.adj A) (mat2Pow (Mat2.adj A) n)).determinant = 1
        rw [Mat2.det_mul, Mat2.det_adj, hDetA, ih]; ring1
  have hDetABA : ABA.determinant = 1 := by
    dsimp only [ABA]; rw [Mat2.det_mul, Mat2.det_mul, hDetA, hDetB]; ring1
  have hDetL : longMat.determinant = 1 := by
    dsimp only [longMat]; rw [Mat2.det_mul, hDetPow 6, Mat2.det_mul, hDetABA]; ring1
  have hPowComm : ∀ n : Nat, Mat2.mul (mat2Pow (Mat2.adj A) n) A = Mat2.mul A (mat2Pow (Mat2.adj A) n) := by
    intro n
    induction n with
    | zero =>
        change Mat2.mul Mat2.id A = Mat2.mul A Mat2.id
        rw [Mat2.id_mul, Mat2.mul_id]
    | succ n ih =>
        change Mat2.mul (Mat2.mul (Mat2.adj A) (mat2Pow (Mat2.adj A) n)) A =
          Mat2.mul A (Mat2.mul (Mat2.adj A) (mat2Pow (Mat2.adj A) n))
        rw [Mat2.mul_assoc, ih, ← Mat2.mul_assoc, Mat2.adj_mul_of_det_one hDetA,
            ← Mat2.mul_assoc, Mat2.mul_adj_of_det_one hDetA]
  have hABA_sq_comm : Mat2.mul (Mat2.mul ABA ABA) A = Mat2.mul A (Mat2.mul ABA ABA) := by
    have hRel : ABA = Mat2.mul (Mat2.mul B A) B := hT.2.2.1
    have hL : Mat2.mul (Mat2.mul ABA ABA) A =
        Mat2.mul A (Mat2.mul B (Mat2.mul A (Mat2.mul B (Mat2.mul A (Mat2.mul B A))))) := by
      conv_lhs => lhs; rhs; rw [hRel]
      dsimp only [ABA]
      repeat rw [Mat2.mul_assoc]
    have hR : Mat2.mul A (Mat2.mul ABA ABA) =
        Mat2.mul A (Mat2.mul B (Mat2.mul A (Mat2.mul B (Mat2.mul A (Mat2.mul B A))))) := by
      conv_lhs => rhs; lhs; rw [hRel]
      dsimp only [ABA]
      repeat rw [Mat2.mul_assoc]
    exact hL.trans hR.symm
  have hComm : Mat2.mul longMat A = Mat2.mul A longMat := by
    dsimp only [longMat]
    rw [Mat2.mul_assoc, hABA_sq_comm, ← Mat2.mul_assoc, hPowComm 6, Mat2.mul_assoc]
  have hAD : longMat.a * longMat.d = 1 := by
    have hLC : longMat.c = 0 := hT.2.2.2.1
    have hD : longMat.a * longMat.d - longMat.b * longMat.c = 1 := hDetL
    rw [hLC] at hD
    have h1 : longMat.a * longMat.d = (longMat.a * longMat.d - longMat.b * 0) := by ring1
    rw [h1, hD]
  have hLM6 : longMat.a * (M * M * M * M * M * M) + 1 = 0 := by
    rw [hT.2.2.2.2.1]
    have hInv' : M_inv * M = 1 := by rw [_root_.mul_comm]; exact hInv
    have h1 : -(M_inv * M_inv * M_inv * M_inv * M_inv * M_inv) * (M * M * M * M * M * M) + 1 =
        -((M_inv * M) * (M_inv * M) * (M_inv * M) * (M_inv * M) * (M_inv * M) * (M_inv * M)) + 1 := by ring1
    rw [h1, hInv']; ring1
  have hNA : (1 : R) ≠ 0 → Mat2.isNonAbelian A B := by
    intro h10 hCommAB
    rcases (meridian_comm_iff M M_inv y).mp hCommAB with ⟨hy0, hMM⟩
    have hM2 : M * M = 1 := by rw [← hInv, ← hMM]
    have hMi2 : M_inv * M_inv = 1 := by rw [← hMM, hM2]
    have hNeg1 : (-1 : R) = 0 := by
      have hY0 : 1 - M * M - M_inv * M_inv = 0 := hy0
      rw [hM2, hMi2] at hY0
      have hEq : (-1 : R) = 1 - 1 - 1 := by ring1
      rw [hEq, hY0]
    apply h10
    have hEq : (1 : R) = -(-1) := by ring1
    rw [hEq, hNeg1]; ring1
  exact ⟨hDetL, hComm, hAD, hLM6, hNA⟩

/-- Exact bidirectional figure-eight Wirtinger relation: over any commutative ring `R` with
`M * M_inv = 1`, `W · A = B · W ↔ y² + (M² + M⁻¹² - 3)(y - 1) = 0`. -/
theorem figureEight_sl2_rel_iff {R : Type} [CommRing R] (M M_inv y : R) (hInv : M * M_inv = 1) :
    let A := meridianA M M_inv
    let B := meridianB M M_inv y
    let W := Mat2.mul (Mat2.mul A (Mat2.adj B)) (Mat2.mul (Mat2.adj A) B)
    Mat2.mul W A = Mat2.mul B W ↔
      y * y + (M * M + M_inv * M_inv - (1 + 1 + 1)) * (y - 1) = 0 := by
  let A := meridianA M M_inv
  let B := meridianB M M_inv y
  let W := Mat2.mul (Mat2.mul A (Mat2.adj B)) (Mat2.mul (Mat2.adj A) B)
  have hInv' : M_inv * M = 1 := by rw [_root_.mul_comm]; exact hInv
  constructor
  · intro hRel
    have hABi : Mat2.mul A (Mat2.adj B) = ⟨1 - y, M, -M_inv * y, 1⟩ := by
      apply Mat2.ext
      · change M * M_inv + 1 * (-y) = 1 - y; rw [hInv]; ring1
      · change M * (-0) + 1 * M = M; ring1
      · change 0 * M_inv + M_inv * (-y) = -M_inv * y; ring1
      · change 0 * (-0) + M_inv * M = 1; rw [hInv']; ring1
    have hAiB : Mat2.mul (Mat2.adj A) B = ⟨1 - y, -M_inv, M * y, 1⟩ := by
      apply Mat2.ext
      · change M_inv * M + (-1) * y = 1 - y; rw [hInv']; ring1
      · change M_inv * 0 + (-1) * M_inv = -M_inv; ring1
      · change (-0) * M + M * y = M * y; ring1
      · change (-0) * 0 + M * M_inv = 1; rw [hInv]; ring1
    have hW : W = ⟨1 - (1 + 1) * y + y * y + M * M * y, -M_inv + M_inv * y + M,
        -M_inv * y + M_inv * y * y + M * y, M_inv * M_inv * y + 1⟩ := by
      dsimp only [W]; rw [hABi, hAiB]
      apply Mat2.ext <;> (dsimp only [Mat2.mul, Matrix2.mul]; ring1)
    have hRel' : Mat2.mul W A = Mat2.mul B W := hRel
    have hB : (Mat2.mul W A).b = (Mat2.mul B W).b := congrArg Matrix2.b hRel'
    rw [hW] at hB
    change (1 - (1 + 1) * y + y * y + M * M * y) * 1 + (-M_inv + M_inv * y + M) * M_inv =
      M * (-M_inv + M_inv * y + M) + 0 * (M_inv * M_inv * y + 1) at hB
    have h1 : (1 - (1 + 1) * y + y * y + M * M * y) * 1 + (-M_inv + M_inv * y + M) * M_inv -
        (M * (-M_inv + M_inv * y + M) + 0 * (M_inv * M_inv * y + 1)) =
        (y * y + (M * M + M_inv * M_inv - (1 + 1 + 1)) * (y - 1)) +
          (M * M_inv - 1) * ((1 + 1) - y) := by ring1
    have hDiff0 : (1 - (1 + 1) * y + y * y + M * M * y) * 1 + (-M_inv + M_inv * y + M) * M_inv -
        (M * (-M_inv + M_inv * y + M) + 0 * (M_inv * M_inv * y + 1)) = 0 := by
      rw [hB]; ring1
    rw [h1, hInv] at hDiff0
    have hEq : y * y + (M * M + M_inv * M_inv - (1 + 1 + 1)) * (y - 1) =
        (y * y + (M * M + M_inv * M_inv - (1 + 1 + 1)) * (y - 1)) + (1 - 1) * ((1 + 1) - y) := by ring1
    rw [hEq, hDiff0]
  · intro hRiley
    exact (figureEight_sl2_aPoly_zero M M_inv y hInv hRiley).2.2.1

/-- Complete peripheral-subgroup & non-abelianness certificate for the figure-eight `SL₂(R)`
representation: `det ℓ = 1`, `W_rev · B = A · W_rev`, `ℓ · A = A · ℓ`, `ℓ.a · ℓ.d = 1`, and
unconditional non-abelianness whenever `(1 : R) ≠ 0`. -/
theorem figureEight_sl2_peripheral {R : Type} [CommRing R] (M M_inv y : R)
    (hInv : M * M_inv = 1)
    (hRiley : y * y + (M * M + M_inv * M_inv - (1 + 1 + 1)) * (y - 1) = 0) :
    let A := meridianA M M_inv
    let B := meridianB M M_inv y
    let W := Mat2.mul (Mat2.mul A (Mat2.adj B)) (Mat2.mul (Mat2.adj A) B)
    let Wrev := Mat2.mul (Mat2.mul B (Mat2.adj A)) (Mat2.mul (Mat2.adj B) A)
    let longMat := Mat2.mul Wrev W
    longMat.determinant = 1 ∧
    Mat2.mul Wrev B = Mat2.mul A Wrev ∧
    Mat2.mul longMat A = Mat2.mul A longMat ∧
    longMat.a * longMat.d = 1 ∧
    ((1 : R) ≠ 0 → Mat2.isNonAbelian A B) := by
  let A := meridianA M M_inv
  let B := meridianB M M_inv y
  let W := Mat2.mul (Mat2.mul A (Mat2.adj B)) (Mat2.mul (Mat2.adj A) B)
  let Wrev := Mat2.mul (Mat2.mul B (Mat2.adj A)) (Mat2.mul (Mat2.adj B) A)
  let longMat := Mat2.mul Wrev W
  have hInv' : M_inv * M = 1 := by rw [_root_.mul_comm]; exact hInv
  have hF := figureEight_sl2_aPoly_zero M M_inv y hInv hRiley
  have hDetA : A.determinant = 1 := hF.1
  have hDetB : B.determinant = 1 := hF.2.1
  have hDetW : W.determinant = 1 := by
    dsimp only [W]; rw [Mat2.det_mul, Mat2.det_mul, Mat2.det_mul, Mat2.det_adj, Mat2.det_adj,
      hDetA, hDetB]; ring1
  have hDetWrev : Wrev.determinant = 1 := by
    dsimp only [Wrev]; rw [Mat2.det_mul, Mat2.det_mul, Mat2.det_mul, Mat2.det_adj, Mat2.det_adj,
      hDetA, hDetB]; ring1
  have hDetL : longMat.determinant = 1 := by
    dsimp only [longMat]; rw [Mat2.det_mul, hDetWrev, hDetW]; ring1
  have hBAi : Mat2.mul B (Mat2.adj A) = ⟨1, -M, M_inv * y, 1 - y⟩ := by
    apply Mat2.ext
    · change M * M_inv + 0 * (-0) = 1; rw [hInv]; ring1
    · change M * (-1) + 0 * M = -M; ring1
    · change y * M_inv + M_inv * (-0) = M_inv * y; ring1
    · change y * (-1) + M_inv * M = 1 - y; rw [hInv']; ring1
  have hBiA : Mat2.mul (Mat2.adj B) A = ⟨1, M_inv, -M * y, 1 - y⟩ := by
    apply Mat2.ext
    · change M_inv * M + (-0) * 0 = 1; rw [hInv']; ring1
    · change M_inv * 1 + (-0) * M_inv = M_inv; ring1
    · change (-y) * M + M * 0 = -M * y; ring1
    · change (-y) * 1 + M * M_inv = 1 - y; rw [hInv]; ring1
  have hWrev : Wrev = ⟨1 + M * M * y, M_inv - M + M * y,
      M_inv * y - M * y + M * y * y, M_inv * M_inv * y + 1 - (1 + 1) * y + y * y⟩ := by
    dsimp only [Wrev]; rw [hBAi, hBiA]
    apply Mat2.ext <;> (dsimp only [Mat2.mul, Matrix2.mul]; ring1)
  have hWrevRel : Mat2.mul Wrev B = Mat2.mul A Wrev := by
    rw [hWrev]
    apply Mat2.ext
    · change (1 + M * M * y) * M + (M_inv - M + M * y) * y =
        M * (1 + M * M * y) + 1 * (M_inv * y - M * y + M * y * y)
      ring1
    · change (1 + M * M * y) * 0 + (M_inv - M + M * y) * M_inv =
        M * (M_inv - M + M * y) + 1 * (M_inv * M_inv * y + 1 - (1 + 1) * y + y * y)
      have h1 : M * (M_inv - M + M * y) + 1 * (M_inv * M_inv * y + 1 - (1 + 1) * y + y * y) -
          ((1 + M * M * y) * 0 + (M_inv - M + M * y) * M_inv) =
          (y * y + (M * M + M_inv * M_inv - (1 + 1 + 1)) * (y - 1)) +
            (M * M_inv - 1) * ((1 + 1) - y) := by ring1
      have hZ : M * (M_inv - M + M * y) + 1 * (M_inv * M_inv * y + 1 - (1 + 1) * y + y * y) -
          ((1 + M * M * y) * 0 + (M_inv - M + M * y) * M_inv) = 0 := by
        rw [h1, hRiley, hInv]; ring1
      have hEq : (1 + M * M * y) * 0 + (M_inv - M + M * y) * M_inv =
          (M * (M_inv - M + M * y) + 1 * (M_inv * M_inv * y + 1 - (1 + 1) * y + y * y)) -
          (M * (M_inv - M + M * y) + 1 * (M_inv * M_inv * y + 1 - (1 + 1) * y + y * y) -
            ((1 + M * M * y) * 0 + (M_inv - M + M * y) * M_inv)) := by ring1
      rw [hEq, hZ]; ring1
    · change (M_inv * y - M * y + M * y * y) * M +
          (M_inv * M_inv * y + 1 - (1 + 1) * y + y * y) * y =
        0 * (1 + M * M * y) + M_inv * (M_inv * y - M * y + M * y * y)
      have h1 : (M_inv * y - M * y + M * y * y) * M +
            (M_inv * M_inv * y + 1 - (1 + 1) * y + y * y) * y -
          (0 * (1 + M * M * y) + M_inv * (M_inv * y - M * y + M * y * y)) =
          y * (y * y + (M * M + M_inv * M_inv - (1 + 1 + 1)) * (y - 1)) +
            (M * M_inv - 1) * ((1 + 1) * y - y * y) := by ring1
      have hZ : (M_inv * y - M * y + M * y * y) * M +
            (M_inv * M_inv * y + 1 - (1 + 1) * y + y * y) * y -
          (0 * (1 + M * M * y) + M_inv * (M_inv * y - M * y + M * y * y)) = 0 := by
        rw [h1, hRiley, hInv]; ring1
      have hEq : (M_inv * y - M * y + M * y * y) * M +
            (M_inv * M_inv * y + 1 - (1 + 1) * y + y * y) * y =
          ((M_inv * y - M * y + M * y * y) * M +
            (M_inv * M_inv * y + 1 - (1 + 1) * y + y * y) * y -
            (0 * (1 + M * M * y) + M_inv * (M_inv * y - M * y + M * y * y))) +
          (0 * (1 + M * M * y) + M_inv * (M_inv * y - M * y + M * y * y)) := by ring1
      rw [hEq, hZ]; ring1
    · change (M_inv * y - M * y + M * y * y) * 0 +
          (M_inv * M_inv * y + 1 - (1 + 1) * y + y * y) * M_inv =
        0 * (M_inv - M + M * y) + M_inv * (M_inv * M_inv * y + 1 - (1 + 1) * y + y * y)
      ring1
  have hComm : Mat2.mul longMat A = Mat2.mul A longMat := by
    dsimp only [longMat]
    rw [Mat2.mul_assoc, hF.2.2.1, ← Mat2.mul_assoc, hWrevRel, Mat2.mul_assoc]
  have hAD : longMat.a * longMat.d = 1 := by
    have hLC : longMat.c = 0 := hF.2.2.2.1
    have hD : longMat.a * longMat.d - longMat.b * longMat.c = 1 := hDetL
    rw [hLC] at hD
    have h1 : longMat.a * longMat.d = (longMat.a * longMat.d - longMat.b * 0) := by ring1
    rw [h1, hD]
  have hNA : (1 : R) ≠ 0 → Mat2.isNonAbelian A B := by
    intro h10 hCommAB
    rcases (meridian_comm_iff M M_inv y).mp hCommAB with ⟨hy0, hMM⟩
    have hM2 : M * M = 1 := by rw [← hInv, ← hMM]
    have hMi2 : M_inv * M_inv = 1 := by rw [← hMM, hM2]
    have h1Eq0 : (1 : R) = 0 := by
      have hR := hRiley
      rw [hy0, hM2, hMi2] at hR
      have hEq : (1 : R) = 0 * 0 + (1 + 1 - (1 + 1 + 1)) * (0 - 1) := by ring1
      rw [hEq, hR]
    exact h10 h1Eq0
  exact ⟨hDetL, hWrevRel, hComm, hAD, hNA⟩

/-- Certified non-abelian `SL₂(ℚ)` representation of the trefoil `3₁` at `M = 2`, realizing
`(M, L) = (2, -1/64)` on the A-polynomial curve `A_{3₁}(M, L) = 0`. -/
theorem trefoil_rational_aPoly_witness :
    let M : Rational := (2 : Rational)
    let M_inv : Rational := (1 : Rational) / (2 : Rational)
    let y : Rational := 1 - M * M - M_inv * M_inv
    let A := meridianA M M_inv
    let B := meridianB M M_inv y
    let ABA := Mat2.mul (Mat2.mul A B) A
    let longMat := Mat2.mul (mat2Pow (Mat2.adj A) 6) (Mat2.mul ABA ABA)
    ABA = Mat2.mul (Mat2.mul B A) B ∧
    Mat2.isNonAbelian A B ∧
    longMat.a = (-1 : Rational) / (64 : Rational) ∧
    aPolyTrefoil M longMat.a = 0 := by
  let M : Rational := (2 : Rational)
  let M_inv : Rational := (1 : Rational) / (2 : Rational)
  have hInv : M * M_inv = 1 := by decide +kernel
  have hT := trefoil_sl2_aPoly_zero M M_inv hInv
  have hNA : Mat2.isNonAbelian (meridianA M M_inv) (meridianB M M_inv (1 - M * M - M_inv * M_inv)) := by
    unfold Mat2.isNonAbelian; decide +kernel
  have hL : -(M_inv * M_inv * M_inv * M_inv * M_inv * M_inv) = (-1 : Rational) / (64 : Rational) := by
    decide +kernel
  exact ⟨hT.2.2.1, hNA, hT.2.2.2.2.1.trans hL, hT.2.2.2.2.2⟩

/-- Certified non-abelian `SL₂(ℚ(i))` representation of the trefoil `3₁` over the Gaussian field
at `M = 1 + i`, realizing `(M, L) = (1 + i, -i/8)` on `A_{3₁}(M, L) = 0`. -/
theorem trefoil_gaussian_aPoly_witness :
    let M : Canonical := ⟨1, 1⟩
    let M_inv : Canonical := ⟨(1 : Rational) / (2 : Rational), (-1 : Rational) / (2 : Rational)⟩
    let y : Canonical := 1 - M * M - M_inv * M_inv
    let A := meridianA M M_inv
    let B := meridianB M M_inv y
    let ABA := Mat2.mul (Mat2.mul A B) A
    let longMat := Mat2.mul (mat2Pow (Mat2.adj A) 6) (Mat2.mul ABA ABA)
    ABA = Mat2.mul (Mat2.mul B A) B ∧
    Mat2.isNonAbelian A B ∧
    longMat.a = ⟨0, (-1 : Rational) / (8 : Rational)⟩ ∧
    aPolyTrefoil M longMat.a = 0 := by
  let M : Canonical := ⟨1, 1⟩
  let M_inv : Canonical := ⟨(1 : Rational) / (2 : Rational), (-1 : Rational) / (2 : Rational)⟩
  have hInv : M * M_inv = 1 := by decide +kernel
  have hT := trefoil_sl2_aPoly_zero M M_inv hInv
  have hNA : Mat2.isNonAbelian (meridianA M M_inv) (meridianB M M_inv (1 - M * M - M_inv * M_inv)) := by
    unfold Mat2.isNonAbelian; decide +kernel
  have hL : -(M_inv * M_inv * M_inv * M_inv * M_inv * M_inv) =
      ⟨0, (-1 : Rational) / (8 : Rational)⟩ := by decide +kernel
  exact ⟨hT.2.2.1, hNA, hT.2.2.2.2.1.trans hL, hT.2.2.2.2.2⟩

/-- Certified non-parabolic `SL₂(𝔽₁₃)` representation of the figure-eight knot `4₁` at
`M = 2, y = 6 ∈ 𝔽₁₃`, with preferred-longitude eigenvalue `L = 7 ≠ ±1` vanishing on the
non-abelian component of `A_{4₁}(M, L)`. -/
theorem figureEight_f13_aPoly_witness :
    let h13 : 0 < 13 := by decide
    let M : ModP 13 h13 := ModP.ofNat h13 2
    let M_inv : ModP 13 h13 := ModP.ofNat h13 7
    let y : ModP 13 h13 := ModP.ofNat h13 6
    let A := meridianA M M_inv
    let B := meridianB M M_inv y
    let W := Mat2.mul (Mat2.mul A (Mat2.adj B)) (Mat2.mul (Mat2.adj A) B)
    let Wrev := Mat2.mul (Mat2.mul B (Mat2.adj A)) (Mat2.mul (Mat2.adj B) A)
    let longMat := Mat2.mul Wrev W
    Mat2.mul W A = Mat2.mul B W ∧
    Mat2.isNonAbelian A B ∧
    longMat.a = ModP.ofNat h13 7 ∧
    aPolyFigureEightFactor M longMat.a = 0 ∧
    aPolyFigureEight M longMat.a = 0 := by
  let h13 : 0 < 13 := by decide
  let M : ModP 13 h13 := ModP.ofNat h13 2
  let M_inv : ModP 13 h13 := ModP.ofNat h13 7
  let y : ModP 13 h13 := ModP.ofNat h13 6
  have hInv : M * M_inv = 1 := by decide
  have hRiley : y * y + (M * M + M_inv * M_inv - (1 + 1 + 1)) * (y - 1) = 0 := by decide
  have hF := figureEight_sl2_aPoly_zero M M_inv y hInv hRiley
  have hNA : Mat2.isNonAbelian (meridianA M M_inv) (meridianB M M_inv y) := by
    unfold Mat2.isNonAbelian; decide
  have hL : M_inv * M_inv * (1 - y) - 1 + M * M * (y - (1 + 1)) + M * M * M * M =
      ModP.ofNat h13 7 := by decide
  exact ⟨hF.2.2.1, hNA, hF.2.2.2.2.1.trans hL, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2⟩

end

end Purelib.Topology.Knot.Group.SL2Rep
