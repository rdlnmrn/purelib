module

public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Polynomial.Laurent.IntegerMatrix
public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Closure.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Constructive Burau representations of Artin braids over `LaurentInt`

Defines canonical `m × m` matrices over `LaurentInt` (`ℤ[t, t⁻¹]`) with exact cofactor
determinant, matrix multiplication, the unreduced (`n × n`) and reduced (`(n - 1) × (n - 1)`)
Burau representations of braid words, and proves full Artin invariance for both representations,
multiplicativity (`Mat.det_mul`), conjugation invariance (`burauPoly_conjugate`), exact cyclotomic
divisibility, and the Markov stabilization block-determinant identity.
-/

namespace Purelib.Topology.Knot.Braid.Burau

open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.Integer
open Purelib.Polynomial.Laurent.IntegerMatrix
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Braid.Markov

public section

/-! ## Reduced and unreduced Burau representations -/

/-- Left action of a single braid generator `g` on an `(n - 1) × (n - 1)` matrix `M`
in the reduced Burau representation.

Only row `i = g.index` is modified:
- positive `σ_i`: `row_i ↦ t · row_{i-1} - t · row_i + row_{i+1}`,
- negative `σ_i⁻¹`: `row_i ↦ row_{i-1} - t⁻¹ · row_i + t⁻¹ · row_{i+1}`,
with out-of-range neighbor rows treated as `0`. -/
@[expose] def reducedBurauStep {n : Nat} (g : Generator n) (M : Mat (n - 1)) : Mat (n - 1) :=
  let i := g.index
  let t := varPow 1
  let tinv := varPow (-1)
  Mat.ofFn (fun r c =>
    if r.val = i.val then
      let prev := M.getOpt ((i.val : Int) - 1) c
      let cur := M.get i c
      let next := M.getOpt ((i.val : Int) + 1) c
      match g.sign with
      | .positive =>
          Integer.add (Integer.sub (Integer.mul t prev) (Integer.mul t cur)) next
      | .negative =>
          Integer.add (Integer.sub prev (Integer.mul tinv cur)) (Integer.mul tinv next)
    else M.get r c)

/-- Reduced Burau matrix action of a braid word `w` on an initial matrix `M`. -/
@[expose] def reducedBurauWord {n : Nat} : Word n → Mat (n - 1) → Mat (n - 1)
  | [], M => M
  | g :: rest, M => reducedBurauWord rest (reducedBurauStep g M)

/-- Reduced `(n - 1) × (n - 1)` Burau matrix of a braid word `w : Word n`. -/
@[expose] def reducedBurau {n : Nat} (w : Word n) : Mat (n - 1) :=
  reducedBurauWord w (Mat.id (n - 1))

/-- Left action of a single braid generator `g` on an `n × n` matrix `M`
in the unreduced Burau representation.

Only rows `i` and `i + 1` (`i = g.index`) are modified:
- positive `σ_i`: `(row_i, row_{i+1}) ↦ ((1 - t) row_i + t row_{i+1}, row_i)`,
- negative `σ_i⁻¹`: `(row_i, row_{i+1}) ↦ (row_{i+1}, t⁻¹ row_i + (1 - t⁻¹) row_{i+1})`. -/
@[expose] def unreducedBurauStep {n : Nat} (g : Generator n) (M : Mat n) : Mat n :=
  let i : Fin n := g.left
  let i1 : Fin n := g.right
  let t := varPow 1
  let tinv := varPow (-1)
  Mat.ofFn (fun r c =>
    if r.val = i.val then
      match g.sign with
      | .positive =>
          Integer.add (Integer.mul (Integer.sub one t) (M.get i c)) (Integer.mul t (M.get i1 c))
      | .negative =>
          M.get i1 c
    else if r.val = i1.val then
      match g.sign with
      | .positive =>
          M.get i c
      | .negative =>
          Integer.add (Integer.mul tinv (M.get i c)) (Integer.mul (Integer.sub one tinv) (M.get i1 c))
    else M.get r c)

/-- Unreduced `n × n` Burau matrix action of a braid word `w` on an initial matrix `M`. -/
@[expose] def unreducedBurauWord {n : Nat} : Word n → Mat n → Mat n
  | [], M => M
  | g :: rest, M => unreducedBurauWord rest (unreducedBurauStep g M)

/-- Unreduced `n × n` Burau matrix of a braid word `w : Word n`. -/
@[expose] def unreducedBurau {n : Nat} (w : Word n) : Mat n :=
  unreducedBurauWord w (Mat.id n)

/-- Raw Burau determinant `det(I - reducedBurau c.word)` of a braid closure `c`. -/
@[expose] def burauPoly (c : Closure) : LaurentInt :=
  Mat.det (Mat.sub (Mat.id (c.strands - 1)) (reducedBurau c.word))

/-! ## Algebraic lemmas and full Artin invariance of `reducedBurau` -/

/-- `reducedBurauWord` distributes over word concatenation. -/
theorem reducedBurauWord_append {n : Nat} (w₁ w₂ : Word n) (M : Mat (n - 1)) :
    reducedBurauWord (w₁ ++ w₂) M = reducedBurauWord w₂ (reducedBurauWord w₁ M) := by
  induction w₁ generalizing M with
  | nil => rfl
  | cons g rest ih => exact ih (reducedBurauStep g M)

/-- Helper: reading `reducedBurauStep g M` at any row `r` via `getOpt`. -/
private theorem getOpt_reducedBurauStep_ne {n : Nat} (g : Generator n) (M : Mat (n - 1))
    (k : Int) (hNe : k ≠ (g.index.val : Int)) (c : Fin (n - 1)) :
    (reducedBurauStep g M).getOpt k c = M.getOpt k c := by
  unfold Mat.getOpt
  by_cases h1 : 0 ≤ k
  · rw [dite_eq_left h1, dite_eq_left h1]
    by_cases h2 : k.toNat < n - 1
    · rw [dite_eq_left h2, dite_eq_left h2]
      unfold reducedBurauStep
      rw [Mat.get_ofFn]
      have hNeNat : k.toNat ≠ g.index.val := fun hEq => by
        cases k with
        | ofNat m => exact hNe (congrArg Int.ofNat hEq)
        | negSucc _ => exact False.elim (by cases h1)
      rw [ite_eq_right hNeNat]
    · rw [dite_eq_right h2, dite_eq_right h2]
  · rw [dite_eq_right h1, dite_eq_right h1]

/-- Helper: reading `reducedBurauStep g M` at row `r ≠ g.index` leaves the row unchanged. -/
private theorem get_reducedBurauStep_ne {n : Nat} (g : Generator n) (M : Mat (n - 1))
    (r c : Fin (n - 1)) (hNe : r.val ≠ g.index.val) :
    (reducedBurauStep g M).get r c = M.get r c := by
  unfold reducedBurauStep
  rw [Mat.get_ofFn, ite_eq_right hNe]

/-- Helper: reading `reducedBurauStep g M` at row `i = g.index` (positive sign). -/
private theorem get_reducedBurauStep_pos {n : Nat} (i : Fin (n - 1)) (M : Mat (n - 1))
    (c : Fin (n - 1)) :
    (reducedBurauStep ⟨i, .positive⟩ M).get i c =
      Integer.add (Integer.sub (Integer.mul (varPow 1) (M.getOpt ((i.val : Int) - 1) c))
        (Integer.mul (varPow 1) (M.get i c))) (M.getOpt ((i.val : Int) + 1) c) := by
  unfold reducedBurauStep
  rw [Mat.get_ofFn, ite_eq_left rfl]

/-- Helper: reading `reducedBurauStep g M` at row `i = g.index` (negative sign). -/
private theorem get_reducedBurauStep_neg {n : Nat} (i : Fin (n - 1)) (M : Mat (n - 1))
    (c : Fin (n - 1)) :
    (reducedBurauStep ⟨i, .negative⟩ M).get i c =
      Integer.add (Integer.sub (M.getOpt ((i.val : Int) - 1) c)
        (Integer.mul (varPow (-1)) (M.get i c)))
        (Integer.mul (varPow (-1)) (M.getOpt ((i.val : Int) + 1) c)) := by
  unfold reducedBurauStep
  rw [Mat.get_ofFn, ite_eq_left rfl]

/-- Scalar cancellation identity for `σ_i` followed by `σ_i⁻¹` on row `i`. -/
private theorem burau_cancel_pos_scalar (a b d : LaurentInt) :
    let t := varPow 1
    let tinv := varPow (-1)
    let b1 := Integer.add (Integer.sub (Integer.mul t a) (Integer.mul t b)) d
    Integer.add (Integer.sub a (Integer.mul tinv b1)) (Integer.mul tinv d) = b := by
  dsimp only
  have ht : Integer.mul (varPow (-1)) (varPow 1) = one := by decide
  refine Integer.ext (fun e => ?_)
  have hMul : ∀ p : LaurentInt, Integer.mul (varPow (-1)) (Integer.mul (varPow 1) p) = p := fun p => by
    rw [← Integer.mul_assoc, ht, Integer.one_mul]
  rw [Integer.sub_eq_add_neg, Integer.sub_eq_add_neg, Integer.mul_add, Integer.mul_add,
      Integer.mul_neg, hMul a, hMul b, Integer.neg_add, Integer.neg_add, Integer.neg_neg]
  rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
      Integer.coeff_neg, Integer.coeff_neg]
  omega0

/-- Scalar cancellation identity for `σ_i⁻¹` followed by `σ_i` on row `i`. -/
private theorem burau_cancel_neg_scalar (a b d : LaurentInt) :
    let t := varPow 1
    let tinv := varPow (-1)
    let b1 := Integer.add (Integer.sub a (Integer.mul tinv b)) (Integer.mul tinv d)
    Integer.add (Integer.sub (Integer.mul t a) (Integer.mul t b1)) d = b := by
  dsimp only
  have ht : Integer.mul (varPow 1) (varPow (-1)) = one := by decide
  refine Integer.ext (fun e => ?_)
  have hMul : ∀ p : LaurentInt, Integer.mul (varPow 1) (Integer.mul (varPow (-1)) p) = p := fun p => by
    rw [← Integer.mul_assoc, ht, Integer.one_mul]
  rw [Integer.sub_eq_add_neg, Integer.sub_eq_add_neg, Integer.mul_add, Integer.mul_add,
      Integer.mul_neg, hMul b, hMul d, Integer.neg_add, Integer.neg_add, Integer.neg_neg]
  rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
      Integer.coeff_neg, Integer.coeff_neg]
  omega0

/-- Artin cancellation law for `reducedBurauStep`: `σ_i` followed by `σ_i⁻¹` is the identity. -/
theorem reducedBurauStep_cancel {n : Nat} (g : Generator n) (M : Mat (n - 1)) :
    reducedBurauStep g.reverse (reducedBurauStep g M) = M := by
  apply Mat.ext; intro r c
  by_cases hr : r.val = g.index.val
  · have hrEq : r = g.index := Fin.ext hr
    subst r
    have hPrev : (reducedBurauStep g M).getOpt ((g.index.val : Int) - 1) c =
        M.getOpt ((g.index.val : Int) - 1) c :=
      getOpt_reducedBurauStep_ne g M _ (by omega0) c
    have hNext : (reducedBurauStep g M).getOpt ((g.index.val : Int) + 1) c =
        M.getOpt ((g.index.val : Int) + 1) c :=
      getOpt_reducedBurauStep_ne g M _ (by omega0) c
    cases g with
    | mk idx s =>
        dsimp only at hPrev hNext ⊢
        cases s with
        | positive =>
            change (reducedBurauStep ⟨idx, .negative⟩ (reducedBurauStep ⟨idx, .positive⟩ M)).get idx c = _
            rw [get_reducedBurauStep_neg, hPrev, hNext, get_reducedBurauStep_pos]
            exact burau_cancel_pos_scalar _ _ _
        | negative =>
            change (reducedBurauStep ⟨idx, .positive⟩ (reducedBurauStep ⟨idx, .negative⟩ M)).get idx c = _
            rw [get_reducedBurauStep_pos, hPrev, hNext, get_reducedBurauStep_neg]
            exact burau_cancel_neg_scalar _ _ _
  · have hRevIdx : g.reverse.index.val = g.index.val := rfl
    rw [get_reducedBurauStep_ne g.reverse _ r c (by omega0),
        get_reducedBurauStep_ne g M r c hr]

/-- Far commutativity for `reducedBurauStep`: generators with `|i - j| ≥ 2` commute. -/
theorem reducedBurauStep_far_comm {n : Nat} (g₁ g₂ : Generator n)
    (hFar : g₁.index.val + 1 < g₂.index.val ∨ g₂.index.val + 1 < g₁.index.val)
    (M : Mat (n - 1)) :
    reducedBurauStep g₂ (reducedBurauStep g₁ M) = reducedBurauStep g₁ (reducedBurauStep g₂ M) := by
  have hNe12 : g₁.index.val ≠ g₂.index.val := by rcases hFar with _ | _ <;> omega0
  have hPrev1 : (g₁.index.val : Int) - 1 ≠ (g₂.index.val : Int) := by rcases hFar with _ | _ <;> omega0
  have hNext1 : (g₁.index.val : Int) + 1 ≠ (g₂.index.val : Int) := by rcases hFar with _ | _ <;> omega0
  have hPrev2 : (g₂.index.val : Int) - 1 ≠ (g₁.index.val : Int) := by rcases hFar with _ | _ <;> omega0
  have hNext2 : (g₂.index.val : Int) + 1 ≠ (g₁.index.val : Int) := by rcases hFar with _ | _ <;> omega0
  apply Mat.ext; intro r c
  by_cases hr1 : r.val = g₁.index.val
  · have hNe2 : r.val ≠ g₂.index.val := by omega0
    rw [get_reducedBurauStep_ne g₂ _ r c hNe2]
    have hrEq : r = g₁.index := Fin.ext hr1
    subst r
    have hP := getOpt_reducedBurauStep_ne g₂ M ((g₁.index.val : Int) - 1) hPrev1 c
    have hN := getOpt_reducedBurauStep_ne g₂ M ((g₁.index.val : Int) + 1) hNext1 c
    have hC := get_reducedBurauStep_ne g₂ M g₁.index c hNe12
    cases g₁ with
    | mk idx s =>
        dsimp only at hP hN hC ⊢
        cases s with
        | positive => rw [get_reducedBurauStep_pos, get_reducedBurauStep_pos, hP, hN, hC]
        | negative => rw [get_reducedBurauStep_neg, get_reducedBurauStep_neg, hP, hN, hC]
  · by_cases hr2 : r.val = g₂.index.val
    · rw [get_reducedBurauStep_ne g₁ _ r c hr1]
      have hrEq : r = g₂.index := Fin.ext hr2
      subst r
      have hP := getOpt_reducedBurauStep_ne g₁ M ((g₂.index.val : Int) - 1) hPrev2 c
      have hN := getOpt_reducedBurauStep_ne g₁ M ((g₂.index.val : Int) + 1) hNext2 c
      have hC := get_reducedBurauStep_ne g₁ M g₂.index c hNe12.symm
      cases g₂ with
      | mk idx s =>
          dsimp only at hP hN hC ⊢
          cases s with
          | positive => rw [get_reducedBurauStep_pos, get_reducedBurauStep_pos, hP, hN, hC]
          | negative => rw [get_reducedBurauStep_neg, get_reducedBurauStep_neg, hP, hN, hC]
    · rw [get_reducedBurauStep_ne g₂ _ r c hr2, get_reducedBurauStep_ne g₁ M r c hr1,
          get_reducedBurauStep_ne g₁ _ r c hr1, get_reducedBurauStep_ne g₂ M r c hr2]

/-- Scalar Artin braid identities for the positive reduced Burau step (rows `i` and `i + 1`). -/
private theorem burau_artin_pos_rowI (a b c d : LaurentInt) :
    let t := varPow 1
    let b1 := Integer.add (Integer.sub (Integer.mul t a) (Integer.mul t b)) c
    let c2 := Integer.add (Integer.sub (Integer.mul t b1) (Integer.mul t c)) d
    let b3 := Integer.add (Integer.sub (Integer.mul t a) (Integer.mul t b1)) c2
    let c1' := Integer.add (Integer.sub (Integer.mul t b) (Integer.mul t c)) d
    let b2' := Integer.add (Integer.sub (Integer.mul t a) (Integer.mul t b)) c1'
    b3 = b2' := by
  dsimp only
  refine Integer.ext (fun e => by
    rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
        Integer.coeff_sub, Integer.coeff_sub, Integer.coeff_sub, Integer.coeff_sub]
    omega0)

private theorem burau_artin_pos_rowJ (a b c d : LaurentInt) :
    let t := varPow 1
    let b1 := Integer.add (Integer.sub (Integer.mul t a) (Integer.mul t b)) c
    let c2 := Integer.add (Integer.sub (Integer.mul t b1) (Integer.mul t c)) d
    let c1' := Integer.add (Integer.sub (Integer.mul t b) (Integer.mul t c)) d
    let b2' := Integer.add (Integer.sub (Integer.mul t a) (Integer.mul t b)) c1'
    let c3' := Integer.add (Integer.sub (Integer.mul t b2') (Integer.mul t c1')) d
    c2 = c3' := by
  dsimp only
  have hDiff : Integer.sub (Integer.mul (varPow 1)
      (Integer.add (Integer.sub (Integer.mul (varPow 1) a) (Integer.mul (varPow 1) b))
        (Integer.add (Integer.sub (Integer.mul (varPow 1) b) (Integer.mul (varPow 1) c)) d)))
      (Integer.mul (varPow 1)
        (Integer.add (Integer.sub (Integer.mul (varPow 1) b) (Integer.mul (varPow 1) c)) d)) =
      Integer.mul (varPow 1) (Integer.sub (Integer.mul (varPow 1) a) (Integer.mul (varPow 1) b)) := by
    rw [Integer.mul_add]
    refine Integer.ext (fun e => by rw [Integer.coeff_sub, Integer.coeff_add]; omega0)
  rw [hDiff, Integer.mul_add]
  refine Integer.ext (fun e => by
    rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_sub, Integer.coeff_add]
    omega0)

/-- Scalar Artin braid identities for the negative reduced Burau step (rows `i` and `i + 1`). -/
private theorem burau_artin_neg_rowI (a b c d : LaurentInt) :
    let u := varPow (-1)
    let b1 := Integer.add (Integer.sub a (Integer.mul u b)) (Integer.mul u c)
    let c2 := Integer.add (Integer.sub b1 (Integer.mul u c)) (Integer.mul u d)
    let b3 := Integer.add (Integer.sub a (Integer.mul u b1)) (Integer.mul u c2)
    let c1' := Integer.add (Integer.sub b (Integer.mul u c)) (Integer.mul u d)
    let b2' := Integer.add (Integer.sub a (Integer.mul u b)) (Integer.mul u c1')
    b3 = b2' := by
  dsimp only
  have hCanc : Integer.sub
      (Integer.add (Integer.sub a (Integer.mul (varPow (-1)) b)) (Integer.mul (varPow (-1)) c))
      (Integer.mul (varPow (-1)) c) = Integer.sub a (Integer.mul (varPow (-1)) b) :=
    Integer.ext (fun e => by rw [Integer.coeff_sub, Integer.coeff_add]; omega0)
  rw [hCanc, Integer.sub_eq_add_neg b, Integer.mul_add, Integer.mul_add, Integer.mul_add,
      Integer.mul_add, Integer.mul_neg]
  refine Integer.ext (fun e => by
    rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_sub, Integer.coeff_add,
        Integer.coeff_add, Integer.coeff_add, Integer.coeff_sub, Integer.coeff_add,
        Integer.coeff_neg]
    omega0)

private theorem burau_artin_neg_rowJ (a b c d : LaurentInt) :
    let u := varPow (-1)
    let b1 := Integer.add (Integer.sub a (Integer.mul u b)) (Integer.mul u c)
    let c2 := Integer.add (Integer.sub b1 (Integer.mul u c)) (Integer.mul u d)
    let c1' := Integer.add (Integer.sub b (Integer.mul u c)) (Integer.mul u d)
    let b2' := Integer.add (Integer.sub a (Integer.mul u b)) (Integer.mul u c1')
    let c3' := Integer.add (Integer.sub b2' (Integer.mul u c1')) (Integer.mul u d)
    c2 = c3' := by
  dsimp only
  refine Integer.ext (fun e => by
    rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_sub, Integer.coeff_sub,
        Integer.coeff_add, Integer.coeff_add]
    omega0)

/-- Adjacent Artin braid relation `σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}` for `reducedBurauStep`. -/
theorem reducedBurauStep_artin {n : Nat} (idx : Fin (n - 2)) (s : CrossingSign) (M : Mat (n - 1)) :
    let gI := Generator.lower idx s
    let gJ := Generator.upper idx s
    reducedBurauStep gI (reducedBurauStep gJ (reducedBurauStep gI M)) =
      reducedBurauStep gJ (reducedBurauStep gI (reducedBurauStep gJ M)) := by
  dsimp only
  let i : Fin (n - 1) := (Generator.lower idx s).index
  let j : Fin (n - 1) := (Generator.upper idx s).index
  have hJI : j.val = i.val + 1 := rfl
  let gI : Generator n := ⟨i, s⟩
  let gJ : Generator n := ⟨j, s⟩
  change reducedBurauStep gI (reducedBurauStep gJ (reducedBurauStep gI M)) =
    reducedBurauStep gJ (reducedBurauStep gI (reducedBurauStep gJ M))
  apply Mat.ext; intro r col
  by_cases hrI : r.val = i.val
  · have hrEq : r = i := Fin.ext hrI
    subst r
    have hNeJI : i.val ≠ j.val := by omega0
    have hPrevI_J : ((i.val : Int) - 1) ≠ (j.val : Int) := by omega0
    have hPrevI_I : ((i.val : Int) - 1) ≠ (i.val : Int) := by omega0
    have hNextJ_I : ((j.val : Int) + 1) ≠ (i.val : Int) := by omega0
    have hEqJ : ((i.val : Int) + 1) = (j.val : Int) := by omega0
    have hEqI : ((j.val : Int) - 1) = (i.val : Int) := by omega0
    rw [get_reducedBurauStep_ne gJ _ i col hNeJI]
    cases s with
    | positive =>
        dsimp only [gI, gJ]
        rw [get_reducedBurauStep_pos, get_reducedBurauStep_pos,
            getOpt_reducedBurauStep_ne ⟨j, .positive⟩ _ _ hPrevI_J,
            getOpt_reducedBurauStep_ne ⟨i, .positive⟩ _ _ hPrevI_I,
            getOpt_reducedBurauStep_ne ⟨j, .positive⟩ _ _ hPrevI_J,
            get_reducedBurauStep_ne ⟨j, .positive⟩ _ i col hNeJI,
            get_reducedBurauStep_ne ⟨j, .positive⟩ _ i col hNeJI,
            hEqJ, Mat.getOpt_fin, Mat.getOpt_fin,
            get_reducedBurauStep_pos, get_reducedBurauStep_pos, get_reducedBurauStep_pos,
            hEqI, hEqJ, Mat.getOpt_fin, Mat.getOpt_fin,
            getOpt_reducedBurauStep_ne ⟨i, .positive⟩ _ _ hNextJ_I,
            get_reducedBurauStep_ne ⟨i, .positive⟩ _ j col hNeJI.symm,
            get_reducedBurauStep_pos, hEqJ, Mat.getOpt_fin, Mat.getOpt_fin]
        exact burau_artin_pos_rowI _ _ _ _
    | negative =>
        dsimp only [gI, gJ]
        rw [get_reducedBurauStep_neg, get_reducedBurauStep_neg,
            getOpt_reducedBurauStep_ne ⟨j, .negative⟩ _ _ hPrevI_J,
            getOpt_reducedBurauStep_ne ⟨i, .negative⟩ _ _ hPrevI_I,
            getOpt_reducedBurauStep_ne ⟨j, .negative⟩ _ _ hPrevI_J,
            get_reducedBurauStep_ne ⟨j, .negative⟩ _ i col hNeJI,
            get_reducedBurauStep_ne ⟨j, .negative⟩ _ i col hNeJI,
            hEqJ, Mat.getOpt_fin, Mat.getOpt_fin,
            get_reducedBurauStep_neg, get_reducedBurauStep_neg, get_reducedBurauStep_neg,
            hEqI, hEqJ, Mat.getOpt_fin, Mat.getOpt_fin,
            getOpt_reducedBurauStep_ne ⟨i, .negative⟩ _ _ hNextJ_I,
            get_reducedBurauStep_ne ⟨i, .negative⟩ _ j col hNeJI.symm,
            get_reducedBurauStep_neg, hEqJ, Mat.getOpt_fin, Mat.getOpt_fin]
        exact burau_artin_neg_rowI _ _ _ _
  · by_cases hrJ : r.val = j.val
    · have hrEq : r = j := Fin.ext hrJ
      subst r
      have hNeIJ : j.val ≠ i.val := by omega0
      have hPrevI_J : ((i.val : Int) - 1) ≠ (j.val : Int) := by omega0
      have hNextJ_I : ((j.val : Int) + 1) ≠ (i.val : Int) := by omega0
      have hNextJ_J : ((j.val : Int) + 1) ≠ (j.val : Int) := by omega0
      have hEqJ : ((i.val : Int) + 1) = (j.val : Int) := by omega0
      have hEqI : ((j.val : Int) - 1) = (i.val : Int) := by omega0
      rw [get_reducedBurauStep_ne gI _ j col hNeIJ]
      cases s with
      | positive =>
          dsimp only [gI, gJ]
          rw [get_reducedBurauStep_pos, get_reducedBurauStep_pos,
              hEqI, Mat.getOpt_fin, Mat.getOpt_fin,
              getOpt_reducedBurauStep_ne ⟨i, .positive⟩ _ _ hNextJ_I,
              getOpt_reducedBurauStep_ne ⟨i, .positive⟩ _ _ hNextJ_I,
              getOpt_reducedBurauStep_ne ⟨j, .positive⟩ _ _ hNextJ_J,
              get_reducedBurauStep_ne ⟨i, .positive⟩ _ j col hNeIJ,
              get_reducedBurauStep_ne ⟨i, .positive⟩ _ j col hNeIJ,
              get_reducedBurauStep_pos, get_reducedBurauStep_pos,
              getOpt_reducedBurauStep_ne ⟨j, .positive⟩ _ _ hPrevI_J,
              get_reducedBurauStep_ne ⟨j, .positive⟩ _ i col hNeIJ.symm,
              hEqJ, Mat.getOpt_fin, Mat.getOpt_fin,
              get_reducedBurauStep_pos, hEqI, Mat.getOpt_fin]
          exact burau_artin_pos_rowJ _ _ _ _
      | negative =>
          dsimp only [gI, gJ]
          rw [get_reducedBurauStep_neg, get_reducedBurauStep_neg,
              hEqI, Mat.getOpt_fin, Mat.getOpt_fin,
              getOpt_reducedBurauStep_ne ⟨i, .negative⟩ _ _ hNextJ_I,
              getOpt_reducedBurauStep_ne ⟨i, .negative⟩ _ _ hNextJ_I,
              getOpt_reducedBurauStep_ne ⟨j, .negative⟩ _ _ hNextJ_J,
              get_reducedBurauStep_ne ⟨i, .negative⟩ _ j col hNeIJ,
              get_reducedBurauStep_ne ⟨i, .negative⟩ _ j col hNeIJ,
              get_reducedBurauStep_neg, get_reducedBurauStep_neg,
              getOpt_reducedBurauStep_ne ⟨j, .negative⟩ _ _ hPrevI_J,
              get_reducedBurauStep_ne ⟨j, .negative⟩ _ i col hNeIJ.symm,
              hEqJ, Mat.getOpt_fin, Mat.getOpt_fin,
              get_reducedBurauStep_neg, hEqI, Mat.getOpt_fin]
          exact burau_artin_neg_rowJ _ _ _ _
    · rw [get_reducedBurauStep_ne gI _ r col hrI,
          get_reducedBurauStep_ne gJ _ r col hrJ,
          get_reducedBurauStep_ne gI M r col hrI,
          get_reducedBurauStep_ne gJ _ r col hrJ,
          get_reducedBurauStep_ne gI _ r col hrI,
          get_reducedBurauStep_ne gJ M r col hrJ]

/-- Full Artin invariance of `reducedBurauWord` under every `Artin.Equivalent` rewrite sequence. -/
theorem reducedBurauWord_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂)
    (M : Mat (n - 1)) :
    reducedBurauWord w₁ M = reducedBurauWord w₂ M := by
  induction hEq generalizing M with
  | refl _ => rfl
  | symm _ ih => exact (ih M).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ M).trans (ih₂ M)
  | step rwStep =>
      cases rwStep with
      | cancel before after g =>
          rw [reducedBurauWord_append, reducedBurauWord_append, reducedBurauWord_append]
          change reducedBurauWord after
            (reducedBurauStep g.reverse (reducedBurauStep g (reducedBurauWord before M))) = _
          rw [reducedBurauStep_cancel]
      | far before after g₁ g₂ hFar =>
          rw [reducedBurauWord_append, reducedBurauWord_append,
              reducedBurauWord_append, reducedBurauWord_append]
          change reducedBurauWord after (reducedBurauStep g₂ (reducedBurauStep g₁ (reducedBurauWord before M))) =
            reducedBurauWord after (reducedBurauStep g₁ (reducedBurauStep g₂ (reducedBurauWord before M)))
          rw [reducedBurauStep_far_comm g₁ g₂ hFar]
      | artin before after idx s =>
          rw [reducedBurauWord_append, reducedBurauWord_append,
              reducedBurauWord_append, reducedBurauWord_append]
          change reducedBurauWord after (reducedBurauStep (Generator.lower idx s)
              (reducedBurauStep (Generator.upper idx s)
                (reducedBurauStep (Generator.lower idx s) (reducedBurauWord before M)))) =
            reducedBurauWord after (reducedBurauStep (Generator.upper idx s)
              (reducedBurauStep (Generator.lower idx s)
                (reducedBurauStep (Generator.upper idx s) (reducedBurauWord before M))))
          rw [reducedBurauStep_artin idx s]

/-- Full Artin invariance of `reducedBurau`. -/
theorem reducedBurau_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    reducedBurau w₁ = reducedBurau w₂ :=
  reducedBurauWord_artin hEq (Mat.id (n - 1))

/-- Full Artin invariance of `burauPoly`. -/
theorem burauPoly_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    burauPoly ⟨n, w₁⟩ = burauPoly ⟨n, w₂⟩ := by
  unfold burauPoly
  rw [reducedBurau_artin hEq]

/-! ## Unreduced Burau Artin invariance -/

/-- `unreducedBurauWord` distributes over word concatenation. -/
theorem unreducedBurauWord_append {n : Nat} (w₁ w₂ : Word n) (M : Mat n) :
    unreducedBurauWord (w₁ ++ w₂) M = unreducedBurauWord w₂ (unreducedBurauWord w₁ M) := by
  induction w₁ generalizing M with
  | nil => rfl
  | cons g rest ih => exact ih (unreducedBurauStep g M)

private theorem get_unreducedBurauStep_ne {n : Nat} (g : Generator n) (M : Mat n)
    (r c : Fin n) (h1 : r.val ≠ g.left.val) (h2 : r.val ≠ g.right.val) :
    (unreducedBurauStep g M).get r c = M.get r c := by
  unfold unreducedBurauStep
  rw [Mat.get_ofFn, ite_eq_right h1, ite_eq_right h2]

private theorem get_unreducedBurauStep_left_pos {n : Nat} (i : Fin (n - 1)) (M : Mat n)
    (c : Fin n) :
    let g : Generator n := ⟨i, .positive⟩
    (unreducedBurauStep g M).get g.left c =
      Integer.add (Integer.mul (Integer.sub one (varPow 1)) (M.get g.left c))
        (Integer.mul (varPow 1) (M.get g.right c)) := by
  dsimp only; unfold unreducedBurauStep; rw [Mat.get_ofFn, ite_eq_left rfl]

private theorem get_unreducedBurauStep_right_pos {n : Nat} (i : Fin (n - 1)) (M : Mat n)
    (c : Fin n) :
    let g : Generator n := ⟨i, .positive⟩
    (unreducedBurauStep g M).get g.right c = M.get g.left c := by
  dsimp only; unfold unreducedBurauStep
  rw [Mat.get_ofFn, ite_eq_right (by change i.val + 1 ≠ i.val; omega0), ite_eq_left rfl]

private theorem get_unreducedBurauStep_left_neg {n : Nat} (i : Fin (n - 1)) (M : Mat n)
    (c : Fin n) :
    let g : Generator n := ⟨i, .negative⟩
    (unreducedBurauStep g M).get g.left c = M.get g.right c := by
  dsimp only; unfold unreducedBurauStep; rw [Mat.get_ofFn, ite_eq_left rfl]

private theorem get_unreducedBurauStep_right_neg {n : Nat} (i : Fin (n - 1)) (M : Mat n)
    (c : Fin n) :
    let g : Generator n := ⟨i, .negative⟩
    (unreducedBurauStep g M).get g.right c =
      Integer.add (Integer.mul (varPow (-1)) (M.get g.left c))
        (Integer.mul (Integer.sub one (varPow (-1))) (M.get g.right c)) := by
  dsimp only; unfold unreducedBurauStep
  rw [Mat.get_ofFn, ite_eq_right (by change i.val + 1 ≠ i.val; omega0), ite_eq_left rfl]

private theorem unreduced_cancel_pos_scalar (a b : LaurentInt) :
    let t := varPow 1
    let u := varPow (-1)
    let a1 := Integer.add (Integer.mul (Integer.sub one t) a) (Integer.mul t b)
    Integer.add (Integer.mul u a1) (Integer.mul (Integer.sub one u) a) = b := by
  dsimp only
  have htu : Integer.mul (varPow (-1)) (varPow 1) = one := by decide
  have hMul : ∀ p : LaurentInt, Integer.mul (varPow (-1)) (Integer.mul (varPow 1) p) = p := fun p => by
    rw [← Integer.mul_assoc, htu, Integer.one_mul]
  rw [Integer.sub_eq_add_neg, Integer.sub_eq_add_neg, Integer.add_mul, Integer.add_mul,
      Integer.one_mul, Integer.neg_mul, Integer.neg_mul,
      Integer.mul_add, Integer.mul_add, Integer.mul_neg, hMul a, hMul b]
  refine Integer.ext (fun e => by
    rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
        Integer.coeff_neg, Integer.coeff_neg]; omega0)

private theorem unreduced_cancel_neg_scalar (a b : LaurentInt) :
    let t := varPow 1
    let u := varPow (-1)
    let b1 := Integer.add (Integer.mul u a) (Integer.mul (Integer.sub one u) b)
    Integer.add (Integer.mul (Integer.sub one t) b) (Integer.mul t b1) = a := by
  dsimp only
  have htu : Integer.mul (varPow 1) (varPow (-1)) = one := by decide
  have hMul : ∀ p : LaurentInt, Integer.mul (varPow 1) (Integer.mul (varPow (-1)) p) = p := fun p => by
    rw [← Integer.mul_assoc, htu, Integer.one_mul]
  rw [Integer.sub_eq_add_neg, Integer.sub_eq_add_neg, Integer.add_mul, Integer.add_mul,
      Integer.one_mul, Integer.neg_mul, Integer.neg_mul,
      Integer.mul_add, Integer.mul_add, Integer.mul_neg, hMul a, hMul b]
  refine Integer.ext (fun e => by
    rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
        Integer.coeff_neg, Integer.coeff_neg]; omega0)

/-- Artin cancellation law for `unreducedBurauStep`. -/
theorem unreducedBurauStep_cancel {n : Nat} (g : Generator n) (M : Mat n) :
    unreducedBurauStep g.reverse (unreducedBurauStep g M) = M := by
  apply Mat.ext; intro r c
  cases g with
  | mk idx s =>
      let gPos : Generator n := ⟨idx, .positive⟩
      let gNeg : Generator n := ⟨idx, .negative⟩
      have hL : gPos.left = gNeg.left := rfl
      have hR : gPos.right = gNeg.right := rfl
      by_cases h1 : r.val = idx.val
      · have hr : r = gPos.left := Fin.ext h1
        subst r
        cases s with
        | positive =>
            change (unreducedBurauStep gNeg (unreducedBurauStep gPos M)).get gNeg.left c = M.get gPos.left c
            rw [get_unreducedBurauStep_left_neg, ← hR, get_unreducedBurauStep_right_pos]
        | negative =>
            change (unreducedBurauStep gPos (unreducedBurauStep gNeg M)).get gPos.left c = M.get gPos.left c
            rw [get_unreducedBurauStep_left_pos, hL, hR, get_unreducedBurauStep_left_neg,
                get_unreducedBurauStep_right_neg]
            exact unreduced_cancel_neg_scalar _ _
      · by_cases h2 : r.val = idx.val + 1
        · have hr : r = gPos.right := Fin.ext h2
          subst r
          cases s with
          | positive =>
              change (unreducedBurauStep gNeg (unreducedBurauStep gPos M)).get gNeg.right c = M.get gPos.right c
              rw [get_unreducedBurauStep_right_neg, ← hL, ← hR, get_unreducedBurauStep_left_pos,
                  get_unreducedBurauStep_right_pos]
              exact unreduced_cancel_pos_scalar _ _
          | negative =>
              change (unreducedBurauStep gPos (unreducedBurauStep gNeg M)).get gPos.right c = M.get gPos.right c
              rw [get_unreducedBurauStep_right_pos, hL, get_unreducedBurauStep_left_neg]
              rfl
        · rw [get_unreducedBurauStep_ne (⟨idx, s⟩ : Generator n).reverse _ r c h1 h2,
              get_unreducedBurauStep_ne (⟨idx, s⟩ : Generator n) _ r c h1 h2]

/-- Far commutativity for `unreducedBurauStep`. -/
theorem unreducedBurauStep_far_comm {n : Nat} (g₁ g₂ : Generator n)
    (hFar : g₁.index.val + 1 < g₂.index.val ∨ g₂.index.val + 1 < g₁.index.val)
    (M : Mat n) :
    unreducedBurauStep g₂ (unreducedBurauStep g₁ M) = unreducedBurauStep g₁ (unreducedBurauStep g₂ M) := by
  have h1L2L : g₁.left.val ≠ g₂.left.val := by rcases hFar with _ | _ <;> change g₁.index.val ≠ g₂.index.val <;> omega0
  have h1L2R : g₁.left.val ≠ g₂.right.val := by
    rcases hFar with _ | _ <;> change g₁.index.val ≠ g₂.index.val + 1 <;> omega0
  have h1R2L : g₁.right.val ≠ g₂.left.val := by
    rcases hFar with _ | _ <;> change g₁.index.val + 1 ≠ g₂.index.val <;> omega0
  have h1R2R : g₁.right.val ≠ g₂.right.val := by
    rcases hFar with _ | _ <;> change g₁.index.val + 1 ≠ g₂.index.val + 1 <;> omega0
  apply Mat.ext; intro r c
  by_cases hr1L : r.val = g₁.left.val
  · have hrEq : r = g₁.left := Fin.ext hr1L; subst r
    rw [get_unreducedBurauStep_ne g₂ _ g₁.left c h1L2L h1L2R]
    cases g₁ with
    | mk idx s =>
        cases s with
        | positive =>
            rw [get_unreducedBurauStep_left_pos, get_unreducedBurauStep_left_pos,
                get_unreducedBurauStep_ne g₂ M _ c h1L2L h1L2R,
                get_unreducedBurauStep_ne g₂ M _ c h1R2L h1R2R]
        | negative =>
            rw [get_unreducedBurauStep_left_neg, get_unreducedBurauStep_left_neg,
                get_unreducedBurauStep_ne g₂ M _ c h1R2L h1R2R]
  · by_cases hr1R : r.val = g₁.right.val
    · have hrEq : r = g₁.right := Fin.ext hr1R; subst r
      rw [get_unreducedBurauStep_ne g₂ _ g₁.right c h1R2L h1R2R]
      cases g₁ with
      | mk idx s =>
          cases s with
          | positive =>
              rw [get_unreducedBurauStep_right_pos, get_unreducedBurauStep_right_pos,
                  get_unreducedBurauStep_ne g₂ M _ c h1L2L h1L2R]
          | negative =>
              rw [get_unreducedBurauStep_right_neg, get_unreducedBurauStep_right_neg,
                  get_unreducedBurauStep_ne g₂ M _ c h1L2L h1L2R,
                  get_unreducedBurauStep_ne g₂ M _ c h1R2L h1R2R]
    · by_cases hr2L : r.val = g₂.left.val
      · have hrEq : r = g₂.left := Fin.ext hr2L; subst r
        rw [get_unreducedBurauStep_ne g₁ _ g₂.left c h1L2L.symm h1R2L.symm]
        cases g₂ with
        | mk idx s =>
            cases s with
            | positive =>
                rw [get_unreducedBurauStep_left_pos, get_unreducedBurauStep_left_pos,
                    get_unreducedBurauStep_ne g₁ M _ c h1L2L.symm h1R2L.symm,
                    get_unreducedBurauStep_ne g₁ M _ c h1L2R.symm h1R2R.symm]
            | negative =>
                rw [get_unreducedBurauStep_left_neg, get_unreducedBurauStep_left_neg,
                    get_unreducedBurauStep_ne g₁ M _ c h1L2R.symm h1R2R.symm]
      · by_cases hr2R : r.val = g₂.right.val
        · have hrEq : r = g₂.right := Fin.ext hr2R; subst r
          rw [get_unreducedBurauStep_ne g₁ _ g₂.right c h1L2R.symm h1R2R.symm]
          cases g₂ with
          | mk idx s =>
              cases s with
              | positive =>
                  rw [get_unreducedBurauStep_right_pos, get_unreducedBurauStep_right_pos,
                      get_unreducedBurauStep_ne g₁ M _ c h1L2L.symm h1R2L.symm]
              | negative =>
                  rw [get_unreducedBurauStep_right_neg, get_unreducedBurauStep_right_neg,
                      get_unreducedBurauStep_ne g₁ M _ c h1L2L.symm h1R2L.symm,
                      get_unreducedBurauStep_ne g₁ M _ c h1L2R.symm h1R2R.symm]
        · rw [get_unreducedBurauStep_ne g₂ _ r c hr2L hr2R, get_unreducedBurauStep_ne g₁ M r c hr1L hr1R,
              get_unreducedBurauStep_ne g₁ _ r c hr1L hr1R, get_unreducedBurauStep_ne g₂ M r c hr2L hr2R]

private theorem unreduced_artin_pos_row0 (a b c : LaurentInt) :
    let t := varPow 1
    let d := Integer.sub one t
    Integer.add (Integer.mul d (Integer.add (Integer.mul d a) (Integer.mul t b)))
      (Integer.mul t (Integer.add (Integer.mul d a) (Integer.mul t c))) =
    Integer.add (Integer.mul d a)
      (Integer.mul t (Integer.add (Integer.mul d b) (Integer.mul t c))) := by
  dsimp only
  rw [Integer.mul_add, Integer.mul_add, Integer.mul_add,
      ← Integer.mul_assoc, ← Integer.mul_assoc, ← Integer.mul_assoc, ← Integer.mul_assoc,
      ← Integer.mul_assoc, Integer.mul_comm (varPow 1) (Integer.sub one (varPow 1))]
  have h1 : Integer.add (Integer.mul (Integer.sub one (varPow 1)) (Integer.sub one (varPow 1)))
      (Integer.mul (Integer.sub one (varPow 1)) (varPow 1)) = Integer.sub one (varPow 1) := by
    rw [← Integer.mul_add, Integer.sub_eq_add_neg]
    have hSum : Integer.add (Integer.add one (neg (varPow 1))) (varPow 1) = one :=
      Integer.ext (fun e => by rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_neg]; omega0)
    rw [hSum, Integer.mul_one]
  rw [← Integer.add_assoc, Integer.add_assoc (Integer.mul _ a),
      Integer.add_comm (Integer.mul _ b), ← Integer.add_assoc, ← Integer.add_mul, h1,
      Integer.add_assoc]

private theorem unreduced_artin_neg_row2 (a b c : LaurentInt) :
    let u := varPow (-1)
    let d := Integer.sub one u
    Integer.add (Integer.mul u (Integer.add (Integer.mul u a) (Integer.mul d b))) (Integer.mul d c) =
    Integer.add (Integer.mul u (Integer.add (Integer.mul u a) (Integer.mul d c)))
      (Integer.mul d (Integer.add (Integer.mul u b) (Integer.mul d c))) := by
  dsimp only
  rw [Integer.mul_add, Integer.mul_add, Integer.mul_add,
      ← Integer.mul_assoc, ← Integer.mul_assoc, ← Integer.mul_assoc, ← Integer.mul_assoc,
      ← Integer.mul_assoc, Integer.mul_comm (Integer.sub one (varPow (-1))) (varPow (-1))]
  have h1 : Integer.add (Integer.mul (varPow (-1)) (Integer.sub one (varPow (-1))))
      (Integer.mul (Integer.sub one (varPow (-1))) (Integer.sub one (varPow (-1)))) =
      Integer.sub one (varPow (-1)) := by
    rw [← Integer.add_mul, Integer.sub_eq_add_neg]
    have hSum : Integer.add (varPow (-1)) (Integer.add one (neg (varPow (-1)))) = one :=
      Integer.ext (fun e => by rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_neg]; omega0)
    rw [hSum, Integer.one_mul]
  have h2 : Integer.mul (Integer.sub one (varPow (-1))) c =
      Integer.add (Integer.mul (Integer.mul (varPow (-1)) (Integer.sub one (varPow (-1)))) c)
        (Integer.mul (Integer.mul (Integer.sub one (varPow (-1))) (Integer.sub one (varPow (-1)))) c) := by
    rw [← Integer.add_mul, h1]
  rw [h2]
  refine Integer.ext (fun e => by
    rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
        Integer.coeff_add, Integer.coeff_add, Integer.coeff_add]; omega0)

/-- Adjacent Artin braid relation for `unreducedBurauStep`. -/
theorem unreducedBurauStep_artin {n : Nat} (idx : Fin (n - 2)) (s : CrossingSign) (M : Mat n) :
    let gI := Generator.lower idx s
    let gJ := Generator.upper idx s
    unreducedBurauStep gI (unreducedBurauStep gJ (unreducedBurauStep gI M)) =
      unreducedBurauStep gJ (unreducedBurauStep gI (unreducedBurauStep gJ M)) := by
  dsimp only
  let i : Fin (n - 1) := (Generator.lower idx s).index
  let j : Fin (n - 1) := (Generator.upper idx s).index
  let gI : Generator n := ⟨i, s⟩
  let gJ : Generator n := ⟨j, s⟩
  have h01 : gI.left.val ≠ gI.right.val := by change idx.val ≠ idx.val + 1; omega0
  have h02 : gI.left.val ≠ gJ.right.val := by change idx.val ≠ idx.val + 2; omega0
  have h12 : gI.right.val ≠ gJ.right.val := by change idx.val + 1 ≠ idx.val + 2; omega0
  have hR0 : gI.right = gJ.left := Fin.ext rfl
  change unreducedBurauStep gI (unreducedBurauStep gJ (unreducedBurauStep gI M)) =
    unreducedBurauStep gJ (unreducedBurauStep gI (unreducedBurauStep gJ M))
  apply Mat.ext; intro r col
  by_cases hr0 : r.val = idx.val
  · have hrEq : r = gI.left := Fin.ext hr0; subst r
    rw [get_unreducedBurauStep_ne gJ _ gI.left col h01 h02]
    cases s with
    | positive =>
        dsimp only [gI, gJ]
        rw [get_unreducedBurauStep_left_pos, get_unreducedBurauStep_ne ⟨j, .positive⟩ _ _ col h01 h02,
            get_unreducedBurauStep_left_pos, hR0, get_unreducedBurauStep_left_pos, ← hR0,
            get_unreducedBurauStep_right_pos, get_unreducedBurauStep_ne ⟨i, .positive⟩ M _ col h02.symm h12.symm,
            get_unreducedBurauStep_left_pos, get_unreducedBurauStep_ne ⟨j, .positive⟩ M _ col h01 h02,
            hR0, get_unreducedBurauStep_left_pos]
        exact unreduced_artin_pos_row0 _ _ _
    | negative =>
        dsimp only [gI, gJ]
        rw [get_unreducedBurauStep_left_neg, hR0, get_unreducedBurauStep_left_neg,
            get_unreducedBurauStep_ne ⟨i, .negative⟩ M _ col h02.symm h12.symm,
            get_unreducedBurauStep_left_neg, hR0, get_unreducedBurauStep_left_neg]
  · by_cases hr1 : r.val = idx.val + 1
    · have hrEq : r = gI.right := Fin.ext hr1; subst r
      cases s with
      | positive =>
          dsimp only [gI, gJ]
          rw [get_unreducedBurauStep_right_pos, get_unreducedBurauStep_ne ⟨j, .positive⟩ _ _ col h01 h02,
              get_unreducedBurauStep_left_pos, hR0, get_unreducedBurauStep_left_pos, ← hR0,
              get_unreducedBurauStep_right_pos, get_unreducedBurauStep_ne ⟨j, .positive⟩ M _ col h01 h02,
              get_unreducedBurauStep_ne ⟨i, .positive⟩ _ _ col h02.symm h12.symm,
              get_unreducedBurauStep_right_pos, ← hR0]
      | negative =>
          dsimp only [gI, gJ]
          rw [get_unreducedBurauStep_right_neg, get_unreducedBurauStep_ne ⟨j, .negative⟩ _ _ col h01 h02,
              get_unreducedBurauStep_left_neg, hR0, get_unreducedBurauStep_left_neg,
              get_unreducedBurauStep_ne ⟨i, .negative⟩ M _ col h02.symm h12.symm,
              get_unreducedBurauStep_left_neg, get_unreducedBurauStep_ne ⟨i, .negative⟩ _ _ col h02.symm h12.symm,
              get_unreducedBurauStep_right_neg, ← hR0]
    · by_cases hr2 : r.val = idx.val + 2
      · have hrEq : r = gJ.right := Fin.ext hr2; subst r
        rw [get_unreducedBurauStep_ne gI _ gJ.right col h02.symm h12.symm]
        cases s with
        | positive =>
            dsimp only [gI, gJ]
            rw [get_unreducedBurauStep_right_pos, ← hR0, get_unreducedBurauStep_right_pos,
                get_unreducedBurauStep_right_pos, ← hR0, get_unreducedBurauStep_right_pos,
                get_unreducedBurauStep_ne ⟨j, .positive⟩ M _ col h01 h02]
        | negative =>
            dsimp only [gI, gJ]
            rw [get_unreducedBurauStep_right_neg, ← hR0, get_unreducedBurauStep_right_neg,
                get_unreducedBurauStep_ne ⟨i, .negative⟩ M _ col h02.symm h12.symm,
                get_unreducedBurauStep_right_neg, ← hR0, get_unreducedBurauStep_right_neg,
                get_unreducedBurauStep_ne ⟨j, .negative⟩ M _ col h01 h02,
                hR0, get_unreducedBurauStep_left_neg,
                get_unreducedBurauStep_ne ⟨i, .negative⟩ _ _ col h02.symm h12.symm,
                get_unreducedBurauStep_right_neg, ← hR0]
            exact unreduced_artin_neg_row2 _ _ _
      · rw [get_unreducedBurauStep_ne gI _ r col hr0 hr1, get_unreducedBurauStep_ne gJ _ r col hr1 hr2,
            get_unreducedBurauStep_ne gI M r col hr0 hr1, get_unreducedBurauStep_ne gJ _ r col hr1 hr2,
            get_unreducedBurauStep_ne gI _ r col hr0 hr1, get_unreducedBurauStep_ne gJ M r col hr1 hr2]

/-- Full Artin invariance of `unreducedBurauWord`. -/
theorem unreducedBurauWord_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂)
    (M : Mat n) :
    unreducedBurauWord w₁ M = unreducedBurauWord w₂ M := by
  induction hEq generalizing M with
  | refl _ => rfl
  | symm _ ih => exact (ih M).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ M).trans (ih₂ M)
  | step rwStep =>
      cases rwStep with
      | cancel before after g =>
          rw [unreducedBurauWord_append, unreducedBurauWord_append, unreducedBurauWord_append]
          change unreducedBurauWord after
            (unreducedBurauStep g.reverse (unreducedBurauStep g (unreducedBurauWord before M))) = _
          rw [unreducedBurauStep_cancel]
      | far before after g₁ g₂ hFar =>
          rw [unreducedBurauWord_append, unreducedBurauWord_append,
              unreducedBurauWord_append, unreducedBurauWord_append]
          change unreducedBurauWord after
              (unreducedBurauStep g₂ (unreducedBurauStep g₁ (unreducedBurauWord before M))) =
            unreducedBurauWord after
              (unreducedBurauStep g₁ (unreducedBurauStep g₂ (unreducedBurauWord before M)))
          rw [unreducedBurauStep_far_comm g₁ g₂ hFar]
      | artin before after idx s =>
          rw [unreducedBurauWord_append, unreducedBurauWord_append,
              unreducedBurauWord_append, unreducedBurauWord_append]
          change unreducedBurauWord after (unreducedBurauStep (Generator.lower idx s)
              (unreducedBurauStep (Generator.upper idx s)
                (unreducedBurauStep (Generator.lower idx s) (unreducedBurauWord before M)))) =
            unreducedBurauWord after (unreducedBurauStep (Generator.upper idx s)
              (unreducedBurauStep (Generator.lower idx s)
                (unreducedBurauStep (Generator.upper idx s) (unreducedBurauWord before M))))
          rw [unreducedBurauStep_artin idx s]

/-- Full Artin invariance of `unreducedBurau`. -/
theorem unreducedBurau_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    unreducedBurau w₁ = unreducedBurau w₂ :=
  unreducedBurauWord_artin hEq (Mat.id n)

/-! ## Reduced Burau homomorphism, conjugation invariance, and Markov stabilization -/

/-- Single-generator reduced Burau matrix `reducedBurauStep g (Mat.id (n - 1))`. -/
@[expose] def reducedBurauGen {n : Nat} (g : Generator n) : Mat (n - 1) :=
  reducedBurauStep g (Mat.id (n - 1))

private theorem getOpt_id_fin {m : Nat} (k : Int) (c : Fin m) :
    (Mat.id m).getOpt k c = if k = (c.val : Int) then one else zero := by
  unfold Mat.getOpt
  cases k with
  | ofNat j =>
      have h1 : (0 : Int) ≤ Int.ofNat j := Int.natCast_nonneg j
      rw [dite_eq_left h1]
      change (if h2 : j < m then (Mat.id m).get ⟨j, h2⟩ c else zero) =
        if Int.ofNat j = Int.ofNat c.val then one else zero
      by_cases h2 : j < m
      · rw [dite_eq_left h2, Mat.get_id]
        by_cases hEq : j = c.val
        · have hInt : Int.ofNat j = Int.ofNat c.val := congrArg Int.ofNat hEq
          rw [ite_eq_left hEq, ite_eq_left hInt]
        · have hInt : Int.ofNat j ≠ Int.ofNat c.val := fun h => hEq (Int.ofNat.inj h)
          rw [ite_eq_right hEq, ite_eq_right hInt]
      · rw [dite_eq_right h2]
        have hNe : Int.ofNat j ≠ Int.ofNat c.val := fun h => by
          have hj := Int.ofNat.inj h; have := c.isLt; exact h2 (by omega0)
        rw [ite_eq_right hNe]
  | negSucc j =>
      have h1 : ¬((0 : Int) ≤ Int.negSucc j) := fun h => by cases h
      have hNe : Int.negSucc j ≠ (c.val : Int) := fun h => by cases h
      rw [dite_eq_right h1, ite_eq_right hNe]

private theorem sumFin_getOpt_id {m : Nat} (k : Int) (M : Mat m) (c : Fin m) :
    Mat.sumFin m (fun l => Integer.mul ((Mat.id m).getOpt k l) (M.get l c)) = M.getOpt k c := by
  cases k with
  | ofNat j =>
      by_cases h2 : j < m
      · let i : Fin m := ⟨j, h2⟩
        rw [Mat.sumFin_single_fn i _ (fun l hl => by
          have hNe : Int.ofNat j ≠ (l.val : Int) := fun h => hl (Int.ofNat.inj h).symm
          rw [getOpt_id_fin, ite_eq_right hNe, Integer.zero_mul])]
        have hEqI : Int.ofNat j = (i.val : Int) := rfl
        rw [getOpt_id_fin, ite_eq_left hEqI, Integer.one_mul]
        exact (Mat.getOpt_fin M i c).symm
      · have hAll : ∀ l : Fin m, Integer.mul ((Mat.id m).getOpt (Int.ofNat j) l) (M.get l c) = zero := fun l => by
          have hNe : Int.ofNat j ≠ (l.val : Int) := fun h => by
            have hj := Int.ofNat.inj h; have := l.isLt; exact h2 (by omega0)
          rw [getOpt_id_fin, ite_eq_right hNe, Integer.zero_mul]
        rw [(Mat.sumFin_congr hAll).trans (Mat.sumFin_zero m)]
        unfold Mat.getOpt
        have h1 : (0 : Int) ≤ Int.ofNat j := Int.natCast_nonneg j
        rw [dite_eq_left h1]
        change zero = if h2 : j < m then M.get ⟨j, h2⟩ c else zero
        rw [dite_eq_right h2]
  | negSucc j =>
      have hAll : ∀ l : Fin m, Integer.mul ((Mat.id m).getOpt (Int.negSucc j) l) (M.get l c) = zero := fun l => by
        have hNe : Int.negSucc j ≠ (l.val : Int) := fun h => by cases h
        rw [getOpt_id_fin, ite_eq_right hNe, Integer.zero_mul]
      rw [(Mat.sumFin_congr hAll).trans (Mat.sumFin_zero m)]
      unfold Mat.getOpt
      rw [dite_eq_right (fun h => by cases h)]

/-- Left action of a single generator equals matrix multiplication by `reducedBurauGen g`. -/
theorem reducedBurauStep_eq_mul {n : Nat} (g : Generator n) (M : Mat (n - 1)) :
    reducedBurauStep g M = Mat.mul (reducedBurauGen g) M := by
  apply Mat.ext; intro r c
  unfold Mat.mul; rw [Mat.get_ofFn]
  by_cases hr : r.val = g.index.val
  · have hR : r = g.index := Fin.ext hr; subst hR
    cases g with
    | mk idx s =>
        cases s with
        | positive =>
            change (reducedBurauStep ⟨idx, .positive⟩ M).get idx c =
              Mat.sumFin (n - 1) (fun l =>
                Integer.mul ((reducedBurauStep ⟨idx, .positive⟩ (Mat.id (n - 1))).get idx l) (M.get l c))
            rw [get_reducedBurauStep_pos]
            have hTerm : ∀ l : Fin (n - 1),
                Integer.mul ((reducedBurauStep ⟨idx, .positive⟩ (Mat.id (n - 1))).get idx l) (M.get l c) =
                  Integer.add (Integer.add
                    (Integer.mul (varPow 1) (Integer.mul ((Mat.id (n - 1)).getOpt ((idx.val : Int) - 1) l) (M.get l c)))
                    (neg (Integer.mul (varPow 1) (Integer.mul ((Mat.id (n - 1)).get idx l) (M.get l c)))))
                    (Integer.mul ((Mat.id (n - 1)).getOpt ((idx.val : Int) + 1) l) (M.get l c)) := fun l => by
              rw [get_reducedBurauStep_pos, Integer.sub_eq_add_neg, Integer.add_mul, Integer.add_mul,
                  Integer.neg_mul, Integer.mul_assoc, Integer.mul_assoc]
            rw [Mat.sumFin_congr hTerm, Mat.sumFin_add, Mat.sumFin_add, Mat.sumFin_neg,
                Mat.sumFin_mul_left, Mat.sumFin_mul_left,
                sumFin_getOpt_id, sumFin_getOpt_id]
            have hCur : Mat.sumFin (n - 1) (fun l => Integer.mul ((Mat.id (n - 1)).get idx l) (M.get l c)) =
                M.get idx c := by
              rw [Mat.sumFin_single_fn idx _ (fun l hl => by
                rw [Mat.get_id, ite_eq_right hl.symm, Integer.zero_mul])]
              rw [Mat.get_id, ite_eq_left rfl, Integer.one_mul]
            rw [hCur, Integer.sub_eq_add_neg]
        | negative =>
            change (reducedBurauStep ⟨idx, .negative⟩ M).get idx c =
              Mat.sumFin (n - 1) (fun l =>
                Integer.mul ((reducedBurauStep ⟨idx, .negative⟩ (Mat.id (n - 1))).get idx l) (M.get l c))
            rw [get_reducedBurauStep_neg]
            have hTerm : ∀ l : Fin (n - 1),
                Integer.mul ((reducedBurauStep ⟨idx, .negative⟩ (Mat.id (n - 1))).get idx l) (M.get l c) =
                  Integer.add (Integer.add
                    (Integer.mul ((Mat.id (n - 1)).getOpt ((idx.val : Int) - 1) l) (M.get l c))
                    (neg (Integer.mul (varPow (-1)) (Integer.mul ((Mat.id (n - 1)).get idx l) (M.get l c)))))
                    (Integer.mul (varPow (-1))
                      (Integer.mul ((Mat.id (n - 1)).getOpt ((idx.val : Int) + 1) l) (M.get l c))) :=
              fun l => by
                rw [get_reducedBurauStep_neg, Integer.sub_eq_add_neg, Integer.add_mul, Integer.add_mul,
                    Integer.neg_mul, Integer.mul_assoc, Integer.mul_assoc]
            rw [Mat.sumFin_congr hTerm, Mat.sumFin_add, Mat.sumFin_add, Mat.sumFin_neg,
                Mat.sumFin_mul_left, Mat.sumFin_mul_left,
                sumFin_getOpt_id, sumFin_getOpt_id]
            have hCur : Mat.sumFin (n - 1) (fun l => Integer.mul ((Mat.id (n - 1)).get idx l) (M.get l c)) =
                M.get idx c := by
              rw [Mat.sumFin_single_fn idx _ (fun l hl => by
                rw [Mat.get_id, ite_eq_right hl.symm, Integer.zero_mul])]
              rw [Mat.get_id, ite_eq_left rfl, Integer.one_mul]
            rw [hCur, Integer.sub_eq_add_neg]
  · rw [get_reducedBurauStep_ne g M r c hr]
    rw [Mat.sumFin_single_fn r _ (fun l hl => by
      rw [reducedBurauGen, get_reducedBurauStep_ne g _ r l hr, Mat.get_id,
          ite_eq_right hl.symm, Integer.zero_mul])]
    rw [reducedBurauGen, get_reducedBurauStep_ne g _ r r hr, Mat.get_id, ite_eq_left rfl, Integer.one_mul]

/-- The reduced Burau action of a braid word `w` on `M` equals left multiplication by `reducedBurau w`. -/
theorem reducedBurauWord_eq_mul {n : Nat} (w : Word n) (M : Mat (n - 1)) :
    reducedBurauWord w M = Mat.mul (reducedBurau w) M := by
  induction w generalizing M with
  | nil => exact (Mat.id_mul M).symm
  | cons g rest ih =>
      change reducedBurauWord rest (reducedBurauStep g M) =
        Mat.mul (reducedBurauWord rest (reducedBurauStep g (Mat.id (n - 1)))) M
      rw [ih (reducedBurauStep g M), ih (reducedBurauStep g (Mat.id (n - 1))),
          reducedBurauStep_eq_mul g M, ← Mat.mul_assoc]
      rfl

/-- Multiplicativity (anti-homomorphism) of `reducedBurau` over word concatenation:
`reducedBurau (w₁ ++ w₂) = Mat.mul (reducedBurau w₂) (reducedBurau w₁)`. -/
theorem reducedBurau_append {n : Nat} (w₁ w₂ : Word n) :
    reducedBurau (w₁ ++ w₂) = Mat.mul (reducedBurau w₂) (reducedBurau w₁) := by
  unfold reducedBurau
  rw [reducedBurauWord_append, reducedBurauWord_eq_mul]
  rfl

/-- Inverse law for `reducedBurau`: `reducedBurau w.inverse` is the two-sided matrix inverse of
`reducedBurau w`. -/
theorem reducedBurau_inverse {n : Nat} (w : Word n) :
    Mat.mul (reducedBurau w.inverse) (reducedBurau w) = Mat.id (n - 1) ∧
    Mat.mul (reducedBurau w) (reducedBurau w.inverse) = Mat.id (n - 1) := by
  have hRev : ∀ g : Generator n,
      Mat.mul (reducedBurauGen g.reverse) (reducedBurauGen g) = Mat.id (n - 1) := fun g => by
    rw [← reducedBurauStep_eq_mul, reducedBurauGen, reducedBurauStep_cancel]
  induction w with
  | nil => exact ⟨Mat.id_mul _, Mat.id_mul _⟩
  | cons g rest ih =>
      have hCons : reducedBurau (g :: rest) = Mat.mul (reducedBurau rest) (reducedBurauGen g) := by
        change reducedBurau ([g] ++ rest) = _
        rw [reducedBurau_append]; rfl
      have hInv : reducedBurau (Word.inverse (g :: rest)) =
          Mat.mul (reducedBurauGen g.reverse) (reducedBurau (Word.inverse rest)) := by
        rw [Word.inverse_cons, reducedBurau_append]; rfl
      have hRev' : Mat.mul (reducedBurauGen g) (reducedBurauGen g.reverse) = Mat.id (n - 1) := by
        have h := hRev g.reverse
        rw [Generator.reverse_reverse] at h
        exact h
      constructor
      · rw [hCons, hInv, Mat.mul_assoc, ← Mat.mul_assoc (reducedBurau (Word.inverse rest)),
            ih.1, Mat.id_mul, hRev g]
      · rw [hCons, hInv, Mat.mul_assoc, ← Mat.mul_assoc (reducedBurauGen g),
            hRev', Mat.id_mul, ih.2]

/-- Conjugation invariance of the raw Burau determinant `burauPoly`:
`det(I - reducedBurau (conj ++ w ++ conj⁻¹)) = det(I - reducedBurau w)`. -/
theorem burauPoly_conjugate {n : Nat} (conj w : Word n) :
    burauPoly ⟨n, conj ++ w ++ conj.inverse⟩ = burauPoly ⟨n, w⟩ := by
  unfold burauPoly
  dsimp only
  let G := reducedBurau conj
  let Ginv := reducedBurau conj.inverse
  let B := reducedBurau w
  have ⟨hInvL, _⟩ := reducedBurau_inverse conj
  have hConj : reducedBurau (conj ++ w ++ conj.inverse) = Mat.mul (Mat.mul Ginv B) G := by
    rw [reducedBurau_append, reducedBurau_append, ← Mat.mul_assoc]
  have hSim : Mat.sub (Mat.id (n - 1)) (Mat.mul (Mat.mul Ginv B) G) =
      Mat.mul (Mat.mul Ginv (Mat.sub (Mat.id (n - 1)) B)) G := by
    rw [Mat.mul_sub, Mat.sub_mul, Mat.mul_id, hInvL]
  have hDetUnit : Integer.mul (Mat.det Ginv) (Mat.det G) = one := by
    rw [← Mat.det_mul, hInvL, Mat.det_id]
  rw [hConj, hSim, Mat.det_mul, Mat.det_mul,
      Integer.mul_comm (Mat.det Ginv) (Mat.det (Mat.sub (Mat.id (n - 1)) B)),
      Integer.mul_assoc, hDetUnit, Integer.mul_one]

/-- Cyclotomic sum `Φ_n(t) = 1 + t + ... + t^{n-1}` (`Φ_0 = 0`). -/
@[expose] def burauCyclotomic : Nat → LaurentInt
  | 0 => zero
  | k + 1 => Integer.add (burauCyclotomic k) (varPow (k : Int))

private theorem burauCyclotomic_pos_rel (i : Nat) :
    Integer.add (Integer.sub (Integer.mul (varPow 1) (burauCyclotomic i))
        (Integer.mul (varPow 1) (burauCyclotomic (i + 1))))
      (burauCyclotomic (i + 2)) = burauCyclotomic (i + 1) := by
  have hStep1 : burauCyclotomic (i + 1) = Integer.add (burauCyclotomic i) (varPow (i : Int)) := rfl
  have hStep2 : burauCyclotomic (i + 2) = Integer.add (burauCyclotomic (i + 1)) (varPow ((i + 1 : Nat) : Int)) := rfl
  have hPow : Integer.mul (varPow 1) (varPow (i : Int)) = varPow ((i + 1 : Nat) : Int) := by
    rw [Integer.varPow_mul]; congr 1; omega0
  rw [hStep2, hStep1, Integer.mul_add, hPow, Integer.sub_eq_add_neg, Integer.neg_add]
  refine Integer.ext (fun e => by
    rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
        Integer.coeff_add, Integer.coeff_neg, Integer.coeff_neg]; omega0)

private theorem burauCyclotomic_neg_rel (i : Nat) :
    Integer.add (Integer.sub (burauCyclotomic i)
        (Integer.mul (varPow (-1)) (burauCyclotomic (i + 1))))
      (Integer.mul (varPow (-1)) (burauCyclotomic (i + 2))) = burauCyclotomic (i + 1) := by
  have hStep1 : burauCyclotomic (i + 1) = Integer.add (burauCyclotomic i) (varPow (i : Int)) := rfl
  have hStep2 : burauCyclotomic (i + 2) = Integer.add (burauCyclotomic (i + 1)) (varPow ((i + 1 : Nat) : Int)) := rfl
  have hPow : Integer.mul (varPow (-1)) (varPow ((i + 1 : Nat) : Int)) = varPow (i : Int) := by
    rw [Integer.varPow_mul]; congr 1; omega0
  rw [hStep2, Integer.mul_add, hPow, Integer.sub_eq_add_neg]
  refine Integer.ext (fun e => by
    rw [hStep1, Integer.coeff_add, Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
        Integer.coeff_neg]; omega0)

/-- Matrix-vector product `(M · v)_r = ∑_c M_{r, c} · v_c`. -/
private def matVec {m : Nat} (M : Mat m) (v : Fin m → LaurentInt) (r : Fin m) : LaurentInt :=
  Mat.sumFin m (fun c => Integer.mul (M.get r c) (v c))

private theorem matVec_id {m : Nat} (v : Fin m → LaurentInt) (r : Fin m) :
    matVec (Mat.id m) v r = v r := by
  unfold matVec
  rw [Mat.sumFin_single_fn r _ (fun c hc => by rw [Mat.get_id, ite_eq_right hc.symm, Integer.zero_mul]),
      Mat.get_id, ite_eq_left rfl, Integer.one_mul]

private theorem matVec_mul {m : Nat} (A B : Mat m) (v : Fin m → LaurentInt) (r : Fin m) :
    matVec (Mat.mul A B) v r = matVec A (matVec B v) r := by
  unfold matVec Mat.mul
  have hL : Mat.sumFin m (fun c => Integer.mul ((Mat.ofFn fun i j => Mat.sumFin m fun k =>
        Integer.mul (A.get i k) (B.get k j)).get r c) (v c)) =
      Mat.sumFin m (fun c => Mat.sumFin m (fun k => Integer.mul (Integer.mul (A.get r k) (B.get k c)) (v c))) :=
    Mat.sumFin_congr (fun c => by rw [Mat.get_ofFn, ← Mat.sumFin_mul_right])
  rw [hL, Mat.sumFin_swap]
  exact Mat.sumFin_congr (fun k => by
    rw [← Mat.sumFin_mul_left]
    exact Mat.sumFin_congr (fun c => Integer.mul_assoc _ _ _))

private theorem matVec_sub {m : Nat} (A B : Mat m) (v : Fin m → LaurentInt) (r : Fin m) :
    matVec (Mat.sub A B) v r = Integer.sub (matVec A v r) (matVec B v r) := by
  unfold matVec Mat.sub
  rw [Integer.sub_eq_add_neg, ← Mat.sumFin_neg, ← Mat.sumFin_add]
  exact Mat.sumFin_congr (fun c => by
    rw [Mat.get_ofFn, Integer.sub_eq_add_neg, Integer.add_mul, Integer.neg_mul])

private def cycloVec (m : Nat) : Fin m → LaurentInt :=
  fun r => burauCyclotomic (r.val + 1)

private theorem matVec_reducedBurauStep_cycloVec {n : Nat} (g : Generator n) (M : Mat (n - 1))
    (r : Fin (n - 1)) :
    matVec (reducedBurauStep g M) (cycloVec (n - 1)) r =
      if r.val = g.index.val then
        let prev := if h : 0 < g.index.val then
            matVec M (cycloVec (n - 1)) ⟨g.index.val - 1, by have := g.index.isLt; omega0⟩ else zero
        let cur := matVec M (cycloVec (n - 1)) g.index
        let next := if h : g.index.val + 1 < n - 1 then
            matVec M (cycloVec (n - 1)) ⟨g.index.val + 1, h⟩ else zero
        match g.sign with
        | .positive => Integer.add (Integer.sub (Integer.mul (varPow 1) prev) (Integer.mul (varPow 1) cur)) next
        | .negative => Integer.add (Integer.sub prev (Integer.mul (varPow (-1)) cur)) (Integer.mul (varPow (-1)) next)
      else matVec M (cycloVec (n - 1)) r := by
  have hOpt : ∀ (k : Int),
      Mat.sumFin (n - 1) (fun c => Integer.mul (M.getOpt k c) (cycloVec (n - 1) c)) =
        if h : 0 ≤ k ∧ k.toNat < n - 1 then matVec M (cycloVec (n - 1)) ⟨k.toNat, h.2⟩ else zero := fun k => by
    by_cases h : 0 ≤ k ∧ k.toNat < n - 1
    · rw [dite_eq_left h]
      exact Mat.sumFin_congr (fun c => by
        have hGet : M.getOpt k c = M.get ⟨k.toNat, h.2⟩ c := by
          unfold Mat.getOpt; rw [dite_eq_left h.1, dite_eq_left h.2]
        rw [hGet])
    · rw [dite_eq_right h]
      refine (Mat.sumFin_congr (fun c => ?_)).trans (Mat.sumFin_zero (n - 1))
      unfold Mat.getOpt
      by_cases h1 : 0 ≤ k
      · have h2 : ¬(k.toNat < n - 1) := fun hLt => h ⟨h1, hLt⟩
        rw [dite_eq_left h1, dite_eq_right h2, Integer.zero_mul]
      · rw [dite_eq_right h1, Integer.zero_mul]
  by_cases hr : r.val = g.index.val
  · have hR : r = g.index := Fin.ext hr; subst hR
    rw [ite_eq_left rfl]
    unfold matVec
    cases g with
    | mk idx s =>
        have hPrevEq :
            (if h : 0 ≤ (idx.val : Int) - 1 ∧ ((idx.val : Int) - 1).toNat < n - 1 then
              matVec M (cycloVec (n - 1)) ⟨((idx.val : Int) - 1).toNat, h.2⟩ else zero) =
            (if h : 0 < idx.val then
              matVec M (cycloVec (n - 1)) ⟨idx.val - 1, by have := idx.isLt; omega0⟩ else zero) := by
          rcases idx with ⟨v, hv⟩
          dsimp only
          cases v with
          | zero =>
              have h0 : ¬((0 : Nat) < 0) := Nat.lt_irrefl 0
              have h1 : ¬((0 : Int) ≤ ((0 : Nat) : Int) - 1 ∧ (((0 : Nat) : Int) - 1).toNat < n - 1) :=
                fun h => by cases h.1
              rw [dite_eq_right h1, dite_eq_right h0]
          | succ u =>
              have hEqInt : ((u + 1 : Nat) : Int) - 1 = (u : Int) := by
                change Int.ofNat u + 1 - 1 = Int.ofNat u
                exact Int.add_sub_cancel (Int.ofNat u) 1
              have hToNat : (((u + 1 : Nat) : Int) - 1).toNat = u := by rw [hEqInt]; rfl
              have h0 : 0 < u + 1 := Nat.zero_lt_succ u
              have h1 : (0 : Int) ≤ ((u + 1 : Nat) : Int) - 1 ∧ (((u + 1 : Nat) : Int) - 1).toNat < n - 1 :=
                ⟨by rw [hEqInt]; exact Int.natCast_nonneg u, by rw [hToNat]; exact Nat.lt_of_succ_lt hv⟩
              rw [dite_eq_left h1, dite_eq_left h0]
              exact congrArg (matVec M (cycloVec (n - 1))) (Fin.ext hToNat)
        have hNextEq :
            (if h : 0 ≤ (idx.val : Int) + 1 ∧ ((idx.val : Int) + 1).toNat < n - 1 then
              matVec M (cycloVec (n - 1)) ⟨((idx.val : Int) + 1).toNat, h.2⟩ else zero) =
            (if h : idx.val + 1 < n - 1 then
              matVec M (cycloVec (n - 1)) ⟨idx.val + 1, h⟩ else zero) := by
          by_cases h0 : idx.val + 1 < n - 1
          · have h1 : (0 : Int) ≤ (idx.val : Int) + 1 ∧ ((idx.val : Int) + 1).toNat < n - 1 :=
              ⟨Int.natCast_nonneg (idx.val + 1), h0⟩
            rw [dite_eq_left h1, dite_eq_left h0]; rfl
          · have h1 : ¬((0 : Int) ≤ (idx.val : Int) + 1 ∧ ((idx.val : Int) + 1).toNat < n - 1) :=
              fun h => h0 h.2
            rw [dite_eq_right h1, dite_eq_right h0]
        cases s with
        | positive =>
            have hT : ∀ c : Fin (n - 1),
                Integer.mul ((reducedBurauStep ⟨idx, .positive⟩ M).get idx c) (cycloVec (n - 1) c) =
                  Integer.add (Integer.add
                    (Integer.mul (varPow 1) (Integer.mul (M.getOpt ((idx.val : Int) - 1) c) (cycloVec (n - 1) c)))
                    (neg (Integer.mul (varPow 1) (Integer.mul (M.get idx c) (cycloVec (n - 1) c)))))
                    (Integer.mul (M.getOpt ((idx.val : Int) + 1) c) (cycloVec (n - 1) c)) := fun c => by
              rw [get_reducedBurauStep_pos, Integer.sub_eq_add_neg, Integer.add_mul, Integer.add_mul,
                  Integer.neg_mul, Integer.mul_assoc, Integer.mul_assoc]
            rw [Mat.sumFin_congr hT, Mat.sumFin_add, Mat.sumFin_add, Mat.sumFin_neg,
                Mat.sumFin_mul_left, Mat.sumFin_mul_left, hOpt, hOpt, hPrevEq, hNextEq,
                ← Integer.sub_eq_add_neg]
            rfl
        | negative =>
            have hT : ∀ c : Fin (n - 1),
                Integer.mul ((reducedBurauStep ⟨idx, .negative⟩ M).get idx c) (cycloVec (n - 1) c) =
                  Integer.add (Integer.add
                    (Integer.mul (M.getOpt ((idx.val : Int) - 1) c) (cycloVec (n - 1) c))
                    (neg (Integer.mul (varPow (-1)) (Integer.mul (M.get idx c) (cycloVec (n - 1) c)))))
                    (Integer.mul (varPow (-1)) (Integer.mul (M.getOpt ((idx.val : Int) + 1) c) (cycloVec (n - 1) c))) :=
              fun c => by
                rw [get_reducedBurauStep_neg, Integer.sub_eq_add_neg, Integer.add_mul, Integer.add_mul,
                    Integer.neg_mul, Integer.mul_assoc, Integer.mul_assoc]
            rw [Mat.sumFin_congr hT, Mat.sumFin_add, Mat.sumFin_add, Mat.sumFin_neg,
                Mat.sumFin_mul_left, Mat.sumFin_mul_left, hOpt, hOpt, hPrevEq, hNextEq,
                ← Integer.sub_eq_add_neg]
            rfl
  · rw [ite_eq_right hr]
    exact Mat.sumFin_congr (fun c => by rw [get_reducedBurauStep_ne g M r c hr])

private theorem matVec_reducedBurauStep_succ {m : Nat} (g : Generator (m + 1)) (M : Mat m)
    (r : Fin m) :
    matVec (reducedBurauStep g M) (cycloVec m) r =
      if r.val = g.index.val then
        let prev := if h : 0 < g.index.val then
            matVec M (cycloVec m) ⟨g.index.val - 1, by have := g.index.isLt; omega0⟩ else zero
        let cur := matVec M (cycloVec m) g.index
        let next := if h : g.index.val + 1 < m then
            matVec M (cycloVec m) ⟨g.index.val + 1, h⟩ else zero
        match g.sign with
        | .positive => Integer.add (Integer.sub (Integer.mul (varPow 1) prev) (Integer.mul (varPow 1) cur)) next
        | .negative => Integer.add (Integer.sub prev (Integer.mul (varPow (-1)) cur)) (Integer.mul (varPow (-1)) next)
      else matVec M (cycloVec m) r :=
  matVec_reducedBurauStep_cycloVec g M r

/-- For any lifted braid word `liftWord w : Word (n + 1)`, the reduced Burau matrix fixes the
cyclotomic vector `cycloVec n = (Φ_1, Φ_2, ..., Φ_n)ᵀ`. -/
private theorem matVec_reducedBurau_liftWord_cycloVec {n : Nat} (w : Word n) :
    ∀ r : Fin n, matVec (reducedBurau (liftWord w)) (cycloVec n) r = cycloVec n r := by
  have hGen : ∀ (g : Generator n) (M : Mat n),
      (∀ r : Fin n, matVec M (cycloVec n) r = cycloVec n r) →
      ∀ r : Fin n, matVec (reducedBurauStep (liftGenerator g) M) (cycloVec n) r = cycloVec n r := by
    intro g M hM r
    rw [matVec_reducedBurauStep_succ]
    by_cases hr : r.val = (liftGenerator g).index.val
    · have hR : r = (liftGenerator g).index := Fin.ext hr; subst hR
      rw [ite_eq_left rfl]
      have hIdxLt : (liftGenerator g).index.val + 1 < n := by
        change g.index.val + 1 < n; have := g.index.isLt; omega0
      rw [dite_eq_left hIdxLt, hM, hM]
      have hPrev : (if h : 0 < (liftGenerator g).index.val then
          matVec M (cycloVec n) ⟨(liftGenerator g).index.val - 1, by have := (liftGenerator g).index.isLt; omega0⟩
          else zero) = burauCyclotomic g.index.val := by
        by_cases h0 : 0 < (liftGenerator g).index.val
        · rw [dite_eq_left h0, hM]; unfold cycloVec
          exact congrArg burauCyclotomic (by
            change g.index.val - 1 + 1 = g.index.val; change 0 < g.index.val at h0; omega0)
        · rw [dite_eq_right h0]
          have hg0 : g.index.val = 0 := by change ¬(0 < g.index.val) at h0; omega0
          rw [hg0]; rfl
      rw [hPrev]
      cases hSign : g.sign with
      | positive =>
          have hLSign : (liftGenerator g).sign = .positive := hSign
          dsimp only; rw [hLSign]
          exact burauCyclotomic_pos_rel g.index.val
      | negative =>
          have hLSign : (liftGenerator g).sign = .negative := hSign
          dsimp only; rw [hLSign]
          exact burauCyclotomic_neg_rel g.index.val
    · rw [ite_eq_right hr]; exact hM r
  have hWord : ∀ (xs : Word n) (M : Mat n),
      (∀ r : Fin n, matVec M (cycloVec n) r = cycloVec n r) →
      ∀ r : Fin n, matVec (reducedBurauWord (liftWord xs) M) (cycloVec n) r = cycloVec n r := by
    intro xs
    induction xs with
    | nil => intro M hM; exact hM
    | cons g rest ih =>
        intro M hM
        exact ih (reducedBurauStep (liftGenerator g) M) (hGen g M hM)
  exact hWord w (Mat.id n) (matVec_id (cycloVec n))

/-- Top-left `(n - 1) × (n - 1)` block of `reducedBurau (liftWord w)` equals `reducedBurau w`,
and row `n - 1` of `reducedBurau (liftWord w)` is the standard basis row `e_{n-1}`. -/
private theorem reducedBurau_liftWord_blocks {n : Nat} (hPos : 0 < n) (w : Word n) :
    (∀ (r c : Fin (n - 1)),
      (reducedBurau (liftWord w)).get ⟨r.val, by have := r.isLt; omega0⟩ ⟨c.val, by have := c.isLt; omega0⟩ =
        (reducedBurau w).get r c) ∧
    (∀ c : Fin n, (reducedBurau (liftWord w)).get ⟨n - 1, by omega0⟩ c =
      if c.val = n - 1 then one else zero) := by
  have hStep : ∀ (xs : Word n) (M : Mat n) (N : Mat (n - 1)),
      (∀ (r c : Fin (n - 1)), M.get ⟨r.val, by have := r.isLt; omega0⟩ ⟨c.val, by have := c.isLt; omega0⟩ = N.get r c) →
      (∀ c : Fin n, M.get ⟨n - 1, by omega0⟩ c = if c.val = n - 1 then one else zero) →
      (∀ (r c : Fin (n - 1)),
        (reducedBurauWord (liftWord xs) M).get ⟨r.val, by have := r.isLt; omega0⟩ ⟨c.val, by have := c.isLt; omega0⟩ =
          (reducedBurauWord xs N).get r c) ∧
      (∀ c : Fin n, (reducedBurauWord (liftWord xs) M).get ⟨n - 1, by omega0⟩ c =
        if c.val = n - 1 then one else zero) := by
    intro xs
    induction xs with
    | nil => intro M N hTop hBot; exact ⟨hTop, hBot⟩
    | cons g rest ih =>
        intro M N hTop hBot
        have hTop' : ∀ (r c : Fin (n - 1)),
            (reducedBurauStep (liftGenerator g) M).get ⟨r.val, by have := r.isLt; omega0⟩
              ⟨c.val, by have := c.isLt; omega0⟩ = (reducedBurauStep g N).get r c := fun r c => by
          unfold reducedBurauStep; rw [Mat.get_ofFn, Mat.get_ofFn]
          by_cases hr : r.val = g.index.val
          · have hrL : (⟨r.val, by have := r.isLt; omega0⟩ : Fin n).val = (liftGenerator g).index.val := hr
            rw [ite_eq_left hrL, ite_eq_left hr]
            have hOptEq : ∀ (k : Int), k ≤ (n - 1 : Nat) →
                M.getOpt k ⟨c.val, by have := c.isLt; omega0⟩ = N.getOpt k c := fun k _hk => by
              unfold Mat.getOpt
              cases k with
              | ofNat j =>
                  have h1 : (0 : Int) ≤ Int.ofNat j := Int.natCast_nonneg j
                  rw [dite_eq_left h1, dite_eq_left h1]
                  change (if h3 : j < n then M.get ⟨j, h3⟩ ⟨c.val, _⟩ else zero) =
                    if h2 : j < n - 1 then N.get ⟨j, h2⟩ c else zero
                  by_cases h2 : j < n - 1
                  · have h3 : j < n := by omega0
                    rw [dite_eq_left h3, dite_eq_left h2]
                    exact hTop ⟨j, h2⟩ c
                  · rw [dite_eq_right h2]
                    by_cases h3 : j < n
                    · rw [dite_eq_left h3]
                      have hLast : j = n - 1 := by omega0
                      have hEqF : (⟨j, h3⟩ : Fin n) = ⟨n - 1, by omega0⟩ := Fin.ext hLast
                      rw [hEqF, hBot, ite_eq_right (by change c.val ≠ n - 1; have := c.isLt; omega0)]
                    · rw [dite_eq_right h3]
              | negSucc j =>
                  have h1 : ¬((0 : Int) ≤ Int.negSucc j) := fun h => by cases h
                  rw [dite_eq_right h1, dite_eq_right h1]
            have hP := hOptEq ((g.index.val : Int) - 1) (by have := g.index.isLt; omega0)
            have hN := hOptEq ((g.index.val : Int) + 1) (by have := g.index.isLt; omega0)
            have hC := hTop g.index c
            dsimp only [liftGenerator]
            rw [hP, hN, hC]
          · have hrL : (⟨r.val, by have := r.isLt; omega0⟩ : Fin n).val ≠ (liftGenerator g).index.val := hr
            rw [ite_eq_right hrL, ite_eq_right hr]; exact hTop r c
        have hBot' : ∀ c : Fin n,
            (reducedBurauStep (liftGenerator g) M).get ⟨n - 1, by omega0⟩ c =
              if c.val = n - 1 then one else zero := fun c => by
          rw [get_reducedBurauStep_ne (liftGenerator g) M ⟨n - 1, by omega0⟩ c
              (by change n - 1 ≠ g.index.val; have := g.index.isLt; omega0)]
          exact hBot c
        exact ih (reducedBurauStep (liftGenerator g) M) (reducedBurauStep g N) hTop' hBot'
  exact hStep w (Mat.id n) (Mat.id (n - 1))
    (fun r c => by rw [Mat.get_id, Mat.get_id])
    (fun c => by
      rw [Mat.get_id]
      by_cases h : c.val = n - 1
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)])

/-- Exact cyclotomic divisibility of `burauPoly`: for every nonempty braid closure `⟨n, w⟩`
(`0 < n`), `burauCyclotomic n` divides `burauPoly ⟨n, w⟩` in `LaurentInt`. -/
theorem burauPoly_divisible_cyclotomic {n : Nat} (hPos : 0 < n) (w : Word n) :
    ∃ q : LaurentInt, burauPoly ⟨n, w⟩ = Integer.mul q (burauCyclotomic n) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ m =>
      cases m with
      | zero =>
          exact ⟨one, by unfold burauPoly burauCyclotomic; dsimp only; rfl⟩
      | succ k =>
          -- `n = k + 2`, so `n - 1 = k + 1 ≥ 1`!
          let m := k + 1
          let B : Mat m := reducedBurau w
          let A : Mat m := Mat.sub (Mat.id m) B
          -- Every entry of `(I - reducedBurau w) * cycloVec m` is a multiple of `Φ_{m + 1}`!
          have hDivVec : ∀ (xs : Word (m + 1)),
              ∃ qv : Fin m → LaurentInt, ∀ r : Fin m,
                matVec (Mat.sub (Mat.id m) (reducedBurau xs)) (cycloVec m) r =
                  Integer.mul (qv r) (burauCyclotomic (m + 1)) := by
            intro xs
            have hGenDiv : ∀ g : Generator (m + 1),
                ∃ qg : Fin m → LaurentInt, ∀ r : Fin m,
                  matVec (Mat.sub (Mat.id m) (reducedBurauGen g)) (cycloVec m) r =
                    Integer.mul (qg r) (burauCyclotomic (m + 1)) := fun g => by
              refine ⟨fun r =>
                if r.val = g.index.val ∧ g.index.val = k then
                  match g.sign with | .positive => one | .negative => varPow (-1)
                else zero, fun r => ?_⟩
              dsimp only
              rw [matVec_sub, matVec_id, reducedBurauGen]
              change Integer.sub (cycloVec m r) (matVec (reducedBurauStep g (Mat.id m)) (cycloVec m) r) = _
              rw [matVec_reducedBurauStep_succ]
              by_cases hr : r.val = g.index.val
              · have hR : r = g.index := Fin.ext hr; subst hR
                rw [ite_eq_left rfl]
                have hPrev : (if h : 0 < g.index.val then
                    matVec (Mat.id m) (cycloVec m) ⟨g.index.val - 1, by have := g.index.isLt; omega0⟩ else zero) =
                    burauCyclotomic g.index.val := by
                  by_cases h0 : 0 < g.index.val
                  · rw [dite_eq_left h0, matVec_id]; unfold cycloVec
                    exact congrArg burauCyclotomic (by change g.index.val - 1 + 1 = g.index.val; omega0)
                  · rw [dite_eq_right h0]
                    have hg0 : g.index.val = 0 := by omega0
                    rw [hg0]; rfl
                rw [hPrev, matVec_id]
                by_cases hLast : g.index.val = k
                · have hNotLt : ¬(g.index.val + 1 < m) := by change ¬(g.index.val + 1 < k + 1); omega0
                  have hAnd : g.index.val = g.index.val ∧ g.index.val = k := ⟨rfl, hLast⟩
                  rw [dite_eq_right hNotLt, ite_eq_left hAnd]
                  cases g.sign with
                  | positive =>
                      have hRel := burauCyclotomic_pos_rel g.index.val
                      unfold cycloVec; rw [Integer.one_mul, hLast]
                      change Integer.sub (burauCyclotomic (k + 1))
                          (Integer.add (Integer.sub (Integer.mul (varPow 1) (burauCyclotomic k))
                            (Integer.mul (varPow 1) (burauCyclotomic (k + 1)))) zero) =
                        burauCyclotomic (k + 2)
                      rw [hLast] at hRel
                      refine Integer.ext (fun e => ?_)
                      have he := congrArg (fun p => Integer.coeff p e) hRel
                      rw [Integer.coeff_add] at he
                      rw [Integer.coeff_sub, Integer.coeff_add, Integer.coeff_zero]
                      omega0
                  | negative =>
                      have hRel := burauCyclotomic_neg_rel g.index.val
                      unfold cycloVec; rw [hLast]
                      change Integer.sub (burauCyclotomic (k + 1))
                          (Integer.add (Integer.sub (burauCyclotomic k)
                            (Integer.mul (varPow (-1)) (burauCyclotomic (k + 1))))
                            (Integer.mul (varPow (-1)) zero)) =
                        Integer.mul (varPow (-1)) (burauCyclotomic (k + 2))
                      rw [Integer.mul_zero]
                      rw [hLast] at hRel
                      refine Integer.ext (fun e => ?_)
                      have he := congrArg (fun p => Integer.coeff p e) hRel
                      rw [Integer.coeff_add] at he
                      rw [Integer.coeff_sub, Integer.coeff_add, Integer.coeff_zero]
                      omega0
                · have hLt : g.index.val + 1 < m := by have := g.index.isLt; change g.index.val < k + 1 at this; omega0
                  have hNotAnd : ¬(g.index.val = g.index.val ∧ g.index.val = k) := fun h => hLast h.2
                  rw [dite_eq_left hLt, matVec_id, ite_eq_right hNotAnd, Integer.zero_mul]
                  cases g.sign with
                  | positive =>
                      dsimp only [cycloVec]
                      rw [burauCyclotomic_pos_rel g.index.val, Integer.sub_eq_add_neg, Integer.add_neg]
                  | negative =>
                      dsimp only [cycloVec]
                      rw [burauCyclotomic_neg_rel g.index.val, Integer.sub_eq_add_neg, Integer.add_neg]
              · have hNotAnd : ¬(r.val = g.index.val ∧ g.index.val = k) := fun h => hr h.1
                rw [ite_eq_right hr, ite_eq_right hNotAnd, matVec_id, Integer.zero_mul,
                    Integer.sub_eq_add_neg, Integer.add_neg]
            induction xs with
            | nil =>
                refine ⟨fun _ => zero, fun r => ?_⟩
                rw [matVec_sub, matVec_id]
                change Integer.sub (cycloVec m r) (matVec (Mat.id m) (cycloVec m) r) = _
                rw [matVec_id, Integer.zero_mul, Integer.sub_eq_add_neg, Integer.add_neg]
            | cons g rest ih =>
                rcases ih with ⟨qr, hqr⟩
                rcases hGenDiv g with ⟨qg, hqg⟩
                have hRed : reducedBurau (g :: rest) = Mat.mul (reducedBurau rest) (reducedBurauGen g) := by
                  change reducedBurau ([g] ++ rest) = _
                  rw [reducedBurau_append]; rfl
                refine ⟨fun r => Integer.add (qr r) (matVec (reducedBurau rest) qg r), fun r => ?_⟩
                have hDecomp : Mat.sub (Mat.id m) (Mat.mul (reducedBurau rest) (reducedBurauGen g)) =
                    Mat.add (Mat.sub (Mat.id m) (reducedBurau rest))
                      (Mat.mul (reducedBurau rest) (Mat.sub (Mat.id m) (reducedBurauGen g))) := by
                  rw [Mat.mul_sub, Mat.mul_id]
                  apply Mat.ext; intro i j
                  unfold Mat.add Mat.sub; rw [Mat.get_ofFn, Mat.get_ofFn, Mat.get_ofFn, Mat.get_ofFn]
                  refine Integer.ext (fun e => by
                    rw [Integer.coeff_sub, Integer.coeff_add, Integer.coeff_sub, Integer.coeff_sub]; omega0)
                have hMatVecAdd : ∀ (X Y : Mat m) (v : Fin m → LaurentInt) (i : Fin m),
                    matVec (Mat.add X Y) v i = Integer.add (matVec X v i) (matVec Y v i) := fun X Y v i => by
                  unfold matVec Mat.add
                  rw [← Mat.sumFin_add]
                  exact Mat.sumFin_congr (fun c => by rw [Mat.get_ofFn, Integer.add_mul])
                rw [hRed, hDecomp, hMatVecAdd, hqr r, matVec_mul, Integer.add_mul]
                congr 1
                change Mat.sumFin m (fun c => Integer.mul ((reducedBurau rest).get r c)
                    (matVec (Mat.sub (Mat.id m) (reducedBurauGen g)) (cycloVec m) c)) =
                  Integer.mul (Mat.sumFin m (fun c => Integer.mul ((reducedBurau rest).get r c) (qg c)))
                    (burauCyclotomic (m + 1))
                rw [← Mat.sumFin_mul_right]
                exact Mat.sumFin_congr (fun c => by rw [hqg c, Integer.mul_assoc])
          rcases hDivVec w with ⟨qv, hqv⟩
          -- `U₀ = I_m` with column 0 replaced by `cycloVec m` (lower triangular with 1s on diagonal!)
          let U0 : Mat m := Mat.ofFn (fun r c =>
            if c.val = 0 then cycloVec m r else (Mat.id m).get r c)
          let D : Mat m := Mat.ofFn (fun r c =>
            if r.val = c.val then (if r.val = 0 then burauCyclotomic (m + 1) else one) else zero)
          let C : Mat m := Mat.ofFn (fun r c =>
            if c.val = 0 then qv r else A.get r c)
          have hDetU0 : Mat.det U0 = one := by
            rw [Mat.det_lowerTriangular U0 (fun i j hij => by
              unfold U0; rw [Mat.get_ofFn, ite_eq_right (by omega0 : j.val ≠ 0),
                  Mat.get_id, ite_eq_right (by omega0 : i.val ≠ j.val)])]
            have hDiagOne : ∀ {d : Nat} (X : Mat d),
                (∀ i : Fin d, X.get i i = one) → Mat.diagProd X = one := by
              intro d
              induction d with
              | zero => intro _ _; rfl
              | succ d ih =>
                  intro X hX
                  change Integer.mul (X.get ⟨0, Nat.zero_lt_succ d⟩ ⟨0, Nat.zero_lt_succ d⟩)
                      (Mat.diagProd (Mat.minor0 X ⟨0, Nat.zero_lt_succ d⟩)) = one
                  rw [hX ⟨0, Nat.zero_lt_succ d⟩, Integer.one_mul]
                  exact ih _ (fun i => by
                    unfold Mat.minor0; rw [Mat.get_ofFn, dite_eq_right (Nat.not_lt_zero i.val)]
                    exact hX i.succ)
            exact hDiagOne U0 (fun i => by
              unfold U0; rw [Mat.get_ofFn]
              by_cases h0 : i.val = 0
              · rw [ite_eq_left h0]; unfold cycloVec; rw [h0]; exact Integer.zero_add one
              · rw [ite_eq_right h0, Mat.get_id, ite_eq_left rfl])
          have hDetD : Mat.det D = burauCyclotomic (m + 1) := by
            rw [Mat.det_lowerTriangular D (fun i j hij => by
              unfold D; rw [Mat.get_ofFn, ite_eq_right (by omega0 : i.val ≠ j.val)])]
            change Integer.mul (D.get ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩)
                (Mat.diagProd (Mat.minor0 D ⟨0, Nat.zero_lt_succ k⟩)) = burauCyclotomic (m + 1)
            have hD0 : D.get ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩ = burauCyclotomic (m + 1) := by
              unfold D; rw [Mat.get_ofFn, ite_eq_left rfl, ite_eq_left rfl]
            have hDiagOne : ∀ {d : Nat} (X : Mat d),
                (∀ i : Fin d, X.get i i = one) → Mat.diagProd X = one := by
              intro d
              induction d with
              | zero => intro _ _; rfl
              | succ d ih =>
                  intro X hX
                  change Integer.mul (X.get ⟨0, Nat.zero_lt_succ d⟩ ⟨0, Nat.zero_lt_succ d⟩)
                      (Mat.diagProd (Mat.minor0 X ⟨0, Nat.zero_lt_succ d⟩)) = one
                  rw [hX ⟨0, Nat.zero_lt_succ d⟩, Integer.one_mul]
                  exact ih _ (fun i => by
                    unfold Mat.minor0; rw [Mat.get_ofFn, dite_eq_right (Nat.not_lt_zero i.val)]
                    exact hX i.succ)
            rw [hD0, hDiagOne _ (fun i => by
              unfold Mat.minor0 D; rw [Mat.get_ofFn, dite_eq_right (Nat.not_lt_zero i.val),
                  Mat.get_ofFn, ite_eq_left rfl, ite_eq_right (by change i.val + 1 ≠ 0; omega0)]),
                Integer.mul_one]
          have hProdEq : Mat.mul A U0 = Mat.mul C D := by
            apply Mat.ext; intro r c
            unfold Mat.mul; rw [Mat.get_ofFn, Mat.get_ofFn]
            by_cases hc : c.val = 0
            · have hL : Mat.sumFin m (fun l => Integer.mul (A.get r l) (U0.get l c)) =
                  matVec A (cycloVec m) r :=
                Mat.sumFin_congr (fun l => by unfold U0; rw [Mat.get_ofFn, ite_eq_left hc])
              have hR : Mat.sumFin m (fun l => Integer.mul (C.get r l) (D.get l c)) =
                  Integer.mul (qv r) (burauCyclotomic (m + 1)) := by
                rw [Mat.sumFin_single_fn c _ (fun l hl => by
                  unfold C D; rw [Mat.get_ofFn, Mat.get_ofFn, ite_eq_right hl, Integer.mul_zero])]
                unfold C D; rw [Mat.get_ofFn, Mat.get_ofFn, ite_eq_left hc, ite_eq_left rfl, ite_eq_left hc]
              rw [hL, hR]; exact hqv r
            · have hL : Mat.sumFin m (fun l => Integer.mul (A.get r l) (U0.get l c)) = A.get r c := by
                rw [Mat.sumFin_single_fn c _ (fun l hl => by
                  unfold U0; rw [Mat.get_ofFn, ite_eq_right hc, Mat.get_id, ite_eq_right hl, Integer.mul_zero])]
                unfold U0; rw [Mat.get_ofFn, ite_eq_right hc, Mat.get_id, ite_eq_left rfl, Integer.mul_one]
              have hR : Mat.sumFin m (fun l => Integer.mul (C.get r l) (D.get l c)) = A.get r c := by
                rw [Mat.sumFin_single_fn c _ (fun l hl => by
                  unfold C D; rw [Mat.get_ofFn, Mat.get_ofFn, ite_eq_right hl, Integer.mul_zero])]
                unfold C D; rw [Mat.get_ofFn, Mat.get_ofFn, ite_eq_right hc, ite_eq_left rfl,
                    ite_eq_right hc, Integer.mul_one]
              rw [hL, hR]
          refine ⟨Mat.det C, ?_⟩
          have hDet := congrArg Mat.det hProdEq
          rw [Mat.det_mul, Mat.det_mul, hDetU0, hDetD, Integer.mul_one] at hDet
          exact hDet

/-- Stabilization block-determinant identity for `burauPoly`:
for every nonempty closure `c` (`0 < c.strands`),
- positive stabilization satisfies `burauPoly (stabilize c +) · Φ_n = burauPoly c · Φ_{n+1}`,
- negative stabilization satisfies `burauPoly (stabilize c -) · Φ_n = t⁻¹ · burauPoly c · Φ_{n+1}`. -/
theorem burauPoly_stabilize (c : Closure) (hPos : 0 < c.strands) (sign : CrossingSign) :
    Integer.mul (burauPoly (stabilize c hPos sign)) (burauCyclotomic c.strands) =
      Integer.mul (match sign with | .positive => one | .negative => varPow (-1))
        (Integer.mul (burauPoly c) (burauCyclotomic (c.strands + 1))) := by
  rcases c with ⟨n, w⟩
  dsimp only at hPos ⊢
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ m =>
      cases m with
      | zero =>
          have hw : w = [] := by
            cases w with
            | nil => rfl
            | cons g _ => exact False.elim (Nat.not_lt_zero g.index.val g.index.isLt)
          subst hw
          have hP : hPos = Nat.zero_lt_succ 0 := rfl
          rw [hP]
          cases sign <;> decide
      | succ k =>
          -- `n = k + 2 ≥ 2`, so `m = k + 1 ≥ 1`!
          let m := k + 1
          let W : Mat (m + 1) := reducedBurau (liftWord w)
          let gStab : Generator (m + 2) := stabilizeGenerator (m + 1) hPos sign
          let B' : Mat (m + 1) := reducedBurau (stabilizeWord hPos sign w)
          have hB' : B' = reducedBurauStep gStab W := by
            unfold B' stabilizeWord reducedBurau
            rw [reducedBurauWord_append]; rfl
          let A' : Mat (m + 1) := Mat.sub (Mat.id (m + 1)) B'
          -- Upper-triangular column-operation matrix `U`: `I_{m+1}` with last column = `cycloVec (m + 1)`.
          let U : Mat (m + 1) := Mat.ofFn (fun r col =>
            if col.val = m then cycloVec (m + 1) r else (Mat.id (m + 1)).get r col)
          have hDetU : Mat.det U = burauCyclotomic (m + 1) := by
            rw [Mat.det_upperTriangular U (fun i j hij => by
              unfold U; rw [Mat.get_ofFn, ite_eq_right (by have := i.isLt; omega0 : j.val ≠ m),
                  Mat.get_id, ite_eq_right (by omega0 : i.val ≠ j.val)])]
            have hDiag : ∀ {d : Nat} (X : Mat (d + 1)),
                (∀ i : Fin d, X.get i.castSucc i.castSucc = one) →
                Mat.diagProd X = X.get (Fin.last d) (Fin.last d) := by
              intro d
              induction d with
              | zero =>
                  intro X _
                  change Integer.mul (X.get ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩) one = _
                  rw [Integer.mul_one]; rfl
              | succ d ih =>
                  intro X hX
                  change Integer.mul (X.get ⟨0, Nat.zero_lt_succ (d + 1)⟩ ⟨0, Nat.zero_lt_succ (d + 1)⟩)
                      (Mat.diagProd (Mat.minor0 X ⟨0, Nat.zero_lt_succ (d + 1)⟩)) = _
                  have h00 : X.get ⟨0, Nat.zero_lt_succ (d + 1)⟩ ⟨0, Nat.zero_lt_succ (d + 1)⟩ = one :=
                    hX ⟨0, Nat.zero_lt_succ d⟩
                  rw [h00, Integer.one_mul]
                  have hIH := ih (Mat.minor0 X ⟨0, Nat.zero_lt_succ (d + 1)⟩) (fun i => by
                    unfold Mat.minor0; rw [Mat.get_ofFn, dite_eq_right (Nat.not_lt_zero i.castSucc.val)]
                    exact hX i.succ)
                  rw [hIH]; unfold Mat.minor0
                  rw [Mat.get_ofFn, dite_eq_right (Nat.not_lt_zero (Fin.last d).val)]; rfl
            rw [hDiag U (fun i => by
              unfold U; rw [Mat.get_ofFn,
                  ite_eq_right (by change i.val ≠ m; have := i.isLt; omega0),
                  Mat.get_id, ite_eq_left rfl])]
            unfold U; rw [Mat.get_ofFn, ite_eq_left (Fin.val_last m)]; rfl
          have hFixW := matVec_reducedBurau_liftWord_cycloVec w
          have ⟨hTopW, _⟩ := reducedBurau_liftWord_blocks hPos w
          have hLastCol : ∀ r : Fin m, (Mat.mul A' U).get r.castSucc (Fin.last m) = zero := fun r => by
            unfold Mat.mul; rw [Mat.get_ofFn]
            have hEq : Mat.sumFin (m + 1) (fun l => Integer.mul (A'.get r.castSucc l) (U.get l (Fin.last m))) =
                matVec A' (cycloVec (m + 1)) r.castSucc :=
              Mat.sumFin_congr (fun l => by
                unfold U; rw [Mat.get_ofFn, ite_eq_left (Fin.val_last m)])
            rw [hEq, matVec_sub, matVec_id, hB', matVec_reducedBurauStep_succ,
                ite_eq_right (by change r.val ≠ m; have := r.isLt; omega0), hFixW,
                Integer.sub_eq_add_neg, Integer.add_neg]
          have hTopLeft : Mat.topLeft (Mat.mul A' U) = Mat.sub (Mat.id m) (reducedBurau w) := by
            apply Mat.ext; intro r col
            unfold Mat.topLeft Mat.mul; rw [Mat.get_ofFn, Mat.get_ofFn]
            have hColNe : col.castSucc.val ≠ m := by change col.val ≠ m; have := col.isLt; omega0
            rw [Mat.sumFin_single_fn col.castSucc _ (fun l hl => by
              unfold U; rw [Mat.get_ofFn, ite_eq_right hColNe, Mat.get_id, ite_eq_right hl, Integer.mul_zero])]
            unfold U; rw [Mat.get_ofFn, ite_eq_right hColNe, Mat.get_id, ite_eq_left rfl, Integer.mul_one]
            unfold A' Mat.sub; rw [Mat.get_ofFn, Mat.get_ofFn, hB',
                get_reducedBurauStep_ne gStab W r.castSucc col.castSucc (by change r.val ≠ m; have := r.isLt; omega0),
                Mat.get_id, Mat.get_id]
            exact congrArg (Integer.sub (if r.val = col.val then one else zero)) (hTopW r col)
          have hCorner : (Mat.mul A' U).get (Fin.last m) (Fin.last m) =
              Integer.mul (match sign with | .positive => one | .negative => varPow (-1))
                (burauCyclotomic (m + 2)) := by
            unfold Mat.mul; rw [Mat.get_ofFn]
            have hEq : Mat.sumFin (m + 1) (fun l => Integer.mul (A'.get (Fin.last m) l) (U.get l (Fin.last m))) =
                matVec A' (cycloVec (m + 1)) (Fin.last m) :=
              Mat.sumFin_congr (fun l => by
                unfold U; rw [Mat.get_ofFn, ite_eq_left (Fin.val_last m)])
            rw [hEq, matVec_sub, matVec_id, hB', matVec_reducedBurauStep_succ,
                ite_eq_left (by change (Fin.last m).val = gStab.index.val; rfl)]
            have hPosM : 0 < gStab.index.val := by change 0 < k + 1; omega0
            have hNotLt : ¬(gStab.index.val + 1 < m + 1) := by change ¬(k + 1 + 1 < k + 1 + 1); omega0
            rw [dite_eq_left hPosM, dite_eq_right hNotLt, hFixW, hFixW]
            cases sign with
            | positive =>
                rw [Integer.one_mul]
                have hRel := burauCyclotomic_pos_rel m
                change Integer.sub (burauCyclotomic (m + 1))
                    (Integer.add (Integer.sub (Integer.mul (varPow 1) (burauCyclotomic m))
                      (Integer.mul (varPow 1) (burauCyclotomic (m + 1)))) zero) =
                  burauCyclotomic (m + 2)
                refine Integer.ext (fun e => ?_)
                have he := congrArg (fun p => Integer.coeff p e) hRel
                rw [Integer.coeff_add] at he
                rw [Integer.coeff_sub, Integer.coeff_add, Integer.coeff_zero]
                omega0
            | negative =>
                have hRel := burauCyclotomic_neg_rel m
                change Integer.sub (burauCyclotomic (m + 1))
                    (Integer.add (Integer.sub (burauCyclotomic m)
                      (Integer.mul (varPow (-1)) (burauCyclotomic (m + 1))))
                      (Integer.mul (varPow (-1)) zero)) =
                  Integer.mul (varPow (-1)) (burauCyclotomic (m + 2))
                rw [Integer.mul_zero]
                refine Integer.ext (fun e => ?_)
                have he := congrArg (fun p => Integer.coeff p e) hRel
                rw [Integer.coeff_add] at he
                rw [Integer.coeff_sub, Integer.coeff_add, Integer.coeff_zero]
                omega0
          have hBlock := Mat.det_blockLower (Mat.mul A' U) hLastCol
          rw [Mat.det_mul, hDetU, hTopLeft, hCorner] at hBlock
          unfold burauPoly stabilize
          dsimp only
          exact hBlock.trans (by
            rw [← Integer.mul_assoc,
                Integer.mul_comm (Mat.det (Mat.sub (Mat.id m) (reducedBurau w))),
                Integer.mul_assoc]; rfl)

end

end Purelib.Topology.Knot.Braid.Burau
