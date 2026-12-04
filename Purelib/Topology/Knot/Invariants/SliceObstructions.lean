module

public import Purelib.Topology.Knot.Invariants.ArfAndVassiliev
public import Purelib.Topology.Knot.Invariants.TristramLevine
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Concordance and slice-knot obstructions (Fox–Milnor, Murasugi–Tristram signature, Arf)

Implements constructive 4-ball slice-knot obstructions and certificates:
1. **Murasugi–Tristram 4-ball genus lower bound** `sliceGenusLowerBound c = |σ(c)| / 2` and
   multi-point rational Tristram–Levine slice-genus lower bound `tristramLevineSliceBound pts c`,
2. **Arf slice obstruction** (`vassilievArf c = false` required for slice knots),
3. **Fox–Milnor factorization theorem**: using `Integer.evalNegOne_mul_invertVar`, proves
   that every knot polynomial admitting a Fox–Milnor factorization `Δ_K(t) = ± f(t) f(t⁻¹)`
   necessarily has a perfect-square determinant `det(K) = k²` (`foxMilnor_det_isSquare`),
   together with explicit `FoxMilnorPolyWitness p` certificates.
-/

namespace Purelib.Topology.Knot.Invariants.SliceObstructions

open Purelib.Data.Int
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Invariants.Alexander
open Purelib.Topology.Knot.Invariants.ArfAndVassiliev
open Purelib.Topology.Knot.Invariants.Signature
open Purelib.Topology.Knot.Invariants.TristramLevine

public section

/-! ## Fox–Milnor certificates and slice obstructions -/

set_option genInjectivity false in
/-- Explicit Fox–Milnor factorization certificate witnessing
`p(t) = ± t^shiftExp · f(t) · f(t⁻¹)`. -/
structure FoxMilnorPolyWitness (p : LaurentInt) where
  /-- Laurent polynomial factor `f(t)`. -/
  factor : LaurentInt
  /-- `true` for `+`, `false` for `-`. -/
  signPos : Bool
  /-- Monomial shift exponent `k` (defaults to `0` for symmetric polynomials). -/
  shiftExp : Int := 0
  /-- Exact polynomial identity `p(t) = ± t^shiftExp · f(t) · f(t⁻¹)`. -/
  identity : p =
    let prod := Integer.shift shiftExp (Integer.mul factor (Integer.invertVar factor))
    if signPos then prod else Integer.neg prod

/-- **Fox–Milnor Determinant-Square Theorem**: any Laurent polynomial `p` admitting a
`FoxMilnorPolyWitness p` (for any sign and any monomial shift `t^k`) satisfies
`|p(-1)| = k * k` for `k = |f(-1)|`. -/
theorem foxMilnor_det_isSquare {p : LaurentInt} (w : FoxMilnorPolyWitness p) :
    (Integer.evalNegOne p).natAbs =
      (Integer.evalNegOne w.factor).natAbs * (Integer.evalNegOne w.factor).natAbs := by
  rcases w with ⟨factor, signPos, shiftExp, hId⟩
  dsimp only
  rw [hId]
  have hShiftAbs :
      (Integer.evalNegOne
        (Integer.shift shiftExp (Integer.mul factor (Integer.invertVar factor)))).natAbs =
        (Integer.evalNegOne factor).natAbs * (Integer.evalNegOne factor).natAbs := by
    rw [evalNegOne_shift]
    by_cases hm : shiftExp % 2 = 0
    · rw [ite_eq_left hm, evalNegOne_mul_invertVar, Arithmetic.natAbs_mul]
    · rw [ite_eq_right hm, Arithmetic.natAbs_neg, evalNegOne_mul_invertVar, Arithmetic.natAbs_mul]
  cases signPos with
  | true => exact hShiftAbs
  | false =>
      change (Integer.evalNegOne
        (Integer.neg (Integer.shift shiftExp
          (Integer.mul factor (Integer.invertVar factor))))).natAbs = _
      rw [evalNegOne_neg, Arithmetic.natAbs_neg]
      exact hShiftAbs

/-- **Fox–Milnor Knot-Determinant Theorem**: any braid closure `c` whose symmetric Alexander
polynomial admits a `FoxMilnorPolyWitness` has a perfect-square knot determinant
`knotDet c = k * k`. -/
theorem foxMilnor_knotDet_isSquare {c : Closure}
    (w : FoxMilnorPolyWitness (alexanderSymmetric c)) :
    knotDet c =
      (Integer.evalNegOne w.factor).natAbs * (Integer.evalNegOne w.factor).natAbs := by
  rw [knotDet_eq_evalNegOne_symmetric]
  exact foxMilnor_det_isSquare w

/-- Murasugi–Tristram 4-ball (slice) genus lower bound `|σ(c)| / 2 ≤ g₄(c)`. -/
@[expose] def sliceGenusLowerBound (c : Closure) : Nat :=
  (knotSignature c).natAbs / 2

/-- **Murasugi's Slice–Seifert Genus Inequality**: for every single-component knot closure `c`,
the Murasugi–Tristram slice genus lower bound does not exceed the canonical Seifert genus:
`sliceGenusLowerBound c ≤ seifertGenus c`. -/
theorem sliceGenusLowerBound_le_seifertGenus {c : Closure}
    (hComp : Closure.Orbits.componentCount c = 1) :
    sliceGenusLowerBound c ≤ Surface.Seifert.seifertGenus c :=
  abs_knotSignature_div_two_le_seifertGenus hComp

/-- Check whether a natural number `n` is a perfect square (`k * k = n` for some `k ≤ n`). -/
@[expose] def isSquareAux (n : Nat) : Nat → Bool
  | 0 => n = 0
  | k + 1 => if (k + 1) * (k + 1) = n then true else isSquareAux n k

/-- Decidable check whether `n : Nat` is a perfect square. -/
@[expose] def isPerfectSquare (n : Nat) : Bool :=
  isSquareAux n n

/-- Exact specification of `isSquareAux n k`: returns `true` iff `∃ m ≤ k, m * m = n`. -/
theorem isSquareAux_iff (n : Nat) :
    ∀ k : Nat, isSquareAux n k = true ↔ ∃ m : Nat, m ≤ k ∧ m * m = n
  | 0 => by
      change decide (n = 0) = true ↔ ∃ m : Nat, m ≤ 0 ∧ m * m = n
      constructor
      · intro h
        exact ⟨0, Nat.le_refl 0, (of_decide_eq_true h).symm⟩
      · rintro ⟨m, hm0, hSq⟩
        have hm : m = 0 := by omega0
        subst hm
        exact decide_eq_true hSq.symm
  | k + 1 => by
      change (if (k + 1) * (k + 1) = n then true else isSquareAux n k) = true ↔ _
      constructor
      · intro h
        by_cases hEq : (k + 1) * (k + 1) = n
        · exact ⟨k + 1, Nat.le_refl _, hEq⟩
        · rw [ite_eq_right hEq] at h
          rcases (isSquareAux_iff n k).mp h with ⟨m, hmLe, hSq⟩
          exact ⟨m, by omega0, hSq⟩
      · rintro ⟨m, hmLe, hSq⟩
        by_cases hEq : (k + 1) * (k + 1) = n
        · rw [ite_eq_left hEq]
        · rw [ite_eq_right hEq]
          have hmNe : m ≠ k + 1 := fun h => hEq (h ▸ hSq)
          exact (isSquareAux_iff n k).mpr ⟨m, by omega0, hSq⟩

/-- Exact specification of `isPerfectSquare`: returns `true` iff `n` is a square `k * k`. -/
theorem isPerfectSquare_iff (n : Nat) :
    isPerfectSquare n = true ↔ ∃ k : Nat, k * k = n := by
  unfold isPerfectSquare
  refine (isSquareAux_iff n n).trans ⟨fun ⟨k, _, hSq⟩ => ⟨k, hSq⟩, fun ⟨k, hSq⟩ => ⟨k, ?_, hSq⟩⟩
  cases k with
  | zero => exact Nat.zero_le n
  | succ k' =>
      have hGe : k' + 1 ≤ (k' + 1) * (k' + 1) := by
        rw [Nat.mul_succ]
        exact Nat.le_add_left (k' + 1) ((k' + 1) * k')
      exact Nat.le_trans hGe (Nat.le_of_eq hSq)

/-- Constructive Fox–Milnor obstruction: if `|p(-1)|` is not a perfect square, then `p`
admits no `FoxMilnorPolyWitness`. -/
theorem not_foxMilnor_of_not_isPerfectSquare {p : LaurentInt}
    (hNot : isPerfectSquare (Integer.evalNegOne p).natAbs = false) :
    FoxMilnorPolyWitness p → False := by
  intro w
  have hSq : isPerfectSquare (Integer.evalNegOne p).natAbs = true :=
    (isPerfectSquare_iff _).mpr ⟨(Integer.evalNegOne w.factor).natAbs, (foxMilnor_det_isSquare w).symm⟩
  rw [hNot] at hSq
  cases hSq

/-- Constructive Fox–Milnor obstruction for braid closures: if `knotDet c` is not a perfect
square, then `alexanderSymmetric c` admits no `FoxMilnorPolyWitness`. -/
theorem not_foxMilnor_symmetric_of_not_isPerfectSquare {c : Closure}
    (hNot : isPerfectSquare (knotDet c) = false) :
    FoxMilnorPolyWitness (alexanderSymmetric c) → False := by
  rw [knotDet_eq_evalNegOne_symmetric] at hNot
  exact not_foxMilnor_of_not_isPerfectSquare hNot

/-- Combined executable slice-knot obstruction screen: returns `true` iff a knot closure `c`
passes all three classical slice conditions (`σ(c) = 0`, `Arf(c) = 0`, and `det(c)` is a
perfect square). A `false` result certifies that `c` is NOT slice. -/
@[expose] def passesSliceObstructions (c : Closure) : Bool :=
  decide (knotSignature c = 0) && !(vassilievArf c) && isPerfectSquare (knotDet c)

/-- Multi-point rational Tristram–Levine slice-genus lower bound
`max_{(a, b) ∈ pts} |σ_c(a, b)| / 2`. -/
@[expose] def tristramLevineSliceBound (pts : List (Int × Int)) (c : Closure) : Nat :=
  match pts with
  | [] => 0
  | (a, b) :: rest =>
      let cur := (tristramLevineSignature a b c).natAbs / 2
      let tail := tristramLevineSliceBound rest c
      if cur ≤ tail then tail else cur

/-- **Multi-point Murasugi–Tristram Slice–Seifert Genus Inequality**: for every single-component
knot closure `c` and every finite sample list `pts` of rational circle points `[a : b]`,
`tristramLevineSliceBound pts c ≤ seifertGenus c`. -/
theorem tristramLevineSliceBound_le_seifertGenus {c : Closure}
    (hComp : Closure.Orbits.componentCount c = 1) :
    ∀ pts : List (Int × Int), tristramLevineSliceBound pts c ≤ Surface.Seifert.seifertGenus c
  | [] => Nat.zero_le _
  | (a, b) :: rest => by
      change (if (tristramLevineSignature a b c).natAbs / 2 ≤ tristramLevineSliceBound rest c
        then tristramLevineSliceBound rest c
        else (tristramLevineSignature a b c).natAbs / 2) ≤ Surface.Seifert.seifertGenus c
      have hCur := abs_tristramLevine_div_two_le_seifertGenus a b hComp
      have hTail := tristramLevineSliceBound_le_seifertGenus hComp rest
      by_cases hLe : (tristramLevineSignature a b c).natAbs / 2 ≤ tristramLevineSliceBound rest c
      · rw [ite_eq_left hLe]; exact hTail
      · rw [ite_eq_right hLe]; exact hCur

/-- Check whether a braid closure `c` has vanishing Tristram–Levine signature at every rational
sample point in `pts` (a necessary condition for slice knots away from roots of `Δ_K`). -/
@[expose] def vanishesTristramLevineOn (pts : List (Int × Int)) (c : Closure) : Bool :=
  match pts with
  | [] => true
  | (a, b) :: rest => decide (tristramLevineSignature a b c = 0) && vanishesTristramLevineOn rest c

/-- Enhanced executable rational slice-knot screen combining classical slice obstructions with
vanishing Tristram–Levine signatures across a list `pts` of rational circle points `[a : b]`. -/
@[expose] def passesRationalSliceObstructions (pts : List (Int × Int)) (c : Closure) : Bool :=
  passesSliceObstructions c && vanishesTristramLevineOn pts c

/-- Exact specification of `passesSliceObstructions`: returns `true` iff `knotSignature c = 0`,
`vassilievArf c = false`, and `knotDet c` is a perfect square. -/
theorem passesSliceObstructions_iff (c : Closure) :
    passesSliceObstructions c = true ↔
      knotSignature c = 0 ∧ vassilievArf c = false ∧ ∃ k : Nat, k * k = knotDet c := by
  unfold passesSliceObstructions
  cases hSig : decide (knotSignature c = 0) with
  | false =>
      constructor
      · intro h; cases h
      · rintro ⟨hZ, _⟩
        have hT : decide (knotSignature c = 0) = true := decide_eq_true hZ
        rw [hSig] at hT; cases hT
  | true =>
      have hSigEq : knotSignature c = 0 := of_decide_eq_true hSig
      cases hArf : vassilievArf c with
      | true =>
          constructor
          · intro h; cases h
          · rintro ⟨_, hF, _⟩; cases hF
      | false =>
          change isPerfectSquare (knotDet c) = true ↔ _
          exact (isPerfectSquare_iff (knotDet c)).trans
            ⟨fun h => ⟨hSigEq, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- Exact specification of `vanishesTristramLevineOn`: returns `true` iff every sample point
`p ∈ pts` has `tristramLevineSignature p.1 p.2 c = 0`. -/
theorem vanishesTristramLevineOn_iff (pts : List (Int × Int)) (c : Closure) :
    vanishesTristramLevineOn pts c = true ↔
      ∀ p : Int × Int, p ∈ pts → tristramLevineSignature p.1 p.2 c = 0 := by
  induction pts with
  | nil =>
      exact ⟨fun _ _ hMem => False.elim (List.not_mem_nil hMem), fun _ => rfl⟩
  | cons hd rest ih =>
      rcases hd with ⟨a, b⟩
      change (decide (tristramLevineSignature a b c = 0) && vanishesTristramLevineOn rest c) = true ↔
        ∀ p : Int × Int, p ∈ (a, b) :: rest → tristramLevineSignature p.1 p.2 c = 0
      cases hCur : decide (tristramLevineSignature a b c = 0) with
      | false =>
          constructor
          · intro h; cases h
          · intro hAll
            have h0 := hAll (a, b) (List.Mem.head rest)
            have hT : decide (tristramLevineSignature a b c = 0) = true := decide_eq_true h0
            rw [hCur] at hT; cases hT
      | true =>
          have h0 : tristramLevineSignature a b c = 0 := of_decide_eq_true hCur
          change vanishesTristramLevineOn rest c = true ↔ _
          exact ih.trans ⟨fun hRest p hp => by
            cases hp with
            | head => exact h0
            | tail _ hMem => exact hRest p hMem,
            fun hAll p hMem => hAll p (List.Mem.tail _ hMem)⟩

/-- Exact specification of `passesRationalSliceObstructions`. -/
theorem passesRationalSliceObstructions_iff (pts : List (Int × Int)) (c : Closure) :
    passesRationalSliceObstructions pts c = true ↔
      passesSliceObstructions c = true ∧
      ∀ p : Int × Int, p ∈ pts → tristramLevineSignature p.1 p.2 c = 0 := by
  unfold passesRationalSliceObstructions
  cases hBase : passesSliceObstructions c with
  | false =>
      constructor
      · intro h; cases h
      · rintro ⟨hT, _⟩; cases hT
  | true =>
      change vanishesTristramLevineOn pts c = true ↔ _
      exact (vanishesTristramLevineOn_iff pts c).trans
        ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩

/-- Every sample point `p ∈ pts` gives a lower bound on `tristramLevineSliceBound pts c`. -/
theorem le_tristramLevineSliceBound_of_mem {pts : List (Int × Int)} {p : Int × Int}
    (hMem : p ∈ pts) (c : Closure) :
    (tristramLevineSignature p.1 p.2 c).natAbs / 2 ≤ tristramLevineSliceBound pts c := by
  induction pts with
  | nil => exact False.elim (List.not_mem_nil hMem)
  | cons hd rest ih =>
      rcases hd with ⟨a, b⟩
      change _ ≤ if (tristramLevineSignature a b c).natAbs / 2 ≤ tristramLevineSliceBound rest c
        then tristramLevineSliceBound rest c
        else (tristramLevineSignature a b c).natAbs / 2
      cases hMem with
      | head =>
          cases Nat.decLe ((tristramLevineSignature a b c).natAbs / 2)
              (tristramLevineSliceBound rest c) with
          | isTrue hLe => rw [ite_eq_left hLe]; exact hLe
          | isFalse hGt => rw [ite_eq_right hGt]; exact Nat.le_refl _
      | tail _ hTail =>
          have hR := ih hTail
          cases Nat.decLe ((tristramLevineSignature a b c).natAbs / 2)
              (tristramLevineSliceBound rest c) with
          | isTrue hLe => rw [ite_eq_left hLe]; exact hR
          | isFalse hGt => rw [ite_eq_right hGt]; exact Nat.le_trans hR (by omega0)

/-- Exact universal upper-bound characterization of `tristramLevineSliceBound pts c`. -/
theorem tristramLevineSliceBound_le_iff (pts : List (Int × Int)) (c : Closure) (B : Nat) :
    tristramLevineSliceBound pts c ≤ B ↔
      ∀ p : Int × Int, p ∈ pts → (tristramLevineSignature p.1 p.2 c).natAbs / 2 ≤ B := by
  constructor
  · intro hLe p hp
    exact Nat.le_trans (le_tristramLevineSliceBound_of_mem hp c) hLe
  · intro hAll
    induction pts with
    | nil => exact Nat.zero_le B
    | cons hd rest ih =>
        rcases hd with ⟨a, b⟩
        change (if (tristramLevineSignature a b c).natAbs / 2 ≤ tristramLevineSliceBound rest c
          then tristramLevineSliceBound rest c
          else (tristramLevineSignature a b c).natAbs / 2) ≤ B
        have hCur := hAll (a, b) (List.Mem.head rest)
        have hRest := ih (fun p hp => hAll p (List.Mem.tail _ hp))
        cases Nat.decLe ((tristramLevineSignature a b c).natAbs / 2)
            (tristramLevineSliceBound rest c) with
        | isTrue hLe => rw [ite_eq_left hLe]; exact hRest
        | isFalse hGt => rw [ite_eq_right hGt]; exact hCur

private theorem not_le_zero_of_ne_zero {n : Nat} (h : n ≠ 0) : ¬ n ≤ 0 := fun hLe =>
  h (Nat.eq_zero_of_le_zero hLe)

private theorem ite_le_max_nat (x y z : Nat) :
    (if x ≤ max y z then max y z else x) = max (if x ≤ y then y else x) z := by
  have hDef : ∀ a b : Nat, max a b = if a ≤ b then b else a := fun _ _ => rfl
  rw [hDef y z, hDef _ z]
  cases Nat.decLe y z with
  | isTrue hyz =>
      rw [ite_eq_left hyz]
      cases Nat.decLe x y with
      | isTrue hxy =>
          have hxz : x ≤ z := Nat.le_trans hxy hyz
          rw [ite_eq_left hxz, ite_eq_left hxy, ite_eq_left hyz]
      | isFalse hxy =>
          rw [ite_eq_right hxy]
  | isFalse hyz =>
      rw [ite_eq_right hyz]
      have hzy : z ≤ y := Nat.le_of_not_le hyz
      cases Nat.decLe x y with
      | isTrue hxy =>
          rw [ite_eq_left hxy, ite_eq_right hyz]
      | isFalse hxy =>
          have hzx : ¬ x ≤ z := fun hxz => hxy (Nat.le_trans hxz hzy)
          rw [ite_eq_right hxy, ite_eq_right hzx]

/-- On the single point `[(1, 0)]`, `tristramLevineSliceBound` equals `sliceGenusLowerBound`. -/
theorem tristramLevineSliceBound_singleton_negOne (c : Closure) :
    tristramLevineSliceBound [(1, 0)] c = sliceGenusLowerBound c := by
  change (if (tristramLevineSignature 1 0 c).natAbs / 2 ≤ 0 then 0
    else (tristramLevineSignature 1 0 c).natAbs / 2) = (knotSignature c).natAbs / 2
  rw [(tristramLevine_at_negOne c).1]
  cases decEq ((knotSignature c).natAbs / 2) 0 with
  | isTrue h0 =>
      rw [h0]; rfl
  | isFalse hNe =>
      rw [ite_eq_right (not_le_zero_of_ne_zero hNe)]

/-- Any sample list containing `(1, 0)` dominates `sliceGenusLowerBound c`. -/
theorem sliceGenusLowerBound_le_tristramLevineSliceBound {pts : List (Int × Int)}
    (hMem : (1, 0) ∈ pts) (c : Closure) :
    sliceGenusLowerBound c ≤ tristramLevineSliceBound pts c := by
  unfold sliceGenusLowerBound
  rw [← (tristramLevine_at_negOne c).1]
  exact le_tristramLevineSliceBound_of_mem hMem c

/-- Append composition for `tristramLevineSliceBound`: taking the union of two sample lists takes
the maximum of their bounds. -/
theorem tristramLevineSliceBound_append (pts₁ pts₂ : List (Int × Int)) (c : Closure) :
    tristramLevineSliceBound (pts₁ ++ pts₂) c =
      max (tristramLevineSliceBound pts₁ c) (tristramLevineSliceBound pts₂ c) := by
  induction pts₁ with
  | nil =>
      change tristramLevineSliceBound pts₂ c = if 0 ≤ tristramLevineSliceBound pts₂ c
        then tristramLevineSliceBound pts₂ c else 0
      rw [ite_eq_left (Nat.zero_le _)]
  | cons hd rest ih =>
      rcases hd with ⟨a, b⟩
      change (if (tristramLevineSignature a b c).natAbs / 2 ≤
          tristramLevineSliceBound (rest ++ pts₂) c
        then tristramLevineSliceBound (rest ++ pts₂) c
        else (tristramLevineSignature a b c).natAbs / 2) =
        max (if (tristramLevineSignature a b c).natAbs / 2 ≤ tristramLevineSliceBound rest c
          then tristramLevineSliceBound rest c
          else (tristramLevineSignature a b c).natAbs / 2)
          (tristramLevineSliceBound pts₂ c)
      rw [ih]
      exact ite_le_max_nat ((tristramLevineSignature a b c).natAbs / 2)
        (tristramLevineSliceBound rest c) (tristramLevineSliceBound pts₂ c)

/-- Mirror invariance of `tristramLevineSliceBound`. -/
theorem tristramLevineSliceBound_mirror (pts : List (Int × Int)) (c : Closure) :
    tristramLevineSliceBound pts (Markov.mirror c) = tristramLevineSliceBound pts c := by
  induction pts with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨a, b⟩
      change (if (tristramLevineSignature a b (Markov.mirror c)).natAbs / 2 ≤
          tristramLevineSliceBound rest (Markov.mirror c)
        then tristramLevineSliceBound rest (Markov.mirror c)
        else (tristramLevineSignature a b (Markov.mirror c)).natAbs / 2) =
        (if (tristramLevineSignature a b c).natAbs / 2 ≤ tristramLevineSliceBound rest c
        then tristramLevineSliceBound rest c
        else (tristramLevineSignature a b c).natAbs / 2)
      rw [(tristramLevine_mirror a b c).1, Int.natAbs_neg, ih]

/-- Mirror invariance of `vanishesTristramLevineOn`. -/
theorem vanishesTristramLevineOn_mirror (pts : List (Int × Int)) (c : Closure) :
    vanishesTristramLevineOn pts (Markov.mirror c) = vanishesTristramLevineOn pts c := by
  induction pts with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨a, b⟩
      change (decide (tristramLevineSignature a b (Markov.mirror c) = 0) &&
        vanishesTristramLevineOn rest (Markov.mirror c)) =
        (decide (tristramLevineSignature a b c = 0) && vanishesTristramLevineOn rest c)
      rw [(tristramLevine_mirror a b c).1, ih]
      cases decEq (tristramLevineSignature a b c) 0 with
      | isTrue h0 =>
          have hN : -tristramLevineSignature a b c = 0 := by rw [h0]; rfl
          rw [decide_eq_true h0, decide_eq_true hN]
      | isFalse hNe =>
          have hN : -tristramLevineSignature a b c ≠ 0 := by omega0
          rw [decide_eq_false hNe, decide_eq_false hN]

/-- Vanishing of Tristram–Levine signatures across `pts` implies `tristramLevineSliceBound pts c = 0`. -/
theorem tristramLevineSliceBound_eq_zero_of_vanishes {pts : List (Int × Int)} {c : Closure}
    (hVan : vanishesTristramLevineOn pts c = true) :
    tristramLevineSliceBound pts c = 0 := by
  have hLe : tristramLevineSliceBound pts c ≤ 0 :=
    (tristramLevineSliceBound_le_iff pts c 0).mpr (fun p hp => by
      rw [(vanishesTristramLevineOn_iff pts c).mp hVan p hp]; exact Nat.le_refl 0)
  exact Nat.eq_zero_of_le_zero hLe

/-- On an empty sample list, `passesRationalSliceObstructions` equals `passesSliceObstructions`. -/
theorem passesRationalSliceObstructions_nil (c : Closure) :
    passesRationalSliceObstructions [] c = passesSliceObstructions c := by
  unfold passesRationalSliceObstructions vanishesTristramLevineOn
  cases passesSliceObstructions c <;> rfl

/-- On the single point `[(1, 0)]`, `passesRationalSliceObstructions` equals
`passesSliceObstructions` (since `σ(1, 0) = knotSignature` is already checked). -/
theorem passesRationalSliceObstructions_singleton_negOne (c : Closure) :
    passesRationalSliceObstructions [(1, 0)] c = passesSliceObstructions c := by
  unfold passesRationalSliceObstructions passesSliceObstructions vanishesTristramLevineOn
  rw [(tristramLevine_at_negOne c).1]
  cases decide (knotSignature c = 0) <;> cases vassilievArf c <;>
    cases isPerfectSquare (knotDet c) <;> rfl

/-- The unknot has zero `tristramLevineSliceBound` and passes all rational slice obstructions
for every sample list `pts`. -/
theorem rationalSliceObstructions_unknot (pts : List (Int × Int)) :
    tristramLevineSliceBound pts ⟨1, []⟩ = 0 ∧
    vanishesTristramLevineOn pts ⟨1, []⟩ = true ∧
    passesRationalSliceObstructions pts ⟨1, []⟩ = true := by
  have hVan : vanishesTristramLevineOn pts ⟨1, []⟩ = true :=
    (vanishesTristramLevineOn_iff pts ⟨1, []⟩).mpr (fun p _ => (tristramLevine_unknot p.1 p.2).1)
  have hBound : tristramLevineSliceBound pts ⟨1, []⟩ = 0 :=
    tristramLevineSliceBound_eq_zero_of_vanishes hVan
  have hPass : passesRationalSliceObstructions pts ⟨1, []⟩ = true := by
    unfold passesRationalSliceObstructions
    have hBase : passesSliceObstructions ⟨1, []⟩ = true := by decide
    rw [hBase, hVan]; rfl
  exact ⟨hBound, hVan, hPass⟩

/-- **Markov transport for Fox–Milnor witnesses**: a `FoxMilnorPolyWitness` for
`alexanderSymmetric c₁` transports directly along any Markov equivalence `c₁ ~_M c₂`. -/
@[expose] def FoxMilnorPolyWitness.transport_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂)
    (w : FoxMilnorPolyWitness (alexanderSymmetric c₁)) :
    FoxMilnorPolyWitness (alexanderSymmetric c₂) :=
  alexanderSymmetric_markov hEq ▸ w

end

end Purelib.Topology.Knot.Invariants.SliceObstructions
