module

public import Mathlib.Algebra.Ring.Defs
import Purelib.Algebra.Ring.Int
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Int.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Recursive signed box arithmetic (`Box`)

Constructive, quotient-free formalization of N. J. Wildberger's recursive box arithmetic
(hereditary finite signed multisets with box/anti-box cancellation).

Every `Box` is a canonical finite tree of `(child : Box, multiplicity : Int)` pairs sorted
strictly by a decidable structural total order `cmpBox` with nonzero integer multiplicities,
so `=` is literal structural equality and box/anti-box cancellation `[b] + (-[b]) = []` is
definitional on merge.

A single generic bilinear lift `liftOp (op : Box → Box → Box)` generates the entire
Wildberger operation ladder at arbitrary nesting depth:
- addition `+` is signed multiset union (abelian group `(Box, +, -, 0)`),
- multiplication `mul := liftOp add` (`[a] * [b] = [a + b]`) gives a commutative ring with
  unit `[0]` (embedding `ℤ` at level 1, polynumbers `ℤ[x]` at level 2, and multivariate /
  prime-factorization monomials at level 3),
- caret `caret := liftOp mul` (`[a] ∧ [b] = [a * b]`) gives a commutative ring with unit
  `[[0]]` (embedding finite multiplicative Dirichlet convolution directly at level 2),
- `evalBox φ` is a ring homomorphism into any commutative ring whenever `φ` respects `op`,
- and `antiBox_geom_annihilate` proves the universal finite geometric/anti-box identity
  `([e] - [x]) ⋆ (∑_{k=0}^K [x^{⋆k}]) = [e] - [x^{⋆(K+1)}]` once for any `op` with left unit `e`.
-/

namespace Purelib.Algebra

open Purelib.Algebra.Ring
open Purelib.Data.Int

/-- Pure structural comparison on `Nat` (zero `Decidable` overhead). -/
@[expose] public def cmpNat : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | a + 1, b + 1 => cmpNat a b

/-- Pure structural comparison on `Int` matching standard integer order. -/
@[expose] public def cmpInt : Int → Int → Ordering
  | .negSucc a, .negSucc b => cmpNat b a
  | .negSucc _, .ofNat _ => .lt
  | .ofNat _, .negSucc _ => .gt
  | .ofNat a, .ofNat b => cmpNat a b

/-- Boolean non-zero test on `Int` without `Decidable` indirection. -/
@[expose] public def intNonZero : Int → Bool
  | .ofNat 0 => false
  | _ => true

set_option genInjectivity false in
mutual
  /-- Raw finite recursive signed box (tree of `(child, multiplicity)` entries). -/
  public inductive RawBox : Type where
    | mk : RawEntries → RawBox

  /-- Raw entry list of a recursive signed box. -/
  public inductive RawEntries : Type where
    | nil : RawEntries
    | cons : RawBox → Int → RawEntries → RawEntries
end

constructive_injectivity RawBox
constructive_injectivity RawEntries

mutual
  /-- Decidable lexicographic total order on raw recursive boxes. -/
  @[expose] public def cmpBox : RawBox → RawBox → Ordering
    | .mk xs, .mk ys => cmpEntries xs ys

  /-- Decidable lexicographic total order on raw entry lists. -/
  @[expose] public def cmpEntries : RawEntries → RawEntries → Ordering
    | .nil, .nil => .eq
    | .nil, .cons _ _ _ => .lt
    | .cons _ _ _, .nil => .gt
    | .cons b1 c1 t1, .cons b2 c2 t2 =>
        match cmpBox b1 b2 with
        | .lt => .lt
        | .gt => .gt
        | .eq =>
            match cmpInt c1 c2 with
            | .lt => .lt
            | .gt => .gt
            | .eq => cmpEntries t1 t2
end

mutual
  /-- Canonical normal-form check for a raw box (strictly ascending keys, nonzero counts). -/
  @[expose] public def isCanonBox : RawBox → Bool
    | .mk xs => isCanonEntries xs

  /-- Canonical normal-form check for a raw entry list. -/
  @[expose] public def isCanonEntries : RawEntries → Bool
    | .nil => true
    | .cons b c t => isCanonBox b && intNonZero c && isCanonEntriesAbove b t

  /-- Canonical check that every entry in the list has key strictly greater than `bound`. -/
  @[expose] public def isCanonEntriesAbove (bound : RawBox) : RawEntries → Bool
    | .nil => true
    | .cons b c t =>
        (cmpBox bound b == .lt) && isCanonBox b && intNonZero c && isCanonEntriesAbove b t
end

/-! ### Order and canonicality lemmas -/

private theorem rawEntries_rec_list {motive : RawEntries → Prop}
    (hNil : motive .nil)
    (hCons : ∀ b c t, motive t → motive (.cons b c t)) :
    ∀ xs, motive xs
  | .nil => hNil
  | .cons b c t => hCons b c t (rawEntries_rec_list hNil hCons t)

private theorem cmpNat_refl : ∀ a : Nat, cmpNat a a = .eq
  | 0 => rfl
  | a + 1 => cmpNat_refl a

private theorem cmpNat_eq_iff : ∀ a b : Nat, cmpNat a b = .eq ↔ a = b
  | 0, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | 0, _ + 1 => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | _ + 1, 0 => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | a + 1, b + 1 =>
      ⟨fun h => congrArg Nat.succ ((cmpNat_eq_iff a b).mp h),
       fun h => (cmpNat_eq_iff a b).mpr (Nat.succ.inj h)⟩

private theorem cmpNat_swap : ∀ a b : Nat, cmpNat a b = (cmpNat b a).swap
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => cmpNat_swap a b

private theorem cmpNat_trans : ∀ {a b c : Nat},
    cmpNat a b = .lt → cmpNat b c = .lt → cmpNat a c = .lt
  | 0, 0, _, h1, _ => by cases h1
  | 0, _ + 1, 0, _, h2 => by cases h2
  | 0, _ + 1, _ + 1, _, _ => rfl
  | _ + 1, 0, _, h1, _ => by cases h1
  | _ + 1, _ + 1, 0, _, h2 => by cases h2
  | a + 1, b + 1, c + 1, h1, h2 => cmpNat_trans (a := a) (b := b) (c := c) h1 h2

private theorem cmpInt_refl (a : Int) : cmpInt a a = .eq := by
  cases a with
  | ofNat n => exact cmpNat_refl n
  | negSucc n => exact cmpNat_refl n

private theorem cmpInt_eq_iff {a b : Int} : cmpInt a b = .eq ↔ a = b := by
  cases a <;> cases b <;> simp only [cmpInt]
  · exact ⟨fun h => congrArg Int.ofNat ((cmpNat_eq_iff _ _).mp h),
      fun h => (cmpNat_eq_iff _ _).mpr (Int.ofNat.inj h)⟩
  · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  · exact ⟨fun h => congrArg Int.negSucc ((cmpNat_eq_iff _ _).mp h).symm,
      fun h => (cmpNat_eq_iff _ _).mpr (Int.negSucc.inj h).symm⟩

private theorem cmpInt_swap (a b : Int) : cmpInt a b = (cmpInt b a).swap := by
  cases a <;> cases b <;> simp only [cmpInt]
  · exact cmpNat_swap _ _
  · rfl
  · rfl
  · exact cmpNat_swap _ _

private theorem cmpInt_trans {a b c : Int}
    (hab : cmpInt a b = .lt) (hbc : cmpInt b c = .lt) : cmpInt a c = .lt := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          cases c with
          | ofNat k => exact cmpNat_trans hab hbc
          | negSucc _ => cases hbc
      | negSucc _ => cases hab
  | negSucc m =>
      cases b with
      | ofNat _ =>
          cases c with
          | ofNat _ => rfl
          | negSucc _ => cases hbc
      | negSucc n =>
          cases c with
          | ofNat _ => rfl
          | negSucc k => exact cmpNat_trans hbc hab

private theorem intNonZero_eq_true {c : Int} : intNonZero c = true ↔ c ≠ 0 := by
  cases c with
  | ofNat n =>
      cases n with
      | zero => exact ⟨(fun h => by cases h), (fun h => False.elim (h rfl))⟩
      | succ _ => exact ⟨(fun _ h => by cases h), (fun _ => rfl)⟩
  | negSucc _ =>
      exact ⟨(fun _ h => by cases h), (fun _ => rfl)⟩

private theorem intNonZero_neg (c : Int) : intNonZero (-c) = intNonZero c := by
  cases c with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ _ => rfl
  | negSucc _ => rfl

mutual
  private theorem cmpBox_refl : ∀ a : RawBox, cmpBox a a = .eq
    | .mk xs => cmpEntries_refl xs

  private theorem cmpEntries_refl : ∀ xs : RawEntries, cmpEntries xs xs = .eq
    | .nil => rfl
    | .cons b c t => by
        unfold cmpEntries
        rw [cmpBox_refl b, cmpInt_refl c, cmpEntries_refl t]
end

mutual
  private theorem cmpBox_eq_imp : ∀ a b : RawBox, cmpBox a b = .eq → a = b
    | .mk xs, .mk ys, h => congrArg RawBox.mk (cmpEntries_eq_imp xs ys h)

  private theorem cmpEntries_eq_imp : ∀ xs ys : RawEntries, cmpEntries xs ys = .eq → xs = ys
    | .nil, .nil, _ => rfl
    | .nil, .cons _ _ _, h => by cases h
    | .cons _ _ _, .nil, h => by cases h
    | .cons b1 c1 t1, .cons b2 c2 t2, h => by
        unfold cmpEntries at h
        cases hb : cmpBox b1 b2 with
        | lt => rw [hb] at h; cases h
        | gt => rw [hb] at h; cases h
        | eq =>
            rw [hb] at h
            cases hc : cmpInt c1 c2 with
            | lt => rw [hc] at h; cases h
            | gt => rw [hc] at h; cases h
            | eq =>
                rw [hc] at h
                rw [cmpBox_eq_imp b1 b2 hb, cmpInt_eq_iff.mp hc, cmpEntries_eq_imp t1 t2 h]
end

mutual
  private theorem cmpBox_swap : ∀ a b : RawBox, cmpBox a b = (cmpBox b a).swap
    | .mk xs, .mk ys => cmpEntries_swap xs ys

  private theorem cmpEntries_swap : ∀ xs ys : RawEntries, cmpEntries xs ys = (cmpEntries ys xs).swap
    | .nil, .nil => rfl
    | .nil, .cons _ _ _ => rfl
    | .cons _ _ _, .nil => rfl
    | .cons b1 c1 t1, .cons b2 c2 t2 => by
        unfold cmpEntries
        rw [cmpBox_swap b1 b2]
        cases cmpBox b2 b1 with
        | lt => rfl
        | gt => rfl
        | eq =>
            rw [cmpInt_swap c1 c2]
            cases cmpInt c2 c1 with
            | lt => rfl
            | gt => rfl
            | eq => exact cmpEntries_swap t1 t2
end

mutual
  private theorem cmpBox_trans : ∀ a b c : RawBox,
      cmpBox a b = .lt → cmpBox b c = .lt → cmpBox a c = .lt
    | .mk xs, .mk ys, .mk zs, h1, h2 => cmpEntries_trans xs ys zs h1 h2

  private theorem cmpEntries_trans : ∀ xs ys zs : RawEntries,
      cmpEntries xs ys = .lt → cmpEntries ys zs = .lt → cmpEntries xs zs = .lt
    | .nil, .nil, _, h1, _ => by cases h1
    | .nil, .cons _ _ _, .nil, _, h2 => by cases h2
    | .nil, .cons _ _ _, .cons _ _ _, _, _ => rfl
    | .cons _ _ _, .nil, _, h1, _ => by cases h1
    | .cons _ _ _, .cons _ _ _, .nil, _, h2 => by cases h2
    | .cons b1 c1 t1, .cons b2 c2 t2, .cons b3 c3 t3, h1, h2 => by
        unfold cmpEntries at h1 h2 ⊢
        cases h12 : cmpBox b1 b2 with
        | gt => rw [h12] at h1; cases h1
        | lt =>
            cases h23 : cmpBox b2 b3 with
            | gt => rw [h23] at h2; cases h2
            | lt => rw [cmpBox_trans b1 b2 b3 h12 h23]
            | eq =>
                have hEq := cmpBox_eq_imp b2 b3 h23
                subst hEq; rw [h12]
        | eq =>
            have hEq12 := cmpBox_eq_imp b1 b2 h12
            subst hEq12
            rw [cmpBox_refl b1] at h1
            cases h23 : cmpBox b1 b3 with
            | gt => rw [h23] at h2; cases h2
            | lt => rfl
            | eq =>
                have hEq13 := cmpBox_eq_imp b1 b3 h23
                subst hEq13
                rw [cmpBox_refl b1] at h2
                cases hc12 : cmpInt c1 c2 with
                | gt => rw [hc12] at h1; cases h1
                | lt =>
                    cases hc23 : cmpInt c2 c3 with
                    | gt => rw [hc23] at h2; cases h2
                    | lt => rw [cmpInt_trans hc12 hc23]
                    | eq =>
                        have hEq := cmpInt_eq_iff.mp hc23
                        subst hEq; rw [hc12]
                | eq =>
                    have hEqC := cmpInt_eq_iff.mp hc12
                    subst hEqC
                    rw [cmpInt_refl c1] at h1
                    cases hc23 : cmpInt c1 c3 with
                    | gt => rw [hc23] at h2; cases h2
                    | lt => rfl
                    | eq =>
                        have hEqC2 := cmpInt_eq_iff.mp hc23
                        subst hEqC2
                        rw [cmpInt_refl c1] at h2
                        exact cmpEntries_trans t1 t2 t3 h1 h2
end

private theorem cmpBox_lt_of_gt {a b : RawBox} (h : cmpBox a b = .gt) : cmpBox b a = .lt := by
  have hs := cmpBox_swap b a
  rw [h] at hs
  exact hs

private theorem cmpBox_beq_lt {a b : RawBox} :
    (cmpBox a b == .lt) = true ↔ cmpBox a b = .lt := by
  cases cmpBox a b
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-- Boolean conjunction is true iff both conjuncts are true. -/
public theorem bool_and_true {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b
  · exact ⟨(fun h => by cases h), (fun h => by cases h.1)⟩
  · exact ⟨(fun h => by cases h), (fun h => by cases h.1)⟩
  · exact ⟨(fun h => by cases h), (fun h => by cases h.2)⟩
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

/-- A canonical list strictly above a bound is canonical. -/
public theorem isCanonEntries_of_above {bound : RawBox} {xs : RawEntries}
    (h : isCanonEntriesAbove bound xs = true) : isCanonEntries xs = true := by
  cases xs with
  | nil => rfl
  | cons b c t =>
      unfold isCanonEntriesAbove at h
      unfold isCanonEntries
      rcases bool_and_true.mp h with ⟨h1, h4⟩
      rcases bool_and_true.mp h1 with ⟨h2, h3⟩
      rcases bool_and_true.mp h2 with ⟨_, hb⟩
      rw [hb, h3, h4]; rfl

private theorem isCanonEntriesAbove_of_lt {lo hi : RawBox} {xs : RawEntries}
    (hLt : cmpBox lo hi = .lt) (h : isCanonEntriesAbove hi xs = true) :
    isCanonEntriesAbove lo xs = true := by
  cases xs with
  | nil => rfl
  | cons b c t =>
      unfold isCanonEntriesAbove at h ⊢
      rcases bool_and_true.mp h with ⟨h1, h4⟩
      rcases bool_and_true.mp h1 with ⟨h2, h3⟩
      rcases bool_and_true.mp h2 with ⟨hHi, hb⟩
      have hLo : cmpBox lo b = .lt := cmpBox_trans lo hi b hLt (cmpBox_beq_lt.mp hHi)
      rw [cmpBox_beq_lt.mpr hLo, hb, h3, h4]; rfl

/-! ### Raw operations (all purely structural, zero `WellFounded.fix`) -/

/-- Exact lookup of the multiplicity of a raw box in a raw entry list. -/
@[expose] public def coeffEntries (b : RawBox) : RawEntries → Int
  | .nil => 0
  | .cons b1 c1 t1 =>
      match cmpBox b b1 with
      | .eq => c1
      | _ => coeffEntries b t1

/-- Negate all top-level multiplicities (box/anti-box flip). -/
@[expose] public def negEntries : RawEntries → RawEntries
  | .nil => .nil
  | .cons b c t => .cons b (-c) (negEntries t)

/-- Structurally insert a single `(b, c)` entry into a canonical entry list, preserving
strict ascending order and cancelling box/anti-box pairs when counts sum to `0`. -/
@[expose] public def insertEntry (b : RawBox) (c : Int) : RawEntries → RawEntries
  | .nil => if intNonZero c then .cons b c .nil else .nil
  | .cons b2 c2 t2 =>
      match cmpBox b b2 with
      | .lt => if intNonZero c then .cons b c (.cons b2 c2 t2) else .cons b2 c2 t2
      | .gt => .cons b2 c2 (insertEntry b c t2)
      | .eq =>
          let c' := c + c2
          if intNonZero c' then .cons b2 c' t2
          else t2

/-- Structural sorted merge of two canonical entry lists with box/anti-box cancellation. -/
@[expose] public def mergeEntries : RawEntries → RawEntries → RawEntries
  | .nil, ys => ys
  | .cons b c t, ys => insertEntry b c (mergeEntries t ys)

private theorem isCanonEntriesAbove_neg {bound : RawBox} :
    ∀ xs : RawEntries, isCanonEntriesAbove bound xs = true →
      isCanonEntriesAbove bound (negEntries xs) = true
  | .nil, _ => rfl
  | .cons b c t, h => by
      unfold negEntries
      unfold isCanonEntriesAbove at h ⊢
      rcases bool_and_true.mp h with ⟨h1, h4⟩
      rcases bool_and_true.mp h1 with ⟨h2, h3⟩
      rcases bool_and_true.mp h2 with ⟨hCmp, hb⟩
      rw [hCmp, hb, intNonZero_neg c, h3, isCanonEntriesAbove_neg t h4]; rfl

/-- Negating top-level counts preserves canonicality. -/
public theorem isCanonEntries_neg :
    ∀ xs : RawEntries, isCanonEntries xs = true → isCanonEntries (negEntries xs) = true
  | .nil, _ => rfl
  | .cons b c t, h => by
      unfold negEntries
      unfold isCanonEntries at h ⊢
      rcases bool_and_true.mp h with ⟨h1, h3⟩
      rcases bool_and_true.mp h1 with ⟨hb, hc⟩
      rw [hb, intNonZero_neg c, hc, isCanonEntriesAbove_neg t h3]; rfl

private theorem coeffEntries_neg (b : RawBox) :
    ∀ xs : RawEntries, coeffEntries b (negEntries xs) = -(coeffEntries b xs)
  | .nil => rfl
  | .cons b1 c1 t1 => by
      unfold negEntries coeffEntries
      cases cmpBox b b1 with
      | eq => rfl
      | lt => exact coeffEntries_neg b t1
      | gt => exact coeffEntries_neg b t1

private theorem coeffEntries_eq_zero_of_above {b : RawBox} :
    ∀ {bound : RawBox} {xs : RawEntries},
      isCanonEntriesAbove bound xs = true → cmpBox b bound ≠ .gt →
      coeffEntries b xs = 0
  | _, .nil, _, _ => rfl
  | bound, .cons b1 c1 t1, h, hLe => by
      unfold isCanonEntriesAbove at h
      rcases bool_and_true.mp h with ⟨h1, h4⟩
      rcases bool_and_true.mp h1 with ⟨h2, _⟩
      rcases bool_and_true.mp h2 with ⟨hCmp, _⟩
      have hBoundLt : cmpBox bound b1 = .lt := cmpBox_beq_lt.mp hCmp
      have hBLt : cmpBox b b1 = .lt := by
        cases hBB : cmpBox b bound with
        | lt => exact cmpBox_trans b bound b1 hBB hBoundLt
        | eq =>
            have hEq := cmpBox_eq_imp b bound hBB
            subst hEq; exact hBoundLt
        | gt => exact False.elim (hLe hBB)
      unfold coeffEntries
      rw [hBLt]
      exact coeffEntries_eq_zero_of_above h4 (by rw [hBLt]; intro hcontra; cases hcontra)

private theorem int_eq_zero_of_intNonZero_false {c : Int} (h : intNonZero c = false) : c = 0 := by
  cases hC : c with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ _ => rw [hC] at h; cases h
  | negSucc _ => rw [hC] at h; cases h

private theorem ite_bool_true {α : Type*} (a b : α) :
    (if true = true then a else b) = a := rfl

private theorem ite_bool_false {α : Type*} (a b : α) :
    (if false = true then a else b) = b := rfl

private theorem isCanonEntriesAbove_insertEntry (b : RawBox) (c : Int) (hb : isCanonBox b = true) :
    ∀ (ys : RawEntries) (lo : RawBox),
      cmpBox lo b = .lt → isCanonEntriesAbove lo ys = true →
      isCanonEntriesAbove lo (insertEntry b c ys) = true
  | .nil, lo, hLoB, _ => by
      unfold insertEntry
      cases hNZ : intNonZero c with
      | false => rfl
      | true =>
          rw [ite_bool_true]
          unfold isCanonEntriesAbove
          rw [cmpBox_beq_lt.mpr hLoB, hb, hNZ]; rfl
  | .cons b2 c2 t2, lo, hLoB, hys => by
      unfold insertEntry
      have hys' := hys
      unfold isCanonEntriesAbove at hys'
      rcases bool_and_true.mp hys' with ⟨hy1, hyt2⟩
      rcases bool_and_true.mp hy1 with ⟨hy2, hyc2⟩
      rcases bool_and_true.mp hy2 with ⟨hLoB2, hyb2⟩
      cases h12 : cmpBox b b2 with
      | lt =>
          cases hNZ : intNonZero c with
          | false => rw [ite_bool_false]; exact hys
          | true =>
              rw [ite_bool_true]
              unfold isCanonEntriesAbove
              rw [cmpBox_beq_lt.mpr hLoB, hb, hNZ]
              unfold isCanonEntriesAbove
              rw [cmpBox_beq_lt.mpr h12, hyb2, hyc2, hyt2]; rfl
      | gt =>
          have h21 : cmpBox b2 b = .lt := cmpBox_lt_of_gt h12
          have hTail := isCanonEntriesAbove_insertEntry b c hb t2 b2 h21 hyt2
          unfold isCanonEntriesAbove
          rw [hLoB2, hyb2, hyc2, hTail]; rfl
      | eq =>
          cases hNZ : intNonZero (c + c2) with
          | true =>
              dsimp only; rw [hNZ, ite_bool_true]
              unfold isCanonEntriesAbove
              rw [hLoB2, hyb2, hNZ, hyt2]; rfl
          | false =>
              dsimp only; rw [hNZ, ite_bool_false]
              exact isCanonEntriesAbove_of_lt (cmpBox_beq_lt.mp hLoB2) hyt2

/-- Inserting a canonical child into a canonical entry list preserves canonicality. -/
public theorem isCanonEntries_insertEntry (b : RawBox) (c : Int) (hb : isCanonBox b = true) :
    ∀ ys : RawEntries, isCanonEntries ys = true →
      isCanonEntries (insertEntry b c ys) = true
  | .nil, _ => by
      unfold insertEntry
      cases hNZ : intNonZero c with
      | false => rfl
      | true =>
          rw [ite_bool_true]
          unfold isCanonEntries isCanonEntriesAbove
          rw [hb, hNZ]; rfl
  | .cons b2 c2 t2, hys => by
      unfold insertEntry
      have hys' := hys
      unfold isCanonEntries at hys'
      rcases bool_and_true.mp hys' with ⟨hy1, hyt2⟩
      rcases bool_and_true.mp hy1 with ⟨hyb2, hyc2⟩
      cases h12 : cmpBox b b2 with
      | lt =>
          cases hNZ : intNonZero c with
          | false => rw [ite_bool_false]; exact hys
          | true =>
              rw [ite_bool_true]
              unfold isCanonEntries isCanonEntriesAbove
              rw [hb, hNZ, cmpBox_beq_lt.mpr h12, hyb2, hyc2, hyt2]; rfl
      | gt =>
          have h21 : cmpBox b2 b = .lt := cmpBox_lt_of_gt h12
          have hTail := isCanonEntriesAbove_insertEntry b c hb t2 b2 h21 hyt2
          unfold isCanonEntries
          rw [hyb2, hyc2, hTail]; rfl
      | eq =>
          cases hNZ : intNonZero (c + c2) with
          | true =>
              dsimp only; rw [hNZ, ite_bool_true]
              unfold isCanonEntries
              rw [hyb2, hNZ, hyt2]; rfl
          | false =>
              dsimp only; rw [hNZ, ite_bool_false]
              exact isCanonEntries_of_above hyt2

/-- Sorted merge of two canonical entry lists is canonical. -/
public theorem isCanonEntries_mergeEntries :
    ∀ xs ys : RawEntries,
      isCanonEntries xs = true → isCanonEntries ys = true →
      isCanonEntries (mergeEntries xs ys) = true
  | .nil, _, _, hys => hys
  | .cons b c t, ys, hxs, hys => by
      unfold mergeEntries
      unfold isCanonEntries at hxs
      rcases bool_and_true.mp hxs with ⟨hx1, hxt⟩
      rcases bool_and_true.mp hx1 with ⟨hxb, _⟩
      exact isCanonEntries_insertEntry b c hxb (mergeEntries t ys)
        (isCanonEntries_mergeEntries t ys (isCanonEntries_of_above hxt) hys)

private theorem coeffEntries_insertEntry (x b : RawBox) (c : Int) :
    ∀ ys : RawEntries, isCanonEntries ys = true →
      coeffEntries x (insertEntry b c ys) =
        (match cmpBox x b with | .eq => c | _ => 0) + coeffEntries x ys
  | .nil, _ => by
      unfold insertEntry
      cases hNZ : intNonZero c with
      | true =>
          rw [ite_bool_true]
          change (match cmpBox x b with | .eq => c | _ => 0) =
            (match cmpBox x b with | .eq => c | _ => 0) + 0
          omega0
      | false =>
          rw [ite_bool_false]
          have hc := int_eq_zero_of_intNonZero_false hNZ
          subst hc
          change 0 = (match cmpBox x b with | .eq => (0 : Int) | _ => 0) + 0
          cases cmpBox x b <;> rfl
  | .cons b2 c2 t2, hys => by
      unfold insertEntry
      have hys' := hys
      unfold isCanonEntries at hys'
      rcases bool_and_true.mp hys' with ⟨_, hyt2⟩
      cases h12 : cmpBox b b2 with
      | lt =>
          cases hNZ : intNonZero c with
          | true =>
              rw [ite_bool_true]
              change (match cmpBox x b with | .eq => c | _ => coeffEntries x (.cons b2 c2 t2)) =
                (match cmpBox x b with | .eq => c | _ => 0) + coeffEntries x (.cons b2 c2 t2)
              cases hxb : cmpBox x b with
              | eq =>
                  have hEq := cmpBox_eq_imp x b hxb
                  subst hEq
                  have hYs0 : coeffEntries x (.cons b2 c2 t2) = 0 := by
                    have hAb : isCanonEntriesAbove x (.cons b2 c2 t2) = true := by
                      unfold isCanonEntriesAbove
                      unfold isCanonEntries at hys
                      rcases bool_and_true.mp hys with ⟨hy1, hyt⟩
                      rcases bool_and_true.mp hy1 with ⟨hyb, hyc⟩
                      rw [cmpBox_beq_lt.mpr h12, hyb, hyc, hyt]; rfl
                    exact coeffEntries_eq_zero_of_above hAb (by rw [cmpBox_refl]; intro h; cases h)
                  dsimp only; rw [hYs0]; omega0
              | lt => dsimp only; omega0
              | gt => dsimp only; omega0
          | false =>
              rw [ite_bool_false]
              have hc := int_eq_zero_of_intNonZero_false hNZ
              subst hc
              cases cmpBox x b <;> dsimp only <;> omega0
      | gt =>
          have h21 : cmpBox b2 b = .lt := cmpBox_lt_of_gt h12
          change (match cmpBox x b2 with | .eq => c2 | _ => coeffEntries x (insertEntry b c t2)) =
            (match cmpBox x b with | .eq => c | _ => 0) +
              (match cmpBox x b2 with | .eq => c2 | _ => coeffEntries x t2)
          cases hxb2 : cmpBox x b2 with
          | eq =>
              have hEq := cmpBox_eq_imp x b2 hxb2
              subst hEq
              rw [h21]; dsimp only; omega0
          | lt =>
              rw [coeffEntries_insertEntry x b c t2 (isCanonEntries_of_above hyt2)]
          | gt =>
              rw [coeffEntries_insertEntry x b c t2 (isCanonEntries_of_above hyt2)]
      | eq =>
          have hEq := cmpBox_eq_imp b b2 h12
          subst hEq
          cases hNZ : intNonZero (c + c2) with
          | true =>
              dsimp only; rw [hNZ, ite_bool_true]
              change (match cmpBox x b with | .eq => c + c2 | _ => coeffEntries x t2) =
                (match cmpBox x b with | .eq => c | _ => 0) +
                  (match cmpBox x b with | .eq => c2 | _ => coeffEntries x t2)
              cases cmpBox x b <;> dsimp only <;> omega0
          | false =>
              dsimp only; rw [hNZ, ite_bool_false]
              have hZ := int_eq_zero_of_intNonZero_false hNZ
              change coeffEntries x t2 =
                (match cmpBox x b with | .eq => c | _ => 0) +
                  (match cmpBox x b with | .eq => c2 | _ => coeffEntries x t2)
              cases hxb : cmpBox x b with
              | eq =>
                  have hEqX := cmpBox_eq_imp x b hxb
                  subst hEqX
                  have ht20 := coeffEntries_eq_zero_of_above hyt2
                    (by rw [cmpBox_refl]; intro h; cases h)
                  dsimp only; rw [ht20, hZ]
              | lt => dsimp only; omega0
              | gt => dsimp only; omega0

private theorem coeffEntries_mergeEntries (x : RawBox) :
    ∀ xs ys : RawEntries,
      isCanonEntries xs = true → isCanonEntries ys = true →
      coeffEntries x (mergeEntries xs ys) = coeffEntries x xs + coeffEntries x ys
  | .nil, ys, _, _ => by
      change coeffEntries x ys = 0 + coeffEntries x ys; omega0
  | .cons b c t, ys, hxs, hys => by
      have hxs' := hxs
      unfold isCanonEntries at hxs'
      rcases bool_and_true.mp hxs' with ⟨_, hxt⟩
      change coeffEntries x (insertEntry b c (mergeEntries t ys)) =
        (match cmpBox x b with | .eq => c | _ => coeffEntries x t) + coeffEntries x ys
      rw [coeffEntries_insertEntry x b c (mergeEntries t ys)
        (isCanonEntries_mergeEntries t ys (isCanonEntries_of_above hxt) hys),
        coeffEntries_mergeEntries x t ys (isCanonEntries_of_above hxt) hys]
      cases hxb : cmpBox x b with
      | eq =>
          have hEq := cmpBox_eq_imp x b hxb
          subst hEq
          have ht0 := coeffEntries_eq_zero_of_above hxt (by rw [cmpBox_refl]; intro h; cases h)
          dsimp only; rw [ht0]; omega0
      | lt => dsimp only; omega0
      | gt => dsimp only; omega0

private theorem rawEntries_ext_coeff :
    ∀ xs ys : RawEntries,
      isCanonEntries xs = true → isCanonEntries ys = true →
      (∀ b : RawBox, coeffEntries b xs = coeffEntries b ys) → xs = ys
  | .nil, .nil, _, _, _ => rfl
  | .nil, .cons b2 c2 t2, _, hys, h => by
      unfold isCanonEntries at hys
      rcases bool_and_true.mp hys with ⟨hy1, _⟩
      rcases bool_and_true.mp hy1 with ⟨_, hyc2⟩
      have hAt := h b2
      unfold coeffEntries at hAt
      rw [cmpBox_refl b2] at hAt
      exact False.elim (intNonZero_eq_true.mp hyc2 hAt.symm)
  | .cons b1 c1 t1, .nil, hxs, _, h => by
      unfold isCanonEntries at hxs
      rcases bool_and_true.mp hxs with ⟨hx1, _⟩
      rcases bool_and_true.mp hx1 with ⟨_, hxc1⟩
      have hAt := h b1
      unfold coeffEntries at hAt
      rw [cmpBox_refl b1] at hAt
      exact False.elim (intNonZero_eq_true.mp hxc1 hAt)
  | .cons b1 c1 t1, .cons b2 c2 t2, hxs, hys, h => by
      unfold isCanonEntries at hxs hys
      rcases bool_and_true.mp hxs with ⟨hx1, hxt1⟩
      rcases bool_and_true.mp hx1 with ⟨hxb1, hxc1⟩
      rcases bool_and_true.mp hys with ⟨hy1, hyt2⟩
      rcases bool_and_true.mp hy1 with ⟨hyb2, hyc2⟩
      cases h12 : cmpBox b1 b2 with
      | lt =>
          have hAt := h b1
          have hYs0 : coeffEntries b1 (.cons b2 c2 t2) = 0 := by
            have hAb : isCanonEntriesAbove b1 (.cons b2 c2 t2) = true := by
              unfold isCanonEntriesAbove
              rw [cmpBox_beq_lt.mpr h12, hyb2, hyc2, hyt2]; rfl
            exact coeffEntries_eq_zero_of_above hAb (by rw [cmpBox_refl]; intro hc; cases hc)
          unfold coeffEntries at hAt
          rw [cmpBox_refl b1] at hAt
          change c1 = coeffEntries b1 (.cons b2 c2 t2) at hAt
          rw [hYs0] at hAt
          exact False.elim (intNonZero_eq_true.mp hxc1 hAt)
      | gt =>
          have h21 : cmpBox b2 b1 = .lt := cmpBox_lt_of_gt h12
          have hAt := h b2
          have hXs0 : coeffEntries b2 (.cons b1 c1 t1) = 0 := by
            have hAb : isCanonEntriesAbove b2 (.cons b1 c1 t1) = true := by
              unfold isCanonEntriesAbove
              rw [cmpBox_beq_lt.mpr h21, hxb1, hxc1, hxt1]; rfl
            exact coeffEntries_eq_zero_of_above hAb (by rw [cmpBox_refl]; intro hc; cases hc)
          unfold coeffEntries at hAt
          rw [cmpBox_refl b2] at hAt
          change coeffEntries b2 (.cons b1 c1 t1) = c2 at hAt
          rw [hXs0] at hAt
          exact False.elim (intNonZero_eq_true.mp hyc2 hAt.symm)
      | eq =>
          have hEqB := cmpBox_eq_imp b1 b2 h12
          subst hEqB
          have hAt := h b1
          unfold coeffEntries at hAt
          rw [cmpBox_refl b1] at hAt
          subst hAt
          have hTail : t1 = t2 := by
            apply rawEntries_ext_coeff t1 t2 (isCanonEntries_of_above hxt1)
              (isCanonEntries_of_above hyt2)
            intro b
            cases hbb : cmpBox b b1 with
            | eq =>
                have hEq := cmpBox_eq_imp b b1 hbb
                subst hEq
                have h1 := coeffEntries_eq_zero_of_above hxt1
                  (by rw [cmpBox_refl]; intro hc; cases hc)
                have h2 := coeffEntries_eq_zero_of_above hyt2
                  (by rw [cmpBox_refl]; intro hc; cases hc)
                rw [h1, h2]
            | lt =>
                have hB := h b
                unfold coeffEntries at hB
                rw [hbb] at hB
                exact hB
            | gt =>
                have hB := h b
                unfold coeffEntries at hB
                rw [hbb] at hB
                exact hB
          rw [hTail]

/-! ### Canonical `Box` structure and abelian group -/

set_option genInjectivity false in
/-- A canonical finite recursive signed box (hereditary signed multiset with box/anti-box
cancellation). Equality `=` is literal structural equality. -/
public structure Box where
  /-- Underlying canonical raw tree. -/
  raw : RawBox
  /-- Certificate that all nested entry lists are strictly ascending with nonzero counts. -/
  canon : isCanonBox raw = true

constructive_injectivity Box

namespace Box

/-- Structural extensionality for canonical boxes. -/
public theorem ext {A B : Box} (h : A.raw = B.raw) : A = B := by
  cases A; cases B; cases h; rfl

/-- Raw entry list of a canonical box. -/
@[expose] public def entries (A : Box) : RawEntries :=
  match A.raw with
  | .mk xs => xs

/-- The entry list of a canonical box is canonical. -/
public theorem entries_canon (A : Box) : isCanonEntries A.entries = true := by
  cases A with
  | mk r hc => cases r with | mk xs => exact hc

/-- Exact integer multiplicity of child box `b` inside `A`. -/
@[expose] public def coeff (A b : Box) : Int :=
  coeffEntries b.raw A.entries

private theorem coeffEntries_eq_zero_of_not_canon {b : RawBox} {xs : RawEntries}
    (hxs : isCanonEntries xs = true) (hNot : isCanonBox b = false) :
    coeffEntries b xs = 0 := by
  induction xs using rawEntries_rec_list with
  | hNil => rfl
  | hCons b1 c1 t1 ih =>
      unfold isCanonEntries at hxs
      rcases bool_and_true.mp hxs with ⟨h1, h3⟩
      rcases bool_and_true.mp h1 with ⟨hb1, _⟩
      unfold coeffEntries
      cases hcmp : cmpBox b b1 with
      | eq =>
          have hEq := cmpBox_eq_imp b b1 hcmp
          subst hEq
          rw [hb1] at hNot; cases hNot
      | lt => exact ih (isCanonEntries_of_above h3)
      | gt => exact ih (isCanonEntries_of_above h3)

/-- Coefficient extensionality: two boxes with identical multiplicities on all child boxes are
literally equal. -/
public theorem ext_coeff {A B : Box} (h : ∀ b : Box, A.coeff b = B.coeff b) : A = B := by
  apply ext
  cases A with
  | mk rA hA =>
      cases B with
      | mk rB hB =>
          cases rA with
          | mk xs =>
              cases rB with
              | mk ys =>
                  apply congrArg RawBox.mk
                  apply rawEntries_ext_coeff xs ys hA hB
                  intro b
                  cases hb : isCanonBox b with
                  | true => exact h ⟨b, hb⟩
                  | false =>
                      rw [coeffEntries_eq_zero_of_not_canon hA hb,
                        coeffEntries_eq_zero_of_not_canon hB hb]

/-- Decidable equality on canonical boxes. -/
@[expose] public def beq (A B : Box) : Bool :=
  cmpBox A.raw B.raw == .eq

/-- Boolean equality reflects literal box equality. -/
public theorem beq_eq_true {A B : Box} : beq A B = true ↔ A = B := by
  constructor
  · intro h
    unfold beq at h
    cases hcmp : cmpBox A.raw B.raw with
    | eq => exact ext (cmpBox_eq_imp A.raw B.raw hcmp)
    | lt => rw [hcmp] at h; cases h
    | gt => rw [hcmp] at h; cases h
  · intro h; subst h; unfold beq; rw [cmpBox_refl A.raw]; rfl

/-- Decidable equality instance for canonical boxes. -/
public instance instDecidableEq : DecidableEq Box := fun A B =>
  match h : beq A B with
  | true => isTrue (beq_eq_true.mp h)
  | false => isFalse (fun hEq => by have := beq_eq_true.mpr hEq; rw [h] at this; cases this)

/-- The empty box `[]` (additive zero). -/
@[expose] public def zero : Box :=
  ⟨.mk .nil, rfl⟩

/-- Singleton box `c • [b]` (returns `[]` when `c = 0`, anti-box when `c < 0`). -/
@[expose] public def singleton (b : Box) (c : Int) : Box :=
  if h : intNonZero c = true then
    ⟨.mk (.cons b.raw c .nil), by
      unfold isCanonBox isCanonEntries isCanonEntriesAbove
      rw [b.canon, h]; rfl⟩
  else zero

/-- Wrap a box inside a single outer box: `wrap b = [b]`. -/
@[expose] public def wrap (b : Box) : Box :=
  singleton b 1

/-- Signed box addition (multiset union with box/anti-box cancellation). -/
@[expose] public def add (A B : Box) : Box :=
  ⟨.mk (mergeEntries A.entries B.entries),
    isCanonEntries_mergeEntries A.entries B.entries (entries_canon A) (entries_canon B)⟩

/-- Anti-box negation (flips every top-level multiplicity sign). -/
@[expose] public def neg (A : Box) : Box :=
  ⟨.mk (negEntries A.entries), isCanonEntries_neg A.entries (entries_canon A)⟩

/-- Signed box subtraction `A - B := A + (-B)`. -/
@[expose] public def sub (A B : Box) : Box :=
  add A (neg B)

public instance instZero : Zero Box := ⟨zero⟩
public instance instAdd : Add Box := ⟨add⟩
public instance instNeg : Neg Box := ⟨neg⟩
public instance instSub : Sub Box := ⟨sub⟩

/-- Coefficient of the empty box is always `0`. -/
@[simp] public theorem coeff_zero (b : Box) : (0 : Box).coeff b = 0 := rfl

/-- Coefficient of a singleton box `c • [a]` at `b`. -/
public theorem coeff_singleton (a b : Box) (c : Int) :
    (singleton a c).coeff b = if b = a then c else 0 := by
  unfold singleton
  split
  · unfold coeff entries coeffEntries
    cases hcmp : cmpBox b.raw a.raw with
    | eq =>
        have hEq : b = a := ext (cmpBox_eq_imp b.raw a.raw hcmp)
        rw [ite_eq_left hEq]
    | lt =>
        have hNe : b ≠ a := fun hEq => by subst hEq; rw [cmpBox_refl] at hcmp; cases hcmp
        rw [ite_eq_right hNe]; rfl
    | gt =>
        have hNe : b ≠ a := fun hEq => by subst hEq; rw [cmpBox_refl] at hcmp; cases hcmp
        rw [ite_eq_right hNe]; rfl
  · rename_i hZ
    have hc : c = 0 := by
      cases hC : c with
      | ofNat n =>
          cases n with
          | zero => rfl
          | succ _ => exact False.elim (hZ (by rw [hC]; rfl))
      | negSucc _ => exact False.elim (hZ (by rw [hC]; rfl))
    rw [hc]
    change (0 : Box).coeff b = if b = a then 0 else 0
    rw [coeff_zero]
    split <;> rfl

/-- `singleton b 0 = 0`. -/
@[simp] public theorem singleton_zero (b : Box) : singleton b 0 = 0 := rfl

/-- `singleton b (c1 + c2) = singleton b c1 + singleton b c2`. -/
public theorem singleton_add (b : Box) (c1 c2 : Int) :
    singleton b (c1 + c2) = singleton b c1 + singleton b c2 := by
  apply ext_coeff; intro x
  change (singleton b (c1 + c2)).coeff x =
    coeffEntries x.raw (mergeEntries (singleton b c1).entries (singleton b c2).entries)
  rw [coeffEntries_mergeEntries x.raw _ _ (entries_canon _) (entries_canon _)]
  change (singleton b (c1 + c2)).coeff x = (singleton b c1).coeff x + (singleton b c2).coeff x
  rw [coeff_singleton, coeff_singleton, coeff_singleton]
  split <;> omega0

/-- `singleton b (-c) = -(singleton b c)`. -/
public theorem singleton_neg (b : Box) (c : Int) :
    singleton b (-c) = -(singleton b c) := by
  apply ext_coeff; intro x
  change (singleton b (-c)).coeff x = coeffEntries x.raw (negEntries (singleton b c).entries)
  rw [coeffEntries_neg]
  change (singleton b (-c)).coeff x = -((singleton b c).coeff x)
  rw [coeff_singleton, coeff_singleton]
  split <;> omega0

/-- Coefficient of a box sum is the sum of coefficients. -/
@[simp] public theorem coeff_add (A B b : Box) : (A + B).coeff b = A.coeff b + B.coeff b :=
  coeffEntries_mergeEntries b.raw A.entries B.entries (entries_canon A) (entries_canon B)

/-- Coefficient of an anti-box is the negated coefficient. -/
@[simp] public theorem coeff_neg (A b : Box) : (-A).coeff b = -(A.coeff b) :=
  coeffEntries_neg b.raw A.entries

/-- Coefficient of a box difference is the difference of coefficients. -/
@[simp] public theorem coeff_sub (A B b : Box) : (A - B).coeff b = A.coeff b - B.coeff b := by
  change (A + -B).coeff b = A.coeff b - B.coeff b
  rw [coeff_add, coeff_neg]; omega0

/-- Box addition is commutative. -/
public theorem add_comm (A B : Box) : A + B = B + A := by
  apply ext_coeff; intro b; rw [coeff_add, coeff_add]; omega0

/-- Box addition is associative. -/
public theorem add_assoc (A B C : Box) : A + B + C = A + (B + C) := by
  apply ext_coeff; intro b; simp only [coeff_add]; omega0

/-- Empty box is a left additive identity. -/
@[simp] public theorem zero_add (A : Box) : 0 + A = A := by
  apply ext_coeff; intro b; rw [coeff_add, coeff_zero]; omega0

/-- Empty box is a right additive identity. -/
@[simp] public theorem add_zero (A : Box) : A + 0 = A := by
  apply ext_coeff; intro b; rw [coeff_add, coeff_zero]; omega0

/-- Left box/anti-box cancellation. -/
@[simp] public theorem neg_add_cancel (A : Box) : -A + A = 0 := by
  apply ext_coeff; intro b; rw [coeff_add, coeff_neg, coeff_zero]; omega0

/-- Right box/anti-box cancellation. -/
@[simp] public theorem add_neg_cancel (A : Box) : A + -A = 0 := by
  apply ext_coeff; intro b; rw [coeff_add, coeff_neg, coeff_zero]; omega0

/-- Double anti-box negation is the identity. -/
@[simp] public theorem neg_neg (A : Box) : -(-A) = A := by
  apply ext_coeff; intro b; rw [coeff_neg, coeff_neg]; omega0

/-- Negation distributes over box addition. -/
public theorem neg_add (A B : Box) : -(A + B) = -A + -B := by
  apply ext_coeff; intro b; rw [coeff_neg, coeff_add, coeff_add, coeff_neg, coeff_neg]; omega0

/-- Subtraction equals addition of the anti-box. -/
public theorem sub_eq_add_neg (A B : Box) : A - B = A + -B := rfl

/-- Self-subtraction yields the empty box. -/
@[simp] public theorem sub_self (A : Box) : A - A = 0 := add_neg_cancel A

/-! ### Generic linear fold over canonical entries (`sumBox`) -/

/-- Fold a function `f : Box → Int → α` over all `(child, count)` entries of a raw canonical
entry list using `addA` and `zeroA`. -/
@[expose] public def foldEntries {α : Type*} (addA : α → α → α) (zeroA : α)
    (f : Box → Int → α) : (xs : RawEntries) → isCanonEntries xs = true → α
  | .nil, _ => zeroA
  | .cons b c t, h =>
      let hb : isCanonBox b = true := (bool_and_true.mp (bool_and_true.mp h).1).1
      let ht : isCanonEntries t = true := isCanonEntries_of_above (bool_and_true.mp h).2
      addA (f ⟨b, hb⟩ c) (foldEntries addA zeroA f t ht)

private theorem foldEntries_nil {α : Type*} (addA : α → α → α) (zeroA : α)
    (f : Box → Int → α) (h : isCanonEntries .nil = true) :
    foldEntries addA zeroA f .nil h = zeroA := rfl

private theorem foldEntries_cons {α : Type*} (addA : α → α → α) (zeroA : α)
    (f : Box → Int → α) (b : RawBox) (c : Int) (t : RawEntries)
    (h : isCanonEntries (.cons b c t) = true) :
    foldEntries addA zeroA f (.cons b c t) h =
      addA (f ⟨b, (bool_and_true.mp (bool_and_true.mp h).1).1⟩ c)
        (foldEntries addA zeroA f t (isCanonEntries_of_above (bool_and_true.mp h).2)) := rfl

/-- Sum `f b c` over all entries `(b, c)` of a canonical box `A`. -/
@[expose] public def sumBox {α : Type*} (addA : α → α → α) (zeroA : α)
    (f : Box → Int → α) (A : Box) : α :=
  foldEntries addA zeroA f A.entries (entries_canon A)

private theorem foldEntries_congr {α : Type*} (addA : α → α → α) (zeroA : α)
    (f g : Box → Int → α) (hfg : ∀ b c, f b c = g b c) :
    ∀ (xs : RawEntries) (hxs : isCanonEntries xs = true),
      foldEntries addA zeroA f xs hxs = foldEntries addA zeroA g xs hxs
  | .nil, _ => rfl
  | .cons b c t, h => by
      rw [foldEntries_cons, foldEntries_cons, hfg, foldEntries_congr addA zeroA f g hfg t]

/-- Pointwise congruence for `sumBox`. -/
public theorem sumBox_congr {α : Type*} (addA : α → α → α) (zeroA : α)
    (f g : Box → Int → α) (hfg : ∀ b c, f b c = g b c) (A : Box) :
    sumBox addA zeroA f A = sumBox addA zeroA g A :=
  foldEntries_congr addA zeroA f g hfg A.entries (entries_canon A)

/-- `sumBox` over the empty box returns `zeroA`. -/
@[simp] public theorem sumBox_zero {α : Type*} (addA : α → α → α) (zeroA : α)
    (f : Box → Int → α) : sumBox addA zeroA f 0 = zeroA := rfl

private theorem foldEntries_const_zero {α : Type*} (addA : α → α → α) (zeroA : α)
    (hZeroL : ∀ x, addA zeroA x = x) :
    ∀ (xs : RawEntries) (hxs : isCanonEntries xs = true),
      foldEntries addA zeroA (fun _ _ => zeroA) xs hxs = zeroA
  | .nil, _ => rfl
  | .cons b c t, h => by
      rw [foldEntries_cons, foldEntries_const_zero addA zeroA hZeroL t, hZeroL]

/-- `sumBox` of the constant zero function is `zeroA`. -/
public theorem sumBox_const_zero {α : Type*} (addA : α → α → α) (zeroA : α)
    (hZeroL : ∀ x, addA zeroA x = x) (A : Box) :
    sumBox addA zeroA (fun _ _ => zeroA) A = zeroA :=
  foldEntries_const_zero addA zeroA hZeroL A.entries (entries_canon A)

/-- `sumBox` over a singleton box evaluates `f` once (assuming `f b 0 = zeroA`). -/
public theorem sumBox_singleton {α : Type*} (addA : α → α → α) (zeroA : α)
    (hAddZero : ∀ x, addA x zeroA = x)
    (f : Box → Int → α) (hZero : ∀ b, f b 0 = zeroA) (b : Box) (c : Int) :
    sumBox addA zeroA f (singleton b c) = f b c := by
  unfold sumBox singleton
  split
  · change addA (f ⟨b.raw, b.canon⟩ c) zeroA = f b c
    rw [hAddZero]
  · rename_i hZ
    have hc : c = 0 := by
      cases hC : c with
      | ofNat n =>
          cases n with
          | zero => rfl
          | succ _ => exact False.elim (hZ (by rw [hC]; rfl))
      | negSucc _ => exact False.elim (hZ (by rw [hC]; rfl))
    change zeroA = f b c
    rw [hc, hZero]

private theorem foldEntries_insertEntry {α : Type*} (addA : α → α → α) (zeroA : α)
    (hAssoc : ∀ x y z, addA (addA x y) z = addA x (addA y z))
    (hComm : ∀ x y, addA x y = addA y x)
    (hZeroL : ∀ x, addA zeroA x = x)
    (hZeroR : ∀ x, addA x zeroA = x)
    (f : Box → Int → α)
    (hFZero : ∀ b, f b 0 = zeroA)
    (hFAdd : ∀ b c1 c2, f b (c1 + c2) = addA (f b c1) (f b c2))
    (b : RawBox) (c : Int) (hb : isCanonBox b = true) :
    ∀ (ys : RawEntries) (hys : isCanonEntries ys = true),
      foldEntries addA zeroA f (insertEntry b c ys)
        (isCanonEntries_insertEntry b c hb ys hys) =
      addA (f ⟨b, hb⟩ c) (foldEntries addA zeroA f ys hys)
  | .nil, _ => by
      cases hNZ : intNonZero c with
      | true =>
          have hEqI : insertEntry b c .nil = .cons b c .nil := by
            unfold insertEntry; rw [hNZ, ite_bool_true]
          have hCast : ∀ (zs : RawEntries) (hz : isCanonEntries zs = true)
              (hEq : zs = .cons b c .nil),
              foldEntries addA zeroA f zs hz = addA (f ⟨b, hb⟩ c) zeroA := by
            intro zs hz hEq; subst hEq; rfl
          exact hCast _ _ hEqI
      | false =>
          have hEqI : insertEntry b c .nil = .nil := by
            unfold insertEntry; rw [hNZ, ite_bool_false]
          have hCast : ∀ (zs : RawEntries) (hz : isCanonEntries zs = true)
              (hEq : zs = .nil),
              foldEntries addA zeroA f zs hz = zeroA := by
            intro zs hz hEq; subst hEq; rfl
          rw [hCast _ _ hEqI, int_eq_zero_of_intNonZero_false hNZ, hFZero, foldEntries_nil]
          exact (hZeroL zeroA).symm
  | .cons b2 c2 t2, hys => by
      have hys' := hys
      unfold isCanonEntries at hys'
      rcases bool_and_true.mp hys' with ⟨hy1, hyt2⟩
      rcases bool_and_true.mp hy1 with ⟨hyb2, _⟩
      cases h12 : cmpBox b b2 with
      | lt =>
          cases hNZ : intNonZero c with
          | true =>
              have hEqI : insertEntry b c (.cons b2 c2 t2) = .cons b c (.cons b2 c2 t2) := by
                unfold insertEntry; rw [h12]; dsimp only; rw [hNZ, ite_bool_true]
              have hCast : ∀ (zs : RawEntries) (hz : isCanonEntries zs = true)
                  (hEq : zs = .cons b c (.cons b2 c2 t2)),
                  foldEntries addA zeroA f zs hz =
                    addA (f ⟨b, hb⟩ c) (foldEntries addA zeroA f (.cons b2 c2 t2) hys) := by
                intro zs hz hEq; subst hEq; rfl
              exact hCast _ _ hEqI
          | false =>
              have hEqI : insertEntry b c (.cons b2 c2 t2) = .cons b2 c2 t2 := by
                unfold insertEntry; rw [h12]; dsimp only; rw [hNZ, ite_bool_false]
              have hCast : ∀ (zs : RawEntries) (hz : isCanonEntries zs = true)
                  (hEq : zs = .cons b2 c2 t2),
                  foldEntries addA zeroA f zs hz = foldEntries addA zeroA f (.cons b2 c2 t2) hys := by
                intro zs hz hEq; subst hEq; rfl
              rw [hCast _ _ hEqI, int_eq_zero_of_intNonZero_false hNZ, hFZero, hZeroL]
      | gt =>
          have hEqI : insertEntry b c (.cons b2 c2 t2) = .cons b2 c2 (insertEntry b c t2) := by
            change (match cmpBox b b2 with
              | .lt => if intNonZero c then RawEntries.cons b c (.cons b2 c2 t2)
                       else RawEntries.cons b2 c2 t2
              | .gt => RawEntries.cons b2 c2 (insertEntry b c t2)
              | .eq =>
                  let c' := c + c2
                  if intNonZero c' then RawEntries.cons b2 c' t2 else t2) = _
            rw [h12]
          have hCast : ∀ (zs : RawEntries) (hz : isCanonEntries zs = true)
              (hEq : zs = .cons b2 c2 (insertEntry b c t2)),
              foldEntries addA zeroA f zs hz =
                addA (f ⟨b2, hyb2⟩ c2)
                  (foldEntries addA zeroA f (insertEntry b c t2)
                    (isCanonEntries_insertEntry b c hb t2 (isCanonEntries_of_above hyt2))) := by
            intro zs hz hEq; subst hEq; rfl
          rw [hCast _ _ hEqI,
            foldEntries_insertEntry addA zeroA hAssoc hComm hZeroL hZeroR f hFZero hFAdd
              b c hb t2 (isCanonEntries_of_above hyt2),
            foldEntries_cons addA zeroA f b2 c2 t2 hys,
            ← hAssoc, hComm (f ⟨b2, hyb2⟩ c2), hAssoc]
      | eq =>
          have hEqB := cmpBox_eq_imp b b2 h12
          subst hEqB
          cases hNZ : intNonZero (c + c2) with
          | true =>
              have hEqI : insertEntry b c (.cons b c2 t2) = .cons b (c + c2) t2 := by
                unfold insertEntry; rw [h12]; dsimp only; rw [hNZ, ite_bool_true]
              have hCast : ∀ (zs : RawEntries) (hz : isCanonEntries zs = true)
                  (hEq : zs = .cons b (c + c2) t2),
                  foldEntries addA zeroA f zs hz =
                    addA (f ⟨b, hb⟩ (c + c2))
                      (foldEntries addA zeroA f t2 (isCanonEntries_of_above hyt2)) := by
                intro zs hz hEq; subst hEq; rfl
              rw [hCast _ _ hEqI, hFAdd, foldEntries_cons addA zeroA f b c2 t2 hys, hAssoc]
          | false =>
              have hEqI : insertEntry b c (.cons b c2 t2) = t2 := by
                unfold insertEntry; rw [h12]; dsimp only; rw [hNZ, ite_bool_false]
              have hCast : ∀ (zs : RawEntries) (hz : isCanonEntries zs = true)
                  (hEq : zs = t2),
                  foldEntries addA zeroA f zs hz =
                    foldEntries addA zeroA f t2 (isCanonEntries_of_above hyt2) := by
                intro zs hz hEq; subst hEq; rfl
              rw [hCast _ _ hEqI, foldEntries_cons addA zeroA f b c2 t2 hys, ← hAssoc,
                ← hFAdd, int_eq_zero_of_intNonZero_false hNZ, hFZero, hZeroL]

private theorem foldEntries_mergeEntries {α : Type*} (addA : α → α → α) (zeroA : α)
    (hAssoc : ∀ x y z, addA (addA x y) z = addA x (addA y z))
    (hComm : ∀ x y, addA x y = addA y x)
    (hZeroL : ∀ x, addA zeroA x = x)
    (hZeroR : ∀ x, addA x zeroA = x)
    (f : Box → Int → α)
    (hFZero : ∀ b, f b 0 = zeroA)
    (hFAdd : ∀ b c1 c2, f b (c1 + c2) = addA (f b c1) (f b c2)) :
    ∀ (xs ys : RawEntries) (hxs : isCanonEntries xs = true) (hys : isCanonEntries ys = true),
      foldEntries addA zeroA f (mergeEntries xs ys)
        (isCanonEntries_mergeEntries xs ys hxs hys) =
      addA (foldEntries addA zeroA f xs hxs) (foldEntries addA zeroA f ys hys)
  | .nil, ys, _, hys => (hZeroL _).symm
  | .cons b c t, ys, hxs, hys => by
      have hxs' := hxs
      unfold isCanonEntries at hxs'
      rcases bool_and_true.mp hxs' with ⟨hx1, hxt⟩
      rcases bool_and_true.mp hx1 with ⟨hxb, _⟩
      change foldEntries addA zeroA f (insertEntry b c (mergeEntries t ys))
        (isCanonEntries_insertEntry b c hxb (mergeEntries t ys)
          (isCanonEntries_mergeEntries t ys (isCanonEntries_of_above hxt) hys)) = _
      rw [foldEntries_insertEntry addA zeroA hAssoc hComm hZeroL hZeroR f hFZero hFAdd
        b c hxb (mergeEntries t ys)
        (isCanonEntries_mergeEntries t ys (isCanonEntries_of_above hxt) hys),
        foldEntries_mergeEntries addA zeroA hAssoc hComm hZeroL hZeroR f hFZero hFAdd
          t ys (isCanonEntries_of_above hxt) hys,
        foldEntries_cons addA zeroA f b c t hxs, hAssoc]

/-- Additivity of `sumBox` over box addition `A + B`. -/
public theorem sumBox_add {α : Type*} (addA : α → α → α) (zeroA : α)
    (hAssoc : ∀ x y z, addA (addA x y) z = addA x (addA y z))
    (hComm : ∀ x y, addA x y = addA y x)
    (hZeroL : ∀ x, addA zeroA x = x)
    (hZeroR : ∀ x, addA x zeroA = x)
    (f : Box → Int → α)
    (hFZero : ∀ b, f b 0 = zeroA)
    (hFAdd : ∀ b c1 c2, f b (c1 + c2) = addA (f b c1) (f b c2))
    (A B : Box) :
    sumBox addA zeroA f (A + B) = addA (sumBox addA zeroA f A) (sumBox addA zeroA f B) :=
  foldEntries_mergeEntries addA zeroA hAssoc hComm hZeroL hZeroR f hFZero hFAdd
    A.entries B.entries (entries_canon A) (entries_canon B)

private theorem map_foldEntries {α β : Type*}
    (addA : α → α → α) (zeroA : α) (addB : β → β → β) (zeroB : β)
    (φ : α → β) (hZero : φ zeroA = zeroB)
    (hAdd : ∀ x y, φ (addA x y) = addB (φ x) (φ y))
    (f : Box → Int → α) :
    ∀ (xs : RawEntries) (hxs : isCanonEntries xs = true),
      φ (foldEntries addA zeroA f xs hxs) =
        foldEntries addB zeroB (fun b c => φ (f b c)) xs hxs
  | .nil, _ => hZero
  | .cons b c t, h => by
      rw [foldEntries_cons, foldEntries_cons, hAdd,
        map_foldEntries addA zeroA addB zeroB φ hZero hAdd f t]

/-- `sumBox` of an additive map applied to a `sumBox` commutes inside. -/
public theorem map_sumBox {α β : Type*}
    (addA : α → α → α) (zeroA : α) (addB : β → β → β) (zeroB : β)
    (φ : α → β) (hZero : φ zeroA = zeroB)
    (hAdd : ∀ x y, φ (addA x y) = addB (φ x) (φ y))
    (f : Box → Int → α) (A : Box) :
    φ (sumBox addA zeroA f A) = sumBox addB zeroB (fun b c => φ (f b c)) A :=
  map_foldEntries addA zeroA addB zeroB φ hZero hAdd f A.entries (entries_canon A)

private theorem foldEntries_add_fn {α : Type*} (addA : α → α → α) (zeroA : α)
    (hAssoc : ∀ x y z, addA (addA x y) z = addA x (addA y z))
    (hComm : ∀ x y, addA x y = addA y x)
    (hZeroL : ∀ x, addA zeroA x = x)
    (g1 g2 : Box → Int → α) :
    ∀ (xs : RawEntries) (hxs : isCanonEntries xs = true),
      addA (foldEntries addA zeroA g1 xs hxs) (foldEntries addA zeroA g2 xs hxs) =
        foldEntries addA zeroA (fun b cb => addA (g1 b cb) (g2 b cb)) xs hxs
  | .nil, _ => hZeroL zeroA
  | .cons b cb t, h => by
      rw [foldEntries_cons, foldEntries_cons, foldEntries_cons,
        ← foldEntries_add_fn addA zeroA hAssoc hComm hZeroL g1 g2 t]
      rw [hAssoc, ← hAssoc (foldEntries _ _ g1 _ _), hComm (foldEntries _ _ g1 _ _),
        hAssoc, ← hAssoc]

private theorem foldEntries_comm {α : Type*} (addA : α → α → α) (zeroA : α)
    (hAssoc : ∀ x y z, addA (addA x y) z = addA x (addA y z))
    (hComm : ∀ x y, addA x y = addA y x)
    (hZeroL : ∀ x, addA zeroA x = x)
    (f : Box → Int → Box → Int → α) (B : Box) :
    ∀ (xs : RawEntries) (hxs : isCanonEntries xs = true),
      foldEntries addA zeroA (fun a ca => sumBox addA zeroA (fun b cb => f a ca b cb) B) xs hxs =
        sumBox addA zeroA (fun b cb => foldEntries addA zeroA (fun a ca => f a ca b cb) xs hxs) B
  | .nil, _ => (sumBox_const_zero addA zeroA hZeroL B).symm
  | .cons a ca ta, h => by
      rw [foldEntries_cons, foldEntries_comm addA zeroA hAssoc hComm hZeroL f B ta]
      exact foldEntries_add_fn addA zeroA hAssoc hComm hZeroL _ _ B.entries (entries_canon B)

/-- Fubini swap for nested `sumBox`. -/
public theorem sumBox_comm {α : Type*} (addA : α → α → α) (zeroA : α)
    (hAssoc : ∀ x y z, addA (addA x y) z = addA x (addA y z))
    (hComm : ∀ x y, addA x y = addA y x)
    (hZeroL : ∀ x, addA zeroA x = x)
    (f : Box → Int → Box → Int → α) (A B : Box) :
    sumBox addA zeroA (fun a ca => sumBox addA zeroA (fun b cb => f a ca b cb) B) A =
      sumBox addA zeroA (fun b cb => sumBox addA zeroA (fun a ca => f a ca b cb) A) B :=
  foldEntries_comm addA zeroA hAssoc hComm hZeroL f B A.entries (entries_canon A)

/-- `sumBox` distributes over an inner `sumBox` returning `Box`. -/
public theorem sumBox_sumBox {α : Type*} (addA : α → α → α) (zeroA : α)
    (hAssoc : ∀ x y z, addA (addA x y) z = addA x (addA y z))
    (hComm : ∀ x y, addA x y = addA y x)
    (hZeroL : ∀ x, addA zeroA x = x)
    (hZeroR : ∀ x, addA x zeroA = x)
    (f : Box → Int → α)
    (hFZero : ∀ b, f b 0 = zeroA)
    (hFAdd : ∀ b c1 c2, f b (c1 + c2) = addA (f b c1) (f b c2))
    (g : Box → Int → Box) (A : Box) :
    sumBox addA zeroA f (sumBox Box.add Box.zero g A) =
      sumBox addA zeroA (fun a ca => sumBox addA zeroA f (g a ca)) A :=
  map_sumBox Box.add Box.zero addA zeroA (sumBox addA zeroA f) rfl
    (fun X Y => sumBox_add addA zeroA hAssoc hComm hZeroL hZeroR f hFZero hFAdd X Y) g A

private theorem foldEntries_singleton_id :
    ∀ (xs : RawEntries) (hxs : isCanonEntries xs = true),
      foldEntries Box.add Box.zero singleton xs hxs = ⟨.mk xs, hxs⟩
  | .nil, _ => rfl
  | .cons b c t, hc => by
      rw [foldEntries_cons, foldEntries_singleton_id t]
      apply ext_coeff; intro x
      change (singleton ⟨b, _⟩ c + ⟨.mk t, _⟩).coeff x = coeffEntries x.raw (.cons b c t)
      rw [coeff_add, coeff_singleton]
      unfold coeffEntries
      cases hcmp : cmpBox x.raw b with
      | eq =>
          have hEq : x = ⟨b, (bool_and_true.mp (bool_and_true.mp hc).1).1⟩ :=
            ext (cmpBox_eq_imp x.raw b hcmp)
          rw [ite_eq_left hEq]
          have ht0 := coeffEntries_eq_zero_of_above (bool_and_true.mp hc).2
            (by rw [hcmp]; intro hcontra; cases hcontra)
          change c + coeffEntries x.raw t = c
          rw [ht0]; omega0
      | lt =>
          have hNe : x ≠ ⟨b, (bool_and_true.mp (bool_and_true.mp hc).1).1⟩ := fun hEq => by
            have : x.raw = b := congrArg Box.raw hEq
            rw [this, cmpBox_refl] at hcmp; cases hcmp
          rw [ite_eq_right hNe]
          change 0 + coeffEntries x.raw t = coeffEntries x.raw t; omega0
      | gt =>
          have hNe : x ≠ ⟨b, (bool_and_true.mp (bool_and_true.mp hc).1).1⟩ := fun hEq => by
            have : x.raw = b := congrArg Box.raw hEq
            rw [this, cmpBox_refl] at hcmp; cases hcmp
          rw [ite_eq_right hNe]
          change 0 + coeffEntries x.raw t = coeffEntries x.raw t; omega0

/-- `sumBox` over `A` of `singleton b c` reconstructs `A`. -/
public theorem sumBox_singleton_id (A : Box) :
    sumBox Box.add Box.zero singleton A = A := by
  unfold sumBox
  rw [foldEntries_singleton_id A.entries (entries_canon A)]
  cases A with
  | mk r h => cases r with | mk xs => rfl

/-! ### Generic bilinear lift `liftOp` — Wildberger's entire operation ladder -/

/-- Lift any binary box operation `op : Box → Box → Box` one level up via
`[a] ⋆ [b] = [op a b]`, extended bilinearly over signed boxes. -/
@[expose] public def liftOp (op : Box → Box → Box) (A B : Box) : Box :=
  sumBox Box.add Box.zero
    (fun a ca => sumBox Box.add Box.zero (fun b cb => singleton (op a b) (ca * cb)) B) A

/-- `liftOp op 0 B = 0`. -/
@[simp] public theorem liftOp_zero_left (op : Box → Box → Box) (B : Box) :
    liftOp op 0 B = 0 := rfl

/-- `liftOp op A 0 = 0`. -/
@[simp] public theorem liftOp_zero_right (op : Box → Box → Box) (A : Box) :
    liftOp op A 0 = 0 := by
  unfold liftOp
  rw [sumBox_comm Box.add Box.zero add_assoc add_comm zero_add]
  rfl

private theorem sumBox_liftOp_zero_left (op : Box → Box → Box) (a : Box) (B : Box) :
    sumBox Box.add Box.zero (fun b cb => singleton (op a b) (0 * cb)) B = 0 := by
  rw [sumBox_congr Box.add Box.zero _ (fun _ _ => 0)
    (fun b cb => by rw [Arithmetic.zero_mul]; rfl)]
  exact sumBox_const_zero Box.add Box.zero zero_add B

private theorem sumBox_liftOp_zero_right (op : Box → Box → Box) (b : Box) (A : Box) :
    sumBox Box.add Box.zero (fun a ca => singleton (op a b) (ca * 0)) A = 0 := by
  rw [sumBox_congr Box.add Box.zero _ (fun _ _ => 0) (fun a ca => by rw [Int.mul_zero]; rfl)]
  exact sumBox_const_zero Box.add Box.zero zero_add A

/-- `liftOp op` on two singletons applies `op` to the inner boxes and multiplies counts. -/
public theorem liftOp_singleton (op : Box → Box → Box) (a b : Box) (ca cb : Int) :
    liftOp op (singleton a ca) (singleton b cb) = singleton (op a b) (ca * cb) := by
  unfold liftOp
  rw [sumBox_singleton Box.add Box.zero add_zero
    (fun a' ca' => sumBox Box.add Box.zero (fun b' cb' => singleton (op a' b') (ca' * cb'))
      (singleton b cb))
    (fun a' => sumBox_liftOp_zero_left op a' (singleton b cb))]
  exact sumBox_singleton Box.add Box.zero add_zero
    (fun b' cb' => singleton (op a b') (ca * cb'))
    (fun b' => by rw [Int.mul_zero]; rfl) b cb

/-- Left distributivity of `liftOp op` over box addition. -/
public theorem liftOp_add_left (op : Box → Box → Box) (A1 A2 B : Box) :
    liftOp op (A1 + A2) B = liftOp op A1 B + liftOp op A2 B := by
  unfold liftOp
  apply sumBox_add Box.add Box.zero add_assoc add_comm zero_add add_zero
  · intro a; exact sumBox_liftOp_zero_left op a B
  · intro a c1 c2
    have hDistFn : ∀ b cb, singleton (op a b) ((c1 + c2) * cb) =
        Box.add (singleton (op a b) (c1 * cb)) (singleton (op a b) (c2 * cb)) := by
      intro b cb
      have hD : (c1 + c2) * cb = c1 * cb + c2 * cb := by ring1
      rw [hD, singleton_add]; rfl
    rw [sumBox_congr Box.add Box.zero _ _ hDistFn]
    exact (foldEntries_add_fn Box.add Box.zero add_assoc add_comm zero_add
      (fun b cb => singleton (op a b) (c1 * cb))
      (fun b cb => singleton (op a b) (c2 * cb)) B.entries (entries_canon B)).symm

/-- Right distributivity of `liftOp op` over box addition. -/
public theorem liftOp_add_right (op : Box → Box → Box) (A B1 B2 : Box) :
    liftOp op A (B1 + B2) = liftOp op A B1 + liftOp op A B2 := by
  unfold liftOp
  rw [sumBox_comm Box.add Box.zero add_assoc add_comm zero_add _ A (B1 + B2),
    sumBox_comm Box.add Box.zero add_assoc add_comm zero_add _ A B1,
    sumBox_comm Box.add Box.zero add_assoc add_comm zero_add _ A B2]
  apply sumBox_add Box.add Box.zero add_assoc add_comm zero_add add_zero
  · intro b; exact sumBox_liftOp_zero_right op b A
  · intro b c1 c2
    have hDistFn : ∀ a ca, singleton (op a b) (ca * (c1 + c2)) =
        Box.add (singleton (op a b) (ca * c1)) (singleton (op a b) (ca * c2)) := by
      intro a ca
      have hD : ca * (c1 + c2) = ca * c1 + ca * c2 := by ring1
      rw [hD, singleton_add]; rfl
    rw [sumBox_congr Box.add Box.zero _ _ hDistFn]
    exact (foldEntries_add_fn Box.add Box.zero add_assoc add_comm zero_add
      (fun a ca => singleton (op a b) (ca * c1))
      (fun a ca => singleton (op a b) (ca * c2)) A.entries (entries_canon A)).symm

/-- Left negation law for `liftOp op`. -/
public theorem liftOp_neg_left (op : Box → Box → Box) (A B : Box) :
    liftOp op (-A) B = -(liftOp op A B) := by
  have h := liftOp_add_left op (-A) A B
  rw [neg_add_cancel, liftOp_zero_left] at h
  calc
    liftOp op (-A) B = liftOp op (-A) B + (liftOp op A B + -(liftOp op A B)) := by
      rw [add_neg_cancel, add_zero]
    _ = (liftOp op (-A) B + liftOp op A B) + -(liftOp op A B) := (add_assoc _ _ _).symm
    _ = -(liftOp op A B) := by rw [← h, zero_add]

/-- Right negation law for `liftOp op`. -/
public theorem liftOp_neg_right (op : Box → Box → Box) (A B : Box) :
    liftOp op A (-B) = -(liftOp op A B) := by
  have h := liftOp_add_right op A (-B) B
  rw [neg_add_cancel, liftOp_zero_right] at h
  calc
    liftOp op A (-B) = liftOp op A (-B) + (liftOp op A B + -(liftOp op A B)) := by
      rw [add_neg_cancel, add_zero]
    _ = (liftOp op A (-B) + liftOp op A B) + -(liftOp op A B) := (add_assoc _ _ _).symm
    _ = -(liftOp op A B) := by rw [← h, zero_add]

/-- Left subtraction distributivity for `liftOp op`. -/
public theorem liftOp_sub_left (op : Box → Box → Box) (A1 A2 B : Box) :
    liftOp op (A1 - A2) B = liftOp op A1 B - liftOp op A2 B := by
  rw [sub_eq_add_neg, liftOp_add_left, liftOp_neg_left]; rfl

/-- Right subtraction distributivity for `liftOp op`. -/
public theorem liftOp_sub_right (op : Box → Box → Box) (A B1 B2 : Box) :
    liftOp op A (B1 - B2) = liftOp op A B1 - liftOp op A B2 := by
  rw [sub_eq_add_neg, liftOp_add_right, liftOp_neg_right]; rfl

/-- `liftOp op` inherits commutativity from `op`. -/
public theorem liftOp_comm (op : Box → Box → Box) (hComm : ∀ a b, op a b = op b a)
    (A B : Box) : liftOp op A B = liftOp op B A := by
  unfold liftOp
  rw [sumBox_comm Box.add Box.zero add_assoc add_comm zero_add]
  apply sumBox_congr; intro b cb
  apply sumBox_congr; intro a ca
  rw [hComm a b, Arithmetic.mul_comm ca cb]

/-- `liftOp op` inherits associativity from `op`. -/
public theorem liftOp_assoc (op : Box → Box → Box)
    (hAssoc : ∀ a b c, op (op a b) c = op a (op b c))
    (A B C : Box) : liftOp op (liftOp op A B) C = liftOp op A (liftOp op B C) := by
  have hEvalSingle : ∀ (x : Box) (k : Int), liftOp op (singleton x k) C =
      sumBox Box.add Box.zero (fun c cc => singleton (op x c) (k * cc)) C := fun x k => by
    unfold liftOp
    exact sumBox_singleton Box.add Box.zero add_zero
      (fun a ca => sumBox Box.add Box.zero (fun c cc => singleton (op a c) (ca * cc)) C)
      (fun a => sumBox_liftOp_zero_left op a C) x k
  have hAddC : ∀ (x : Box) (c1 c2 : Int),
      sumBox Box.add Box.zero (fun c cc => singleton (op x c) ((c1 + c2) * cc)) C =
        Box.add (sumBox Box.add Box.zero (fun c cc => singleton (op x c) (c1 * cc)) C)
          (sumBox Box.add Box.zero (fun c cc => singleton (op x c) (c2 * cc)) C) := by
    intro x c1 c2
    have h := liftOp_add_left op (singleton x c1) (singleton x c2) C
    rw [← singleton_add] at h
    rw [← hEvalSingle, ← hEvalSingle, ← hEvalSingle]; exact h
  have hLeft : ∀ X : Box, liftOp op X C =
      sumBox Box.add Box.zero (fun x cx =>
        sumBox Box.add Box.zero (fun c cc => singleton (op x c) (cx * cc)) C) X := fun _ => rfl
  rw [hLeft (liftOp op A B)]
  unfold liftOp
  rw [sumBox_sumBox Box.add Box.zero add_assoc add_comm zero_add add_zero
    (fun x cx => sumBox Box.add Box.zero (fun c cc => singleton (op x c) (cx * cc)) C)
    (fun x => sumBox_liftOp_zero_left op x C) hAddC]
  apply sumBox_congr; intro a ca
  rw [sumBox_sumBox Box.add Box.zero add_assoc add_comm zero_add add_zero
    (fun x cx => sumBox Box.add Box.zero (fun c cc => singleton (op x c) (cx * cc)) C)
    (fun x => sumBox_liftOp_zero_left op x C) hAddC]
  rw [sumBox_sumBox Box.add Box.zero add_assoc add_comm zero_add add_zero
    (fun y cy => singleton (op a y) (ca * cy))
    (fun y => by rw [Int.mul_zero]; rfl)
    (fun y c1 c2 => by
      have hD : ca * (c1 + c2) = ca * c1 + ca * c2 := by ring1
      rw [hD, singleton_add]; rfl)]
  apply sumBox_congr; intro b cb
  rw [sumBox_singleton Box.add Box.zero add_zero
    (fun x cx => sumBox Box.add Box.zero (fun c cc => singleton (op x c) (cx * cc)) C)
    (fun x => sumBox_liftOp_zero_left op x C)]
  rw [sumBox_sumBox Box.add Box.zero add_assoc add_comm zero_add add_zero
    (fun y cy => singleton (op a y) (ca * cy))
    (fun y => by rw [Int.mul_zero]; rfl)
    (fun y c1 c2 => by
      have hD : ca * (c1 + c2) = ca * c1 + ca * c2 := by ring1
      rw [hD, singleton_add]; rfl)]
  apply sumBox_congr; intro c cc
  rw [sumBox_singleton Box.add Box.zero add_zero (fun y cy => singleton (op a y) (ca * cy))
    (fun y => by rw [Int.mul_zero]; rfl)]
  rw [hAssoc a b c, Arithmetic.mul_assoc ca cb cc]

/-- `wrap e = [e]` is a left unit for `liftOp op` when `e` is a left unit for `op`. -/
public theorem liftOp_unit_left (op : Box → Box → Box) (e : Box)
    (hUnitL : ∀ a, op e a = a) (A : Box) : liftOp op (wrap e) A = A := by
  unfold liftOp wrap
  rw [sumBox_singleton Box.add Box.zero add_zero
    (fun a ca => sumBox Box.add Box.zero (fun b cb => singleton (op a b) (ca * cb)) A)
    (fun a => sumBox_liftOp_zero_left op a A)]
  rw [sumBox_congr Box.add Box.zero _ singleton (fun b cb => by rw [hUnitL b, Int.one_mul])]
  exact sumBox_singleton_id A

/-- `wrap e = [e]` is a right unit for `liftOp op` when `e` is a right unit for `op`. -/
public theorem liftOp_unit_right (op : Box → Box → Box) (e : Box)
    (hUnitR : ∀ a, op a e = a) (A : Box) : liftOp op A (wrap e) = A := by
  unfold liftOp wrap
  rw [sumBox_congr Box.add Box.zero _ singleton (fun a ca => by
    rw [sumBox_singleton Box.add Box.zero add_zero (fun b cb => singleton (op a b) (ca * cb))
      (fun b => by rw [Int.mul_zero]; rfl), hUnitR a, Arithmetic.mul_one])]
  exact sumBox_singleton_id A

/-! ### Universal evaluation homomorphism `evalBox` -/

/-- Evaluate a canonical box in any commutative ring `R` along a map `φ : Box → R`:
`evalBox φ (∑ c_i [b_i]) = ∑ c_i · φ(b_i)`. -/
@[expose] public def evalBox {R : Type*} [CommRing R] (φ : Box → R) (A : Box) : R :=
  sumBox (· + ·) (0 : R) (fun b c => (c : R) * φ b) A

/-- `evalBox φ 0 = 0`. -/
@[simp] public theorem evalBox_zero {R : Type*} [CommRing R] (φ : Box → R) :
    evalBox φ 0 = 0 := rfl

/-- `evalBox φ (singleton b c) = c * φ b`. -/
@[simp] public theorem evalBox_singleton {R : Type*} [CommRing R] (φ : Box → R) (b : Box) (c : Int) :
    evalBox φ (singleton b c) = (c : R) * φ b :=
  sumBox_singleton (· + ·) (0 : R) _root_.add_zero (fun b' c' => (c' : R) * φ b')
    (fun b' => by rw [IntCast.cast_zero, zero_mul]) b c

/-- `evalBox φ (wrap b) = φ b`. -/
@[simp] public theorem evalBox_wrap {R : Type*} [CommRing R] (φ : Box → R) (b : Box) :
    evalBox φ (wrap b) = φ b := by
  unfold wrap; rw [evalBox_singleton, Int.cast_one, one_mul]

/-- `evalBox φ` preserves box addition. -/
public theorem evalBox_add {R : Type*} [CommRing R] (φ : Box → R) (A B : Box) :
    evalBox φ (A + B) = evalBox φ A + evalBox φ B :=
  sumBox_add (· + ·) (0 : R) _root_.add_assoc _root_.add_comm _root_.zero_add _root_.add_zero
    (fun b c => (c : R) * φ b)
    (fun b => by rw [IntCast.cast_zero, zero_mul])
    (fun b c1 c2 => by rw [IntCast.add, add_mul]) A B

/-- `evalBox φ` preserves anti-box negation. -/
public theorem evalBox_neg {R : Type*} [CommRing R] (φ : Box → R) (A : Box) :
    evalBox φ (-A) = -(evalBox φ A) := by
  have h := evalBox_add φ (-A) A
  rw [neg_add_cancel, evalBox_zero] at h
  calc
    evalBox φ (-A) = evalBox φ (-A) + (evalBox φ A + -(evalBox φ A)) := by
      rw [_root_.add_neg_cancel, _root_.add_zero]
    _ = (evalBox φ (-A) + evalBox φ A) + -(evalBox φ A) := (_root_.add_assoc _ _ _).symm
    _ = -(evalBox φ A) := by rw [← h, _root_.zero_add]

/-- `evalBox φ` preserves box subtraction. -/
public theorem evalBox_sub {R : Type*} [CommRing R] (φ : Box → R) (A B : Box) :
    evalBox φ (A - B) = evalBox φ A - evalBox φ B := by
  rw [sub_eq_add_neg, evalBox_add, evalBox_neg, _root_.sub_eq_add_neg]

/-- `evalBox φ` is a multiplicative homomorphism for `liftOp op` whenever `φ` respects `op`. -/
public theorem evalBox_liftOp {R : Type*} [CommRing R] (op : Box → Box → Box)
    (φ : Box → R) (hMul : ∀ a b, φ (op a b) = φ a * φ b) (A B : Box) :
    evalBox φ (liftOp op A B) = evalBox φ A * evalBox φ B := by
  unfold evalBox liftOp
  rw [sumBox_sumBox (· + ·) (0 : R) _root_.add_assoc _root_.add_comm _root_.zero_add _root_.add_zero
    (fun b c => (c : R) * φ b)
    (fun b => by rw [IntCast.cast_zero, zero_mul])
    (fun b c1 c2 => by rw [IntCast.add, add_mul])]
  have hInner : ∀ a ca,
      sumBox (· + ·) (0 : R) (fun b c => (c : R) * φ b)
        (sumBox Box.add Box.zero (fun b cb => singleton (op a b) (ca * cb)) B) =
      ((ca : R) * φ a) * sumBox (· + ·) (0 : R) (fun b cb => (cb : R) * φ b) B := by
    intro a ca
    rw [sumBox_sumBox (· + ·) (0 : R) _root_.add_assoc _root_.add_comm _root_.zero_add _root_.add_zero
      (fun b c => (c : R) * φ b)
      (fun b => by rw [IntCast.cast_zero, zero_mul])
      (fun b c1 c2 => by rw [IntCast.add, add_mul])]
    rw [sumBox_congr (· + ·) (0 : R) _ (fun b cb => ((ca : R) * φ a) * ((cb : R) * φ b))
      (fun b cb => by
        change evalBox φ (singleton (op a b) (ca * cb)) = _
        rw [evalBox_singleton, IntCast.intCast_mul, hMul a b]
        ring1)]
    exact (map_sumBox (· + ·) (0 : R) (· + ·) (0 : R)
      (fun x => ((ca : R) * φ a) * x) (mul_zero _) (fun x y => mul_add _ x y)
      (fun b cb => (cb : R) * φ b) B).symm
  rw [sumBox_congr (· + ·) (0 : R) _
    (fun a ca => ((ca : R) * φ a) * sumBox (· + ·) (0 : R) (fun b cb => (cb : R) * φ b) B) hInner]
  exact (map_sumBox (· + ·) (0 : R) (· + ·) (0 : R)
    (fun x => x * sumBox (· + ·) (0 : R) (fun b cb => (cb : R) * φ b) B)
    (zero_mul _) (fun x y => add_mul x y _)
    (fun a ca => (ca : R) * φ a) A).symm

/-! ### Universal anti-box geometric annihilation -/

/-- Iterate a binary box operation `op` with unit `e`: `x^{⋆0} = e`, `x^{⋆(k+1)} = op x x^{⋆k}`. -/
@[expose] public def iterOp (op : Box → Box → Box) (e x : Box) : Nat → Box
  | 0 => e
  | k + 1 => op x (iterOp op e x k)

/-- Finite geometric box `G_{x, K} = ∑_{k=0}^K [x^{⋆k}]`. -/
@[expose] public def geomBox (op : Box → Box → Box) (e x : Box) : Nat → Box
  | 0 => wrap e
  | k + 1 => geomBox op e x k + wrap (iterOp op e x (k + 1))

/-- Universal finite box/anti-box geometric annihilation at arbitrary nesting depth:
for any binary operation `op` with left unit `e` (even non-commutative and non-associative),
`([e] - [x]) ⋆ (∑_{k=0}^K [x^{⋆k}]) = [e] - [x^{⋆(K+1)}]`. -/
public theorem antiBox_geom_annihilate (op : Box → Box → Box) (e x : Box)
    (hUnitL : ∀ a, op e a = a) :
    ∀ K : Nat,
      liftOp op (wrap e - wrap x) (geomBox op e x K) =
        wrap e - wrap (iterOp op e x (K + 1))
  | 0 => by
      change liftOp op (wrap e - wrap x) (wrap e) = wrap e - wrap (op x e)
      rw [liftOp_sub_left, liftOp_unit_left op e hUnitL]
      unfold wrap
      rw [liftOp_singleton, Int.one_mul]
  | k + 1 => by
      unfold geomBox
      rw [liftOp_add_right, antiBox_geom_annihilate op e x hUnitL k]
      rw [liftOp_sub_left, liftOp_unit_left op e hUnitL]
      unfold wrap
      rw [liftOp_singleton, Int.one_mul]
      change (singleton e 1 - singleton (iterOp op e x (k + 1)) 1) +
        (singleton (iterOp op e x (k + 1)) 1 - singleton (iterOp op e x (k + 2)) 1) =
        singleton e 1 - singleton (iterOp op e x (k + 2)) 1
      apply ext_coeff; intro b
      simp only [coeff_add, coeff_sub]
      omega0

/-! ### Wildberger's canonical operation ladder: `mul`, `caret`, and level-1 `ℤ` embedding -/

/-- Level-2+ box multiplication `mul := liftOp add` (`[a] * [b] = [a + b]`).
Gives integer multiplication at level 1, polynumbers `ℤ[x]` at level 2, and multivariate /
prime-factorization Dirichlet multiplication at level 3. -/
@[expose] public def mul (A B : Box) : Box :=
  liftOp add A B

/-- Multiplicative identity `[0] = [[]]`. -/
@[expose] public def one : Box :=
  wrap 0

/-- Wildberger's caret operation `caret := liftOp mul` (`[a] ∧ [b] = [a * b]`).
Gives multiplicative Dirichlet convolution directly at level 2. -/
@[expose] public def caret (A B : Box) : Box :=
  liftOp mul A B

/-- Caret identity `[1] = [[[]]]`. -/
@[expose] public def caretOne : Box :=
  wrap one

public instance instOne : One Box := ⟨one⟩
public instance instMul : Mul Box := ⟨mul⟩

/-- Box multiplication on singletons adds inner boxes and multiplies counts. -/
public theorem mul_singleton (a b : Box) (ca cb : Int) :
    singleton a ca * singleton b cb = singleton (a + b) (ca * cb) :=
  liftOp_singleton add a b ca cb

/-- Box multiplication is commutative. -/
public theorem mul_comm (A B : Box) : A * B = B * A :=
  liftOp_comm add add_comm A B

/-- Box multiplication is associative. -/
public theorem mul_assoc (A B C : Box) : A * B * C = A * (B * C) :=
  liftOp_assoc add add_assoc A B C

/-- `[0]` is a left multiplicative identity. -/
@[simp] public theorem one_mul (A : Box) : 1 * A = A :=
  liftOp_unit_left add 0 zero_add A

/-- `[0]` is a right multiplicative identity. -/
@[simp] public theorem mul_one (A : Box) : A * 1 = A :=
  liftOp_unit_right add 0 add_zero A

/-- `0 * A = 0`. -/
@[simp] public theorem zero_mul (A : Box) : 0 * A = 0 := liftOp_zero_left add A

/-- `A * 0 = 0`. -/
@[simp] public theorem mul_zero (A : Box) : A * 0 = 0 := liftOp_zero_right add A

/-- Left distributivity of `*` over `+`. -/
public theorem mul_add (A B C : Box) : A * (B + C) = A * B + A * C :=
  liftOp_add_right add A B C

/-- Right distributivity of `*` over `+`. -/
public theorem add_mul (A B C : Box) : (A + B) * C = A * C + B * C :=
  liftOp_add_left add A B C

/-- Caret on singletons multiplies inner boxes and multiplies counts. -/
public theorem caret_singleton (a b : Box) (ca cb : Int) :
    caret (singleton a ca) (singleton b cb) = singleton (a * b) (ca * cb) :=
  liftOp_singleton mul a b ca cb

/-- Caret is commutative. -/
public theorem caret_comm (A B : Box) : caret A B = caret B A :=
  liftOp_comm mul mul_comm A B

/-- Caret is associative. -/
public theorem caret_assoc (A B C : Box) : caret (caret A B) C = caret A (caret B C) :=
  liftOp_assoc mul mul_assoc A B C

/-- `[1]` is a left caret identity. -/
@[simp] public theorem caretOne_caret (A : Box) : caret caretOne A = A :=
  liftOp_unit_left mul one one_mul A

/-- `[1]` is a right caret identity. -/
@[simp] public theorem caret_caretOne (A : Box) : caret A caretOne = A :=
  liftOp_unit_right mul one mul_one A

/-- `caret 0 A = 0`. -/
@[simp] public theorem zero_caret (A : Box) : caret 0 A = 0 := liftOp_zero_left mul A

/-- `caret A 0 = 0`. -/
@[simp] public theorem caret_zero (A : Box) : caret A 0 = 0 := liftOp_zero_right mul A

/-- Left distributivity of caret over `+`. -/
public theorem caret_add (A B C : Box) : caret A (B + C) = caret A B + caret A C :=
  liftOp_add_right mul A B C

/-- Right distributivity of caret over `+`. -/
public theorem add_caret (A B C : Box) : caret (A + B) C = caret A C + caret B C :=
  liftOp_add_left mul A B C

/-- Level-1 embedding of integers into recursive boxes: `ofInt z = z • [[]]`. -/
@[expose] public def ofInt (z : Int) : Box :=
  singleton 0 z

/-- Level-1 embedding of naturals into recursive boxes: `ofNat n = n • [[]]`. -/
@[expose] public def ofNat (n : Nat) : Box :=
  ofInt (Int.ofNat n)

/-- `ofInt 0 = 0`. -/
@[simp] public theorem ofInt_zero : ofInt 0 = 0 := rfl

/-- `ofInt 1 = 1`. -/
@[simp] public theorem ofInt_one : ofInt 1 = 1 := rfl

/-- `ofNat 0 = 0`. -/
@[simp] public theorem ofNat_zero : ofNat 0 = 0 := rfl

/-- `ofNat 1 = 1`. -/
@[simp] public theorem ofNat_one : ofNat 1 = 1 := rfl

/-- `ofInt` preserves addition. -/
public theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b :=
  singleton_add 0 a b

/-- `ofInt` preserves negation. -/
public theorem ofInt_neg (a : Int) : ofInt (-a) = -(ofInt a) :=
  singleton_neg 0 a

/-- `ofInt` preserves multiplication. -/
public theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  unfold ofInt
  rw [mul_singleton, zero_add]

/-- `ofNat` preserves addition. -/
public theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n :=
  ofInt_add (Int.ofNat m) (Int.ofNat n)

/-- `ofNat` preserves multiplication. -/
public theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n :=
  ofInt_mul (Int.ofNat m) (Int.ofNat n)

/-- `ofNat` is injective. -/
public theorem ofNat_inj {m n : Nat} (h : ofNat m = ofNat n) : m = n := by
  have hc := congrArg (fun B : Box => B.coeff 0) h
  unfold ofNat ofInt at hc
  rw [coeff_singleton, coeff_singleton, ite_eq_left rfl, ite_eq_left rfl] at hc
  exact Int.ofNat.inj hc

/-- `ofInt` is injective. -/
public theorem ofInt_inj {a b : Int} (h : ofInt a = ofInt b) : a = b := by
  have hc := congrArg (fun B : Box => B.coeff 0) h
  unfold ofInt at hc
  rw [coeff_singleton, coeff_singleton, ite_eq_left rfl, ite_eq_left rfl] at hc
  exact hc

/-- `(Box, +, *, 0, 1)` forms a commutative ring. -/
@[expose, reducible] public def commRing : CommRing Box where
  add := add
  add_assoc := add_assoc
  zero := zero
  zero_add := zero_add
  add_zero := add_zero
  nsmul := nsmulRec
  neg := neg
  sub := sub
  sub_eq_add_neg := sub_eq_add_neg
  zsmul := zsmulRec
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  mul := mul
  left_distrib := mul_add
  right_distrib := add_mul
  zero_mul := zero_mul
  mul_zero := mul_zero
  mul_assoc := mul_assoc
  one := one
  one_mul := one_mul
  mul_one := mul_one
  mul_comm := mul_comm
  natCast := ofNat
  natCast_zero := ofNat_zero
  natCast_succ n := ofNat_add n 1
  intCast := ofInt
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    have h : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    rw [h, ofInt_neg]; rfl

/-- `(Box, +, ∧, 0, [1])` also forms a commutative ring (caret / Dirichlet multiplication). -/
@[expose, reducible] public def caretCommRing : CommRing Box where
  add := add
  add_assoc := add_assoc
  zero := zero
  zero_add := zero_add
  add_zero := add_zero
  nsmul := nsmulRec
  neg := neg
  sub := sub
  sub_eq_add_neg := sub_eq_add_neg
  zsmul := zsmulRec
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  mul := caret
  left_distrib := caret_add
  right_distrib := add_caret
  zero_mul := zero_caret
  mul_zero := caret_zero
  mul_assoc := caret_assoc
  one := caretOne
  one_mul := caretOne_caret
  mul_one := caret_caretOne
  mul_comm := caret_comm

attribute [instance] commRing

end Box

end Purelib.Algebra
