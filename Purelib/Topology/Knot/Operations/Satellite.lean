module

public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Word.Basic
public import Purelib.Topology.Knot.Braid.Word.Writhe
public import Purelib.Topology.Knot.Closure.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Append
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Satellite knots and `(p, q)`-cabling of braid closures

Constructs the parallel `p`-strand cabling homomorphism `cableWord p : Word n → Word (p * n)`
on braid words (replacing each crossing `σ_i^ε` by the `p × p` ribbon crossing block of length
`p²`), together with blackboard-framed cabling `cableBlackboard p q c` and canonical
`0`-framed `(p, q)`-cabling `cableZeroFramed p q c` (compensating the companion's blackboard
writhe by `-p * (p - 1) * wr` / `-p * wr` twists on the ribbon).

Proves concatenation functoriality `cableWord_append`, exact writhe scaling
`(cableWord p w).writhe = p² · w.writhe`, and provides the `t ↦ t^p` Laurent polynomial
substitution `substPow p` for verifying Schubert's satellite Alexander polynomial theorem
`Δ_{C_{p, q}(K)}(t) = Δ_K(t^p) · Δ_{T(p, q)}(t)`.
-/

namespace Purelib.Topology.Knot.Operations.Satellite

open Purelib.Data.Fin.Bijection
open Purelib.Data.Int
open Purelib.Data.List
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin

public section

/-! ## Parallel `p`-strand ribbon crossing block -/

/-- Build one diagonal sweep of `bCount` adjacent crossings starting at `base`, moving right
(`base, base + 1, ..., base + bCount - 1`), all with sign `s`. -/
@[expose] def ribbonRowAux {m : Nat} (base : Nat) (s : CrossingSign) :
    (bCount : Nat) → base + bCount ≤ m - 1 → Word m
  | 0, _ => []
  | bCount + 1, hBound =>
      let g : Generator m := ⟨⟨base, by omega0⟩, s⟩
      g :: ribbonRowAux (base + 1) s bCount (by omega0)

/-- Build the `p × p` ribbon crossing block for generator `g : Generator n` on `p * n` strands,
iterating `aRem` rows from `a = p - aRem` to `p - 1` (each starting at `p * g.index + (aRem - 1)`). -/
@[expose] def ribbonBlockAux {n : Nat} (p : Nat) (g : Generator n) :
    (aRem : Nat) → aRem ≤ p → Word (p * n)
  | 0, _ => []
  | aRem + 1, hRem =>
      let base := p * g.index.val + aRem
      have hBound : base + p ≤ p * n - 1 := by
        have hIdx : g.index.val + 1 < n := by
          have := g.index.isLt
          have hGe2 : 2 ≤ n := by omega0
          omega0
        have hMul : p * (g.index.val + 2) ≤ p * n := Nat.mul_le_mul_left p (by omega0)
        have hDist : p * (g.index.val + 2) = p * g.index.val + p + p := by
          rw [Nat.mul_add, Nat.mul_two, Nat.add_assoc]
        have hPosP : 1 ≤ p := by omega0
        omega0
      ribbonRowAux base g.sign p hBound ++ ribbonBlockAux p g aRem (Nat.le_of_succ_le hRem)

/-- Replace a single generator `g : Generator n` by its `p × p` parallel ribbon crossing block
in `Word (p * n)`. -/
@[expose] def cableGenerator {n : Nat} (p : Nat) (g : Generator n) : Word (p * n) :=
  ribbonBlockAux p g p (Nat.le_refl p)

/-- Parallel `p`-strand cabling of a braid word `w : Word n` into `Word (p * n)`. -/
@[expose] def cableWord {n : Nat} (p : Nat) : Word n → Word (p * n)
  | [] => []
  | g :: rest => cableGenerator p g ++ cableWord p rest

/-! ## Longitudinal twists and `(p, q)`-cables -/

/-- One positive (`s = .positive`) or negative (`s = .negative`) elementary twist
`σ_0^s σ_1^s ... σ_{p-2}^s` on the first `p`-strand ribbon of `m` strands (when `p ≤ m`). -/
@[expose] def singleRibbonTwistAux {m : Nat} (s : CrossingSign) :
    (k : Nat) → (start : Nat) → start + k ≤ m - 1 → Word m
  | 0, _, _ => []
  | k + 1, start, hBound =>
      let g : Generator m := ⟨⟨start, by omega0⟩, s⟩
      g :: singleRibbonTwistAux s k (start + 1) (by omega0)

/-- Repeat `count` elementary ribbon twists of sign `s` on the first `p` strands of `m` strands. -/
@[expose] def ribbonTwistsAux {m : Nat} (p : Nat) (hp : p ≤ m) (s : CrossingSign) :
    Nat → Word m
  | 0 => []
  | k + 1 =>
      let one : Word m :=
        if h2 : 2 ≤ p then
          singleRibbonTwistAux s (p - 1) 0 (by omega0)
        else []
      one ++ ribbonTwistsAux p hp s k

/-- Apply `q : Int` signed elementary longitudinal twists (`q > 0` positive, `q < 0` negative)
to the first `p`-strand ribbon inside `Word m` (`p ≤ m`). -/
@[expose] def ribbonTwists {m : Nat} (p : Nat) (hp : p ≤ m) (q : Int) : Word m :=
  match q with
  | Int.ofNat k => ribbonTwistsAux p hp .positive k
  | Int.negSucc k => ribbonTwistsAux p hp .negative (k + 1)

/-- Blackboard-framed `(p, q)`-cable of a braid closure `c` (`p ≥ 1`, `c.strands ≥ 1`):
replaces each strand by `p` parallel strands and appends `q` longitudinal ribbon twists. -/
@[expose] def cableBlackboard (p : Nat) (q : Int) (c : Closure) : Closure :=
  if hN : 1 ≤ c.strands then
    have hLe : p ≤ p * c.strands := by
      have h1 : p * 1 ≤ p * c.strands := Nat.mul_le_mul_left p hN
      rw [Nat.mul_one] at h1
      exact h1
    ⟨p * c.strands, cableWord p c.word ++ ribbonTwists p hLe q⟩
  else c

/-- Canonical `0`-framed `(p, q)`-cable `C_{p, q}(c)` of a knot braid closure `c`:
compensates the companion's blackboard writhe `wr = c.word.writhe` by subtracting `p * wr`
ribbon twists (so a `p`-strand ribbon following `c` with `0` twists has pairwise linking `0`,
matching Schubert's standard canonical framing where `Δ_{C_{p, q}(K)}(t) = Δ_K(t^p) Δ_{T(p,q)}(t)`). -/
@[expose] def cableZeroFramed (p : Nat) (q : Int) (c : Closure) : Closure :=
  let wr := c.word.writhe
  cableBlackboard p (q - (p : Int) * wr) c

/-! ## Laurent polynomial `t ↦ t^p` substitution (for Schubert's satellite formula) -/

/-- Substitute `t ↦ t^p` into a `LaurentInt`, multiplying every exponent by `p : Int`. -/
@[expose] def substPow (p : Int) (poly : LaurentInt) : LaurentInt :=
  poly.terms.foldl (fun acc t => Integer.add acc (Integer.monomial t.2 (p * t.1))) Integer.zero

/-! ## Constructive structural laws of `cableWord` -/

/-- `cableWord p` is a monoid homomorphism on braid words: it distributes over concatenation. -/
theorem cableWord_append {n : Nat} (p : Nat) :
    ∀ w₁ w₂ : Word n, cableWord p (w₁ ++ w₂) = cableWord p w₁ ++ cableWord p w₂
  | [], _ => rfl
  | g :: rest, w₂ => by
      change cableGenerator p g ++ cableWord p (rest ++ w₂) =
        (cableGenerator p g ++ cableWord p rest) ++ cableWord p w₂
      rw [cableWord_append p rest w₂]
      exact (Purelib.Data.List.Append.append_assoc (cableGenerator p g)
        (cableWord p rest) (cableWord p w₂)).symm

private theorem ribbonRowAux_writhe {m : Nat} (s : CrossingSign) :
    ∀ (bCount base : Nat) (hBound : base + bCount ≤ m - 1),
      (ribbonRowAux base s bCount hBound).writhe = (bCount : Int) * s.weight
  | 0, _, _ => by
      change (0 : Int) = 0 * s.weight
      rw [Arithmetic.zero_mul]
  | bCount + 1, base, hBound => by
      change s.weight + (ribbonRowAux (base + 1) s bCount (by omega0)).writhe =
        ((bCount + 1 : Nat) : Int) * s.weight
      rw [ribbonRowAux_writhe s bCount (base + 1) (by omega0)]
      have hCast : ((bCount + 1 : Nat) : Int) = (bCount : Int) + 1 := by omega0
      rw [hCast, Arithmetic.add_mul, Arithmetic.mul_comm 1 s.weight, Arithmetic.mul_one]
      omega0

private theorem ribbonBlockAux_writhe {n : Nat} (p : Nat) (g : Generator n) :
    ∀ (aRem : Nat) (hRem : aRem ≤ p),
      (ribbonBlockAux p g aRem hRem).writhe = ((aRem * p : Nat) : Int) * g.sign.weight
  | 0, _ => by
      change (0 : Int) = ((0 * p : Nat) : Int) * g.sign.weight
      rw [Nat.zero_mul]
      change (0 : Int) = 0 * g.sign.weight
      rw [Arithmetic.zero_mul]
  | aRem + 1, hRem => by
      change (ribbonRowAux (p * g.index.val + aRem) g.sign p _ ++
          ribbonBlockAux p g aRem (Nat.le_of_succ_le hRem)).writhe =
        (((aRem + 1) * p : Nat) : Int) * g.sign.weight
      rw [Word.writhe_append, ribbonRowAux_writhe, ribbonBlockAux_writhe p g aRem]
      have hMul : ((aRem + 1) * p : Nat) = aRem * p + p := Nat.succ_mul aRem p
      rw [hMul]
      have hCast : ((aRem * p + p : Nat) : Int) = ((aRem * p : Nat) : Int) + (p : Int) := by
        omega0
      rw [hCast, Arithmetic.add_mul]
      omega0

/-- Exact writhe scaling of `cableGenerator`: each ribbon crossing contributes `p² · g.weight`. -/
theorem cableGenerator_writhe {n : Nat} (p : Nat) (g : Generator n) :
    (cableGenerator p g).writhe = ((p * p : Nat) : Int) * g.sign.weight :=
  ribbonBlockAux_writhe p g p (Nat.le_refl p)

/-- **Exact writhe scaling of `p`-strand cabling**:
`(cableWord p w).writhe = p² · w.writhe` for every `p` and every braid word `w`. -/
theorem cableWord_writhe {n : Nat} (p : Nat) :
    ∀ w : Word n, (cableWord p w).writhe = ((p * p : Nat) : Int) * w.writhe
  | [] => by
      change (0 : Int) = ((p * p : Nat) : Int) * 0
      rw [Arithmetic.mul_comm, Arithmetic.zero_mul]
  | g :: rest => by
      change (cableGenerator p g ++ cableWord p rest).writhe =
        ((p * p : Nat) : Int) * (g.sign.weight + Word.writhe rest)
      rw [Word.writhe_append, cableGenerator_writhe, cableWord_writhe p rest, Arithmetic.mul_add]

/-! ## Writhe and length laws for twists, cables, and `cableWord` -/

private theorem singleRibbonTwistAux_writhe {m : Nat} (s : CrossingSign) :
    ∀ (k start : Nat) (hBound : start + k ≤ m - 1),
      (singleRibbonTwistAux s k start hBound).writhe = (k : Int) * s.weight
  | 0, _, _ => by change (0 : Int) = 0 * s.weight; rw [Arithmetic.zero_mul]
  | k + 1, start, hBound => by
      change s.weight + (singleRibbonTwistAux s k (start + 1) (by omega0)).writhe =
        ((k + 1 : Nat) : Int) * s.weight
      rw [singleRibbonTwistAux_writhe s k (start + 1) (by omega0)]
      have hCast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega0
      rw [hCast, Arithmetic.add_mul, Arithmetic.mul_comm 1 s.weight, Arithmetic.mul_one]
      omega0

private theorem ribbonTwistsAux_writhe {m : Nat} (p : Nat) (hp : p ≤ m) (s : CrossingSign) :
    ∀ k : Nat, (ribbonTwistsAux p hp s k).writhe =
      if 2 ≤ p then (k : Int) * (((p - 1 : Nat) : Int) * s.weight) else 0
  | 0 => by
      by_cases h2 : 2 ≤ p
      · rw [ite_eq_left h2]; change (0 : Int) = 0 * _; rw [Arithmetic.zero_mul]
      · rw [ite_eq_right h2]; rfl
  | k + 1 => by
      change ((if h2 : 2 ≤ p then singleRibbonTwistAux s (p - 1) 0 (by omega0) else []) ++
          ribbonTwistsAux p hp s k).writhe = _
      rw [Word.writhe_append, ribbonTwistsAux_writhe p hp s k]
      by_cases h2 : 2 ≤ p
      · rw [dite_eq_left h2, ite_eq_left h2, ite_eq_left h2, singleRibbonTwistAux_writhe]
        have hCast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega0
        rw [hCast]; ring1
      · rw [dite_eq_right h2, ite_eq_right h2, ite_eq_right h2]; rfl

/-- Exact writhe of `q` signed longitudinal ribbon twists on a `p`-strand ribbon:
`q * (p - 1)` when `p ≥ 2`, and `0` otherwise. -/
theorem ribbonTwists_writhe {m : Nat} (p : Nat) (hp : p ≤ m) (q : Int) :
    (ribbonTwists p hp q).writhe = if 2 ≤ p then q * ((p - 1 : Nat) : Int) else 0 := by
  unfold ribbonTwists
  cases q with
  | ofNat k =>
      rw [ribbonTwistsAux_writhe]
      by_cases h2 : 2 ≤ p
      · rw [ite_eq_left h2, ite_eq_left h2]
        change (k : Int) * (((p - 1 : Nat) : Int) * 1) = (k : Int) * ((p - 1 : Nat) : Int)
        ring1
      · rw [ite_eq_right h2, ite_eq_right h2]
  | negSucc k =>
      rw [ribbonTwistsAux_writhe]
      by_cases h2 : 2 ≤ p
      · rw [ite_eq_left h2, ite_eq_left h2]
        change ((k + 1 : Nat) : Int) * (((p - 1 : Nat) : Int) * (-1)) =
          Int.negSucc k * ((p - 1 : Nat) : Int)
        have hNeg : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [hNeg]; ring1
      · rw [ite_eq_right h2, ite_eq_right h2]

/-- Exact writhe of the blackboard-framed `(p, q)`-cable of any nonempty braid closure `c`. -/
theorem cableBlackboard_writhe (p : Nat) (q : Int) {c : Closure} (hN : 1 ≤ c.strands) :
    (cableBlackboard p q c).word.writhe =
      ((p * p : Nat) : Int) * c.word.writhe +
        (if 2 ≤ p then q * ((p - 1 : Nat) : Int) else 0) := by
  unfold cableBlackboard
  rw [dite_eq_left hN]
  dsimp only
  rw [Word.writhe_append, cableWord_writhe, ribbonTwists_writhe]

/-- Exact writhe of the canonical `0`-framed `(p, q)`-cable of any nonempty braid closure `c`
for `p ≥ 2`: `p · wr(c) + q · (p - 1)`. -/
theorem cableZeroFramed_writhe (p : Nat) (q : Int) {c : Closure}
    (hN : 1 ≤ c.strands) (hp : 2 ≤ p) :
    (cableZeroFramed p q c).word.writhe =
      (p : Int) * c.word.writhe + q * ((p - 1 : Nat) : Int) := by
  unfold cableZeroFramed
  rw [cableBlackboard_writhe p (q - (p : Int) * c.word.writhe) hN, ite_eq_left hp]
  have hp1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega0
  have hpp : ((p * p : Nat) : Int) = (p : Int) * (p : Int) := Int.natCast_mul p p
  rw [hpp, hp1]
  ring1

private theorem ribbonRowAux_length {m : Nat} (s : CrossingSign) :
    ∀ (bCount base : Nat) (hBound : base + bCount ≤ m - 1),
      (ribbonRowAux base s bCount hBound).length = bCount
  | 0, _, _ => rfl
  | bCount + 1, base, hBound =>
      congrArg Nat.succ (ribbonRowAux_length s bCount (base + 1) (by omega0))

private theorem ribbonBlockAux_length {n : Nat} (p : Nat) (g : Generator n) :
    ∀ (aRem : Nat) (hRem : aRem ≤ p),
      (ribbonBlockAux p g aRem hRem).length = aRem * p
  | 0, _ => (Nat.zero_mul p).symm
  | aRem + 1, hRem => by
      change (ribbonRowAux _ g.sign p _ ++ ribbonBlockAux p g aRem _).length = (aRem + 1) * p
      rw [List.length_append, ribbonRowAux_length, ribbonBlockAux_length p g aRem, Nat.succ_mul]
      omega0

/-- Exact crossing-count scaling of `cableWord p`: `(cableWord p w).length = p * p * w.length`. -/
theorem cableWord_length {n : Nat} (p : Nat) :
    ∀ w : Word n, (cableWord p w).length = p * p * w.length
  | [] => (Nat.mul_zero (p * p)).symm
  | g :: rest => by
      change (ribbonBlockAux p g p (Nat.le_refl p) ++ cableWord p rest).length =
        p * p * (rest.length + 1)
      rw [List.length_append, ribbonBlockAux_length, cableWord_length p rest, Nat.mul_succ]
      omega0

/-! ## Ring endomorphism laws for `substPow p` (`t ↦ t^p`) -/

private def substPowAux (p : Int) : List (Int × Int) → LaurentInt
  | [] => Integer.zero
  | (e, c) :: rest => Integer.add (Integer.monomial c (p * e)) (substPowAux p rest)

private theorem foldl_substPow (p : Int) :
    ∀ (xs : List (Int × Int)) (init : LaurentInt),
      xs.foldl (fun acc t => Integer.add acc (Integer.monomial t.2 (p * t.1))) init =
        Integer.add init (substPowAux p xs)
  | [], init => (Integer.add_zero init).symm
  | (e, c) :: rest, init => by
      change rest.foldl _ (Integer.add init (Integer.monomial c (p * e))) =
        Integer.add init (Integer.add (Integer.monomial c (p * e)) (substPowAux p rest))
      rw [foldl_substPow p rest, Integer.add_assoc]

private theorem substPow_eq_aux (p : Int) (poly : LaurentInt) :
    substPow p poly = substPowAux p poly.terms := by
  unfold substPow
  rw [foldl_substPow, Integer.zero_add]

/-- `substPow p 0 = 0`. -/
theorem substPow_zero (p : Int) : substPow p Integer.zero = Integer.zero := rfl

/-- `substPow p 1 = 1`. -/
theorem substPow_one (p : Int) : substPow p Integer.one = Integer.one := by
  rw [substPow_eq_aux]
  change Integer.add (Integer.monomial 1 (p * 0)) Integer.zero = Integer.one
  have h0 : p * 0 = 0 := by ring1
  rw [Integer.add_zero, h0]
  rfl

/-- `substPow p (c · t^e) = c · t^{p * e}`. -/
theorem substPow_monomial (p c e : Int) :
    substPow p (Integer.monomial c e) = Integer.monomial c (p * e) := by
  rw [substPow_eq_aux]
  unfold Integer.monomial
  cases decEq c 0 with
  | isTrue hc =>
      subst hc
      rw [dite_eq_left rfl, dite_eq_left rfl]; rfl
  | isFalse hc =>
      rw [dite_eq_right hc, dite_eq_right hc]
      change Integer.add (if hc' : c = 0 then Integer.zero else _) Integer.zero = _
      rw [Integer.add_zero, dite_eq_right hc]

private theorem substPowAux_addTerms (p : Int) (xs : List (Int × Int)) :
    ∀ ys : List (Int × Int),
      substPowAux p (addTerms xs ys) = Integer.add (substPowAux p xs) (substPowAux p ys) := by
  induction xs with
  | nil =>
      intro ys
      change substPowAux p ys = Integer.add Integer.zero (substPowAux p ys)
      exact (Integer.zero_add _).symm
  | cons x r1 ihX =>
      rcases x with ⟨e1, c1⟩
      intro ys
      induction ys with
      | nil =>
          change substPowAux p ((e1, c1) :: r1) =
            Integer.add (substPowAux p ((e1, c1) :: r1)) Integer.zero
          exact (Integer.add_zero _).symm
      | cons y r2 ihY =>
          rcases y with ⟨e2, c2⟩
          change substPowAux p (
            if e1 < e2 then (e1, c1) :: addTerms r1 ((e2, c2) :: r2)
            else if e2 < e1 then (e2, c2) :: addTerms ((e1, c1) :: r1) r2
            else
              let s := c1 + c2
              if s = 0 then addTerms r1 r2 else (e1, s) :: addTerms r1 r2) = _
          by_cases h12 : e1 < e2
          · rw [ite_eq_left h12]
            change Integer.add (Integer.monomial c1 (p * e1)) (substPowAux p (addTerms r1 ((e2, c2) :: r2))) =
              Integer.add (Integer.add (Integer.monomial c1 (p * e1)) (substPowAux p r1))
                (substPowAux p ((e2, c2) :: r2))
            rw [ihX ((e2, c2) :: r2), Integer.add_assoc]
          · rw [ite_eq_right h12]
            by_cases h21 : e2 < e1
            · rw [ite_eq_left h21]
              change Integer.add (Integer.monomial c2 (p * e2))
                  (substPowAux p (addTerms ((e1, c1) :: r1) r2)) =
                Integer.add (substPowAux p ((e1, c1) :: r1))
                  (Integer.add (Integer.monomial c2 (p * e2)) (substPowAux p r2))
              rw [ihY, ← Integer.add_assoc, Integer.add_comm (Integer.monomial c2 (p * e2)),
                  Integer.add_assoc]
            · rw [ite_eq_right h21]
              have hEqE : e1 = e2 := by omega0
              subst hEqE
              dsimp only
              have hMonAdd : Integer.add (Integer.monomial c1 (p * e1)) (Integer.monomial c2 (p * e1)) =
                  Integer.monomial (c1 + c2) (p * e1) := by
                refine Integer.ext (fun k => ?_)
                rw [Integer.coeff_add, Integer.coeff_monomial, Integer.coeff_monomial, Integer.coeff_monomial]
                cases decEq (p * e1) k with
                | isTrue hk => rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk]
                | isFalse hk => rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]; rfl
              cases decEq (c1 + c2) 0 with
              | isTrue hSum =>
                rw [ite_eq_left hSum, ihX r2]
                refine Integer.ext (fun k => ?_)
                have hM0 := congrArg (fun r => Integer.coeff r k) hMonAdd
                rw [hSum, Integer.coeff_add, Integer.coeff_monomial, Integer.coeff_monomial,
                    Integer.coeff_monomial] at hM0
                have hZeroIte : (if p * e1 = k then (0 : Int) else 0) = 0 := by
                  cases decEq (p * e1) k with
                  | isTrue hk => rw [ite_eq_left hk]
                  | isFalse hk => rw [ite_eq_right hk]
                rw [hZeroIte] at hM0
                change Integer.coeff (Integer.add (substPowAux p r1) (substPowAux p r2)) k =
                  Integer.coeff (Integer.add
                    (Integer.add (Integer.monomial c1 (p * e1)) (substPowAux p r1))
                    (Integer.add (Integer.monomial c2 (p * e1)) (substPowAux p r2))) k
                rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
                    Integer.coeff_monomial, Integer.coeff_monomial]
                omega0
              | isFalse hSum =>
                rw [ite_eq_right hSum]
                change Integer.add (Integer.monomial (c1 + c2) (p * e1)) (substPowAux p (addTerms r1 r2)) =
                  Integer.add
                    (Integer.add (Integer.monomial c1 (p * e1)) (substPowAux p r1))
                    (Integer.add (Integer.monomial c2 (p * e1)) (substPowAux p r2))
                rw [ihX r2, ← hMonAdd]
                refine Integer.ext (fun k => by
                  rw [Integer.coeff_add, Integer.coeff_add, Integer.coeff_add,
                      Integer.coeff_add, Integer.coeff_add, Integer.coeff_add]
                  omega0)

/-- `substPow p` preserves addition. -/
theorem substPow_add (p : Int) (f g : LaurentInt) :
    substPow p (Integer.add f g) = Integer.add (substPow p f) (substPow p g) := by
  rw [substPow_eq_aux, substPow_eq_aux, substPow_eq_aux]
  exact substPowAux_addTerms p f.terms g.terms

private theorem substPowAux_negTerms (p : Int) :
    ∀ xs : List (Int × Int), substPowAux p (negTerms xs) = Integer.neg (substPowAux p xs)
  | [] => rfl
  | (e, c) :: rest => by
      change Integer.add (Integer.monomial (-c) (p * e)) (substPowAux p (negTerms rest)) =
        Integer.neg (Integer.add (Integer.monomial c (p * e)) (substPowAux p rest))
      have hNegM : Integer.monomial (-c) (p * e) = Integer.neg (Integer.monomial c (p * e)) := by
        refine Integer.ext (fun k => ?_)
        rw [Integer.coeff_neg, Integer.coeff_monomial, Integer.coeff_monomial]
        cases decEq (p * e) k with
        | isTrue hk => rw [ite_eq_left hk, ite_eq_left hk]
        | isFalse hk => rw [ite_eq_right hk, ite_eq_right hk]; rfl
      rw [substPowAux_negTerms p rest, hNegM, Integer.neg_add]

/-- `substPow p` commutes with negation. -/
theorem substPow_neg (p : Int) (f : LaurentInt) :
    substPow p (Integer.neg f) = Integer.neg (substPow p f) := by
  rw [substPow_eq_aux, substPow_eq_aux]
  exact substPowAux_negTerms p f.terms

private theorem substPowAux_mulMonomialTerms (p c e : Int) :
    ∀ xs : List (Int × Int),
      substPowAux p (mulMonomialTerms c e xs) =
        Integer.mul (Integer.monomial c (p * e)) (substPowAux p xs)
  | [] => (Integer.mul_zero _).symm
  | (e', c') :: rest => by
      change Integer.add (Integer.monomial (c * c') (p * (e + e')))
          (substPowAux p (mulMonomialTerms c e rest)) =
        Integer.mul (Integer.monomial c (p * e))
          (Integer.add (Integer.monomial c' (p * e')) (substPowAux p rest))
      have hDist : p * (e + e') = p * e + p * e' := by ring1
      rw [hDist, ← Integer.monomial_mul_monomial, substPowAux_mulMonomialTerms p c e rest,
          Integer.mul_add]

private theorem substPow_mulMonomial (p c e : Int) (q : LaurentInt) :
    substPow p (Integer.mulMonomial c e q) =
      Integer.mul (Integer.monomial c (p * e)) (substPow p q) := by
  rw [substPow_eq_aux, substPow_eq_aux]
  unfold Integer.mulMonomial
  cases decEq c 0 with
  | isTrue hc =>
      subst hc
      rw [dite_eq_left rfl]
      have hZ : Integer.monomial 0 (p * e) = Integer.zero := by
        unfold Integer.monomial; rw [dite_eq_left rfl]
      rw [hZ, Integer.zero_mul]; rfl
  | isFalse hc =>
      rw [dite_eq_right hc]
      exact substPowAux_mulMonomialTerms p c e q.terms

private theorem substPow_mulAux (p : Int) (q : LaurentInt) :
    ∀ xs : List (Int × Int),
      substPow p (mulAux xs q) = Integer.mul (substPowAux p xs) (substPow p q)
  | [] => (Integer.zero_mul _).symm
  | (e, c) :: rest => by
      change substPow p (Integer.add (Integer.mulMonomial c e q) (mulAux rest q)) =
        Integer.mul (Integer.add (Integer.monomial c (p * e)) (substPowAux p rest)) (substPow p q)
      rw [substPow_add, substPow_mulMonomial, substPow_mulAux p q rest, Integer.add_mul]

/-- `substPow p` preserves multiplication (making `substPow p` a ring endomorphism of `LaurentInt`). -/
theorem substPow_mul (p : Int) (f g : LaurentInt) :
    substPow p (Integer.mul f g) = Integer.mul (substPow p f) (substPow p g) := by
  rw [substPow_eq_aux p f]
  exact substPow_mulAux p g f.terms

private theorem substPowAux_append (p : Int) :
    ∀ xs ys : List (Int × Int),
      substPowAux p (xs ++ ys) = Integer.add (substPowAux p xs) (substPowAux p ys)
  | [], ys => (Integer.zero_add _).symm
  | (e, c) :: rest, ys => by
      change Integer.add (Integer.monomial c (p * e)) (substPowAux p (rest ++ ys)) =
        Integer.add (Integer.add (Integer.monomial c (p * e)) (substPowAux p rest)) (substPowAux p ys)
      rw [substPowAux_append p rest ys, Integer.add_assoc]

private theorem substPowAux_invertTerms (p : Int) :
    ∀ xs : List (Int × Int),
      substPowAux p (invertTerms xs) = Integer.invertVar (substPowAux p xs)
  | [] => rfl
  | (e, c) :: rest => by
      change substPowAux p (invertTerms rest ++ [(-e, c)]) =
        Integer.invertVar (Integer.add (Integer.monomial c (p * e)) (substPowAux p rest))
      rw [substPowAux_append, substPowAux_invertTerms p rest, Integer.invertVar_add,
          Integer.invertVar_monomial]
      change Integer.add (Integer.invertVar (substPowAux p rest))
          (Integer.add (Integer.monomial c (p * (-e))) Integer.zero) = _
      have hNeg : p * (-e) = -(p * e) := by ring1
      rw [Integer.add_zero, hNeg, Integer.add_comm]

/-- `substPow p` commutes with variable inversion `A ↦ A⁻¹`. -/
theorem substPow_invertVar (p : Int) (f : LaurentInt) :
    substPow p (Integer.invertVar f) = Integer.invertVar (substPow p f) := by
  rw [substPow_eq_aux, substPow_eq_aux]
  exact substPowAux_invertTerms p f.terms

/-- Composition of power substitutions: `substPow q (substPow p f) = substPow (q * p) f`. -/
theorem substPow_comp (q p : Int) (f : LaurentInt) :
    substPow q (substPow p f) = substPow (q * p) f := by
  rw [substPow_eq_aux p f, substPow_eq_aux (q * p) f]
  induction f.terms with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨e, c⟩
      change substPow q (Integer.add (Integer.monomial c (p * e)) (substPowAux p tl)) =
        Integer.add (Integer.monomial c ((q * p) * e)) (substPowAux (q * p) tl)
      rw [substPow_add, substPow_monomial, ih]
      have hAssoc : q * (p * e) = (q * p) * e := by ring1
      rw [hAssoc]

/-! ## Permutation action and Artin functoriality of `cableWord p` -/

private theorem ite_and_left {α : Type} {p q : Prop} {d : Decidable (p ∧ q)} {a b : α}
    (hp : p) (hq : q) : @ite α (p ∧ q) d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse h => exact False.elim (h ⟨hp, hq⟩)

private theorem ite_and_right_left {α : Type} {p q : Prop} {d : Decidable (p ∧ q)} {a b : α}
    (hp : ¬ p) : @ite α (p ∧ q) d a b = b := by
  cases d with
  | isTrue h => exact False.elim (hp h.1)
  | isFalse _ => rfl

private theorem ite_and_right_right {α : Type} {p q : Prop} {d : Decidable (p ∧ q)} {a b : α}
    (hq : ¬ q) : @ite α (p ∧ q) d a b = b := by
  cases d with
  | isTrue h => exact False.elim (hq h.2)
  | isFalse _ => rfl

private theorem ribbonRowAux_perm {m : Nat} (s : CrossingSign) :
    ∀ (bCount base : Nat) (hBound : base + bCount ≤ m - 1) (x : Fin m),
      ((ribbonRowAux (m := m) base s bCount hBound).permutation.forward x).val =
        if x.val = base then base + bCount
        else if base < x.val ∧ x.val ≤ base + bCount then x.val - 1
        else x.val
  | 0, base, _, x => by
      change x.val = if x.val = base then base + 0
        else if base < x.val ∧ x.val ≤ base + 0 then x.val - 1 else x.val
      cases decEq x.val base with
      | isTrue h1 => rw [ite_eq_left h1]; omega0
      | isFalse h1 =>
          rw [ite_eq_right h1]
          cases Nat.decLt base x.val with
          | isTrue hGt => rw [ite_and_right_right (by omega0)]
          | isFalse hGt => rw [ite_and_right_left hGt]
  | bCount + 1, base, hBound, x => by
      let g : Generator m := ⟨⟨base, by omega0⟩, s⟩
      have hNext := ribbonRowAux_perm s bCount (base + 1) (by omega0) (g.permutation.forward x)
      change ((ribbonRowAux (m := m) (base + 1) s bCount (by omega0)).permutation.forward
        (g.permutation.forward x)).val = _
      rw [hNext]
      cases decEq x.val base with
      | isTrue h0 =>
          have hx : x = g.left := Fin.ext h0
          have hGF : g.permutation.forward x = g.right := by rw [hx]; exact Generator.permutation_left g
          rw [hGF]
          have hRV : g.right.val = base + 1 := rfl
          rw [ite_eq_left hRV, ite_eq_left h0]
          omega0
      | isFalse h0 =>
          cases decEq x.val (base + 1) with
          | isTrue h1 =>
              have hx : x = g.right := Fin.ext h1
              have hGF : g.permutation.forward x = g.left := by rw [hx]; exact Generator.permutation_right g
              rw [hGF]
              have hLV : g.left.val ≠ base + 1 := by change base ≠ base + 1; omega0
              have hLNot : ¬ (base + 1 < g.left.val) := by change ¬ (base + 1 < base); omega0
              rw [ite_eq_right hLV, ite_and_right_left hLNot,
                  ite_eq_right h0, ite_and_left (by omega0) (by omega0)]
              change base = x.val - 1; omega0
          | isFalse h1 =>
              have hNeL : x ≠ g.left := fun h => h0 (congrArg Fin.val h)
              have hNeR : x ≠ g.right := fun h => h1 (congrArg Fin.val h)
              rw [Generator.permutation_other g hNeL hNeR, ite_eq_right h1, ite_eq_right h0]
              clear hNeL hNeR
              cases Nat.decLt base x.val with
              | isTrue hGt =>
                  cases Nat.decLe x.val (base + (bCount + 1)) with
                  | isTrue hLe =>
                      rw [ite_and_left (by omega0) (by omega0), ite_and_left hGt hLe]
                  | isFalse hLe =>
                      rw [ite_and_right_right (by omega0), ite_and_right_right hLe]
              | isFalse hGt =>
                  rw [ite_and_right_left (by omega0), ite_and_right_left hGt]

private theorem ribbonBlockAux_perm {n : Nat} (p : Nat) (g : Generator n) :
    ∀ (aRem : Nat) (hRem : aRem ≤ p) (x : Fin (p * n)),
      ((ribbonBlockAux p g aRem hRem).permutation.forward x).val =
        if p * g.index.val ≤ x.val ∧ x.val < p * g.index.val + aRem then x.val + p
        else if p * g.index.val + aRem ≤ x.val ∧ x.val < p * g.index.val + aRem + p then x.val - aRem
        else x.val
  | 0, _, x => by
      cases Nat.decLe (p * g.index.val) x.val with
      | isTrue hL =>
          rw [ite_and_right_right (by omega0)]
          cases Nat.decLt x.val (p * g.index.val + 0 + p) with
          | isTrue hR => rw [ite_and_left (by omega0) hR]; change x.val = x.val - 0; omega0
          | isFalse hR => rw [ite_and_right_right hR]; rfl
      | isFalse hL =>
          rw [ite_and_right_left hL, ite_and_right_left (by omega0)]; rfl
  | aRem + 1, hRem, x => by
      change ((ribbonRowAux (m := p * n) (p * g.index.val + aRem) g.sign p _ ++
          ribbonBlockAux p g aRem (Nat.le_of_succ_le hRem)).permutation.forward x).val = _
      rw [Word.permutation_append]
      change ((ribbonBlockAux p g aRem (Nat.le_of_succ_le hRem)).permutation.forward
        ((ribbonRowAux (m := p * n) (p * g.index.val + aRem) g.sign p _).permutation.forward x)).val = _
      rw [ribbonBlockAux_perm p g aRem (Nat.le_of_succ_le hRem)]
      have hRow := ribbonRowAux_perm (m := p * n) g.sign p (p * g.index.val + aRem) (by
        have hIdx := g.index.isLt
        have hM := Nat.mul_le_mul_left p (show g.index.val + 2 ≤ n by
          cases n with | zero => exact Fin.elim0 g.index | succ _ => omega0)
        rw [Nat.mul_succ, Nat.mul_succ] at hM; omega0) x
      rw [hRow]
      cases Nat.decLt x.val (p * g.index.val) with
      | isTrue hBelow =>
          have hMid : (if x.val = p * g.index.val + aRem then p * g.index.val + aRem + p
              else if p * g.index.val + aRem < x.val ∧ x.val ≤ p * g.index.val + aRem + p
                then x.val - 1 else x.val) = x.val := by
            rw [ite_eq_right (by omega0), ite_and_right_left (by omega0)]
          rw [hMid, ite_and_right_left (by omega0), ite_and_right_left (by omega0),
              ite_and_right_left (by omega0), ite_and_right_left (by omega0)]
      | isFalse hGe =>
          cases Nat.decLt x.val (p * g.index.val + aRem) with
          | isTrue hInA =>
              have hMid : (if x.val = p * g.index.val + aRem then p * g.index.val + aRem + p
                  else if p * g.index.val + aRem < x.val ∧ x.val ≤ p * g.index.val + aRem + p
                    then x.val - 1 else x.val) = x.val := by
                rw [ite_eq_right (by omega0), ite_and_right_left (by omega0)]
              rw [hMid, ite_and_left (by omega0) (by omega0), ite_and_left (by omega0) (by omega0)]
          | isFalse hGeA =>
              cases decEq x.val (p * g.index.val + aRem) with
              | isTrue hEq =>
                  have hMid : (if x.val = p * g.index.val + aRem then p * g.index.val + aRem + p
                      else if p * g.index.val + aRem < x.val ∧ x.val ≤ p * g.index.val + aRem + p
                        then x.val - 1 else x.val) = p * g.index.val + aRem + p := by
                    rw [ite_eq_left hEq]
                  rw [hMid, ite_and_right_right (by omega0), ite_and_right_right (by omega0),
                      ite_and_left (by omega0) (by omega0)]
                  omega0
              | isFalse hNe =>
                  cases Nat.decLt x.val (p * g.index.val + (aRem + 1) + p) with
                  | isTrue hInB =>
                      have hMid : (if x.val = p * g.index.val + aRem then p * g.index.val + aRem + p
                          else if p * g.index.val + aRem < x.val ∧ x.val ≤ p * g.index.val + aRem + p
                            then x.val - 1 else x.val) = x.val - 1 := by
                        rw [ite_eq_right hNe, ite_and_left (by omega0) (by omega0)]
                      rw [hMid, ite_and_right_right (by omega0),
                          ite_and_left (by omega0) (by omega0),
                          ite_and_right_right (by omega0),
                          ite_and_left (by omega0) (by omega0)]
                      omega0
                  | isFalse hAbove =>
                      have hMid : (if x.val = p * g.index.val + aRem then p * g.index.val + aRem + p
                          else if p * g.index.val + aRem < x.val ∧ x.val ≤ p * g.index.val + aRem + p
                            then x.val - 1 else x.val) = x.val := by
                        rw [ite_eq_right hNe, ite_and_right_right (by omega0)]
                      rw [hMid, ite_and_right_right (by omega0), ite_and_right_right (by omega0),
                          ite_and_right_right (by omega0), ite_and_right_right (by omega0)]

/-- Single-generator permutation law for `cableGenerator p g`: swaps block `g.index` with block
`g.index + 1` preserving fiber position `r < p`. -/
theorem cableGenerator_permutation {n : Nat} (p : Nat) (g : Generator n) (i : Fin n)
    (r : Nat) (hr : r < p) (hLt : p * i.val + r < p * n) :
    ((cableGenerator p g).permutation.forward ⟨p * i.val + r, hLt⟩).val =
      p * (g.permutation.forward i).val + r := by
  unfold cableGenerator
  rw [ribbonBlockAux_perm p g p (Nat.le_refl p)]
  dsimp only
  cases decEq i g.left with
  | isTrue hL =>
      subst hL
      rw [Generator.permutation_left]
      have hIn : p * g.index.val ≤ p * g.left.val + r ∧
          p * g.left.val + r < p * g.index.val + p :=
        ⟨by change p * g.index.val ≤ p * g.index.val + r; omega0,
         by change p * g.index.val + r < p * g.index.val + p; omega0⟩
      rw [ite_eq_left hIn]
      change p * g.index.val + r + p = p * (g.index.val + 1) + r
      rw [Nat.mul_succ]; omega0
  | isFalse hL =>
      cases decEq i g.right with
      | isTrue hR =>
          subst hR
          rw [Generator.permutation_right]
          have hMul : p * (g.index.val + 1) = p * g.index.val + p := Nat.mul_succ p g.index.val
          have hNotL : ¬ (p * g.index.val ≤ p * g.right.val + r ∧
              p * g.right.val + r < p * g.index.val + p) := fun h => by
            have h2 : p * (g.index.val + 1) + r < p * g.index.val + p := h.2
            rw [hMul] at h2; omega0
          have hInR : p * g.index.val + p ≤ p * g.right.val + r ∧
              p * g.right.val + r < p * g.index.val + p + p :=
            ⟨by clear hNotL; change p * g.index.val + p ≤ p * (g.index.val + 1) + r; rw [hMul]; omega0,
             by clear hNotL; change p * (g.index.val + 1) + r < p * g.index.val + p + p; rw [hMul]; omega0⟩
          rw [ite_eq_right hNotL, ite_eq_left hInR]
          clear hNotL hInR
          change p * (g.index.val + 1) + r - p = p * g.index.val + r
          rw [hMul]; omega0
      | isFalse hR =>
          rw [Generator.permutation_other g hL hR]
          have hiNeL : i.val ≠ g.index.val := fun h => hL (Fin.ext h)
          have hiNeR : i.val ≠ g.index.val + 1 := fun h => hR (Fin.ext h)
          clear hL hR
          have hNot1 : ¬ (p * g.index.val ≤ p * i.val + r ∧
              p * i.val + r < p * g.index.val + p) := by
            intro ⟨ha, hb⟩
            cases Nat.decLt i.val g.index.val with
            | isTrue hLtI =>
                have hLe : p * (i.val + 1) ≤ p * g.index.val := Nat.mul_le_mul_left p (by omega0)
                rw [Nat.mul_succ] at hLe; omega0
            | isFalse hLtI =>
                have hGe : p * (g.index.val + 1) ≤ p * i.val := Nat.mul_le_mul_left p (by omega0)
                rw [Nat.mul_succ] at hGe; omega0
          have hNot2 : ¬ (p * g.index.val + p ≤ p * i.val + r ∧
              p * i.val + r < p * g.index.val + p + p) := by
            clear hNot1
            intro ⟨ha, hb⟩
            cases Nat.decLt i.val (g.index.val + 1) with
            | isTrue hLtI =>
                have hLe : p * (i.val + 1) ≤ p * (g.index.val + 1) :=
                  Nat.mul_le_mul_left p (by omega0)
                rw [Nat.mul_succ, Nat.mul_succ] at hLe; omega0
            | isFalse hLtI =>
                have hGe : p * (g.index.val + 2) ≤ p * i.val := Nat.mul_le_mul_left p (by omega0)
                rw [Nat.mul_succ, Nat.mul_succ] at hGe; omega0
          rw [ite_eq_right hNot1, ite_eq_right hNot2]

/-- **Strand permutation law for `cableWord p`**: cabling moves strand `p * i + r` (`r < p`)
to `p * (w.permutation.forward i) + r`, acting as a fiber-preserving block permutation. -/
theorem cableWord_permutation {n : Nat} (p : Nat) :
    ∀ (w : Word n) (i : Fin n) (r : Nat), r < p → (hLt : p * i.val + r < p * n) →
      ((cableWord p w).permutation.forward ⟨p * i.val + r, hLt⟩).val =
        p * (w.permutation.forward i).val + r
  | [], _, _, _, _ => rfl
  | g :: rest, i, r, hr, hLt => by
      change ((cableGenerator p g ++ cableWord p rest).permutation.forward
        ⟨p * i.val + r, hLt⟩).val = _
      rw [Word.permutation_append]
      change ((cableWord p rest).permutation.forward
        ((cableGenerator p g).permutation.forward ⟨p * i.val + r, hLt⟩)).val = _
      have hNextLt : p * (g.permutation.forward i).val + r < p * n := by
        have hLe : p * ((g.permutation.forward i).val + 1) ≤ p * n :=
          Nat.mul_le_mul_left p (g.permutation.forward i).isLt
        rw [Nat.mul_succ] at hLe; omega0
      have hStep : (cableGenerator p g).permutation.forward ⟨p * i.val + r, hLt⟩ =
          ⟨p * (g.permutation.forward i).val + r, hNextLt⟩ :=
        Fin.ext (cableGenerator_permutation p g i r hr hLt)
      rw [hStep]
      exact cableWord_permutation p rest (g.permutation.forward i) r hr hNextLt

/-! ## Rectangular ribbon blocks and full Artin functoriality `cableWord_artin` -/

/-- General `a × b` rectangular ribbon crossing block on `m` strands starting at `base`:
crosses `a` left strands over `b` right strands with uniform crossing sign `s`. -/
private def rectBlock (m : Nat) (base : Nat) (s : CrossingSign) :
    (a b : Nat) → base + a + b ≤ m → Word m
  | 0, _, _ => []
  | a + 1, b, h =>
      ribbonRowAux (m := m) (base + a) s b (by omega0) ++ rectBlock m base s a b (by omega0)

private theorem ribbonRowAux_congr {m : Nat} {b1 b2 c1 c2 : Nat} (hb : b1 = b2) (hc : c1 = c2)
    (s : CrossingSign) (h1 : b1 + c1 ≤ m - 1) (h2 : b2 + c2 ≤ m - 1) :
    ribbonRowAux (m := m) b1 s c1 h1 = ribbonRowAux (m := m) b2 s c2 h2 := by
  subst hb; subst hc; rfl

private theorem rectBlock_congr {m : Nat} {k1 k2 a1 a2 b1 b2 : Nat}
    (hk : k1 = k2) (ha : a1 = a2) (hb : b1 = b2) (s : CrossingSign)
    (h1 : k1 + a1 + b1 ≤ m) (h2 : k2 + a2 + b2 ≤ m) :
    rectBlock m k1 s a1 b1 h1 = rectBlock m k2 s a2 b2 h2 := by
  subst hk; subst ha; subst hb; rfl

private theorem ribbonBlockAux_eq_rectBlock {n : Nat} (p : Nat) (g : Generator n) :
    ∀ (aRem : Nat) (hRem : aRem ≤ p) (hRect : p * g.index.val + aRem + p ≤ p * n),
      ribbonBlockAux p g aRem hRem = rectBlock (p * n) (p * g.index.val) g.sign aRem p hRect
  | 0, _, _ => rfl
  | aRem + 1, hRem, hRect => by
      change ribbonRowAux (m := p * n) (p * g.index.val + aRem) g.sign p _ ++
          ribbonBlockAux p g aRem _ =
        ribbonRowAux (m := p * n) (p * g.index.val + aRem) g.sign p _ ++
          rectBlock (p * n) (p * g.index.val) g.sign aRem p (by omega0)
      rw [ribbonBlockAux_eq_rectBlock p g aRem (Nat.le_of_succ_le hRem) (by omega0)]

private theorem word_gen_far_comm {m : Nat} (g : Generator m) :
    ∀ (w : Word m),
      (∀ h, h ∈ w → g.index.val + 1 < h.index.val ∨ h.index.val + 1 < g.index.val) →
      Artin.Equivalent ([g] ++ w) (w ++ [g])
  | [], _ => Artin.Equivalent.refl [g]
  | h :: rest, hFar => by
      have hGH := hFar h List.mem_cons_self
      have hStep1 : Artin.Equivalent ([g] ++ (h :: rest)) ([h] ++ ([g] ++ rest)) :=
        Artin.Equivalent.step (Artin.Rewrite.far [] rest g h hGH)
      have hStep2 : Artin.Equivalent ([g] ++ rest) (rest ++ [g]) :=
        word_gen_far_comm g rest (fun u hu => hFar u (List.mem_cons_of_mem _ hu))
      exact Artin.Equivalent.trans hStep1 (hStep2.append_left [h])

private theorem word_far_comm {m : Nat} :
    ∀ (u v : Word m),
      (∀ g, g ∈ u → ∀ h, h ∈ v →
        g.index.val + 1 < h.index.val ∨ h.index.val + 1 < g.index.val) →
      Artin.Equivalent (u ++ v) (v ++ u)
  | [], v, _ => by rw [List.nil_append, Append.append_nil]; exact Artin.Equivalent.refl v
  | g :: rest, v, hFar => by
      have hTail : Artin.Equivalent (rest ++ v) (v ++ rest) :=
        word_far_comm rest v (fun a ha b hb => hFar a (List.mem_cons_of_mem _ ha) b hb)
      have h1 : Artin.Equivalent ((g :: rest) ++ v) ([g] ++ (v ++ rest)) :=
        hTail.append_left [g]
      have h2 : Artin.Equivalent ([g] ++ v) (v ++ [g]) :=
        word_gen_far_comm g v (fun b hb => hFar g List.mem_cons_self b hb)
      have h3 : Artin.Equivalent ([g] ++ (v ++ rest)) (v ++ (g :: rest)) := by
        rw [← Append.append_assoc]
        have hEq : (v ++ [g]) ++ rest = v ++ (g :: rest) := by rw [Append.append_assoc]; rfl
        rw [← hEq]
        exact h2.append_right rest
      exact Artin.Equivalent.trans h1 h3

private theorem mem_ribbonRowAux {m : Nat} (s : CrossingSign) :
    ∀ (bCount base : Nat) (hBound : base + bCount ≤ m - 1) (g : Generator m),
      g ∈ ribbonRowAux (m := m) base s bCount hBound →
        base ≤ g.index.val ∧ g.index.val < base + bCount
  | 0, _, _, _, hMem => by cases hMem
  | bCount + 1, base, hBound, g, hMem => by
      cases hMem with
      | head => exact ⟨Nat.le_refl base, by change base < base + (bCount + 1); omega0⟩
      | tail _ hIn =>
          have ⟨h1, h2⟩ := mem_ribbonRowAux s bCount (base + 1) (by omega0) g hIn
          exact ⟨by omega0, by omega0⟩

private theorem mem_append_elim {α : Type} {x : α} :
    ∀ {as bs : List α}, x ∈ as ++ bs → x ∈ as ∨ x ∈ bs
  | [], _, h => Or.inr h
  | _ :: _, _, h => by
      cases h with
      | head => exact Or.inl List.mem_cons_self
      | tail _ hIn =>
          rcases mem_append_elim hIn with hL | hR
          · exact Or.inl (List.mem_cons_of_mem _ hL)
          · exact Or.inr hR

private theorem mem_rectBlock {m : Nat} (base : Nat) (s : CrossingSign) :
    ∀ (a b : Nat) (h : base + a + b ≤ m) (g : Generator m),
      g ∈ rectBlock m base s a b h →
        base ≤ g.index.val ∧ g.index.val + 1 < base + a + b
  | 0, _, _, _, hMem => by cases hMem
  | a + 1, b, h, g, hMem => by
      rcases mem_append_elim hMem with hL | hR
      · have ⟨h1, h2⟩ := mem_ribbonRowAux (m := m) s b (base + a) (by omega0) g hL
        exact ⟨by omega0, by omega0⟩
      · have ⟨h1, h2⟩ := mem_rectBlock base s a b (by omega0) g hR
        exact ⟨by omega0, by omega0⟩

private theorem ribbonRowAux_add {m : Nat} (s : CrossingSign) :
    ∀ (b1 b2 base : Nat) (h : base + (b1 + b2) ≤ m - 1),
      ribbonRowAux (m := m) base s (b1 + b2) h =
        ribbonRowAux (m := m) base s b1 (by omega0) ++
          ribbonRowAux (m := m) (base + b1) s b2 (by omega0)
  | 0, b2, base, h => by
      change ribbonRowAux (m := m) base s (0 + b2) h =
        ribbonRowAux (m := m) (base + 0) s b2 (by omega0)
      exact ribbonRowAux_congr (by omega0) (by omega0) s _ _
  | b1 + 1, b2, base, h => by
      have hSum : (b1 + 1) + b2 = (b1 + b2) + 1 := by omega0
      have hStep := ribbonRowAux_congr (m := m) rfl hSum s h
        (by omega0 : base + ((b1 + b2) + 1) ≤ m - 1)
      rw [hStep]
      change (⟨⟨base, by omega0⟩, s⟩ : Generator m) ::
          ribbonRowAux (m := m) (base + 1) s (b1 + b2) (by omega0) =
        (⟨⟨base, by omega0⟩, s⟩ : Generator m) ::
          (ribbonRowAux (m := m) (base + 1) s b1 (by omega0) ++
            ribbonRowAux (m := m) (base + (b1 + 1)) s b2 (by omega0))
      rw [ribbonRowAux_add s b1 b2 (base + 1) (by omega0)]
      exact congrArg (_ :: ·) (congrArg (_ ++ ·)
        (ribbonRowAux_congr (m := m) (by omega0) rfl s _ _))

private theorem rectBlock_zero_cols {m : Nat} (base : Nat) (s : CrossingSign) :
    ∀ (a : Nat) (h : base + a + 0 ≤ m), rectBlock m base s a 0 h = []
  | 0, _ => rfl
  | a + 1, h => rectBlock_zero_cols base s a (by omega0)

private theorem rectBlock_split_rows {m : Nat} (base : Nat) (s : CrossingSign) (a1 : Nat) :
    ∀ (a2 b : Nat) (h : base + (a1 + a2) + b ≤ m),
      rectBlock m base s (a1 + a2) b h =
        rectBlock m (base + a1) s a2 b (by omega0) ++ rectBlock m base s a1 b (by omega0)
  | 0, b, h => by
      change rectBlock m base s (a1 + 0) b h = rectBlock m base s a1 b (by omega0)
      exact rectBlock_congr rfl (Nat.add_zero a1) rfl s _ _
  | a2 + 1, b, h => by
      have hSum : a1 + (a2 + 1) = (a1 + a2) + 1 := by omega0
      rw [rectBlock_congr rfl hSum rfl s h (by omega0 : base + ((a1 + a2) + 1) + b ≤ m)]
      change ribbonRowAux (m := m) (base + (a1 + a2)) s b _ ++
          rectBlock m base s (a1 + a2) b (by omega0) =
        (ribbonRowAux (m := m) ((base + a1) + a2) s b _ ++
          rectBlock m (base + a1) s a2 b (by omega0)) ++
          rectBlock m base s a1 b (by omega0)
      rw [rectBlock_split_rows base s a1 a2 b (by omega0), Append.append_assoc]
      exact congrArg (· ++ _) (ribbonRowAux_congr (m := m) (by omega0) rfl s _ _)

private theorem rectBlock_split_cols {m : Nat} (base : Nat) (s : CrossingSign) :
    ∀ (a b1 b2 : Nat) (h : base + a + (b1 + b2) ≤ m),
      Artin.Equivalent
        (rectBlock m base s a (b1 + b2) h)
        (rectBlock m base s a b1 (by omega0) ++ rectBlock m (base + b1) s a b2 (by omega0))
  | 0, _, _, _ => Artin.Equivalent.refl []
  | a + 1, b1, b2, h => by
      change Artin.Equivalent
        (ribbonRowAux (m := m) (base + a) s (b1 + b2) (by omega0) ++
          rectBlock m base s a (b1 + b2) (by omega0))
        ((ribbonRowAux (m := m) (base + a) s b1 (by omega0) ++
          rectBlock m base s a b1 (by omega0)) ++
         (ribbonRowAux (m := m) (base + b1 + a) s b2 (by omega0) ++
          rectBlock m (base + b1) s a b2 (by omega0)))
      rw [ribbonRowAux_add (m := m) s b1 b2 (base + a) (by omega0)]
      have ih := rectBlock_split_cols (m := m) base s a b1 b2 (by omega0)
      have hStep1 : Artin.Equivalent
          ((ribbonRowAux (m := m) (base + a) s b1 (by omega0) ++
              ribbonRowAux (m := m) (base + a + b1) s b2 (by omega0)) ++
            rectBlock m base s a (b1 + b2) (by omega0))
          (ribbonRowAux (m := m) (base + a) s b1 (by omega0) ++
            ((ribbonRowAux (m := m) (base + a + b1) s b2 (by omega0) ++
              rectBlock m base s a b1 (by omega0)) ++
              rectBlock m (base + b1) s a b2 (by omega0))) := by
        rw [Append.append_assoc, Append.append_assoc]
        exact (ih.append_left _).append_left _
      have hFar : Artin.Equivalent
          (ribbonRowAux (m := m) (base + a + b1) s b2 (by omega0) ++
            rectBlock m base s a b1 (by omega0))
          (rectBlock m base s a b1 (by omega0) ++
            ribbonRowAux (m := m) (base + a + b1) s b2 (by omega0)) :=
        word_far_comm _ _ (fun g hg h' hh' => by
          have ⟨hg1, _⟩ := mem_ribbonRowAux (m := m) s b2 (base + a + b1) (by omega0) g hg
          have ⟨_, hh2⟩ := mem_rectBlock (m := m) base s a b1 (by omega0) h' hh'
          exact Or.inr (by omega0))
      have hStep2 : Artin.Equivalent
          (ribbonRowAux (m := m) (base + a) s b1 (by omega0) ++
            ((ribbonRowAux (m := m) (base + a + b1) s b2 (by omega0) ++
              rectBlock m base s a b1 (by omega0)) ++
              rectBlock m (base + b1) s a b2 (by omega0)))
          ((ribbonRowAux (m := m) (base + a) s b1 (by omega0) ++
              rectBlock m base s a b1 (by omega0)) ++
           (ribbonRowAux (m := m) (base + b1 + a) s b2 (by omega0) ++
              rectBlock m (base + b1) s a b2 (by omega0))) := by
        have hEqRow : ribbonRowAux (m := m) (base + a + b1) s b2
              (by omega0 : base + a + b1 + b2 ≤ m - 1) =
            ribbonRowAux (m := m) (base + b1 + a) s b2 (by omega0) :=
          ribbonRowAux_congr (m := m) (by omega0) rfl s _ _
        have hInner := (hFar.append_right (rectBlock m (base + b1) s a b2 (by omega0))).append_left
          (ribbonRowAux (m := m) (base + a) s b1 (by omega0))
        have hEqR : ribbonRowAux (m := m) (base + a) s b1 (by omega0) ++
              ((rectBlock m base s a b1 (by omega0) ++
                ribbonRowAux (m := m) (base + a + b1) s b2 (by omega0)) ++
                rectBlock m (base + b1) s a b2 (by omega0)) =
            (ribbonRowAux (m := m) (base + a) s b1 (by omega0) ++
              rectBlock m base s a b1 (by omega0)) ++
            (ribbonRowAux (m := m) (base + b1 + a) s b2 (by omega0) ++
              rectBlock m (base + b1) s a b2 (by omega0)) := by
          rw [hEqRow, Append.append_assoc, Append.append_assoc]
        rw [hEqR] at hInner
        exact hInner
      exact Artin.Equivalent.trans hStep1 hStep2

private theorem rectBlock_one_col_inverse {m : Nat} (s : CrossingSign) :
    ∀ (b base : Nat) (h1 : base + b + 1 ≤ m) (h2 : base + 1 + b ≤ m),
      (rectBlock m base s.reverse b 1 h1).inverse = rectBlock m base s 1 b h2
  | 0, base, _, _ => rfl
  | b + 1, base, h1, h2 => by
      change (ribbonRowAux (m := m) (base + b) s.reverse 1 (by omega0) ++
          rectBlock m base s.reverse b 1 (by omega0)).inverse =
        ribbonRowAux (m := m) base s (b + 1) (by omega0) ++ []
      rw [Word.inverse_append, Append.append_nil,
          rectBlock_one_col_inverse s b base (by omega0) (by omega0)]
      have hRow : ribbonRowAux (m := m) base s (b + 1) (by omega0 : base + (b + 1) ≤ m - 1) =
          ribbonRowAux (m := m) base s b (by omega0) ++
            ribbonRowAux (m := m) (base + b) s 1 (by omega0) :=
        ribbonRowAux_add (m := m) s b 1 base (by omega0)
      rw [hRow]
      change rectBlock m base s 1 b (by omega0) ++ [⟨⟨base + b, _⟩, s.reverse.reverse⟩] = _
      have hSign : s.reverse.reverse = s := by cases s <;> rfl
      rw [hSign]
      change (ribbonRowAux (m := m) base s b (by omega0) ++ []) ++ [⟨⟨base + b, _⟩, s⟩] = _
      rw [Append.append_nil]
      rfl

private theorem inverse_append_local {m : Nat} (w : Word m) :
    Artin.Equivalent (w.inverse ++ w) [] := by
  have h := Artin.Equivalent.append_inverse w.inverse
  rw [Word.inverse_inverse] at h
  exact h

private theorem inverse_artin_local {m : Nat} {w₁ w₂ : Word m} (hEq : Artin.Equivalent w₁ w₂) :
    Artin.Equivalent w₁.inverse w₂.inverse := by
  have hL : Artin.Equivalent (w₁.inverse ++ w₂) [] :=
    Artin.Equivalent.trans (hEq.symm.append_left w₁.inverse) (inverse_append_local w₁)
  have h1 : Artin.Equivalent w₁.inverse (w₁.inverse ++ (w₂ ++ w₂.inverse)) :=
    Artin.Equivalent.symm
      (Artin.Equivalent.trans ((Artin.Equivalent.append_inverse w₂).append_left w₁.inverse)
        (by rw [Append.append_nil]; exact Artin.Equivalent.refl _))
  have h2 : Artin.Equivalent (w₁.inverse ++ (w₂ ++ w₂.inverse))
      ((w₁.inverse ++ w₂) ++ w₂.inverse) := by
    rw [Append.append_assoc]; exact Artin.Equivalent.refl _
  have h3 : Artin.Equivalent ((w₁.inverse ++ w₂) ++ w₂.inverse) w₂.inverse :=
    hL.append_right w₂.inverse
  exact Artin.Equivalent.trans h1 (Artin.Equivalent.trans h2 h3)

private theorem rectBlock_eq_inverse_transpose {m : Nat} (s : CrossingSign) :
    ∀ (a b base : Nat) (h1 : base + a + b ≤ m) (h2 : base + b + a ≤ m),
      Artin.Equivalent (rectBlock m base s a b h1) (rectBlock m base s.reverse b a h2).inverse
  | 0, b, base, _, h2 => by
      rw [rectBlock_zero_cols base s.reverse b h2]; exact Artin.Equivalent.refl []
  | a + 1, b, base, h1, h2 => by
      have hSplit : Artin.Equivalent
          (rectBlock m base s.reverse b (a + 1) h2)
          (rectBlock m base s.reverse b a (by omega0) ++
            rectBlock m (base + a) s.reverse b 1 (by omega0)) :=
        rectBlock_split_cols base s.reverse b a 1 h2
      have hInv := inverse_artin_local hSplit
      rw [Word.inverse_append, rectBlock_one_col_inverse s b (base + a) (by omega0) (by omega0)] at hInv
      have ih := rectBlock_eq_inverse_transpose (m := m) s a b base (by omega0) (by omega0)
      have hRow : rectBlock m (base + a) s 1 b (by omega0) =
          ribbonRowAux (m := m) (base + a) s b (by omega0) := by
        change ribbonRowAux (m := m) (base + a + 0) s b _ ++ [] = _
        rw [Append.append_nil]
        exact ribbonRowAux_congr (m := m) (Nat.add_zero _) rfl s _ _
      rw [hRow] at hInv
      exact Artin.Equivalent.trans (ih.append_left _) hInv.symm

/-- Cancellation law for `cableGenerator p`: `cableGenerator p g ++ cableGenerator p g.reverse ≡ []`. -/
theorem cableGenerator_cancel {n : Nat} (p : Nat) (g : Generator n) :
    Artin.Equivalent (cableGenerator p g ++ cableGenerator p g.reverse) [] := by
  have hRect : p * g.index.val + p + p ≤ p * n := by
    have hIdx : g.index.val + 1 < n := by
      have := g.index.isLt
      cases n with
      | zero => exact Fin.elim0 g.index
      | succ n' => omega0
    have hMul : p * (g.index.val + 2) ≤ p * n := Nat.mul_le_mul_left p (by omega0)
    rw [Nat.mul_succ, Nat.mul_succ] at hMul
    exact hMul
  have hG : cableGenerator p g = rectBlock (p * n) (p * g.index.val) g.sign p p hRect :=
    ribbonBlockAux_eq_rectBlock p g p (Nat.le_refl p) hRect
  have hRev : cableGenerator p g.reverse =
      rectBlock (p * n) (p * g.index.val) g.sign.reverse p p hRect :=
    ribbonBlockAux_eq_rectBlock p g.reverse p (Nat.le_refl p) hRect
  rw [hG, hRev]
  exact Artin.Equivalent.trans
    ((rectBlock_eq_inverse_transpose g.sign p p (p * g.index.val) hRect hRect).append_right _)
    (inverse_append_local _)

/-- Far-commutativity law for `cableGenerator p`. -/
theorem cableGenerator_far {n : Nat} (p : Nat) (g₁ g₂ : Generator n)
    (hFar : g₁.index.val + 1 < g₂.index.val ∨ g₂.index.val + 1 < g₁.index.val) :
    Artin.Equivalent (cableGenerator p g₁ ++ cableGenerator p g₂)
      (cableGenerator p g₂ ++ cableGenerator p g₁) := by
  have hRect1 : p * g₁.index.val + p + p ≤ p * n := by
    have hIdx : g₁.index.val + 1 < n := by
      have := g₁.index.isLt; cases n with | zero => exact Fin.elim0 g₁.index | succ _ => omega0
    have hMul := Nat.mul_le_mul_left p (show g₁.index.val + 2 ≤ n by omega0)
    rw [Nat.mul_succ, Nat.mul_succ] at hMul; exact hMul
  have hRect2 : p * g₂.index.val + p + p ≤ p * n := by
    have hIdx : g₂.index.val + 1 < n := by
      have := g₂.index.isLt; cases n with | zero => exact Fin.elim0 g₂.index | succ _ => omega0
    have hMul := Nat.mul_le_mul_left p (show g₂.index.val + 2 ≤ n by omega0)
    rw [Nat.mul_succ, Nat.mul_succ] at hMul; exact hMul
  change Artin.Equivalent
    (ribbonBlockAux p g₁ p (Nat.le_refl p) ++ ribbonBlockAux p g₂ p (Nat.le_refl p))
    (ribbonBlockAux p g₂ p (Nat.le_refl p) ++ ribbonBlockAux p g₁ p (Nat.le_refl p))
  rw [ribbonBlockAux_eq_rectBlock p g₁ p (Nat.le_refl p) hRect1,
      ribbonBlockAux_eq_rectBlock p g₂ p (Nat.le_refl p) hRect2]
  refine word_far_comm _ _ (fun a ha b hb => ?_)
  have ⟨ha1, ha2⟩ := mem_rectBlock (p * g₁.index.val) g₁.sign p p hRect1 a ha
  have ⟨hb1, hb2⟩ := mem_rectBlock (p * g₂.index.val) g₂.sign p p hRect2 b hb
  rcases hFar with h12 | h21
  · have hMul := Nat.mul_le_mul_left p (show g₁.index.val + 2 ≤ g₂.index.val by omega0)
    rw [Nat.mul_succ, Nat.mul_succ] at hMul
    exact Or.inl (by omega0)
  · have hMul := Nat.mul_le_mul_left p (show g₂.index.val + 2 ≤ g₁.index.val by omega0)
    rw [Nat.mul_succ, Nat.mul_succ] at hMul
    exact Or.inr (by omega0)

/-- Stage 1 of ribbon Yang–Baxter: widths `(1, 1, c)` for arbitrary `c : Nat`. -/
private theorem rectBlock_yb_1_1 {m : Nat} (s : CrossingSign) :
    ∀ (c k : Nat) (h : k + 1 + 1 + c ≤ m),
      Artin.Equivalent
        (rectBlock m k s 1 1 (by omega0) ++ rectBlock m (k + 1) s 1 c (by omega0) ++
          rectBlock m k s 1 c (by omega0))
        (rectBlock m (k + 1) s 1 c (by omega0) ++ rectBlock m k s 1 c (by omega0) ++
          rectBlock m (k + c) s 1 1 (by omega0))
  | 0, k, _ => by
      change Artin.Equivalent
        (rectBlock m k s 1 1 _ ++ [] ++ []) ([] ++ [] ++ rectBlock m (k + 0) s 1 1 _)
      rw [Append.append_nil, Append.append_nil, List.nil_append, List.nil_append]
      rw [rectBlock_congr (Nat.add_zero k).symm rfl rfl s _ _]
      exact Artin.Equivalent.refl _
  | c + 1, k, h => by
      have hS1 := rectBlock_split_cols (m := m) (k + 1) s 1 c 1 (by omega0 : k + 1 + 1 + (c + 1) ≤ m)
      have hS2 := rectBlock_split_cols (m := m) k s 1 c 1 (by omega0 : k + 1 + (c + 1) ≤ m)
      let A := rectBlock m k s 1 1 (by omega0 : k + 1 + 1 ≤ m)
      let B := rectBlock m (k + 1) s 1 c (by omega0 : k + 1 + 1 + c ≤ m)
      let B1 := rectBlock m (k + 1 + c) s 1 1 (by omega0 : k + 1 + c + 1 + 1 ≤ m)
      let C := rectBlock m k s 1 c (by omega0 : k + 1 + c ≤ m)
      let C1 := rectBlock m (k + c) s 1 1 (by omega0 : k + c + 1 + 1 ≤ m)
      have hLHS : Artin.Equivalent
          (A ++ rectBlock m (k + 1) s 1 (c + 1) (by omega0) ++
            rectBlock m k s 1 (c + 1) (by omega0))
          ((A ++ B ++ C) ++ (B1 ++ C1)) := by
        have h1 : Artin.Equivalent
            (A ++ rectBlock m (k + 1) s 1 (c + 1) (by omega0) ++
              rectBlock m k s 1 (c + 1) (by omega0))
            (A ++ (B ++ B1) ++ (C ++ C1)) :=
          Artin.Equivalent.trans
            ((hS1.append_left A).append_right _)
            (hS2.append_left _)
        have hFarB1C : Artin.Equivalent (B1 ++ C) (C ++ B1) :=
          word_far_comm B1 C (fun g hg h' hh' => by
            have ⟨hg1, _⟩ := mem_rectBlock (m := m) (k + 1 + c) s 1 1 _ g hg
            have ⟨_, hh2⟩ := mem_rectBlock (m := m) k s 1 c _ h' hh'
            exact Or.inr (by omega0))
        have h2 : Artin.Equivalent (A ++ (B ++ B1) ++ (C ++ C1))
            ((A ++ B ++ C) ++ (B1 ++ C1)) := by
          have hAssoc1 : A ++ (B ++ B1) ++ (C ++ C1) = (A ++ B) ++ (B1 ++ C) ++ C1 := by
            rw [← Append.append_assoc A B B1, Append.append_assoc (A ++ B) B1 (C ++ C1),
                ← Append.append_assoc B1 C C1, ← Append.append_assoc (A ++ B) (B1 ++ C) C1]
          have hAssoc2 : (A ++ B) ++ (C ++ B1) ++ C1 = (A ++ B ++ C) ++ (B1 ++ C1) := by
            rw [Append.append_assoc (A ++ B) (C ++ B1) C1, Append.append_assoc C B1 C1,
                ← Append.append_assoc (A ++ B) C (B1 ++ C1)]
          rw [hAssoc1, ← hAssoc2]
          exact (hFarB1C.append_left (A ++ B)).append_right C1
        exact Artin.Equivalent.trans h1 h2
      have ih := rectBlock_yb_1_1 (m := m) s c k (by omega0)
      have hMid : Artin.Equivalent ((A ++ B ++ C) ++ (B1 ++ C1))
          ((B ++ C) ++ (C1 ++ B1 ++ C1)) := by
        have h1 := ih.append_right (B1 ++ C1)
        have hAssoc : (B ++ C ++ C1) ++ (B1 ++ C1) = (B ++ C) ++ (C1 ++ B1 ++ C1) := by
          rw [Append.append_assoc (B ++ C) C1 (B1 ++ C1), ← Append.append_assoc C1 B1 C1]
        rw [hAssoc] at h1
        exact h1
      have hBraid : Artin.Equivalent (C1 ++ B1 ++ C1) (B1 ++ C1 ++ B1) := by
        let idx : Fin (m - 2) := ⟨k + c, by omega0⟩
        have hC1Eq : C1 = [Artin.Generator.lower idx s] := by
          change ribbonRowAux (m := m) (k + c + 0) s 1 _ ++ [] = _
          rw [Append.append_nil]
          exact congrArg (fun x => [Generator.mk x s]) (Fin.ext (Nat.add_zero _))
        have hB1Eq : B1 = [Artin.Generator.upper idx s] := by
          change ribbonRowAux (m := m) (k + 1 + c + 0) s 1 _ ++ [] = _
          rw [Append.append_nil]
          exact congrArg (fun x => [Generator.mk x s])
            (Fin.ext (show k + 1 + c + 0 = k + c + 1 by omega0))
        rw [hC1Eq, hB1Eq]
        exact Artin.Equivalent.step (Artin.Rewrite.artin [] [] idx s)
      have hRHS : Artin.Equivalent ((B ++ C) ++ (B1 ++ C1 ++ B1))
          (rectBlock m (k + 1) s 1 (c + 1) (by omega0) ++ rectBlock m k s 1 (c + 1) (by omega0) ++
            rectBlock m (k + (c + 1)) s 1 1 (by omega0)) := by
        have hFarCB1 : Artin.Equivalent (C ++ B1) (B1 ++ C) :=
          word_far_comm C B1 (fun g hg h' hh' => by
            have ⟨_, hg2⟩ := mem_rectBlock (m := m) k s 1 c _ g hg
            have ⟨hh1, _⟩ := mem_rectBlock (m := m) (k + 1 + c) s 1 1 _ h' hh'
            exact Or.inl (by omega0))
        have h1 : Artin.Equivalent ((B ++ C) ++ (B1 ++ C1 ++ B1))
            (((B ++ B1) ++ (C ++ C1)) ++ B1) := by
          have hAssoc1 : (B ++ C) ++ (B1 ++ C1 ++ B1) = B ++ (C ++ B1) ++ (C1 ++ B1) := by
            rw [Append.append_assoc B C (B1 ++ C1 ++ B1), Append.append_assoc B1 C1 B1,
                ← Append.append_assoc C B1 (C1 ++ B1), ← Append.append_assoc B (C ++ B1) (C1 ++ B1)]
          have hAssoc2 : B ++ (B1 ++ C) ++ (C1 ++ B1) = ((B ++ B1) ++ (C ++ C1)) ++ B1 := by
            rw [← Append.append_assoc B B1 C, Append.append_assoc (B ++ B1) C (C1 ++ B1),
                ← Append.append_assoc C C1 B1, ← Append.append_assoc (B ++ B1) (C ++ C1) B1]
          rw [hAssoc1, ← hAssoc2]
          exact (hFarCB1.append_left B).append_right (C1 ++ B1)
        have hB1Last : B1 = rectBlock m (k + (c + 1)) s 1 1 (by omega0) :=
          rectBlock_congr (by omega0) rfl rfl s _ _
        have h2 : Artin.Equivalent (((B ++ B1) ++ (C ++ C1)) ++ B1)
            (rectBlock m (k + 1) s 1 (c + 1) (by omega0) ++
              rectBlock m k s 1 (c + 1) (by omega0) ++
              rectBlock m (k + (c + 1)) s 1 1 (by omega0)) := by
          rw [← hB1Last]
          exact (Artin.Equivalent.trans (hS1.symm.append_right (C ++ C1))
            (hS2.symm.append_left _)).append_right B1
        exact Artin.Equivalent.trans h1 h2
      exact Artin.Equivalent.trans hLHS
        (Artin.Equivalent.trans hMid
          (Artin.Equivalent.trans (hBraid.append_left (B ++ C)) hRHS))

/-- Stage 2 of ribbon Yang–Baxter: widths `(1, b, c)` for arbitrary `b, c : Nat`. -/
private theorem rectBlock_yb_1 {m : Nat} (s : CrossingSign) :
    ∀ (b c k : Nat) (h : k + 1 + b + c ≤ m),
      Artin.Equivalent
        (rectBlock m k s 1 b (by omega0) ++ rectBlock m (k + b) s 1 c (by omega0) ++
          rectBlock m k s b c (by omega0))
        (rectBlock m (k + 1) s b c (by omega0) ++ rectBlock m k s 1 c (by omega0) ++
          rectBlock m (k + c) s 1 b (by omega0))
  | 0, c, k, _ => by
      change Artin.Equivalent
        (rectBlock m k s 1 0 _ ++ rectBlock m (k + 0) s 1 c _ ++ [])
        ([] ++ rectBlock m k s 1 c _ ++ rectBlock m (k + c) s 1 0 _)
      rw [rectBlock_zero_cols, rectBlock_zero_cols, List.nil_append, List.nil_append,
          Append.append_nil, Append.append_nil]
      rw [rectBlock_congr (Nat.add_zero k) rfl rfl s _ _]
      exact Artin.Equivalent.refl _
  | b + 1, c, k, h => by
      have hS1 := rectBlock_split_cols (m := m) k s 1 b 1 (by omega0 : k + 1 + (b + 1) ≤ m)
      have hS2 := rectBlock_split_rows (m := m) k s b 1 c (by omega0 : k + (b + 1) + c ≤ m)
      have hS3 := rectBlock_split_rows (m := m) (k + 1) s b 1 c (by omega0 : k + 1 + (b + 1) + c ≤ m)
      have hS4 := rectBlock_split_cols (m := m) (k + c) s 1 b 1 (by omega0 : k + c + 1 + (b + 1) ≤ m)
      let X1 := rectBlock m k s 1 b (by omega0 : k + 1 + b ≤ m)
      let X2 := rectBlock m (k + b) s 1 1 (by omega0 : k + b + 1 + 1 ≤ m)
      let Y := rectBlock m (k + (b + 1)) s 1 c (by omega0 : k + (b + 1) + 1 + c ≤ m)
      let Z1 := rectBlock m (k + b) s 1 c (by omega0 : k + b + 1 + c ≤ m)
      let Z2 := rectBlock m k s b c (by omega0 : k + b + c ≤ m)
      let W1 := rectBlock m (k + 1 + b) s 1 c (by omega0 : k + 1 + b + 1 + c ≤ m)
      let W2 := rectBlock m (k + 1) s b c (by omega0 : k + 1 + b + c ≤ m)
      let U := rectBlock m k s 1 c (by omega0 : k + 1 + c ≤ m)
      let V1 := rectBlock m (k + c) s 1 b (by omega0 : k + c + 1 + b ≤ m)
      let V2 := rectBlock m (k + c + b) s 1 1 (by omega0 : k + c + b + 1 + 1 ≤ m)
      have hYW1 : Y = W1 := rectBlock_congr (by omega0) rfl rfl s _ _
      have hStep1 : Artin.Equivalent
          (rectBlock m k s 1 (b + 1) (by omega0) ++ Y ++ rectBlock m k s (b + 1) c (by omega0))
          (X1 ++ (X2 ++ Y ++ Z1) ++ Z2) := by
        rw [hS2]
        have h1 := hS1.append_right (Y ++ (Z1 ++ Z2))
        have hAssoc : (X1 ++ X2) ++ (Y ++ (Z1 ++ Z2)) = X1 ++ (X2 ++ Y ++ Z1) ++ Z2 := by
          rw [Append.append_assoc X1 X2 (Y ++ (Z1 ++ Z2)), ← Append.append_assoc X2 Y (Z1 ++ Z2),
              ← Append.append_assoc (X2 ++ Y) Z1 Z2, ← Append.append_assoc X1 (X2 ++ Y ++ Z1) Z2]
        have hAssocL : rectBlock m k s 1 (b + 1) (by omega0) ++ Y ++ (Z1 ++ Z2) =
            rectBlock m k s 1 (b + 1) (by omega0) ++ (Y ++ (Z1 ++ Z2)) := Append.append_assoc _ _ _
        rw [hAssocL, ← hAssoc]
        exact h1
      have hYB1 : Artin.Equivalent (X2 ++ Y ++ Z1) (W1 ++ Z1 ++ V2) := by
        have h := rectBlock_yb_1_1 (m := m) s c (k + b) (by omega0)
        have h1 : rectBlock m (k + b + 1) s 1 c (by omega0) = W1 :=
          rectBlock_congr (by omega0) rfl rfl s _ _
        have h2 : rectBlock m (k + b + c) s 1 1 (by omega0) = V2 :=
          rectBlock_congr (by omega0) rfl rfl s _ _
        rw [h1, h2] at h
        rw [hYW1]
        exact h
      have hFarX1W1 : Artin.Equivalent (X1 ++ W1) (W1 ++ X1) :=
        word_far_comm X1 W1 (fun g hg h' hh' => by
          have ⟨_, hg2⟩ := mem_rectBlock (m := m) k s 1 b _ g hg
          have ⟨hh1, _⟩ := mem_rectBlock (m := m) (k + 1 + b) s 1 c _ h' hh'
          exact Or.inl (by omega0))
      have hFarV2Z2 : Artin.Equivalent (V2 ++ Z2) (Z2 ++ V2) :=
        word_far_comm V2 Z2 (fun g hg h' hh' => by
          have ⟨hg1, _⟩ := mem_rectBlock (m := m) (k + c + b) s 1 1 _ g hg
          have ⟨_, hh2⟩ := mem_rectBlock (m := m) k s b c _ h' hh'
          exact Or.inr (by omega0))
      have hStep2 : Artin.Equivalent (X1 ++ (W1 ++ Z1 ++ V2) ++ Z2)
          (W1 ++ (X1 ++ Z1 ++ Z2) ++ V2) := by
        have hA1 : X1 ++ (W1 ++ Z1 ++ V2) ++ Z2 = (X1 ++ W1) ++ Z1 ++ (V2 ++ Z2) := by
          rw [Append.append_assoc X1 (W1 ++ Z1 ++ V2) Z2, Append.append_assoc (W1 ++ Z1) V2 Z2,
              ← Append.append_assoc X1 (W1 ++ Z1) (V2 ++ Z2),
              ← Append.append_assoc X1 W1 Z1]
        have hA2 : (W1 ++ X1) ++ Z1 ++ (Z2 ++ V2) = W1 ++ (X1 ++ Z1 ++ Z2) ++ V2 := by
          rw [Append.append_assoc (W1 ++ X1) Z1 (Z2 ++ V2), ← Append.append_assoc Z1 Z2 V2,
              Append.append_assoc W1 X1 ((Z1 ++ Z2) ++ V2),
              ← Append.append_assoc X1 (Z1 ++ Z2) V2, ← Append.append_assoc X1 Z1 Z2,
              ← Append.append_assoc W1 (X1 ++ Z1 ++ Z2) V2]
        rw [hA1, ← hA2]
        exact Artin.Equivalent.trans
          ((hFarX1W1.append_right Z1).append_right (V2 ++ Z2))
          (hFarV2Z2.append_left ((W1 ++ X1) ++ Z1))
      have ih := rectBlock_yb_1 (m := m) s b c k (by omega0)
      have hStep3 : Artin.Equivalent (W1 ++ (W2 ++ U ++ V1) ++ V2)
          (rectBlock m (k + 1) s (b + 1) c (by omega0) ++ U ++
            rectBlock m (k + c) s 1 (b + 1) (by omega0)) := by
        rw [hS3]
        have hA1 : W1 ++ (W2 ++ U ++ V1) ++ V2 = ((W1 ++ W2) ++ U) ++ (V1 ++ V2) := by
          rw [← Append.append_assoc W1 (W2 ++ U) V1, ← Append.append_assoc W1 W2 U,
              Append.append_assoc ((W1 ++ W2) ++ U) V1 V2]
        rw [hA1]
        exact hS4.symm.append_left ((W1 ++ W2) ++ U)
      exact Artin.Equivalent.trans hStep1
        (Artin.Equivalent.trans ((hYB1.append_left X1).append_right Z2)
          (Artin.Equivalent.trans hStep2
            (Artin.Equivalent.trans ((ih.append_left W1).append_right V2) hStep3)))

/-- **General Ribbon Yang–Baxter Theorem**: for arbitrary ribbon widths `a, b, c : Nat` and
crossing sign `s`, sliding ribbon `a` past `b` then `c` then `b` past `c` is Artin-equivalent to
sliding `b` past `c` then `a` past `c` then `a` past `b`. -/
private theorem rectBlock_yb {m : Nat} (s : CrossingSign) :
    ∀ (a b c k : Nat) (h : k + a + b + c ≤ m),
      Artin.Equivalent
        (rectBlock m k s a b (by omega0) ++ rectBlock m (k + b) s a c (by omega0) ++
          rectBlock m k s b c (by omega0))
        (rectBlock m (k + a) s b c (by omega0) ++ rectBlock m k s a c (by omega0) ++
          rectBlock m (k + c) s a b (by omega0))
  | 0, b, c, k, _ => by
      change Artin.Equivalent ([] ++ [] ++ rectBlock m k s b c _)
        (rectBlock m (k + 0) s b c _ ++ [] ++ [])
      rw [List.nil_append, List.nil_append, Append.append_nil, Append.append_nil]
      rw [rectBlock_congr (Nat.add_zero k).symm rfl rfl s _ _]
      exact Artin.Equivalent.refl _
  | a + 1, b, c, k, h => by
      have hS1 := rectBlock_split_rows (m := m) k s a 1 b (by omega0 : k + (a + 1) + b ≤ m)
      have hS2 := rectBlock_split_rows (m := m) (k + b) s a 1 c (by omega0 : k + b + (a + 1) + c ≤ m)
      have hS3 := rectBlock_split_rows (m := m) k s a 1 c (by omega0 : k + (a + 1) + c ≤ m)
      have hS4 := rectBlock_split_rows (m := m) (k + c) s a 1 b (by omega0 : k + c + (a + 1) + b ≤ m)
      let A1 := rectBlock m (k + a) s 1 b (by omega0 : k + a + 1 + b ≤ m)
      let A2 := rectBlock m k s a b (by omega0 : k + a + b ≤ m)
      let B1 := rectBlock m (k + b + a) s 1 c (by omega0 : k + b + a + 1 + c ≤ m)
      let B2 := rectBlock m (k + b) s a c (by omega0 : k + b + a + c ≤ m)
      let C := rectBlock m k s b c (by omega0 : k + b + c ≤ m)
      let D := rectBlock m (k + (a + 1)) s b c (by omega0 : k + (a + 1) + b + c ≤ m)
      let E1 := rectBlock m (k + a) s 1 c (by omega0 : k + a + 1 + c ≤ m)
      let E2 := rectBlock m k s a c (by omega0 : k + a + c ≤ m)
      let F1 := rectBlock m (k + c + a) s 1 b (by omega0 : k + c + a + 1 + b ≤ m)
      let F2 := rectBlock m (k + c) s a b (by omega0 : k + c + a + b ≤ m)
      have hFarA2B1 : Artin.Equivalent (A2 ++ B1) (B1 ++ A2) :=
        word_far_comm A2 B1 (fun g hg h' hh' => by
          have ⟨_, hg2⟩ := mem_rectBlock (m := m) k s a b _ g hg
          have ⟨hh1, _⟩ := mem_rectBlock (m := m) (k + b + a) s 1 c _ h' hh'
          exact Or.inl (by omega0))
      have hFarE2F1 : Artin.Equivalent (E2 ++ F1) (F1 ++ E2) :=
        word_far_comm E2 F1 (fun g hg h' hh' => by
          have ⟨_, hg2⟩ := mem_rectBlock (m := m) k s a c _ g hg
          have ⟨hh1, _⟩ := mem_rectBlock (m := m) (k + c + a) s 1 b _ h' hh'
          exact Or.inl (by omega0))
      have hStep1 : Artin.Equivalent
          (rectBlock m k s (a + 1) b (by omega0) ++ rectBlock m (k + b) s (a + 1) c (by omega0) ++ C)
          ((A1 ++ B1) ++ (A2 ++ B2 ++ C)) := by
        rw [hS1, hS2]
        have hA1 : (A1 ++ A2) ++ (B1 ++ B2) ++ C = A1 ++ (A2 ++ B1) ++ (B2 ++ C) := by
          rw [Append.append_assoc A1 A2 (B1 ++ B2), ← Append.append_assoc A2 B1 B2,
              Append.append_assoc A1 ((A2 ++ B1) ++ B2) C, Append.append_assoc (A2 ++ B1) B2 C,
              ← Append.append_assoc A1 (A2 ++ B1) (B2 ++ C)]
        have hA2 : A1 ++ (B1 ++ A2) ++ (B2 ++ C) = (A1 ++ B1) ++ (A2 ++ B2 ++ C) := by
          rw [← Append.append_assoc A1 B1 A2, Append.append_assoc (A1 ++ B1) A2 (B2 ++ C),
              ← Append.append_assoc A2 B2 C]
        rw [hA1, ← hA2]
        exact (hFarA2B1.append_left A1).append_right (B2 ++ C)
      have ih := rectBlock_yb (m := m) s a b c k (by omega0)
      let C' := rectBlock m (k + a) s b c (by omega0 : k + a + b + c ≤ m)
      have hYB1 : Artin.Equivalent (A1 ++ B1 ++ C') (D ++ E1 ++ F1) := by
        have h := rectBlock_yb_1 (m := m) s b c (k + a) (by omega0)
        have h1 : rectBlock m (k + a + b) s 1 c (by omega0) = B1 :=
          rectBlock_congr (by omega0) rfl rfl s _ _
        have h2 : rectBlock m (k + a + 1) s b c (by omega0) = D :=
          rectBlock_congr (by omega0) rfl rfl s _ _
        have h3 : rectBlock m (k + a + c) s 1 b (by omega0) = F1 :=
          rectBlock_congr (by omega0) rfl rfl s _ _
        rw [h1, h2, h3] at h
        exact h
      have hStep2 : Artin.Equivalent ((A1 ++ B1) ++ (C' ++ E2 ++ F2))
          ((D ++ E1 ++ F1) ++ (E2 ++ F2)) := by
        have hA1 : (A1 ++ B1) ++ (C' ++ E2 ++ F2) = (A1 ++ B1 ++ C') ++ (E2 ++ F2) := by
          rw [Append.append_assoc C' E2 F2, ← Append.append_assoc (A1 ++ B1) C' (E2 ++ F2)]
        rw [hA1]
        exact hYB1.append_right (E2 ++ F2)
      have hStep3 : Artin.Equivalent ((D ++ E1 ++ F1) ++ (E2 ++ F2))
          (D ++ rectBlock m k s (a + 1) c (by omega0) ++
            rectBlock m (k + c) s (a + 1) b (by omega0)) := by
        rw [hS3, hS4]
        have hA1 : (D ++ E1 ++ F1) ++ (E2 ++ F2) = (D ++ E1) ++ (F1 ++ E2) ++ F2 := by
          rw [Append.append_assoc (D ++ E1) F1 (E2 ++ F2), ← Append.append_assoc F1 E2 F2,
              ← Append.append_assoc (D ++ E1) (F1 ++ E2) F2]
        have hA2 : (D ++ E1) ++ (E2 ++ F1) ++ F2 = D ++ (E1 ++ E2) ++ (F1 ++ F2) := by
          rw [Append.append_assoc (D ++ E1) (E2 ++ F1) F2, Append.append_assoc E2 F1 F2,
              Append.append_assoc D E1 (E2 ++ (F1 ++ F2)), ← Append.append_assoc E1 E2 (F1 ++ F2),
              ← Append.append_assoc D (E1 ++ E2) (F1 ++ F2)]
        rw [hA1, ← hA2]
        exact (hFarE2F1.symm.append_left (D ++ E1)).append_right F2
      exact Artin.Equivalent.trans hStep1
        (Artin.Equivalent.trans (ih.append_left (A1 ++ B1))
          (Artin.Equivalent.trans hStep2 hStep3))

/-- Adjacent Artin braid relation for `cableGenerator p`. -/
theorem cableGenerator_artin {n : Nat} (p : Nat) (idx : Fin (n - 2)) (s : CrossingSign) :
    Artin.Equivalent
      (cableGenerator p (Artin.Generator.lower idx s) ++
        cableGenerator p (Artin.Generator.upper idx s) ++
        cableGenerator p (Artin.Generator.lower idx s))
      (cableGenerator p (Artin.Generator.upper idx s) ++
        cableGenerator p (Artin.Generator.lower idx s) ++
        cableGenerator p (Artin.Generator.upper idx s)) := by
  have hBound : p * idx.val + p + p + p ≤ p * n := by
    have hMul := Nat.mul_le_mul_left p (show idx.val + 3 ≤ n by have := idx.isLt; omega0)
    have hDist : p * (idx.val + 3) = p * idx.val + p + p + p := by
      rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ]
    omega0
  have hLo : cableGenerator p (Artin.Generator.lower idx s) =
      rectBlock (p * n) (p * idx.val) s p p (by omega0) :=
    ribbonBlockAux_eq_rectBlock p (Artin.Generator.lower idx s) p (Nat.le_refl p)
      (by change p * idx.val + p + p ≤ p * n; omega0)
  have hHi : cableGenerator p (Artin.Generator.upper idx s) =
      rectBlock (p * n) (p * idx.val + p) s p p (by omega0) := by
    have h1 := ribbonBlockAux_eq_rectBlock p (Artin.Generator.upper idx s) p (Nat.le_refl p)
      (by
        change p * (idx.val + 1) + p + p ≤ p * n
        rw [Nat.mul_succ]; omega0)
    exact h1.trans (rectBlock_congr (Nat.mul_succ p idx.val) rfl rfl s _ _)
  rw [hLo, hHi]
  exact rectBlock_yb s p p p (p * idx.val) hBound

/-- **Full Artin functoriality of `p`-strand cabling**: Artin-equivalent braid words remain
Artin-equivalent after parallel `p`-strand cabling for every `p : Nat`. -/
theorem cableWord_artin {n : Nat} (p : Nat) {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    Artin.Equivalent (cableWord p w₁) (cableWord p w₂) := by
  induction hEq with
  | refl _ => exact Artin.Equivalent.refl _
  | symm _ ih => exact Artin.Equivalent.symm ih
  | trans _ _ ih1 ih2 => exact Artin.Equivalent.trans ih1 ih2
  | step hStep =>
      cases hStep with
      | cancel pre suf g =>
          rw [cableWord_append, cableWord_append, cableWord_append]
          change Artin.Equivalent
            (cableWord p pre ++ (cableGenerator p g ++ (cableGenerator p g.reverse ++ [])) ++
              cableWord p suf)
            (cableWord p pre ++ cableWord p suf)
          rw [Append.append_nil]
          have hMid := (cableGenerator_cancel p g).append_left (cableWord p pre)
          rw [Append.append_nil] at hMid
          exact hMid.append_right (cableWord p suf)
      | far pre suf g₁ g₂ hFar =>
          rw [cableWord_append, cableWord_append, cableWord_append, cableWord_append]
          change Artin.Equivalent
            (cableWord p pre ++ (cableGenerator p g₁ ++ (cableGenerator p g₂ ++ [])) ++
              cableWord p suf)
            (cableWord p pre ++ (cableGenerator p g₂ ++ (cableGenerator p g₁ ++ [])) ++
              cableWord p suf)
          rw [Append.append_nil, Append.append_nil]
          exact ((cableGenerator_far p g₁ g₂ hFar).append_left (cableWord p pre)).append_right
            (cableWord p suf)
      | artin pre suf idx s =>
          rw [cableWord_append, cableWord_append, cableWord_append, cableWord_append]
          change Artin.Equivalent
            (cableWord p pre ++
              (cableGenerator p (Artin.Generator.lower idx s) ++
                (cableGenerator p (Artin.Generator.upper idx s) ++
                  (cableGenerator p (Artin.Generator.lower idx s) ++ []))) ++
              cableWord p suf)
            (cableWord p pre ++
              (cableGenerator p (Artin.Generator.upper idx s) ++
                (cableGenerator p (Artin.Generator.lower idx s) ++
                  (cableGenerator p (Artin.Generator.upper idx s) ++ []))) ++
              cableWord p suf)
          rw [Append.append_nil, Append.append_nil,
              ← Append.append_assoc (cableGenerator p (Artin.Generator.lower idx s)),
              ← Append.append_assoc (cableGenerator p (Artin.Generator.upper idx s))]
          exact ((cableGenerator_artin p idx s).append_left (cableWord p pre)).append_right
            (cableWord p suf)

end

end Purelib.Topology.Knot.Operations.Satellite
