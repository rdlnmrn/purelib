module

public import Purelib.Topology.Knot.Diagram.Basic
public import Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Fin.Cardinality
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Topology.Knot.Invariants.KauffmanBracket.SpanBound

/-!
# Bigraded Khovanov chain complex and signed Frobenius differential

Constructs canonical smoothing-state circle partitions, the bigraded Khovanov chain basis
`ChainBasis`, the signed cube-of-resolutions Frobenius differential `diffBasis` (`m` / `Δ`),
and proves exact circle-count correspondence (`stateCircleCount_eq_totalCircles`) and
universal differential bidegree `(+1, 0)` (`diffBasis_homDeg`, `diffBasis_bidegree`).
-/

namespace Purelib.Topology.Knot.Homology.Khovanov.ChainComplex

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.SpanBound

public section

/-! ## Smoothing state circles and canonical circle labeling -/

/-- Read bit `k` of a natural number bitmask `s`. -/
@[expose] def getBit (s k : Nat) : Bool :=
  (s / (2 ^ k)) % 2 = 1

/-- Set bit `k` of a bitmask `s` (when bit `k` is currently `0`). -/
@[expose] def setBit (s k : Nat) : Nat :=
  s + 2 ^ k

/-- Count the number of `1`-bits among positions `0 .. width - 1` of `s`. -/
@[expose] def popCountAux (s : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => popCountAux s k + if getBit s k then 1 else 0

/-- Convert a natural bitmask `s` into a state function `Fin c → Bool`. -/
@[expose] def maskToState {c : Nat} (s : Nat) : Fin c → Bool :=
  fun k => getBit s k.val

/-- Evaluate `edgeInvFwd` on half-edge index `h < 4 * D.crossings`. -/
@[expose] def edgeMate (D : LinkDiagram) (h : Fin (4 * D.crossings)) : Fin (4 * D.crossings) :=
  (edgeInv D).forward h

/-- Evaluate `smoothInvFwd` for bitmask state `s` on half-edge `h < 4 * D.crossings`. -/
@[expose] def smoothMate (D : LinkDiagram) (s : Nat) (h : Fin (4 * D.crossings)) :
    Fin (4 * D.crossings) :=
  smoothInvFwd D (maskToState s) h

/-- Traverse the single circle containing `start` under alternating `edgeMate` and
`smoothMate`, returning all visited half-edge indices (fuel bounded by `4 * D.crossings`). -/
@[expose] def traceCircle (D : LinkDiagram) (s : Nat) :
    Nat → Fin (4 * D.crossings) → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
      if acc.contains cur.val then acc
      else
        let next1 := edgeMate D cur
        let acc1 := if acc.contains next1.val then cur.val :: acc else next1.val :: cur.val :: acc
        let next2 := smoothMate D s next1
        traceCircle D s fuel next2 acc1

/-- Build the canonical list of circles (each a list of half-edge indices) for the crossing
part of `D` at smoothing bitmask `s`, ordered by smallest half-edge index. -/
@[expose] def buildCirclesAux (D : LinkDiagram) (s : Nat) :
    (k : Nat) → k ≤ 4 * D.crossings → List Nat → List (List Nat)
  | 0, _, _ => []
  | k + 1, hk, seen =>
      let idx := 4 * D.crossings - 1 - k
      have hIdx : idx < 4 * D.crossings := by omega0
      if seen.contains idx then
        buildCirclesAux D s k (Nat.le_of_succ_le hk) seen
      else
        let circ := traceCircle D s (4 * D.crossings + 1) ⟨idx, hIdx⟩ []
        circ :: buildCirclesAux D s k (Nat.le_of_succ_le hk) (circ ++ seen)

/-- Canonical list of crossing-adjacent circles of `D` at smoothing state bitmask `s`. -/
@[expose] def crossingCircles (D : LinkDiagram) (s : Nat) : List (List Nat) :=
  buildCirclesAux D s (4 * D.crossings) (Nat.le_refl _) []

/-- Total number of circles of `D` at smoothing state bitmask `s`, including `D.trivialCircles`. -/
@[expose] def stateCircleCount (D : LinkDiagram) (s : Nat) : Nat :=
  (crossingCircles D s).length + D.trivialCircles

/-- Find which circle index (`0 .. circles.length - 1`) contains half-edge `h`. -/
@[expose] def findCircleOf (h : Nat) : List (List Nat) → Nat
  | [] => 0
  | circ :: rest => if circ.contains h then 0 else findCircleOf h rest + 1

/-- Map circle `c` of state `s` to its target circle index in state `s'` (`s` with crossing
`idx` flipped from `0` to `1`). For a crossing circle `c`, uses its first half-edge; for a
trivial circle `c ≥ k`, shifts by `(k' - k)`. -/
@[expose] def mapCircleIndex (circs circs' : List (List Nat)) (c : Nat) : Nat :=
  match circs[c]? with
  | some (h :: _) => findCircleOf h circs'
  | _ =>
      if c ≥ circs.length then circs'.length + (c - circs.length)
      else 0

/-! ## Diagram crossing counts and Khovanov bigradings -/

/-- Count positive crossings of `D` among `0 .. k - 1`. -/
@[expose] def posCrossingsAux (D : LinkDiagram) : (k : Nat) → k ≤ D.crossings → Nat
  | 0, _ => 0
  | k + 1, hk =>
      posCrossingsAux D k (Nat.le_of_succ_le hk) +
        match D.signs ⟨k, hk⟩ with | .positive => 1 | .negative => 0

/-- Number of positive crossings `n_+` of `D`. -/
@[expose] def posCrossings (D : LinkDiagram) : Nat :=
  posCrossingsAux D D.crossings (Nat.le_refl _)

/-- Number of negative crossings `n_-` of `D`. -/
@[expose] def negCrossings (D : LinkDiagram) : Nat :=
  D.crossings - posCrossings D

/-- Homological (cohomological) grading `i(s) = |s| - n_-` of smoothing bitmask `s`. -/
@[expose] def homDeg (D : LinkDiagram) (s : Nat) : Int :=
  (popCountAux s D.crossings : Int) - (negCrossings D : Int)

/-- Quantum grading `j(s, mask) = (k - 2 w) + |s| + n_+ - 2 n_-` of basis element `(s, mask)`
given precomputed circle count `k = stateCircleCount D s`. -/
@[expose] def quantDegWithCount (D : LinkDiagram) (s k mask : Nat) : Int :=
  let w := popCountAux mask k
  let r := popCountAux s D.crossings
  let np := posCrossings D
  let nm := negCrossings D
  ((k : Int) - 2 * (w : Int)) + (r : Int) + (np : Int) - 2 * (nm : Int)

/-- Quantum grading `j(s, mask) = (k - 2 w) + |s| + n_+ - 2 n_-` of basis element `(s, mask)`
where `k = stateCircleCount D s` and `w = popCount mask` is the number of `v_- = X` labels. -/
@[expose] def quantDeg (D : LinkDiagram) (s mask : Nat) : Int :=
  quantDegWithCount D s (stateCircleCount D s) mask

/-! ## Basis enumeration and signed Frobenius differential -/

set_option genInjectivity false in
/-- Single basis generator `(state, labelMask)` of the Khovanov chain group `C^{i, j}(D)`. -/
structure ChainBasis where
  /-- Smoothing bitmask `0 ≤ state < 2^c`. -/
  state : Nat
  /-- Circle labeling bitmask `0 ≤ labelMask < 2^k` (`0 = v_+`, `1 = v_-`). -/
  labelMask : Nat

/-- Structural boolean equality on `ChainBasis`, exposed for kernel reduction. -/
@[expose] def ChainBasis.beq (a b : ChainBasis) : Bool :=
  a.state == b.state && a.labelMask == b.labelMask

/-- Enumerate all natural numbers `0 .. n - 1`. -/
@[expose] def natRangeAux : Nat → List Nat → List Nat
  | 0, acc => acc
  | k + 1, acc => natRangeAux k (k :: acc)

/-- List `[0, 1, ..., n - 1]`. -/
@[expose] def natRange (n : Nat) : List Nat :=
  natRangeAux n []

/-- Precomputed table of `crossingCircles D s` for every state `0 ≤ s < 2^D.crossings`. -/
@[expose] def buildCircleTable (D : LinkDiagram) : List (List (List Nat)) :=
  (natRange (2 ^ D.crossings)).map (crossingCircles D)

/-- Look up the precomputed crossing circles for state `s` in `tbl`. -/
@[expose] def lookupCircles (tbl : List (List (List Nat))) (s : Nat) : List (List Nat) :=
  match tbl[s]? with
  | some cs => cs
  | none => []

/-- Enumerate all basis elements `(s, mask)` of `C^{i, j}(D)` using precomputed circle table `tbl`. -/
@[expose] def basisAtTable (D : LinkDiagram) (tbl : List (List (List Nat))) (i j : Int) :
    List ChainBasis :=
  let numStates := 2 ^ D.crossings
  (natRange numStates).flatMap (fun s =>
    if homDeg D s = i then
      let k := (lookupCircles tbl s).length + D.trivialCircles
      (natRange (2 ^ k)).flatMap (fun mask =>
        if quantDegWithCount D s k mask = j then [⟨s, mask⟩] else [])
    else [])

/-- Enumerate all basis elements `(s, mask)` of `C^{i, j}(D)` at bigrading `(i, j)`. -/
@[expose] def basisAt (D : LinkDiagram) (i j : Int) : List ChainBasis :=
  basisAtTable D (buildCircleTable D) i j

/-- Build a label bitmask on `k'` circles from a list of `(circleIdx, isMinus)` pairs. -/
@[expose] def setMaskBit (mask c : Nat) (isMinus : Bool) : Nat :=
  if isMinus then mask + 2 ^ c else mask

/-- Transfer all unchanged circles' labels from `mask` (on `circs` + `D.trivialCircles`)
to `circs'` + `D.trivialCircles`, skipping the two active source circles `skip1, skip2`. -/
@[expose] def transferLabelsAux (circs circs' : List (List Nat))
    (skip1 skip2 : Nat) (mask : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | c + 1, acc =>
      let acc' :=
        if c = skip1 ∨ c = skip2 then acc
        else
          let target := mapCircleIndex circs circs' c
          setMaskBit acc target (getBit mask c)
      transferLabelsAux circs circs' skip1 skip2 mask c acc'

/-- Frobenius edge map `d_{s → s'}` using precomputed circle table `tbl`. -/
@[expose] def edgeMapTermsTable (D : LinkDiagram) (tbl : List (List (List Nat)))
    (idx : Nat) (b : ChainBasis) : List (ChainBasis × Int) :=
  if idx < D.crossings then
    if getBit b.state idx then []
    else
      let s := b.state
      let s' := setBit s idx
      let onesBefore := popCountAux s idx
      let sgn : Int := if onesBefore % 2 = 0 then 1 else -1
      let circs := lookupCircles tbl s
      let circs' := lookupCircles tbl s'
      let k := circs.length + D.trivialCircles
      let h0 := 4 * idx
      let h1 := 4 * idx + 1
      let u1 := findCircleOf h0 circs
      let u2 := findCircleOf h1 circs
      let v1 := findCircleOf h0 circs'
      let v2 := findCircleOf h1 circs'
      if u1 ≠ u2 then
        -- Merge: circles u1, u2 merge into v1 (= v2)
        let b1 := getBit b.labelMask u1
        let b2 := getBit b.labelMask u2
        if b1 && b2 then
          -- m(v_- ⊗ v_-) = 0
          []
        else
          let base := transferLabelsAux circs circs' u1 u2 b.labelMask k 0
          let outMask := setMaskBit base v1 (b1 || b2)
          [(⟨s', outMask⟩, sgn)]
      else
        -- Split: circle u1 (= u2) splits into v1 ≠ v2
        let b1 := getBit b.labelMask u1
        let base := transferLabelsAux circs circs' u1 u1 b.labelMask k 0
        if b1 then
          -- Δ(v_-) = v_- ⊗ v_-
          let outMask := setMaskBit (setMaskBit base v1 true) v2 true
          [(⟨s', outMask⟩, sgn)]
        else
          -- Δ(v_+) = v_+ ⊗ v_- + v_- ⊗ v_+
          let out1 := setMaskBit (setMaskBit base v1 false) v2 true
          let out2 := setMaskBit (setMaskBit base v1 true) v2 false
          [(⟨s', out1⟩, sgn), (⟨s', out2⟩, sgn)]
  else []

/-- Frobenius edge map `d_{s → s'}` (along crossing `idx` flipped from `0` to `1`) applied to
basis element `(s, mask)`, returning a list of `(targetBasis, sign ∈ {+1, -1})` terms. -/
@[expose] def edgeMapTerms (D : LinkDiagram) (idx : Nat) (b : ChainBasis) :
    List (ChainBasis × Int) :=
  edgeMapTermsTable D (buildCircleTable D) idx b

/-- Full differential `d(b)` using precomputed circle table `tbl`. -/
@[expose] def diffBasisTable (D : LinkDiagram) (tbl : List (List (List Nat)))
    (b : ChainBasis) : List (ChainBasis × Int) :=
  (natRange D.crossings).flatMap (fun idx => edgeMapTermsTable D tbl idx b)

/-- Full differential `d(b)` of a single basis element `b ∈ C^{i, j}(D)`, summing over all
crossings `idx` with `s(idx) = 0`. -/
@[expose] def diffBasis (D : LinkDiagram) (b : ChainBasis) : List (ChainBasis × Int) :=
  diffBasisTable D (buildCircleTable D) b

/-- Coefficient of target basis element `tgt` in a linear combination `terms`. -/
@[expose] def lookupCoeff (tgt : ChainBasis) : List (ChainBasis × Int) → Int
  | [] => 0
  | (b, c) :: rest => (if b.beq tgt then c else 0) + lookupCoeff tgt rest

/-- Integer differential matrix `D^{i, j}` using precomputed circle table `tbl`. -/
@[expose] def diffMatrixTable (D : LinkDiagram) (tbl : List (List (List Nat)))
    (i j : Int) : List (List Int) :=
  let src := basisAtTable D tbl i j
  let tgt := basisAtTable D tbl (i + 1) j
  if src.isEmpty || tgt.isEmpty then []
  else
    let srcImages := src.map (diffBasisTable D tbl)
    tgt.map (fun t => srcImages.map (fun img => lookupCoeff t img))

/-- Integer differential matrix `D^{i, j} : C^{i, j}(D) → C^{i + 1, j}(D)`,
stored as `rows` (one row per target basis element in `basisAt D (i + 1) j`, one column
per source basis element in `basisAt D i j`). -/
@[expose] def diffMatrix (D : LinkDiagram) (i j : Int) : List (List Int) :=
  diffMatrixTable D (buildCircleTable D) i j

/-! ## Circle counting correspondence: `stateCircleCount D s = totalCircles D (maskToState s)` -/

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection

private theorem list_contains_nat_eq_true :
    ∀ {xs : List Nat} {x : Nat}, xs.contains x = true → x ∈ xs
  | [], _, h => by cases h
  | y :: rest, x, h => by
      change (match (x == y) with | true => true | false => rest.contains x) = true at h
      cases hEq : (x == y) with
      | true =>
          have hxy : x = y := of_decide_eq_true hEq
          rw [hxy]; exact List.mem_cons_self
      | false =>
          rw [hEq] at h
          exact List.mem_cons_of_mem y (list_contains_nat_eq_true h)

private theorem list_contains_nat_of_mem :
    ∀ {xs : List Nat} {x : Nat}, x ∈ xs → xs.contains x = true
  | [], _, h => by cases h
  | y :: rest, x, h => by
      change (match (x == y) with | true => true | false => rest.contains x) = true
      cases h with
      | head =>
          have hEq : (y == y) = true := decide_eq_true rfl
          rw [hEq]
      | tail _ hIn =>
          cases (x == y) with
          | true => rfl
          | false => exact list_contains_nat_of_mem hIn

private theorem list_contains_nat_eq_false {xs : List Nat} {x : Nat} (h : x ∉ xs) :
    xs.contains x = false := by
  cases hC : xs.contains x with
  | false => rfl
  | true => exact False.elim (h (list_contains_nat_eq_true hC))

private theorem mem_append_left_kh {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs → x ∈ xs ++ ys
  | [], _, h => by cases h
  | _ :: _, _, h => by
      cases h with
      | head => exact List.mem_cons_self
      | tail _ hIn => exact List.mem_cons_of_mem _ (mem_append_left_kh hIn)

private theorem mem_append_right_kh {α : Type} {x : α} :
    ∀ (xs : List α) {ys : List α}, x ∈ ys → x ∈ xs ++ ys
  | [], _, h => h
  | _ :: rest, _, h => List.mem_cons_of_mem _ (mem_append_right_kh rest h)

private theorem mem_append_elim_kh {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], _, h => Or.inr h
  | _ :: _, _, h => by
      cases h with
      | head => exact Or.inl List.mem_cons_self
      | tail _ hIn =>
          match mem_append_elim_kh hIn with
          | Or.inl hL => exact Or.inl (List.mem_cons_of_mem _ hL)
          | Or.inr hR => exact Or.inr hR

private theorem list_getElem_mem_kh {α : Type} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length), xs[i]'hi ∈ xs
  | [], _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: rest, i + 1, hi => List.mem_cons_of_mem _ (list_getElem_mem_kh rest i (Nat.lt_of_succ_lt_succ hi))

private theorem list_mem_iff_exists_getElem {α : Type} {x : α} :
    ∀ {xs : List α}, x ∈ xs → ∃ (i : Nat) (hi : i < xs.length), xs[i]'hi = x
  | [], h => by cases h
  | _ :: _, h => by
      cases h with
      | head => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      | tail _ hIn =>
          rcases list_mem_iff_exists_getElem hIn with ⟨i, hi, hEq⟩
          exact ⟨i + 1, Nat.succ_lt_succ hi, hEq⟩

private def findMatchInFin {N : Nat} (f : Fin (N + 1) → Fin N) (i : Fin (N + 1)) :
    (k : Nat) → k ≤ N + 1 → Option (Fin (N + 1))
  | 0, _ => none
  | k + 1, hk =>
      match findMatchInFin f i k (Nat.le_of_succ_le hk) with
      | some j => some j
      | none =>
          if i.val < k ∧ (f i).val = (f ⟨k, hk⟩).val then some ⟨k, hk⟩ else none

private theorem findMatchInFin_some {N : Nat} (f : Fin (N + 1) → Fin N) (i : Fin (N + 1)) :
    ∀ (k : Nat) (hk : k ≤ N + 1) (j : Fin (N + 1)),
      findMatchInFin f i k hk = some j → i.val < j.val ∧ f i = f j
  | 0, _, _, h => by cases h
  | k + 1, hk, j, h => by
      change (match findMatchInFin f i k (Nat.le_of_succ_le hk) with
        | some r => some r
        | none => if i.val < k ∧ (f i).val = (f ⟨k, hk⟩).val then some ⟨k, hk⟩ else none) = some j at h
      cases hRec : findMatchInFin f i k (Nat.le_of_succ_le hk) with
      | some r =>
          rw [hRec] at h; cases h
          exact findMatchInFin_some f i k (Nat.le_of_succ_le hk) j hRec
      | none =>
          rw [hRec] at h
          by_cases hc : i.val < k ∧ (f i).val = (f ⟨k, hk⟩).val
          · rw [ite_eq_left hc] at h; cases h
            exact ⟨hc.1, Fin.ext hc.2⟩
          · rw [ite_eq_right hc] at h; cases h

private theorem findMatchInFin_none {N : Nat} (f : Fin (N + 1) → Fin N) (i : Fin (N + 1)) :
    ∀ (k : Nat) (hk : k ≤ N + 1),
      findMatchInFin f i k hk = none →
        ∀ j : Fin (N + 1), j.val < k → i.val < j.val → f i ≠ f j
  | 0, _, _, j, hj, _ => False.elim (Nat.not_lt_zero j.val hj)
  | k + 1, hk, h, j, hj, hij => by
      change (match findMatchInFin f i k (Nat.le_of_succ_le hk) with
        | some r => some r
        | none => if i.val < k ∧ (f i).val = (f ⟨k, hk⟩).val then some ⟨k, hk⟩ else none) = none at h
      cases hRec : findMatchInFin f i k (Nat.le_of_succ_le hk) with
      | some _ => rw [hRec] at h; cases h
      | none =>
          rw [hRec] at h
          cases Nat.decLt j.val k with
          | isTrue hjk => exact findMatchInFin_none f i k (Nat.le_of_succ_le hk) hRec j hjk hij
          | isFalse hge =>
              have hjEq : j = ⟨k, hk⟩ := Fin.ext (show j.val = k by omega0)
              rw [hjEq]
              rw [hjEq] at hij
              intro hEq
              have hVal : (f i).val = (f ⟨k, hk⟩).val := congrArg Fin.val hEq
              rw [ite_eq_left ⟨hij, hVal⟩] at h; cases h

private def findCollisionFin {N : Nat} (f : Fin (N + 1) → Fin N) :
    (k : Nat) → k ≤ N + 1 → Option (Fin (N + 1) × Fin (N + 1))
  | 0, _ => none
  | k + 1, hk =>
      match findCollisionFin f k (Nat.le_of_succ_le hk) with
      | some p => some p
      | none =>
          match findMatchInFin f ⟨k, hk⟩ (N + 1) (Nat.le_refl _) with
          | some j => some (⟨k, hk⟩, j)
          | none => none

private theorem findCollisionFin_some {N : Nat} (f : Fin (N + 1) → Fin N) :
    ∀ (k : Nat) (hk : k ≤ N + 1) (i j : Fin (N + 1)),
      findCollisionFin f k hk = some (i, j) → i.val < j.val ∧ f i = f j
  | 0, _, _, _, h => by cases h
  | k + 1, hk, i, j, h => by
      change (match findCollisionFin f k (Nat.le_of_succ_le hk) with
        | some p => some p
        | none =>
            match findMatchInFin f ⟨k, hk⟩ (N + 1) (Nat.le_refl _) with
            | some r => some (⟨k, hk⟩, r)
            | none => none) = some (i, j) at h
      cases hRec : findCollisionFin f k (Nat.le_of_succ_le hk) with
      | some p =>
          rw [hRec] at h; cases h
          exact findCollisionFin_some f k (Nat.le_of_succ_le hk) i j hRec
      | none =>
          rw [hRec] at h
          cases hM : findMatchInFin f ⟨k, hk⟩ (N + 1) (Nat.le_refl _) with
          | none => rw [hM] at h; cases h
          | some r =>
              rw [hM] at h; cases h
              exact findMatchInFin_some f ⟨k, hk⟩ (N + 1) (Nat.le_refl _) j hM

private theorem findCollisionFin_none {N : Nat} (f : Fin (N + 1) → Fin N) :
    ∀ (k : Nat) (hk : k ≤ N + 1),
      findCollisionFin f k hk = none →
        ∀ i j : Fin (N + 1), i.val < k → i.val < j.val → f i ≠ f j
  | 0, _, _, i, _, hi, _ => False.elim (Nat.not_lt_zero i.val hi)
  | k + 1, hk, h, i, j, hi, hij => by
      change (match findCollisionFin f k (Nat.le_of_succ_le hk) with
        | some p => some p
        | none =>
            match findMatchInFin f ⟨k, hk⟩ (N + 1) (Nat.le_refl _) with
            | some r => some (⟨k, hk⟩, r)
            | none => none) = none at h
      cases hRec : findCollisionFin f k (Nat.le_of_succ_le hk) with
      | some _ => rw [hRec] at h; cases h
      | none =>
          rw [hRec] at h
          cases Nat.decLt i.val k with
          | isTrue hik => exact findCollisionFin_none f k (Nat.le_of_succ_le hk) hRec i j hik hij
          | isFalse hge =>
              have hiEq : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega0)
              rw [hiEq]
              rw [hiEq] at hij
              cases hM : findMatchInFin f ⟨k, hk⟩ (N + 1) (Nat.le_refl _) with
              | some _ => rw [hM] at h; cases h
              | none => exact findMatchInFin_none f ⟨k, hk⟩ (N + 1) (Nat.le_refl _) hM j j.isLt hij

private theorem fin_pigeonhole {N : Nat} (f : Fin (N + 1) → Fin N) :
    ∃ i j : Fin (N + 1), i.val < j.val ∧ f i = f j := by
  cases hC : findCollisionFin f (N + 1) (Nat.le_refl _) with
  | some p => exact ⟨p.1, p.2, findCollisionFin_some f (N + 1) (Nat.le_refl _) p.1 p.2 hC⟩
  | none =>
      have hInj : Function.Injective f := fun a b hEq => by
        cases Nat.decLt a.val b.val with
        | isTrue hLt =>
            exact False.elim (findCollisionFin_none f (N + 1) (Nat.le_refl _) hC a b a.isLt hLt hEq)
        | isFalse hGe =>
            cases Nat.decLt b.val a.val with
            | isTrue hGt =>
                exact False.elim (findCollisionFin_none f (N + 1) (Nat.le_refl _) hC b a b.isLt hGt hEq.symm)
            | isFalse hLe => exact Fin.ext (show a.val = b.val by omega0)
      have hLe := Cardinality.fin_card_le_of_injective_direct f hInj
      exact False.elim (by omega0)

private theorem edgeInv_fwd_inv (D : LinkDiagram) (h : Fin (4 * D.crossings)) :
    (edgeInv D).forward ((edgeInv D).forward h) = h :=
  edgeInvFwd_inv D h

private theorem smoothInv_fwd_inv (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (h : Fin (4 * D.crossings)) :
    (smoothInv D s).forward ((smoothInv D s).forward h) = h :=
  smoothInvFwd_inv D s h

private theorem stateStep_iter_ne_edge (D : LinkDiagram) (s : Fin D.crossings → Bool) :
    ∀ (k : Nat) (x : Fin (4 * D.crossings)),
      iterateForward (stateStep D s) k x ≠ (edgeInv D).forward x := by
  intro k
  suffices hStrong : ∀ m ≤ k, ∀ x : Fin (4 * D.crossings),
      iterateForward (stateStep D s) m x ≠ (edgeInv D).forward x from hStrong k (Nat.le_refl k)
  induction k with
  | zero =>
      intro m hm x
      have hm0 : m = 0 := by omega0
      subst hm0
      exact fun h => edgeInv_fpf D x h.symm
  | succ k ih =>
      intro m hm x
      cases m with
      | zero => exact fun h => edgeInv_fpf D x h.symm
      | succ m1 =>
          cases m1 with
          | zero =>
              intro hEq
              exact smoothInv_fpf D s ((edgeInv D).forward x) hEq
          | succ m2 =>
              intro hEq
              have hSplit : m2 + 2 = 1 + m2 + 1 := by omega0
              rw [hSplit, iterateForward_add, iterateForward_add] at hEq
              change (smoothInv D s).forward ((edgeInv D).forward
                (iterateForward (stateStep D s) m2
                  ((smoothInv D s).forward ((edgeInv D).forward x)))) = (edgeInv D).forward x at hEq
              have h1 := congrArg (smoothInv D s).forward hEq
              rw [smoothInv_fwd_inv D s] at h1
              have h2 := congrArg (edgeInv D).forward h1
              rw [edgeInv_fwd_inv D] at h2
              exact ih m2 (by omega0) ((smoothInv D s).forward ((edgeInv D).forward x)) h2

private theorem stateStep_conj_edge (D : LinkDiagram) (s : Fin D.crossings → Bool) :
    ∀ (k : Nat) (x : Fin (4 * D.crossings)),
      iterateForward (stateStep D s) k
        ((edgeInv D).forward (iterateForward (stateStep D s) k x)) =
        (edgeInv D).forward x := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
      intro x
      have hOne : iterateForward (stateStep D s) (k + 1) x =
          (smoothInv D s).forward ((edgeInv D).forward (iterateForward (stateStep D s) k x)) :=
        iterateForward_succ (stateStep D s) k x
      have hAdd : k + 1 = 1 + k := by omega0
      rw [hOne, hAdd, iterateForward_add]
      change iterateForward (stateStep D s) k
        ((smoothInv D s).forward ((edgeInv D).forward
          ((edgeInv D).forward ((smoothInv D s).forward
            ((edgeInv D).forward (iterateForward (stateStep D s) k x)))))) = _
      rw [edgeInv_fwd_inv D, smoothInv_fwd_inv D s]
      exact ih x

private theorem edge_respects_orbit (D : LinkDiagram) (s : Fin D.crossings → Bool)
    {x y : Fin (4 * D.crossings)}
    (hEq : (canonicalOrbitLabeling (stateStep D s)).label x =
      (canonicalOrbitLabeling (stateStep D s)).label y) :
    (canonicalOrbitLabeling (stateStep D s)).label ((edgeInv D).forward x) =
      (canonicalOrbitLabeling (stateStep D s)).label ((edgeInv D).forward y) := by
  let L := canonicalOrbitLabeling (stateStep D s)
  rcases L.separated x y hEq with ⟨t, ht⟩
  have hBack := stateStep_conj_edge D s t x
  rw [ht] at hBack
  have hIter := orbitLabeling_iterate L t ((edgeInv D).forward y)
  rw [hBack] at hIter
  exact hIter

private theorem edge_changes_orbit (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (x : Fin (4 * D.crossings)) :
    (canonicalOrbitLabeling (stateStep D s)).label ((edgeInv D).forward x) ≠
      (canonicalOrbitLabeling (stateStep D s)).label x := by
  intro hEq
  let L := canonicalOrbitLabeling (stateStep D s)
  rcases L.separated x ((edgeInv D).forward x) hEq.symm with ⟨t, ht⟩
  exact stateStep_iter_ne_edge D s t x ht

/-- Two half-edges lie on the same undirected smoothing circle in state `s` iff they lie in the
same `stateStep` orbit or in opposite-orientation `edgeInv`-paired `stateStep` orbits. -/
private def sameCircle (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (x y : Fin (4 * D.crossings)) : Prop :=
  let L := canonicalOrbitLabeling (stateStep D s)
  L.label x = L.label y ∨ L.label x = L.label ((edgeInv D).forward y)

private theorem sameCircle_refl (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (x : Fin (4 * D.crossings)) : sameCircle D s x x :=
  Or.inl rfl

private theorem sameCircle_symm (D : LinkDiagram) (s : Fin D.crossings → Bool)
    {x y : Fin (4 * D.crossings)} (h : sameCircle D s x y) : sameCircle D s y x := by
  rcases h with hEq | hOpp
  · exact Or.inl hEq.symm
  · right
    have hE := edge_respects_orbit D s hOpp
    rw [edgeInv_fwd_inv D] at hE
    exact hE.symm

private theorem sameCircle_trans (D : LinkDiagram) (s : Fin D.crossings → Bool)
    {x y z : Fin (4 * D.crossings)} (h1 : sameCircle D s x y) (h2 : sameCircle D s y z) :
    sameCircle D s x z := by
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)
  · rcases h2 with h2 | h2
    · exact Or.inr (h1.trans (edge_respects_orbit D s h2))
    · have hE := edge_respects_orbit D s h2
      rw [edgeInv_fwd_inv D] at hE
      exact Or.inl (h1.trans hE)

private theorem sameCircle_edge (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (x : Fin (4 * D.crossings)) : sameCircle D s x ((edgeInv D).forward x) := by
  right; rw [edgeInv_fwd_inv D]

private theorem sameCircle_step (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (x : Fin (4 * D.crossings)) : sameCircle D s x ((stateStep D s).forward x) :=
  Or.inl ((canonicalOrbitLabeling (stateStep D s)).preserved x).symm

private theorem sameCircle_smooth (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (x : Fin (4 * D.crossings)) : sameCircle D s x ((smoothInv D s).forward x) := by
  have h1 := sameCircle_edge D s x
  have h2 := sameCircle_step D s ((edgeInv D).forward x)
  change sameCircle D s ((edgeInv D).forward x)
    ((smoothInv D s).forward ((edgeInv D).forward ((edgeInv D).forward x))) at h2
  rw [edgeInv_fwd_inv D] at h2
  exact sameCircle_trans D s h1 h2

private theorem traceCircle_sub (D : LinkDiagram) (s : Nat) :
    ∀ (fuel : Nat) (cur : Fin (4 * D.crossings)) (acc : List Nat) (v : Nat),
      v ∈ acc → v ∈ traceCircle D s fuel cur acc
  | 0, _, _, _, h => h
  | fuel + 1, cur, acc, v, h => by
      change v ∈ (if acc.contains cur.val then acc
        else traceCircle D s fuel (smoothMate D s (edgeMate D cur))
          (if acc.contains (edgeMate D cur).val then cur.val :: acc
           else (edgeMate D cur).val :: cur.val :: acc))
      cases hC : acc.contains cur.val with
      | true => rw [ite_eq_left rfl]; exact h
      | false =>
          rw [ite_eq_right (by decide : false ≠ true)]
          refine traceCircle_sub D s fuel _ _ v ?_
          cases acc.contains (edgeMate D cur).val with
          | true => exact List.mem_cons_of_mem _ h
          | false => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

private theorem traceCircle_sound (D : LinkDiagram) (s : Nat) (start : Fin (4 * D.crossings)) :
    ∀ (fuel : Nat) (cur : Fin (4 * D.crossings)) (acc : List Nat),
      (canonicalOrbitLabeling (stateStep D (maskToState s))).label cur =
        (canonicalOrbitLabeling (stateStep D (maskToState s))).label start →
      (∀ v ∈ acc, ∃ h : Fin (4 * D.crossings), h.val = v ∧ sameCircle D (maskToState s) start h) →
      ∀ v ∈ traceCircle D s fuel cur acc,
        ∃ h : Fin (4 * D.crossings), h.val = v ∧ sameCircle D (maskToState s) start h
  | 0, _, _, _, hAcc, v, hv => hAcc v hv
  | fuel + 1, cur, acc, hCur, hAcc, v, hv => by
      change v ∈ (if acc.contains cur.val then acc
        else traceCircle D s fuel (smoothMate D s (edgeMate D cur))
          (if acc.contains (edgeMate D cur).val then cur.val :: acc
           else (edgeMate D cur).val :: cur.val :: acc)) at hv
      cases hC : acc.contains cur.val with
      | true =>
          rw [hC, ite_eq_left rfl] at hv
          exact hAcc v hv
      | false =>
          rw [hC, ite_eq_right (by decide : false ≠ true)] at hv
          have hNextCur :
              (canonicalOrbitLabeling (stateStep D (maskToState s))).label
                (smoothMate D s (edgeMate D cur)) =
              (canonicalOrbitLabeling (stateStep D (maskToState s))).label start := by
            have hPres := (canonicalOrbitLabeling (stateStep D (maskToState s))).preserved cur
            exact hPres.trans hCur
          refine traceCircle_sound D s start fuel (smoothMate D s (edgeMate D cur)) _ hNextCur ?_ v hv
          intro w hw
          have hCurSame : sameCircle D (maskToState s) start cur := Or.inl hCur.symm
          have hEdgeSame : sameCircle D (maskToState s) start (edgeMate D cur) :=
            sameCircle_trans D (maskToState s) hCurSame (sameCircle_edge D (maskToState s) cur)
          cases hCE : acc.contains (edgeMate D cur).val with
          | true =>
              rw [hCE, ite_eq_left rfl] at hw
              cases hw with
              | head => exact ⟨cur, rfl, hCurSame⟩
              | tail _ hIn => exact hAcc w hIn
          | false =>
              rw [hCE, ite_eq_right (by decide : false ≠ true)] at hw
              cases hw with
              | head => exact ⟨edgeMate D cur, rfl, hEdgeSame⟩
              | tail _ hw1 =>
                  cases hw1 with
                  | head => exact ⟨cur, rfl, hCurSame⟩
                  | tail _ hIn => exact hAcc w hIn

private theorem iterateForward_period_mul {N : Nat} (g : Bijection N N) (x : Fin N) (L : Nat)
    (hPer : iterateForward g L x = x) :
    ∀ q : Nat, iterateForward g (q * L) x = x
  | 0 => by rw [Nat.zero_mul]; rfl
  | q + 1 => by
      rw [Nat.succ_mul, iterateForward_add, iterateForward_period_mul g x L hPer q, hPer]

private theorem iterateForward_mod_period {N : Nat} (g : Bijection N N) (x : Fin N) (L : Nat)
    (hPer : iterateForward g L x = x) (r : Nat) :
    iterateForward g r x = iterateForward g (r % L) x := by
  have hDiv := Data.Nat.Division.mod_add_div r L
  have hEq : r = (r / L) * L + r % L := by
    rw [Nat.mul_comm (r / L) L, Nat.add_comm]; exact hDiv.symm
  conv => lhs; rw [hEq]
  rw [iterateForward_add, iterateForward_period_mul g x L hPer (r / L)]

private theorem traceCircle_complete_aux (D : LinkDiagram) (s : Nat)
    (start : Fin (4 * D.crossings)) :
    ∀ (fuel m : Nat) (acc : List Nat),
      4 * D.crossings < m + fuel →
      (∀ t < m,
        (iterateForward (stateStep D (maskToState s)) t start).val ∈ acc ∧
        ((edgeInv D).forward (iterateForward (stateStep D (maskToState s)) t start)).val ∈ acc) →
      (∀ v ∈ acc, ∃ t < m,
        v = (iterateForward (stateStep D (maskToState s)) t start).val ∨
        v = ((edgeInv D).forward (iterateForward (stateStep D (maskToState s)) t start)).val) →
      ∃ L : Nat, 0 < L ∧
        iterateForward (stateStep D (maskToState s)) L start = start ∧
        ∀ t < L,
          (iterateForward (stateStep D (maskToState s)) t start).val ∈
            traceCircle D s fuel (iterateForward (stateStep D (maskToState s)) m start) acc ∧
          ((edgeInv D).forward (iterateForward (stateStep D (maskToState s)) t start)).val ∈
            traceCircle D s fuel (iterateForward (stateStep D (maskToState s)) m start) acc
  | 0, m, acc, hGt, hVis, _ => by
      let g := stateStep D (maskToState s)
      rcases fin_pigeonhole (fun i : Fin (4 * D.crossings + 1) => iterateForward g i.val start) with
        ⟨i, j, hLt, hEq⟩
      have hSub : j.val = (j.val - i.val) + i.val := by omega0
      have hEq' : iterateForward g i.val start =
          iterateForward g i.val (iterateForward g (j.val - i.val) start) := by
        rw [← iterateForward_add, ← hSub]; exact hEq
      have hPer : iterateForward g (j.val - i.val) start = start :=
        (iterateForward_injective g i.val hEq').symm
      refine ⟨j.val - i.val, by omega0, hPer, fun t ht => ?_⟩
      have htM : t < m := by have hj := j.isLt; omega0
      exact hVis t htM
  | fuel + 1, m, acc, hGt, hVis, hOnly => by
      let g := stateStep D (maskToState s)
      let cur := iterateForward g m start
      change ∃ L : Nat, 0 < L ∧ iterateForward g L start = start ∧
        ∀ t < L,
          (iterateForward g t start).val ∈ (if acc.contains cur.val then acc
            else traceCircle D s fuel (smoothMate D s (edgeMate D cur))
              (if acc.contains (edgeMate D cur).val then cur.val :: acc
               else (edgeMate D cur).val :: cur.val :: acc)) ∧
          ((edgeInv D).forward (iterateForward g t start)).val ∈
            (if acc.contains cur.val then acc
             else traceCircle D s fuel (smoothMate D s (edgeMate D cur))
              (if acc.contains (edgeMate D cur).val then cur.val :: acc
               else (edgeMate D cur).val :: cur.val :: acc))
      cases hC : acc.contains cur.val with
      | true =>
          rw [ite_eq_left rfl]
          rcases hOnly cur.val (list_contains_nat_eq_true hC) with ⟨t, ht, hCase⟩
          cases hCase with
          | inl hEqVal =>
              have hEq : cur = iterateForward g t start := Fin.ext hEqVal
              have hSub : m = (m - t) + t := by omega0
              have hEq2 : iterateForward g t (iterateForward g (m - t) start) =
                  iterateForward g t start := by
                rw [← iterateForward_add, ← hSub]; exact hEq
              have hPer : iterateForward g (m - t) start = start :=
                iterateForward_injective g t hEq2
              refine ⟨m - t, by omega0, hPer, fun u hu => hVis u (by omega0)⟩
          | inr hOppVal =>
              have hOpp : cur = (edgeInv D).forward (iterateForward g t start) := Fin.ext hOppVal
              let L := canonicalOrbitLabeling g
              have hL1 : L.label cur = L.label start := orbitLabeling_iterate L m start
              have hL2 : L.label (iterateForward g t start) = L.label start :=
                orbitLabeling_iterate L t start
              have hL3 : L.label cur = L.label ((edgeInv D).forward start) := by
                rw [hOpp]; exact edge_respects_orbit D (maskToState s) hL2
              exact False.elim (edge_changes_orbit D (maskToState s) start (hL3.symm.trans hL1))
      | false =>
          rw [ite_eq_right (by decide : false ≠ true)]
          let acc1 := if acc.contains (edgeMate D cur).val then cur.val :: acc
                      else (edgeMate D cur).val :: cur.val :: acc
          have hNextEq : smoothMate D s (edgeMate D cur) = iterateForward g (m + 1) start :=
            (iterateForward_succ g m start).symm
          rw [hNextEq]
          have hVis1 : ∀ t < m + 1,
              (iterateForward g t start).val ∈ acc1 ∧
              ((edgeInv D).forward (iterateForward g t start)).val ∈ acc1 := by
            intro t ht
            cases Nat.decLt t m with
            | isTrue htm =>
                have ⟨h1, h2⟩ := hVis t htm
                dsimp only [acc1]
                cases hCE : acc.contains (edgeMate D cur).val with
                | true =>
                    rw [ite_eq_left rfl]
                    exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
                | false =>
                    rw [ite_eq_right (by decide : false ≠ true)]
                    exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
                           List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩
            | isFalse hge =>
                have htm : t = m := by omega0
                subst htm
                dsimp only [acc1]
                cases hCE : acc.contains (edgeMate D cur).val with
                | true =>
                    rw [ite_eq_left rfl]
                    exact ⟨List.mem_cons_self,
                           List.mem_cons_of_mem _ (list_contains_nat_eq_true hCE)⟩
                | false =>
                    rw [ite_eq_right (by decide : false ≠ true)]
                    exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
          have hOnly1 : ∀ v ∈ acc1, ∃ t < m + 1,
              v = (iterateForward g t start).val ∨
              v = ((edgeInv D).forward (iterateForward g t start)).val := by
            intro v hv
            dsimp only [acc1] at hv
            cases hCE : acc.contains (edgeMate D cur).val with
            | true =>
                rw [hCE, ite_eq_left rfl] at hv
                cases hv with
                | head => exact ⟨m, Nat.lt_succ_self m, Or.inl rfl⟩
                | tail _ hIn =>
                    rcases hOnly v hIn with ⟨t, ht, hC⟩
                    exact ⟨t, Nat.lt_trans ht (Nat.lt_succ_self m), hC⟩
            | false =>
                rw [hCE, ite_eq_right (by decide : false ≠ true)] at hv
                cases hv with
                | head => exact ⟨m, Nat.lt_succ_self m, Or.inr rfl⟩
                | tail _ hv1 =>
                    cases hv1 with
                    | head => exact ⟨m, Nat.lt_succ_self m, Or.inl rfl⟩
                    | tail _ hIn =>
                        rcases hOnly v hIn with ⟨t, ht, hC⟩
                        exact ⟨t, Nat.lt_trans ht (Nat.lt_succ_self m), hC⟩
          exact traceCircle_complete_aux D s start fuel (m + 1) acc1 (by omega0) hVis1 hOnly1

private theorem mem_traceCircle_iff (D : LinkDiagram) (s : Nat)
    (start h : Fin (4 * D.crossings)) :
    h.val ∈ traceCircle D s (4 * D.crossings + 1) start [] ↔
      sameCircle D (maskToState s) start h := by
  constructor
  · intro hIn
    rcases traceCircle_sound D s start (4 * D.crossings + 1) start [] rfl
      (fun _ hNil => by cases hNil) h.val hIn with ⟨h', hVal, hSame⟩
    have hEq : h' = h := Fin.ext hVal
    rw [← hEq]; exact hSame
  · intro hSame
    rcases traceCircle_complete_aux D s start (4 * D.crossings + 1) 0 [] (by omega0)
      (fun _ ht => False.elim (Nat.not_lt_zero _ ht))
      (fun _ hNil => by cases hNil) with ⟨L, hLPos, hPer, hVis⟩
    let g := stateStep D (maskToState s)
    let O := canonicalOrbitLabeling g
    rcases hSame with hSameOrb | hOppOrb
    · rcases O.separated start h hSameOrb with ⟨r, hr⟩
      have hMod : iterateForward g (r % L) start = h :=
        (iterateForward_mod_period g start L hPer r).symm.trans hr
      have hIn := (hVis (r % L) (Nat.mod_lt r hLPos)).1
      rw [hMod] at hIn
      exact hIn
    · rcases O.separated start ((edgeInv D).forward h) hOppOrb with ⟨r, hr⟩
      have hMod : iterateForward g (r % L) start = (edgeInv D).forward h :=
        (iterateForward_mod_period g start L hPer r).symm.trans hr
      have hIn := (hVis (r % L) (Nat.mod_lt r hLPos)).2
      rw [hMod, edgeInv_fwd_inv D] at hIn
      exact hIn

private theorem traceCircle_mem_lt (D : LinkDiagram) (s : Nat)
    (start : Fin (4 * D.crossings)) {v : Nat}
    (hv : v ∈ traceCircle D s (4 * D.crossings + 1) start []) :
    v < 4 * D.crossings := by
  rcases traceCircle_sound D s start (4 * D.crossings + 1) start [] rfl
    (fun _ hNil => by cases hNil) v hv with ⟨h, hVal, _⟩
  rw [← hVal]; exact h.isLt

private def isCircleClosed (D : LinkDiagram) (s : Nat) (xs : List Nat) : Prop :=
  ∀ (x y : Fin (4 * D.crossings)), sameCircle D (maskToState s) x y → x.val ∈ xs → y.val ∈ xs

private theorem buildCirclesAux_succ_true (D : LinkDiagram) (s k : Nat)
    (hk : k + 1 ≤ 4 * D.crossings) (seen : List Nat)
    (hC : seen.contains (4 * D.crossings - 1 - k) = true) :
    buildCirclesAux D s (k + 1) hk seen =
      buildCirclesAux D s k (Nat.le_of_succ_le hk) seen := by
  change (if seen.contains (4 * D.crossings - 1 - k) then
      buildCirclesAux D s k (Nat.le_of_succ_le hk) seen else _) = _
  rw [hC, ite_eq_left rfl]

private theorem buildCirclesAux_succ_false (D : LinkDiagram) (s k : Nat)
    (hk : k + 1 ≤ 4 * D.crossings) (seen : List Nat)
    (hC : seen.contains (4 * D.crossings - 1 - k) = false) :
    let idx := 4 * D.crossings - 1 - k
    have hIdx : idx < 4 * D.crossings := by omega0
    let circ := traceCircle D s (4 * D.crossings + 1) ⟨idx, hIdx⟩ []
    buildCirclesAux D s (k + 1) hk seen =
      circ :: buildCirclesAux D s k (Nat.le_of_succ_le hk) (circ ++ seen) := by
  change (if seen.contains (4 * D.crossings - 1 - k) then _
    else let circ := traceCircle D s (4 * D.crossings + 1) ⟨4 * D.crossings - 1 - k, _⟩ []
         circ :: buildCirclesAux D s k (Nat.le_of_succ_le hk) (circ ++ seen)) = _
  rw [hC, ite_eq_right (by decide : false ≠ true)]

private theorem buildCirclesAux_spec (D : LinkDiagram) (s : Nat) :
    ∀ (k : Nat) (hk : k ≤ 4 * D.crossings) (seen : List Nat),
      isCircleClosed D s seen →
      (∀ h : Fin (4 * D.crossings), h.val < 4 * D.crossings - k → h.val ∈ seen) →
      (∀ circ ∈ buildCirclesAux D s k hk seen, ∃ rep : Fin (4 * D.crossings),
        rep.val ∉ seen ∧
        (∀ v ∈ circ, v < 4 * D.crossings) ∧
        (∀ h : Fin (4 * D.crossings), h.val ∈ circ ↔ sameCircle D (maskToState s) rep h)) ∧
      (∀ (i j : Nat) (hi : i < (buildCirclesAux D s k hk seen).length)
        (hj : j < (buildCirclesAux D s k hk seen).length), i < j →
        ∀ h : Fin (4 * D.crossings),
          h.val ∈ (buildCirclesAux D s k hk seen)[i]'hi →
          h.val ∉ (buildCirclesAux D s k hk seen)[j]'hj) ∧
      (∀ h : Fin (4 * D.crossings), h.val ∉ seen →
        ∃ circ ∈ buildCirclesAux D s k hk seen, h.val ∈ circ)
  | 0, _, seen, _, hCov =>
      ⟨fun _ h => (by cases h),
       fun _ _ hi => False.elim (Nat.not_lt_zero _ hi),
       fun h hNot => False.elim (hNot (hCov h (by have := h.isLt; omega0)))⟩
  | k + 1, hk, seen, hClosed, hCov => by
      let idx := 4 * D.crossings - 1 - k
      have hIdx : idx < 4 * D.crossings := by omega0
      let rep0 : Fin (4 * D.crossings) := ⟨idx, hIdx⟩
      cases hC : seen.contains idx with
      | true =>
          rw [buildCirclesAux_succ_true D s k hk seen hC]
          have hIdxIn : idx ∈ seen := list_contains_nat_eq_true hC
          have hCovNext : ∀ h : Fin (4 * D.crossings), h.val < 4 * D.crossings - k → h.val ∈ seen := by
            intro h hh
            cases Nat.decLt h.val (4 * D.crossings - (k + 1)) with
            | isTrue hPrev => exact hCov h hPrev
            | isFalse hGe =>
                have hEq : h.val = idx := by omega0
                rw [hEq]; exact hIdxIn
          exact buildCirclesAux_spec D s k (Nat.le_of_succ_le hk) seen hClosed hCovNext
      | false =>
          rw [buildCirclesAux_succ_false D s k hk seen hC]
          have hIdxNot : idx ∉ seen := fun hIn => by
            have hT := list_contains_nat_of_mem hIn
            rw [hC] at hT; cases hT
          let circ := traceCircle D s (4 * D.crossings + 1) rep0 []
          have hCircSpec : ∀ h : Fin (4 * D.crossings),
              h.val ∈ circ ↔ sameCircle D (maskToState s) rep0 h :=
            fun h => mem_traceCircle_iff D s rep0 h
          have hClosedNext : isCircleClosed D s (circ ++ seen) := by
            intro x y hxy hx
            match mem_append_elim_kh hx with
            | Or.inl hxC =>
                have hxS := (hCircSpec x).mp hxC
                exact mem_append_left_kh ((hCircSpec y).mpr (sameCircle_trans D (maskToState s) hxS hxy))
            | Or.inr hxS => exact mem_append_right_kh circ (hClosed x y hxy hxS)
          have hCovNext : ∀ h : Fin (4 * D.crossings),
              h.val < 4 * D.crossings - k → h.val ∈ circ ++ seen := by
            intro h hh
            cases Nat.decLt h.val (4 * D.crossings - (k + 1)) with
            | isTrue hPrev => exact mem_append_right_kh circ (hCov h hPrev)
            | isFalse hGe =>
                have hEq : h = rep0 := Fin.ext (show h.val = idx by omega0)
                rw [hEq]
                exact mem_append_left_kh ((hCircSpec rep0).mpr (sameCircle_refl D (maskToState s) rep0))
          have ⟨hTailRep, hTailDisj, hTailCov⟩ :=
            buildCirclesAux_spec D s k (Nat.le_of_succ_le hk) (circ ++ seen) hClosedNext hCovNext
          refine ⟨?_, ?_, ?_⟩
          · intro c hc
            cases hc with
            | head =>
                exact ⟨rep0, hIdxNot, fun v hv => traceCircle_mem_lt D s rep0 hv, hCircSpec⟩
            | tail _ hIn =>
                rcases hTailRep c hIn with ⟨rep, hNotNext, hLt, hSpec⟩
                exact ⟨rep, fun hS => hNotNext (mem_append_right_kh circ hS), hLt, hSpec⟩
          · intro i j hi hj hij h hhI hhJ
            cases i with
            | zero =>
                cases j with
                | zero => exact False.elim (Nat.not_lt_zero 0 hij)
                | succ j' =>
                    have hj' : j' < (buildCirclesAux D s k (Nat.le_of_succ_le hk) (circ ++ seen)).length :=
                      Nat.lt_of_succ_lt_succ hj
                    rcases hTailRep _ (list_getElem_mem_kh _ j' hj') with ⟨rep, hNotNext, _, hSpec⟩
                    have hSame1 : sameCircle D (maskToState s) rep0 h := (hCircSpec h).mp hhI
                    have hSame2 : sameCircle D (maskToState s) rep h := (hSpec h).mp hhJ
                    have hSameRep : sameCircle D (maskToState s) rep0 rep :=
                      sameCircle_trans D (maskToState s) hSame1 (sameCircle_symm D (maskToState s) hSame2)
                    exact hNotNext (mem_append_left_kh ((hCircSpec rep).mpr hSameRep))
            | succ i' =>
                cases j with
                | zero => exact False.elim (Nat.not_lt_zero _ hij)
                | succ j' =>
                    exact hTailDisj i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                      (Nat.lt_of_succ_lt_succ hij) h hhI hhJ
          · intro h hNot
            cases hInC : circ.contains h.val with
            | true => exact ⟨circ, List.mem_cons_self, list_contains_nat_eq_true hInC⟩
            | false =>
                have hNotC : h.val ∉ circ := fun hm => by
                  have hT := list_contains_nat_of_mem hm
                  rw [hInC] at hT; cases hT
                have hNotNext : h.val ∉ circ ++ seen := fun hm =>
                  match mem_append_elim_kh hm with
                  | Or.inl hL => hNotC hL
                  | Or.inr hR => hNot hR
                rcases hTailCov h hNotNext with ⟨c, hc, hIn⟩
                exact ⟨c, List.mem_cons_of_mem _ hc, hIn⟩

private theorem crossingCircles_spec (D : LinkDiagram) (s : Nat) :
    let cs := crossingCircles D s
    (∀ circ ∈ cs, ∃ rep : Fin (4 * D.crossings),
      (∀ v ∈ circ, v < 4 * D.crossings) ∧
      (∀ h : Fin (4 * D.crossings), h.val ∈ circ ↔ sameCircle D (maskToState s) rep h)) ∧
    (∀ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length), i < j →
      ∀ h : Fin (4 * D.crossings), h.val ∈ cs[i]'hi → h.val ∉ cs[j]'hj) ∧
    (∀ h : Fin (4 * D.crossings), ∃ circ ∈ cs, h.val ∈ circ) := by
  have ⟨h1, h2, h3⟩ := buildCirclesAux_spec D s (4 * D.crossings) (Nat.le_refl _) []
    (fun _ _ _ h => by cases h)
    (fun h hh => False.elim (by have := Nat.sub_self (4 * D.crossings); omega0))
  refine ⟨fun c hc => ?_, h2, fun h => h3 h (fun hm => by cases hm)⟩
  rcases h1 c hc with ⟨rep, _, hLt, hSpec⟩
  exact ⟨rep, hLt, hSpec⟩

private theorem findCircleOf_cons_true (c : List Nat) (rest : List (List Nat)) (h : Nat)
    (hC : c.contains h = true) : findCircleOf h (c :: rest) = 0 := by
  change (if c.contains h then 0 else findCircleOf h rest + 1) = 0
  rw [hC, ite_eq_left rfl]

private theorem findCircleOf_cons_false (c : List Nat) (rest : List (List Nat)) (h : Nat)
    (hC : c.contains h = false) : findCircleOf h (c :: rest) = findCircleOf h rest + 1 := by
  change (if c.contains h then 0 else findCircleOf h rest + 1) = findCircleOf h rest + 1
  rw [hC, ite_eq_right (by decide : false ≠ true)]

private theorem list_getElem_idx_congr {α : Type} {xs : List α} {i j : Nat}
    (hEq : i = j) (hi : i < xs.length) (hj : j < xs.length) : xs[i]'hi = xs[j]'hj := by
  cases hEq; rfl

private theorem findCircleOf_spec :
    ∀ (cs : List (List Nat)) (h : Nat),
      (∃ circ ∈ cs, h ∈ circ) →
      ∃ hLt : findCircleOf h cs < cs.length, h ∈ cs[findCircleOf h cs]'hLt
  | [], _, ⟨_, hm, _⟩ => by cases hm
  | c :: rest, h, hEx => by
      cases hC : c.contains h with
      | true =>
          have hEq := findCircleOf_cons_true c rest h hC
          have hLt : findCircleOf h (c :: rest) < (c :: rest).length := by
            rw [hEq]; exact Nat.zero_lt_succ _
          refine ⟨hLt, ?_⟩
          rw [list_getElem_idx_congr hEq hLt (Nat.zero_lt_succ _)]
          exact list_contains_nat_eq_true hC
      | false =>
          have hEq := findCircleOf_cons_false c rest h hC
          have hInRest : ∃ circ ∈ rest, h ∈ circ := by
            rcases hEx with ⟨circ, hMem, hIn⟩
            cases hMem with
            | head =>
                have hT := list_contains_nat_of_mem hIn
                rw [hC] at hT; cases hT
            | tail _ hTail => exact ⟨circ, hTail, hIn⟩
          rcases findCircleOf_spec rest h hInRest with ⟨hLtR, hIn⟩
          have hLt : findCircleOf h (c :: rest) < (c :: rest).length := by
            rw [hEq]; exact Nat.succ_lt_succ hLtR
          refine ⟨hLt, ?_⟩
          rw [list_getElem_idx_congr hEq hLt (Nat.succ_lt_succ hLtR)]
          exact hIn

private theorem findCircleOf_lt (D : LinkDiagram) (s : Nat) (h : Fin (4 * D.crossings)) :
    findCircleOf h.val (crossingCircles D s) < (crossingCircles D s).length :=
  (findCircleOf_spec (crossingCircles D s) h.val ((crossingCircles_spec D s).2.2 h)).1

private theorem mem_findCircleOf (D : LinkDiagram) (s : Nat) (h : Fin (4 * D.crossings)) :
    h.val ∈ (crossingCircles D s)[findCircleOf h.val (crossingCircles D s)]'(findCircleOf_lt D s h) :=
  (findCircleOf_spec (crossingCircles D s) h.val ((crossingCircles_spec D s).2.2 h)).2

private theorem findCircleOf_unique (D : LinkDiagram) (s : Nat)
    {i : Nat} (hi : i < (crossingCircles D s).length) (h : Fin (4 * D.crossings))
    (hIn : h.val ∈ (crossingCircles D s)[i]'hi) :
    findCircleOf h.val (crossingCircles D s) = i := by
  have hLt := findCircleOf_lt D s h
  have hMem := mem_findCircleOf D s h
  have hDisj := (crossingCircles_spec D s).2.1
  cases Nat.decLt (findCircleOf h.val (crossingCircles D s)) i with
  | isTrue h1 => exact False.elim (hDisj _ _ hLt hi h1 h hMem hIn)
  | isFalse hGe =>
      cases Nat.decLt i (findCircleOf h.val (crossingCircles D s)) with
      | isTrue h2 => exact False.elim (hDisj _ _ hi hLt h2 h hIn hMem)
      | isFalse hLe => omega0

private theorem findCircleOf_eq_iff (D : LinkDiagram) (s : Nat)
    (x y : Fin (4 * D.crossings)) :
    findCircleOf x.val (crossingCircles D s) = findCircleOf y.val (crossingCircles D s) ↔
      sameCircle D (maskToState s) x y := by
  have hSpec := (crossingCircles_spec D s).1
  have hLtX := findCircleOf_lt D s x
  have hMemX := mem_findCircleOf D s x
  rcases hSpec _ (list_getElem_mem_kh _ _ hLtX) with ⟨rep, _, hRep⟩
  constructor
  · intro hEq
    have hMemY : y.val ∈ (crossingCircles D s)[findCircleOf x.val (crossingCircles D s)]'hLtX := by
      have hY := mem_findCircleOf D s y
      rw [list_getElem_idx_congr hEq.symm (findCircleOf_lt D s y) hLtX] at hY
      exact hY
    exact sameCircle_trans D (maskToState s)
      (sameCircle_symm D (maskToState s) ((hRep x).mp hMemX)) ((hRep y).mp hMemY)
  · intro hSame
    have hRepX : sameCircle D (maskToState s) rep x := (hRep x).mp hMemX
    have hRepY : sameCircle D (maskToState s) rep y := sameCircle_trans D (maskToState s) hRepX hSame
    exact (findCircleOf_unique D s hLtX y ((hRep y).mpr hRepY)).symm

private def circleHeadAux (D : LinkDiagram) (s : Nat) (c : Fin (crossingCircles D s).length) :
    (xs : List Nat) → (crossingCircles D s)[c.val]'c.isLt = xs → Fin (4 * D.crossings)
  | [], hCirc =>
      False.elim (by
        rcases (crossingCircles_spec D s).1 _ (list_getElem_mem_kh _ c.val c.isLt) with ⟨rep, _, hSpec⟩
        have hIn : rep.val ∈ (crossingCircles D s)[c.val]'c.isLt :=
          (hSpec rep).mpr (sameCircle_refl D (maskToState s) rep)
        rw [hCirc] at hIn; cases hIn)
  | v :: _, hCirc =>
      ⟨v, by
        rcases (crossingCircles_spec D s).1 _ (list_getElem_mem_kh _ c.val c.isLt) with ⟨_, hLt, _⟩
        exact hLt v (by rw [hCirc]; exact List.mem_cons_self)⟩

private def circleHead (D : LinkDiagram) (s : Nat) (c : Fin (crossingCircles D s).length) :
    Fin (4 * D.crossings) :=
  circleHeadAux D s c ((crossingCircles D s)[c.val]'c.isLt) rfl

private theorem circleHeadAux_mem (D : LinkDiagram) (s : Nat) (c : Fin (crossingCircles D s).length) :
    ∀ (xs : List Nat) (hCirc : (crossingCircles D s)[c.val]'c.isLt = xs),
      (circleHeadAux D s c xs hCirc).val ∈ xs
  | [], hCirc =>
      False.elim (by
        rcases (crossingCircles_spec D s).1 _ (list_getElem_mem_kh _ c.val c.isLt) with ⟨rep, _, hSpec⟩
        have hIn := (hSpec rep).mpr (sameCircle_refl D (maskToState s) rep)
        rw [hCirc] at hIn; cases hIn)
  | _ :: _, _ => List.mem_cons_self

private theorem circleHead_mem (D : LinkDiagram) (s : Nat) (c : Fin (crossingCircles D s).length) :
    (circleHead D s c).val ∈ (crossingCircles D s)[c.val]'c.isLt :=
  circleHeadAux_mem D s c ((crossingCircles D s)[c.val]'c.isLt) rfl

private theorem findCircleOf_circleHead (D : LinkDiagram) (s : Nat)
    (c : Fin (crossingCircles D s).length) :
    findCircleOf (circleHead D s c).val (crossingCircles D s) = c.val :=
  findCircleOf_unique D s c.isLt (circleHead D s c) (circleHead_mem D s c)

private theorem two_mul_div_two_of_mod_eq_zero {n : Nat} (h : n % 2 = 0) : 2 * (n / 2) = n := by omega0
private theorem two_mul_div_two_add_one_of_mod_ne_zero {n : Nat} (h : n % 2 ≠ 0) :
    2 * (n / 2) + 1 = n := by omega0

private theorem eq_of_two_mul_eq {a b : Nat} (h : 2 * a = 2 * b) : a = b := by omega0
private theorem eq_of_two_mul_add_one_eq {a b : Nat} (h : 2 * a + 1 = 2 * b + 1) : a = b := by omega0
private theorem two_mul_ne_two_mul_add_one (a b : Nat) (h : 2 * a = 2 * b + 1) : False := by omega0

private theorem crossingCircles_length_eq (D : LinkDiagram) (s : Nat) :
    (crossingCircles D s).length = stateCircles D (maskToState s) := by
  let g := stateStep D (maskToState s)
  let O := canonicalOrbitLabeling g
  let cs := crossingCircles D s
  let k := cs.length
  let lbl : Fin (4 * D.crossings) → Fin (2 * k) := fun h =>
    let c : Fin k := ⟨findCircleOf h.val cs, findCircleOf_lt D s h⟩
    let rep := circleHead D s c
    if O.label h = O.label rep then ⟨2 * c.val, by have := c.isLt; omega0⟩
    else ⟨2 * c.val + 1, by have := c.isLt; omega0⟩
  have hLabel : OrbitLabeling g (2 * k) :=
    { label := lbl
      preserved := fun h => by
        dsimp only [lbl]
        have hSame : sameCircle D (maskToState s) h (g.forward h) :=
          sameCircle_step D (maskToState s) h
        have hC : findCircleOf (g.forward h).val cs = findCircleOf h.val cs :=
          ((findCircleOf_eq_iff D s h (g.forward h)).mpr hSame).symm
        have hFinC : (⟨findCircleOf (g.forward h).val cs, findCircleOf_lt D s (g.forward h)⟩ : Fin k) =
            ⟨findCircleOf h.val cs, findCircleOf_lt D s h⟩ := Fin.ext hC
        have hRepEq : circleHead D s ⟨findCircleOf (g.forward h).val cs, findCircleOf_lt D s (g.forward h)⟩ =
            circleHead D s ⟨findCircleOf h.val cs, findCircleOf_lt D s h⟩ :=
          congrArg (circleHead D s) hFinC
        have hPres : O.label (g.forward h) = O.label h := O.preserved h
        apply Fin.ext
        by_cases hEq : O.label h = O.label (circleHead D s ⟨findCircleOf h.val cs, findCircleOf_lt D s h⟩)
        · have hEq' : O.label (g.forward h) =
              O.label (circleHead D s ⟨findCircleOf (g.forward h).val cs, findCircleOf_lt D s (g.forward h)⟩) := by
            rw [hPres, hRepEq]; exact hEq
          rw [ite_eq_left hEq', ite_eq_left hEq]
          change 2 * findCircleOf (g.forward h).val cs = 2 * findCircleOf h.val cs
          rw [hC]
        · have hEq' : O.label (g.forward h) ≠
              O.label (circleHead D s ⟨findCircleOf (g.forward h).val cs, findCircleOf_lt D s (g.forward h)⟩) := by
            rw [hPres, hRepEq]; exact hEq
          rw [ite_eq_right hEq', ite_eq_right hEq]
          change 2 * findCircleOf (g.forward h).val cs + 1 = 2 * findCircleOf h.val cs + 1
          rw [hC]
      represented := fun q => by
        let c : Fin k := ⟨q.val / 2, by have := q.isLt; omega0⟩
        let rep := circleHead D s c
        have hCRep : findCircleOf rep.val cs = c.val := findCircleOf_circleHead D s c
        have hFinCRep : (⟨findCircleOf rep.val cs, findCircleOf_lt D s rep⟩ : Fin k) = c :=
          Fin.ext hCRep
        have hRepSelf : circleHead D s ⟨findCircleOf rep.val cs, findCircleOf_lt D s rep⟩ = rep :=
          congrArg (circleHead D s) hFinCRep
        cases decEq (q.val % 2) 0 with
        | isTrue hEven =>
            refine ⟨rep, ?_⟩
            apply Fin.ext
            dsimp only [lbl]
            rw [hRepSelf, ite_eq_left rfl]
            change 2 * findCircleOf rep.val cs = q.val
            rw [hCRep]
            exact two_mul_div_two_of_mod_eq_zero hEven
        | isFalse hOdd =>
            let repE := (edgeInv D).forward rep
            have hSameE : sameCircle D (maskToState s) rep repE :=
              sameCircle_edge D (maskToState s) rep
            have hCE : findCircleOf repE.val cs = c.val :=
              ((findCircleOf_eq_iff D s rep repE).mpr hSameE).symm.trans hCRep
            have hFinCE : (⟨findCircleOf repE.val cs, findCircleOf_lt D s repE⟩ : Fin k) = c :=
              Fin.ext hCE
            have hRepE : circleHead D s ⟨findCircleOf repE.val cs, findCircleOf_lt D s repE⟩ = rep :=
              congrArg (circleHead D s) hFinCE
            have hNe : O.label repE ≠ O.label rep := edge_changes_orbit D (maskToState s) rep
            refine ⟨repE, ?_⟩
            apply Fin.ext
            dsimp only [lbl]
            rw [hRepE, ite_eq_right hNe]
            change 2 * findCircleOf repE.val cs + 1 = q.val
            rw [hCE]
            exact two_mul_div_two_add_one_of_mod_ne_zero hOdd
      separated := fun a b hab => by
        dsimp only [lbl] at hab
        let ca : Fin k := ⟨findCircleOf a.val cs, findCircleOf_lt D s a⟩
        let cb : Fin k := ⟨findCircleOf b.val cs, findCircleOf_lt D s b⟩
        let ra := circleHead D s ca
        let rb := circleHead D s cb
        have hVal := congrArg Fin.val hab
        by_cases ha : O.label a = O.label ra <;> by_cases hb : O.label b = O.label rb
        · rw [ite_eq_left ha, ite_eq_left hb] at hVal
          have hCeq : ca = cb := Fin.ext (eq_of_two_mul_eq hVal)
          have hReq : ra = rb := congrArg (circleHead D s) hCeq
          exact O.separated a b (ha.trans (hReq ▸ hb.symm))
        · rw [ite_eq_left ha, ite_eq_right hb] at hVal
          exact False.elim (two_mul_ne_two_mul_add_one ca.val cb.val hVal)
        · rw [ite_eq_right ha, ite_eq_left hb] at hVal
          exact False.elim (two_mul_ne_two_mul_add_one cb.val ca.val hVal.symm)
        · rw [ite_eq_right ha, ite_eq_right hb] at hVal
          have hCeq : ca = cb := Fin.ext (eq_of_two_mul_add_one_eq hVal)
          have hReq : ra = rb := congrArg (circleHead D s) hCeq
          have hSameA : sameCircle D (maskToState s) ra a :=
            (findCircleOf_eq_iff D s ra a).mp (findCircleOf_circleHead D s ca)
          have hSameB : sameCircle D (maskToState s) rb b :=
            (findCircleOf_eq_iff D s rb b).mp (findCircleOf_circleHead D s cb)
          have hOppA : O.label a = O.label ((edgeInv D).forward ra) := by
            rcases sameCircle_symm D (maskToState s) hSameA with h1 | h2
            · exact False.elim (ha h1)
            · exact h2
          have hOppB : O.label b = O.label ((edgeInv D).forward rb) := by
            rcases sameCircle_symm D (maskToState s) hSameB with h1 | h2
            · exact False.elim (hb h1)
            · exact h2
          exact O.separated a b (hOppA.trans (hReq ▸ hOppB.symm)) }
  have hOrb : 2 * k = orbitCount g := orbitCount_eq_of_labeling hLabel
  have hTwo : 2 * stateCircles D (maskToState s) = orbitCount g :=
    two_mul_stateCircles D (maskToState s)
  change k = stateCircles D (maskToState s)
  omega0

/-- Exact correspondence between the Khovanov circle tracer `stateCircleCount D s` and the
Kauffman bracket circle count `totalCircles D (maskToState s)`. -/
theorem stateCircleCount_eq_totalCircles (D : LinkDiagram) (s : Nat) :
    stateCircleCount D s = totalCircles D (maskToState s) := by
  unfold stateCircleCount totalCircles
  rw [crossingCircles_length_eq D s, Nat.add_comm]

/-! ## Bitmask arithmetic and differential bidegree `(+1, 0)` -/

private theorem nat_div_div_eq_div_mul (a b c : Nat) (hb : 0 < b) (hc : 0 < c) :
    (a / b) / c = a / (b * c) := by
  have hbc : 0 < b * c := Nat.mul_pos hb hc
  have h1 := Data.Nat.Division.mod_add_div a b
  have h2 := Data.Nat.Division.mod_add_div (a / b) c
  have hRem1 : a % b < b := Nat.mod_lt a hb
  have hRem2 : (a / b) % c < c := Nat.mod_lt (a / b) hc
  have hRemSmall : a % b + b * ((a / b) % c) < b * c := by
    have hLe : (a / b) % c + 1 ≤ c := hRem2
    have hMul : b * ((a / b) % c + 1) ≤ b * c := Nat.mul_le_mul_left b hLe
    rw [Nat.mul_add, Nat.mul_one] at hMul
    omega0
  have hDecomp : a = (b * c) * ((a / b) / c) + (a % b + b * ((a / b) % c)) := by
    have hA : a = a % b + b * ((a / b) % c + c * ((a / b) / c)) := by
      rw [h2]; exact h1.symm
    rw [Nat.mul_add, ← Nat.mul_assoc] at hA
    omega0
  conv => rhs; rw [hDecomp]
  rw [Data.Nat.Division.mul_add_div hbc, Data.Nat.Division.div_eq_of_lt hRemSmall, Nat.add_zero]

/-- Setting bit `idx` sets that bit to `true`. -/
theorem getBit_setBit_same (s idx : Nat) (hZero : getBit s idx = false) :
    getBit (setBit s idx) idx = true := by
  unfold getBit at hZero ⊢
  unfold setBit
  have hPos : 0 < 2 ^ idx := Nat.pow_pos (by omega0)
  have hDiv : (s + 2 ^ idx) / 2 ^ idx = s / 2 ^ idx + 1 := by
    have hEq : s + 2 ^ idx = 2 ^ idx * 1 + s := by rw [Nat.mul_one, Nat.add_comm]
    rw [hEq, Data.Nat.Division.mul_add_div hPos, Nat.add_comm]
  rw [hDiv]
  have hMod : (s / 2 ^ idx) % 2 ≠ 1 := fun h => by
    have hT : decide ((s / 2 ^ idx) % 2 = 1) = true := decide_eq_true h
    rw [hT] at hZero; cases hZero
  have hMod1 : (s / 2 ^ idx + 1) % 2 = 1 := by omega0
  exact decide_eq_true hMod1

private theorem nat_two_pow_add (a : Nat) : ∀ b : Nat, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | 0 => (Nat.mul_one (2 ^ a)).symm
  | b + 1 => by
      change 2 ^ (a + b) * 2 = 2 ^ a * (2 ^ b * 2)
      rw [nat_two_pow_add a b, Nat.mul_assoc]

private theorem nat_two_pow_pos : ∀ n : Nat, 0 < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
      have ih := nat_two_pow_pos n
      change 0 < 2 ^ n * 2
      omega0

private theorem nat_mul_le_mul_left_kh (a : Nat) {b c : Nat} (h : b ≤ c) : a * b ≤ a * c := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | succ k ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      omega0

/-- Setting bit `idx` leaves strictly lower bits `k < idx` unchanged. -/
theorem getBit_setBit_lt (s idx k : Nat) (hLt : k < idx) :
    getBit (setBit s idx) k = getBit s k := by
  unfold getBit setBit
  have hPos : 0 < 2 ^ k := nat_two_pow_pos k
  have hSplit : 2 ^ idx = 2 ^ k * (2 * 2 ^ (idx - k - 1)) := by
    have h1 : idx = k + (1 + (idx - k - 1)) := by omega0
    conv => lhs; rw [h1]
    rw [nat_two_pow_add, nat_two_pow_add]
  have hDiv : (s + 2 ^ idx) / 2 ^ k = 2 * 2 ^ (idx - k - 1) + s / 2 ^ k := by
    rw [hSplit, Nat.add_comm]
    exact Data.Nat.Division.mul_add_div hPos (2 * 2 ^ (idx - k - 1)) s
  rw [hDiv]
  have hMod : (2 * 2 ^ (idx - k - 1) + s / 2 ^ k) % 2 = (s / 2 ^ k) % 2 := by omega0
  rw [hMod]

private theorem nat_mod2_eq_zero_of_ne_one {n : Nat} (h : n % 2 ≠ 1) : n % 2 = 0 := by omega0

private theorem nat_lt_double_of_lt {a b : Nat} (h : a < b) : a < b * 2 := by omega0

private theorem nat_add_lt_double_of_lt {a b : Nat} (h : a < b) : a + b < b * 2 := by omega0

private theorem nat_mod_lt_aux (d : Nat) (hPos : 0 < d) :
    ∀ fuel s : Nat, s < fuel → s % d < d
  | 0, s, hF => False.elim (Nat.not_lt_zero s hF)
  | fuel + 1, s, hF => by
      cases Nat.decLe d s with
      | isTrue hGe =>
          rw [Data.Nat.Remainder.mod_eq, ite_eq_left ⟨hPos, hGe⟩]
          exact nat_mod_lt_aux d hPos fuel (s - d) (by omega0)
      | isFalse hLt =>
          rw [Data.Nat.Remainder.mod_eq, ite_eq_right (fun h => hLt h.2)]
          exact Nat.lt_of_not_ge hLt

private theorem nat_mod_lt_kh (s : Nat) {d : Nat} (hPos : 0 < d) : s % d < d :=
  nat_mod_lt_aux d hPos (s + 1) s (Nat.lt_succ_self s)

private theorem nat_even_add_two_le {a b : Nat} (hEven : a % 2 = 0) (hLt : a < 2 * b) :
    a + 2 ≤ 2 * b := by omega0

private theorem nat_idx_split {idx c : Nat} (hIdx : idx < c) :
    idx + (1 + (c - idx - 1)) = c := by omega0

/-- Doubling identity `2 * n = n + n` on naturals. -/
theorem nat_mul_two_eq_add (n : Nat) : n * 2 = n + n := by omega0

private theorem nat_add_lt_of_decomp {s r pq p c : Nat}
    (hQ : r + pq = s) (hRem : r < p) (hMulLe : pq + p + p ≤ c) :
    s + p < c := by omega0

private theorem getBit_setBit_gt (s idx k : Nat) (hZero : getBit s idx = false) (hGt : idx < k) :
    getBit (setBit s idx) k = getBit s k := by
  unfold getBit at hZero ⊢
  unfold setBit
  have hMod0 : (s / 2 ^ idx) % 2 = 0 := nat_mod2_eq_zero_of_ne_one (fun h => by
    have hT : decide ((s / 2 ^ idx) % 2 = 1) = true := decide_eq_true h
    rw [hT] at hZero; cases hZero)
  have hPosIdx : 0 < 2 ^ idx := nat_two_pow_pos idx
  have hPos2 : 0 < 2 ^ (idx + 1) := nat_two_pow_pos (idx + 1)
  have hPosRest : 0 < 2 ^ (k - (idx + 1)) := nat_two_pow_pos (k - (idx + 1))
  have hDivStep : (s + 2 ^ idx) / 2 ^ (idx + 1) = s / 2 ^ (idx + 1) := by
    have hQ := Data.Nat.Division.mod_add_div s (2 ^ idx)
    have hR1 : s % 2 ^ idx < 2 ^ idx := nat_mod_lt_kh s hPosIdx
    let q := (s / 2 ^ idx) / 2
    have hS : s = 2 ^ (idx + 1) * q + s % 2 ^ idx := by
      have hPow : 2 ^ (idx + 1) = 2 ^ idx * 2 := rfl
      rw [hPow, Nat.mul_assoc, two_mul_div_two_of_mod_eq_zero hMod0, Nat.add_comm]
      exact hQ.symm
    have hS' : s + 2 ^ idx = 2 ^ (idx + 1) * q + (s % 2 ^ idx + 2 ^ idx) := by
      conv => lhs; rw [hS]
      exact Nat.add_assoc _ _ _
    have hRem1 : s % 2 ^ idx < 2 ^ (idx + 1) := nat_lt_double_of_lt hR1
    have hRem2 : s % 2 ^ idx + 2 ^ idx < 2 ^ (idx + 1) := nat_add_lt_double_of_lt hR1
    have hD1 : (2 ^ (idx + 1) * q + s % 2 ^ idx) / 2 ^ (idx + 1) = q := by
      rw [Data.Nat.Division.mul_add_div hPos2, Data.Nat.Division.div_eq_of_lt hRem1, Nat.add_zero]
    have hD2 : (2 ^ (idx + 1) * q + (s % 2 ^ idx + 2 ^ idx)) / 2 ^ (idx + 1) = q := by
      rw [Data.Nat.Division.mul_add_div hPos2, Data.Nat.Division.div_eq_of_lt hRem2, Nat.add_zero]
    rw [hS', hD2]
    conv => rhs; rw [hS]
    exact hD1.symm
  have hSplit : 2 ^ k = 2 ^ (idx + 1) * 2 ^ (k - (idx + 1)) := by
    have h1 : idx + 1 + (k - (idx + 1)) = k := by clear hZero hMod0 hDivStep; omega0
    rw [← nat_two_pow_add, h1]
  rw [hSplit, ← nat_div_div_eq_div_mul _ _ _ hPos2 hPosRest,
      ← nat_div_div_eq_div_mul _ _ _ hPos2 hPosRest, hDivStep]

private theorem getBit_setBit_ne (s idx k : Nat) (hZero : getBit s idx = false) (hNe : k ≠ idx) :
    getBit (setBit s idx) k = getBit s k := by
  cases Nat.decLt k idx with
  | isTrue hLt => exact getBit_setBit_lt s idx k hLt
  | isFalse hGe => exact getBit_setBit_gt s idx k hZero (by clear hZero; omega0)

private theorem setBit_lt_two_pow {s idx c : Nat} (hLt : s < 2 ^ c) (hIdx : idx < c)
    (hZero : getBit s idx = false) : setBit s idx < 2 ^ c := by
  unfold getBit at hZero
  unfold setBit
  have hMod0 : (s / 2 ^ idx) % 2 = 0 := nat_mod2_eq_zero_of_ne_one (fun h => by
    have hT : decide ((s / 2 ^ idx) % 2 = 1) = true := decide_eq_true h
    rw [hT] at hZero; cases hZero)
  clear hZero
  have hPosIdx : 0 < 2 ^ idx := nat_two_pow_pos idx
  have hQ := Data.Nat.Division.mod_add_div s (2 ^ idx)
  have hRem : s % 2 ^ idx < 2 ^ idx := nat_mod_lt_kh s hPosIdx
  have hSplit : 2 ^ c = 2 ^ idx * (2 * 2 ^ (c - idx - 1)) := by
    have h1 : idx + (1 + (c - idx - 1)) = c := nat_idx_split hIdx
    conv => lhs; rw [← h1]
    rw [nat_two_pow_add, nat_two_pow_add]
  have hDivLt : s / 2 ^ idx < 2 * 2 ^ (c - idx - 1) :=
    Data.Nat.Division.div_lt_of_lt_mul (hSplit ▸ hLt)
  have hEvenLt : s / 2 ^ idx + 2 ≤ 2 * 2 ^ (c - idx - 1) := nat_even_add_two_le hMod0 hDivLt
  have hMulLe : 2 ^ idx * (s / 2 ^ idx + 2) ≤ 2 ^ c := by
    rw [hSplit]; exact nat_mul_le_mul_left_kh (2 ^ idx) hEvenLt
  have hExp : 2 ^ idx * (s / 2 ^ idx + 2) = 2 ^ idx * (s / 2 ^ idx) + 2 ^ idx + 2 ^ idx := by
    rw [Nat.mul_add, nat_mul_two_eq_add (2 ^ idx), ← Nat.add_assoc]
  rw [hExp] at hMulLe
  exact nat_add_lt_of_decomp hQ hRem hMulLe

private theorem popCountAux_setBit (s idx : Nat) (hZero : getBit s idx = false) :
    ∀ n : Nat, idx < n → popCountAux (setBit s idx) n = popCountAux s n + 1
  | 0, h => False.elim (Nat.not_lt_zero _ h)
  | n + 1, h => by
      change popCountAux (setBit s idx) n + (if getBit (setBit s idx) n = true then 1 else 0) =
        (popCountAux s n + if getBit s n = true then 1 else 0) + 1
      cases Nat.decLt idx n with
      | isTrue hLt =>
          have hNe : n ≠ idx := by omega0
          rw [popCountAux_setBit s idx hZero n hLt, getBit_setBit_ne s idx n hZero hNe]
          omega0
      | isFalse hGe =>
          have hEq : n = idx := by omega0
          subst hEq
          have hPre : popCountAux (setBit s n) n = popCountAux s n := by
            suffices ∀ m ≤ n, popCountAux (setBit s n) m = popCountAux s m from this n (Nat.le_refl n)
            intro m
            induction m with
            | zero => intro _; rfl
            | succ k ih =>
                intro hk
                change popCountAux (setBit s n) k + (if getBit (setBit s n) k = true then 1 else 0) =
                  popCountAux s k + (if getBit s k = true then 1 else 0)
                rw [ih (Nat.le_of_succ_le hk), getBit_setBit_ne s n k hZero (by omega0)]
          rw [hPre, getBit_setBit_same s n hZero, hZero]
          rfl

/-- `popCountAux width mask` is at most `width`. -/
theorem popCountAux_le (s : Nat) : ∀ n : Nat, popCountAux s n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
      have ih := popCountAux_le s n
      change popCountAux s n + (if getBit s n = true then 1 else 0) ≤ n + 1
      cases getBit s n with
      | false => rw [ite_eq_right (by decide : false ≠ true)]; omega0
      | true => rw [ite_eq_left rfl]; omega0

private theorem popCountAux_zero : ∀ n : Nat, popCountAux 0 n = 0
  | 0 => rfl
  | n + 1 => by
      change popCountAux 0 n + (if getBit 0 n = true then 1 else 0) = 0
      have hB : getBit 0 n = false := by
        unfold getBit; rw [Nat.zero_div]; rfl
      rw [popCountAux_zero n, hB]
      rfl

private theorem getBit_zero (k : Nat) : getBit 0 k = false := by
  unfold getBit; rw [Nat.zero_div]; rfl

private theorem natRangeAux_length : ∀ (n : Nat) (acc : List Nat),
    (natRangeAux n acc).length = n + acc.length
  | 0, acc => (Nat.zero_add acc.length).symm
  | n + 1, acc => by
      change (natRangeAux n (n :: acc)).length = (n + 1) + acc.length
      rw [natRangeAux_length n (n :: acc)]
      change n + (acc.length + 1) = (n + 1) + acc.length
      omega0

private theorem natRange_length (n : Nat) : (natRange n).length = n := by
  unfold natRange
  rw [natRangeAux_length n []]
  exact Nat.add_zero n

private theorem natRangeAux_getElem_tail :
    ∀ (k : Nat) (ys : List Nat) (j : Nat)
      (h1 : k + j < (natRangeAux k ys).length) (h2 : j < ys.length),
      (natRangeAux k ys)[k + j]'h1 = ys[j]'h2
  | 0, ys, j, h1, h2 =>
      list_getElem_idx_congr (Nat.zero_add j) h1 h2
  | k + 1, ys, j, h1, h2 => by
      have hShift : (k + 1) + j = k + (j + 1) := by omega0
      have h1' : k + (j + 1) < (natRangeAux k (k :: ys)).length := by
        rw [← hShift]; exact h1
      exact (list_getElem_idx_congr hShift h1 h1').trans
        (natRangeAux_getElem_tail k (k :: ys) (j + 1) h1' (Nat.succ_lt_succ h2))

private theorem natRangeAux_getElem : ∀ (n : Nat) (acc : List Nat) (i : Nat)
    (hi : i < (natRangeAux n acc).length),
    i < n → (natRangeAux n acc)[i]'hi = i
  | 0, _, _, _, h => False.elim (Nat.not_lt_zero _ h)
  | n + 1, acc, i, hi, hLt => by
      change (natRangeAux n (n :: acc))[i]'hi = i
      cases Nat.decLt i n with
      | isTrue hIn => exact natRangeAux_getElem n (n :: acc) i hi hIn
      | isFalse hGe =>
          have hiEq : i = n := by omega0
          subst hiEq
          have h1 : i + 0 < (natRangeAux i (i :: acc)).length := by
            rw [Nat.add_zero]; exact hi
          exact (list_getElem_idx_congr (Nat.add_zero i).symm hi h1).trans
            (natRangeAux_getElem_tail i (i :: acc) 0 h1 (Nat.zero_lt_succ _))

private theorem natRange_getElem (n i : Nat) (hi : i < (natRange n).length) :
    (natRange n)[i]'hi = i :=
  natRangeAux_getElem n [] i hi (by rw [natRange_length] at hi; exact hi)

/-- Membership in `natRange n` is equivalent to `x < n`. -/
theorem mem_natRange_iff (n x : Nat) : x ∈ natRange n ↔ x < n := by
  constructor
  · intro hIn
    rcases list_mem_iff_exists_getElem hIn with ⟨i, hi, hEq⟩
    rw [natRange_getElem n i hi] at hEq
    rw [← hEq]; rw [natRange_length] at hi; exact hi
  · intro hLt
    have hi : x < (natRange n).length := by rw [natRange_length]; exact hLt
    have hEq := natRange_getElem n x hi
    rw [← hEq]; exact list_getElem_mem_kh (natRange n) x hi

private theorem list_getElem?_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length),
      (xs.map f)[i]? = some (f (xs[i]'hi))
  | [], _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _ => rfl
  | _ :: rest, i + 1, hi => list_getElem?_map f rest i (Nat.lt_of_succ_lt_succ hi)

/-- Looking up a valid state `s < 2 ^ D.crossings` in `buildCircleTable D` returns `crossingCircles D s`. -/
theorem lookupCircles_buildCircleTable (D : LinkDiagram) {s : Nat}
    (hLt : s < 2 ^ D.crossings) :
    lookupCircles (buildCircleTable D) s = crossingCircles D s := by
  unfold lookupCircles buildCircleTable
  have hRangeLt : s < (natRange (2 ^ D.crossings)).length := by
    rw [natRange_length]; exact hLt
  rw [list_getElem?_map (crossingCircles D) (natRange (2 ^ D.crossings)) s hRangeLt,
      natRange_getElem (2 ^ D.crossings) s hRangeLt]

private theorem mem_flatMap_elim {α β : Type} {f : α → List β} {y : β} :
    ∀ {xs : List α}, y ∈ xs.flatMap f → ∃ x ∈ xs, y ∈ f x
  | [], h => by cases h
  | x :: rest, h => by
      change y ∈ f x ++ rest.flatMap f at h
      match mem_append_elim_kh h with
      | Or.inl hL => exact ⟨x, List.mem_cons_self, hL⟩
      | Or.inr hR =>
          rcases mem_flatMap_elim hR with ⟨a, ha, hIn⟩
          exact ⟨a, List.mem_cons_of_mem _ ha, hIn⟩

private theorem mem_flatMap_intro {α β : Type} {f : α → List β} {x : α} {y : β} :
    ∀ {xs : List α}, x ∈ xs → y ∈ f x → y ∈ xs.flatMap f
  | [], h, _ => by cases h
  | a :: rest, h, hy => by
      change y ∈ f a ++ rest.flatMap f
      cases h with
      | head => exact mem_append_left_kh hy
      | tail _ hIn => exact mem_append_right_kh (f a) (mem_flatMap_intro hIn hy)

/-- **Unconditional homological degree `+1` of every Khovanov edge map**: every output basis
element `b'` of `edgeMapTerms D idx b` has `homDeg D b'.state = homDeg D b.state + 1`. -/
theorem edgeMapTerms_homDeg (D : LinkDiagram) (idx : Nat) (b b' : ChainBasis) (sgn : Int)
    (hMem : (b', sgn) ∈ edgeMapTerms D idx b) :
    homDeg D b'.state = homDeg D b.state + 1 := by
  unfold edgeMapTerms edgeMapTermsTable at hMem
  cases Nat.decLt idx D.crossings with
  | isFalse hGe => rw [ite_eq_right hGe] at hMem; cases hMem
  | isTrue hLt =>
      rw [ite_eq_left hLt] at hMem
      cases hBit : getBit b.state idx with
      | true => rw [hBit, ite_eq_left rfl] at hMem; cases hMem
      | false =>
          rw [hBit, ite_eq_right (by decide : false ≠ true)] at hMem
          dsimp only at hMem
          have hStateEq : b'.state = setBit b.state idx := by
            split at hMem
            · split at hMem
              · cases hMem
              · cases hMem with
                | head => rfl
                | tail _ h => cases h
            · split at hMem
              · cases hMem with
                | head => rfl
                | tail _ h => cases h
              · cases hMem with
                | head => rfl
                | tail _ h1 =>
                    cases h1 with
                    | head => rfl
                    | tail _ h2 => cases h2
          unfold homDeg
          rw [hStateEq, popCountAux_setBit b.state idx hBit D.crossings hLt]
          omega0

/-- **Unconditional homological degree `+1` of the Khovanov differential**: every output basis
element `b'` of `diffBasis D b` has `homDeg D b'.state = homDeg D b.state + 1`. -/
theorem diffBasis_homDeg (D : LinkDiagram) (b b' : ChainBasis) (sgn : Int)
    (hMem : (b', sgn) ∈ diffBasis D b) :
    homDeg D b'.state = homDeg D b.state + 1 := by
  unfold diffBasis diffBasisTable at hMem
  rcases mem_flatMap_elim hMem with ⟨idx, _, hEdge⟩
  exact edgeMapTerms_homDeg D idx b b' sgn hEdge

/-- Every edge of the smoothing cube of `D` changes the circle count (no 1→1 virtual saddles).
Holds for every classical planar link diagram. -/
def IsClassicalCube (D : LinkDiagram) : Prop :=
  ∀ (s : Fin D.crossings → Bool) (k : Fin D.crossings),
    stateCircles D (flipState s k) ≠ stateCircles D s

private theorem maskToState_setBit_eq_flipState (D : LinkDiagram) (s idx : Nat)
    (hIdx : idx < D.crossings) (hZero : getBit s idx = false) (k : Fin D.crossings) :
    maskToState (setBit s idx) k = flipState (maskToState s) ⟨idx, hIdx⟩ k := by
  unfold maskToState flipState
  cases decEq k.val idx with
  | isTrue hEq =>
      have hFin : k = ⟨idx, hIdx⟩ := Fin.ext hEq
      rw [hFin, ite_eq_left rfl, getBit_setBit_same s idx hZero]
      change true = !(getBit s idx)
      rw [hZero]; rfl
  | isFalse hNe =>
      have hFin : k ≠ ⟨idx, hIdx⟩ := fun h => hNe (congrArg Fin.val h)
      rw [ite_eq_right hFin, getBit_setBit_ne s idx k.val hZero hNe]

private theorem smoothMate_flip_eq_other (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (k : Fin D.crossings) (h : Fin (4 * D.crossings)) (hOther : h.val / 4 ≠ k.val) :
    smoothInvFwd D (flipState s k) h = smoothInvFwd D s h := by
  let c : Fin D.crossings := ⟨h.val / 4, by have := h.isLt; omega0⟩
  let r := h.val % 4
  have hr : r < 4 := by omega0
  have hSub : h = ⟨4 * c.val + r, by have := c.isLt; omega0⟩ :=
    Fin.ext (by change h.val = 4 * (h.val / 4) + h.val % 4; omega0)
  apply Fin.ext
  rw [hSub, smoothInvFwd_eval D (flipState s k) c r hr, smoothInvFwd_eval D s c r hr]
  have hNe : c ≠ k := fun hEq => hOther (congrArg Fin.val hEq)
  unfold flipState
  rw [ite_eq_right hNe]

private theorem sameCircle_flip_unchanged (D : LinkDiagram) (s₁ s₂ : Fin D.crossings → Bool)
    (k : Fin D.crossings)
    (hAgree : ∀ c : Fin D.crossings, c.val ≠ k.val → s₁ c = s₂ c)
    (x : Fin (4 * D.crossings))
    (hAvoid : ∀ r (_hr : r < 4), ¬ sameCircle D s₁ x ⟨4 * k.val + r, by have := k.isLt; omega0⟩) :
    ∀ y : Fin (4 * D.crossings), sameCircle D s₁ x y ↔ sameCircle D s₂ x y := by
  have hNotAtK : ∀ z : Fin (4 * D.crossings), sameCircle D s₁ x z → z.val / 4 ≠ k.val := by
    intro z hz hDiv
    have hMod : z.val % 4 < 4 := Nat.mod_lt z.val (by decide)
    have hZ : z = ⟨4 * k.val + z.val % 4, by have := k.isLt; omega0⟩ :=
      Fin.ext (by change z.val = 4 * k.val + z.val % 4; omega0)
    rw [hZ] at hz
    exact hAvoid (z.val % 4) hMod hz
  have hStepAgree : ∀ z : Fin (4 * D.crossings), sameCircle D s₁ x z →
      (stateStep D s₂).forward z = (stateStep D s₁).forward z := by
    intro z hz
    have hE : sameCircle D s₁ x ((edgeInv D).forward z) :=
      sameCircle_trans D s₁ hz (sameCircle_edge D s₁ z)
    have hNeK := hNotAtK ((edgeInv D).forward z) hE
    let eZ := (edgeInv D).forward z
    let c : Fin D.crossings := ⟨eZ.val / 4, by have := eZ.isLt; omega0⟩
    let r := eZ.val % 4
    have hr : r < 4 := by omega0
    have hSub : eZ = ⟨4 * c.val + r, by have := c.isLt; omega0⟩ :=
      Fin.ext (by change eZ.val = 4 * (eZ.val / 4) + eZ.val % 4; omega0)
    apply Fin.ext
    change (smoothInvFwd D s₂ eZ).val = (smoothInvFwd D s₁ eZ).val
    rw [hSub, smoothInvFwd_eval D s₂ c r hr, smoothInvFwd_eval D s₁ c r hr,
        hAgree c hNeK]
  have hIterAgree : ∀ (t : Nat) (z : Fin (4 * D.crossings)), sameCircle D s₁ x z →
      iterateForward (stateStep D s₂) t z = iterateForward (stateStep D s₁) t z := by
    intro t
    induction t with
    | zero => intro _ _; rfl
    | succ t ih =>
        intro z hz
        rw [iterateForward_succ, iterateForward_succ, ih z hz]
        have hSameT : sameCircle D s₁ x (iterateForward (stateStep D s₁) t z) := by
          have hOrb : (canonicalOrbitLabeling (stateStep D s₁)).label
              (iterateForward (stateStep D s₁) t z) =
              (canonicalOrbitLabeling (stateStep D s₁)).label z :=
            orbitLabeling_iterate (canonicalOrbitLabeling (stateStep D s₁)) t z
          exact sameCircle_trans D s₁ hz (Or.inl hOrb.symm)
        exact hStepAgree _ hSameT
  have hIterAgreeBack : ∀ (t : Nat) (z : Fin (4 * D.crossings)), sameCircle D s₁ x z →
      iterateForward (stateStep D s₁) t z = iterateForward (stateStep D s₂) t z :=
    fun t z hz => (hIterAgree t z hz).symm
  intro y
  let O1 := canonicalOrbitLabeling (stateStep D s₁)
  let O2 := canonicalOrbitLabeling (stateStep D s₂)
  constructor
  · intro h1
    rcases h1 with hOrb | hOpp
    · rcases O1.separated x y hOrb with ⟨t, ht⟩
      have h2 := hIterAgree t x (sameCircle_refl D s₁ x)
      rw [ht] at h2
      have hLab := orbitLabeling_iterate O2 t x
      rw [h2] at hLab
      exact Or.inl hLab.symm
    · have hE : O1.label ((edgeInv D).forward x) = O1.label y := by
        have h := edge_respects_orbit D s₁ hOpp
        rw [edgeInv_fwd_inv D] at h; exact h
      rcases O1.separated ((edgeInv D).forward x) y hE with ⟨t, ht⟩
      have h2 := hIterAgree t ((edgeInv D).forward x) (sameCircle_edge D s₁ x)
      rw [ht] at h2
      have hLab := orbitLabeling_iterate O2 t ((edgeInv D).forward x)
      rw [h2] at hLab
      have hLabE := edge_respects_orbit D s₂ hLab
      rw [edgeInv_fwd_inv D] at hLabE
      exact Or.inr hLabE.symm
  · intro h2
    rcases h2 with hOrb | hOpp
    · rcases O2.separated x y hOrb with ⟨t, ht⟩
      have h1 := hIterAgreeBack t x (sameCircle_refl D s₁ x)
      rw [ht] at h1
      have hLab := orbitLabeling_iterate O1 t x
      rw [h1] at hLab
      exact Or.inl hLab.symm
    · have hE : O2.label ((edgeInv D).forward x) = O2.label y := by
        have h := edge_respects_orbit D s₂ hOpp
        rw [edgeInv_fwd_inv D] at h; exact h
      rcases O2.separated ((edgeInv D).forward x) y hE with ⟨t, ht⟩
      have h1 := hIterAgreeBack t ((edgeInv D).forward x) (sameCircle_edge D s₁ x)
      rw [ht] at h1
      have hLab := orbitLabeling_iterate O1 t ((edgeInv D).forward x)
      rw [h1] at hLab
      have hLabE := edge_respects_orbit D s₁ hLab
      rw [edgeInv_fwd_inv D] at hLabE
      exact Or.inr hLabE.symm

private theorem nat_eq_four_mul_add {x k r : Nat} (hDiv : x / 4 = k) (hMod : x % 4 = r) :
    x = 4 * k + r := by omega0

private theorem nat_lt_of_not_lt_of_le {a b : Nat} (hLe : a ≤ b + 1) (hNotLe : ¬ a ≤ b) :
    a = b + 1 := by omega0

private theorem nat_eq_of_lt_succ_of_not_lt {a b : Nat} (hLt : a < b + 1) (hNotLt : ¬ a < b) :
    a = b := by omega0

private theorem nat_not_mod4_ge4 {x r : Nat} (h : x % 4 = r + 4) : False := by omega0

private theorem flip_merge_connects (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (k : Fin D.crossings)
    (hDiff : ¬ sameCircle D s
      ⟨4 * k.val, by have := k.isLt; omega0⟩
      ⟨4 * k.val + 1, by have := k.isLt; omega0⟩) :
    sameCircle D (flipState s k)
      ⟨4 * k.val, by have := k.isLt; omega0⟩
      ⟨4 * k.val + 1, by have := k.isLt; omega0⟩ := by
  let h0 : Fin (4 * D.crossings) := ⟨4 * k.val, by have := k.isLt; omega0⟩
  let h1 : Fin (4 * D.crossings) := ⟨4 * k.val + 1, by have := k.isLt; omega0⟩
  let hA : Fin (4 * D.crossings) := smoothInvFwd D s h0
  let hB : Fin (4 * D.crossings) := smoothInvFwd D s h1
  let g1 := stateStep D s
  let g2 := stateStep D (flipState s k)
  have hAVal : hA.val = 4 * k.val + smoothOffset (isOrientedSmoothing (D.signs k) (s k)) 0 :=
    smoothInvFwd_eval D s k 0 (by decide)
  have hBVal : hB.val = 4 * k.val + smoothOffset (isOrientedSmoothing (D.signs k) (s k)) 1 :=
    smoothInvFwd_eval D s k 1 (by decide)
  have hFlipA : smoothInvFwd D (flipState s k) hA = h1 := by
    apply Fin.ext
    have hSub : hA = ⟨4 * k.val + smoothOffset (isOrientedSmoothing (D.signs k) (s k)) 0,
        by have := k.isLt; have := smoothOffset_lt (isOrientedSmoothing (D.signs k) (s k)) 0; clear hDiff; omega0⟩ :=
      Fin.ext hAVal
    rw [hSub, smoothInvFwd_eval D (flipState s k) k _ (smoothOffset_lt _ 0)]
    have hFlipK : flipState s k k = !(s k) := by unfold flipState; rw [ite_eq_left rfl]
    rw [hFlipK]
    cases D.signs k <;> cases s k <;> rfl
  have hPre : g1.forward ((edgeInv D).forward hA) = h0 := by
    change smoothInvFwd D s ((edgeInv D).forward ((edgeInv D).forward hA)) = h0
    rw [edgeInv_fwd_inv D, smoothInvFwd_inv D s]
  have hReach : ∃ t : Nat, iterateForward g1 t h0 = (edgeInv D).forward hA := by
    let O1 := canonicalOrbitLabeling g1
    have hLab : O1.label h0 = O1.label ((edgeInv D).forward hA) := by
      have hP := O1.preserved ((edgeInv D).forward hA)
      rw [hPre] at hP; exact hP
    exact O1.separated h0 ((edgeInv D).forward hA) hLab
  have hMinimal : ∀ n : Nat,
      (∃ t ≤ n, iterateForward g1 t h0 = (edgeInv D).forward hA) →
      ∃ t ≤ n, iterateForward g1 t h0 = (edgeInv D).forward hA ∧
        ∀ j < t, iterateForward g1 j h0 ≠ (edgeInv D).forward hA := by
    intro n
    induction n with
    | zero =>
        intro ⟨t, ht, hEq⟩
        have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
        subst ht0
        exact ⟨0, Nat.le_refl 0, hEq, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | succ n ih =>
        intro ⟨t, ht, hEq⟩
        cases Nat.decLe t n with
        | isTrue hLe =>
            rcases ih ⟨t, hLe, hEq⟩ with ⟨t', ht', hEq', hMin⟩
            exact ⟨t', Nat.le_trans ht' (Nat.le_succ n), hEq', hMin⟩
        | isFalse hGt =>
            have htEq : t = n + 1 := nat_lt_of_not_lt_of_le ht hGt
            subst htEq
            have hDec : ∀ m : Nat,
                (∃ j < m, iterateForward g1 j h0 = (edgeInv D).forward hA) ∨
                (∀ j < m, iterateForward g1 j h0 ≠ (edgeInv D).forward hA) := by
              intro m
              induction m with
              | zero => exact Or.inr (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
              | succ m' ihm =>
                  cases ihm with
                  | inl hEx =>
                      rcases hEx with ⟨j, hj, hJ⟩
                      exact Or.inl ⟨j, Nat.lt_trans hj (Nat.lt_succ_self m'), hJ⟩
                  | inr hAll =>
                      cases decEq (iterateForward g1 m' h0).val ((edgeInv D).forward hA).val with
                      | isTrue hm' => exact Or.inl ⟨m', Nat.lt_succ_self m', Fin.ext hm'⟩
                      | isFalse hm' =>
                          refine Or.inr (fun j hj => ?_)
                          cases Nat.decLt j m' with
                          | isTrue hj' => exact hAll j hj'
                          | isFalse hge =>
                              have hje : j = m' := nat_eq_of_lt_succ_of_not_lt hj hge
                              rw [hje]
                              exact fun hEq' => hm' (congrArg Fin.val hEq')
            cases hDec (n + 1) with
            | inl hEarlier =>
                rcases hEarlier with ⟨j, hj, hJ⟩
                rcases ih ⟨j, Nat.le_of_lt_succ hj, hJ⟩ with ⟨t', ht', hEq', hMin⟩
                exact ⟨t', Nat.le_trans ht' (Nat.le_succ n), hEq', hMin⟩
            | inr hNone => exact ⟨n + 1, Nat.le_refl _, hEq, hNone⟩
  rcases hReach with ⟨t0, ht0⟩
  rcases hMinimal t0 ⟨t0, Nat.le_refl t0, ht0⟩ with ⟨t, _, htEq, hMin⟩
  have hSamePath : ∀ j ≤ t, iterateForward g2 j h0 = iterateForward g1 j h0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj
        rw [iterateForward_succ, iterateForward_succ, ih (Nat.le_of_succ_le hj)]
        let cur := iterateForward g1 j h0
        let eCur := (edgeInv D).forward cur
        have hNotAtK : eCur.val / 4 ≠ k.val := by
          intro hDiv
          have hCurOrb : (canonicalOrbitLabeling g1).label cur =
              (canonicalOrbitLabeling g1).label h0 := orbitLabeling_iterate _ j h0
          have hCurSame : sameCircle D s h0 cur := Or.inl hCurOrb.symm
          have hECurSame : sameCircle D s h0 eCur :=
            sameCircle_trans D s hCurSame (sameCircle_edge D s cur)
          match hR : eCur.val % 4 with
          | 0 =>
              have hEq0 : eCur = h0 := Fin.ext (nat_eq_four_mul_add hDiv hR)
              have hCurE : cur = (edgeInv D).forward h0 := by
                have h := congrArg (edgeInv D).forward hEq0
                rw [edgeInv_fwd_inv D] at h; exact h
              exact stateStep_iter_ne_edge D s j h0 hCurE
          | 1 =>
              have hEq1 : eCur = h1 := Fin.ext (nat_eq_four_mul_add hDiv hR)
              rw [hEq1] at hECurSame
              exact hDiff hECurSame
          | 2 =>
              have hVal2 : eCur.val = 4 * k.val + 2 := nat_eq_four_mul_add hDiv hR
              have hCase : eCur = hA ∨ eCur = hB := by
                cases hSign : D.signs k <;> cases hSk : s k
                · right; apply Fin.ext; rw [hBVal, hSign, hSk]; exact hVal2
                · left; apply Fin.ext; rw [hAVal, hSign, hSk]; exact hVal2
                · left; apply Fin.ext; rw [hAVal, hSign, hSk]; exact hVal2
                · right; apply Fin.ext; rw [hBVal, hSign, hSk]; exact hVal2
              cases hCase with
              | inl hEqA =>
                  have hCurA : cur = (edgeInv D).forward hA := by
                    have h := congrArg (edgeInv D).forward hEqA
                    rw [edgeInv_fwd_inv D] at h; exact h
                  exact hMin j hj hCurA
              | inr hEqB =>
                  rw [hEqB] at hECurSame
                  exact hDiff (sameCircle_trans D s hECurSame
                    (sameCircle_symm D s (sameCircle_smooth D s h1)))
          | 3 =>
              have hVal3 : eCur.val = 4 * k.val + 3 := nat_eq_four_mul_add hDiv hR
              have hCase : eCur = hA ∨ eCur = hB := by
                cases hSign : D.signs k <;> cases hSk : s k
                · left; apply Fin.ext; rw [hAVal, hSign, hSk]; exact hVal3
                · right; apply Fin.ext; rw [hBVal, hSign, hSk]; exact hVal3
                · right; apply Fin.ext; rw [hBVal, hSign, hSk]; exact hVal3
                · left; apply Fin.ext; rw [hAVal, hSign, hSk]; exact hVal3
              cases hCase with
              | inl hEqA =>
                  have hCurA : cur = (edgeInv D).forward hA := by
                    have h := congrArg (edgeInv D).forward hEqA
                    rw [edgeInv_fwd_inv D] at h; exact h
                  exact hMin j hj hCurA
              | inr hEqB =>
                  rw [hEqB] at hECurSame
                  exact hDiff (sameCircle_trans D s hECurSame
                    (sameCircle_symm D s (sameCircle_smooth D s h1)))
          | r + 4 => exact False.elim (nat_not_mod4_ge4 hR)
        exact smoothMate_flip_eq_other D s k eCur hNotAtK
  have hAtT : iterateForward g2 t h0 = (edgeInv D).forward hA :=
    (hSamePath t (Nat.le_refl t)).trans htEq
  have hAtT1 : iterateForward g2 (t + 1) h0 = h1 := by
    rw [iterateForward_succ, hAtT]
    change smoothInvFwd D (flipState s k) ((edgeInv D).forward ((edgeInv D).forward hA)) = h1
    rw [edgeInv_fwd_inv D, hFlipA]
  have hLab := orbitLabeling_iterate (canonicalOrbitLabeling g2) (t + 1) h0
  rw [hAtT1] at hLab
  exact Or.inl hLab.symm

private theorem mapCircleIndex_eq_findCircleOf_circleHead (D : LinkDiagram) (s : Nat)
    (circs' : List (List Nat)) (c : Fin (crossingCircles D s).length) :
    mapCircleIndex (crossingCircles D s) circs' c.val =
      findCircleOf (circleHead D s c).val circs' := by
  unfold mapCircleIndex circleHead
  rw [List.getElem?_eq_getElem c.isLt]
  suffices ∀ (xs : List Nat) (hCirc : (crossingCircles D s)[c.val]'c.isLt = xs),
      (match some xs with
       | some (h :: _) => findCircleOf h circs'
       | _ => if c.val ≥ (crossingCircles D s).length
              then circs'.length + (c.val - (crossingCircles D s).length) else 0) =
      findCircleOf (circleHeadAux D s c xs hCirc).val circs' from
    this ((crossingCircles D s)[c.val]'c.isLt) rfl
  intro xs hCirc
  cases xs with
  | nil =>
      rcases (crossingCircles_spec D s).1 _ (list_getElem_mem_kh _ c.val c.isLt) with ⟨r0, _, hSp⟩
      have hIn := (hSp r0).mpr (sameCircle_refl D (maskToState s) r0)
      rw [hCirc] at hIn; cases hIn
  | cons v _ => rfl

private theorem avoid_all_four_of_avoid_01 (D : LinkDiagram) (s idx : Nat) (hIdx : idx < D.crossings)
    (c : Fin (crossingCircles D s).length)
    (hNe1 : c.val ≠ findCircleOf (4 * idx) (crossingCircles D s))
    (hNe2 : c.val ≠ findCircleOf (4 * idx + 1) (crossingCircles D s)) :
    ∀ r (hr : r < 4), ¬ sameCircle D (maskToState s) (circleHead D s c)
      ⟨4 * idx + r, by omega0⟩ := by
  let rep := circleHead D s c
  let h0 : Fin (4 * D.crossings) := ⟨4 * idx, by omega0⟩
  let h1 : Fin (4 * D.crossings) := ⟨4 * idx + 1, by omega0⟩
  intro r hr hSame
  have hEqC := (findCircleOf_eq_iff D s rep ⟨4 * idx + r, by omega0⟩).mpr hSame
  rw [findCircleOf_circleHead D s c] at hEqC
  match r, hr with
  | 0, _ => exact hNe1 hEqC
  | 1, _ => exact hNe2 hEqC
  | 2, _ =>
      let h2 : Fin (4 * D.crossings) := ⟨4 * idx + 2, by omega0⟩
      have hSm := smoothInvFwd_eval D (maskToState s) ⟨idx, hIdx⟩ 2 (by omega0)
      have hSame2 : sameCircle D (maskToState s) h2 ((smoothInv D (maskToState s)).forward h2) :=
        sameCircle_smooth D (maskToState s) h2
      cases hOri : isOrientedSmoothing (D.signs ⟨idx, hIdx⟩) (maskToState s ⟨idx, hIdx⟩) with
      | true =>
          have hSmEq : (smoothInv D (maskToState s)).forward h2 = h1 := by
            apply Fin.ext
            change (smoothInvFwd D (maskToState s) h2).val = 4 * idx + 1
            rw [hSm, hOri]; rfl
          rw [hSmEq] at hSame2
          exact hNe2 ((findCircleOf_circleHead D s c).symm.trans
            ((findCircleOf_eq_iff D s rep h1).mpr (sameCircle_trans D (maskToState s) hSame hSame2)))
      | false =>
          have hSmEq : (smoothInv D (maskToState s)).forward h2 = h0 := by
            apply Fin.ext
            change (smoothInvFwd D (maskToState s) h2).val = 4 * idx
            rw [hSm, hOri]; rfl
          rw [hSmEq] at hSame2
          exact hNe1 ((findCircleOf_circleHead D s c).symm.trans
            ((findCircleOf_eq_iff D s rep h0).mpr (sameCircle_trans D (maskToState s) hSame hSame2)))
  | 3, _ =>
      let h3 : Fin (4 * D.crossings) := ⟨4 * idx + 3, by omega0⟩
      have hSm := smoothInvFwd_eval D (maskToState s) ⟨idx, hIdx⟩ 3 (by omega0)
      have hSame3 : sameCircle D (maskToState s) h3 ((smoothInv D (maskToState s)).forward h3) :=
        sameCircle_smooth D (maskToState s) h3
      cases hOri : isOrientedSmoothing (D.signs ⟨idx, hIdx⟩) (maskToState s ⟨idx, hIdx⟩) with
      | true =>
          have hSmEq : (smoothInv D (maskToState s)).forward h3 = h0 := by
            apply Fin.ext
            change (smoothInvFwd D (maskToState s) h3).val = 4 * idx
            rw [hSm, hOri]; rfl
          rw [hSmEq] at hSame3
          exact hNe1 ((findCircleOf_circleHead D s c).symm.trans
            ((findCircleOf_eq_iff D s rep h0).mpr (sameCircle_trans D (maskToState s) hSame hSame3)))
      | false =>
          have hSmEq : (smoothInv D (maskToState s)).forward h3 = h1 := by
            apply Fin.ext
            change (smoothInvFwd D (maskToState s) h3).val = 4 * idx + 1
            rw [hSm, hOri]; rfl
          rw [hSmEq] at hSame3
          exact hNe2 ((findCircleOf_circleHead D s c).symm.trans
            ((findCircleOf_eq_iff D s rep h1).mpr (sameCircle_trans D (maskToState s) hSame hSame3)))
  | r + 4, hr => exact False.elim (by omega0)

private theorem mapCircleIndex_crossing_unchanged (D : LinkDiagram) (s idx : Nat)
    (hIdx : idx < D.crossings) (hZero : getBit s idx = false)
    (c : Fin (crossingCircles D s).length)
    (hNe1 : c.val ≠ findCircleOf (4 * idx) (crossingCircles D s))
    (hNe2 : c.val ≠ findCircleOf (4 * idx + 1) (crossingCircles D s)) :
    let circs := crossingCircles D s
    let circs' := crossingCircles D (setBit s idx)
    let tgt := mapCircleIndex circs circs' c.val
    tgt < circs'.length ∧
    tgt ≠ findCircleOf (4 * idx) circs' ∧
    tgt ≠ findCircleOf (4 * idx + 1) circs' ∧
    (∀ h : Fin (4 * D.crossings),
      findCircleOf h.val circs = c.val ↔ findCircleOf h.val circs' = tgt) := by
  intro circs circs' tgt
  let rep := circleHead D s c
  have hTgtEq : tgt = findCircleOf rep.val circs' :=
    mapCircleIndex_eq_findCircleOf_circleHead D s circs' c
  have hAvoid := avoid_all_four_of_avoid_01 D s idx hIdx c hNe1 hNe2
  have hAgree : ∀ j : Fin D.crossings, j.val ≠ idx →
      maskToState s j = maskToState (setBit s idx) j := fun j hj =>
    (getBit_setBit_ne s idx j.val hZero hj).symm
  have hSameIff := sameCircle_flip_unchanged D (maskToState s) (maskToState (setBit s idx))
    ⟨idx, hIdx⟩ hAgree rep hAvoid
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hTgtEq]; exact findCircleOf_lt D (setBit s idx) rep
  · rw [hTgtEq]
    intro hEq
    have hSame' := (findCircleOf_eq_iff D (setBit s idx) rep ⟨4 * idx, by omega0⟩).mp hEq
    exact hAvoid 0 (by omega0) ((hSameIff _).mpr hSame')
  · rw [hTgtEq]
    intro hEq
    have hSame' := (findCircleOf_eq_iff D (setBit s idx) rep ⟨4 * idx + 1, by omega0⟩).mp hEq
    exact hAvoid 1 (by omega0) ((hSameIff _).mpr hSame')
  · intro h
    rw [hTgtEq]
    constructor
    · intro hEq
      have hSame1 : sameCircle D (maskToState s) rep h :=
        (findCircleOf_eq_iff D s rep h).mp ((findCircleOf_circleHead D s c).trans hEq.symm)
      exact ((findCircleOf_eq_iff D (setBit s idx) rep h).mpr ((hSameIff h).mp hSame1)).symm
    · intro hEq
      have hSame2 : sameCircle D (maskToState (setBit s idx)) rep h :=
        (findCircleOf_eq_iff D (setBit s idx) rep h).mp hEq.symm
      exact ((findCircleOf_eq_iff D s rep h).mpr ((hSameIff h).mpr hSame2)).symm.trans
        (findCircleOf_circleHead D s c)

private def findPreSkip2 {a b : Nat} (u1 u2 : Fin a) (f : Fin a → Fin b) (target : Nat) :
    (k : Nat) → k ≤ a → Fin a
  | 0, _ => u1
  | k + 1, hk =>
      let x : Fin a := ⟨k, hk⟩
      if x.val ≠ u1.val ∧ x.val ≠ u2.val ∧ (f x).val = target then x
      else findPreSkip2 u1 u2 f target k (Nat.le_of_succ_le hk)

private theorem findPreSkip2_spec {a b : Nat} (u1 u2 : Fin a) (f : Fin a → Fin b) (y : Fin b) :
    ∀ (k : Nat) (hk : k ≤ a),
      (∃ x : Fin a, x.val < k ∧ x.val ≠ u1.val ∧ x.val ≠ u2.val ∧ (f x).val = y.val) →
      (findPreSkip2 u1 u2 f y.val k hk).val ≠ u1.val ∧
      (findPreSkip2 u1 u2 f y.val k hk).val ≠ u2.val ∧
      f (findPreSkip2 u1 u2 f y.val k hk) = y
  | 0, _, ⟨x, hx, _⟩ => False.elim (Nat.not_lt_zero x.val hx)
  | k + 1, hk, hEx => by
      let z : Fin a := ⟨k, hk⟩
      have hStep : findPreSkip2 u1 u2 f y.val (k + 1) hk =
          if z.val ≠ u1.val ∧ z.val ≠ u2.val ∧ (f z).val = y.val then z
          else findPreSkip2 u1 u2 f y.val k (Nat.le_of_succ_le hk) := rfl
      rw [hStep]
      by_cases hz : z.val ≠ u1.val ∧ z.val ≠ u2.val ∧ (f z).val = y.val
      · rw [ite_eq_left hz]
        exact ⟨hz.1, hz.2.1, Fin.ext hz.2.2⟩
      · rw [ite_eq_right hz]
        refine findPreSkip2_spec u1 u2 f y k (Nat.le_of_succ_le hk) ?_
        rcases hEx with ⟨x, hxk, hx1, hx2, hfx⟩
        cases Nat.decLt x.val k with
        | isTrue hLt => exact ⟨x, hLt, hx1, hx2, hfx⟩
        | isFalse hGe =>
            have hxEq : x = z := Fin.ext (show x.val = k by omega0)
            rw [hxEq] at hx1 hx2 hfx
            exact False.elim (hz ⟨hx1, hx2, hfx⟩)

private theorem fin_card_of_bij_skip2 {a b : Nat} (u1 u2 : Fin a) (hU : u1.val ≠ u2.val) (v1 : Fin b)
    (f : Fin a → Fin b)
    (hAvoid : ∀ x : Fin a, x.val ≠ u1.val → x.val ≠ u2.val → (f x).val ≠ v1.val)
    (hInj : ∀ x y : Fin a, x.val ≠ u1.val → x.val ≠ u2.val →
      y.val ≠ u1.val → y.val ≠ u2.val → f x = f y → x = y)
    (hSurj : ∀ y : Fin b, y.val ≠ v1.val → ∃ x : Fin a, x.val ≠ u1.val ∧ x.val ≠ u2.val ∧ f x = y) :
    b + 1 = a := by
  let ext : Fin (b + 1) → Fin a := fun i =>
    if _hLt : i.val < b then
      if _hEq : i.val = v1.val then u1
      else findPreSkip2 u1 u2 f i.val a (Nat.le_refl a)
    else u2
  have hLe1 : b + 1 ≤ a := by
    refine Cardinality.fin_card_le_of_injective_direct ext (fun i j hEq => ?_)
    dsimp only [ext] at hEq
    cases Nat.decLt i.val b with
    | isTrue hi =>
        cases Nat.decLt j.val b with
        | isTrue hj =>
            rw [dite_eq_left hi, dite_eq_left hj] at hEq
            cases decEq i.val v1.val with
            | isTrue hiv =>
                cases decEq j.val v1.val with
                | isTrue hjv => exact Fin.ext (hiv.trans hjv.symm)
                | isFalse hjv =>
                    rw [dite_eq_left hiv, dite_eq_right hjv] at hEq
                    rcases hSurj ⟨j.val, hj⟩ hjv with ⟨xj, hxj1, hxj2, hfxj⟩
                    have hSp := findPreSkip2_spec u1 u2 f ⟨j.val, hj⟩ a (Nat.le_refl a)
                      ⟨xj, xj.isLt, hxj1, hxj2, congrArg Fin.val hfxj⟩
                    exact False.elim (hSp.1 (congrArg Fin.val hEq.symm))
            | isFalse hiv =>
                cases decEq j.val v1.val with
                | isTrue hjv =>
                    rw [dite_eq_right hiv, dite_eq_left hjv] at hEq
                    rcases hSurj ⟨i.val, hi⟩ hiv with ⟨xi, hxi1, hxi2, hfxi⟩
                    have hSp := findPreSkip2_spec u1 u2 f ⟨i.val, hi⟩ a (Nat.le_refl a)
                      ⟨xi, xi.isLt, hxi1, hxi2, congrArg Fin.val hfxi⟩
                    exact False.elim (hSp.1 (congrArg Fin.val hEq))
                | isFalse hjv =>
                    rw [dite_eq_right hiv, dite_eq_right hjv] at hEq
                    rcases hSurj ⟨i.val, hi⟩ hiv with ⟨xi, hxi1, hxi2, hfxi⟩
                    rcases hSurj ⟨j.val, hj⟩ hjv with ⟨xj, hxj1, hxj2, hfxj⟩
                    have hSpI := findPreSkip2_spec u1 u2 f ⟨i.val, hi⟩ a (Nat.le_refl a)
                      ⟨xi, xi.isLt, hxi1, hxi2, congrArg Fin.val hfxi⟩
                    have hSpJ := findPreSkip2_spec u1 u2 f ⟨j.val, hj⟩ a (Nat.le_refl a)
                      ⟨xj, xj.isLt, hxj1, hxj2, congrArg Fin.val hfxj⟩
                    have hF := congrArg f hEq
                    rw [hSpI.2.2, hSpJ.2.2] at hF
                    exact Fin.ext (congrArg (Fin.val (n := b)) hF)
        | isFalse hj =>
            rw [dite_eq_left hi, dite_eq_right hj] at hEq
            cases decEq i.val v1.val with
            | isTrue hiv =>
                rw [dite_eq_left hiv] at hEq
                exact False.elim (hU (congrArg Fin.val hEq))
            | isFalse hiv =>
                rw [dite_eq_right hiv] at hEq
                rcases hSurj ⟨i.val, hi⟩ hiv with ⟨xi, hxi1, hxi2, hfxi⟩
                have hSp := findPreSkip2_spec u1 u2 f ⟨i.val, hi⟩ a (Nat.le_refl a)
                  ⟨xi, xi.isLt, hxi1, hxi2, congrArg Fin.val hfxi⟩
                exact False.elim (hSp.2.1 (congrArg Fin.val hEq))
    | isFalse hi =>
        cases Nat.decLt j.val b with
        | isTrue hj =>
            rw [dite_eq_right hi, dite_eq_left hj] at hEq
            cases decEq j.val v1.val with
            | isTrue hjv =>
                rw [dite_eq_left hjv] at hEq
                exact False.elim (hU (congrArg Fin.val hEq.symm))
            | isFalse hjv =>
                rw [dite_eq_right hjv] at hEq
                rcases hSurj ⟨j.val, hj⟩ hjv with ⟨xj, hxj1, hxj2, hfxj⟩
                have hSp := findPreSkip2_spec u1 u2 f ⟨j.val, hj⟩ a (Nat.le_refl a)
                  ⟨xj, xj.isLt, hxj1, hxj2, congrArg Fin.val hfxj⟩
                exact False.elim (hSp.2.1 (congrArg Fin.val hEq.symm))
        | isFalse hj =>
            exact Fin.ext (show i.val = j.val by have := i.isLt; have := j.isLt; omega0)
  let fwd : Fin a → Fin (b + 1) := fun x =>
    if x.val = u1.val then ⟨v1.val, Nat.lt_trans v1.isLt (Nat.lt_succ_self b)⟩
    else if x.val = u2.val then ⟨b, Nat.lt_succ_self b⟩
    else ⟨(f x).val, Nat.lt_trans (f x).isLt (Nat.lt_succ_self b)⟩
  have hLe2 : a ≤ b + 1 := by
    refine Cardinality.fin_card_le_of_injective_direct fwd (fun x y hEq => ?_)
    dsimp only [fwd] at hEq
    have hVal := congrArg Fin.val hEq
    cases decEq x.val u1.val with
    | isTrue hx1 =>
        cases decEq y.val u1.val with
        | isTrue hy1 => exact Fin.ext (hx1.trans hy1.symm)
        | isFalse hy1 =>
            cases decEq y.val u2.val with
            | isTrue hy2 =>
                rw [ite_eq_left hx1, ite_eq_right hy1, ite_eq_left hy2] at hVal
                exact False.elim (by change v1.val = b at hVal; have := v1.isLt; omega0)
            | isFalse hy2 =>
                rw [ite_eq_left hx1, ite_eq_right hy1, ite_eq_right hy2] at hVal
                exact False.elim (hAvoid y hy1 hy2 hVal.symm)
    | isFalse hx1 =>
        cases decEq x.val u2.val with
        | isTrue hx2 =>
            cases decEq y.val u1.val with
            | isTrue hy1 =>
                rw [ite_eq_right hx1, ite_eq_left hx2, ite_eq_left hy1] at hVal
                exact False.elim (by change b = v1.val at hVal; have := v1.isLt; omega0)
            | isFalse hy1 =>
                cases decEq y.val u2.val with
                | isTrue hy2 => exact Fin.ext (hx2.trans hy2.symm)
                | isFalse hy2 =>
                    rw [ite_eq_right hx1, ite_eq_left hx2, ite_eq_right hy1, ite_eq_right hy2] at hVal
                    exact False.elim (by change b = (f y).val at hVal; have := (f y).isLt; omega0)
        | isFalse hx2 =>
            cases decEq y.val u1.val with
            | isTrue hy1 =>
                rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_left hy1] at hVal
                exact False.elim (hAvoid x hx1 hx2 hVal)
            | isFalse hy1 =>
                cases decEq y.val u2.val with
                | isTrue hy2 =>
                    rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_right hy1, ite_eq_left hy2] at hVal
                    exact False.elim (by change (f x).val = b at hVal; have := (f x).isLt; omega0)
                | isFalse hy2 =>
                    rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_right hy1, ite_eq_right hy2] at hVal
                    exact hInj x y hx1 hx2 hy1 hy2 (Fin.ext hVal)
  omega0

private theorem sameCircle_congr (D : LinkDiagram) {s₁ s₂ : Fin D.crossings → Bool}
    (hEq : ∀ j : Fin D.crossings, s₁ j = s₂ j) {x y : Fin (4 * D.crossings)}
    (hSame : sameCircle D s₁ x y) : sameCircle D s₂ x y := by
  have hSameStep : Bijection.Same (stateStep D s₁) (stateStep D s₂) := fun h =>
    smoothInvFwd_congr D hEq ((edgeInv D).forward h)
  let O1 := canonicalOrbitLabeling (stateStep D s₁)
  let O2 := canonicalOrbitLabeling (stateStep D s₂)
  rcases hSame with hOrb | hOpp
  · rcases O1.separated x y hOrb with ⟨t, ht⟩
    have hIter := (Iteration.iterateForward_same hSameStep t x).symm.trans ht
    have hLab := orbitLabeling_iterate O2 t x
    rw [hIter] at hLab
    exact Or.inl hLab.symm
  · have hE : O1.label ((edgeInv D).forward x) = O1.label y := by
      have h := edge_respects_orbit D s₁ hOpp
      rw [edgeInv_fwd_inv D] at h; exact h
    rcases O1.separated ((edgeInv D).forward x) y hE with ⟨t, ht⟩
    have hIter := (Iteration.iterateForward_same hSameStep t ((edgeInv D).forward x)).symm.trans ht
    have hLab := orbitLabeling_iterate O2 t ((edgeInv D).forward x)
    rw [hIter] at hLab
    have hLabE := edge_respects_orbit D s₂ hLab
    rw [edgeInv_fwd_inv D] at hLabE
    exact Or.inr hLabE.symm

private theorem merge_circle_count (D : LinkDiagram) (s idx : Nat)
    (hIdx : idx < D.crossings) (hZero : getBit s idx = false)
    (hDiff : findCircleOf (4 * idx) (crossingCircles D s) ≠
      findCircleOf (4 * idx + 1) (crossingCircles D s)) :
    findCircleOf (4 * idx) (crossingCircles D (setBit s idx)) =
      findCircleOf (4 * idx + 1) (crossingCircles D (setBit s idx)) ∧
    (crossingCircles D (setBit s idx)).length + 1 = (crossingCircles D s).length := by
  let circs := crossingCircles D s
  let circs' := crossingCircles D (setBit s idx)
  let h0 : Fin (4 * D.crossings) := ⟨4 * idx, by omega0⟩
  let h1 : Fin (4 * D.crossings) := ⟨4 * idx + 1, by omega0⟩
  let u1 : Fin circs.length := ⟨findCircleOf h0.val circs, findCircleOf_lt D s h0⟩
  let u2 : Fin circs.length := ⟨findCircleOf h1.val circs, findCircleOf_lt D s h1⟩
  let v1 : Fin circs'.length := ⟨findCircleOf h0.val circs', findCircleOf_lt D (setBit s idx) h0⟩
  have hDiffSame : ¬ sameCircle D (maskToState s) h0 h1 := fun hSame =>
    hDiff ((findCircleOf_eq_iff D s h0 h1).mpr hSame)
  have hConnFlip : sameCircle D (flipState (maskToState s) ⟨idx, hIdx⟩) h0 h1 :=
    flip_merge_connects D (maskToState s) ⟨idx, hIdx⟩ hDiffSame
  have hStateEq : ∀ j : Fin D.crossings,
      flipState (maskToState s) ⟨idx, hIdx⟩ j = maskToState (setBit s idx) j := fun j =>
    (maskToState_setBit_eq_flipState D s idx hIdx hZero j).symm
  have hConn' : sameCircle D (maskToState (setBit s idx)) h0 h1 :=
    sameCircle_congr D hStateEq hConnFlip
  have hvEq : findCircleOf h0.val circs' = findCircleOf h1.val circs' :=
    (findCircleOf_eq_iff D (setBit s idx) h0 h1).mpr hConn'
  refine ⟨hvEq, ?_⟩
  let f : Fin circs.length → Fin circs'.length := fun c =>
    if h : c.val ≠ u1.val ∧ c.val ≠ u2.val then
      ⟨mapCircleIndex circs circs' c.val,
        (mapCircleIndex_crossing_unchanged D s idx hIdx hZero c h.1 h.2).1⟩
    else v1
  refine fin_card_of_bij_skip2 u1 u2 hDiff v1 f ?_ ?_ ?_
  · intro c hc1 hc2
    dsimp only [f]
    rw [dite_eq_left ⟨hc1, hc2⟩]
    exact (mapCircleIndex_crossing_unchanged D s idx hIdx hZero c hc1 hc2).2.1
  · intro c1 c2 hc11 hc12 hc21 hc22 hEq
    dsimp only [f] at hEq
    rw [dite_eq_left ⟨hc11, hc12⟩, dite_eq_left ⟨hc21, hc22⟩] at hEq
    have hVal : mapCircleIndex circs circs' c1.val = mapCircleIndex circs circs' c2.val :=
      congrArg Fin.val hEq
    have hSp1 := (mapCircleIndex_crossing_unchanged D s idx hIdx hZero c1 hc11 hc12).2.2.2
    have hSp2 := (mapCircleIndex_crossing_unchanged D s idx hIdx hZero c2 hc21 hc22).2.2.2
    have h1 := (hSp1 (circleHead D s c1)).mp (findCircleOf_circleHead D s c1)
    rw [hVal] at h1
    have h2 := (hSp2 (circleHead D s c1)).mpr h1
    exact Fin.ext ((findCircleOf_circleHead D s c1).symm.trans h2)
  · intro c' hc'
    have hc'2 : c'.val ≠ findCircleOf h1.val circs' := by rw [← hvEq]; exact hc'
    let rep' := circleHead D (setBit s idx) c'
    let c : Fin circs.length := ⟨findCircleOf rep'.val circs, findCircleOf_lt D s rep'⟩
    have hAvoid' := avoid_all_four_of_avoid_01 D (setBit s idx) idx hIdx c' hc' hc'2
    have hAgree' : ∀ j : Fin D.crossings, j.val ≠ idx →
        maskToState (setBit s idx) j = maskToState s j := fun j hj =>
      getBit_setBit_ne s idx j.val hZero hj
    have hSameIff' := sameCircle_flip_unchanged D (maskToState (setBit s idx)) (maskToState s)
      ⟨idx, hIdx⟩ hAgree' rep' hAvoid'
    have hc1 : c.val ≠ u1.val := fun hEq =>
      hAvoid' 0 (by omega0) ((hSameIff' h0).mpr ((findCircleOf_eq_iff D s rep' h0).mp hEq))
    have hc2 : c.val ≠ u2.val := fun hEq =>
      hAvoid' 1 (by omega0) ((hSameIff' h1).mpr ((findCircleOf_eq_iff D s rep' h1).mp hEq))
    refine ⟨c, hc1, hc2, ?_⟩
    dsimp only [f]
    rw [dite_eq_left ⟨hc1, hc2⟩]
    have hSp := (mapCircleIndex_crossing_unchanged D s idx hIdx hZero c hc1 hc2).2.2.2 rep'
    have hEq' := hSp.mp rfl
    exact Fin.ext (hEq'.symm.trans (findCircleOf_circleHead D (setBit s idx) c'))

private theorem split_circle_count (D : LinkDiagram) (s idx : Nat)
    (hIdx : idx < D.crossings) (hZero : getBit s idx = false)
    (hClassical : stateCircles D (flipState (maskToState s) ⟨idx, hIdx⟩) ≠
      stateCircles D (maskToState s))
    (hSame : findCircleOf (4 * idx) (crossingCircles D s) =
      findCircleOf (4 * idx + 1) (crossingCircles D s)) :
    findCircleOf (4 * idx) (crossingCircles D (setBit s idx)) ≠
      findCircleOf (4 * idx + 1) (crossingCircles D (setBit s idx)) ∧
    (crossingCircles D (setBit s idx)).length = (crossingCircles D s).length + 1 := by
  have hDiffCount : (crossingCircles D (setBit s idx)).length ≠ (crossingCircles D s).length := by
    rw [crossingCircles_length_eq D (setBit s idx), crossingCircles_length_eq D s,
        stateCircles_congr D (maskToState_setBit_eq_flipState D s idx hIdx hZero)]
    exact hClassical
  let circs := crossingCircles D s
  let circs' := crossingCircles D (setBit s idx)
  let h0 : Fin (4 * D.crossings) := ⟨4 * idx, by omega0⟩
  let h1 : Fin (4 * D.crossings) := ⟨4 * idx + 1, by omega0⟩
  cases decEq (findCircleOf h0.val circs') (findCircleOf h1.val circs') with
  | isFalse hvNe =>
      let u1 : Fin circs.length := ⟨findCircleOf h0.val circs, findCircleOf_lt D s h0⟩
      let v1 : Fin circs'.length := ⟨findCircleOf h0.val circs', findCircleOf_lt D (setBit s idx) h0⟩
      let v2 : Fin circs'.length := ⟨findCircleOf h1.val circs', findCircleOf_lt D (setBit s idx) h1⟩
      have hSameBack : ∀ (c' : Fin circs'.length), c'.val ≠ v1.val → c'.val ≠ v2.val →
          let rep' := circleHead D (setBit s idx) c'
          ∀ h : Fin (4 * D.crossings),
            sameCircle D (maskToState (setBit s idx)) rep' h ↔ sameCircle D (maskToState s) rep' h := by
        intro c' hc1 hc2 rep'
        exact sameCircle_flip_unchanged D (maskToState (setBit s idx)) (maskToState s)
          ⟨idx, hIdx⟩ (fun j hj => getBit_setBit_ne s idx j.val hZero hj) rep'
          (avoid_all_four_of_avoid_01 D (setBit s idx) idx hIdx c' hc1 hc2)
      let g : Fin circs'.length → Fin circs.length := fun c' =>
        ⟨findCircleOf (circleHead D (setBit s idx) c').val circs, findCircleOf_lt D s _⟩
      have hLenEq : circs.length + 1 = circs'.length := by
        refine fin_card_of_bij_skip2 v1 v2 hvNe u1 g ?_ ?_ ?_
        · intro c' hc1 hc2 hEq
          have hS1 := (findCircleOf_eq_iff D s (circleHead D (setBit s idx) c') h0).mp hEq
          have hS2 := (hSameBack c' hc1 hc2 h0).mpr hS1
          exact hc1 ((findCircleOf_circleHead D (setBit s idx) c').symm.trans
            ((findCircleOf_eq_iff D (setBit s idx) _ h0).mpr hS2))
        · intro c1 c2 hc11 hc12 hc21 hc22 hEq
          have hS1 := (findCircleOf_eq_iff D s (circleHead D (setBit s idx) c1)
            (circleHead D (setBit s idx) c2)).mp (congrArg Fin.val hEq)
          have hS2 := (hSameBack c1 hc11 hc12 (circleHead D (setBit s idx) c2)).mpr hS1
          have hEq' := (findCircleOf_eq_iff D (setBit s idx) _ _).mpr hS2
          rw [findCircleOf_circleHead D (setBit s idx) c1,
              findCircleOf_circleHead D (setBit s idx) c2] at hEq'
          exact Fin.ext hEq'
        · intro c hc
          have hc2 : c.val ≠ findCircleOf h1.val circs := by rw [← hSame]; exact hc
          have hUnch := mapCircleIndex_crossing_unchanged D s idx hIdx hZero c hc hc2
          let c' : Fin circs'.length := ⟨mapCircleIndex circs circs' c.val, hUnch.1⟩
          refine ⟨c', hUnch.2.1, hUnch.2.2.1, ?_⟩
          apply Fin.ext
          exact (hUnch.2.2.2 (circleHead D (setBit s idx) c')).mpr
            (findCircleOf_circleHead D (setBit s idx) c')
      exact ⟨hvNe, hLenEq.symm⟩
  | isTrue hvEq =>
      let u1 : Fin circs.length := ⟨findCircleOf h0.val circs, findCircleOf_lt D s h0⟩
      let v1 : Fin circs'.length := ⟨findCircleOf h0.val circs', findCircleOf_lt D (setBit s idx) h0⟩
      let f : Fin circs.length → Fin circs'.length := fun c =>
        if h : c.val ≠ u1.val then
          have hc2 : c.val ≠ findCircleOf h1.val circs := by rw [← hSame]; exact h
          ⟨mapCircleIndex circs circs' c.val,
            (mapCircleIndex_crossing_unchanged D s idx hIdx hZero c h hc2).1⟩
        else v1
      have hInjF : Function.Injective f := fun c1 c2 hEq => by
        dsimp only [f] at hEq
        cases decEq c1.val u1.val with
        | isTrue h1u =>
            cases decEq c2.val u1.val with
            | isTrue h2u => exact Fin.ext (h1u.trans h2u.symm)
            | isFalse h2u =>
                have h2u2 : c2.val ≠ findCircleOf h1.val circs := by rw [← hSame]; exact h2u
                rw [dite_eq_right (fun hn => hn h1u), dite_eq_left h2u] at hEq
                exact False.elim ((mapCircleIndex_crossing_unchanged D s idx hIdx hZero c2 h2u h2u2).2.1
                  (congrArg Fin.val hEq.symm))
        | isFalse h1u =>
            have h1u2 : c1.val ≠ findCircleOf h1.val circs := by rw [← hSame]; exact h1u
            cases decEq c2.val u1.val with
            | isTrue h2u =>
                rw [dite_eq_left h1u, dite_eq_right (fun hn => hn h2u)] at hEq
                exact False.elim ((mapCircleIndex_crossing_unchanged D s idx hIdx hZero c1 h1u h1u2).2.1
                  (congrArg Fin.val hEq))
            | isFalse h2u =>
                have h2u2 : c2.val ≠ findCircleOf h1.val circs := by rw [← hSame]; exact h2u
                rw [dite_eq_left h1u, dite_eq_left h2u] at hEq
                have hVal : mapCircleIndex circs circs' c1.val = mapCircleIndex circs circs' c2.val :=
                  congrArg Fin.val hEq
                have hSp1 := (mapCircleIndex_crossing_unchanged D s idx hIdx hZero c1 h1u h1u2).2.2.2
                have hSp2 := (mapCircleIndex_crossing_unchanged D s idx hIdx hZero c2 h2u h2u2).2.2.2
                have hA := (hSp1 (circleHead D s c1)).mp (findCircleOf_circleHead D s c1)
                rw [hVal] at hA
                exact Fin.ext ((findCircleOf_circleHead D s c1).symm.trans ((hSp2 _).mpr hA))
      have hLe1 : circs.length ≤ circs'.length := Cardinality.fin_card_le_of_injective_direct f hInjF
      let g : Fin circs'.length → Fin circs.length := fun c' =>
        if c'.val ≠ v1.val then
          ⟨findCircleOf (circleHead D (setBit s idx) c').val circs, findCircleOf_lt D s _⟩
        else u1
      have hBackUnch : ∀ c' : Fin circs'.length, c'.val ≠ v1.val →
          let rep' := circleHead D (setBit s idx) c'
          ∀ h : Fin (4 * D.crossings),
            sameCircle D (maskToState (setBit s idx)) rep' h ↔ sameCircle D (maskToState s) rep' h := by
        intro c' hc1 rep'
        have hc2 : c'.val ≠ findCircleOf h1.val circs' := by rw [← hvEq]; exact hc1
        exact sameCircle_flip_unchanged D (maskToState (setBit s idx)) (maskToState s)
          ⟨idx, hIdx⟩ (fun j hj => getBit_setBit_ne s idx j.val hZero hj) rep'
          (avoid_all_four_of_avoid_01 D (setBit s idx) idx hIdx c' hc1 hc2)
      have hInjG : Function.Injective g := fun c1 c2 hEq => by
        dsimp only [g] at hEq
        cases decEq c1.val v1.val with
        | isTrue h1v =>
            cases decEq c2.val v1.val with
            | isTrue h2v => exact Fin.ext (h1v.trans h2v.symm)
            | isFalse h2v =>
                rw [ite_eq_right (fun hn => hn h1v), ite_eq_left h2v] at hEq
                have hS1 := (findCircleOf_eq_iff D s (circleHead D (setBit s idx) c2) h0).mp
                  (congrArg Fin.val hEq.symm)
                have hS2 := (hBackUnch c2 h2v h0).mpr hS1
                exact False.elim (h2v ((findCircleOf_circleHead D (setBit s idx) c2).symm.trans
                  ((findCircleOf_eq_iff D (setBit s idx) _ h0).mpr hS2)))
        | isFalse h1v =>
            cases decEq c2.val v1.val with
            | isTrue h2v =>
                rw [ite_eq_left h1v, ite_eq_right (fun hn => hn h2v)] at hEq
                have hS1 := (findCircleOf_eq_iff D s (circleHead D (setBit s idx) c1) h0).mp
                  (congrArg Fin.val hEq)
                have hS2 := (hBackUnch c1 h1v h0).mpr hS1
                exact False.elim (h1v ((findCircleOf_circleHead D (setBit s idx) c1).symm.trans
                  ((findCircleOf_eq_iff D (setBit s idx) _ h0).mpr hS2)))
            | isFalse h2v =>
                rw [ite_eq_left h1v, ite_eq_left h2v] at hEq
                have hS1 := (findCircleOf_eq_iff D s (circleHead D (setBit s idx) c1)
                  (circleHead D (setBit s idx) c2)).mp (congrArg Fin.val hEq)
                have hS2 := (hBackUnch c1 h1v _).mpr hS1
                have hEq' := (findCircleOf_eq_iff D (setBit s idx) _ _).mpr hS2
                rw [findCircleOf_circleHead D (setBit s idx) c1,
                    findCircleOf_circleHead D (setBit s idx) c2] at hEq'
                exact Fin.ext hEq'
      have hLe2 : circs'.length ≤ circs.length := Cardinality.fin_card_le_of_injective_direct g hInjG
      exact False.elim (hDiffCount (Nat.le_antisymm hLe2 hLe1))

private theorem list_getElem?_eq_none_kh {α : Type} :
    ∀ (xs : List α) (i : Nat), xs.length ≤ i → xs[i]? = none
  | [], _, _ => rfl
  | _ :: _, 0, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: rest, i + 1, h => list_getElem?_eq_none_kh rest i (Nat.le_of_succ_le_succ h)

private theorem ite_skip1_step (skip1 c : Nat) (b : Bool) (hNe : c ≠ skip1) :
    (if skip1 < c + 1 ∧ b = true then (1 : Nat) else 0) =
      if skip1 < c ∧ b = true then 1 else 0 := by
  cases Nat.decLt skip1 c with
  | isTrue hLt =>
      cases b with
      | true => rw [ite_eq_left ⟨Nat.lt_trans hLt (Nat.lt_succ_self c), rfl⟩, ite_eq_left ⟨hLt, rfl⟩]
      | false =>
          rw [ite_eq_right (fun h => by cases h.2), ite_eq_right (fun h => by cases h.2)]
  | isFalse hGe =>
      have hNotLt : ¬(skip1 < c + 1) := by omega0
      rw [ite_eq_right (fun h => hNotLt h.1), ite_eq_right (fun h => hGe h.1)]

private theorem ite_skip2_step (skip1 skip2 c : Nat) (b : Bool) (hNe : c ≠ skip2) :
    (if skip2 < c + 1 ∧ skip2 ≠ skip1 ∧ b = true then (1 : Nat) else 0) =
      if skip2 < c ∧ skip2 ≠ skip1 ∧ b = true then 1 else 0 := by
  cases Nat.decLt skip2 c with
  | isTrue hLt =>
      cases decEq skip2 skip1 with
      | isTrue hEq =>
          rw [ite_eq_right (fun h => h.2.1 hEq), ite_eq_right (fun h => h.2.1 hEq)]
      | isFalse hNe1 =>
          cases b with
          | true =>
              rw [ite_eq_left ⟨Nat.lt_trans hLt (Nat.lt_succ_self c), hNe1, rfl⟩,
                  ite_eq_left ⟨hLt, hNe1, rfl⟩]
          | false =>
              rw [ite_eq_right (fun h => by cases h.2.2), ite_eq_right (fun h => by cases h.2.2)]
  | isFalse hGe =>
      have hNotLt : ¬(skip2 < c + 1) := by omega0
      rw [ite_eq_right (fun h => hNotLt h.1), ite_eq_right (fun h => hGe h.1)]

private theorem transferLabelsAux_spec (circs circs' : List (List Nat))
    (skip1 skip2 k' : Nat) (mask : Nat)
    (r1 r2 : Nat) :
    ∀ (c : Nat) (acc : Nat),
      (∀ j < c, j ≠ skip1 → j ≠ skip2 →
        mapCircleIndex circs circs' j < k' ∧
        mapCircleIndex circs circs' j ≠ r1 ∧
        mapCircleIndex circs circs' j ≠ r2 ∧
        getBit acc (mapCircleIndex circs circs' j) = false) →
      (∀ i j, i < c → j < c → i ≠ skip1 → i ≠ skip2 → j ≠ skip1 → j ≠ skip2 →
        mapCircleIndex circs circs' i = mapCircleIndex circs circs' j → i = j) →
      getBit acc r1 = false →
      getBit acc r2 = false →
      getBit (transferLabelsAux circs circs' skip1 skip2 mask c acc) r1 = false ∧
      getBit (transferLabelsAux circs circs' skip1 skip2 mask c acc) r2 = false ∧
      popCountAux (transferLabelsAux circs circs' skip1 skip2 mask c acc) k' +
        (if skip1 < c ∧ getBit mask skip1 = true then 1 else 0) +
        (if skip2 < c ∧ skip2 ≠ skip1 ∧ getBit mask skip2 = true then 1 else 0) =
      popCountAux acc k' + popCountAux mask c
  | 0, acc, _, _, hr1, hr2 => by
      refine ⟨hr1, hr2, ?_⟩
      change popCountAux acc k' + (if 0 > skip1 ∧ getBit mask skip1 = true then 1 else 0) +
        (if 0 > skip2 ∧ skip2 ≠ skip1 ∧ getBit mask skip2 = true then 1 else 0) =
        popCountAux acc k' + 0
      rw [ite_eq_right (fun h => Nat.not_lt_zero _ h.1),
          ite_eq_right (fun h => Nat.not_lt_zero _ h.1)]
  | c + 1, acc, hDisj, hInj, hr1, hr2 => by
      let target := mapCircleIndex circs circs' c
      let acc' := if c = skip1 ∨ c = skip2 then acc else setMaskBit acc target (getBit mask c)
      have hDisj' : ∀ j < c, j ≠ skip1 → j ≠ skip2 →
          mapCircleIndex circs circs' j < k' ∧
          mapCircleIndex circs circs' j ≠ r1 ∧
          mapCircleIndex circs circs' j ≠ r2 ∧
          getBit acc' (mapCircleIndex circs circs' j) = false := by
        intro j hj hj1 hj2
        have ⟨hLt, hR1, hR2, hBit⟩ := hDisj j (Nat.lt_trans hj (Nat.lt_succ_self c)) hj1 hj2
        refine ⟨hLt, hR1, hR2, ?_⟩
        cases decEq c skip1 with
        | isTrue hc1 => dsimp only [acc']; rw [ite_eq_left (Or.inl hc1)]; exact hBit
        | isFalse hc1 =>
            cases decEq c skip2 with
            | isTrue hc2 => dsimp only [acc']; rw [ite_eq_left (Or.inr hc2)]; exact hBit
            | isFalse hc2 =>
                have hNotSkip : ¬(c = skip1 ∨ c = skip2) := fun h =>
                  match h with | Or.inl h1 => hc1 h1 | Or.inr h2 => hc2 h2
                dsimp only [acc']; rw [ite_eq_right hNotSkip]
                unfold setMaskBit
                cases getBit mask c with
                | false => rw [ite_eq_right (by decide : false ≠ true)]; exact hBit
                | true =>
                    rw [ite_eq_left rfl]
                    have hNeTgt : mapCircleIndex circs circs' j ≠ target := fun hEq => by
                      have hjeq := hInj j c (Nat.lt_trans hj (Nat.lt_succ_self c)) (Nat.lt_succ_self c)
                        hj1 hj2 hc1 hc2 hEq
                      exact Nat.ne_of_lt hj hjeq
                    have hTgtZero := (hDisj c (Nat.lt_succ_self c) hc1 hc2).2.2.2
                    exact (getBit_setBit_ne acc target _ hTgtZero hNeTgt).trans hBit
      have hInj' : ∀ i j, i < c → j < c → i ≠ skip1 → i ≠ skip2 → j ≠ skip1 → j ≠ skip2 →
          mapCircleIndex circs circs' i = mapCircleIndex circs circs' j → i = j :=
        fun i j hi hj => hInj i j (Nat.lt_trans hi (Nat.lt_succ_self c))
          (Nat.lt_trans hj (Nat.lt_succ_self c))
      have hr1' : getBit acc' r1 = false := by
        cases decEq c skip1 with
        | isTrue hc1 => dsimp only [acc']; rw [ite_eq_left (Or.inl hc1)]; exact hr1
        | isFalse hc1 =>
            cases decEq c skip2 with
            | isTrue hc2 => dsimp only [acc']; rw [ite_eq_left (Or.inr hc2)]; exact hr1
            | isFalse hc2 =>
                have hNotSkip : ¬(c = skip1 ∨ c = skip2) := fun h =>
                  match h with | Or.inl h1 => hc1 h1 | Or.inr h2 => hc2 h2
                have ⟨_, hNe1, _, hTgtZero⟩ := hDisj c (Nat.lt_succ_self c) hc1 hc2
                dsimp only [acc']; rw [ite_eq_right hNotSkip]
                unfold setMaskBit
                cases getBit mask c with
                | false => rw [ite_eq_right (by decide : false ≠ true)]; exact hr1
                | true =>
                    rw [ite_eq_left rfl]
                    exact (getBit_setBit_ne acc target r1 hTgtZero hNe1.symm).trans hr1
      have hr2' : getBit acc' r2 = false := by
        cases decEq c skip1 with
        | isTrue hc1 => dsimp only [acc']; rw [ite_eq_left (Or.inl hc1)]; exact hr2
        | isFalse hc1 =>
            cases decEq c skip2 with
            | isTrue hc2 => dsimp only [acc']; rw [ite_eq_left (Or.inr hc2)]; exact hr2
            | isFalse hc2 =>
                have hNotSkip : ¬(c = skip1 ∨ c = skip2) := fun h =>
                  match h with | Or.inl h1 => hc1 h1 | Or.inr h2 => hc2 h2
                have ⟨_, _, hNe2, hTgtZero⟩ := hDisj c (Nat.lt_succ_self c) hc1 hc2
                dsimp only [acc']; rw [ite_eq_right hNotSkip]
                unfold setMaskBit
                cases getBit mask c with
                | false => rw [ite_eq_right (by decide : false ≠ true)]; exact hr2
                | true =>
                    rw [ite_eq_left rfl]
                    exact (getBit_setBit_ne acc target r2 hTgtZero hNe2.symm).trans hr2
      have ⟨hOutR1, hOutR2, hRec⟩ :=
        transferLabelsAux_spec circs circs' skip1 skip2 k' mask r1 r2 c acc' hDisj' hInj' hr1' hr2'
      refine ⟨hOutR1, hOutR2, ?_⟩
      change popCountAux (transferLabelsAux circs circs' skip1 skip2 mask c acc') k' +
        (if skip1 < c + 1 ∧ getBit mask skip1 = true then 1 else 0) +
        (if skip2 < c + 1 ∧ skip2 ≠ skip1 ∧ getBit mask skip2 = true then 1 else 0) =
        popCountAux acc k' + (popCountAux mask c + if getBit mask c = true then 1 else 0)
      cases decEq c skip1 with
      | isTrue hc1 =>
          subst hc1
          have hAccEq : acc' = acc := by dsimp only [acc']; rw [ite_eq_left (Or.inl rfl)]
          rw [hAccEq] at hRec ⊢
          have hNotLt1 : ¬(c < c ∧ getBit mask c = true) := fun h => Nat.lt_irrefl c h.1
          rw [ite_eq_right hNotLt1] at hRec
          cases decEq c skip2 with
          | isTrue hc2 =>
              subst hc2
              have hNS1 : ¬(c < c ∧ c ≠ c ∧ getBit mask c = true) := fun h => h.2.1 rfl
              have hNS2 : ¬(c < c + 1 ∧ c ≠ c ∧ getBit mask c = true) := fun h => h.2.1 rfl
              rw [ite_eq_right hNS1] at hRec
              rw [ite_eq_right hNS2]
              cases hB : getBit mask c with
              | true =>
                  rw [ite_eq_left ⟨Nat.lt_succ_self c, rfl⟩, ite_eq_left rfl]
                  clear hNotLt1 hNS1 hNS2 hDisj hInj hDisj' hInj' hAccEq; omega0
              | false =>
                  have hNF : ¬(c < c + 1 ∧ false = true) := fun h => by cases h.2
                  rw [ite_eq_right hNF, ite_eq_right (by decide : false ≠ true)]
                  clear hNotLt1 hNS1 hNS2 hNF hDisj hInj hDisj' hInj' hAccEq; omega0
          | isFalse hc2 =>
              rw [ite_skip2_step c skip2 c (getBit mask skip2) hc2]
              cases hB : getBit mask c with
              | true =>
                  rw [ite_eq_left ⟨Nat.lt_succ_self c, rfl⟩, ite_eq_left rfl]
                  clear hNotLt1 hDisj hInj hDisj' hInj' hAccEq; omega0
              | false =>
                  rw [ite_eq_right (fun h => by cases h.2), ite_eq_right (by decide : false ≠ true)]
                  clear hNotLt1 hDisj hInj hDisj' hInj' hAccEq; omega0
      | isFalse hc1 =>
          cases decEq c skip2 with
          | isTrue hc2 =>
              subst hc2
              have hAccEq : acc' = acc := by dsimp only [acc']; rw [ite_eq_left (Or.inr rfl)]
              rw [hAccEq] at hRec ⊢
              have hNotLt2 : ¬(c < c ∧ c ≠ skip1 ∧ getBit mask c = true) := fun h => Nat.lt_irrefl c h.1
              rw [ite_eq_right hNotLt2] at hRec
              rw [ite_skip1_step skip1 c (getBit mask skip1) hc1]
              cases hB : getBit mask c with
              | true =>
                  have hCond : c < c + 1 ∧ c ≠ skip1 ∧ true = true := ⟨Nat.lt_succ_self c, hc1, rfl⟩
                  rw [ite_eq_left hCond, ite_eq_left rfl]
                  clear hNotLt2 hCond hDisj hInj hDisj' hInj' hAccEq; omega0
              | false =>
                  have hNotB : ¬(c < c + 1 ∧ c ≠ skip1 ∧ false = true) := fun h => by cases h.2.2
                  rw [ite_eq_right hNotB, ite_eq_right (by decide : false ≠ true)]
                  clear hNotLt2 hNotB hDisj hInj hDisj' hInj' hAccEq; omega0
          | isFalse hc2 =>
              have hNotSkip : ¬(c = skip1 ∨ c = skip2) := fun h =>
                match h with | Or.inl h1 => hc1 h1 | Or.inr h2 => hc2 h2
              have ⟨hTgtLt, _, _, hTgtZero⟩ := hDisj c (Nat.lt_succ_self c) hc1 hc2
              rw [ite_skip1_step skip1 c (getBit mask skip1) hc1,
                  ite_skip2_step skip1 skip2 c (getBit mask skip2) hc2]
              have hAccPop : popCountAux acc' k' =
                  popCountAux acc k' + if getBit mask c = true then 1 else 0 := by
                dsimp only [acc']; rw [ite_eq_right hNotSkip]
                unfold setMaskBit
                cases getBit mask c with
                | false =>
                    rw [ite_eq_right (by decide : false ≠ true), ite_eq_right (by decide : false ≠ true)]
                    exact (Nat.add_zero _).symm
                | true =>
                    rw [ite_eq_left rfl, ite_eq_left rfl]
                    exact popCountAux_setBit acc target hTgtZero k' hTgtLt
              rw [hAccPop] at hRec
              clear hNotSkip hDisj hInj hDisj' hInj'; omega0

private theorem mapCircleIndex_trivial (circs circs' : List (List Nat)) (c : Nat)
    (hGe : circs.length ≤ c) :
    mapCircleIndex circs circs' c = circs'.length + (c - circs.length) := by
  unfold mapCircleIndex
  rw [list_getElem?_eq_none_kh circs c hGe, ite_eq_left hGe]

private theorem quantDeg_merge_eq {k k' w r np nm : Nat} (hk : k' + 1 = k) :
    ((k' : Int) - 2 * (w : Int)) + ((r + 1 : Nat) : Int) + (np : Int) - 2 * (nm : Int) =
      ((k : Int) - 2 * (w : Int)) + (r : Int) + (np : Int) - 2 * (nm : Int) := by omega0

private theorem quantDeg_split_eq {k k' w r np nm : Nat} (hk : k' = k + 1) :
    ((k' : Int) - 2 * ((w + 1 : Nat) : Int)) + ((r + 1 : Nat) : Int) + (np : Int) - 2 * (nm : Int) =
      ((k : Int) - 2 * (w : Int)) + (r : Int) + (np : Int) - 2 * (nm : Int) := by omega0

private theorem nat_eq_of_add_zero_zero {a b : Nat} (h : a + 0 + 0 = 0 + b) : a = b := by omega0
private theorem nat_succ_eq_of_add_zero_one {a b : Nat} (h : a + 0 + 1 = 0 + b) : a + 1 = b := by omega0
private theorem nat_succ_eq_of_add_one_zero {a b : Nat} (h : a + 1 + 0 = 0 + b) : a + 1 = b := by omega0
private theorem nat_add_two_eq_succ {a b : Nat} (h : a + 1 + 0 = 0 + b) : a + 1 + 1 = b + 1 := by omega0

/-- **Bidegree `(+1, 0)` of every Khovanov edge map on any classical cube**: for every diagram `D`
with `IsClassicalCube D`, state `b.state < 2 ^ D.crossings`, and `(b', sgn) ∈ edgeMapTerms D idx b`,
`homDeg D b'.state = homDeg D b.state + 1` and
`quantDeg D b'.state b'.labelMask = quantDeg D b.state b.labelMask`. -/
theorem edgeMapTerms_bidegree (D : LinkDiagram) (hClass : IsClassicalCube D) (idx : Nat)
    (b b' : ChainBasis) (sgn : Int) (hStateLt : b.state < 2 ^ D.crossings)
    (hMem : (b', sgn) ∈ edgeMapTerms D idx b) :
    homDeg D b'.state = homDeg D b.state + 1 ∧
    quantDeg D b'.state b'.labelMask = quantDeg D b.state b.labelMask := by
  refine ⟨edgeMapTerms_homDeg D idx b b' sgn hMem, ?_⟩
  unfold edgeMapTerms edgeMapTermsTable at hMem
  cases Nat.decLt idx D.crossings with
  | isFalse hGe => rw [ite_eq_right hGe] at hMem; cases hMem
  | isTrue hIdx =>
      rw [ite_eq_left hIdx] at hMem
      cases hBit : getBit b.state idx with
      | true => rw [hBit, ite_eq_left rfl] at hMem; cases hMem
      | false =>
          rw [hBit, ite_eq_right (by decide : false ≠ true)] at hMem
          dsimp only at hMem
          let s := b.state
          let s' := setBit s idx
          have hS'Lt : s' < 2 ^ D.crossings := setBit_lt_two_pow hStateLt hIdx hBit
          have hTblS : lookupCircles (buildCircleTable D) s = crossingCircles D s :=
            lookupCircles_buildCircleTable D hStateLt
          have hTblS' : lookupCircles (buildCircleTable D) s' = crossingCircles D s' :=
            lookupCircles_buildCircleTable D hS'Lt
          rw [hTblS, hTblS'] at hMem
          let circs := crossingCircles D s
          let circs' := crossingCircles D s'
          let k := circs.length + D.trivialCircles
          let k' := circs'.length + D.trivialCircles
          let u1 := findCircleOf (4 * idx) circs
          let u2 := findCircleOf (4 * idx + 1) circs
          let v1 := findCircleOf (4 * idx) circs'
          let v2 := findCircleOf (4 * idx + 1) circs'
          have hu1Lt : u1 < circs.length := findCircleOf_lt D s ⟨4 * idx, by omega0⟩
          have hu2Lt : u2 < circs.length := findCircleOf_lt D s ⟨4 * idx + 1, by omega0⟩
          have hv1Lt : v1 < circs'.length := findCircleOf_lt D s' ⟨4 * idx, by omega0⟩
          have hv2Lt : v2 < circs'.length := findCircleOf_lt D s' ⟨4 * idx + 1, by omega0⟩
          have hDisjAll : ∀ j < k, j ≠ u1 → j ≠ u2 →
              mapCircleIndex circs circs' j < k' ∧
              mapCircleIndex circs circs' j ≠ v1 ∧
              mapCircleIndex circs circs' j ≠ v2 ∧
              getBit 0 (mapCircleIndex circs circs' j) = false := by
            intro j hj hj1 hj2
            cases Nat.decLt j circs.length with
            | isTrue hjC =>
                have hU := mapCircleIndex_crossing_unchanged D s idx hIdx hBit ⟨j, hjC⟩ hj1 hj2
                have hU1 : mapCircleIndex circs circs' j < circs'.length := hU.1
                exact ⟨by omega0, hU.2.1, hU.2.2.1, getBit_zero _⟩
            | isFalse hjT =>
                rw [mapCircleIndex_trivial circs circs' j (by omega0)]
                exact ⟨by omega0, by omega0, by omega0, getBit_zero _⟩
          have hInjAll : ∀ i j, i < k → j < k → i ≠ u1 → i ≠ u2 → j ≠ u1 → j ≠ u2 →
              mapCircleIndex circs circs' i = mapCircleIndex circs circs' j → i = j := by
            intro i j hi hj hi1 hi2 hj1 hj2 hEq
            cases Nat.decLt i circs.length with
            | isTrue hiC =>
                cases Nat.decLt j circs.length with
                | isTrue hjC =>
                    have hSpI := (mapCircleIndex_crossing_unchanged D s idx hIdx hBit ⟨i, hiC⟩ hi1 hi2).2.2.2
                    have hSpJ := (mapCircleIndex_crossing_unchanged D s idx hIdx hBit ⟨j, hjC⟩ hj1 hj2).2.2.2
                    have h1 := (hSpI (circleHead D s ⟨i, hiC⟩)).mp (findCircleOf_circleHead D s ⟨i, hiC⟩)
                    rw [hEq] at h1
                    exact (findCircleOf_circleHead D s ⟨i, hiC⟩).symm.trans ((hSpJ _).mpr h1)
                | isFalse hjT =>
                    have hLtI : mapCircleIndex circs circs' i < circs'.length :=
                      (mapCircleIndex_crossing_unchanged D s idx hIdx hBit ⟨i, hiC⟩ hi1 hi2).1
                    rw [mapCircleIndex_trivial circs circs' j (by omega0)] at hEq
                    exact False.elim (by omega0)
            | isFalse hiT =>
                cases Nat.decLt j circs.length with
                | isTrue hjC =>
                    have hLtJ : mapCircleIndex circs circs' j < circs'.length :=
                      (mapCircleIndex_crossing_unchanged D s idx hIdx hBit ⟨j, hjC⟩ hj1 hj2).1
                    rw [mapCircleIndex_trivial circs circs' i (by omega0)] at hEq
                    exact False.elim (by omega0)
                | isFalse hjT =>
                    rw [mapCircleIndex_trivial circs circs' i (by omega0),
                        mapCircleIndex_trivial circs circs' j (by omega0)] at hEq
                    omega0
          have hPopS' : popCountAux s' D.crossings = popCountAux s D.crossings + 1 :=
            popCountAux_setBit s idx hBit D.crossings hIdx
          by_cases hU : u1 ≠ u2
          · rw [ite_eq_left hU] at hMem
            have ⟨hvEq, hLenMerge⟩ := merge_circle_count D s idx hIdx hBit hU
            have hLenMerge' : circs'.length + 1 = circs.length := hLenMerge
            have hkEq : k' + 1 = k := by
              change (circs'.length + D.trivialCircles) + 1 = circs.length + D.trivialCircles
              clear hDisjAll hInjAll hMem hClass hU; omega0
            have hv1LtK' : v1 < k' := Nat.lt_of_lt_of_le hv1Lt (Nat.le_add_right _ _)
            have hu1LtK : u1 < k := Nat.lt_of_lt_of_le hu1Lt (Nat.le_add_right _ _)
            have hu2LtK : u2 < k := Nat.lt_of_lt_of_le hu2Lt (Nat.le_add_right _ _)
            have hT := transferLabelsAux_spec circs circs' u1 u2 k' b.labelMask v1 v2 k 0
              hDisjAll hInjAll (getBit_zero v1) (getBit_zero v2)
            rw [popCountAux_zero] at hT
            let baseM := transferLabelsAux circs circs' u1 u2 b.labelMask k 0
            cases hb1 : getBit b.labelMask u1 <;> cases hb2 : getBit b.labelMask u2
            · rw [hb1, hb2] at hMem
              change (b', sgn) ∈ [(⟨s', setMaskBit baseM v1 false⟩, _)] at hMem
              cases hMem with
              | head =>
                  unfold quantDeg quantDegWithCount stateCircleCount
                  change ((k' : Int) - 2 * (popCountAux baseM k' : Int)) +
                    (popCountAux s' D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int) =
                    ((k : Int) - 2 * (popCountAux b.labelMask k : Int)) +
                    (popCountAux s D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int)
                  have hPopBase : popCountAux baseM k' = popCountAux b.labelMask k := by
                    have h := hT.2.2
                    change popCountAux baseM k' + (if u1 < k ∧ getBit b.labelMask u1 = true then 1 else 0) +
                      (if u2 < k ∧ u2 ≠ u1 ∧ getBit b.labelMask u2 = true then 1 else 0) =
                      0 + popCountAux b.labelMask k at h
                    rw [hb1, hb2] at h
                    have hN1 : ¬(u1 < k ∧ false = true) := fun x => by cases x.2
                    have hN2 : ¬(u2 < k ∧ u2 ≠ u1 ∧ false = true) := fun x => by cases x.2.2
                    rw [ite_eq_right hN1, ite_eq_right hN2] at h
                    exact nat_eq_of_add_zero_zero h
                  rw [hPopBase, hPopS']
                  exact quantDeg_merge_eq hkEq
              | tail _ h => cases h
            · rw [hb1, hb2] at hMem
              change (b', sgn) ∈ [(⟨s', setMaskBit baseM v1 true⟩, _)] at hMem
              cases hMem with
              | head =>
                  unfold quantDeg quantDegWithCount stateCircleCount
                  change ((k' : Int) - 2 * (popCountAux (setBit baseM v1) k' : Int)) +
                    (popCountAux s' D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int) =
                    ((k : Int) - 2 * (popCountAux b.labelMask k : Int)) +
                    (popCountAux s D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int)
                  have hPopOut : popCountAux (setBit baseM v1) k' = popCountAux b.labelMask k := by
                    rw [popCountAux_setBit baseM v1 hT.1 k' hv1LtK']
                    have h := hT.2.2
                    change popCountAux baseM k' + (if u1 < k ∧ getBit b.labelMask u1 = true then 1 else 0) +
                      (if u2 < k ∧ u2 ≠ u1 ∧ getBit b.labelMask u2 = true then 1 else 0) =
                      0 + popCountAux b.labelMask k at h
                    rw [hb1, hb2] at h
                    have hN1 : ¬(u1 < k ∧ false = true) := fun x => by cases x.2
                    have hY2 : u2 < k ∧ u2 ≠ u1 ∧ true = true := ⟨hu2LtK, fun x => hU x.symm, rfl⟩
                    rw [ite_eq_right hN1, ite_eq_left hY2] at h
                    exact nat_succ_eq_of_add_zero_one h
                  rw [hPopOut, hPopS']
                  exact quantDeg_merge_eq hkEq
              | tail _ h => cases h
            · rw [hb1, hb2] at hMem
              change (b', sgn) ∈ [(⟨s', setMaskBit baseM v1 true⟩, _)] at hMem
              cases hMem with
              | head =>
                  unfold quantDeg quantDegWithCount stateCircleCount
                  change ((k' : Int) - 2 * (popCountAux (setBit baseM v1) k' : Int)) +
                    (popCountAux s' D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int) =
                    ((k : Int) - 2 * (popCountAux b.labelMask k : Int)) +
                    (popCountAux s D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int)
                  have hPopOut : popCountAux (setBit baseM v1) k' = popCountAux b.labelMask k := by
                    rw [popCountAux_setBit baseM v1 hT.1 k' hv1LtK']
                    have h := hT.2.2
                    change popCountAux baseM k' + (if u1 < k ∧ getBit b.labelMask u1 = true then 1 else 0) +
                      (if u2 < k ∧ u2 ≠ u1 ∧ getBit b.labelMask u2 = true then 1 else 0) =
                      0 + popCountAux b.labelMask k at h
                    rw [hb1, hb2] at h
                    have hY1 : u1 < k ∧ true = true := ⟨hu1LtK, rfl⟩
                    have hN2 : ¬(u2 < k ∧ u2 ≠ u1 ∧ false = true) := fun x => by cases x.2.2
                    rw [ite_eq_left hY1, ite_eq_right hN2] at h
                    exact nat_succ_eq_of_add_one_zero h
                  rw [hPopOut, hPopS']
                  exact quantDeg_merge_eq hkEq
              | tail _ h => cases h
            · rw [hb1, hb2] at hMem; cases hMem
          · rw [ite_eq_right hU] at hMem
            have huEq : u1 = u2 := by
              cases decEq u1 u2 with
              | isTrue h => exact h
              | isFalse h => exact False.elim (hU h)
            have ⟨hvNe, hLenSplit⟩ :=
              split_circle_count D s idx hIdx hBit (hClass (maskToState s) ⟨idx, hIdx⟩) huEq
            have hLenSplit' : circs'.length = circs.length + 1 := hLenSplit
            have hkEq : k' = k + 1 := by
              change circs'.length + D.trivialCircles = (circs.length + D.trivialCircles) + 1
              clear hDisjAll hInjAll hMem hClass hU; omega0
            have hv1LtK' : v1 < k' := Nat.lt_of_lt_of_le hv1Lt (Nat.le_add_right _ _)
            have hv2LtK' : v2 < k' := Nat.lt_of_lt_of_le hv2Lt (Nat.le_add_right _ _)
            have hu1LtK : u1 < k := Nat.lt_of_lt_of_le hu1Lt (Nat.le_add_right _ _)
            have hT := transferLabelsAux_spec circs circs' u1 u1 k' b.labelMask v1 v2 k 0
              (fun j hj hj1 _ => hDisjAll j hj hj1 (huEq ▸ hj1))
              (fun i j hi hj hi1 _ hj1 _ => hInjAll i j hi hj hi1 (huEq ▸ hi1) hj1 (huEq ▸ hj1))
              (getBit_zero v1) (getBit_zero v2)
            have hNotSelf : ¬(u1 < k ∧ u1 ≠ u1 ∧ getBit b.labelMask u1 = true) := fun x => x.2.1 rfl
            rw [popCountAux_zero, ite_eq_right hNotSelf] at hT
            let base := transferLabelsAux circs circs' u1 u1 b.labelMask k 0
            cases hb1 : getBit b.labelMask u1 with
            | true =>
                rw [hb1, ite_eq_left rfl] at hMem
                cases hMem with
                | head =>
                    unfold quantDeg quantDegWithCount stateCircleCount
                    change ((k' : Int) - 2 * (popCountAux (setBit (setBit base v1) v2) k' : Int)) +
                      (popCountAux s' D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int) =
                      ((k : Int) - 2 * (popCountAux b.labelMask k : Int)) +
                      (popCountAux s D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int)
                    have hv2Zero : getBit (setBit base v1) v2 = false :=
                      (getBit_setBit_ne base v1 v2 hT.1 hvNe.symm).trans hT.2.1
                    have hPopOut : popCountAux (setBit (setBit base v1) v2) k' =
                        popCountAux b.labelMask k + 1 := by
                      rw [popCountAux_setBit (setBit base v1) v2 hv2Zero k' hv2LtK',
                          popCountAux_setBit base v1 hT.1 k' hv1LtK']
                      have h := hT.2.2
                      change popCountAux base k' + (if u1 < k ∧ getBit b.labelMask u1 = true then 1 else 0) + 0 =
                        0 + popCountAux b.labelMask k at h
                      rw [hb1] at h
                      have hY1 : u1 < k ∧ true = true := ⟨hu1LtK, rfl⟩
                      rw [ite_eq_left hY1] at h
                      exact nat_add_two_eq_succ h
                    rw [hPopOut, hPopS']
                    exact quantDeg_split_eq hkEq
                | tail _ h => cases h
            | false =>
                rw [hb1, ite_eq_right (by decide : false ≠ true)] at hMem
                have hPopBase : popCountAux base k' = popCountAux b.labelMask k := by
                  have h := hT.2.2
                  change popCountAux base k' + (if u1 < k ∧ getBit b.labelMask u1 = true then 1 else 0) + 0 =
                    0 + popCountAux b.labelMask k at h
                  rw [hb1] at h
                  have hN1 : ¬(u1 < k ∧ false = true) := fun x => by cases x.2
                  rw [ite_eq_right hN1] at h
                  exact nat_eq_of_add_zero_zero h
                cases hMem with
                | head =>
                    unfold quantDeg quantDegWithCount stateCircleCount
                    change ((k' : Int) - 2 * (popCountAux (setBit base v2) k' : Int)) +
                      (popCountAux s' D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int) =
                      ((k : Int) - 2 * (popCountAux b.labelMask k : Int)) +
                      (popCountAux s D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int)
                    rw [popCountAux_setBit base v2 hT.2.1 k' hv2LtK', hPopBase, hPopS']
                    exact quantDeg_split_eq hkEq
                | tail _ hTail =>
                    cases hTail with
                    | head =>
                        unfold quantDeg quantDegWithCount stateCircleCount
                        change ((k' : Int) - 2 * (popCountAux (setBit base v1) k' : Int)) +
                          (popCountAux s' D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int) =
                          ((k : Int) - 2 * (popCountAux b.labelMask k : Int)) +
                          (popCountAux s D.crossings : Int) + (posCrossings D : Int) - 2 * (negCrossings D : Int)
                        rw [popCountAux_setBit base v1 hT.1 k' hv1LtK', hPopBase, hPopS']
                        exact quantDeg_split_eq hkEq
                    | tail _ h => cases h

/-- **Bidegree `(+1, 0)` of the full Khovanov differential on any classical cube**: for every
diagram `D` with `IsClassicalCube D`, state `b.state < 2 ^ D.crossings`, and `(b', sgn) ∈ diffBasis D b`,
`homDeg D b'.state = homDeg D b.state + 1` and
`quantDeg D b'.state b'.labelMask = quantDeg D b.state b.labelMask`. -/
theorem diffBasis_bidegree (D : LinkDiagram) (hClass : IsClassicalCube D)
    (b b' : ChainBasis) (sgn : Int) (hStateLt : b.state < 2 ^ D.crossings)
    (hMem : (b', sgn) ∈ diffBasis D b) :
    homDeg D b'.state = homDeg D b.state + 1 ∧
    quantDeg D b'.state b'.labelMask = quantDeg D b.state b.labelMask := by
  unfold diffBasis diffBasisTable at hMem
  rcases mem_flatMap_elim hMem with ⟨idx, _, hEdge⟩
  exact edgeMapTerms_bidegree D hClass idx b b' sgn hStateLt hEdge

end

end Purelib.Topology.Knot.Homology.Khovanov.ChainComplex
