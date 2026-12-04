module

public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Diagram.Basic
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Cardinality
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-!
# Gauss codes, Dowker–Thistlethwaite codes, and alternating diagram detection

Extracts oriented signed Gauss codes (`gaussCode`) and standard Dowker–Thistlethwaite (DT)
codes (`dowkerCode`) directly from any oriented `LinkDiagram`, implements alternating-diagram
detection (`isAlternating`) and odd–even pairing verification (`hasValidOddEvenPairing`),
and provides constructive diagram reconstruction from valid signed Gauss codes (`ofGaussCode`).
-/

namespace Purelib.Topology.Knot.Diagram.GaussCode

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Diagram.Basic

public section

/-! ## Signed Gauss entries and component tracing -/

set_option genInjectivity false in
/-- One crossing visit along an oriented component in a signed Gauss code. -/
structure GaussEntry where
  /-- Crossing index `0 ≤ crossing < D.crossings`. -/
  crossing : Nat
  /-- `true` when traversing the over-strand (`2 * crossing`), `false` for the under-strand. -/
  isOver : Bool
  /-- Orientation sign of the crossing. -/
  sign : CrossingSign

/-- Structural boolean equality on `GaussEntry`, exposed for kernel reduction. -/
@[expose] def GaussEntry.beq (a b : GaussEntry) : Bool :=
  a.crossing == b.crossing && a.isOver == b.isOver && decide (a.sign = b.sign)

/-- Convert a port index `p : Fin (2 * D.crossings)` to its `GaussEntry`. -/
@[expose] def portToGaussEntry (D : LinkDiagram) (p : Fin (2 * D.crossings)) : GaussEntry :=
  let idx := p.val / 2
  have hIdx : idx < D.crossings := by have := p.isLt; omega0
  ⟨idx, p.val % 2 = 0, D.signs ⟨idx, hIdx⟩⟩

/-- Convert a `GaussEntry` back to its port index `2 * crossing + (if isOver then 0 else 1)`. -/
@[expose] def gaussEntryToPort (e : GaussEntry) : Nat :=
  2 * e.crossing + if e.isOver then 0 else 1

/-- Trace one closed port cycle of `D.glue` starting at `start`, returning the ordered list of
visited port indices (fuel bounded by `2 * D.crossings`). -/
@[expose] def tracePortCycleAux (D : LinkDiagram) (start : Fin (2 * D.crossings)) :
    Nat → Fin (2 * D.crossings) → List (Fin (2 * D.crossings))
  | 0, _ => []
  | fuel + 1, cur =>
      let next := D.glue.forward cur
      if next.val = start.val then [cur]
      else cur :: tracePortCycleAux D start fuel next

/-- Extract all disjoint port cycles of `D.glue` ordered by smallest port index. -/
@[expose] def buildPortCyclesAux (D : LinkDiagram) :
    (k : Nat) → k ≤ 2 * D.crossings → List Nat → List (List (Fin (2 * D.crossings)))
  | 0, _, _ => []
  | k + 1, hk, seen =>
      let pVal := 2 * D.crossings - 1 - k
      have hp : pVal < 2 * D.crossings := by omega0
      if seen.contains pVal then
        buildPortCyclesAux D k (Nat.le_of_succ_le hk) seen
      else
        let p : Fin (2 * D.crossings) := ⟨pVal, hp⟩
        let cyc := tracePortCycleAux D p (2 * D.crossings) p
        let newSeen := cyc.map (fun q => q.val) ++ seen
        cyc :: buildPortCyclesAux D k (Nat.le_of_succ_le hk) newSeen

/-- Oriented signed Gauss code of `D`: one list of `GaussEntry` visits per crossing-bearing
link component (crossing-free trivial circles contribute no crossing visits). -/
@[expose] def gaussCode (D : LinkDiagram) : List (List GaussEntry) :=
  (buildPortCyclesAux D (2 * D.crossings) (Nat.le_refl _) []).map
    (fun cyc => cyc.map (portToGaussEntry D))

/-! ## Alternating diagram predicate -/

/-- Check whether adjacent entries in a cyclic Gauss component strictly alternate over/under. -/
@[expose] def alternatingPairsAux : Bool → List GaussEntry → Bool
  | _, [] => true
  | prevOver, e :: rest =>
      (e.isOver != prevOver) && alternatingPairsAux e.isOver rest

/-- Check whether a single cyclic Gauss component alternates over/under (including wrap-around). -/
@[expose] def isAlternatingCycle : List GaussEntry → Bool
  | [] => true
  | e :: rest =>
      match (e :: rest).getLast? with
      | none => true
      | some lastE => (e.isOver != lastE.isOver) && alternatingPairsAux e.isOver rest

/-- Executable check whether every crossing-bearing component of `D` is strictly alternating
(over, under, over, under, ...). -/
@[expose] def isAlternating (D : LinkDiagram) : Bool :=
  (gaussCode D).all isAlternatingCycle

/-! ## Dowker–Thistlethwaite (DT) code extraction -/

/-- Attach 1-based visit numbers `1, 2, ..., m` to a Gauss cycle. -/
@[expose] def labelVisitsAux : Nat → List GaussEntry → List (Nat × GaussEntry)
  | _, [] => []
  | k, e :: rest => (k, e) :: labelVisitsAux (k + 1) rest

/-- Find the partner visit `(label, entry)` for crossing `c` with `label ≠ selfLabel`. -/
@[expose] def findPartnerVisit (c selfLabel : Nat) :
    List (Nat × GaussEntry) → Option (Nat × GaussEntry)
  | [] => none
  | (lbl, e) :: rest =>
      if e.crossing = c && lbl ≠ selfLabel then some (lbl, e)
      else findPartnerVisit c selfLabel rest

/-- Extract the standard Dowker–Thistlethwaite (DT) code of a 1-component knot diagram `D`:
for each odd visit `1, 3, ..., 2 c - 1`, records the partner even visit label, negated when
that even visit is an over-crossing (so an alternating knot starting on an over-crossing yields
an all-positive list of even integers, e.g., `3_1 → [4, 6, 2]`, `4_1 → [4, 6, 8, 2]`). -/
@[expose] def dowkerCode (D : LinkDiagram) : List Int :=
  match gaussCode D with
  | [cyc] =>
      let labeled := labelVisitsAux 1 cyc
      labeled.flatMap (fun (lbl, e) =>
        if lbl % 2 = 1 then
          match findPartnerVisit e.crossing lbl labeled with
          | some (partnerLbl, partnerE) =>
              let signed : Int := if partnerE.isOver then -(partnerLbl : Int) else (partnerLbl : Int)
              [signed]
          | none => []
        else [])
  | _ => []

/-- Verify the planar odd–even pairing property: every crossing in a 1-component knot diagram
has one odd visit label and one even visit label. -/
@[expose] def hasValidOddEvenPairing (D : LinkDiagram) : Bool :=
  match gaussCode D with
  | [cyc] =>
      let labeled := labelVisitsAux 1 cyc
      labeled.all (fun (lbl, e) =>
        match findPartnerVisit e.crossing lbl labeled with
        | some (partnerLbl, _) => decide (lbl % 2 ≠ partnerLbl % 2)
        | none => false)
  | _ => D.crossings = 0

/-! ## Constructive diagram reconstruction from a signed Gauss code -/

/-- Extract all directed successor edges `(srcPort, dstPort)` from one cyclic Gauss component. -/
@[expose] def cyclePortEdgesAux (firstPort : Nat) : List GaussEntry → List (Nat × Nat)
  | [] => []
  | [e] => [(gaussEntryToPort e, firstPort)]
  | e1 :: e2 :: rest =>
      (gaussEntryToPort e1, gaussEntryToPort e2) :: cyclePortEdgesAux firstPort (e2 :: rest)

/-- Extract all directed successor port edges from a full Gauss code. -/
@[expose] def gaussPortEdges (gc : List (List GaussEntry)) : List (Nat × Nat) :=
  gc.flatMap (fun cyc =>
    match cyc with
    | [] => []
    | e :: _ => cyclePortEdgesAux (gaussEntryToPort e) cyc)

/-- Look up the forward target of `src` in an edge list. -/
@[expose] def lookupFwd (src : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest => if u = src then v else lookupFwd src rest

/-- Look up the backward source of `dst` in an edge list. -/
@[expose] def lookupBwd (dst : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest => if v = dst then u else lookupBwd dst rest

/-- Look up the crossing sign of crossing `c` in a Gauss code. -/
@[expose] def lookupSign (c : Nat) : List GaussEntry → CrossingSign
  | [] => .positive
  | e :: rest => if e.crossing = c then e.sign else lookupSign c rest

/-- Check that `fwd` and `bwd` form a valid bijection on `Fin m` and construct it. -/
@[expose] def buildBijectionFromEdges (m : Nat) (edges : List (Nat × Nat)) :
    Option (Bijection m m) :=
  if hM : m = 0 then
    some (Bijection.identity m)
  else
    have hPos : 0 < m := by omega0
    let fwd : Fin m → Fin m := fun i =>
      let v := lookupFwd i.val edges
      if hv : v < m then ⟨v, hv⟩ else ⟨0, hPos⟩
    let bwd : Fin m → Fin m := fun i =>
      let u := lookupBwd i.val edges
      if hu : u < m then ⟨u, hu⟩ else ⟨0, hPos⟩
    if hBF : ∀ i : Fin m, bwd (fwd i) = i then
      if hFB : ∀ i : Fin m, fwd (bwd i) = i then
        some ⟨fwd, bwd, hBF, hFB⟩
      else none
    else none

/-- Reconstruct an oriented `LinkDiagram` directly from a signed Gauss code `gc` with `c`
crossings and `triv` trivial circles (returning `none` if the port edges do not define a valid
bijection on `Fin (2 * c)`). -/
@[expose] def ofGaussCode (c triv : Nat) (gc : List (List GaussEntry)) : Option LinkDiagram :=
  let edges := gaussPortEdges gc
  let flat := gc.flatMap (fun cyc => cyc)
  match buildBijectionFromEdges (2 * c) edges with
  | none => none
  | some glue =>
      some
        { crossings := c
          trivialCircles := triv
          signs := fun idx => lookupSign idx.val flat
          glue := glue }

/-! ## General Gauss-code structural, alternating-mirror, and round-trip theorems -/

/-- Converting a port index to a `GaussEntry` and back recovers its exact port value. -/
theorem gaussEntryToPort_portToGaussEntry (D : LinkDiagram) (p : Fin (2 * D.crossings)) :
    gaussEntryToPort (portToGaussEntry D p) = p.val := by
  unfold gaussEntryToPort portToGaussEntry
  dsimp only
  have hDM := Data.Nat.Division.mod_add_div p.val 2
  by_cases hEven : p.val % 2 = 0
  · rw [decide_eq_true hEven, ite_eq_left rfl]; omega0
  · rw [decide_eq_false hEven, ite_eq_right (by decide : false ≠ true)]; omega0

private theorem tracePortCycleAux_eq_ofFn (D : LinkDiagram) (start : Fin (2 * D.crossings))
    (orb : Orbit D.glue start) :
    ∀ (rem fuel step : Nat), step + rem = orb.length → 0 < rem → rem ≤ fuel →
      tracePortCycleAux D start fuel (iterateForward D.glue step start) =
        List.ofFn (fun i : Fin rem => iterateForward D.glue (step + i.val) start)
  | 0, _, _, _, hPos, _ => False.elim (Nat.not_lt_zero _ hPos)
  | rem + 1, 0, _, _, _, hLe => False.elim (by omega0)
  | rem + 1, fuel + 1, step, hSum, _, hLe => by
      change (if (D.glue.forward (iterateForward D.glue step start)).val = start.val then
          [iterateForward D.glue step start]
        else
          iterateForward D.glue step start ::
            tracePortCycleAux D start fuel (D.glue.forward (iterateForward D.glue step start))) = _
      have hNext : D.glue.forward (iterateForward D.glue step start) =
          iterateForward D.glue (step + 1) start :=
        (iterateForward_succ D.glue step start).symm
      rw [hNext]
      cases rem with
      | zero =>
          have hRet : (iterateForward D.glue (step + 1) start).val = start.val := by
            have hEq : step + 1 = orb.length := by omega0
            rw [hEq, orb.returned]
          rw [ite_eq_left hRet, Data.List.OfFn.Basic.ofFn_succ]
          change [iterateForward D.glue step start] = iterateForward D.glue (step + 0) start :: []
          rw [Nat.add_zero]
      | succ rem' =>
          have hNe : (iterateForward D.glue (step + 1) start).val ≠ start.val := by
            intro hVal
            exact orb.minimal (step + 1) (Nat.zero_lt_succ step) (by omega0) (Fin.ext hVal)
          rw [ite_eq_right hNe, Data.List.OfFn.Basic.ofFn_succ]
          have hTail := tracePortCycleAux_eq_ofFn D start orb (rem' + 1) fuel (step + 1)
            (by omega0) (Nat.zero_lt_succ rem') (by omega0)
          rw [hTail, Nat.add_zero]
          apply congrArg (iterateForward D.glue step start :: ·)
          exact Data.List.OfFn.Basic.ofFn_congr (fun i => by
            have hIdx : step + 1 + i.val = step + i.succ.val := by change step + 1 + i.val = step + (i.val + 1); omega0
            rw [hIdx])

private theorem tracePortCycleAux_eq_orbit (D : LinkDiagram) (start : Fin (2 * D.crossings)) :
    tracePortCycleAux D start (2 * D.crossings) start =
      (Orbit.ofPermutation D.glue start).nodes := by
  let orb := Orbit.ofPermutation D.glue start
  have h := tracePortCycleAux_eq_ofFn D start orb orb.length (2 * D.crossings) 0
    (Nat.zero_add _) orb.positive orb.bounded
  rw [orb.nodes_eq]
  exact h.trans (Data.List.OfFn.Basic.ofFn_congr (fun i => by
    have hZ : 0 + i.val = i.val := Nat.zero_add i.val
    rw [hZ]))

private theorem nat_beq_self : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => nat_beq_self a

private theorem nat_beq_ne : ∀ a b : Nat, a ≠ b → Nat.beq a b = false
  | 0, 0, h => False.elim (h rfl)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => nat_beq_ne a b (fun hEq => h (congrArg Nat.succ hEq))

private theorem getElem_eq_of_eq {α : Type} {xs ys : List α} (h : xs = ys) {i : Nat}
    (hi : i < xs.length) : xs[i]'hi = ys[i]'(h ▸ hi) := by
  cases h; rfl

private theorem mem_contains_iff {a : Nat} :
    ∀ (xs : List Nat), xs.contains a = true ↔ a ∈ xs
  | [] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | x :: rest => by
      change (List.elem a (x :: rest)) = true ↔ a ∈ x :: rest
      cases Nat.decEq a x with
      | isTrue hEq =>
          subst hEq
          have hBeq : (a == a) = true := nat_beq_self a
          change (match a == a with | true => true | false => rest.elem a) = true ↔ a ∈ a :: rest
          rw [hBeq]
          exact ⟨fun _ => List.mem_cons_self, fun _ => rfl⟩
      | isFalse hNe =>
          have hBeq : (a == x) = false := nat_beq_ne a x hNe
          change (match a == x with | true => true | false => rest.elem a) = true ↔ a ∈ x :: rest
          rw [hBeq]
          change rest.contains a = true ↔ a ∈ x :: rest
          constructor
          · intro h; exact List.mem_cons_of_mem x ((mem_contains_iff rest).mp h)
          · intro h
            cases h with
            | head => exact False.elim (hNe rfl)
            | tail _ hIn => exact (mem_contains_iff rest).mpr hIn

private theorem nodup_append_of_disjoint {α : Type} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ a, a ∈ xs → a ∉ ys) → (xs ++ ys).Nodup
  | [], _, _, hY, _ => hY
  | x :: xs, ys, List.Pairwise.cons hx hXs, hY, hDisj => by
      refine List.Pairwise.cons (fun y hy hEq => ?_)
        (nodup_append_of_disjoint hXs hY (fun a ha => hDisj a (List.mem_cons_of_mem x ha)))
      subst hEq
      rcases Data.List.Membership.mem_append.mp hy with hInXs | hInYs
      · exact hx x hInXs rfl
      · exact hDisj x List.mem_cons_self hInYs

private theorem buildPortCyclesAux_inv (D : LinkDiagram) :
    ∀ (k : Nat) (hk : k ≤ 2 * D.crossings) (seen : List Nat),
      seen.Nodup →
      (∀ q : Fin (2 * D.crossings), q.val ∈ seen → (D.glue.forward q).val ∈ seen) →
      (∀ q : Fin (2 * D.crossings), q.val ∈ seen → (D.glue.backward q).val ∈ seen) →
      (∀ p : Fin (2 * D.crossings), p.val < 2 * D.crossings - k → p.val ∈ seen) →
      let cycles := buildPortCyclesAux D k hk seen
      let flat := cycles.flatMap (fun cyc => cyc)
      (∀ cyc, cyc ∈ cycles → ∃ p : Fin (2 * D.crossings), cyc = (Orbit.ofPermutation D.glue p).nodes) ∧
      (flat.map Fin.val ++ seen).Nodup ∧
      (∀ p : Fin (2 * D.crossings), p ∈ flat ∨ p.val ∈ seen)
  | 0, _, seen, hNodup, _, _, hBelow =>
      ⟨fun _ h => (by cases h), hNodup, fun p => Or.inr (hBelow p (by have := p.isLt; omega0))⟩
  | k + 1, hk, seen, hNodup, hFwd, hBwd, hBelow => by
      dsimp only
      let pVal := 2 * D.crossings - 1 - k
      have hp : pVal < 2 * D.crossings := by omega0
      have hBelowNext : ∀ q : Fin (2 * D.crossings), q.val < 2 * D.crossings - k →
          q.val = pVal ∨ q.val ∈ seen := fun q hq => by
        by_cases hEq : q.val = pVal
        · exact Or.inl hEq
        · exact Or.inr (hBelow q (by omega0))
      have hStep : buildPortCyclesAux D (k + 1) hk seen =
          if seen.contains pVal then
            buildPortCyclesAux D k (Nat.le_of_succ_le hk) seen
          else
            let p : Fin (2 * D.crossings) := ⟨pVal, hp⟩
            let cyc := tracePortCycleAux D p (2 * D.crossings) p
            cyc :: buildPortCyclesAux D k (Nat.le_of_succ_le hk) (cyc.map Fin.val ++ seen) := rfl
      rw [hStep]
      cases hCont : seen.contains pVal with
      | true =>
          rw [ite_eq_left rfl]
          have hPIn : pVal ∈ seen := (mem_contains_iff seen).mp hCont
          exact buildPortCyclesAux_inv D k (Nat.le_of_succ_le hk) seen hNodup hFwd hBwd
            (fun q hq => by
              rcases hBelowNext q hq with hEq | hIn
              · rw [hEq]; exact hPIn
              · exact hIn)
      | false =>
          rw [ite_eq_right (by decide : false ≠ true)]
          dsimp only
          let p : Fin (2 * D.crossings) := ⟨pVal, hp⟩
          let orb := Orbit.ofPermutation D.glue p
          have hTr : tracePortCycleAux D p (2 * D.crossings) p = orb.nodes :=
            tracePortCycleAux_eq_orbit D p
          have hPNotIn : pVal ∉ seen := fun hIn => by
            have hT := (mem_contains_iff seen).mpr hIn
            rw [hCont] at hT; cases hT
          have hDisj : ∀ a, a ∈ orb.nodes.map Fin.val → a ∉ seen := by
            intro a ha hInSeen
            rcases Data.List.Map.mem_map.mp ha with ⟨q, hqOrb, hqVal⟩
            rcases (orb.mem_nodes q).mp hqOrb with ⟨idx, hIdx⟩
            rw [orb.node_eq] at hIdx
            have hBwdIter : ∀ (s : Nat) (x : Fin (2 * D.crossings)),
                x.val ∈ seen → (iterateForward D.glue s x).val ∈ seen := by
              intro s
              induction s with
              | zero => intro _ hx; exact hx
              | succ s ih => intro x hx; rw [iterateForward_succ]; exact hFwd _ (ih x hx)
            have hQIn : q.val ∈ seen := by rw [hqVal]; exact hInSeen
            have hRet : iterateForward D.glue (orb.length - idx.val) q = p := by
              rw [← hIdx, ← iterateForward_add]
              have hSum : idx.val + (orb.length - idx.val) = orb.length := by
                have := idx.isLt; omega0
              rw [hSum, orb.returned]
            have hPInSeen : p.val ∈ seen := by
              rw [← hRet]; exact hBwdIter (orb.length - idx.val) q hQIn
            exact hPNotIn hPInSeen
          have hOrbValNodup : (orb.nodes.map Fin.val).Nodup :=
            Data.List.Nodup.nodup_map_of_injective (fun _ _ h => Fin.ext h) orb.nodes_unique
          have hNewSeenNodup : (orb.nodes.map Fin.val ++ seen).Nodup :=
            nodup_append_of_disjoint hOrbValNodup hNodup hDisj
          have hNewFwd : ∀ q : Fin (2 * D.crossings), q.val ∈ orb.nodes.map Fin.val ++ seen →
              (D.glue.forward q).val ∈ orb.nodes.map Fin.val ++ seen := by
            intro q hq
            rcases Data.List.Membership.mem_append.mp hq with hInO | hInS
            · rcases Data.List.Map.mem_map.mp hInO with ⟨q', hq'O, hq'V⟩
              have hEqQ : q' = q := Fin.ext hq'V
              subst hEqQ
              exact Data.List.Membership.mem_append.mpr
                (.inl (Data.List.Map.mem_map.mpr ⟨D.glue.forward q', orb.forward_closed hq'O, rfl⟩))
            · exact Data.List.Membership.mem_append.mpr (.inr (hFwd q hInS))
          have hNewBwd : ∀ q : Fin (2 * D.crossings), q.val ∈ orb.nodes.map Fin.val ++ seen →
              (D.glue.backward q).val ∈ orb.nodes.map Fin.val ++ seen := by
            intro q hq
            rcases Data.List.Membership.mem_append.mp hq with hInO | hInS
            · rcases Data.List.Map.mem_map.mp hInO with ⟨q', hq'O, hq'V⟩
              have hEqQ : q' = q := Fin.ext hq'V
              subst hEqQ
              exact Data.List.Membership.mem_append.mpr
                (.inl (Data.List.Map.mem_map.mpr ⟨D.glue.backward q', orb.backward_closed hq'O, rfl⟩))
            · exact Data.List.Membership.mem_append.mpr (.inr (hBwd q hInS))
          have hNewBelow : ∀ q : Fin (2 * D.crossings), q.val < 2 * D.crossings - k →
              q.val ∈ orb.nodes.map Fin.val ++ seen := by
            intro q hq
            rcases hBelowNext q hq with hEq | hIn
            · have hEqP : q = p := Fin.ext hEq
              subst hEqP
              exact Data.List.Membership.mem_append.mpr
                (.inl (Data.List.Map.mem_map.mpr ⟨p, orb.start_mem, rfl⟩))
            · exact Data.List.Membership.mem_append.mpr (.inr hIn)
          have hRec := buildPortCyclesAux_inv D k (Nat.le_of_succ_le hk)
            (orb.nodes.map Fin.val ++ seen) hNewSeenNodup hNewFwd hNewBwd hNewBelow
          change (∀ cyc, cyc ∈ tracePortCycleAux D p (2 * D.crossings) p ::
                buildPortCyclesAux D k (Nat.le_of_succ_le hk)
                  ((tracePortCycleAux D p (2 * D.crossings) p).map Fin.val ++ seen) →
                ∃ q, cyc = (Orbit.ofPermutation D.glue q).nodes) ∧
            (((tracePortCycleAux D p (2 * D.crossings) p ::
                buildPortCyclesAux D k (Nat.le_of_succ_le hk)
                  ((tracePortCycleAux D p (2 * D.crossings) p).map Fin.val ++ seen)).flatMap
                (fun cyc => cyc)).map Fin.val ++ seen).Nodup ∧
            (∀ q : Fin (2 * D.crossings),
              q ∈ (tracePortCycleAux D p (2 * D.crossings) p ::
                buildPortCyclesAux D k (Nat.le_of_succ_le hk)
                  ((tracePortCycleAux D p (2 * D.crossings) p).map Fin.val ++ seen)).flatMap
                (fun cyc => cyc) ∨ q.val ∈ seen)
          rw [hTr]
          refine ⟨fun cyc hCyc => ?_, ?_, fun q => ?_⟩
          · cases hCyc with
            | head => exact ⟨p, rfl⟩
            | tail _ hIn => exact hRec.1 cyc hIn
          · let tailFlat := (buildPortCyclesAux D k (Nat.le_of_succ_le hk)
                (orb.nodes.map Fin.val ++ seen)).flatMap (fun cyc => cyc)
            have hMapApp : ((orb.nodes ++ tailFlat).map Fin.val ++ seen) =
                orb.nodes.map Fin.val ++ (tailFlat.map Fin.val ++ seen) := by
              rw [Data.List.Map.map_append, Data.List.Append.append_assoc]
            change ((orb.nodes ++ tailFlat).map Fin.val ++ seen).Nodup
            rw [hMapApp]
            have hRecNodup : (tailFlat.map Fin.val ++ (orb.nodes.map Fin.val ++ seen)).Nodup := hRec.2.1
            have hNodupSplit : ∀ {A B C : List Nat},
                (B ++ (A ++ C)).Nodup → (A ++ (B ++ C)).Nodup := by
              intro A B C hBAC
              have hPart : ∀ {X Y : List Nat}, (X ++ Y).Nodup →
                  X.Nodup ∧ Y.Nodup ∧ (∀ a, a ∈ X → a ∉ Y) := by
                intro X Y
                induction X with
                | nil => intro h; exact ⟨List.Pairwise.nil, h, fun _ hm => by cases hm⟩
                | cons x xs ih =>
                    intro h
                    cases h with
                    | cons hx hTail =>
                        have ⟨hXs, hY, hD⟩ := ih hTail
                        refine ⟨List.Pairwise.cons
                          (fun y hy => hx y (Data.List.Membership.mem_append.mpr (.inl hy))) hXs,
                          hY, fun a ha hInY => ?_⟩
                        cases ha with
                        | head => exact hx x (Data.List.Membership.mem_append.mpr (.inr hInY)) rfl
                        | tail _ hInXs => exact hD a hInXs hInY
              have ⟨hB, hAC, hBDisjAC⟩ := hPart hBAC
              have ⟨hA, hC, hADisjC⟩ := hPart hAC
              have hBC : (B ++ C).Nodup :=
                nodup_append_of_disjoint hB hC
                  (fun a ha hInC => hBDisjAC a ha (Data.List.Membership.mem_append.mpr (.inr hInC)))
              exact nodup_append_of_disjoint hA hBC (fun a ha hInBC => by
                rcases Data.List.Membership.mem_append.mp hInBC with hInB | hInC
                · exact hBDisjAC a hInB (Data.List.Membership.mem_append.mpr (.inl ha))
                · exact hADisjC a ha hInC)
            exact hNodupSplit hRecNodup
          · rcases hRec.2.2 q with hInTail | hInNewSeen
            · exact Or.inl (Data.List.Membership.mem_append.mpr (.inr hInTail))
            · rcases Data.List.Membership.mem_append.mp hInNewSeen with hInOrb | hInSeen
              · rcases Data.List.Map.mem_map.mp hInOrb with ⟨q', hq'O, hq'V⟩
                have hEqQ : q' = q := Fin.ext hq'V
                subst hEqQ
                exact Or.inl (Data.List.Membership.mem_append.mpr (.inl hq'O))
              · exact Or.inr hInSeen

private theorem portCycles_full (D : LinkDiagram) :
    let cycles := buildPortCyclesAux D (2 * D.crossings) (Nat.le_refl _) []
    let flat := cycles.flatMap (fun cyc => cyc)
    (∀ cyc, cyc ∈ cycles → ∃ p : Fin (2 * D.crossings), cyc = (Orbit.ofPermutation D.glue p).nodes) ∧
    flat.Nodup ∧
    (∀ p : Fin (2 * D.crossings), p ∈ flat) := by
  have h := buildPortCyclesAux_inv D (2 * D.crossings) (Nat.le_refl _) [] List.Pairwise.nil
    (fun _ hm => by cases hm) (fun _ hm => by cases hm) (fun _ hLt => False.elim (by omega0))
  dsimp only at h
  refine ⟨h.1, ?_, fun p => ?_⟩
  · have hValNodup : ((buildPortCyclesAux D (2 * D.crossings) (Nat.le_refl _) []).flatMap
        (fun cyc => cyc) |>.map Fin.val).Nodup := by
      have hApp := h.2.1
      rw [Data.List.Append.append_nil] at hApp
      exact hApp
    have hOfMap : ∀ {xs : List (Fin (2 * D.crossings))}, (xs.map Fin.val).Nodup → xs.Nodup := by
      intro xs
      induction xs with
      | nil => intro _; exact List.Pairwise.nil
      | cons x xs ih =>
          intro hm
          cases hm with
          | cons hx hTail =>
              exact List.Pairwise.cons (fun y hy hEq =>
                hx y.val (Data.List.Map.mem_map.mpr ⟨y, hy, rfl⟩) (congrArg Fin.val hEq)) (ih hTail)
    exact hOfMap hValNodup
  · rcases h.2.2 p with hIn | hInNil
    · exact hIn
    · cases hInNil

private theorem foldl_add_shift_gc :
    ∀ (xs : List Nat) (acc : Nat), xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0
  | [], acc => (Nat.add_zero acc).symm
  | x :: rest, acc => by
      change rest.foldl (· + ·) (acc + x) = acc + rest.foldl (· + ·) (0 + x)
      rw [foldl_add_shift_gc rest (acc + x), foldl_add_shift_gc rest (0 + x), Nat.zero_add,
          Nat.add_assoc]

private theorem flatMap_length_eq_foldl_map_length {α : Type} :
    ∀ (xss : List (List α)),
      (xss.flatMap (fun xs => xs)).length = (xss.map List.length).foldl (· + ·) 0
  | [] => rfl
  | xs :: rest => by
      change (xs ++ rest.flatMap (fun ys => ys)).length =
        (rest.map List.length).foldl (· + ·) (0 + xs.length)
      rw [List.length_append, flatMap_length_eq_foldl_map_length rest,
          foldl_add_shift_gc (rest.map List.length) (0 + xs.length), Nat.zero_add]

private def findFinIdx {n : Nat} (p : Fin n) : (ys : List (Fin n)) → p ∈ ys → Fin ys.length
  | [], hm => False.elim (by cases hm)
  | y :: ys, hm =>
      if hEq : p = y then ⟨0, Nat.zero_lt_succ _⟩
      else
        let hIn : p ∈ ys := by
          cases hm with
          | head => exact False.elim (hEq rfl)
          | tail _ hT => exact hT
        let idx := findFinIdx p ys hIn
        ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩

private theorem findFinIdx_spec {n : Nat} (p : Fin n) :
    ∀ (ys : List (Fin n)) (hm : p ∈ ys),
      ys[(findFinIdx p ys hm).val]'(findFinIdx p ys hm).isLt = p
  | [], hm => by cases hm
  | y :: ys, hm => by
      dsimp only [findFinIdx]
      split
      · rename_i hEq; exact hEq.symm
      · exact findFinIdx_spec p ys _

private theorem nodup_complete_length {n : Nat} {xs : List (Fin n)}
    (hNodup : xs.Nodup) (hAll : ∀ p : Fin n, p ∈ xs) : xs.length = n := by
  have hLe : xs.length ≤ n := by
    let f : Fin xs.length → Fin n := fun i => xs[i.val]'i.isLt
    have hInj : Function.Injective f := by
      intro i j hij
      by_cases hEq : i.val = j.val
      · exact Fin.ext hEq
      · have hGetNe : ∀ {ys : List (Fin n)}, ys.Nodup →
            ∀ (a b : Nat) (ha : a < ys.length) (hb : b < ys.length), a ≠ b → ys[a]'ha ≠ ys[b]'hb := by
          intro ys
          induction ys with
          | nil => intro _ _ _ ha; exact False.elim (Nat.not_lt_zero _ ha)
          | cons y ys ih =>
              intro hN a b ha hb hne
              cases hN with
              | cons hy hTail =>
                  cases a with
                  | zero =>
                      cases b with
                      | zero => exact False.elim (hne rfl)
                      | succ b' =>
                          intro h
                          have hEq' : y = ys[b']'(Nat.lt_of_succ_lt_succ hb) := h
                          exact hy _ (List.getElem_mem _) hEq'
                  | succ a' =>
                      cases b with
                      | zero =>
                          intro h
                          have hEq' : y = ys[a']'(Nat.lt_of_succ_lt_succ ha) := h.symm
                          exact hy _ (List.getElem_mem _) hEq'
                      | succ b' =>
                          exact ih hTail a' b' (Nat.lt_of_succ_lt_succ ha)
                            (Nat.lt_of_succ_lt_succ hb) (fun h => hne (congrArg Nat.succ h))
        exact False.elim (hGetNe hNodup i.val j.val i.isLt j.isLt hEq hij)
    exact Cardinality.fin_card_le_of_injective_direct f hInj
  have hGe : n ≤ xs.length := by
    let g : Fin n → Fin xs.length := fun p => findFinIdx p xs (hAll p)
    have hInj : Function.Injective g := by
      intro p q hpq
      have h1 := findFinIdx_spec p xs (hAll p)
      have h2 := findFinIdx_spec q xs (hAll q)
      have hVal : (g p).val = (g q).val := congrArg Fin.val hpq
      have hGet : xs[(g p).val]'(g p).isLt = xs[(g q).val]'(g q).isLt := by
        congr 1
      exact h1.symm.trans (hGet.trans h2)
    exact Cardinality.fin_card_le_of_injective_direct g hInj
  exact Nat.le_antisymm hLe hGe

/-- The total number of entries across all cycles of `gaussCode D` equals `2 * D.crossings`. -/
theorem gaussCode_length (D : LinkDiagram) :
    ((gaussCode D).map List.length).foldl (· + ·) 0 = 2 * D.crossings := by
  let cycles := buildPortCyclesAux D (2 * D.crossings) (Nat.le_refl _) []
  have ⟨_, hNodup, hAll⟩ := portCycles_full D
  have hMapLen : ((gaussCode D).map List.length) = cycles.map List.length := by
    unfold gaussCode
    have hComp : ∀ (xss : List (List (Fin (2 * D.crossings)))),
        (xss.map (fun cyc => cyc.map (portToGaussEntry D))).map List.length =
          xss.map List.length := by
      intro xss
      induction xss with
      | nil => rfl
      | cons xs rest ih =>
          change (xs.map (portToGaussEntry D)).length :: _ = xs.length :: rest.map List.length
          rw [Data.List.Map.length_map, ih]
    exact hComp cycles
  rw [hMapLen, ← flatMap_length_eq_foldl_map_length cycles]
  exact nodup_complete_length hNodup hAll

/-! ## Exact characterization of `isAlternating` and mirror invariance -/

private def headFollows (D : LinkDiagram) (prev : Fin (2 * D.crossings)) :
    List (Fin (2 * D.crossings)) → Prop
  | [] => True
  | x :: _ => x = D.glue.forward prev

private theorem alternatingPairsAux_iff (D : LinkDiagram) :
    ∀ (prev : Fin (2 * D.crossings)) (xs : List (Fin (2 * D.crossings))),
      headFollows D prev xs →
      (∀ (a b : Fin (2 * D.crossings)) (pre suf : List (Fin (2 * D.crossings))),
        xs = pre ++ a :: b :: suf → b = D.glue.forward a) →
      (alternatingPairsAux (portToGaussEntry D prev).isOver (xs.map (portToGaussEntry D)) = true ↔
        (match xs with
        | [] => True
        | _ :: _ =>
            ((portToGaussEntry D (D.glue.forward prev)).isOver !=
              (portToGaussEntry D prev).isOver) = true) ∧
        ∀ (a b : Fin (2 * D.crossings)) (pre suf : List (Fin (2 * D.crossings))),
          xs = pre ++ a :: b :: suf →
          ((portToGaussEntry D b).isOver != (portToGaussEntry D a).isOver) = true)
  | _, [], _, _ =>
      ⟨fun _ => ⟨trivial, fun _ _ pre _ hEq => by cases pre <;> cases hEq⟩, fun _ => rfl⟩
  | prev, x :: rest, hHead, hAdj => by
      change (((portToGaussEntry D x).isOver != (portToGaussEntry D prev).isOver) &&
          alternatingPairsAux (portToGaussEntry D x).isOver (rest.map (portToGaussEntry D))) = true ↔ _
      have hRestHead : headFollows D x rest := by
        cases rest with
        | nil => trivial
        | cons y ys => exact hAdj x y [] ys rfl
      have hRestAdj : ∀ a b pre suf, rest = pre ++ a :: b :: suf → b = D.glue.forward a :=
        fun a b pre suf hEq => hAdj a b (x :: pre) suf (congrArg (x :: ·) hEq)
      have ih := alternatingPairsAux_iff D x rest hRestHead hRestAdj
      have hXEq : x = D.glue.forward prev := hHead
      constructor
      · intro hAnd
        cases hB1 : ((portToGaussEntry D x).isOver != (portToGaussEntry D prev).isOver) with
        | false => rw [hB1] at hAnd; cases hAnd
        | true =>
            rw [hB1] at hAnd
            have hTail := ih.mp hAnd
            refine ⟨by rw [← hXEq]; exact hB1, fun a b pre suf hEq => ?_⟩
            cases pre with
            | nil =>
                cases hEq
                have hB2 := hTail.1
                have hBEq : b = D.glue.forward x := hRestHead
                rw [hBEq]; exact hB2
            | cons p' ps' =>
                cases hEq
                exact hTail.2 a b ps' suf rfl
      · intro ⟨hFirst, hAll⟩
        rw [← hXEq] at hFirst
        rw [hFirst]
        apply ih.mpr
        refine ⟨?_, fun a b pre suf hEq => hAll a b (x :: pre) suf (congrArg (x :: ·) hEq)⟩
        cases rest with
        | nil => trivial
        | cons y ys =>
            have hYEq : y = D.glue.forward x := hRestHead
            rw [← hYEq]
            exact hAll x y [] ys rfl

private theorem list_getLast?_map_ofFn {α : Type} :
    ∀ (m : Nat) (f : Fin (m + 1) → α),
      (List.ofFn f).getLast? = some (f ⟨m, Nat.lt_succ_self m⟩)
  | 0, f => by
      rw [Data.List.OfFn.Basic.ofFn_succ]
      rfl
  | m + 1, f => by
      rw [Data.List.OfFn.Basic.ofFn_succ]
      have hNonEmpty : List.ofFn (fun i : Fin (m + 1) => f i.succ) ≠ [] := by
        rw [Data.List.OfFn.Basic.ofFn_succ]; intro h; cases h
      have hLastCons : ∀ {a : α} {xs : List α}, xs ≠ [] → (a :: xs).getLast? = xs.getLast? := by
        intro a xs hne
        cases xs with
        | nil => exact False.elim (hne rfl)
        | cons _ _ => rfl
      rw [hLastCons hNonEmpty, list_getLast?_map_ofFn m (fun i => f i.succ)]
      rfl

private theorem isAlternatingCycle_orbit_iff (D : LinkDiagram)
    (start : Fin (2 * D.crossings)) (orb : Orbit D.glue start) :
    isAlternatingCycle (orb.nodes.map (portToGaussEntry D)) = true ↔
      ∀ q : Fin (2 * D.crossings), q ∈ orb.nodes →
        ((portToGaussEntry D (D.glue.forward q)).isOver !=
          (portToGaussEntry D q).isOver) = true := by
  cases hLen : orb.length with
  | zero => exact False.elim (by have := orb.positive; omega0)
  | succ m =>
      have hNodes : orb.nodes = List.ofFn (fun i : Fin (m + 1) => iterateForward D.glue i.val start) := by
        rw [orb.nodes_eq, hLen]
      have hCons : orb.nodes = start ::
          List.ofFn (fun i : Fin m => iterateForward D.glue (i.val + 1) start) := by
        rw [hNodes, Data.List.OfFn.Basic.ofFn_succ]; rfl
      let tail := List.ofFn (fun i : Fin m => iterateForward D.glue (i.val + 1) start)
      have hLast : (orb.nodes.map (portToGaussEntry D)).getLast? =
          some (portToGaussEntry D (iterateForward D.glue m start)) := by
        rw [hNodes]
        have hMapOfFn : ∀ {k : Nat} (f : Fin k → Fin (2 * D.crossings)),
            (List.ofFn f).map (portToGaussEntry D) = List.ofFn (fun i => portToGaussEntry D (f i)) := by
          intro k
          induction k with
          | zero => intro _; rw [List.ofFn_zero, List.ofFn_zero]; rfl
          | succ k ih =>
              intro f
              rw [Data.List.OfFn.Basic.ofFn_succ, Data.List.OfFn.Basic.ofFn_succ]
              exact congrArg (portToGaussEntry D (f 0) :: ·) (ih (fun i => f i.succ))
        rw [hMapOfFn, list_getLast?_map_ofFn m (fun i => portToGaussEntry D (iterateForward D.glue i.val start))]
      have hLastNext : D.glue.forward (iterateForward D.glue m start) = start := by
        rw [← iterateForward_succ, ← hLen, orb.returned]
      have hHeadAdj : match tail with | [] => True | y :: _ => y = D.glue.forward start := by
        cases m with
        | zero => dsimp only [tail]; rw [List.ofFn_zero]; trivial
        | succ m' =>
            dsimp only [tail]
            rw [Data.List.OfFn.Basic.ofFn_succ]
            rfl
      have hTailAdj : ∀ a b pre suf, tail = pre ++ a :: b :: suf → b = D.glue.forward a := by
        intro a b pre suf hEq
        have hLenEq := congrArg List.length hEq
        rw [Data.List.OfFn.Basic.length_ofFn, Data.List.Append.length_append] at hLenEq
        have haLt : pre.length < m := by dsimp [List.length] at hLenEq; omega0
        have hbLt : pre.length + 1 < m := by dsimp [List.length] at hLenEq; omega0
        have hGetA : tail[pre.length]'(by rw [Data.List.OfFn.Basic.length_ofFn]; exact haLt) = a := by
          have hG := getElem_eq_of_eq hEq (i := pre.length)
            (by rw [Data.List.OfFn.Basic.length_ofFn]; exact haLt)
          have hApp : ∀ {α : Type} (xs : List α) (y : α) (ys : List α) (h : xs.length < (xs ++ y :: ys).length),
              (xs ++ y :: ys)[xs.length]'h = y := by
            intro α xs y ys
            induction xs with
            | nil => intro _; rfl
            | cons _ rest ih => intro h; exact ih (Nat.lt_of_succ_lt_succ h)
          exact hG.trans (hApp pre a (b :: suf) _)
        have hGetB : tail[pre.length + 1]'(by rw [Data.List.OfFn.Basic.length_ofFn]; exact hbLt) = b := by
          have hG := getElem_eq_of_eq hEq (i := pre.length + 1)
            (by rw [Data.List.OfFn.Basic.length_ofFn]; exact hbLt)
          have hApp : ∀ {α : Type} (xs : List α) (y z : α) (ys : List α)
              (h : xs.length + 1 < (xs ++ y :: z :: ys).length),
              (xs ++ y :: z :: ys)[xs.length + 1]'h = z := by
            intro α xs y z ys
            induction xs with
            | nil => intro _; rfl
            | cons _ rest ih => intro h; exact ih (Nat.lt_of_succ_lt_succ h)
          exact hG.trans (hApp pre a b suf _)
        have hOfFnA := Data.List.OfFn.Basic.getElem_ofFn
          (fun i : Fin m => iterateForward D.glue (i.val + 1) start) ⟨pre.length, haLt⟩
          (by rw [Data.List.OfFn.Basic.length_ofFn]; exact haLt)
        have hOfFnB := Data.List.OfFn.Basic.getElem_ofFn
          (fun i : Fin m => iterateForward D.glue (i.val + 1) start) ⟨pre.length + 1, hbLt⟩
          (by rw [Data.List.OfFn.Basic.length_ofFn]; exact hbLt)
        rw [← hGetA, hOfFnA, ← hGetB, hOfFnB]
        exact iterateForward_succ D.glue (pre.length + 1) start
      have hPairIff := alternatingPairsAux_iff D start tail hHeadAdj hTailAdj
      have hWrap : isAlternatingCycle (orb.nodes.map (portToGaussEntry D)) =
          (((portToGaussEntry D start).isOver !=
              (portToGaussEntry D (iterateForward D.glue m start)).isOver) &&
            alternatingPairsAux (portToGaussEntry D start).isOver
              (tail.map (portToGaussEntry D))) := by
        have hMapCons : orb.nodes.map (portToGaussEntry D) =
            portToGaussEntry D start :: tail.map (portToGaussEntry D) := by
          rw [hCons]; rfl
        rw [hMapCons]
        change (match (portToGaussEntry D start :: tail.map (portToGaussEntry D)).getLast? with
          | none => true
          | some lastE =>
              ((portToGaussEntry D start).isOver != lastE.isOver) &&
                alternatingPairsAux (portToGaussEntry D start).isOver
                  (tail.map (portToGaussEntry D))) = _
        rw [← hMapCons, hLast]
      rw [hWrap]
      constructor
      · intro hAnd q hq
        cases hW : ((portToGaussEntry D start).isOver !=
            (portToGaussEntry D (iterateForward D.glue m start)).isOver) with
        | false => rw [hW] at hAnd; cases hAnd
        | true =>
            rw [hW] at hAnd
            have hTail := hPairIff.mp hAnd
            rcases (orb.mem_nodes q).mp hq with ⟨idx, hIdx⟩
            rw [orb.node_eq] at hIdx
            rw [← hIdx]
            cases hI : idx.val with
            | zero =>
                cases m with
                | zero =>
                    rw [hLastNext]; exact hW
                | succ m' =>
                    have hF := hTail.1
                    dsimp only [tail] at hF
                    rw [Data.List.OfFn.Basic.ofFn_succ] at hF
                    exact hF
            | succ k =>
                have hkLe : k + 1 < m + 1 := by
                  have hLt := idx.isLt
                  omega0
                by_cases hk : k = m
                · exact False.elim (by omega0)
                · by_cases hkLast : k + 1 = m
                  · have hStepM : D.glue.forward (iterateForward D.glue (k + 1) start) = start := by
                      rw [hkLast]; exact hLastNext
                    rw [hStepM, hkLast]; exact hW
                  · have hkLt : k + 1 < m := by omega0
                    have hSplit : ∃ pre suf, tail = pre ++
                        iterateForward D.glue (k + 1) start ::
                        iterateForward D.glue (k + 2) start :: suf := by
                      have hTakeDrop : ∀ {α : Type} (xs : List α) (j : Nat) (hj : j + 1 < xs.length),
                          ∃ pre suf, xs = pre ++
                            (xs[j]'(by omega0)) :: (xs[j + 1]'hj) :: suf := by
                        intro α xs
                        induction xs with
                        | nil => intro _ hj; exact False.elim (Nat.not_lt_zero _ hj)
                        | cons x xs ih =>
                            intro j hj
                            cases j with
                            | zero =>
                                cases xs with
                                | nil => exact False.elim (by dsimp [List.length] at hj; omega0)
                                | cons y ys => exact ⟨[], ys, rfl⟩
                            | succ j' =>
                                rcases ih j' (Nat.lt_of_succ_lt_succ hj) with ⟨pre, suf, hEq⟩
                                exact ⟨x :: pre, suf, congrArg (x :: ·) hEq⟩
                      rcases hTakeDrop tail k (by rw [Data.List.OfFn.Basic.length_ofFn]; exact hkLt) with
                        ⟨pre, suf, hEq⟩
                      have hG1 := Data.List.OfFn.Basic.getElem_ofFn
                        (fun i : Fin m => iterateForward D.glue (i.val + 1) start)
                        ⟨k, by omega0⟩ (by rw [Data.List.OfFn.Basic.length_ofFn]; omega0)
                      have hG2 := Data.List.OfFn.Basic.getElem_ofFn
                        (fun i : Fin m => iterateForward D.glue (i.val + 1) start)
                        ⟨k + 1, hkLt⟩ (by rw [Data.List.OfFn.Basic.length_ofFn]; exact hkLt)
                      rw [hG1, hG2] at hEq
                      exact ⟨pre, suf, hEq⟩
                    rcases hSplit with ⟨pre, suf, hEq⟩
                    have hStep := hTail.2 _ _ pre suf hEq
                    rw [iterateForward_succ] at hStep
                    exact hStep
      · intro hAll
        have hLastMem : iterateForward D.glue m start ∈ orb.nodes :=
          (orb.mem_nodes _).mpr ⟨⟨m, by rw [hLen]; exact Nat.lt_succ_self m⟩,
            orb.node_eq ⟨m, by rw [hLen]; exact Nat.lt_succ_self m⟩⟩
        have hW := hAll (iterateForward D.glue m start) hLastMem
        rw [hLastNext] at hW
        rw [hW]
        apply hPairIff.mpr
        refine ⟨?_, fun a b pre suf hEq => ?_⟩
        · cases m with
          | zero => dsimp only [tail]; rw [List.ofFn_zero]; trivial
          | succ m' =>
              dsimp only [tail]
              rw [Data.List.OfFn.Basic.ofFn_succ]
              exact hAll start orb.start_mem
        · have hB := hTailAdj a b pre suf hEq
          have haMemTail : a ∈ tail := by
            rw [hEq]
            exact Data.List.Membership.mem_append.mpr (.inr List.mem_cons_self)
          have haMemOrb : a ∈ orb.nodes := by
            rw [hCons]; exact List.mem_cons_of_mem start haMemTail
          rw [hB]
          exact hAll a haMemOrb

private theorem list_all_iff {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.all p = true ↔ ∀ x, x ∈ xs → p x = true
  | [] => ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | x :: rest => by
      change (p x && rest.all p) = true ↔ ∀ y, y ∈ x :: rest → p y = true
      constructor
      · intro h y hy
        cases hpx : p x with
        | false => rw [hpx] at h; cases h
        | true =>
            rw [hpx] at h
            cases hy with
            | head => exact hpx
            | tail _ hIn => exact (list_all_iff p rest).mp h y hIn
      · intro h
        rw [h x List.mem_cons_self]
        exact (list_all_iff p rest).mpr (fun y hy => h y (List.mem_cons_of_mem x hy))

/-- **Exact local characterization of alternating diagrams**: `isAlternating D = true` iff every
directed edge of `D` transitions between an over-port and an under-port. -/
theorem isAlternating_eq_true_iff (D : LinkDiagram) :
    isAlternating D = true ↔
      ∀ p : Fin (2 * D.crossings),
        ((portToGaussEntry D (D.glue.forward p)).isOver !=
          (portToGaussEntry D p).isOver) = true := by
  unfold isAlternating gaussCode
  let cycles := buildPortCyclesAux D (2 * D.crossings) (Nat.le_refl _) []
  have ⟨hOrbs, _, hAll⟩ := portCycles_full D
  refine Iff.trans (list_all_iff isAlternatingCycle (cycles.map (fun cyc => cyc.map (portToGaussEntry D)))) ?_
  constructor
  · intro hCyc p
    have hInFlat := hAll p
    have hMemFlat : ∀ {xss : List (List (Fin (2 * D.crossings)))},
        p ∈ xss.flatMap (fun cyc => cyc) → ∃ cyc, cyc ∈ xss ∧ p ∈ cyc := by
      intro xss
      induction xss with
      | nil => intro hm; cases hm
      | cons xs rest ih =>
          intro hm
          rcases Data.List.Membership.mem_append.mp hm with hInXs | hInRest
          · exact ⟨xs, List.mem_cons_self, hInXs⟩
          · rcases ih hInRest with ⟨cyc, hC, hP⟩
            exact ⟨cyc, List.mem_cons_of_mem xs hC, hP⟩
    rcases hMemFlat hInFlat with ⟨cyc, hCycIn, hpInCyc⟩
    rcases hOrbs cyc hCycIn with ⟨start, hCycEq⟩
    have hAlt := hCyc (cyc.map (portToGaussEntry D))
      (Data.List.Map.mem_map.mpr ⟨cyc, hCycIn, rfl⟩)
    rw [hCycEq] at hAlt hpInCyc
    exact (isAlternatingCycle_orbit_iff D start (Orbit.ofPermutation D.glue start)).mp hAlt p hpInCyc
  · intro hAllPorts gc hGc
    rcases Data.List.Map.mem_map.mp hGc with ⟨cyc, hCycIn, hEqGc⟩
    subst hEqGc
    rcases hOrbs cyc hCycIn with ⟨start, hCycEq⟩
    rw [hCycEq]
    exact (isAlternatingCycle_orbit_iff D start (Orbit.ofPermutation D.glue start)).mpr
      (fun q _ => hAllPorts q)

private theorem portToGaussEntry_isOver_swap (D : LinkDiagram) (p : Fin (2 * D.crossings)) :
    (portToGaussEntry D ((swapOverUnder D.crossings).forward p)).isOver =
      !(portToGaussEntry D p).isOver := by
  by_cases hEven : p.val % 2 = 0
  · have hF : ((swapOverUnder D.crossings).forward p).val = p.val + 1 := by
      unfold swapOverUnder; dsimp only; rw [dite_eq_left hEven]
    have hOdd : ((swapOverUnder D.crossings).forward p).val % 2 ≠ 0 := by rw [hF]; omega0
    change decide (((swapOverUnder D.crossings).forward p).val % 2 = 0) = !decide (p.val % 2 = 0)
    rw [decide_eq_false hOdd, decide_eq_true hEven]; rfl
  · have hF : ((swapOverUnder D.crossings).forward p).val = p.val - 1 := by
      unfold swapOverUnder; dsimp only; rw [dite_eq_right hEven]
    have hEv : ((swapOverUnder D.crossings).forward p).val % 2 = 0 := by rw [hF]; omega0
    change decide (((swapOverUnder D.crossings).forward p).val % 2 = 0) = !decide (p.val % 2 = 0)
    rw [decide_eq_true hEv, decide_eq_false hEven]; rfl

/-- Mirror reflection preserves alternatingness of every planar link diagram. -/
theorem isAlternating_mirror (D : LinkDiagram) :
    isAlternating D.mirror = isAlternating D := by
  have hIff : isAlternating D.mirror = true ↔ isAlternating D = true := by
    refine Iff.trans (isAlternating_eq_true_iff D.mirror)
      (Iff.trans ?_ (isAlternating_eq_true_iff D).symm)
    have hXorNeg : ∀ a b : Bool, ((!a) != (!b)) = (a != b) := by
      intro a b; cases a <;> cases b <;> rfl
    have hIsOverSame : ∀ q : Fin (2 * D.crossings),
        (portToGaussEntry D.mirror q).isOver = (portToGaussEntry D q).isOver := fun _ => rfl
    constructor
    · intro hM p
      have hStep := hM ((swapOverUnder D.crossings).forward p)
      change ((portToGaussEntry D.mirror ((swapOverUnder D.crossings).forward
          (D.glue.forward ((swapOverUnder D.crossings).forward
            ((swapOverUnder D.crossings).forward p))))).isOver !=
        (portToGaussEntry D.mirror ((swapOverUnder D.crossings).forward p)).isOver) = true at hStep
      have hInv := (swapOverUnder D.crossings).backward_forward p
      change (swapOverUnder D.crossings).forward ((swapOverUnder D.crossings).forward p) = p at hInv
      rw [hInv, hIsOverSame, hIsOverSame, portToGaussEntry_isOver_swap,
          portToGaussEntry_isOver_swap, hXorNeg] at hStep
      exact hStep
    · intro hD p
      let q : Fin (2 * D.crossings) := p
      change ((portToGaussEntry D.mirror ((swapOverUnder D.crossings).forward
          (D.glue.forward ((swapOverUnder D.crossings).forward q)))).isOver !=
        (portToGaussEntry D.mirror q).isOver) = true
      rw [hIsOverSame, hIsOverSame, portToGaussEntry_isOver_swap]
      have hSelf : (portToGaussEntry D q).isOver =
          !(portToGaussEntry D ((swapOverUnder D.crossings).forward q)).isOver := by
        rw [portToGaussEntry_isOver_swap]
        cases (portToGaussEntry D q).isOver <;> rfl
      rw [hSelf, hXorNeg]
      exact hD ((swapOverUnder D.crossings).forward q)
  cases hL : isAlternating D.mirror with
  | true => exact (hIff.mp hL).symm
  | false =>
      cases hR : isAlternating D with
      | false => rfl
      | true => have hT := hIff.mpr hR; rw [hL] at hT; cases hT

/-! ## General round-trip theorem for `ofGaussCode` -/

private theorem cyclePortEdgesAux_eq_map (D : LinkDiagram) (first : Fin (2 * D.crossings)) :
    ∀ (xs : List (Fin (2 * D.crossings))),
      (∀ (a b : Fin (2 * D.crossings)) (pre suf : List (Fin (2 * D.crossings))),
        xs = pre ++ a :: b :: suf → b = D.glue.forward a) →
      (match xs.getLast? with | none => True | some last => first = D.glue.forward last) →
      cyclePortEdgesAux first.val (xs.map (portToGaussEntry D)) =
        xs.map (fun q => (q.val, (D.glue.forward q).val))
  | [], _, _ => rfl
  | [x], _, hLast => by
      change [(gaussEntryToPort (portToGaussEntry D x), first.val)] = [(x.val, (D.glue.forward x).val)]
      have hF : first = D.glue.forward x := hLast
      rw [gaussEntryToPort_portToGaussEntry, hF]
  | x :: y :: rest, hAdj, hLast => by
      change (gaussEntryToPort (portToGaussEntry D x), gaussEntryToPort (portToGaussEntry D y)) ::
          cyclePortEdgesAux first.val ((y :: rest).map (portToGaussEntry D)) =
        (x.val, (D.glue.forward x).val) ::
          (y :: rest).map (fun q => (q.val, (D.glue.forward q).val))
      have hY : y = D.glue.forward x := hAdj x y [] rest rfl
      have hHead : (gaussEntryToPort (portToGaussEntry D x), gaussEntryToPort (portToGaussEntry D y)) =
          (x.val, (D.glue.forward x).val) := by
        rw [gaussEntryToPort_portToGaussEntry, gaussEntryToPort_portToGaussEntry, hY]
      rw [hHead]
      apply congrArg ((x.val, (D.glue.forward x).val) :: ·)
      exact cyclePortEdgesAux_eq_map D first (y :: rest)
        (fun a b pre suf hEq => hAdj a b (x :: pre) suf (congrArg (x :: ·) hEq)) hLast

private theorem gaussPortEdges_gaussCode (D : LinkDiagram) :
    gaussPortEdges (gaussCode D) =
      ((buildPortCyclesAux D (2 * D.crossings) (Nat.le_refl _) []).flatMap (fun cyc => cyc)).map
        (fun q => (q.val, (D.glue.forward q).val)) := by
  let cycles := buildPortCyclesAux D (2 * D.crossings) (Nat.le_refl _) []
  have ⟨hOrbs, _, _⟩ := portCycles_full D
  have hStep : ∀ (cs : List (List (Fin (2 * D.crossings)))),
      (∀ cyc, cyc ∈ cs → ∃ p : Fin (2 * D.crossings), cyc = (Orbit.ofPermutation D.glue p).nodes) →
      gaussPortEdges (cs.map (fun cyc => cyc.map (portToGaussEntry D))) =
        (cs.flatMap (fun cyc => cyc)).map (fun q => (q.val, (D.glue.forward q).val)) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons cyc rest ih =>
        intro hAllC
        rcases hAllC cyc List.mem_cons_self with ⟨start, hCycEq⟩
        let orb := Orbit.ofPermutation D.glue start
        cases hLen : orb.length with
        | zero => exact False.elim (by have := orb.positive; omega0)
        | succ m =>
            have hNodes : orb.nodes = List.ofFn (fun i : Fin (m + 1) => iterateForward D.glue i.val start) := by
              rw [orb.nodes_eq, hLen]
            have hCons : cyc = start ::
                List.ofFn (fun i : Fin m => iterateForward D.glue (i.val + 1) start) := by
              rw [hCycEq, hNodes, Data.List.OfFn.Basic.ofFn_succ]; rfl
            have hAdj : ∀ a b pre suf, cyc = pre ++ a :: b :: suf → b = D.glue.forward a := by
              intro a b pre suf hEq
              rw [hCycEq, hNodes] at hEq
              have hLenEq := congrArg List.length hEq
              rw [Data.List.OfFn.Basic.length_ofFn, Data.List.Append.length_append] at hLenEq
              have haLt : pre.length < m + 1 := by dsimp [List.length] at hLenEq; omega0
              have hbLt : pre.length + 1 < m + 1 := by dsimp [List.length] at hLenEq; omega0
              have hGetA : (List.ofFn (fun i : Fin (m + 1) => iterateForward D.glue i.val start))[pre.length]'
                  (by rw [Data.List.OfFn.Basic.length_ofFn]; exact haLt) = a := by
                have hG := getElem_eq_of_eq hEq (i := pre.length)
                  (by rw [Data.List.OfFn.Basic.length_ofFn]; exact haLt)
                have hApp : ∀ {α : Type} (xs : List α) (y : α) (ys : List α)
                    (h : xs.length < (xs ++ y :: ys).length), (xs ++ y :: ys)[xs.length]'h = y := by
                  intro α xs y ys
                  induction xs with
                  | nil => intro _; rfl
                  | cons _ r ih' => intro h; exact ih' (Nat.lt_of_succ_lt_succ h)
                exact hG.trans (hApp pre a (b :: suf) _)
              have hGetB : (List.ofFn (fun i : Fin (m + 1) => iterateForward D.glue i.val start))[pre.length + 1]'
                  (by rw [Data.List.OfFn.Basic.length_ofFn]; exact hbLt) = b := by
                have hG := getElem_eq_of_eq hEq (i := pre.length + 1)
                  (by rw [Data.List.OfFn.Basic.length_ofFn]; exact hbLt)
                have hApp : ∀ {α : Type} (xs : List α) (y z : α) (ys : List α)
                    (h : xs.length + 1 < (xs ++ y :: z :: ys).length),
                    (xs ++ y :: z :: ys)[xs.length + 1]'h = z := by
                  intro α xs y z ys
                  induction xs with
                  | nil => intro _; rfl
                  | cons _ r ih' => intro h; exact ih' (Nat.lt_of_succ_lt_succ h)
                exact hG.trans (hApp pre a b suf _)
              have hOfA := Data.List.OfFn.Basic.getElem_ofFn
                (fun i : Fin (m + 1) => iterateForward D.glue i.val start) ⟨pre.length, haLt⟩
                (by rw [Data.List.OfFn.Basic.length_ofFn]; exact haLt)
              have hOfB := Data.List.OfFn.Basic.getElem_ofFn
                (fun i : Fin (m + 1) => iterateForward D.glue i.val start) ⟨pre.length + 1, hbLt⟩
                (by rw [Data.List.OfFn.Basic.length_ofFn]; exact hbLt)
              rw [← hGetA, hOfA, ← hGetB, hOfB]
              exact iterateForward_succ D.glue pre.length start
            have hLast : match cyc.getLast? with | none => True | some last => start = D.glue.forward last := by
              rw [hCycEq, hNodes, list_getLast?_map_ofFn m (fun i => iterateForward D.glue i.val start)]
              change start = D.glue.forward (iterateForward D.glue m start)
              rw [← iterateForward_succ, ← hLen, orb.returned]
            have hHead : cyclePortEdgesAux (gaussEntryToPort (portToGaussEntry D start))
                (cyc.map (portToGaussEntry D)) =
                cyc.map (fun q => (q.val, (D.glue.forward q).val)) := by
              rw [gaussEntryToPort_portToGaussEntry]
              exact cyclePortEdgesAux_eq_map D start cyc hAdj hLast
            unfold gaussPortEdges
            change (match cyc.map (portToGaussEntry D) with
                | [] => []
                | e :: _ => cyclePortEdgesAux (gaussEntryToPort e) (cyc.map (portToGaussEntry D))) ++
                gaussPortEdges (rest.map (fun c => c.map (portToGaussEntry D))) =
              ((cyc ++ rest.flatMap (fun c => c)).map (fun q => (q.val, (D.glue.forward q).val)))
            rw [Data.List.Map.map_append, ih (fun c hc => hAllC c (List.mem_cons_of_mem cyc hc))]
            have hFirst : (match cyc.map (portToGaussEntry D) with
                | [] => []
                | e :: _ => cyclePortEdgesAux (gaussEntryToPort e) (cyc.map (portToGaussEntry D))) =
                cyclePortEdgesAux (gaussEntryToPort (portToGaussEntry D start))
                  (cyc.map (portToGaussEntry D)) := by
              rw [hCons]; rfl
            rw [hFirst, hHead]
  exact hStep cycles hOrbs

private theorem lookupFwd_map_glue (D : LinkDiagram) (p : Fin (2 * D.crossings)) :
    ∀ (xs : List (Fin (2 * D.crossings))), p ∈ xs →
      lookupFwd p.val (xs.map (fun q => (q.val, (D.glue.forward q).val))) = (D.glue.forward p).val
  | [], hm => by cases hm
  | x :: rest, hm => by
      change (if x.val = p.val then (D.glue.forward x).val else
          lookupFwd p.val (rest.map (fun q => (q.val, (D.glue.forward q).val)))) = (D.glue.forward p).val
      by_cases hEq : x.val = p.val
      · rw [ite_eq_left hEq]
        exact congrArg (fun q => (D.glue.forward q).val) (Fin.ext hEq)
      · rw [ite_eq_right hEq]
        cases hm with
        | head => exact False.elim (hEq rfl)
        | tail _ hIn => exact lookupFwd_map_glue D p rest hIn

private theorem lookupBwd_map_glue (D : LinkDiagram) (p : Fin (2 * D.crossings)) :
    ∀ (xs : List (Fin (2 * D.crossings))), D.glue.backward p ∈ xs →
      lookupBwd p.val (xs.map (fun q => (q.val, (D.glue.forward q).val))) = (D.glue.backward p).val
  | [], hm => by cases hm
  | x :: rest, hm => by
      change (if (D.glue.forward x).val = p.val then x.val else
          lookupBwd p.val (rest.map (fun q => (q.val, (D.glue.forward q).val)))) = (D.glue.backward p).val
      by_cases hEq : (D.glue.forward x).val = p.val
      · rw [ite_eq_left hEq]
        have hF : D.glue.forward x = p := Fin.ext hEq
        have hB := congrArg D.glue.backward hF
        rw [D.glue.backward_forward] at hB
        exact congrArg Fin.val hB
      · rw [ite_eq_right hEq]
        cases hm with
        | head =>
            have hF : (D.glue.forward (D.glue.backward p)).val = p.val :=
              congrArg Fin.val (D.glue.forward_backward p)
            exact False.elim (hEq hF)
        | tail _ hIn => exact lookupBwd_map_glue D p rest hIn

private theorem lookupSign_map_port (D : LinkDiagram) (c : Fin D.crossings) :
    ∀ (xs : List (Fin (2 * D.crossings))), overPort c ∈ xs →
      lookupSign c.val (xs.map (portToGaussEntry D)) = D.signs c
  | [], hm => by cases hm
  | x :: rest, hm => by
      change (if x.val / 2 = c.val then D.signs ⟨x.val / 2, by have := x.isLt; omega0⟩ else
          lookupSign c.val (rest.map (portToGaussEntry D))) = D.signs c
      by_cases hEq : x.val / 2 = c.val
      · rw [ite_eq_left hEq]
        exact congrArg D.signs (Fin.ext hEq)
      · rw [ite_eq_right hEq]
        cases hm with
        | head =>
            have hDiv : (overPort c).val / 2 = c.val := by
              change (2 * c.val) / 2 = c.val
              have hDM := Data.Nat.Division.mod_add_div (2 * c.val) 2
              omega0
            exact False.elim (hEq hDiv)
        | tail _ hIn => exact lookupSign_map_port D c rest hIn

/-- **General Gauss-code round-trip theorem**: for every oriented planar link diagram `D`,
`ofGaussCode D.crossings D.trivialCircles (gaussCode D)` succeeds and reconstructs a diagram `D'`
with the exact same crossings, trivial circles, signs, and port gluing (`Nonempty (LinkDiagram.Iso D' D)`). -/
theorem ofGaussCode_gaussCode (D : LinkDiagram) :
    ∃ D' : LinkDiagram,
      ofGaussCode D.crossings D.trivialCircles (gaussCode D) = some D' ∧
      Nonempty (LinkDiagram.Iso D' D) := by
  let cycles := buildPortCyclesAux D (2 * D.crossings) (Nat.le_refl _) []
  let flatPorts := cycles.flatMap (fun cyc => cyc)
  have ⟨_, _, hAll⟩ := portCycles_full D
  have hEdges : gaussPortEdges (gaussCode D) =
      flatPorts.map (fun q => (q.val, (D.glue.forward q).val)) := gaussPortEdges_gaussCode D
  have hFlat : (gaussCode D).flatMap (fun cyc => cyc) = flatPorts.map (portToGaussEntry D) := by
    unfold gaussCode
    have hFM : ∀ (cs : List (List (Fin (2 * D.crossings)))),
        (cs.map (fun cyc => cyc.map (portToGaussEntry D))).flatMap (fun cyc => cyc) =
          (cs.flatMap (fun cyc => cyc)).map (portToGaussEntry D) := by
      intro cs
      induction cs with
      | nil => rfl
      | cons c rest ih =>
          change c.map (portToGaussEntry D) ++
              (rest.map (fun cyc => cyc.map (portToGaussEntry D))).flatMap (fun cyc => cyc) =
            (c ++ rest.flatMap (fun x => x)).map (portToGaussEntry D)
          rw [Data.List.Map.map_append, ih]
    exact hFM cycles
  have hSigns : ∀ c : Fin D.crossings,
      lookupSign c.val ((gaussCode D).flatMap (fun cyc => cyc)) = D.signs c := fun c => by
    rw [hFlat]
    exact lookupSign_map_port D c flatPorts (hAll (overPort c))
  unfold ofGaussCode buildBijectionFromEdges
  dsimp only
  by_cases hZero : 2 * D.crossings = 0
  · rw [dite_eq_left hZero]
    refine ⟨⟨D.crossings, D.trivialCircles, fun idx => lookupSign idx.val ((gaussCode D).flatMap id),
        Bijection.identity (2 * D.crossings)⟩, rfl, Nonempty.intro ?_⟩
    exact
      { crossingPerm := Bijection.identity D.crossings
        trivialCirclesEq := rfl
        signsEq := fun c => (hSigns c).symm
        glueComm := fun p => False.elim (by have hp : p.val < 2 * D.crossings := p.isLt; omega0) }
  · rw [dite_eq_right hZero]
    have hPos : 0 < 2 * D.crossings := by omega0
    let edges := gaussPortEdges (gaussCode D)
    let fwd : Fin (2 * D.crossings) → Fin (2 * D.crossings) := fun i =>
      let v := lookupFwd i.val edges
      if hv : v < 2 * D.crossings then ⟨v, hv⟩ else ⟨0, hPos⟩
    let bwd : Fin (2 * D.crossings) → Fin (2 * D.crossings) := fun i =>
      let u := lookupBwd i.val edges
      if hu : u < 2 * D.crossings then ⟨u, hu⟩ else ⟨0, hPos⟩
    have hFwdEq : ∀ i : Fin (2 * D.crossings), fwd i = D.glue.forward i := fun i => by
      dsimp only [fwd, edges]
      rw [hEdges, lookupFwd_map_glue D i flatPorts (hAll i), dite_eq_left (D.glue.forward i).isLt]
    have hBwdEq : ∀ i : Fin (2 * D.crossings), bwd i = D.glue.backward i := fun i => by
      dsimp only [bwd, edges]
      rw [hEdges, lookupBwd_map_glue D i flatPorts (hAll (D.glue.backward i)),
          dite_eq_left (D.glue.backward i).isLt]
    have hBF : ∀ i : Fin (2 * D.crossings), bwd (fwd i) = i := fun i => by
      rw [hFwdEq i, hBwdEq (D.glue.forward i), D.glue.backward_forward]
    have hFB : ∀ i : Fin (2 * D.crossings), fwd (bwd i) = i := fun i => by
      rw [hBwdEq i, hFwdEq (D.glue.backward i), D.glue.forward_backward]
    rw [dite_eq_left hBF, dite_eq_left hFB]
    refine ⟨⟨D.crossings, D.trivialCircles, fun idx => lookupSign idx.val ((gaussCode D).flatMap id),
        ⟨fwd, bwd, hBF, hFB⟩⟩, rfl, Nonempty.intro ?_⟩
    exact
      { crossingPerm := Bijection.identity D.crossings
        trivialCirclesEq := rfl
        signsEq := fun c => (hSigns c).symm
        glueComm := fun p => by
          have hLiftId : ∀ q : Fin (2 * D.crossings),
              (LinkDiagram.liftCrossingBijection (Bijection.identity D.crossings)).forward q = q := fun q => by
            apply Fin.ext
            change 2 * (q.val / 2) + q.val % 2 = q.val
            have hDM := Data.Nat.Division.mod_add_div q.val 2
            omega0
          rw [hLiftId p, hLiftId]
          exact (hFwdEq p).symm }

end

end Purelib.Topology.Knot.Diagram.GaussCode
