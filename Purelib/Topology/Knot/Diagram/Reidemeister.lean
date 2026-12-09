module

public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Diagram.Basic
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-!
# Constructive Reidemeister moves I, II, and III on oriented planar link diagrams

Defines exact local Reidemeister moves on `LinkDiagram`:
- Diagram isomorphism (crossing relabeling),
- Reidemeister I (`addCurlOnEdge` and `addCurlOnCircle`),
- Reidemeister II (`addBigonParallel`, `addBigonAntiParallel`, `addBigonTwoCircles`),
- Reidemeister III (`slideR3` via exact 6-cycle conjugation of the three-crossing triangle).

Proves that every Reidemeister move and the generated equivalence relation
`DiagramEquivalent` preserve `componentCount` and `IsKnot`, and computes the
exact writhe change of every move (`±1` for R1, `0` for R2 and R3).
-/

namespace Purelib.Topology.Knot.Diagram.Reidemeister

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Data.Nat
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Diagram.Basic

public section

/-! ## Generic two-node edge subdivision preserving orbit count -/

/-- Insert two fresh nodes `n` and `n + 1` in series along the edge `e → b.forward e`
of a bijection `b : Bijection n n`, redirecting `e ↦ n ↦ n + 1 ↦ b.forward e`. -/
@[expose] def spliceTwoFwd {n : Nat} (b : Bijection n n) (e : Fin n)
    (x : Fin (n + 2)) : Fin (n + 2) :=
  if h : x.val < n then
    if x.val = e.val then ⟨n, by omega0⟩
    else ⟨(b.forward ⟨x.val, h⟩).val, by have := (b.forward ⟨x.val, h⟩).isLt; omega0⟩
  else if x.val = n then ⟨n + 1, by omega0⟩
  else ⟨(b.forward e).val, by have := (b.forward e).isLt; omega0⟩

/-- Backward map inverse to `spliceTwoFwd`. -/
@[expose] def spliceTwoBwd {n : Nat} (b : Bijection n n) (e : Fin n)
    (y : Fin (n + 2)) : Fin (n + 2) :=
  if h : y.val < n then
    if y.val = (b.forward e).val then ⟨n + 1, by omega0⟩
    else ⟨(b.backward ⟨y.val, h⟩).val, by have := (b.backward ⟨y.val, h⟩).isLt; omega0⟩
  else if y.val = n then ⟨e.val, by have := e.isLt; omega0⟩
  else ⟨n, by omega0⟩

private theorem spliceTwoFwd_e {n : Nat} (b : Bijection n n) (e : Fin n) :
    spliceTwoFwd b e ⟨e.val, by have := e.isLt; omega0⟩ = ⟨n, by omega0⟩ := by
  unfold spliceTwoFwd
  rw [dite_eq_left e.isLt, ite_eq_left rfl]

private theorem spliceTwoFwd_other {n : Nat} (b : Bijection n n) (e x : Fin n) (hne : x.val ≠ e.val) :
    spliceTwoFwd b e ⟨x.val, by have := x.isLt; omega0⟩ =
      ⟨(b.forward x).val, by have := (b.forward x).isLt; omega0⟩ := by
  unfold spliceTwoFwd
  rw [dite_eq_left x.isLt, ite_eq_right hne]

private theorem spliceTwoFwd_n {n : Nat} (b : Bijection n n) (e : Fin n) :
    spliceTwoFwd b e ⟨n, by omega0⟩ = ⟨n + 1, by omega0⟩ := by
  unfold spliceTwoFwd
  rw [dite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl]

private theorem spliceTwoFwd_n1 {n : Nat} (b : Bijection n n) (e : Fin n) :
    spliceTwoFwd b e ⟨n + 1, by omega0⟩ = ⟨(b.forward e).val, by have := (b.forward e).isLt; omega0⟩ := by
  unfold spliceTwoFwd
  have h1 : ¬ (n + 1 < n) := by omega0
  have h2 : n + 1 ≠ n := by omega0
  rw [dite_eq_right h1, ite_eq_right h2]

private theorem spliceTwoBwd_fe {n : Nat} (b : Bijection n n) (e : Fin n) :
    spliceTwoBwd b e ⟨(b.forward e).val, by have := (b.forward e).isLt; omega0⟩ = ⟨n + 1, by omega0⟩ := by
  unfold spliceTwoBwd
  rw [dite_eq_left (b.forward e).isLt, ite_eq_left rfl]

private theorem spliceTwoBwd_other {n : Nat} (b : Bijection n n) (e y : Fin n)
    (hne : y.val ≠ (b.forward e).val) :
    spliceTwoBwd b e ⟨y.val, by have := y.isLt; omega0⟩ =
      ⟨(b.backward y).val, by have := (b.backward y).isLt; omega0⟩ := by
  unfold spliceTwoBwd
  rw [dite_eq_left y.isLt, ite_eq_right hne]

private theorem spliceTwoBwd_n {n : Nat} (b : Bijection n n) (e : Fin n) :
    spliceTwoBwd b e ⟨n, by omega0⟩ = ⟨e.val, by have := e.isLt; omega0⟩ := by
  unfold spliceTwoBwd
  rw [dite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl]

private theorem spliceTwoBwd_n1 {n : Nat} (b : Bijection n n) (e : Fin n) :
    spliceTwoBwd b e ⟨n + 1, by omega0⟩ = ⟨n, by omega0⟩ := by
  unfold spliceTwoBwd
  have h1 : ¬ (n + 1 < n) := by omega0
  have h2 : n + 1 ≠ n := by omega0
  rw [dite_eq_right h1, ite_eq_right h2]

/-- Bijection obtained by inserting two nodes in series along edge `e → b.forward e`. -/
@[expose] def spliceTwo {n : Nat} (b : Bijection n n) (e : Fin n) : Bijection (n + 2) (n + 2) where
  forward := spliceTwoFwd b e
  backward := spliceTwoBwd b e
  backward_forward x := by
    by_cases h : x.val < n
    · let x0 : Fin n := ⟨x.val, h⟩
      by_cases he : x0.val = e.val
      · have hx : x = ⟨e.val, by have := e.isLt; omega0⟩ := Fin.ext he
        rw [hx, spliceTwoFwd_e, spliceTwoBwd_n]
      · have hx : x = ⟨x0.val, by have := x0.isLt; omega0⟩ := Fin.ext rfl
        rw [hx, spliceTwoFwd_other b e x0 he]
        have hNe : (b.forward x0).val ≠ (b.forward e).val := by
          intro hEq
          have hF : b.forward x0 = b.forward e := Fin.ext hEq
          have hB := congrArg b.backward hF
          rw [b.backward_forward, b.backward_forward] at hB
          exact he (congrArg Fin.val hB)
        rw [spliceTwoBwd_other b e (b.forward x0) hNe]
        exact Fin.ext (by change (b.backward (b.forward x0)).val = x0.val; rw [b.backward_forward])
    · by_cases hn : x.val = n
      · have hx : x = ⟨n, by omega0⟩ := Fin.ext hn
        rw [hx, spliceTwoFwd_n, spliceTwoBwd_n1]
      · have h1 : x.val = n + 1 := by have := x.isLt; omega0
        have hx : x = ⟨n + 1, by omega0⟩ := Fin.ext h1
        rw [hx, spliceTwoFwd_n1, spliceTwoBwd_fe]
  forward_backward y := by
    by_cases h : y.val < n
    · let y0 : Fin n := ⟨y.val, h⟩
      by_cases hfe : y0.val = (b.forward e).val
      · have hy : y = ⟨(b.forward e).val, by have := (b.forward e).isLt; omega0⟩ := Fin.ext hfe
        rw [hy, spliceTwoBwd_fe, spliceTwoFwd_n1]
      · have hy : y = ⟨y0.val, by have := y0.isLt; omega0⟩ := Fin.ext rfl
        rw [hy, spliceTwoBwd_other b e y0 hfe]
        have hNe : (b.backward y0).val ≠ e.val := by
          intro hEq
          have hB : b.backward y0 = e := Fin.ext hEq
          have hF := congrArg b.forward hB
          rw [b.forward_backward] at hF
          exact hfe (congrArg Fin.val hF)
        rw [spliceTwoFwd_other b e (b.backward y0) hNe]
        exact Fin.ext (by change (b.forward (b.backward y0)).val = y0.val; rw [b.forward_backward])
    · by_cases hn : y.val = n
      · have hy : y = ⟨n, by omega0⟩ := Fin.ext hn
        rw [hy, spliceTwoBwd_n, spliceTwoFwd_e]
      · have h1 : y.val = n + 1 := by have := y.isLt; omega0
        have hy : y = ⟨n + 1, by omega0⟩ := Fin.ext h1
        rw [hy, spliceTwoBwd_n1, spliceTwoFwd_n]

private theorem spliceTwo_reach_old {n : Nat} (b : Bijection n n) (e : Fin n) :
    ∀ (steps : Nat) (x : Fin n),
      ∃ m : Nat, iterateForward (spliceTwo b e) m ⟨x.val, by have := x.isLt; omega0⟩ =
        ⟨(iterateForward b steps x).val, by have := (iterateForward b steps x).isLt; omega0⟩
  | 0, _ => ⟨0, rfl⟩
  | steps + 1, x => by
      rcases spliceTwo_reach_old b e steps x with ⟨m, hm⟩
      let y := iterateForward b steps x
      by_cases hye : y.val = e.val
      · have hyEq : y = e := Fin.ext hye
        have hNode : (⟨y.val, by have := y.isLt; omega0⟩ : Fin (n + 2)) =
            ⟨e.val, by have := e.isLt; omega0⟩ := Fin.ext hye
        refine ⟨m + 3, ?_⟩
        rw [iterateForward_add, hm, hNode]
        change spliceTwoFwd b e (spliceTwoFwd b e (spliceTwoFwd b e ⟨e.val, _⟩)) = _
        rw [spliceTwoFwd_e, spliceTwoFwd_n, spliceTwoFwd_n1]
        apply Fin.ext
        change (b.forward e).val = (iterateForward b (steps + 1) x).val
        rw [iterateForward_succ, ← hyEq]
      · refine ⟨m + 1, ?_⟩
        rw [iterateForward_add, hm]
        change spliceTwoFwd b e ⟨y.val, _⟩ = _
        rw [spliceTwoFwd_other b e y hye]
        apply Fin.ext
        change (b.forward y).val = (iterateForward b (steps + 1) x).val
        rw [iterateForward_succ]

/-- Splicing two nodes into an edge preserves the exact `orbitCount` of any finite bijection. -/
theorem orbitCount_spliceTwo {n : Nat} (b : Bijection n n) (e : Fin n) :
    orbitCount (spliceTwo b e) = orbitCount b := by
  let L := canonicalOrbitLabeling b
  let k := orbitCount b
  let extLabel (x : Fin (n + 2)) : Fin k :=
    if h : x.val < n then L.label ⟨x.val, h⟩
    else L.label e
  have extLabel_old (x : Fin n) : extLabel ⟨x.val, by have := x.isLt; omega0⟩ = L.label x := by
    change (if h : x.val < n then L.label ⟨x.val, h⟩ else L.label e) = L.label x
    rw [dite_eq_left x.isLt]
  have extLabel_n : extLabel ⟨n, by omega0⟩ = L.label e := by
    change (if h : n < n then _ else L.label e) = L.label e
    rw [dite_eq_right (Nat.lt_irrefl n)]
  have extLabel_n1 : extLabel ⟨n + 1, by omega0⟩ = L.label e := by
    change (if h : n + 1 < n then _ else L.label e) = L.label e
    rw [dite_eq_right (by omega0 : ¬ (n + 1 < n))]
  let L' : OrbitLabeling (spliceTwo b e) k :=
    { label := extLabel
      preserved := fun x => by
        by_cases h : x.val < n
        · let x0 : Fin n := ⟨x.val, h⟩
          by_cases he : x0.val = e.val
          · have hx : x = ⟨e.val, by have := e.isLt; omega0⟩ := Fin.ext he
            rw [hx]
            change extLabel (spliceTwoFwd b e ⟨e.val, _⟩) = extLabel ⟨e.val, _⟩
            rw [spliceTwoFwd_e, extLabel_n, extLabel_old]
          · have hx : x = ⟨x0.val, by have := x0.isLt; omega0⟩ := Fin.ext rfl
            rw [hx]
            change extLabel (spliceTwoFwd b e ⟨x0.val, _⟩) = extLabel ⟨x0.val, _⟩
            rw [spliceTwoFwd_other b e x0 he, extLabel_old, extLabel_old]
            exact L.preserved x0
        · by_cases hn : x.val = n
          · have hx : x = ⟨n, by omega0⟩ := Fin.ext hn
            rw [hx]
            change extLabel (spliceTwoFwd b e ⟨n, _⟩) = extLabel ⟨n, _⟩
            rw [spliceTwoFwd_n, extLabel_n1, extLabel_n]
          · have h1 : x.val = n + 1 := by have := x.isLt; omega0
            have hx : x = ⟨n + 1, by omega0⟩ := Fin.ext h1
            rw [hx]
            change extLabel (spliceTwoFwd b e ⟨n + 1, _⟩) = extLabel ⟨n + 1, _⟩
            rw [spliceTwoFwd_n1, extLabel_old, extLabel_n1]
            exact L.preserved e
      represented := fun c => by
        rcases L.represented c with ⟨x, hx⟩
        exact ⟨⟨x.val, by have := x.isLt; omega0⟩, (extLabel_old x).trans hx⟩
      separated := fun x y hxy => by
        have reachToOld (u : Fin (n + 2)) :
            ∃ (s : Nat) (u0 : Fin n),
              iterateForward (spliceTwo b e) s u = ⟨u0.val, by have := u0.isLt; omega0⟩ ∧
              L.label u0 = extLabel u := by
          by_cases hu : u.val < n
          · let u0 : Fin n := ⟨u.val, hu⟩
            have huEq : u = ⟨u0.val, by have := u0.isLt; omega0⟩ := Fin.ext rfl
            rw [huEq]
            exact ⟨0, u0, rfl, (extLabel_old u0).symm⟩
          · by_cases hn : u.val = n
            · have huEq : u = ⟨n, by omega0⟩ := Fin.ext hn
              rw [huEq]
              refine ⟨2, b.forward e, ?_, ?_⟩
              · change spliceTwoFwd b e (spliceTwoFwd b e ⟨n, _⟩) = _
                rw [spliceTwoFwd_n, spliceTwoFwd_n1]
              · rw [extLabel_n]; exact L.preserved e
            · have h1 : u.val = n + 1 := by have := u.isLt; omega0
              have huEq : u = ⟨n + 1, by omega0⟩ := Fin.ext h1
              rw [huEq]
              refine ⟨1, b.forward e, ?_, ?_⟩
              · change spliceTwoFwd b e ⟨n + 1, _⟩ = _
                rw [spliceTwoFwd_n1]
              · rw [extLabel_n1]; exact L.preserved e
        have reachFromOld (v : Fin (n + 2)) :
            ∃ (s : Nat) (v0 : Fin n),
              iterateForward (spliceTwo b e) s ⟨v0.val, by have := v0.isLt; omega0⟩ = v ∧
              L.label v0 = extLabel v := by
          by_cases hv : v.val < n
          · let v0 : Fin n := ⟨v.val, hv⟩
            have hvEq : v = ⟨v0.val, by have := v0.isLt; omega0⟩ := Fin.ext rfl
            rw [hvEq]
            exact ⟨0, v0, rfl, (extLabel_old v0).symm⟩
          · by_cases hn : v.val = n
            · have hvEq : v = ⟨n, by omega0⟩ := Fin.ext hn
              rw [hvEq]
              refine ⟨1, e, ?_, (extLabel_n).symm⟩
              change spliceTwoFwd b e ⟨e.val, _⟩ = _
              rw [spliceTwoFwd_e]
            · have h1 : v.val = n + 1 := by have := v.isLt; omega0
              have hvEq : v = ⟨n + 1, by omega0⟩ := Fin.ext h1
              rw [hvEq]
              refine ⟨2, e, ?_, (extLabel_n1).symm⟩
              change spliceTwoFwd b e (spliceTwoFwd b e ⟨e.val, _⟩) = _
              rw [spliceTwoFwd_e, spliceTwoFwd_n]
        rcases reachToOld x with ⟨s₁, x0, hxReach, hxLab⟩
        rcases reachFromOld y with ⟨s₂, y0, hyReach, hyLab⟩
        have hEqLab : L.label x0 = L.label y0 := hxLab.trans (hxy.trans hyLab.symm)
        rcases L.separated x0 y0 hEqLab with ⟨mid, hMid⟩
        rcases spliceTwo_reach_old b e mid x0 with ⟨m, hm⟩
        refine ⟨s₁ + m + s₂, ?_⟩
        rw [iterateForward_add, iterateForward_add, hxReach, hm]
        have hEnd : (⟨(iterateForward b mid x0).val, by have := (iterateForward b mid x0).isLt; omega0⟩ :
            Fin (n + 2)) = ⟨y0.val, by have := y0.isLt; omega0⟩ :=
          Fin.ext (by change (iterateForward b mid x0).val = y0.val; exact congrArg Fin.val hMid)
        rw [hEnd, hyReach] }
  exact (orbitCount_eq_of_labeling L').symm

/-! ## Reidemeister I moves -/

/-- Add a positive or negative Reidemeister I curl on an existing directed edge `e`. -/
@[expose] def addCurlOnEdge (diagram : LinkDiagram) (e : Fin (2 * diagram.crossings))
    (sign : CrossingSign) : LinkDiagram where
  crossings := diagram.crossings + 1
  trivialCircles := diagram.trivialCircles
  signs := fun c =>
    if h : c.val < diagram.crossings then diagram.signs ⟨c.val, h⟩ else sign
  glue := spliceTwo diagram.glue e

/-- Reidemeister I on an existing edge preserves the exact link component count. -/
theorem addCurlOnEdge_componentCount (diagram : LinkDiagram) (e : Fin (2 * diagram.crossings))
    (sign : CrossingSign) :
    (addCurlOnEdge diagram e sign).componentCount = diagram.componentCount := by
  unfold LinkDiagram.componentCount addCurlOnEdge
  dsimp only
  rw [orbitCount_spliceTwo]

/-- Helper congruence for `LinkDiagram.sumWeights`. -/
private theorem sumWeights_congr_aux {n : Nat} {f g : Fin n → CrossingSign}
    (h : ∀ i, f i = g i) : LinkDiagram.sumWeights n f = LinkDiagram.sumWeights n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change LinkDiagram.sumWeights n (fun i => f i.castSucc) + (f (Fin.last n)).weight =
        LinkDiagram.sumWeights n (fun i => g i.castSucc) + (g (Fin.last n)).weight
      rw [ih (fun i => h i.castSucc), h (Fin.last n)]

/-- Reidemeister I on an existing edge shifts writhe by `sign.weight` (`+1` or `-1`). -/
theorem addCurlOnEdge_writhe (diagram : LinkDiagram) (e : Fin (2 * diagram.crossings))
    (sign : CrossingSign) :
    (addCurlOnEdge diagram e sign).writhe = diagram.writhe + sign.weight := by
  unfold LinkDiagram.writhe addCurlOnEdge
  dsimp only
  let n := diagram.crossings
  change LinkDiagram.sumWeights n (fun i =>
      if h : i.val < n then diagram.signs ⟨i.val, h⟩ else sign) +
      (if h : n < n then diagram.signs ⟨n, h⟩ else sign).weight =
    LinkDiagram.sumWeights n diagram.signs + sign.weight
  rw [dite_eq_right (Nat.lt_irrefl n)]
  have hCong : LinkDiagram.sumWeights n (fun i : Fin n =>
      if h : i.val < n then diagram.signs ⟨i.val, h⟩ else sign) =
      LinkDiagram.sumWeights n diagram.signs :=
    sumWeights_congr_aux (fun i => dite_eq_left i.isLt)
  rw [hCong]

/-- Swap bijection on `Fin 2` representing a single 1-crossing curl (`0 ↔ 1`). -/
@[expose] def swap2 : Bijection 2 2 where
  forward i := if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  backward i := if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  backward_forward i := by
    have hLt := i.isLt
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0]; exact Fin.ext h0.symm
    · have h1 : i.val = 1 := by omega0
      rw [ite_eq_right h0]; exact Fin.ext h1.symm
  forward_backward i := by
    have hLt := i.isLt
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0]; exact Fin.ext h0.symm
    · have h1 : i.val = 1 := by omega0
      rw [ite_eq_right h0]; exact Fin.ext h1.symm

private theorem orbitCount_swap2 : orbitCount swap2 = 1 := by
  let L : OrbitLabeling swap2 1 :=
    { label := fun _ => ⟨0, by decide⟩
      preserved := fun _ => rfl
      represented := fun c => ⟨⟨0, by decide⟩, Fin.ext (by have := c.isLt; omega0)⟩
      separated := fun a b _ => by
        have ha := a.isLt; have hb := b.isLt
        by_cases hEq : a.val = b.val
        · exact ⟨0, Fin.ext hEq⟩
        · refine ⟨1, ?_⟩
          apply Fin.ext
          change (if a.val = 0 then (⟨1, by decide⟩ : Fin 2) else ⟨0, by decide⟩).val = b.val
          by_cases ha0 : a.val = 0
          · rw [ite_eq_left ha0]; change 1 = b.val; omega0
          · rw [ite_eq_right ha0]; change 0 = b.val; omega0 }
  exact (orbitCount_eq_of_labeling L).symm

/-- Convert one crossing-free trivial circle into a 1-crossing Reidemeister I curl. -/
@[expose] def addCurlOnCircle (diagram : LinkDiagram) (_hPos : 0 < diagram.trivialCircles)
    (sign : CrossingSign) : LinkDiagram where
  crossings := diagram.crossings + 1
  trivialCircles := diagram.trivialCircles - 1
  signs := fun c =>
    if h : c.val < diagram.crossings then diagram.signs ⟨c.val, h⟩ else sign
  glue := bijectionSum diagram.glue swap2

/-- Reidemeister I on a trivial circle preserves the exact link component count. -/
theorem addCurlOnCircle_componentCount (diagram : LinkDiagram) (hPos : 0 < diagram.trivialCircles)
    (sign : CrossingSign) :
    (addCurlOnCircle diagram hPos sign).componentCount = diagram.componentCount := by
  unfold LinkDiagram.componentCount addCurlOnCircle
  dsimp only
  rw [orbitCount_bijectionSum, orbitCount_swap2]
  omega0

/-- Reidemeister I on a trivial circle shifts writhe by `sign.weight`. -/
theorem addCurlOnCircle_writhe (diagram : LinkDiagram) (hPos : 0 < diagram.trivialCircles)
    (sign : CrossingSign) :
    (addCurlOnCircle diagram hPos sign).writhe = diagram.writhe + sign.weight := by
  unfold LinkDiagram.writhe addCurlOnCircle
  dsimp only
  let n := diagram.crossings
  change LinkDiagram.sumWeights n (fun i =>
      if h : i.val < n then diagram.signs ⟨i.val, h⟩ else sign) +
      (if h : n < n then diagram.signs ⟨n, h⟩ else sign).weight =
    LinkDiagram.sumWeights n diagram.signs + sign.weight
  rw [dite_eq_right (Nat.lt_irrefl n)]
  have hCong : LinkDiagram.sumWeights n (fun i : Fin n =>
      if h : i.val < n then diagram.signs ⟨i.val, h⟩ else sign) =
      LinkDiagram.sumWeights n diagram.signs :=
    sumWeights_congr_aux (fun i => dite_eq_left i.isLt)
  rw [hCong]

/-! ## Reidemeister II moves -/

/-- Four-port reordering permutation on `Fin 4` mapping the two spliced pairs `(0, 1)` and `(2, 3)`
into `(over c, under c, over (c + 1), under (c + 1))`. -/
@[expose] def bigonPerm4 (antiParallel : Bool) : Bijection 4 4 where
  forward i :=
    match i.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => if antiParallel then ⟨3, by decide⟩ else ⟨1, by decide⟩
    | _ => if antiParallel then ⟨1, by decide⟩ else ⟨3, by decide⟩
  backward i :=
    match i.val with
    | 0 => ⟨0, by decide⟩
    | 1 => if antiParallel then ⟨3, by decide⟩ else ⟨2, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => if antiParallel then ⟨2, by decide⟩ else ⟨3, by decide⟩
  backward_forward i := by
    rcases i with ⟨v, hv⟩
    cases antiParallel <;> (
      match v, hv with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | v + 4, hv => exact False.elim (by omega0))
  forward_backward i := by
    rcases i with ⟨v, hv⟩
    cases antiParallel <;> (
      match v, hv with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | v + 4, hv => exact False.elim (by omega0))

/-- Port permutation reordering the four fresh bigon ports `(2c, 2c+1, 2c+2, 2c+3)` into
crossing `(c, c+1)` over/under pairs. -/
@[expose] def bigonReorder (c : Nat) (antiParallel : Bool) :
    Bijection (2 * (c + 2)) (2 * (c + 2)) :=
  Bijection.comp (LinkDiagram.castSumPorts c 2)
    (Bijection.comp (bijectionSum (identity (2 * c)) (bigonPerm4 antiParallel))
      (LinkDiagram.castSumPortsInv c 2))

/-- Inverse of `bigonReorder`. -/
@[expose] def bigonReorderInv (c : Nat) (antiParallel : Bool) :
    Bijection (2 * (c + 2)) (2 * (c + 2)) where
  forward := (bigonReorder c antiParallel).backward
  backward := (bigonReorder c antiParallel).forward
  backward_forward := (bigonReorder c antiParallel).forward_backward
  forward_backward := (bigonReorder c antiParallel).backward_forward

/-- Insert a Reidemeister II cancelling crossing pair (`sign`, `sign.reverse`) along two distinct edges
`e₁, e₂`, with `antiParallel = false` for parallel strands and `antiParallel = true` for anti-parallel strands. -/
@[expose] def addBigon (diagram : LinkDiagram)
    (e₁ e₂ : Fin (2 * diagram.crossings)) (_hNe : e₁ ≠ e₂)
    (sign : CrossingSign) (antiParallel : Bool) : LinkDiagram where
  crossings := diagram.crossings + 2
  trivialCircles := diagram.trivialCircles
  signs := fun c =>
    if h : c.val < diagram.crossings then diagram.signs ⟨c.val, h⟩
    else if c.val = diagram.crossings then sign
    else sign.reverse
  glue :=
    let step1 := spliceTwo diagram.glue e₁
    let step2 := spliceTwo step1 ⟨e₂.val, by have := e₂.isLt; omega0⟩
    let reorder := bigonReorder diagram.crossings antiParallel
    let reorderInv := bigonReorderInv diagram.crossings antiParallel
    Bijection.comp reorder (Bijection.comp step2 reorderInv)

/-- Reidemeister II on two edges preserves the exact link component count. -/
theorem addBigon_componentCount (diagram : LinkDiagram)
    (e₁ e₂ : Fin (2 * diagram.crossings)) (hNe : e₁ ≠ e₂)
    (sign : CrossingSign) (antiParallel : Bool) :
    (addBigon diagram e₁ e₂ hNe sign antiParallel).componentCount = diagram.componentCount := by
  unfold LinkDiagram.componentCount addBigon
  dsimp only
  let step1 := spliceTwo diagram.glue e₁
  let step2 := spliceTwo step1 ⟨e₂.val, by have := e₂.isLt; omega0⟩
  let reorder := bigonReorder diagram.crossings antiParallel
  let reorderInv := bigonReorderInv diagram.crossings antiParallel
  have hConj := orbitCount_conjugate reorder step2
    (Bijection.comp reorder (Bijection.comp step2 reorderInv))
    (fun i => by
      change reorder.forward (step2.forward (reorder.backward (reorder.forward i))) = _
      rw [reorder.backward_forward])
  rw [← hConj, orbitCount_spliceTwo, orbitCount_spliceTwo]

/-- Reidemeister II on two edges preserves the exact integer writhe (`sign + sign.reverse = 0`). -/
theorem addBigon_writhe (diagram : LinkDiagram)
    (e₁ e₂ : Fin (2 * diagram.crossings)) (hNe : e₁ ≠ e₂)
    (sign : CrossingSign) (antiParallel : Bool) :
    (addBigon diagram e₁ e₂ hNe sign antiParallel).writhe = diagram.writhe := by
  unfold LinkDiagram.writhe addBigon
  dsimp only
  let n := diagram.crossings
  let f : Fin (n + 2) → CrossingSign := fun c =>
    if h : c.val < n then diagram.signs ⟨c.val, h⟩
    else if c.val = n then sign
    else sign.reverse
  change LinkDiagram.sumWeights n (fun i => f i.castSucc.castSucc) +
      (f (Fin.last n).castSucc).weight + (f (Fin.last (n + 1))).weight =
    LinkDiagram.sumWeights n diagram.signs
  have hCong : LinkDiagram.sumWeights n (fun i => f i.castSucc.castSucc) =
      LinkDiagram.sumWeights n diagram.signs :=
    sumWeights_congr_aux (fun i => by
      change (if h : i.val < n then diagram.signs ⟨i.val, h⟩ else _) = diagram.signs i
      rw [dite_eq_left i.isLt])
  have hLast1 : f (Fin.last n).castSucc = sign := by
    change (if h : n < n then _ else if n = n then sign else sign.reverse) = sign
    rw [dite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl]
  have hLast2 : f (Fin.last (n + 1)) = sign.reverse := by
    change (if h : n + 1 < n then _ else if n + 1 = n then sign else sign.reverse) = sign.reverse
    rw [dite_eq_right (by omega0 : ¬ (n + 1 < n)), ite_eq_right (by omega0 : n + 1 ≠ n)]
  rw [hCong, hLast1, hLast2, CrossingSign.weight_reverse]
  omega0

/-- Two disjoint 2-cycles on `Fin 4`: `0 ↔ 2` (over-strand) and `1 ↔ 3` (under-strand). -/
@[expose] def bigonUnlinkGlue : Bijection 4 4 where
  forward i :=
    if i.val = 0 then ⟨2, by decide⟩
    else if i.val = 1 then ⟨3, by decide⟩
    else if i.val = 2 then ⟨0, by decide⟩
    else ⟨1, by decide⟩
  backward i :=
    if i.val = 0 then ⟨2, by decide⟩
    else if i.val = 1 then ⟨3, by decide⟩
    else if i.val = 2 then ⟨0, by decide⟩
    else ⟨1, by decide⟩
  backward_forward i := by
    have hLt := i.isLt
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0]; exact Fin.ext h0.symm
    · rw [ite_eq_right h0]
      by_cases h1 : i.val = 1
      · rw [ite_eq_left h1]; exact Fin.ext h1.symm
      · rw [ite_eq_right h1]
        by_cases h2 : i.val = 2
        · rw [ite_eq_left h2]; exact Fin.ext h2.symm
        · have h3 : i.val = 3 := by omega0
          rw [ite_eq_right h2]; exact Fin.ext h3.symm
  forward_backward i := by
    have hLt := i.isLt
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0]; exact Fin.ext h0.symm
    · rw [ite_eq_right h0]
      by_cases h1 : i.val = 1
      · rw [ite_eq_left h1]; exact Fin.ext h1.symm
      · rw [ite_eq_right h1]
        by_cases h2 : i.val = 2
        · rw [ite_eq_left h2]; exact Fin.ext h2.symm
        · have h3 : i.val = 3 := by omega0
          rw [ite_eq_right h2]; exact Fin.ext h3.symm

private theorem orbitCount_bigonUnlinkGlue : orbitCount bigonUnlinkGlue = 2 := by
  let L : OrbitLabeling bigonUnlinkGlue 2 :=
    { label := fun i => ⟨i.val % 2, Nat.mod_lt i.val (by decide)⟩
      preserved := fun i => by
        apply Fin.ext
        have hLt := i.isLt
        by_cases h0 : i.val = 0
        · change (if i.val = 0 then (⟨2, by decide⟩ : Fin 4) else _).val % 2 = i.val % 2
          rw [ite_eq_left h0, h0]; rfl
        · by_cases h1 : i.val = 1
          · change (if i.val = 0 then _ else if i.val = 1 then (⟨3, by decide⟩ : Fin 4) else _).val % 2 = i.val % 2
            rw [ite_eq_right h0, ite_eq_left h1, h1]; rfl
          · by_cases h2 : i.val = 2
            · change (if i.val = 0 then _ else if i.val = 1 then _ else if i.val = 2 then
                (⟨0, by decide⟩ : Fin 4) else _).val % 2 = i.val % 2
              rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, h2]; rfl
            · have h3 : i.val = 3 := by omega0
              change (if i.val = 0 then _ else if i.val = 1 then _ else if i.val = 2 then
                _ else (⟨1, by decide⟩ : Fin 4)).val % 2 = i.val % 2
              rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, h3]; rfl
      represented := fun c => ⟨⟨c.val, by have := c.isLt; omega0⟩,
        Fin.ext (by change c.val % 2 = c.val; have := c.isLt; omega0)⟩
      separated := fun a b hab => by
        have ha := a.isLt; have hb := b.isLt
        have hMod : a.val % 2 = b.val % 2 := congrArg Fin.val hab
        by_cases hEq : a.val = b.val
        · exact ⟨0, Fin.ext hEq⟩
        · refine ⟨1, ?_⟩
          apply Fin.ext
          by_cases h0 : a.val = 0
          · change (if a.val = 0 then (⟨2, by decide⟩ : Fin 4) else _).val = b.val
            rw [ite_eq_left h0]; change 2 = b.val; omega0
          · by_cases h1 : a.val = 1
            · change (if a.val = 0 then _ else if a.val = 1 then (⟨3, by decide⟩ : Fin 4) else _).val = b.val
              rw [ite_eq_right h0, ite_eq_left h1]; change 3 = b.val; omega0
            · by_cases h2 : a.val = 2
              · change (if a.val = 0 then _ else if a.val = 1 then _ else if a.val = 2 then
                  (⟨0, by decide⟩ : Fin 4) else _).val = b.val
                rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]; change 0 = b.val; omega0
              · have h3 : a.val = 3 := by omega0
                change (if a.val = 0 then _ else if a.val = 1 then _ else if a.val = 2 then
                  _ else (⟨1, by decide⟩ : Fin 4)).val = b.val
                rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; change 1 = b.val; omega0 }
  exact (orbitCount_eq_of_labeling L).symm

/-- Perform a Reidemeister II move between two crossing-free trivial circles, replacing them
by a two-crossing cancelling bigon. -/
@[expose] def addBigonTwoCircles (diagram : LinkDiagram) (_hTwo : 2 ≤ diagram.trivialCircles)
    (sign : CrossingSign) : LinkDiagram where
  crossings := diagram.crossings + 2
  trivialCircles := diagram.trivialCircles - 2
  signs := fun c =>
    if h : c.val < diagram.crossings then diagram.signs ⟨c.val, h⟩
    else if c.val = diagram.crossings then sign
    else sign.reverse
  glue := Bijection.comp (LinkDiagram.castSumPorts diagram.crossings 2)
    (Bijection.comp (bijectionSum diagram.glue bigonUnlinkGlue)
      (LinkDiagram.castSumPortsInv diagram.crossings 2))

/-- Reidemeister II on two trivial circles preserves component count. -/
theorem addBigonTwoCircles_componentCount (diagram : LinkDiagram) (hTwo : 2 ≤ diagram.trivialCircles)
    (sign : CrossingSign) :
    (addBigonTwoCircles diagram hTwo sign).componentCount = diagram.componentCount := by
  unfold LinkDiagram.componentCount addBigonTwoCircles
  dsimp only
  have hConj := orbitCount_conjugate (LinkDiagram.castSumPorts diagram.crossings 2)
    (bijectionSum diagram.glue bigonUnlinkGlue)
    (Bijection.comp (LinkDiagram.castSumPorts diagram.crossings 2)
      (Bijection.comp (bijectionSum diagram.glue bigonUnlinkGlue)
        (LinkDiagram.castSumPortsInv diagram.crossings 2)))
    (fun i => by
      change (LinkDiagram.castSumPorts diagram.crossings 2).forward
        ((bijectionSum diagram.glue bigonUnlinkGlue).forward
          ((LinkDiagram.castSumPortsInv diagram.crossings 2).forward
            ((LinkDiagram.castSumPorts diagram.crossings 2).forward i))) = _
      have hId : (LinkDiagram.castSumPortsInv diagram.crossings 2).forward
          ((LinkDiagram.castSumPorts diagram.crossings 2).forward i) = i := Fin.ext rfl
      rw [hId])
  rw [← hConj, orbitCount_bijectionSum, orbitCount_bigonUnlinkGlue]
  omega0

/-- Reidemeister II on two trivial circles preserves writhe. -/
theorem addBigonTwoCircles_writhe (diagram : LinkDiagram) (hTwo : 2 ≤ diagram.trivialCircles)
    (sign : CrossingSign) :
    (addBigonTwoCircles diagram hTwo sign).writhe = diagram.writhe := by
  unfold LinkDiagram.writhe addBigonTwoCircles
  dsimp only
  let n := diagram.crossings
  let f : Fin (n + 2) → CrossingSign := fun c =>
    if h : c.val < n then diagram.signs ⟨c.val, h⟩
    else if c.val = n then sign
    else sign.reverse
  change LinkDiagram.sumWeights n (fun i => f i.castSucc.castSucc) +
      (f (Fin.last n).castSucc).weight + (f (Fin.last (n + 1))).weight =
    LinkDiagram.sumWeights n diagram.signs
  have hCong : LinkDiagram.sumWeights n (fun i => f i.castSucc.castSucc) =
      LinkDiagram.sumWeights n diagram.signs :=
    sumWeights_congr_aux (fun i => by
      change (if h : i.val < n then diagram.signs ⟨i.val, h⟩ else _) = diagram.signs i
      rw [dite_eq_left i.isLt])
  have hLast1 : f (Fin.last n).castSucc = sign := by
    change (if h : n < n then _ else if n = n then sign else sign.reverse) = sign
    rw [dite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl]
  have hLast2 : f (Fin.last (n + 1)) = sign.reverse := by
    change (if h : n + 1 < n then _ else if n + 1 = n then sign else sign.reverse) = sign.reverse
    rw [dite_eq_right (by omega0 : ¬ (n + 1 < n)), ite_eq_right (by omega0 : n + 1 ≠ n)]
  rw [hCong, hLast1, hLast2, CrossingSign.weight_reverse]
  omega0

/-! ## Reidemeister III triangle slide (exact 6-cycle conjugation) -/

set_option genInjectivity false in
/-- Distinctness, common-sign, and internal-edge laws for a Reidemeister III triangle configuration. -/
structure R3ConfigLaws (diagram : LinkDiagram)
    (a b c : Fin diagram.crossings) (sign : CrossingSign) : Prop where
  /-- Crossings `a` and `b` are distinct. -/
  hab : a.val ≠ b.val
  /-- Crossings `a` and `c` are distinct. -/
  hac : a.val ≠ c.val
  /-- Crossings `b` and `c` are distinct. -/
  hbc : b.val ≠ c.val
  /-- Sign of crossing `a`. -/
  signA : diagram.signs a = sign
  /-- Sign of crossing `b`. -/
  signB : diagram.signs b = sign
  /-- Sign of crossing `c`. -/
  signC : diagram.signs c = sign
  /-- Internal edge `over a → over b`. -/
  edgeAB : diagram.glue.forward (overPort a) = overPort b
  /-- Internal edge `under a → over c`. -/
  edgeAC : diagram.glue.forward (underPort a) = overPort c
  /-- Internal edge `under b → under c`. -/
  edgeBC : diagram.glue.forward (underPort b) = underPort c

set_option genInjectivity false in
/-- Certified Reidemeister III triangle configuration inside a `LinkDiagram`: three distinct
crossings `a, b, c` of common sign `sign` connected internally as `over a → over b`,
`under a → over c`, and `under b → under c`. -/
structure R3Config (diagram : LinkDiagram) where
  /-- First crossing in the triangle. -/
  a : Fin diagram.crossings
  /-- Second crossing in the triangle. -/
  b : Fin diagram.crossings
  /-- Third crossing in the triangle. -/
  c : Fin diagram.crossings
  /-- Common crossing sign of the triangle. -/
  sign : CrossingSign
  /-- Distinctness, sign, and internal-edge laws for the triangle. -/
  laws : R3ConfigLaws diagram a b c sign

/-- Forward map of the exact 6-cycle on the six triangle ports:
`over a ↦ over b ↦ over c ↦ under c ↦ under b ↦ under a ↦ over a`. -/
@[expose] def r3CycleFwd {diagram : LinkDiagram} (cfg : R3Config diagram)
    (p : Fin (2 * diagram.crossings)) : Fin (2 * diagram.crossings) :=
  if p.val = (overPort cfg.a).val then overPort cfg.b
  else if p.val = (overPort cfg.b).val then overPort cfg.c
  else if p.val = (overPort cfg.c).val then underPort cfg.c
  else if p.val = (underPort cfg.c).val then underPort cfg.b
  else if p.val = (underPort cfg.b).val then underPort cfg.a
  else if p.val = (underPort cfg.a).val then overPort cfg.a
  else p

/-- Backward map inverse to `r3CycleFwd`. -/
@[expose] def r3CycleBwd {diagram : LinkDiagram} (cfg : R3Config diagram)
    (p : Fin (2 * diagram.crossings)) : Fin (2 * diagram.crossings) :=
  if p.val = (overPort cfg.b).val then overPort cfg.a
  else if p.val = (overPort cfg.c).val then overPort cfg.b
  else if p.val = (underPort cfg.c).val then overPort cfg.c
  else if p.val = (underPort cfg.b).val then underPort cfg.c
  else if p.val = (underPort cfg.a).val then underPort cfg.b
  else if p.val = (overPort cfg.a).val then underPort cfg.a
  else p

/-- The six triangle ports are pairwise distinct as natural numbers. -/
private theorem r3_ports_distinct {diagram : LinkDiagram} (cfg : R3Config diagram) :
    (overPort cfg.a).val ≠ (overPort cfg.b).val ∧
    (overPort cfg.a).val ≠ (overPort cfg.c).val ∧
    (overPort cfg.a).val ≠ (underPort cfg.c).val ∧
    (overPort cfg.a).val ≠ (underPort cfg.b).val ∧
    (overPort cfg.a).val ≠ (underPort cfg.a).val ∧
    (overPort cfg.b).val ≠ (overPort cfg.c).val ∧
    (overPort cfg.b).val ≠ (underPort cfg.c).val ∧
    (overPort cfg.b).val ≠ (underPort cfg.b).val ∧
    (overPort cfg.b).val ≠ (underPort cfg.a).val ∧
    (overPort cfg.c).val ≠ (underPort cfg.c).val ∧
    (overPort cfg.c).val ≠ (underPort cfg.b).val ∧
    (overPort cfg.c).val ≠ (underPort cfg.a).val ∧
    (underPort cfg.c).val ≠ (underPort cfg.b).val ∧
    (underPort cfg.c).val ≠ (underPort cfg.a).val ∧
    (underPort cfg.b).val ≠ (underPort cfg.a).val := by
  have h1 := cfg.laws.hab; have h2 := cfg.laws.hac; have h3 := cfg.laws.hbc
  change 2 * cfg.a.val ≠ 2 * cfg.b.val ∧ 2 * cfg.a.val ≠ 2 * cfg.c.val ∧
    2 * cfg.a.val ≠ 2 * cfg.c.val + 1 ∧ 2 * cfg.a.val ≠ 2 * cfg.b.val + 1 ∧
    2 * cfg.a.val ≠ 2 * cfg.a.val + 1 ∧ 2 * cfg.b.val ≠ 2 * cfg.c.val ∧
    2 * cfg.b.val ≠ 2 * cfg.c.val + 1 ∧ 2 * cfg.b.val ≠ 2 * cfg.b.val + 1 ∧
    2 * cfg.b.val ≠ 2 * cfg.a.val + 1 ∧ 2 * cfg.c.val ≠ 2 * cfg.c.val + 1 ∧
    2 * cfg.c.val ≠ 2 * cfg.b.val + 1 ∧ 2 * cfg.c.val ≠ 2 * cfg.a.val + 1 ∧
    2 * cfg.c.val + 1 ≠ 2 * cfg.b.val + 1 ∧ 2 * cfg.c.val + 1 ≠ 2 * cfg.a.val + 1 ∧
    2 * cfg.b.val + 1 ≠ 2 * cfg.a.val + 1
  refine ⟨by omega0, by omega0, by omega0, by omega0, by omega0, by omega0, by omega0,
    by omega0, by omega0, by omega0, by omega0, by omega0, by omega0, by omega0, by omega0⟩

/-- Exact 6-cycle bijection on `Fin (2 * diagram.crossings)` implementing the Reidemeister III port slide. -/
@[expose] def r3Cycle {diagram : LinkDiagram} (cfg : R3Config diagram) :
    Bijection (2 * diagram.crossings) (2 * diagram.crossings) where
  forward := r3CycleFwd cfg
  backward := r3CycleBwd cfg
  backward_forward p := by
    have ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ := r3_ports_distinct cfg
    unfold r3CycleFwd r3CycleBwd
    by_cases h1 : p.val = (overPort cfg.a).val
    · rw [ite_eq_left h1, ite_eq_left rfl]; exact Fin.ext h1.symm
    · rw [ite_eq_right h1]
      by_cases h2 : p.val = (overPort cfg.b).val
      · rw [ite_eq_left h2, ite_eq_right d6.symm, ite_eq_left rfl]; exact Fin.ext h2.symm
      · rw [ite_eq_right h2]
        by_cases h3 : p.val = (overPort cfg.c).val
        · rw [ite_eq_left h3, ite_eq_right d7.symm, ite_eq_right d10.symm, ite_eq_left rfl]
          exact Fin.ext h3.symm
        · rw [ite_eq_right h3]
          by_cases h4 : p.val = (underPort cfg.c).val
          · rw [ite_eq_left h4, ite_eq_right d8.symm, ite_eq_right d11.symm, ite_eq_right d13.symm, ite_eq_left rfl]
            exact Fin.ext h4.symm
          · rw [ite_eq_right h4]
            by_cases h5 : p.val = (underPort cfg.b).val
            · rw [ite_eq_left h5, ite_eq_right d9.symm, ite_eq_right d12.symm, ite_eq_right d14.symm,
                ite_eq_right d15.symm, ite_eq_left rfl]
              exact Fin.ext h5.symm
            · rw [ite_eq_right h5]
              by_cases h6 : p.val = (underPort cfg.a).val
              · rw [ite_eq_left h6, ite_eq_right d1, ite_eq_right d2, ite_eq_right d3,
                  ite_eq_right d4, ite_eq_right d5, ite_eq_left rfl]
                exact Fin.ext h6.symm
              · rw [ite_eq_right h6, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
                  ite_eq_right h5, ite_eq_right h6, ite_eq_right h1]
  forward_backward p := by
    have ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ := r3_ports_distinct cfg
    unfold r3CycleFwd r3CycleBwd
    by_cases h1 : p.val = (overPort cfg.b).val
    · rw [ite_eq_left h1, ite_eq_left rfl]; exact Fin.ext h1.symm
    · rw [ite_eq_right h1]
      by_cases h2 : p.val = (overPort cfg.c).val
      · rw [ite_eq_left h2, ite_eq_right d1.symm, ite_eq_left rfl]; exact Fin.ext h2.symm
      · rw [ite_eq_right h2]
        by_cases h3 : p.val = (underPort cfg.c).val
        · rw [ite_eq_left h3, ite_eq_right d2.symm, ite_eq_right d6.symm, ite_eq_left rfl]
          exact Fin.ext h3.symm
        · rw [ite_eq_right h3]
          by_cases h4 : p.val = (underPort cfg.b).val
          · rw [ite_eq_left h4, ite_eq_right d3.symm, ite_eq_right d7.symm, ite_eq_right d10.symm, ite_eq_left rfl]
            exact Fin.ext h4.symm
          · rw [ite_eq_right h4]
            by_cases h5 : p.val = (underPort cfg.a).val
            · rw [ite_eq_left h5, ite_eq_right d4.symm, ite_eq_right d8.symm, ite_eq_right d11.symm,
                ite_eq_right d13.symm, ite_eq_left rfl]
              exact Fin.ext h5.symm
            · rw [ite_eq_right h5]
              by_cases h6 : p.val = (overPort cfg.a).val
              · rw [ite_eq_left h6, ite_eq_right d5.symm, ite_eq_right d9.symm, ite_eq_right d12.symm,
                  ite_eq_right d14.symm, ite_eq_right d15.symm, ite_eq_left rfl]
                exact Fin.ext h6.symm
              · rw [ite_eq_right h6, ite_eq_right h6, ite_eq_right h1, ite_eq_right h2,
                  ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]

/-- Inverse of `r3Cycle`. -/
@[expose] def r3CycleInv {diagram : LinkDiagram} (cfg : R3Config diagram) :
    Bijection (2 * diagram.crossings) (2 * diagram.crossings) where
  forward := (r3Cycle cfg).backward
  backward := (r3Cycle cfg).forward
  backward_forward := (r3Cycle cfg).forward_backward
  forward_backward := (r3Cycle cfg).backward_forward

/-- Perform a Reidemeister III triangle slide on a certified `R3Config`. -/
@[expose] def slideR3 (diagram : LinkDiagram) (cfg : R3Config diagram) : LinkDiagram where
  crossings := diagram.crossings
  trivialCircles := diagram.trivialCircles
  signs := diagram.signs
  glue := Bijection.comp (r3Cycle cfg) (Bijection.comp diagram.glue (r3CycleInv cfg))

/-- Reidemeister III preserves the exact integer writhe. -/
theorem slideR3_writhe (diagram : LinkDiagram) (cfg : R3Config diagram) :
    (slideR3 diagram cfg).writhe = diagram.writhe := rfl

/-- Reidemeister III preserves the exact link component count. -/
theorem slideR3_componentCount (diagram : LinkDiagram) (cfg : R3Config diagram) :
    (slideR3 diagram cfg).componentCount = diagram.componentCount := by
  unfold LinkDiagram.componentCount slideR3
  dsimp only
  have hOrb := orbitCount_conjugate (r3Cycle cfg) diagram.glue
    (Bijection.comp (r3Cycle cfg) (Bijection.comp diagram.glue (r3CycleInv cfg)))
    (fun i => by
      change (r3Cycle cfg).forward (diagram.glue.forward ((r3Cycle cfg).backward ((r3Cycle cfg).forward i))) = _
      rw [(r3Cycle cfg).backward_forward])
  exact congrArg (fun x => diagram.trivialCircles + x) hOrb.symm

/-! ## Reidemeister equivalence on planar link diagrams -/

set_option genInjectivity false in
/-- One elementary Reidemeister move or crossing-relabeling isomorphism between planar link diagrams. -/
inductive Move : LinkDiagram → LinkDiagram → Prop
  /-- Relabel crossing indices via an explicit diagram isomorphism. -/
  | iso {first second : LinkDiagram} (iso : LinkDiagram.Iso first second) : Move first second
  /-- Reidemeister I curl added on an existing directed edge. -/
  | r1Edge (diagram : LinkDiagram) (e : Fin (2 * diagram.crossings)) (sign : CrossingSign) :
      Move diagram (addCurlOnEdge diagram e sign)
  /-- Reidemeister I curl turning one trivial circle into a one-crossing loop. -/
  | r1Circle (diagram : LinkDiagram) (hPos : 0 < diagram.trivialCircles) (sign : CrossingSign) :
      Move diagram (addCurlOnCircle diagram hPos sign)
  /-- Reidemeister II cancelling bigon inserted on two distinct edges. -/
  | r2Edges (diagram : LinkDiagram) (e₁ e₂ : Fin (2 * diagram.crossings)) (hNe : e₁ ≠ e₂)
      (sign : CrossingSign) (antiParallel : Bool) :
      Move diagram (addBigon diagram e₁ e₂ hNe sign antiParallel)
  /-- Reidemeister II cancelling bigon formed between two trivial circles. -/
  | r2Circles (diagram : LinkDiagram) (hTwo : 2 ≤ diagram.trivialCircles) (sign : CrossingSign) :
      Move diagram (addBigonTwoCircles diagram hTwo sign)
  /-- Reidemeister III triangle slide on three equal-sign crossings. -/
  | r3 (diagram : LinkDiagram) (cfg : R3Config diagram) :
      Move diagram (slideR3 diagram cfg)

/-- Constructive Reidemeister equivalence generated by diagram isomorphism and moves R1, R2, R3. -/
inductive Equivalent : LinkDiagram → LinkDiagram → Prop
  /-- Reflexivity. -/
  | refl (diagram : LinkDiagram) : Equivalent diagram diagram
  /-- One elementary Reidemeister move. -/
  | step {first second : LinkDiagram} (move : Move first second) : Equivalent first second
  /-- Symmetry (reverse a move sequence). -/
  | symm {first second : LinkDiagram} (equiv : Equivalent first second) : Equivalent second first
  /-- Transitivity (compose two move sequences). -/
  | trans {first second third : LinkDiagram} (firstSecond : Equivalent first second)
      (secondThird : Equivalent second third) : Equivalent first third

/-- Every elementary Reidemeister move preserves the exact link component count. -/
theorem Move.componentCount_eq {first second : LinkDiagram} (move : Move first second) :
    first.componentCount = second.componentCount := by
  cases move with
  | iso h => exact h.componentCount_eq
  | r1Edge e s => exact (addCurlOnEdge_componentCount first e s).symm
  | r1Circle hPos s => exact (addCurlOnCircle_componentCount first hPos s).symm
  | r2Edges e₁ e₂ hNe s ap => exact (addBigon_componentCount first e₁ e₂ hNe s ap).symm
  | r2Circles hTwo s => exact (addBigonTwoCircles_componentCount first hTwo s).symm
  | r3 cfg => exact (slideR3_componentCount first cfg).symm

/-- Reidemeister equivalence preserves the exact link component count. -/
theorem Equivalent.componentCount_eq {first second : LinkDiagram} (equiv : Equivalent first second) :
    first.componentCount = second.componentCount := by
  induction equiv with
  | refl _ => rfl
  | step move => exact move.componentCount_eq
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Reidemeister equivalence preserves knothood (`componentCount = 1`). -/
theorem Equivalent.isKnot_iff {first second : LinkDiagram} (equiv : Equivalent first second) :
    first.IsKnot ↔ second.IsKnot := by
  have hEq := equiv.componentCount_eq
  unfold LinkDiagram.IsKnot
  exact ⟨fun h => hEq.symm.trans h, fun h => hEq.trans h⟩

/-! ## Congruence of Reidemeister equivalence under `addCircle` and `disjointUnion` -/

/-- Lift an elementary Reidemeister move through adding one disjoint trivial circle. -/
theorem Move.addCircle {first second : LinkDiagram} (move : Move first second) :
    Move first.addCircle second.addCircle := by
  cases move with
  | iso h =>
      refine Move.iso
        { crossingPerm := h.crossingPerm
          trivialCirclesEq := congrArg (· + 1) h.trivialCirclesEq
          signsEq := h.signsEq
          glueComm := h.glueComm }
  | r1Edge e s =>
      exact Move.r1Edge first.addCircle e s
  | r1Circle hPos s =>
      have hPos' : 0 < first.addCircle.trivialCircles := by
        change 0 < first.trivialCircles + 1; omega0
      have hEq : (addCurlOnCircle first hPos s).addCircle =
          addCurlOnCircle first.addCircle hPos' s := by
        unfold addCurlOnCircle LinkDiagram.addCircle
        dsimp only
        have hSub : first.trivialCircles - 1 + 1 = first.trivialCircles + 1 - 1 := by omega0
        rw [hSub]
      rw [hEq]
      exact Move.r1Circle first.addCircle hPos' s
  | r2Edges e₁ e₂ hNe s ap =>
      exact Move.r2Edges first.addCircle e₁ e₂ hNe s ap
  | r2Circles hTwo s =>
      have hTwo' : 2 ≤ first.addCircle.trivialCircles := by
        change 2 ≤ first.trivialCircles + 1; omega0
      have hEq : (addBigonTwoCircles first hTwo s).addCircle =
          addBigonTwoCircles first.addCircle hTwo' s := by
        unfold addBigonTwoCircles LinkDiagram.addCircle
        dsimp only
        have hSub : first.trivialCircles - 2 + 1 = first.trivialCircles + 1 - 2 := by omega0
        rw [hSub]
      rw [hEq]
      exact Move.r2Circles first.addCircle hTwo' s
  | r3 cfg =>
      let cfg' : R3Config first.addCircle :=
        { a := cfg.a, b := cfg.b, c := cfg.c
          sign := cfg.sign
          laws :=
            { hab := cfg.laws.hab, hac := cfg.laws.hac, hbc := cfg.laws.hbc
              signA := cfg.laws.signA, signB := cfg.laws.signB, signC := cfg.laws.signC
              edgeAB := cfg.laws.edgeAB, edgeAC := cfg.laws.edgeAC, edgeBC := cfg.laws.edgeBC } }
      exact Move.r3 first.addCircle cfg'

/-- Reidemeister equivalence is a congruence with respect to `LinkDiagram.addCircle`. -/
theorem Equivalent.addCircle {first second : LinkDiagram} (equiv : Equivalent first second) :
    Equivalent first.addCircle second.addCircle := by
  induction equiv with
  | refl D => exact Equivalent.refl D.addCircle
  | step m => exact Equivalent.step m.addCircle
  | symm _ ih => exact Equivalent.symm ih
  | trans _ _ ih₁ ih₂ => exact Equivalent.trans ih₁ ih₂

/-- Crossing-index bijection moving `d` freshly appended crossings past a block of `cE` crossings:
`[0 .. c₁-1] ↦ [0 .. c₁-1]`, `[c₁ .. c₁+cE-1] ↦ [c₁+d .. c₁+d+cE-1]`,
`[c₁+cE .. c₁+cE+d-1] ↦ [c₁ .. c₁+d-1]`. -/
private def insertAtPerm (c₁ cE d : Nat) : Bijection ((c₁ + cE) + d) ((c₁ + d) + cE) where
  forward i :=
    if h1 : i.val < c₁ then ⟨i.val, by omega0⟩
    else if h2 : i.val < c₁ + cE then ⟨i.val + d, by omega0⟩
    else ⟨i.val - cE, by have := i.isLt; omega0⟩
  backward j :=
    if h1 : j.val < c₁ then ⟨j.val, by omega0⟩
    else if h2 : j.val < c₁ + d then ⟨j.val + cE, by omega0⟩
    else ⟨j.val - d, by have := j.isLt; omega0⟩
  backward_forward i := by
    by_cases h1 : i.val < c₁
    · rw [dite_eq_left h1, dite_eq_left h1]
    · rw [dite_eq_right h1]
      by_cases h2 : i.val < c₁ + cE
      · rw [dite_eq_left h2]
        have hN1 : ¬ (i.val + d < c₁) := by omega0
        have hN2 : ¬ (i.val + d < c₁ + d) := by omega0
        rw [dite_eq_right hN1, dite_eq_right hN2]
        exact Fin.ext (by change i.val + d - d = i.val; omega0)
      · rw [dite_eq_right h2]
        have hN1 : ¬ (i.val - cE < c₁) := by omega0
        have hY2 : i.val - cE < c₁ + d := by have := i.isLt; omega0
        rw [dite_eq_right hN1, dite_eq_left hY2]
        exact Fin.ext (by change i.val - cE + cE = i.val; omega0)
  forward_backward j := by
    by_cases h1 : j.val < c₁
    · rw [dite_eq_left h1, dite_eq_left h1]
    · rw [dite_eq_right h1]
      by_cases h2 : j.val < c₁ + d
      · rw [dite_eq_left h2]
        have hN1 : ¬ (j.val + cE < c₁) := by omega0
        have hN2 : ¬ (j.val + cE < c₁ + cE) := by omega0
        rw [dite_eq_right hN1, dite_eq_right hN2]
        exact Fin.ext (by change j.val + cE - cE = j.val; omega0)
      · rw [dite_eq_right h2]
        have hN1 : ¬ (j.val - d < c₁) := by omega0
        have hY2 : j.val - d < c₁ + cE := by have := j.isLt; omega0
        rw [dite_eq_right hN1, dite_eq_left hY2]
        exact Fin.ext (by change j.val - d + d = j.val; omega0)

private theorem lift_insertAtPerm_low {c₁ cE d : Nat}
    (p : Fin (2 * ((c₁ + cE) + d))) (h : p.val < 2 * c₁) :
    ((LinkDiagram.liftCrossingBijection (insertAtPerm c₁ cE d)).forward p).val = p.val := by
  have hDiv : p.val / 2 < c₁ := div_lt_of_lt_mul_direct h
  have hDM := Data.Nat.Division.mod_add_div p.val 2
  change 2 * ((if h1 : p.val / 2 < c₁ then (⟨p.val / 2, by omega0⟩ : Fin ((c₁ + d) + cE)) else _)).val +
      p.val % 2 = p.val
  rw [dite_eq_left hDiv]
  change 2 * (p.val / 2) + p.val % 2 = p.val
  omega0

private theorem lift_insertAtPerm_mid {c₁ cE d : Nat}
    (p : Fin (2 * ((c₁ + cE) + d))) (h1 : ¬ (p.val < 2 * c₁)) (h2 : p.val < 2 * (c₁ + cE)) :
    ((LinkDiagram.liftCrossingBijection (insertAtPerm c₁ cE d)).forward p).val = p.val + 2 * d := by
  have hDM := Data.Nat.Division.mod_add_div p.val 2
  have hN1 : ¬ (p.val / 2 < c₁) := by omega0
  have hY2 : p.val / 2 < c₁ + cE := div_lt_of_lt_mul_direct h2
  change 2 * ((if hA : p.val / 2 < c₁ then _ else
      if hB : p.val / 2 < c₁ + cE then (⟨p.val / 2 + d, by omega0⟩ : Fin ((c₁ + d) + cE)) else _)).val +
      p.val % 2 = p.val + 2 * d
  rw [dite_eq_right hN1, dite_eq_left hY2]
  change 2 * (p.val / 2 + d) + p.val % 2 = p.val + 2 * d
  omega0

private theorem lift_insertAtPerm_high {c₁ cE d : Nat}
    (p : Fin (2 * ((c₁ + cE) + d))) (h2 : ¬ (p.val < 2 * (c₁ + cE))) :
    ((LinkDiagram.liftCrossingBijection (insertAtPerm c₁ cE d)).forward p).val = p.val - 2 * cE := by
  have hDM := Data.Nat.Division.mod_add_div p.val 2
  have hN1 : ¬ (p.val / 2 < c₁) := by omega0
  have hN2 : ¬ (p.val / 2 < c₁ + cE) := by omega0
  change 2 * ((if hA : p.val / 2 < c₁ then _ else
      if hB : p.val / 2 < c₁ + cE then _ else
      (⟨p.val / 2 - cE, by have := p.isLt; omega0⟩ : Fin ((c₁ + d) + cE)))).val +
      p.val % 2 = p.val - 2 * cE
  rw [dite_eq_right hN1, dite_eq_right hN2]
  change 2 * (p.val / 2 - cE) + p.val % 2 = p.val - 2 * cE
  omega0

private def bijectionSumHet {n₁ n₂ m : Nat} (a : Bijection n₁ n₂) (b : Bijection m m) :
    Bijection (n₁ + m) (n₂ + m) where
  forward i :=
    if h : i.val < n₁ then
      ⟨(a.forward ⟨i.val, h⟩).val, by have := (a.forward ⟨i.val, h⟩).isLt; omega0⟩
    else
      ⟨n₂ + (b.forward ⟨i.val - n₁, by have := i.isLt; omega0⟩).val,
        by have := (b.forward ⟨i.val - n₁, by have := i.isLt; omega0⟩).isLt; omega0⟩
  backward j :=
    if h : j.val < n₂ then
      ⟨(a.backward ⟨j.val, h⟩).val, by have := (a.backward ⟨j.val, h⟩).isLt; omega0⟩
    else
      ⟨n₁ + (b.backward ⟨j.val - n₂, by have := j.isLt; omega0⟩).val,
        by have := (b.backward ⟨j.val - n₂, by have := j.isLt; omega0⟩).isLt; omega0⟩
  backward_forward i := by
    by_cases h : i.val < n₁
    · rw [dite_eq_left h]
      have hF := (a.forward ⟨i.val, h⟩).isLt
      rw [dite_eq_left hF]
      exact Fin.ext (by change (a.backward (a.forward ⟨i.val, h⟩)).val = i.val; rw [a.backward_forward])
    · rw [dite_eq_right h]
      let x : Fin m := ⟨i.val - n₁, by have := i.isLt; omega0⟩
      have hNot : ¬ (n₂ + (b.forward x).val < n₂) := by omega0
      rw [dite_eq_right hNot]
      have hSub : (⟨n₂ + (b.forward x).val - n₂, by have := (b.forward x).isLt; omega0⟩ : Fin m) =
          b.forward x := Fin.ext (by change n₂ + (b.forward x).val - n₂ = (b.forward x).val; omega0)
      apply Fin.ext
      change n₁ + (b.backward _).val = i.val
      rw [hSub, b.backward_forward]
      change n₁ + (i.val - n₁) = i.val
      omega0
  forward_backward j := by
    by_cases h : j.val < n₂
    · rw [dite_eq_left h]
      have hB := (a.backward ⟨j.val, h⟩).isLt
      rw [dite_eq_left hB]
      exact Fin.ext (by change (a.forward (a.backward ⟨j.val, h⟩)).val = j.val; rw [a.forward_backward])
    · rw [dite_eq_right h]
      let y : Fin m := ⟨j.val - n₂, by have := j.isLt; omega0⟩
      have hNot : ¬ (n₁ + (b.backward y).val < n₁) := by omega0
      rw [dite_eq_right hNot]
      have hSub : (⟨n₁ + (b.backward y).val - n₁, by have := (b.backward y).isLt; omega0⟩ : Fin m) =
          b.backward y := Fin.ext (by change n₁ + (b.backward y).val - n₁ = (b.backward y).val; omega0)
      apply Fin.ext
      change n₂ + (b.forward _).val = j.val
      rw [hSub, b.forward_backward]
      change n₂ + (j.val - n₂) = j.val
      omega0

private theorem disjointUnion_glue_left (A B : LinkDiagram)
    (p : Fin (2 * (LinkDiagram.disjointUnion A B).crossings)) (hp : p.val < 2 * A.crossings) :
    ((LinkDiagram.disjointUnion A B).glue.forward p).val = (A.glue.forward ⟨p.val, hp⟩).val := by
  have hLt : p.val < 2 * (A.crossings + B.crossings) := p.isLt
  change (bijectionSumFwd A.glue B.glue ⟨p.val, by omega0⟩).val = (A.glue.forward ⟨p.val, hp⟩).val
  unfold bijectionSumFwd
  rw [dite_eq_left hp]

private theorem disjointUnion_glue_right (A B : LinkDiagram)
    (p : Fin (2 * (LinkDiagram.disjointUnion A B).crossings)) (hp : ¬ (p.val < 2 * A.crossings)) :
    ((LinkDiagram.disjointUnion A B).glue.forward p).val =
      2 * A.crossings + (B.glue.forward ⟨p.val - 2 * A.crossings,
        by have h := p.isLt; change p.val < 2 * (A.crossings + B.crossings) at h; omega0⟩).val := by
  have hLt : p.val < 2 * (A.crossings + B.crossings) := p.isLt
  change (bijectionSumFwd A.glue B.glue ⟨p.val, by omega0⟩).val = _
  unfold bijectionSumFwd
  rw [dite_eq_right hp]

private theorem spliceTwoFwd_val {n : Nat} (b : Bijection n n) (e : Fin n) (p : Fin (n + 2)) :
    (spliceTwoFwd b e p).val =
      if h : p.val < n then
        if p.val = e.val then n else (b.forward ⟨p.val, h⟩).val
      else if p.val = n then n + 1
      else (b.forward e).val := by
  unfold spliceTwoFwd
  by_cases h1 : p.val < n
  · rw [dite_eq_left h1, dite_eq_left h1]
    by_cases h2 : p.val = e.val
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : p.val = n
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]

private theorem bigonReorder_val (c : Nat) (ap : Bool) (p : Fin (2 * (c + 2))) :
    ((bigonReorder c ap).forward p).val =
      if p.val < 2 * c then p.val
      else 2 * c + ((bigonPerm4 ap).forward ⟨p.val - 2 * c, by have := p.isLt; omega0⟩).val := by
  change (bijectionSumFwd (identity (2 * c)) (bigonPerm4 ap) ⟨p.val, by have := p.isLt; omega0⟩).val = _
  unfold bijectionSumFwd
  by_cases h : p.val < 2 * c
  · rw [dite_eq_left h, ite_eq_left h]; rfl
  · rw [dite_eq_right h, ite_eq_right h]

private theorem bigonReorder_bwd_val (c : Nat) (ap : Bool) (p : Fin (2 * (c + 2))) :
    ((bigonReorder c ap).backward p).val =
      if p.val < 2 * c then p.val
      else 2 * c + ((bigonPerm4 ap).backward ⟨p.val - 2 * c, by have := p.isLt; omega0⟩).val := by
  change (bijectionSumBwd (identity (2 * c)) (bigonPerm4 ap) ⟨p.val, by have := p.isLt; omega0⟩).val = _
  unfold bijectionSumBwd
  by_cases h : p.val < 2 * c
  · rw [dite_eq_left h, ite_eq_left h]; rfl
  · rw [dite_eq_right h, ite_eq_right h]

private theorem r2Edges_disjointUnion_glue_aux (first other : LinkDiagram)
    (e₁ e₂ : Fin (2 * first.crossings)) (hNe12 : e₂.val ≠ e₁.val)
    (s : CrossingSign) (ap : Bool)
    (p : Fin (2 * (addBigon (LinkDiagram.disjointUnion first other)
      ⟨e₁.val, by have := e₁.isLt; change e₁.val < 2 * (first.crossings + other.crossings); omega0⟩
      ⟨e₂.val, by have := e₂.isLt; change e₂.val < 2 * (first.crossings + other.crossings); omega0⟩
      (fun h => hNe12 (congrArg
        (fun x : Fin (2 * (LinkDiagram.disjointUnion first other).crossings) => x.val) h).symm)
      s ap).crossings)) :
    (LinkDiagram.disjointUnion
        (addBigon first e₁ e₂ (fun h => hNe12 (congrArg Fin.val h).symm) s ap) other).glue.forward
      ((LinkDiagram.liftCrossingBijection
        (insertAtPerm first.crossings other.crossings 2)).forward p) =
    (LinkDiagram.liftCrossingBijection
        (insertAtPerm first.crossings other.crossings 2)).forward
      ((addBigon (LinkDiagram.disjointUnion first other)
        ⟨e₁.val, by have := e₁.isLt; change e₁.val < 2 * (first.crossings + other.crossings); omega0⟩
        ⟨e₂.val, by have := e₂.isLt; change e₂.val < 2 * (first.crossings + other.crossings); omega0⟩
        (fun h => hNe12 (congrArg
          (fun x : Fin (2 * (LinkDiagram.disjointUnion first other).crossings) => x.val) h).symm)
        s ap).glue.forward p) := by
  let c₁ := first.crossings
  let cE := other.crossings
  let e₁' : Fin (2 * (LinkDiagram.disjointUnion first other).crossings) :=
    ⟨e₁.val, by have := e₁.isLt; change e₁.val < 2 * (c₁ + cE); omega0⟩
  let e₂' : Fin (2 * (LinkDiagram.disjointUnion first other).crossings) :=
    ⟨e₂.val, by have := e₂.isLt; change e₂.val < 2 * (c₁ + cE); omega0⟩
  let nBig := (LinkDiagram.disjointUnion first other).crossings
  have hNBig : nBig = c₁ + cE := rfl
  let perm := insertAtPerm c₁ cE 2
  let liftP := (LinkDiagram.liftCrossingBijection perm).forward
  let castBig (q : Fin (2 * nBig + 2 + 2)) : Fin (2 * ((c₁ + cE) + 2)) :=
    ⟨q.val, by have := q.isLt; change q.val < 2 * (c₁ + cE) + 2 + 2 at this; omega0⟩
  let liftBig (q : Fin (2 * nBig + 2 + 2)) : Fin (2 * ((c₁ + 2) + cE)) := liftP (castBig q)
  let rBig := bigonReorder nBig ap
  let rSmall := bigonReorder c₁ ap
  let s1Big := spliceTwo (LinkDiagram.disjointUnion first other).glue e₁'
  let s2Big := spliceTwo s1Big
    ⟨e₂'.val, by have := e₂.isLt; change e₂.val < 2 * (c₁ + cE) + 2; omega0⟩
  let s1Sm := spliceTwo first.glue e₁
  let s2Sm := spliceTwo s1Sm ⟨e₂.val, by have := e₂.isLt; omega0⟩
  have hLPVal : ∀ q : Fin (2 * nBig + 2 + 2),
      (liftBig q).val =
        if q.val < 2 * c₁ then q.val
        else if q.val < 2 * (c₁ + cE) then q.val + 4
        else q.val - 2 * cE := fun q => by
    by_cases h1 : q.val < 2 * c₁
    · rw [ite_eq_left h1]; exact lift_insertAtPerm_low (castBig q) h1
    · rw [ite_eq_right h1]
      by_cases h2 : q.val < 2 * (c₁ + cE)
      · rw [ite_eq_left h2]; exact lift_insertAtPerm_mid (castBig q) h1 h2
      · rw [ite_eq_right h2]; exact lift_insertAtPerm_high (castBig q) h2
  have hS2Comm : ∀ q : Fin (2 * nBig + 2 + 2),
      (liftBig (s2Big.forward q)).val =
        if h1 : q.val < 2 * c₁ then
          (s2Sm.forward ⟨q.val, by omega0⟩).val
        else if h2 : q.val < 2 * (c₁ + cE) then
          2 * (c₁ + 2) + (other.glue.forward ⟨q.val - 2 * c₁, by omega0⟩).val
        else
          (s2Sm.forward ⟨q.val - 2 * cE, by
            have := q.isLt; change q.val < 2 * (c₁ + cE) + 2 + 2 at this; omega0⟩).val := fun q => by
    have hqLt : q.val < 2 * (c₁ + cE) + 2 + 2 := q.isLt
    have he2Lt : e₂.val < 2 * nBig + 2 := by have := e₂.isLt; change e₂.val < 2 * (c₁ + cE) + 2; omega0
    have hStepB : (s2Big.forward q).val =
        if h : q.val < 2 * nBig + 2 then
          if q.val = e₂.val then 2 * (c₁ + cE) + 2
          else (s1Big.forward ⟨q.val, h⟩).val
        else if q.val = 2 * (c₁ + cE) + 2 then 2 * (c₁ + cE) + 3
        else (s1Big.forward ⟨e₂.val, he2Lt⟩).val :=
      spliceTwoFwd_val s1Big ⟨e₂'.val, he2Lt⟩ q
    have hS1B : ∀ r : Fin (2 * nBig + 2),
        (s1Big.forward r).val =
          if h : r.val < 2 * nBig then
            if r.val = e₁.val then 2 * (c₁ + cE)
            else ((LinkDiagram.disjointUnion first other).glue.forward ⟨r.val, h⟩).val
          else if r.val = 2 * (c₁ + cE) then 2 * (c₁ + cE) + 1
          else ((LinkDiagram.disjointUnion first other).glue.forward e₁').val :=
      fun r => spliceTwoFwd_val (LinkDiagram.disjointUnion first other).glue e₁' r
    by_cases h1 : q.val < 2 * c₁
    · rw [dite_eq_left h1]
      have hSmStep := spliceTwoFwd_val s1Sm ⟨e₂.val, by have := e₂.isLt; omega0⟩ ⟨q.val, by omega0⟩
      change (liftBig (s2Big.forward q)).val = (spliceTwoFwd s1Sm ⟨e₂.val, _⟩ ⟨q.val, by omega0⟩).val
      rw [hSmStep]
      have hqSm : q.val < 2 * c₁ + 2 := by omega0
      have hqBg : q.val < 2 * nBig + 2 := by change q.val < 2 * (c₁ + cE) + 2; omega0
      rw [dite_eq_left hqSm]
      rw [dite_eq_left hqBg] at hStepB
      by_cases he2 : q.val = e₂.val
      · rw [ite_eq_left he2]
        rw [ite_eq_left he2] at hStepB
        rw [hLPVal, ite_eq_right (by rw [hStepB]; omega0),
            ite_eq_right (by rw [hStepB]; omega0), hStepB]
        omega0
      · rw [ite_eq_right he2]
        rw [ite_eq_right he2] at hStepB
        have hS1Bg := hS1B ⟨q.val, hqBg⟩
        have hqN : q.val < 2 * nBig := by change q.val < 2 * (c₁ + cE); omega0
        rw [dite_eq_left hqN] at hS1Bg
        rw [hS1Bg] at hStepB
        have hS1Sm := spliceTwoFwd_val first.glue e₁ ⟨q.val, hqSm⟩
        rw [dite_eq_left h1] at hS1Sm
        change (liftBig (s2Big.forward q)).val = (spliceTwoFwd first.glue e₁ ⟨q.val, hqSm⟩).val
        rw [hS1Sm]
        by_cases he1 : q.val = e₁.val
        · rw [ite_eq_left he1]
          rw [ite_eq_left he1] at hStepB
          rw [hLPVal, ite_eq_right (by rw [hStepB]; omega0),
              ite_eq_right (by rw [hStepB]; omega0), hStepB]
          omega0
        · rw [ite_eq_right he1]
          rw [ite_eq_right he1] at hStepB
          rw [disjointUnion_glue_left first other ⟨q.val, hqN⟩ h1] at hStepB
          have hLtOut : (s2Big.forward q).val < 2 * c₁ := by
            rw [hStepB]; exact (first.glue.forward ⟨q.val, h1⟩).isLt
          rw [hLPVal, ite_eq_left hLtOut, hStepB]
    · rw [dite_eq_right h1]
      by_cases h2 : q.val < 2 * (c₁ + cE)
      · rw [dite_eq_left h2]
        have hqBg : q.val < 2 * nBig + 2 := by change q.val < 2 * (c₁ + cE) + 2; omega0
        have hqN : q.val < 2 * nBig := h2
        have hNe2 : q.val ≠ e₂.val := by have := e₂.isLt; omega0
        have hNe1 : q.val ≠ e₁.val := by have := e₁.isLt; omega0
        have hS1Bg := hS1B ⟨q.val, hqBg⟩
        rw [dite_eq_left hqN, ite_eq_right hNe1,
            disjointUnion_glue_right first other ⟨q.val, hqN⟩ h1] at hS1Bg
        rw [dite_eq_left hqBg, ite_eq_right hNe2, hS1Bg] at hStepB
        have hR1 : ¬ ((s2Big.forward q).val < 2 * c₁) := by rw [hStepB]; omega0
        have hR2 : (s2Big.forward q).val < 2 * (c₁ + cE) := by
          rw [hStepB]; have := (other.glue.forward ⟨q.val - 2 * c₁, by omega0⟩).isLt; omega0
        have hStepB' : (s2Big.forward q).val =
            2 * c₁ + (other.glue.forward ⟨q.val - 2 * c₁, by omega0⟩).val := hStepB
        rw [hLPVal, ite_eq_right hR1, ite_eq_left hR2, hStepB']; omega0
      · rw [dite_eq_right h2]
        have hSmStep := spliceTwoFwd_val s1Sm ⟨e₂.val, by have := e₂.isLt; omega0⟩
          ⟨q.val - 2 * cE, by omega0⟩
        change (liftBig (s2Big.forward q)).val =
          (spliceTwoFwd s1Sm ⟨e₂.val, _⟩ ⟨q.val - 2 * cE, by omega0⟩).val
        rw [hSmStep]
        by_cases hLow : q.val < 2 * nBig + 2
        · have hLow' : q.val < 2 * (c₁ + cE) + 2 := hLow
          have hLowS : q.val - 2 * cE < 2 * c₁ + 2 := by omega0
          have hNe2B : q.val ≠ e₂.val := by have := e₂.isLt; omega0
          have hNe2S : q.val - 2 * cE ≠ e₂.val := by have := e₂.isLt; omega0
          rw [dite_eq_left hLowS, ite_eq_right hNe2S]
          have hS1Sm := spliceTwoFwd_val first.glue e₁ ⟨q.val - 2 * cE, hLowS⟩
          rw [dite_eq_right (by omega0 : ¬ (q.val - 2 * cE < 2 * c₁))] at hS1Sm
          change (liftBig (s2Big.forward q)).val =
            (spliceTwoFwd first.glue e₁ ⟨q.val - 2 * cE, hLowS⟩).val
          rw [hS1Sm]
          have hS1Bg := hS1B ⟨q.val, hLow⟩
          have hNotN : ¬ (q.val < 2 * nBig) := h2
          rw [dite_eq_right hNotN] at hS1Bg
          rw [dite_eq_left hLow, ite_eq_right hNe2B, hS1Bg] at hStepB
          by_cases h0 : q.val = 2 * (c₁ + cE)
          · have h0S : q.val - 2 * cE = 2 * c₁ := by omega0
            rw [ite_eq_left h0S]
            rw [ite_eq_left h0] at hStepB
            rw [hLPVal, ite_eq_right (by rw [hStepB]; omega0),
                ite_eq_right (by rw [hStepB]; omega0), hStepB]; omega0
          · have h0S : q.val - 2 * cE ≠ 2 * c₁ := by omega0
            rw [ite_eq_right h0S]
            rw [ite_eq_right h0, disjointUnion_glue_left first other e₁' e₁.isLt] at hStepB
            have hLtOut : (s2Big.forward q).val < 2 * c₁ := by
              rw [hStepB]; exact (first.glue.forward e₁).isLt
            rw [hLPVal, ite_eq_left hLtOut, hStepB]
        · have hLow' : ¬ (q.val < 2 * (c₁ + cE) + 2) := hLow
          have hLowS : ¬ (q.val - 2 * cE < 2 * c₁ + 2) := by omega0
          rw [dite_eq_right hLowS]
          rw [dite_eq_right hLow] at hStepB
          by_cases h2' : q.val = 2 * (c₁ + cE) + 2
          · have h2S : q.val - 2 * cE = 2 * c₁ + 2 := by omega0
            rw [ite_eq_left h2S]
            rw [ite_eq_left h2'] at hStepB
            rw [hLPVal, ite_eq_right (by rw [hStepB]; omega0),
                ite_eq_right (by rw [hStepB]; omega0), hStepB]; omega0
          · have h2S : q.val - 2 * cE ≠ 2 * c₁ + 2 := by omega0
            rw [ite_eq_right h2S]
            rw [ite_eq_right h2'] at hStepB
            have he2N : e₂.val < 2 * nBig := by have := e₂.isLt; change e₂.val < 2 * (c₁ + cE); omega0
            have hS1Bg := hS1B ⟨e₂.val, he2Lt⟩
            rw [dite_eq_left he2N, ite_eq_right hNe12,
                disjointUnion_glue_left first other ⟨e₂.val, he2N⟩ e₂.isLt] at hS1Bg
            rw [hS1Bg] at hStepB
            have hS1Sm := spliceTwoFwd_val first.glue e₁ ⟨e₂.val, by have := e₂.isLt; omega0⟩
            rw [dite_eq_left e₂.isLt, ite_eq_right hNe12] at hS1Sm
            change (liftBig (s2Big.forward q)).val =
              (spliceTwoFwd first.glue e₁ ⟨e₂.val, by have := e₂.isLt; omega0⟩).val
            rw [hS1Sm]
            have hLtOut : (s2Big.forward q).val < 2 * c₁ := by
              rw [hStepB]; exact (first.glue.forward e₂).isLt
            rw [hLPVal, ite_eq_left hLtOut, hStepB]
  have hpLt : p.val < 2 * ((c₁ + cE) + 2) := p.isLt
  let pC : Fin (2 * ((c₁ + cE) + 2)) := ⟨p.val, hpLt⟩
  let pB : Fin (2 * nBig + 2 + 2) := ⟨p.val, by change p.val < 2 * (c₁ + cE) + 2 + 2; omega0⟩
  let pR : Fin (2 * (nBig + 2)) := ⟨p.val, by change p.val < 2 * ((c₁ + cE) + 2); omega0⟩
  apply Fin.ext
  have hBwdP : (rBig.backward pR).val =
      if p.val < 2 * (c₁ + cE) then p.val
      else 2 * (c₁ + cE) + ((bigonPerm4 ap).backward ⟨p.val - 2 * (c₁ + cE), by omega0⟩).val :=
    bigonReorder_bwd_val nBig ap pR
  by_cases h1 : p.val < 2 * c₁
  · have hLP : (liftP pC).val = p.val := lift_insertAtPerm_low pC h1
    have hLPLt : (liftP pC).val < 2 * (addBigon first e₁ e₂
        (fun h => hNe12 (congrArg Fin.val h).symm) s ap).crossings := by
      rw [hLP]; change p.val < 2 * (c₁ + 2); omega0
    refine (disjointUnion_glue_left (addBigon first e₁ e₂
        (fun h => hNe12 (congrArg Fin.val h).symm) s ap) other _ hLPLt).trans ?_
    change (rSmall.forward (s2Sm.forward (rSmall.backward ⟨(liftP pC).val, hLPLt⟩))).val =
      (liftP (castBig (rBig.forward (s2Big.forward (rBig.backward pR))))).val
    have hRB1 : (rSmall.backward ⟨(liftP pC).val, hLPLt⟩).val = p.val := by
      rw [bigonReorder_bwd_val, ite_eq_left (by rw [hLP]; exact h1), hLP]
    have hRB2 : (rBig.backward pR).val = p.val := by
      rw [hBwdP, ite_eq_left (by omega0)]
    have hMidSm : s2Sm.forward (rSmall.backward ⟨(liftP pC).val, hLPLt⟩) =
        s2Sm.forward ⟨p.val, by omega0⟩ := congrArg s2Sm.forward (Fin.ext hRB1)
    have hMidBg : s2Big.forward (rBig.backward pR) = s2Big.forward pB :=
      congrArg s2Big.forward (Fin.ext hRB2)
    rw [hMidSm, hMidBg]
    have hComm := hS2Comm pB
    rw [dite_eq_left h1] at hComm
    let x := s2Big.forward pB
    have hxVal : (liftBig x).val = (s2Sm.forward ⟨p.val, by omega0⟩).val := hComm
    rw [bigonReorder_val c₁ ap]
    by_cases hx1 : x.val < 2 * c₁
    · have hLx : (liftBig x).val = x.val := lift_insertAtPerm_low (castBig x) hx1
      have hSmLt : (s2Sm.forward ⟨p.val, by omega0⟩).val < 2 * c₁ := by rw [← hxVal, hLx]; exact hx1
      rw [ite_eq_left hSmLt, ← hxVal, hLx]
      have hRF : (rBig.forward x).val = x.val := by
        rw [bigonReorder_val nBig ap, ite_eq_left (by change x.val < 2 * (c₁ + cE); omega0)]
      have hRFLt : (rBig.forward x).val < 2 * c₁ := by rw [hRF]; exact hx1
      exact ((lift_insertAtPerm_low (castBig (rBig.forward x)) hRFLt).trans hRF).symm
    · have hNotMid : ¬ (x.val < 2 * (c₁ + cE)) := by
        intro hM
        have hLx : (liftBig x).val = x.val + 4 := lift_insertAtPerm_mid (castBig x) hx1 hM
        have hSmLt := (s2Sm.forward ⟨p.val, by omega0⟩).isLt
        rw [← hxVal, hLx] at hSmLt; omega0
      have hLx : (liftBig x).val = x.val - 2 * cE := lift_insertAtPerm_high (castBig x) hNotMid
      have hSmGe : ¬ ((s2Sm.forward ⟨p.val, by omega0⟩).val < 2 * c₁) := by
        rw [← hxVal, hLx]; omega0
      rw [ite_eq_right hSmGe]
      have hRF := bigonReorder_val nBig ap x
      have hNotMid' : ¬ (x.val < 2 * nBig) := hNotMid
      rw [ite_eq_right hNotMid'] at hRF
      have hRFGe : ¬ ((rBig.forward x).val < 2 * (c₁ + cE)) := by rw [hRF]; omega0
      have hRFH : (liftBig (rBig.forward x)).val = (rBig.forward x).val - 2 * cE :=
        lift_insertAtPerm_high (castBig (rBig.forward x)) hRFGe
      change 2 * c₁ + ((bigonPerm4 ap).forward _).val = (liftBig (rBig.forward x)).val
      rw [hRFH, hRF]
      have hIdxEq : (⟨(s2Sm.forward ⟨p.val, by omega0⟩).val - 2 * c₁, by
          have := (s2Sm.forward ⟨p.val, by omega0⟩).isLt; omega0⟩ : Fin 4) =
          ⟨x.val - 2 * nBig, by
            have := x.isLt; change x.val < 2 * (c₁ + cE) + 2 + 2 at this; omega0⟩ :=
        Fin.ext (by change (s2Sm.forward ⟨p.val, by omega0⟩).val - 2 * c₁ = x.val - 2 * nBig
                    rw [← hxVal, hLx]; omega0)
      rw [hIdxEq]; omega0
  · by_cases h2 : p.val < 2 * (c₁ + cE)
    · have hLP : (liftP pC).val = p.val + 4 := lift_insertAtPerm_mid pC h1 h2
      have hLPGe : ¬ ((liftP pC).val < 2 * (addBigon first e₁ e₂
          (fun h => hNe12 (congrArg Fin.val h).symm) s ap).crossings) := by
        rw [hLP]; change ¬ (p.val + 4 < 2 * (c₁ + 2)); omega0
      refine (disjointUnion_glue_right (addBigon first e₁ e₂
          (fun h => hNe12 (congrArg Fin.val h).symm) s ap) other _ hLPGe).trans ?_
      have hSubP : (⟨(liftP pC).val - 2 * (addBigon first e₁ e₂
          (fun h => hNe12 (congrArg Fin.val h).symm) s ap).crossings, by
          have := (liftP pC).isLt
          change (liftP pC).val < 2 * ((c₁ + 2) + cE) at this
          change (liftP pC).val - 2 * (c₁ + 2) < 2 * cE
          omega0⟩ : Fin (2 * cE)) = ⟨p.val - 2 * c₁, by omega0⟩ :=
        Fin.ext (by change (liftP pC).val - 2 * (c₁ + 2) = p.val - 2 * c₁; rw [hLP]; omega0)
      change 2 * (c₁ + 2) + (other.glue.forward _).val =
        (liftBig (rBig.forward (s2Big.forward (rBig.backward pR)))).val
      rw [hSubP]
      have hRB2 : (rBig.backward pR).val = p.val := by rw [hBwdP, ite_eq_left h2]
      have hMidBg : s2Big.forward (rBig.backward pR) = s2Big.forward pB :=
        congrArg s2Big.forward (Fin.ext hRB2)
      rw [hMidBg]
      have hComm := hS2Comm pB
      rw [dite_eq_right h1, dite_eq_left h2] at hComm
      let x := s2Big.forward pB
      have hxMid : ¬ (x.val < 2 * c₁) ∧ x.val < 2 * (c₁ + cE) := by
        by_cases hx1 : x.val < 2 * c₁
        · have hLx : (liftBig x).val = x.val := lift_insertAtPerm_low (castBig x) hx1
          rw [hLx] at hComm
          exact False.elim (by omega0)
        · by_cases hx2 : x.val < 2 * (c₁ + cE)
          · exact ⟨hx1, hx2⟩
          · have hLx : (liftBig x).val = x.val - 2 * cE := lift_insertAtPerm_high (castBig x) hx2
            rw [hLx] at hComm
            have hxLt : x.val < 2 * (c₁ + cE) + 2 + 2 := x.isLt
            exact False.elim (by omega0)
      have hRF : (rBig.forward x).val = x.val := by
        rw [bigonReorder_val nBig ap, ite_eq_left (by exact hxMid.2 : x.val < 2 * nBig)]
      have hRF1 : ¬ ((rBig.forward x).val < 2 * c₁) := by rw [hRF]; exact hxMid.1
      have hRF2 : (rBig.forward x).val < 2 * (c₁ + cE) := by rw [hRF]; exact hxMid.2
      rw [hLPVal, ite_eq_right hRF1, ite_eq_left hRF2, hRF]
      have hLx : (liftBig x).val = x.val + 4 := lift_insertAtPerm_mid (castBig x) hxMid.1 hxMid.2
      exact hComm.symm.trans hLx
    · have hLP : (liftP pC).val = p.val - 2 * cE := lift_insertAtPerm_high pC h2
      have hLPLt : (liftP pC).val < 2 * (addBigon first e₁ e₂
          (fun h => hNe12 (congrArg Fin.val h).symm) s ap).crossings := by
        rw [hLP]; change p.val - 2 * cE < 2 * (c₁ + 2); omega0
      refine (disjointUnion_glue_left (addBigon first e₁ e₂
          (fun h => hNe12 (congrArg Fin.val h).symm) s ap) other _ hLPLt).trans ?_
      change (rSmall.forward (s2Sm.forward (rSmall.backward ⟨(liftP pC).val, hLPLt⟩))).val =
        (liftBig (rBig.forward (s2Big.forward (rBig.backward pR)))).val
      have hRB1 : (rSmall.backward ⟨(liftP pC).val, hLPLt⟩).val =
          2 * c₁ + ((bigonPerm4 ap).backward ⟨p.val - 2 * (c₁ + cE), by omega0⟩).val := by
        rw [bigonReorder_bwd_val, ite_eq_right (by rw [hLP]; omega0)]
        have hIdx : (⟨(liftP pC).val - 2 * c₁, by rw [hLP]; omega0⟩ : Fin 4) =
            ⟨p.val - 2 * (c₁ + cE), by omega0⟩ :=
          Fin.ext (by change (liftP pC).val - 2 * c₁ = p.val - 2 * (c₁ + cE); rw [hLP]; omega0)
        rw [hIdx]
      have hRB2 : (rBig.backward pR).val =
          2 * (c₁ + cE) + ((bigonPerm4 ap).backward ⟨p.val - 2 * (c₁ + cE), by omega0⟩).val := by
        rw [hBwdP, ite_eq_right h2]
      let q : Fin (2 * nBig + 2 + 2) := rBig.backward pR
      have hq1 : ¬ (q.val < 2 * c₁) := by dsimp only [q]; rw [hRB2]; omega0
      have hq2 : ¬ (q.val < 2 * (c₁ + cE)) := by dsimp only [q]; rw [hRB2]; omega0
      have hComm := hS2Comm q
      rw [dite_eq_right hq1, dite_eq_right hq2] at hComm
      have hQSm : (⟨q.val - 2 * cE, by
          have := q.isLt; change q.val < 2 * (c₁ + cE) + 2 + 2 at this; omega0⟩ :
          Fin (2 * (c₁ + 2))) = rSmall.backward ⟨(liftP pC).val, hLPLt⟩ :=
        Fin.ext (by change q.val - 2 * cE = _; dsimp only [q]; rw [hRB1, hRB2]; omega0)
      rw [hQSm] at hComm
      let x := s2Big.forward q
      have hxVal : (liftBig x).val = (s2Sm.forward (rSmall.backward ⟨(liftP pC).val, hLPLt⟩)).val := hComm
      rw [bigonReorder_val c₁ ap]
      by_cases hx1 : x.val < 2 * c₁
      · have hLx : (liftBig x).val = x.val := lift_insertAtPerm_low (castBig x) hx1
        have hSmLt : (s2Sm.forward (rSmall.backward ⟨(liftP pC).val, hLPLt⟩)).val < 2 * c₁ := by
          rw [← hxVal, hLx]; exact hx1
        rw [ite_eq_left hSmLt, ← hxVal, hLx]
        have hRF : (rBig.forward x).val = x.val := by
          rw [bigonReorder_val nBig ap, ite_eq_left (by change x.val < 2 * (c₁ + cE); omega0)]
        have hRFLt : (rBig.forward x).val < 2 * c₁ := by rw [hRF]; exact hx1
        rw [hLPVal, ite_eq_left hRFLt, hRF]
      · have hNotMid : ¬ (x.val < 2 * (c₁ + cE)) := by
          intro hM
          have hLx : (liftBig x).val = x.val + 4 := lift_insertAtPerm_mid (castBig x) hx1 hM
          have hSmLt := (s2Sm.forward (rSmall.backward ⟨(liftP pC).val, hLPLt⟩)).isLt
          rw [← hxVal, hLx] at hSmLt; omega0
        have hLx : (liftBig x).val = x.val - 2 * cE := lift_insertAtPerm_high (castBig x) hNotMid
        have hSmGe : ¬ ((s2Sm.forward (rSmall.backward ⟨(liftP pC).val, hLPLt⟩)).val < 2 * c₁) := by
          rw [← hxVal, hLx]; omega0
        rw [ite_eq_right hSmGe]
        have hRF := bigonReorder_val nBig ap x
        have hNotMid' : ¬ (x.val < 2 * nBig) := hNotMid
        rw [ite_eq_right hNotMid'] at hRF
        have hRFGe : ¬ ((rBig.forward x).val < 2 * (c₁ + cE)) := by rw [hRF]; omega0
        have hRFGe1 : ¬ ((rBig.forward x).val < 2 * c₁) := by rw [hRF]; omega0
        rw [hLPVal, ite_eq_right hRFGe1, ite_eq_right hRFGe, hRF]
        have hIdxEq : (⟨(s2Sm.forward (rSmall.backward ⟨(liftP pC).val, hLPLt⟩)).val - 2 * c₁, by
            have := (s2Sm.forward (rSmall.backward ⟨(liftP pC).val, hLPLt⟩)).isLt; omega0⟩ : Fin 4) =
            ⟨x.val - 2 * nBig, by
              have := x.isLt; change x.val < 2 * (c₁ + cE) + 2 + 2 at this; omega0⟩ :=
          Fin.ext (by
            change (s2Sm.forward (rSmall.backward ⟨(liftP pC).val, hLPLt⟩)).val - 2 * c₁ =
              x.val - 2 * nBig
            rw [← hxVal, hLx]; omega0)
        rw [hIdxEq]; omega0

private theorem r2Edges_disjointUnion_signs_aux (first other : LinkDiagram)
    (e₁ e₂ : Fin (2 * first.crossings)) (hNe12 : e₂.val ≠ e₁.val)
    (s : CrossingSign) (ap : Bool)
    (c : Fin (addBigon (LinkDiagram.disjointUnion first other)
      ⟨e₁.val, by have := e₁.isLt; change e₁.val < 2 * (first.crossings + other.crossings); omega0⟩
      ⟨e₂.val, by have := e₂.isLt; change e₂.val < 2 * (first.crossings + other.crossings); omega0⟩
      (fun h => hNe12 (congrArg
        (fun x : Fin (2 * (LinkDiagram.disjointUnion first other).crossings) => x.val) h).symm)
      s ap).crossings) :
    (LinkDiagram.disjointUnion
        (addBigon first e₁ e₂ (fun h => hNe12 (congrArg Fin.val h).symm) s ap) other).signs
      ((insertAtPerm first.crossings other.crossings 2).forward c) =
    (addBigon (LinkDiagram.disjointUnion first other)
      ⟨e₁.val, by have := e₁.isLt; change e₁.val < 2 * (first.crossings + other.crossings); omega0⟩
      ⟨e₂.val, by have := e₂.isLt; change e₂.val < 2 * (first.crossings + other.crossings); omega0⟩
      (fun h => hNe12 (congrArg
        (fun x : Fin (2 * (LinkDiagram.disjointUnion first other).crossings) => x.val) h).symm)
      s ap).signs c := by
  let c₁ := first.crossings
  let cE := other.crossings
  have hcLt : c.val < (c₁ + cE) + 2 := c.isLt
  unfold LinkDiagram.disjointUnion addBigon insertAtPerm
  dsimp only
  by_cases h1 : c.val < c₁
  · have h12 : c.val < c₁ + cE := by omega0
    have h11 : c.val < c₁ + 2 := by omega0
    rw [dite_eq_left h1, dite_eq_left h11, dite_eq_left h1, dite_eq_left h12, dite_eq_left h1]
  · rw [dite_eq_right h1]
    by_cases h2 : c.val < c₁ + cE
    · rw [dite_eq_left h2, dite_eq_left h2, dite_eq_right h1]
      have hNot : ¬ (c.val + 2 < c₁ + 2) := by omega0
      rw [dite_eq_right hNot]
      exact congrArg other.signs (Fin.ext (by
        change c.val + 2 - (c₁ + 2) = c.val - c₁; omega0))
    · rw [dite_eq_right h2, dite_eq_right h2]
      have hLt : c.val - cE < c₁ + 2 := by omega0
      have hNot : ¬ (c.val - cE < c₁) := by omega0
      rw [dite_eq_left hLt, dite_eq_right hNot]
      by_cases hEq : c.val = c₁ + cE
      · have hEq' : c.val - cE = c₁ := by omega0
        rw [ite_eq_left hEq, ite_eq_left hEq']
      · have hNe'' : c.val - cE ≠ c₁ := by omega0
        rw [ite_eq_right hEq, ite_eq_right hNe'']

/-- Lift an elementary Reidemeister move on the left factor of `disjointUnion`. -/
theorem Move.disjointUnion_left {first second : LinkDiagram} (move : Move first second)
    (other : LinkDiagram) :
    Equivalent (LinkDiagram.disjointUnion first other) (LinkDiagram.disjointUnion second other) := by
  cases move with
  | iso h =>
      refine Equivalent.step (Move.iso
        { crossingPerm := bijectionSumHet h.crossingPerm (identity other.crossings)
          trivialCirclesEq := congrArg (· + other.trivialCircles) h.trivialCirclesEq
          signsEq := fun c => by
            have hcLt : c.val < first.crossings + other.crossings := c.isLt
            unfold LinkDiagram.disjointUnion bijectionSumHet
            dsimp only
            by_cases hc : c.val < first.crossings
            · rw [dite_eq_left hc, dite_eq_left hc]
              have hF : (h.crossingPerm.forward ⟨c.val, hc⟩).val < second.crossings :=
                (h.crossingPerm.forward ⟨c.val, hc⟩).isLt
              rw [dite_eq_left hF]
              exact h.signsEq ⟨c.val, hc⟩
            · rw [dite_eq_right hc, dite_eq_right hc]
              have hNot : ¬ (second.crossings + (c.val - first.crossings) < second.crossings) := by omega0
              change (if h0 : second.crossings + (c.val - first.crossings) < second.crossings then _ else _) = _
              rw [dite_eq_right hNot]
              exact congrArg other.signs (Fin.ext (by
                change second.crossings + (c.val - first.crossings) - second.crossings =
                  c.val - first.crossings
                omega0))
          glueComm := fun p => by
            let perm := bijectionSumHet h.crossingPerm (identity other.crossings)
            have hpLt : p.val < 2 * (first.crossings + other.crossings) := p.isLt
            have hLiftL : ∀ (q : Fin (2 * (LinkDiagram.disjointUnion first other).crossings))
                (hq : q.val < 2 * first.crossings),
                ((LinkDiagram.liftCrossingBijection perm).forward q).val =
                  ((LinkDiagram.liftCrossingBijection h.crossingPerm).forward ⟨q.val, hq⟩).val := fun q hq => by
              have hDiv : q.val / 2 < first.crossings := div_lt_of_lt_mul_direct hq
              change 2 * ((if h0 : q.val / 2 < first.crossings then
                  (⟨(h.crossingPerm.forward ⟨q.val / 2, h0⟩).val, by
                    have := (h.crossingPerm.forward ⟨q.val / 2, h0⟩).isLt; omega0⟩ :
                    Fin (second.crossings + other.crossings)) else _)).val + q.val % 2 =
                2 * (h.crossingPerm.forward ⟨q.val / 2, hDiv⟩).val + q.val % 2
              rw [dite_eq_left hDiv]
            have hLiftR : ∀ (q : Fin (2 * (LinkDiagram.disjointUnion first other).crossings)),
                ¬ (q.val < 2 * first.crossings) →
                ((LinkDiagram.liftCrossingBijection perm).forward q).val =
                  2 * second.crossings + (q.val - 2 * first.crossings) := fun q hq => by
              have hqLt : q.val < 2 * (first.crossings + other.crossings) := q.isLt
              have hDM := Data.Nat.Division.mod_add_div q.val 2
              have hNot : ¬ (q.val / 2 < first.crossings) := by omega0
              change 2 * ((if h0 : q.val / 2 < first.crossings then _ else
                  (⟨second.crossings + (q.val / 2 - first.crossings), by omega0⟩ :
                    Fin (second.crossings + other.crossings)))).val + q.val % 2 =
                2 * second.crossings + (q.val - 2 * first.crossings)
              rw [dite_eq_right hNot]
              change 2 * (second.crossings + (q.val / 2 - first.crossings)) + q.val % 2 =
                2 * second.crossings + (q.val - 2 * first.crossings)
              omega0
            apply Fin.ext
            by_cases hp : p.val < 2 * first.crossings
            · have hLP := hLiftL p hp
              have hLPLt : ((LinkDiagram.liftCrossingBijection perm).forward p).val <
                  2 * second.crossings := by
                rw [hLP]; exact ((LinkDiagram.liftCrossingBijection h.crossingPerm).forward ⟨p.val, hp⟩).isLt
              have hGL := disjointUnion_glue_left first other p hp
              have hGLLt : ((LinkDiagram.disjointUnion first other).glue.forward p).val <
                  2 * first.crossings := by
                rw [hGL]; exact (first.glue.forward ⟨p.val, hp⟩).isLt
              refine (disjointUnion_glue_left second other _ hLPLt).trans ?_
              refine Eq.trans ?_ (hLiftL _ hGLLt).symm
              have h1 : (⟨((LinkDiagram.liftCrossingBijection perm).forward p).val, hLPLt⟩ :
                  Fin (2 * second.crossings)) =
                  (LinkDiagram.liftCrossingBijection h.crossingPerm).forward ⟨p.val, hp⟩ := Fin.ext hLP
              have h2 : (⟨((LinkDiagram.disjointUnion first other).glue.forward p).val, hGLLt⟩ :
                  Fin (2 * first.crossings)) = first.glue.forward ⟨p.val, hp⟩ := Fin.ext hGL
              rw [h1, h2, h.glueComm ⟨p.val, hp⟩]
            · have hLP := hLiftR p hp
              have hLPGe : ¬ (((LinkDiagram.liftCrossingBijection perm).forward p).val <
                  2 * second.crossings) := by rw [hLP]; omega0
              have hGR := disjointUnion_glue_right first other p hp
              have hGRGe : ¬ (((LinkDiagram.disjointUnion first other).glue.forward p).val <
                  2 * first.crossings) := by rw [hGR]; omega0
              refine (disjointUnion_glue_right second other _ hLPGe).trans ?_
              refine Eq.trans ?_ (hLiftR _ hGRGe).symm
              have hSub1 : (⟨((LinkDiagram.liftCrossingBijection perm).forward p).val - 2 * second.crossings,
                  by have := ((LinkDiagram.liftCrossingBijection perm).forward p).isLt;
                     change ((LinkDiagram.liftCrossingBijection perm).forward p).val <
                       2 * (second.crossings + other.crossings) at this; omega0⟩ :
                  Fin (2 * other.crossings)) = ⟨p.val - 2 * first.crossings, by omega0⟩ :=
                Fin.ext (by
                  change ((LinkDiagram.liftCrossingBijection perm).forward p).val - 2 * second.crossings =
                    p.val - 2 * first.crossings
                  rw [hLP]; omega0)
              rw [hSub1, hGR]
              change 2 * second.crossings + (other.glue.forward ⟨p.val - 2 * first.crossings, _⟩).val =
                2 * second.crossings +
                  (2 * first.crossings + (other.glue.forward ⟨p.val - 2 * first.crossings, _⟩).val -
                    2 * first.crossings)
              omega0 })
  | r1Edge e s =>
      let c₁ := first.crossings
      let cE := other.crossings
      let e' : Fin (2 * (LinkDiagram.disjointUnion first other).crossings) :=
        ⟨e.val, by have := e.isLt; change e.val < 2 * (c₁ + cE); omega0⟩
      refine Equivalent.trans (Equivalent.step (Move.r1Edge (LinkDiagram.disjointUnion first other) e' s))
        (Equivalent.step (Move.iso
          { crossingPerm := insertAtPerm c₁ cE 1
            trivialCirclesEq := rfl
            signsEq := fun c => by
              have hcLt : c.val < (c₁ + cE) + 1 := c.isLt
              unfold LinkDiagram.disjointUnion addCurlOnEdge insertAtPerm
              dsimp only
              by_cases h1 : c.val < c₁
              · have h12 : c.val < c₁ + cE := by omega0
                have h11 : c.val < c₁ + 1 := by omega0
                rw [dite_eq_left h1, dite_eq_left h11, dite_eq_left h1, dite_eq_left h12, dite_eq_left h1]
              · rw [dite_eq_right h1]
                by_cases h2 : c.val < c₁ + cE
                · rw [dite_eq_left h2, dite_eq_left h2, dite_eq_right h1]
                  have hNot : ¬ (c.val + 1 < c₁ + 1) := by omega0
                  rw [dite_eq_right hNot]
                  exact congrArg other.signs (Fin.ext (by
                    change c.val + 1 - (c₁ + 1) = c.val - c₁; omega0))
                · rw [dite_eq_right h2, dite_eq_right h2]
                  have hLt : c.val - cE < c₁ + 1 := by omega0
                  have hNot : ¬ (c.val - cE < c₁) := by omega0
                  rw [dite_eq_left hLt, dite_eq_right hNot]
            glueComm := fun p => by
              let perm := insertAtPerm c₁ cE 1
              have hpLt : p.val < 2 * ((c₁ + cE) + 1) := p.isLt
              have hStep : ((addCurlOnEdge (LinkDiagram.disjointUnion first other) e' s).glue.forward p).val =
                  if h : p.val < 2 * (c₁ + cE) then
                    if p.val = e.val then 2 * (c₁ + cE)
                    else ((LinkDiagram.disjointUnion first other).glue.forward ⟨p.val, h⟩).val
                  else if p.val = 2 * (c₁ + cE) then 2 * (c₁ + cE) + 1
                  else ((LinkDiagram.disjointUnion first other).glue.forward e').val :=
                spliceTwoFwd_val (LinkDiagram.disjointUnion first other).glue e' p
              apply Fin.ext
              by_cases h1 : p.val < 2 * c₁
              · have hLP : ((LinkDiagram.liftCrossingBijection perm).forward p).val = p.val :=
                  lift_insertAtPerm_low p h1
                have hLPLt : ((LinkDiagram.liftCrossingBijection perm).forward p).val <
                    2 * (addCurlOnEdge first e s).crossings := by
                  rw [hLP]; change p.val < 2 * (c₁ + 1); omega0
                refine (disjointUnion_glue_left (addCurlOnEdge first e s) other _ hLPLt).trans ?_
                have hSm := spliceTwoFwd_val first.glue e
                  ⟨((LinkDiagram.liftCrossingBijection perm).forward p).val, hLPLt⟩
                have hVal1 : ((LinkDiagram.liftCrossingBijection perm).forward p).val < 2 * c₁ := by
                  rw [hLP]; exact h1
                rw [dite_eq_left hVal1] at hSm
                refine hSm.trans ?_
                have h12 : p.val < 2 * (c₁ + cE) := by omega0
                rw [dite_eq_left h12] at hStep
                by_cases hEqE : p.val = e.val
                · have hEqE' : ((LinkDiagram.liftCrossingBijection perm).forward p).val = e.val := by
                    rw [hLP]; exact hEqE
                  rw [ite_eq_left hEqE']
                  rw [ite_eq_left hEqE] at hStep
                  have hOutH : ¬ (((addCurlOnEdge (LinkDiagram.disjointUnion first other) e' s).glue.forward p).val <
                      2 * (c₁ + cE)) := by rw [hStep]; omega0
                  refine Eq.trans ?_ (lift_insertAtPerm_high _ hOutH).symm
                  rw [hStep]; omega0
                · have hNeE' : ((LinkDiagram.liftCrossingBijection perm).forward p).val ≠ e.val := by
                    rw [hLP]; exact hEqE
                  rw [ite_eq_right hNeE']
                  rw [ite_eq_right hEqE] at hStep
                  have hFwd := disjointUnion_glue_left first other ⟨p.val, h12⟩ h1
                  rw [hFwd] at hStep
                  have hOutL : ((addCurlOnEdge (LinkDiagram.disjointUnion first other) e' s).glue.forward p).val <
                      2 * c₁ := by rw [hStep]; exact (first.glue.forward ⟨p.val, h1⟩).isLt
                  refine Eq.trans ?_ (lift_insertAtPerm_low _ hOutL).symm
                  rw [hStep]
                  exact congrArg (fun x => (first.glue.forward x).val) (Fin.ext hLP)
              · by_cases h2 : p.val < 2 * (c₁ + cE)
                · have hLP : ((LinkDiagram.liftCrossingBijection perm).forward p).val = p.val + 2 :=
                    lift_insertAtPerm_mid p h1 h2
                  have hLPGe : ¬ (((LinkDiagram.liftCrossingBijection perm).forward p).val <
                      2 * (addCurlOnEdge first e s).crossings) := by
                    rw [hLP]; change ¬ (p.val + 2 < 2 * (c₁ + 1)); omega0
                  refine (disjointUnion_glue_right (addCurlOnEdge first e s) other _ hLPGe).trans ?_
                  have hNeE : p.val ≠ e.val := by have := e.isLt; omega0
                  rw [dite_eq_left h2, ite_eq_right hNeE] at hStep
                  have hFwd := disjointUnion_glue_right first other ⟨p.val, h2⟩ h1
                  rw [hFwd] at hStep
                  have hR1 : ¬ (((addCurlOnEdge (LinkDiagram.disjointUnion first other) e' s).glue.forward p).val <
                      2 * c₁) := by rw [hStep]; omega0
                  have hR2 : ((addCurlOnEdge (LinkDiagram.disjointUnion first other) e' s).glue.forward p).val <
                      2 * (c₁ + cE) := by
                    rw [hStep]; have := (other.glue.forward ⟨p.val - 2 * c₁, by omega0⟩).isLt; omega0
                  refine Eq.trans ?_ (lift_insertAtPerm_mid _ hR1 hR2).symm
                  rw [hStep]
                  have hSubEq : (⟨((LinkDiagram.liftCrossingBijection perm).forward p).val -
                      2 * (addCurlOnEdge first e s).crossings, by
                      have := ((LinkDiagram.liftCrossingBijection perm).forward p).isLt
                      change ((LinkDiagram.liftCrossingBijection perm).forward p).val <
                        2 * ((c₁ + 1) + cE) at this
                      change ((LinkDiagram.liftCrossingBijection perm).forward p).val - 2 * (c₁ + 1) < 2 * cE
                      omega0⟩ : Fin (2 * cE)) = ⟨p.val - 2 * c₁, by omega0⟩ :=
                    Fin.ext (by change ((LinkDiagram.liftCrossingBijection perm).forward p).val - 2 * (c₁ + 1) =
                      p.val - 2 * c₁; rw [hLP]; omega0)
                  change 2 * (c₁ + 1) + (other.glue.forward _).val =
                    2 * c₁ + (other.glue.forward ⟨p.val - 2 * c₁, by omega0⟩).val + 2 * 1
                  rw [hSubEq]; omega0
                · have hLP : ((LinkDiagram.liftCrossingBijection perm).forward p).val = p.val - 2 * cE :=
                    lift_insertAtPerm_high p h2
                  have hLPLt : ((LinkDiagram.liftCrossingBijection perm).forward p).val <
                      2 * (addCurlOnEdge first e s).crossings := by
                    rw [hLP]; change p.val - 2 * cE < 2 * (c₁ + 1); omega0
                  refine (disjointUnion_glue_left (addCurlOnEdge first e s) other _ hLPLt).trans ?_
                  have hSm := spliceTwoFwd_val first.glue e
                    ⟨((LinkDiagram.liftCrossingBijection perm).forward p).val, hLPLt⟩
                  have hNot1 : ¬ (((LinkDiagram.liftCrossingBijection perm).forward p).val < 2 * c₁) := by
                    rw [hLP]; omega0
                  rw [dite_eq_right hNot1] at hSm
                  refine hSm.trans ?_
                  rw [dite_eq_right h2] at hStep
                  by_cases hN : p.val = 2 * (c₁ + cE)
                  · have hN' : ((LinkDiagram.liftCrossingBijection perm).forward p).val = 2 * c₁ := by
                      rw [hLP]; omega0
                    rw [ite_eq_left hN']
                    rw [ite_eq_left hN] at hStep
                    have hOutH : ¬ (((addCurlOnEdge (LinkDiagram.disjointUnion first other) e' s).glue.forward p).val <
                        2 * (c₁ + cE)) := by rw [hStep]; omega0
                    refine Eq.trans ?_ (lift_insertAtPerm_high _ hOutH).symm
                    rw [hStep]; omega0
                  · have hN' : ((LinkDiagram.liftCrossingBijection perm).forward p).val ≠ 2 * c₁ := by
                      rw [hLP]; omega0
                    rw [ite_eq_right hN']
                    rw [ite_eq_right hN] at hStep
                    have hFwd := disjointUnion_glue_left first other e' e.isLt
                    rw [hFwd] at hStep
                    have hOutL : ((addCurlOnEdge (LinkDiagram.disjointUnion first other) e' s).glue.forward p).val <
                        2 * c₁ := by rw [hStep]; exact (first.glue.forward e).isLt
                    refine Eq.trans ?_ (lift_insertAtPerm_low _ hOutL).symm
                    rw [hStep] }))
  | r1Circle hPos s =>
      let c₁ := first.crossings
      let cE := other.crossings
      have hPos' : 0 < (LinkDiagram.disjointUnion first other).trivialCircles := by
        change 0 < first.trivialCircles + other.trivialCircles; omega0
      refine Equivalent.trans (Equivalent.step (Move.r1Circle (LinkDiagram.disjointUnion first other) hPos' s))
        (Equivalent.step (Move.iso
          { crossingPerm := insertAtPerm c₁ cE 1
            trivialCirclesEq := by
              change first.trivialCircles + other.trivialCircles - 1 =
                first.trivialCircles - 1 + other.trivialCircles
              omega0
            signsEq := fun c => by
              have hcLt : c.val < (c₁ + cE) + 1 := c.isLt
              unfold LinkDiagram.disjointUnion addCurlOnCircle insertAtPerm
              dsimp only
              by_cases h1 : c.val < c₁
              · have h12 : c.val < c₁ + cE := by omega0
                have h11 : c.val < c₁ + 1 := by omega0
                rw [dite_eq_left h1, dite_eq_left h11, dite_eq_left h1, dite_eq_left h12, dite_eq_left h1]
              · rw [dite_eq_right h1]
                by_cases h2 : c.val < c₁ + cE
                · rw [dite_eq_left h2, dite_eq_left h2, dite_eq_right h1]
                  have hNot : ¬ (c.val + 1 < c₁ + 1) := by omega0
                  rw [dite_eq_right hNot]
                  exact congrArg other.signs (Fin.ext (by
                    change c.val + 1 - (c₁ + 1) = c.val - c₁; omega0))
                · rw [dite_eq_right h2, dite_eq_right h2]
                  have hLt : c.val - cE < c₁ + 1 := by omega0
                  have hNot : ¬ (c.val - cE < c₁) := by omega0
                  rw [dite_eq_left hLt, dite_eq_right hNot]
            glueComm := fun p => by
              let perm := insertAtPerm c₁ cE 1
              have hpLt : p.val < 2 * ((c₁ + cE) + 1) := p.isLt
              have hStep : ((addCurlOnCircle (LinkDiagram.disjointUnion first other) hPos' s).glue.forward p).val =
                  if h : p.val < 2 * (c₁ + cE) then
                    ((LinkDiagram.disjointUnion first other).glue.forward ⟨p.val, h⟩).val
                  else 2 * (c₁ + cE) + (swap2.forward ⟨p.val - 2 * (c₁ + cE), by omega0⟩).val := by
                change (bijectionSumFwd (LinkDiagram.disjointUnion first other).glue swap2
                    ⟨p.val, by change p.val < 2 * (c₁ + cE) + 2; omega0⟩).val = _
                unfold bijectionSumFwd
                by_cases h : p.val < 2 * (c₁ + cE)
                · have h' : p.val < 2 * (LinkDiagram.disjointUnion first other).crossings := h
                  rw [dite_eq_left h', dite_eq_left h]
                · have h' : ¬ (p.val < 2 * (LinkDiagram.disjointUnion first other).crossings) := h
                  rw [dite_eq_right h', dite_eq_right h]; rfl
              apply Fin.ext
              by_cases h1 : p.val < 2 * c₁
              · have hLP := lift_insertAtPerm_low p h1
                have hLPLt : ((LinkDiagram.liftCrossingBijection perm).forward p).val <
                    2 * (addCurlOnCircle first hPos s).crossings := by
                  rw [hLP]; change p.val < 2 * (c₁ + 1); omega0
                refine (disjointUnion_glue_left (addCurlOnCircle first hPos s) other _ hLPLt).trans ?_
                change (bijectionSumFwd first.glue swap2 _).val = _
                unfold bijectionSumFwd
                have hLP1 : ((LinkDiagram.liftCrossingBijection perm).forward p).val < 2 * c₁ := by
                  rw [hLP]; exact h1
                rw [dite_eq_left hLP1]
                have h12 : p.val < 2 * (c₁ + cE) := by omega0
                rw [dite_eq_left h12, disjointUnion_glue_left first other ⟨p.val, h12⟩ h1] at hStep
                have hOutL : ((addCurlOnCircle (LinkDiagram.disjointUnion first other) hPos' s).glue.forward p).val <
                    2 * c₁ := by rw [hStep]; exact (first.glue.forward ⟨p.val, h1⟩).isLt
                refine Eq.trans ?_ (lift_insertAtPerm_low _ hOutL).symm
                rw [hStep]
                exact congrArg (fun x => (first.glue.forward x).val) (Fin.ext hLP)
              · by_cases h2 : p.val < 2 * (c₁ + cE)
                · have hLP := lift_insertAtPerm_mid p h1 h2
                  have hLPGe : ¬ (((LinkDiagram.liftCrossingBijection perm).forward p).val <
                      2 * (addCurlOnCircle first hPos s).crossings) := by
                    rw [hLP]; change ¬ (p.val + 2 * 1 < 2 * (c₁ + 1)); omega0
                  refine (disjointUnion_glue_right (addCurlOnCircle first hPos s) other _ hLPGe).trans ?_
                  rw [dite_eq_left h2, disjointUnion_glue_right first other ⟨p.val, h2⟩ h1] at hStep
                  have hR1 : ¬ (((addCurlOnCircle (LinkDiagram.disjointUnion first other) hPos' s).glue.forward p).val <
                      2 * c₁) := by rw [hStep]; omega0
                  have hR2 : ((addCurlOnCircle (LinkDiagram.disjointUnion first other) hPos' s).glue.forward p).val <
                      2 * (c₁ + cE) := by
                    rw [hStep]; have := (other.glue.forward ⟨p.val - 2 * c₁, by omega0⟩).isLt; omega0
                  refine Eq.trans ?_ (lift_insertAtPerm_mid _ hR1 hR2).symm
                  rw [hStep]
                  have hSubEq : (⟨((LinkDiagram.liftCrossingBijection perm).forward p).val -
                      2 * (addCurlOnCircle first hPos s).crossings, by
                      have := ((LinkDiagram.liftCrossingBijection perm).forward p).isLt
                      change ((LinkDiagram.liftCrossingBijection perm).forward p).val <
                        2 * ((c₁ + 1) + cE) at this
                      change ((LinkDiagram.liftCrossingBijection perm).forward p).val - 2 * (c₁ + 1) < 2 * cE
                      omega0⟩ : Fin (2 * cE)) = ⟨p.val - 2 * c₁, by omega0⟩ :=
                    Fin.ext (by change ((LinkDiagram.liftCrossingBijection perm).forward p).val - 2 * (c₁ + 1) =
                      p.val - 2 * c₁; rw [hLP]; omega0)
                  change 2 * (c₁ + 1) + (other.glue.forward _).val =
                    2 * c₁ + (other.glue.forward ⟨p.val - 2 * c₁, by omega0⟩).val + 2 * 1
                  rw [hSubEq]; omega0
                · have hLP := lift_insertAtPerm_high p h2
                  have hLPLt : ((LinkDiagram.liftCrossingBijection perm).forward p).val <
                      2 * (addCurlOnCircle first hPos s).crossings := by
                    rw [hLP]; change p.val - 2 * cE < 2 * (c₁ + 1); omega0
                  refine (disjointUnion_glue_left (addCurlOnCircle first hPos s) other _ hLPLt).trans ?_
                  change (bijectionSumFwd first.glue swap2 _).val = _
                  unfold bijectionSumFwd
                  have hNot1 : ¬ (((LinkDiagram.liftCrossingBijection perm).forward p).val < 2 * c₁) := by
                    rw [hLP]; omega0
                  rw [dite_eq_right hNot1]
                  rw [dite_eq_right h2] at hStep
                  have hOutH : ¬ (((addCurlOnCircle (LinkDiagram.disjointUnion first other)
                      hPos' s).glue.forward p).val < 2 * (c₁ + cE)) := by rw [hStep]; omega0
                  refine Eq.trans ?_ (lift_insertAtPerm_high _ hOutH).symm
                  rw [hStep]
                  have hSubEq : (⟨((LinkDiagram.liftCrossingBijection perm).forward p).val - 2 * c₁, by
                      rw [hLP]; omega0⟩ : Fin 2) = ⟨p.val - 2 * (c₁ + cE), by omega0⟩ :=
                    Fin.ext (by change ((LinkDiagram.liftCrossingBijection perm).forward p).val - 2 * c₁ =
                      p.val - 2 * (c₁ + cE); rw [hLP]; omega0)
                  change 2 * c₁ + (swap2.forward _).val =
                    2 * (c₁ + cE) + (swap2.forward ⟨p.val - 2 * (c₁ + cE), by omega0⟩).val - 2 * cE
                  rw [hSubEq]; omega0 }))
  | r2Edges e₁ e₂ hNe s ap =>
      let c₁ := first.crossings
      let cE := other.crossings
      let e₁' : Fin (2 * (LinkDiagram.disjointUnion first other).crossings) :=
        ⟨e₁.val, by have := e₁.isLt; change e₁.val < 2 * (c₁ + cE); omega0⟩
      let e₂' : Fin (2 * (LinkDiagram.disjointUnion first other).crossings) :=
        ⟨e₂.val, by have := e₂.isLt; change e₂.val < 2 * (c₁ + cE); omega0⟩
      have hNe' : e₁' ≠ e₂' := fun h =>
        hNe (Fin.ext (congrArg (fun x : Fin (2 * (LinkDiagram.disjointUnion first other).crossings) => x.val) h))
      refine Equivalent.trans
        (Equivalent.step (Move.r2Edges (LinkDiagram.disjointUnion first other) e₁' e₂' hNe' s ap))
        (Equivalent.step (Move.iso
          { crossingPerm := insertAtPerm c₁ cE 2
            trivialCirclesEq := rfl
            signsEq := r2Edges_disjointUnion_signs_aux first other e₁ e₂
              (fun h => hNe (Fin.ext h.symm)) s ap
            glueComm := r2Edges_disjointUnion_glue_aux first other e₁ e₂
              (fun h => hNe (Fin.ext h.symm)) s ap }))
  | r2Circles hTwo s =>
      have hTwo' : 2 ≤ (LinkDiagram.disjointUnion first other).trivialCircles := by
        change 2 ≤ first.trivialCircles + other.trivialCircles; omega0
      let c₁ := first.crossings
      let cE := other.crossings
      refine Equivalent.trans
        (Equivalent.step (Move.r2Circles (LinkDiagram.disjointUnion first other) hTwo' s))
        (Equivalent.step (Move.iso
          { crossingPerm := insertAtPerm c₁ cE 2
            trivialCirclesEq := by
              change first.trivialCircles + other.trivialCircles - 2 =
                first.trivialCircles - 2 + other.trivialCircles
              omega0
            signsEq := fun c => by
              have hcLt : c.val < (c₁ + cE) + 2 := c.isLt
              unfold LinkDiagram.disjointUnion addBigonTwoCircles insertAtPerm
              dsimp only
              by_cases h1 : c.val < c₁
              · have h12 : c.val < c₁ + cE := by omega0
                have h11 : c.val < c₁ + 2 := by omega0
                rw [dite_eq_left h1, dite_eq_left h11, dite_eq_left h1, dite_eq_left h12, dite_eq_left h1]
              · rw [dite_eq_right h1]
                by_cases h2 : c.val < c₁ + cE
                · rw [dite_eq_left h2, dite_eq_left h2, dite_eq_right h1]
                  have hNot : ¬ (c.val + 2 < c₁ + 2) := by omega0
                  rw [dite_eq_right hNot]
                  exact congrArg other.signs (Fin.ext (by
                    change c.val + 2 - (c₁ + 2) = c.val - c₁; omega0))
                · rw [dite_eq_right h2, dite_eq_right h2]
                  have hLt : c.val - cE < c₁ + 2 := by omega0
                  have hNot : ¬ (c.val - cE < c₁) := by omega0
                  rw [dite_eq_left hLt, dite_eq_right hNot]
                  by_cases hEq : c.val = c₁ + cE
                  · have hEq' : c.val - cE = c₁ := by omega0
                    rw [ite_eq_left hEq, ite_eq_left hEq']
                  · have hNe'' : c.val - cE ≠ c₁ := by omega0
                    rw [ite_eq_right hEq, ite_eq_right hNe'']
            glueComm := fun p => by
              let perm := insertAtPerm c₁ cE 2
              have hpLt : p.val < 2 * ((c₁ + cE) + 2) := p.isLt
              have hStep : ((addBigonTwoCircles (LinkDiagram.disjointUnion first other) hTwo' s).glue.forward p).val =
                  if h : p.val < 2 * (c₁ + cE) then
                    ((LinkDiagram.disjointUnion first other).glue.forward ⟨p.val, h⟩).val
                  else 2 * (c₁ + cE) + (bigonUnlinkGlue.forward ⟨p.val - 2 * (c₁ + cE), by omega0⟩).val := by
                change (bijectionSumFwd (LinkDiagram.disjointUnion first other).glue bigonUnlinkGlue
                    ⟨p.val, by change p.val < 2 * (c₁ + cE) + 4; omega0⟩).val = _
                unfold bijectionSumFwd
                by_cases h : p.val < 2 * (c₁ + cE)
                · have h' : p.val < 2 * (LinkDiagram.disjointUnion first other).crossings := h
                  rw [dite_eq_left h', dite_eq_left h]
                · have h' : ¬ (p.val < 2 * (LinkDiagram.disjointUnion first other).crossings) := h
                  rw [dite_eq_right h', dite_eq_right h]; rfl
              apply Fin.ext
              by_cases h1 : p.val < 2 * c₁
              · have hLP := lift_insertAtPerm_low p h1
                have hLPLt : ((LinkDiagram.liftCrossingBijection perm).forward p).val <
                    2 * (addBigonTwoCircles first hTwo s).crossings := by
                  rw [hLP]; change p.val < 2 * (c₁ + 2); omega0
                refine (disjointUnion_glue_left (addBigonTwoCircles first hTwo s) other _ hLPLt).trans ?_
                change (bijectionSumFwd first.glue bigonUnlinkGlue
                    ⟨((LinkDiagram.liftCrossingBijection perm).forward p).val,
                      by rw [hLP]; omega0⟩).val = _
                unfold bijectionSumFwd
                have hLP1 : ((LinkDiagram.liftCrossingBijection perm).forward p).val < 2 * c₁ := by
                  rw [hLP]; exact h1
                rw [dite_eq_left hLP1]
                have h12 : p.val < 2 * (c₁ + cE) := by omega0
                rw [dite_eq_left h12, disjointUnion_glue_left first other ⟨p.val, h12⟩ h1] at hStep
                have hOutL : ((addBigonTwoCircles (LinkDiagram.disjointUnion first other) hTwo' s).glue.forward p).val <
                    2 * c₁ := by rw [hStep]; exact (first.glue.forward ⟨p.val, h1⟩).isLt
                refine Eq.trans ?_ (lift_insertAtPerm_low _ hOutL).symm
                rw [hStep]
                exact congrArg (fun x => (first.glue.forward x).val) (Fin.ext hLP)
              · by_cases h2 : p.val < 2 * (c₁ + cE)
                · have hLP := lift_insertAtPerm_mid p h1 h2
                  have hLPGe : ¬ (((LinkDiagram.liftCrossingBijection perm).forward p).val <
                      2 * (addBigonTwoCircles first hTwo s).crossings) := by
                    rw [hLP]; change ¬ (p.val + 2 * 2 < 2 * (c₁ + 2)); omega0
                  refine (disjointUnion_glue_right (addBigonTwoCircles first hTwo s) other _ hLPGe).trans ?_
                  rw [dite_eq_left h2, disjointUnion_glue_right first other ⟨p.val, h2⟩ h1] at hStep
                  have hR1 : ¬ (((addBigonTwoCircles (LinkDiagram.disjointUnion first other)
                      hTwo' s).glue.forward p).val < 2 * c₁) := by rw [hStep]; omega0
                  have hR2 : ((addBigonTwoCircles (LinkDiagram.disjointUnion first other) hTwo' s).glue.forward p).val <
                      2 * (c₁ + cE) := by
                    rw [hStep]; have := (other.glue.forward ⟨p.val - 2 * c₁, by omega0⟩).isLt; omega0
                  refine Eq.trans ?_ (lift_insertAtPerm_mid _ hR1 hR2).symm
                  rw [hStep]
                  have hSubEq : (⟨((LinkDiagram.liftCrossingBijection perm).forward p).val -
                      2 * (addBigonTwoCircles first hTwo s).crossings, by
                      have := ((LinkDiagram.liftCrossingBijection perm).forward p).isLt
                      change ((LinkDiagram.liftCrossingBijection perm).forward p).val <
                        2 * ((c₁ + 2) + cE) at this
                      change ((LinkDiagram.liftCrossingBijection perm).forward p).val - 2 * (c₁ + 2) < 2 * cE
                      omega0⟩ : Fin (2 * cE)) = ⟨p.val - 2 * c₁, by omega0⟩ :=
                    Fin.ext (by change ((LinkDiagram.liftCrossingBijection perm).forward p).val - 2 * (c₁ + 2) =
                      p.val - 2 * c₁; rw [hLP]; omega0)
                  change 2 * (c₁ + 2) + (other.glue.forward _).val =
                    2 * c₁ + (other.glue.forward ⟨p.val - 2 * c₁, by omega0⟩).val + 2 * 2
                  rw [hSubEq]; omega0
                · have hLP := lift_insertAtPerm_high p h2
                  have hLPLt : ((LinkDiagram.liftCrossingBijection perm).forward p).val <
                      2 * (addBigonTwoCircles first hTwo s).crossings := by
                    rw [hLP]; change p.val - 2 * cE < 2 * (c₁ + 2); omega0
                  refine (disjointUnion_glue_left (addBigonTwoCircles first hTwo s) other _ hLPLt).trans ?_
                  change (bijectionSumFwd first.glue bigonUnlinkGlue
                      ⟨((LinkDiagram.liftCrossingBijection perm).forward p).val,
                        by rw [hLP]; omega0⟩).val = _
                  unfold bijectionSumFwd
                  have hNot1 : ¬ (((LinkDiagram.liftCrossingBijection perm).forward p).val < 2 * c₁) := by
                    rw [hLP]; omega0
                  rw [dite_eq_right hNot1]
                  rw [dite_eq_right h2] at hStep
                  have hOutH : ¬ (((addBigonTwoCircles (LinkDiagram.disjointUnion first other)
                      hTwo' s).glue.forward p).val < 2 * (c₁ + cE)) := by rw [hStep]; omega0
                  refine Eq.trans ?_ (lift_insertAtPerm_high _ hOutH).symm
                  rw [hStep]
                  have hSubEq : (⟨((LinkDiagram.liftCrossingBijection perm).forward p).val - 2 * c₁, by
                      rw [hLP]; omega0⟩ : Fin 4) = ⟨p.val - 2 * (c₁ + cE), by omega0⟩ :=
                    Fin.ext (by change ((LinkDiagram.liftCrossingBijection perm).forward p).val - 2 * c₁ =
                      p.val - 2 * (c₁ + cE); rw [hLP]; omega0)
                  change 2 * c₁ + (bigonUnlinkGlue.forward _).val =
                    2 * (c₁ + cE) + (bigonUnlinkGlue.forward ⟨p.val - 2 * (c₁ + cE), by omega0⟩).val - 2 * cE
                  rw [hSubEq]; omega0 }))
  | r3 cfg =>
      let c₁ := first.crossings
      let cE := other.crossings
      let embedC (x : Fin c₁) : Fin (c₁ + cE) := ⟨x.val, by have := x.isLt; omega0⟩
      let cfg' : R3Config (LinkDiagram.disjointUnion first other) :=
        { a := embedC cfg.a, b := embedC cfg.b, c := embedC cfg.c
          sign := cfg.sign
          laws :=
            { hab := cfg.laws.hab, hac := cfg.laws.hac, hbc := cfg.laws.hbc
              signA := by
                unfold LinkDiagram.disjointUnion; dsimp only; rw [dite_eq_left cfg.a.isLt]; exact cfg.laws.signA
              signB := by
                unfold LinkDiagram.disjointUnion; dsimp only; rw [dite_eq_left cfg.b.isLt]; exact cfg.laws.signB
              signC := by
                unfold LinkDiagram.disjointUnion; dsimp only; rw [dite_eq_left cfg.c.isLt]; exact cfg.laws.signC
              edgeAB := Fin.ext ((disjointUnion_glue_left first other
                  (overPort (embedC cfg.a)) (overPort cfg.a).isLt).trans
                (congrArg Fin.val cfg.laws.edgeAB))
              edgeAC := Fin.ext ((disjointUnion_glue_left first other
                  (underPort (embedC cfg.a)) (underPort cfg.a).isLt).trans
                (congrArg Fin.val cfg.laws.edgeAC))
              edgeBC := Fin.ext ((disjointUnion_glue_left first other
                  (underPort (embedC cfg.b)) (underPort cfg.b).isLt).trans
                (congrArg Fin.val cfg.laws.edgeBC)) } }
      refine Equivalent.trans (Equivalent.step (Move.r3 (LinkDiagram.disjointUnion first other) cfg'))
        (Equivalent.step (Move.iso
          { crossingPerm := identity (c₁ + cE)
            trivialCirclesEq := rfl
            signsEq := fun _ => rfl
            glueComm := fun p => by
              have hLiftId : ∀ q : Fin (2 * (c₁ + cE)),
                  (LinkDiagram.liftCrossingBijection (identity (c₁ + cE))).forward q = q := fun q => by
                apply Fin.ext
                change 2 * (q.val / 2) + q.val % 2 = q.val
                have hDM := Data.Nat.Division.mod_add_div q.val 2
                omega0
              let p0 : Fin (2 * (LinkDiagram.disjointUnion first other).crossings) := p
              apply Fin.ext
              refine (congrArg (fun q =>
                ((LinkDiagram.disjointUnion (slideR3 first cfg) other).glue.forward q).val)
                (hLiftId p0)).trans ?_
              refine Eq.trans ?_ (congrArg Fin.val (hLiftId _)).symm
              have hCycL : ∀ (q : Fin (2 * (LinkDiagram.disjointUnion first other).crossings))
                  (hq : q.val < 2 * c₁),
                  ((r3Cycle cfg').forward q).val = ((r3Cycle cfg).forward ⟨q.val, hq⟩).val := fun q hq => by
                change (r3CycleFwd cfg' q).val = (r3CycleFwd cfg ⟨q.val, hq⟩).val
                unfold r3CycleFwd
                by_cases h1 : q.val = (overPort cfg.a).val
                · have h1' : q.val = (overPort cfg'.a).val := h1
                  rw [ite_eq_left h1', ite_eq_left h1]; rfl
                · have h1' : q.val ≠ (overPort cfg'.a).val := h1
                  rw [ite_eq_right h1', ite_eq_right h1]
                  by_cases h2 : q.val = (overPort cfg.b).val
                  · have h2' : q.val = (overPort cfg'.b).val := h2
                    rw [ite_eq_left h2', ite_eq_left h2]; rfl
                  · have h2' : q.val ≠ (overPort cfg'.b).val := h2
                    rw [ite_eq_right h2', ite_eq_right h2]
                    by_cases h3 : q.val = (overPort cfg.c).val
                    · have h3' : q.val = (overPort cfg'.c).val := h3
                      rw [ite_eq_left h3', ite_eq_left h3]; rfl
                    · have h3' : q.val ≠ (overPort cfg'.c).val := h3
                      rw [ite_eq_right h3', ite_eq_right h3]
                      by_cases h4 : q.val = (underPort cfg.c).val
                      · have h4' : q.val = (underPort cfg'.c).val := h4
                        rw [ite_eq_left h4', ite_eq_left h4]; rfl
                      · have h4' : q.val ≠ (underPort cfg'.c).val := h4
                        rw [ite_eq_right h4', ite_eq_right h4]
                        by_cases h5 : q.val = (underPort cfg.b).val
                        · have h5' : q.val = (underPort cfg'.b).val := h5
                          rw [ite_eq_left h5', ite_eq_left h5]; rfl
                        · have h5' : q.val ≠ (underPort cfg'.b).val := h5
                          rw [ite_eq_right h5', ite_eq_right h5]
                          by_cases h6 : q.val = (underPort cfg.a).val
                          · have h6' : q.val = (underPort cfg'.a).val := h6
                            rw [ite_eq_left h6', ite_eq_left h6]; rfl
                          · have h6' : q.val ≠ (underPort cfg'.a).val := h6
                            rw [ite_eq_right h6', ite_eq_right h6]
              have hCycBwdL : ∀ (q : Fin (2 * (LinkDiagram.disjointUnion first other).crossings))
                  (hq : q.val < 2 * c₁),
                  ((r3Cycle cfg').backward q).val = ((r3Cycle cfg).backward ⟨q.val, hq⟩).val := fun q hq => by
                let bq := (r3Cycle cfg).backward ⟨q.val, hq⟩
                have hbqLt : bq.val < 2 * (LinkDiagram.disjointUnion first other).crossings := by
                  have := bq.isLt; change bq.val < 2 * (c₁ + cE); omega0
                have h := hCycL ⟨bq.val, hbqLt⟩ bq.isLt
                have hEq : (r3Cycle cfg').forward ⟨bq.val, hbqLt⟩ = q :=
                  Fin.ext (h.trans (congrArg Fin.val ((r3Cycle cfg).forward_backward ⟨q.val, hq⟩)))
                have hB := congrArg (r3Cycle cfg').backward hEq
                rw [(r3Cycle cfg').backward_forward] at hB
                exact congrArg Fin.val hB.symm
              have hCycR : ∀ (q : Fin (2 * (LinkDiagram.disjointUnion first other).crossings)),
                  ¬ (q.val < 2 * c₁) → (r3Cycle cfg').forward q = q := fun q hq => by
                have ha := cfg.a.isLt; have hb := cfg.b.isLt; have hc := cfg.c.isLt
                change r3CycleFwd cfg' q = q
                unfold r3CycleFwd
                rw [ite_eq_right (by change q.val ≠ 2 * cfg.a.val; omega0),
                    ite_eq_right (by change q.val ≠ 2 * cfg.b.val; omega0),
                    ite_eq_right (by change q.val ≠ 2 * cfg.c.val; omega0),
                    ite_eq_right (by change q.val ≠ 2 * cfg.c.val + 1; omega0),
                    ite_eq_right (by change q.val ≠ 2 * cfg.b.val + 1; omega0),
                    ite_eq_right (by change q.val ≠ 2 * cfg.a.val + 1; omega0)]
              have hCycBwdR : ∀ (q : Fin (2 * (LinkDiagram.disjointUnion first other).crossings)),
                  ¬ (q.val < 2 * c₁) → (r3Cycle cfg').backward q = q := fun q hq => by
                have h := congrArg (r3Cycle cfg').backward (hCycR q hq)
                rw [(r3Cycle cfg').backward_forward] at h
                exact h.symm
              by_cases hp : p0.val < 2 * c₁
              · refine (disjointUnion_glue_left (slideR3 first cfg) other p0 hp).trans ?_
                change ((r3Cycle cfg).forward (first.glue.forward ((r3Cycle cfg).backward ⟨p0.val, hp⟩))).val =
                  ((r3Cycle cfg').forward ((LinkDiagram.disjointUnion first other).glue.forward
                    ((r3Cycle cfg').backward p0))).val
                have hBL := hCycBwdL p0 hp
                have hBLLt : ((r3Cycle cfg').backward p0).val < 2 * c₁ := by
                  rw [hBL]; exact ((r3Cycle cfg).backward ⟨p0.val, hp⟩).isLt
                have hGL := disjointUnion_glue_left first other ((r3Cycle cfg').backward p0) hBLLt
                have hGLLt : ((LinkDiagram.disjointUnion first other).glue.forward
                    ((r3Cycle cfg').backward p0)).val < 2 * c₁ := by
                  rw [hGL]; exact (first.glue.forward _).isLt
                rw [hCycL _ hGLLt]
                have hFin1 : (⟨((r3Cycle cfg').backward p0).val, hBLLt⟩ : Fin (2 * c₁)) =
                    (r3Cycle cfg).backward ⟨p0.val, hp⟩ := Fin.ext hBL
                have hFin2 : (⟨((LinkDiagram.disjointUnion first other).glue.forward
                    ((r3Cycle cfg').backward p0)).val, hGLLt⟩ : Fin (2 * c₁)) =
                    first.glue.forward ((r3Cycle cfg).backward ⟨p0.val, hp⟩) :=
                  Fin.ext (by rw [hGL, hFin1])
                rw [hFin2]
              · refine (disjointUnion_glue_right (slideR3 first cfg) other p0 hp).trans ?_
                change 2 * c₁ + (other.glue.forward ⟨p0.val - 2 * c₁, _⟩).val =
                  ((r3Cycle cfg').forward ((LinkDiagram.disjointUnion first other).glue.forward
                    ((r3Cycle cfg').backward p0))).val
                rw [hCycBwdR p0 hp]
                have hGR := disjointUnion_glue_right first other p0 hp
                have hGRGe : ¬ (((LinkDiagram.disjointUnion first other).glue.forward p0).val < 2 * c₁) := by
                  rw [hGR]; omega0
                rw [hCycR _ hGRGe, hGR] }))

/-- Reidemeister equivalence is a congruence in the left argument of `disjointUnion`. -/
theorem Equivalent.disjointUnion_left {first second : LinkDiagram}
    (equiv : Equivalent first second) (other : LinkDiagram) :
    Equivalent (LinkDiagram.disjointUnion first other) (LinkDiagram.disjointUnion second other) := by
  induction equiv with
  | refl D => exact Equivalent.refl (LinkDiagram.disjointUnion D other)
  | step m => exact m.disjointUnion_left other
  | symm _ ih => exact Equivalent.symm ih
  | trans _ _ ih₁ ih₂ => exact Equivalent.trans ih₁ ih₂

/-- Reidemeister equivalence is a congruence in the right argument of `disjointUnion`. -/
theorem Equivalent.disjointUnion_right (first : LinkDiagram) {second third : LinkDiagram}
    (equiv : Equivalent second third) :
    Equivalent (LinkDiagram.disjointUnion first second) (LinkDiagram.disjointUnion first third) :=
  Equivalent.trans
    (Equivalent.step (Move.iso (LinkDiagram.disjointUnion_comm_iso first second)))
    (Equivalent.trans
      (equiv.disjointUnion_left first)
      (Equivalent.step (Move.iso (LinkDiagram.disjointUnion_comm_iso third first))))

/-- Reidemeister equivalence is a full two-sided congruence with respect to `LinkDiagram.disjointUnion`. -/
theorem Equivalent.disjointUnion {first₁ first₂ second₁ second₂ : LinkDiagram}
    (h₁ : Equivalent first₁ first₂) (h₂ : Equivalent second₁ second₂) :
    Equivalent (LinkDiagram.disjointUnion first₁ second₁)
      (LinkDiagram.disjointUnion first₂ second₂) :=
  Equivalent.trans (h₁.disjointUnion_left second₁) (h₂.disjointUnion_right first₂)

end

end Purelib.Topology.Knot.Diagram.Reidemeister
