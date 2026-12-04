module

public import Purelib.Data.Fin.Bijection.Decomposition
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Closure.Basic
public import Purelib.Topology.Knot.Closure.Orbits
public import Purelib.Topology.Knot.Spatial.Polygon
public import Purelib.Topology.Knot.Torus.Basic
public import Purelib.Topology.Knot.Torus.Components
import Purelib.Topology.Knot.Torus.Linking
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.Int.Order
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Topology.Knot.Braid.Word.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Canonical rational spatial polygonal braid closure

Realizes any finite `Braid.Closure` as an explicit rational 3D polygonal link
in `ℚ³` using unit-separated lanes, three-segment crossing slabs at heights
`z ∈ {-1, 0, +1}`, and five-segment exterior closing arcs at `z = -3`.

Proves:
1. Constructive embeddedness (`spatialClosureCertificate`), supplying a unit-margin
   rational separating plane for every nonadjacent edge pair across all components.
2. Exact component correspondence (`spatialClosure_componentCount`), matching the
   spatial polygonal components one-to-one with `Orbits.decomposition closure`.
3. Immediate specialization to any `PowerSingularity` `(p, q)` torus link, giving
   its explicit rational polygonal embedding and `gcd(p, q)` component count.
-/

namespace Purelib.Topology.Knot.Spatial.BraidClosure

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Data.List
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Closure
open Purelib.Topology.Knot.Spatial.Polygon
open Purelib.Topology.Knot.Torus.Basic
open Purelib.Topology.Knot.Torus.Linking

public section

set_option genInjectivity false

/-! ## Strand trajectories through a braid word -/

/-- Lane position of `strand` after passing through the first `steps` generators of `word`. -/
@[expose] def strandPositionAfter {strands : Nat} (word : Word strands) (steps : Nat)
    (strand : Fin strands) : Fin strands :=
  match steps with
  | 0 => strand
  | t + 1 =>
      match word with
      | [] => strand
      | g :: rest => strandPositionAfter rest t (g.permutation.forward strand)

/-- Zero steps leave the strand position unchanged. -/
theorem strandPositionAfter_zero {strands : Nat} (word : Word strands) (strand : Fin strands) :
    strandPositionAfter word 0 strand = strand := by
  cases word <;> rfl

/-- After all `word.length` generators, `strandPositionAfter` agrees with `word.permutation.forward`. -/
theorem strandPositionAfter_length {strands : Nat} :
    ∀ (word : Word strands) (strand : Fin strands),
      strandPositionAfter word word.length strand = word.permutation.forward strand
  | [], _ => rfl
  | g :: rest, strand => strandPositionAfter_length rest (g.permutation.forward strand)

/-- Advancing by one generator applies that generator's adjacent transposition. -/
theorem strandPositionAfter_succ {strands : Nat} :
    ∀ (word : Word strands) (t : Nat) (ht : t < word.length) (strand : Fin strands),
      strandPositionAfter word (t + 1) strand =
        (word[t]'ht).permutation.forward (strandPositionAfter word t strand)
  | [], _, ht, _ => False.elim (Nat.not_lt_zero _ ht)
  | g :: rest, 0, _, strand => by
      change strandPositionAfter rest 0 (g.permutation.forward strand) =
        g.permutation.forward (strandPositionAfter (g :: rest) 0 strand)
      rw [strandPositionAfter_zero, strandPositionAfter_zero]
  | g :: rest, t + 1, ht, strand =>
      strandPositionAfter_succ rest t (Nat.lt_of_succ_lt_succ ht) (g.permutation.forward strand)

/-- Every finite bijection's forward map is injective. -/
private theorem perm_forward_injective {n : Nat} (perm : Bijection n n)
    {a b : Fin n} (h : perm.forward a = perm.forward b) : a = b := by
  rw [← perm.backward_forward a, ← perm.backward_forward b, h]

/-- Distinct starting strands remain at distinct lanes after any number of generators. -/
theorem strandPositionAfter_injective {strands : Nat} :
    ∀ (word : Word strands) (t : Nat) {s₁ s₂ : Fin strands},
      strandPositionAfter word t s₁ = strandPositionAfter word t s₂ → s₁ = s₂
  | word, 0, _, _, hEq => by
      rw [strandPositionAfter_zero, strandPositionAfter_zero] at hEq
      exact hEq
  | [], _ + 1, _, _, hEq => hEq
  | g :: rest, t + 1, _, _, hEq =>
      perm_forward_injective g.permutation (strandPositionAfter_injective rest t hEq)

/-- Crossing height `z ∈ {-1, 0, +1}` of a strand entering generator `g` at lane `u`. -/
@[expose] def crossingHeight {strands : Nat} (g : Generator strands) (u : Fin strands) : Int :=
  if u = g.left then
    match g.sign with
    | .positive => 1
    | .negative => -1
  else if u = g.right then
    match g.sign with
    | .positive => -1
    | .negative => 1
  else 0

/-- At `g.left`, the generator sends `g.left` to `g.right`. -/
private theorem generator_forward_left {strands : Nat} (g : Generator strands) :
    g.permutation.forward g.left = g.right := by
  change Transposition.swapIndices g.left g.right g.left = g.right
  unfold Transposition.swapIndices
  rw [ite_eq_left rfl]

/-- At `g.right`, the generator sends `g.right` to `g.left`. -/
private theorem generator_forward_right {strands : Nat} (g : Generator strands) :
    g.permutation.forward g.right = g.left := by
  change Transposition.swapIndices g.left g.right g.right = g.left
  unfold Transposition.swapIndices
  have hNe : g.right ≠ g.left := fun h => by
    have hv : g.index.val + 1 = g.index.val := congrArg Fin.val h
    omega0
  rw [ite_eq_right hNe, ite_eq_left rfl]

/-- At any passive lane `u ∉ {g.left, g.right}`, the generator fixes `u`. -/
private theorem generator_forward_passive {strands : Nat} (g : Generator strands) {u : Fin strands}
    (hL : u ≠ g.left) (hR : u ≠ g.right) : g.permutation.forward u = u := by
  change Transposition.swapIndices g.left g.right u = u
  unfold Transposition.swapIndices
  rw [ite_eq_right hL, ite_eq_right hR]

/-! ## Per-strand vertices, edges, and integer bounding boxes -/

/-- Number of polygonal vertices (and edges) per strand pass through `word` and its closing arc. -/
@[expose] def stepsPerStrand {strands : Nat} (word : Word strands) : Nat :=
  3 * word.length + 6

/-- The `step`-th rational 3D vertex along the spatial pass starting at lane `strand`. -/
@[expose] def strandVertex (closure : Braid.Closure) (strand : Fin closure.strands) (step : Nat) : Point3 :=
  let exitLane := closure.permutation.forward strand
  let xEnd : Int := 1 + 4 * (closure.word.length : Int)
  if h0 : step = 0 then
    Point3.ofInt 0 (strand.val : Int) 0
  else if hSlab : step ≤ 3 * closure.word.length then
    let t := (step - 1) / 3
    let phase := (step - 1) % 3
    have ht : t < closure.word.length := Division.div_lt_of_lt_mul (by omega0)
    let g := closure.word[t]'ht
    let u := strandPositionAfter closure.word t strand
    let v := g.permutation.forward u
    let h := crossingHeight g u
    let x₀ : Int := 1 + 4 * (t : Int)
    if phase = 0 then Point3.ofInt x₀ (u.val : Int) 0
    else if phase = 1 then Point3.ofInt (x₀ + 1) (u.val : Int) h
    else Point3.ofInt (x₀ + 3) (v.val : Int) h
  else if step = 3 * closure.word.length + 1 then
    Point3.ofInt xEnd (exitLane.val : Int) 0
  else if step = 3 * closure.word.length + 2 then
    Point3.ofInt (xEnd + 2 + (exitLane.val : Int)) (exitLane.val : Int) 0
  else if step = 3 * closure.word.length + 3 then
    Point3.ofInt (xEnd + 2 + (exitLane.val : Int)) (exitLane.val : Int) (-3)
  else if step = 3 * closure.word.length + 4 then
    Point3.ofInt (-(2 + (exitLane.val : Int))) (exitLane.val : Int) (-3)
  else
    Point3.ofInt (-(2 + (exitLane.val : Int))) (exitLane.val : Int) 0

/-- The `step`-th directed segment along the spatial pass starting at lane `strand`. -/
@[expose] def strandEdge (closure : Braid.Closure) (strand : Fin closure.strands)
    (step : Fin (stepsPerStrand closure.word)) : Segment3 :=
  if step.val + 1 < stepsPerStrand closure.word then
    ⟨strandVertex closure strand step.val, strandVertex closure strand (step.val + 1)⟩
  else
    ⟨strandVertex closure strand step.val,
      Point3.ofInt 0 ((closure.permutation.forward strand).val : Int) 0⟩

/-- Classification of the `3 * L + 6` steps along one strand pass. -/
private inductive StepKind (L : Nat) : Type
  | leadIn : StepKind L
  | slab0 (t : Fin L) : StepKind L
  | slab1 (t : Fin L) : StepKind L
  | slab2 (t : Fin L) : StepKind L
  | arcExit : StepKind L
  | arcDrop : StepKind L
  | arcReturn : StepKind L
  | arcRise : StepKind L
  | arcReenter : StepKind L

/-- Classify a step index `step < 3 * L + 6` into its structural `StepKind`. -/
private def classifyStep (L : Nat) (step : Fin (3 * L + 6)) : StepKind L :=
  if h0 : step.val = 0 then .leadIn
  else if hSlab : step.val ≤ 3 * L then
    let t : Fin L := ⟨(step.val - 1) / 3, Division.div_lt_of_lt_mul (by omega0)⟩
    let phase := (step.val - 1) % 3
    if phase = 0 then .slab0 t
    else if phase = 1 then .slab1 t
    else .slab2 t
  else if step.val = 3 * L + 1 then .arcExit
  else if step.val = 3 * L + 2 then .arcDrop
  else if step.val = 3 * L + 3 then .arcReturn
  else if step.val = 3 * L + 4 then .arcRise
  else .arcReenter

/-- Integer minimum of two integers. -/
private def intMin (a b : Int) : Int := if a ≤ b then a else b

/-- Integer maximum of two integers. -/
private def intMax (a b : Int) : Int := if a ≤ b then b else a

/-- Enclosing integer bounding box of `strandEdge closure strand step`. -/
private def strandEdgeBox (closure : Braid.Closure) (strand : Fin closure.strands)
    (step : Fin (stepsPerStrand closure.word)) : Box3 :=
  match classifyStep closure.word.length step with
  | .leadIn => ⟨0, 1, (strand.val : Int), (strand.val : Int), 0, 0⟩
  | .slab0 t =>
      let g := closure.word[t.val]'t.isLt
      let u := strandPositionAfter closure.word t.val strand
      let h := crossingHeight g u
      let x₀ : Int := 1 + 4 * (t.val : Int)
      ⟨x₀, x₀ + 1, (u.val : Int), (u.val : Int), intMin 0 h, intMax 0 h⟩
  | .slab1 t =>
      let g := closure.word[t.val]'t.isLt
      let u := strandPositionAfter closure.word t.val strand
      let v := g.permutation.forward u
      let h := crossingHeight g u
      let x₀ : Int := 1 + 4 * (t.val : Int)
      ⟨x₀ + 1, x₀ + 3, intMin (u.val : Int) (v.val : Int), intMax (u.val : Int) (v.val : Int), h, h⟩
  | .slab2 t =>
      let g := closure.word[t.val]'t.isLt
      let u := strandPositionAfter closure.word t.val strand
      let v := g.permutation.forward u
      let h := crossingHeight g u
      let x₀ : Int := 1 + 4 * (t.val : Int)
      ⟨x₀ + 3, x₀ + 4, (v.val : Int), (v.val : Int), intMin 0 h, intMax 0 h⟩
  | .arcExit =>
      let e : Int := ((closure.permutation.forward strand).val : Int)
      let xEnd : Int := 1 + 4 * (closure.word.length : Int)
      ⟨xEnd, xEnd + 2 + e, e, e, 0, 0⟩
  | .arcDrop =>
      let e : Int := ((closure.permutation.forward strand).val : Int)
      let xEnd : Int := 1 + 4 * (closure.word.length : Int)
      ⟨xEnd + 2 + e, xEnd + 2 + e, e, e, -3, 0⟩
  | .arcReturn =>
      let e : Int := ((closure.permutation.forward strand).val : Int)
      let xEnd : Int := 1 + 4 * (closure.word.length : Int)
      ⟨-(2 + e), xEnd + 2 + e, e, e, -3, -3⟩
  | .arcRise =>
      let e : Int := ((closure.permutation.forward strand).val : Int)
      ⟨-(2 + e), -(2 + e), e, e, -3, 0⟩
  | .arcReenter =>
      let e : Int := ((closure.permutation.forward strand).val : Int)
      ⟨-(2 + e), 0, e, e, 0, 0⟩

/-- Exact formula for `strandVertex` at `step = 1 + 3 * t + phase` (`t < L`, `phase < 3`). -/
private theorem strandVertex_slab (closure : Braid.Closure) (strand : Fin closure.strands)
    (t : Nat) (ht : t < closure.word.length) (phase : Nat) (hPhase : phase < 3) :
    let g := closure.word[t]'ht
    let u := strandPositionAfter closure.word t strand
    let v := g.permutation.forward u
    let h := crossingHeight g u
    let x₀ : Int := 1 + 4 * (t : Int)
    strandVertex closure strand (1 + 3 * t + phase) =
      if phase = 0 then Point3.ofInt x₀ (u.val : Int) 0
      else if phase = 1 then Point3.ofInt (x₀ + 1) (u.val : Int) h
      else Point3.ofInt (x₀ + 3) (v.val : Int) h := by
  unfold strandVertex
  have hNe0 : 1 + 3 * t + phase ≠ 0 := by omega0
  have hLe : 1 + 3 * t + phase ≤ 3 * closure.word.length := by omega0
  rw [dite_eq_right hNe0, dite_eq_left hLe]
  have hSub : 1 + 3 * t + phase - 1 = 3 * t + phase := by omega0
  have hDiv : (1 + 3 * t + phase - 1) / 3 = t := by
    rw [hSub]
    have h1 := Division.mul_add_div (divisor := 3) (by decide : 0 < 3) t phase
    have h2 : phase / 3 = 0 := Division.div_eq_of_lt hPhase
    omega0
  have hMod : (1 + 3 * t + phase - 1) % 3 = phase := by
    rw [hSub, Remainder.mul_add_mod, Remainder.mod_eq_of_lt hPhase]
  simp only [hDiv, hMod, -eq_self, -iff_self]
  rfl

/-- Exact formula for `strandVertex` at the entry of slab `t` (or `arcExit` when `t = L`). -/
private theorem strandVertex_slabBoundary (closure : Braid.Closure) (strand : Fin closure.strands)
    (t : Nat) (htLe : t ≤ closure.word.length) :
    strandVertex closure strand (1 + 3 * t) =
      Point3.ofInt (1 + 4 * (t : Int)) ((strandPositionAfter closure.word t strand).val : Int) 0 := by
  by_cases hLt : t < closure.word.length
  · have hEq := strandVertex_slab closure strand t hLt 0 (by decide)
    rw [Nat.add_zero] at hEq
    rw [hEq, ite_eq_left rfl]
  · have hEqT : t = closure.word.length := by omega0
    rw [hEqT, strandPositionAfter_length]
    unfold strandVertex
    have hNe0 : 1 + 3 * closure.word.length ≠ 0 := by omega0
    have hNotLe : ¬ 1 + 3 * closure.word.length ≤ 3 * closure.word.length := by omega0
    have hIsExit : 1 + 3 * closure.word.length = 3 * closure.word.length + 1 := by omega0
    rw [dite_eq_right hNe0, dite_eq_right hNotLe, ite_eq_left hIsExit]
    rfl

/-- Exact endpoints of `strandEdge` for each `StepKind`. -/
private theorem strandEdge_eq_of_classify (closure : Braid.Closure) (strand : Fin closure.strands)
    (step : Fin (stepsPerStrand closure.word)) :
    let L := closure.word.length
    let e : Int := ((closure.permutation.forward strand).val : Int)
    let xEnd : Int := 1 + 4 * (L : Int)
    strandEdge closure strand step =
      match classifyStep L step with
      | .leadIn =>
          ⟨Point3.ofInt 0 (strand.val : Int) 0, Point3.ofInt 1 (strand.val : Int) 0⟩
      | .slab0 t =>
          let g := closure.word[t.val]'t.isLt
          let u := strandPositionAfter closure.word t.val strand
          let h := crossingHeight g u
          let x₀ : Int := 1 + 4 * (t.val : Int)
          ⟨Point3.ofInt x₀ (u.val : Int) 0, Point3.ofInt (x₀ + 1) (u.val : Int) h⟩
      | .slab1 t =>
          let g := closure.word[t.val]'t.isLt
          let u := strandPositionAfter closure.word t.val strand
          let v := g.permutation.forward u
          let h := crossingHeight g u
          let x₀ : Int := 1 + 4 * (t.val : Int)
          ⟨Point3.ofInt (x₀ + 1) (u.val : Int) h, Point3.ofInt (x₀ + 3) (v.val : Int) h⟩
      | .slab2 t =>
          let g := closure.word[t.val]'t.isLt
          let u := strandPositionAfter closure.word t.val strand
          let v := g.permutation.forward u
          let h := crossingHeight g u
          let x₀ : Int := 1 + 4 * (t.val : Int)
          ⟨Point3.ofInt (x₀ + 3) (v.val : Int) h, Point3.ofInt (x₀ + 4) (v.val : Int) 0⟩
      | .arcExit =>
          ⟨Point3.ofInt xEnd e 0, Point3.ofInt (xEnd + 2 + e) e 0⟩
      | .arcDrop =>
          ⟨Point3.ofInt (xEnd + 2 + e) e 0, Point3.ofInt (xEnd + 2 + e) e (-3)⟩
      | .arcReturn =>
          ⟨Point3.ofInt (xEnd + 2 + e) e (-3), Point3.ofInt (-(2 + e)) e (-3)⟩
      | .arcRise =>
          ⟨Point3.ofInt (-(2 + e)) e (-3), Point3.ofInt (-(2 + e)) e 0⟩
      | .arcReenter =>
          ⟨Point3.ofInt (-(2 + e)) e 0, Point3.ofInt 0 e 0⟩ := by
  dsimp only
  let L := closure.word.length
  have hStepLt : step.val < 3 * L + 6 := step.isLt
  unfold strandEdge classifyStep stepsPerStrand
  by_cases h0 : step.val = 0
  · have hNextLt : step.val + 1 < 3 * L + 6 := by omega0
    rw [ite_eq_left hNextLt, dite_eq_left h0]
    have hStart : strandVertex closure strand step.val = Point3.ofInt 0 (strand.val : Int) 0 := by
      unfold strandVertex; rw [dite_eq_left h0]
    have hEnd : strandVertex closure strand (step.val + 1) = Point3.ofInt 1 (strand.val : Int) 0 := by
      have h1 : step.val + 1 = 1 + 3 * 0 := by omega0
      rw [h1, strandVertex_slabBoundary closure strand 0 (Nat.zero_le _), strandPositionAfter_zero]
      rfl
    rw [hStart, hEnd]
  · rw [dite_eq_right h0]
    by_cases hSlab : step.val ≤ 3 * L
    · have hNextLt : step.val + 1 < 3 * L + 6 := by omega0
      rw [ite_eq_left hNextLt, dite_eq_left hSlab]
      set t : Nat := (step.val - 1) / 3
      set phase : Nat := (step.val - 1) % 3
      have ht : t < L := Division.div_lt_of_lt_mul (by omega0)
      have hPhaseLt : phase < 3 := Nat.mod_lt (step.val - 1) (by decide)
      have hDivMod : phase + 3 * t = step.val - 1 := Division.mod_add_div (step.val - 1) 3
      have hStepEq : step.val = 1 + 3 * t + phase := by omega0
      by_cases hp0 : phase = 0
      · rw [ite_eq_left hp0]
        have hS : strandVertex closure strand step.val =
            Point3.ofInt (1 + 4 * (t : Int)) ((strandPositionAfter closure.word t strand).val : Int) 0 := by
          rw [hStepEq, strandVertex_slab closure strand t ht phase hPhaseLt, ite_eq_left hp0]
        have hF : strandVertex closure strand (step.val + 1) =
            Point3.ofInt (1 + 4 * (t : Int) + 1) ((strandPositionAfter closure.word t strand).val : Int)
              (crossingHeight (closure.word[t]'ht) (strandPositionAfter closure.word t strand)) := by
          have h1 : step.val + 1 = 1 + 3 * t + 1 := by omega0
          rw [h1, strandVertex_slab closure strand t ht 1 (by decide)]
          rfl
        rw [hS, hF]
      · rw [ite_eq_right hp0]
        by_cases hp1 : phase = 1
        · rw [ite_eq_left hp1]
          have hS : strandVertex closure strand step.val =
              Point3.ofInt (1 + 4 * (t : Int) + 1) ((strandPositionAfter closure.word t strand).val : Int)
                (crossingHeight (closure.word[t]'ht) (strandPositionAfter closure.word t strand)) := by
            rw [hStepEq, strandVertex_slab closure strand t ht phase hPhaseLt, ite_eq_right hp0, ite_eq_left hp1]
          have hF : strandVertex closure strand (step.val + 1) =
              Point3.ofInt (1 + 4 * (t : Int) + 3)
                (((closure.word[t]'ht).permutation.forward (strandPositionAfter closure.word t strand)).val : Int)
                (crossingHeight (closure.word[t]'ht) (strandPositionAfter closure.word t strand)) := by
            have h2 : step.val + 1 = 1 + 3 * t + 2 := by omega0
            rw [h2, strandVertex_slab closure strand t ht 2 (by decide)]
            rfl
          rw [hS, hF]
        · rw [ite_eq_right hp1]
          have hp2 : phase = 2 := by omega0
          have hS : strandVertex closure strand step.val =
              Point3.ofInt (1 + 4 * (t : Int) + 3)
                (((closure.word[t]'ht).permutation.forward (strandPositionAfter closure.word t strand)).val : Int)
                (crossingHeight (closure.word[t]'ht) (strandPositionAfter closure.word t strand)) := by
            rw [hStepEq, strandVertex_slab closure strand t ht phase hPhaseLt, ite_eq_right hp0, ite_eq_right hp1]
          have hF : strandVertex closure strand (step.val + 1) =
              Point3.ofInt (1 + 4 * (t : Int) + 4)
                (((closure.word[t]'ht).permutation.forward (strandPositionAfter closure.word t strand)).val : Int)
                0 := by
            have hNextEq : step.val + 1 = 1 + 3 * (t + 1) := by omega0
            rw [hNextEq, strandVertex_slabBoundary closure strand (t + 1) ht,
              strandPositionAfter_succ closure.word t ht strand]
            have hX : (1 : Int) + 4 * ((t + 1 : Nat) : Int) = 1 + 4 * (t : Int) + 4 := by
              rw [Int.natCast_add]; omega0
            rw [hX]
          rw [hS, hF]
    · rw [dite_eq_right hSlab]
      by_cases hE : step.val = 3 * L + 1
      · have hNextLt : step.val + 1 < 3 * L + 6 := by omega0
        rw [ite_eq_left hNextLt, ite_eq_left hE]
        unfold strandVertex
        rw [dite_eq_right h0, dite_eq_right hSlab, ite_eq_left hE,
          dite_eq_right (by omega0 : step.val + 1 ≠ 0),
          dite_eq_right (by omega0 : ¬ step.val + 1 ≤ 3 * L),
          ite_eq_right (by omega0 : step.val + 1 ≠ 3 * L + 1),
          ite_eq_left (by omega0 : step.val + 1 = 3 * L + 2)]
      · rw [ite_eq_right hE]
        by_cases hD : step.val = 3 * L + 2
        · have hNextLt : step.val + 1 < 3 * L + 6 := by omega0
          rw [ite_eq_left hNextLt, ite_eq_left hD]
          unfold strandVertex
          rw [dite_eq_right h0, dite_eq_right hSlab, ite_eq_right hE, ite_eq_left hD,
            dite_eq_right (by omega0 : step.val + 1 ≠ 0),
            dite_eq_right (by omega0 : ¬ step.val + 1 ≤ 3 * L),
            ite_eq_right (by omega0 : step.val + 1 ≠ 3 * L + 1),
            ite_eq_right (by omega0 : step.val + 1 ≠ 3 * L + 2),
            ite_eq_left (by omega0 : step.val + 1 = 3 * L + 3)]
        · rw [ite_eq_right hD]
          by_cases hRet : step.val = 3 * L + 3
          · have hNextLt : step.val + 1 < 3 * L + 6 := by omega0
            rw [ite_eq_left hNextLt, ite_eq_left hRet]
            unfold strandVertex
            rw [dite_eq_right h0, dite_eq_right hSlab, ite_eq_right hE, ite_eq_right hD, ite_eq_left hRet,
              dite_eq_right (by omega0 : step.val + 1 ≠ 0),
              dite_eq_right (by omega0 : ¬ step.val + 1 ≤ 3 * L),
              ite_eq_right (by omega0 : step.val + 1 ≠ 3 * L + 1),
              ite_eq_right (by omega0 : step.val + 1 ≠ 3 * L + 2),
              ite_eq_right (by omega0 : step.val + 1 ≠ 3 * L + 3),
              ite_eq_left (by omega0 : step.val + 1 = 3 * L + 4)]
          · rw [ite_eq_right hRet]
            by_cases hRise : step.val = 3 * L + 4
            · have hNextLt : step.val + 1 < 3 * L + 6 := by omega0
              rw [ite_eq_left hNextLt, ite_eq_left hRise]
              unfold strandVertex
              rw [dite_eq_right h0, dite_eq_right hSlab, ite_eq_right hE, ite_eq_right hD,
                ite_eq_right hRet, ite_eq_left hRise,
                dite_eq_right (by omega0 : step.val + 1 ≠ 0),
                dite_eq_right (by omega0 : ¬ step.val + 1 ≤ 3 * L),
                ite_eq_right (by omega0 : step.val + 1 ≠ 3 * L + 1),
                ite_eq_right (by omega0 : step.val + 1 ≠ 3 * L + 2),
                ite_eq_right (by omega0 : step.val + 1 ≠ 3 * L + 3),
                ite_eq_right (by omega0 : step.val + 1 ≠ 3 * L + 4)]
            · rw [ite_eq_right hRise]
              have hLast : ¬ step.val + 1 < 3 * L + 6 := by omega0
              rw [ite_eq_right hLast]
              unfold strandVertex
              rw [dite_eq_right h0, dite_eq_right hSlab, ite_eq_right hE, ite_eq_right hD,
                ite_eq_right hRet, ite_eq_right hRise]

/-- Helper: prove box membership for an integer-lattice point with explicit integer bounds. -/
private theorem boxPoint {xMin xMax yMin yMax zMin zMax x y z : Int}
    (hx1 : xMin ≤ x) (hx2 : x ≤ xMax) (hy1 : yMin ≤ y) (hy2 : y ≤ yMax)
    (hz1 : zMin ≤ z) (hz2 : z ≤ zMax) :
    (⟨xMin, xMax, yMin, yMax, zMin, zMax⟩ : Box3).ContainsPoint (Point3.ofInt x y z) :=
  Box3.containsPoint_ofInt hx1 hx2 hy1 hy2 hz1 hz2

/-- Every edge of every strand pass is contained in its integer bounding box. -/
private theorem strandEdge_in_box (closure : Braid.Closure) (strand : Fin closure.strands)
    (step : Fin (stepsPerStrand closure.word)) :
    (strandEdgeBox closure strand step).ContainsSegment (strandEdge closure strand step) := by
  have hMinL (a b : Int) : intMin a b ≤ a := by
    unfold intMin; by_cases h : a ≤ b
    · exact (ite_eq_left h).symm ▸ Purelib.Data.Int.Order.le_refl a
    · exact (ite_eq_right h).symm ▸ (by omega0 : b ≤ a)
  have hMinR (a b : Int) : intMin a b ≤ b := by
    unfold intMin; by_cases h : a ≤ b
    · exact (ite_eq_left h).symm ▸ h
    · exact (ite_eq_right h).symm ▸ Purelib.Data.Int.Order.le_refl b
  have hMaxL (a b : Int) : a ≤ intMax a b := by
    unfold intMax; by_cases h : a ≤ b
    · exact (ite_eq_left h).symm ▸ h
    · exact (ite_eq_right h).symm ▸ Purelib.Data.Int.Order.le_refl a
  have hMaxR (a b : Int) : b ≤ intMax a b := by
    unfold intMax; by_cases h : a ≤ b
    · exact (ite_eq_left h).symm ▸ Purelib.Data.Int.Order.le_refl b
    · exact (ite_eq_right h).symm ▸ (by omega0 : b ≤ a)
  rw [strandEdge_eq_of_classify closure strand step]
  unfold strandEdgeBox
  cases classifyStep closure.word.length step with
  | leadIn =>
      dsimp only
      exact ⟨boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (by omega0) (by omega0),
        boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (by omega0) (by omega0)⟩
  | slab0 t =>
      dsimp only
      exact ⟨boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (hMinL _ _) (hMaxL _ _),
        boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (hMinR _ _) (hMaxR _ _)⟩
  | slab1 t =>
      dsimp only
      exact ⟨boxPoint (by omega0) (by omega0) (hMinL _ _) (hMaxL _ _) (by omega0) (by omega0),
        boxPoint (by omega0) (by omega0) (hMinR _ _) (hMaxR _ _) (by omega0) (by omega0)⟩
  | slab2 t =>
      dsimp only
      exact ⟨boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (hMinR _ _) (hMaxR _ _),
        boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (hMinL _ _) (hMaxL _ _)⟩
  | arcExit =>
      dsimp only
      exact ⟨boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (by omega0) (by omega0),
        boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (by omega0) (by omega0)⟩
  | arcDrop =>
      dsimp only
      exact ⟨boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (by omega0) (by omega0),
        boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (by omega0) (by omega0)⟩
  | arcReturn =>
      dsimp only
      exact ⟨boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (by omega0) (by omega0),
        boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (by omega0) (by omega0)⟩
  | arcRise =>
      dsimp only
      exact ⟨boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (by omega0) (by omega0),
        boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (by omega0) (by omega0)⟩
  | arcReenter =>
      dsimp only
      exact ⟨boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (by omega0) (by omega0),
        boxPoint (by omega0) (by omega0) (by omega0) (by omega0) (by omega0) (by omega0)⟩

/-- Helper: two integer-lattice points with different `x` coordinates are distinct. -/
private theorem ofInt_ne_of_x_ne {x₁ x₂ y₁ y₂ z₁ z₂ : Int} (h : x₁ ≠ x₂) :
    Point3.ofInt x₁ y₁ z₁ ≠ Point3.ofInt x₂ y₂ z₂ := by
  intro hEq
  have hx := congrArg (fun p => p.x.num) hEq
  exact h hx

/-- Helper: two integer-lattice points with different `z` coordinates are distinct. -/
private theorem ofInt_ne_of_z_ne {x₁ x₂ y₁ y₂ z₁ z₂ : Int} (h : z₁ ≠ z₂) :
    Point3.ofInt x₁ y₁ z₁ ≠ Point3.ofInt x₂ y₂ z₂ := by
  intro hEq
  have hz := congrArg (fun p => p.z.num) hEq
  exact h hz

/-- Every edge of every strand pass is nondegenerate. -/
private theorem strandEdge_nondegenerate (closure : Braid.Closure) (strand : Fin closure.strands)
    (step : Fin (stepsPerStrand closure.word)) :
    (strandEdge closure strand step).Nondegenerate := by
  unfold Segment3.Nondegenerate
  rw [strandEdge_eq_of_classify closure strand step]
  cases classifyStep closure.word.length step with
  | leadIn => exact ofInt_ne_of_x_ne (by omega0)
  | slab0 t => exact ofInt_ne_of_x_ne (by omega0)
  | slab1 t => exact ofInt_ne_of_x_ne (by omega0)
  | slab2 t => exact ofInt_ne_of_x_ne (by omega0)
  | arcExit => exact ofInt_ne_of_x_ne (by omega0)
  | arcDrop => exact ofInt_ne_of_z_ne (by omega0)
  | arcReturn => exact ofInt_ne_of_x_ne (by omega0)
  | arcRise => exact ofInt_ne_of_z_ne (by omega0)
  | arcReenter => exact ofInt_ne_of_x_ne (by omega0)

/-! ## Uniform pairwise axis separation for all nonadjacent strand edges -/

/-- Adjacency relation on global `(strand, step)` edge coordinates across the braid closure. -/
private def StrandEdgeAdjacent (closure : Braid.Closure)
    (s₁ s₂ : Fin closure.strands) (step₁ step₂ : Fin (stepsPerStrand closure.word)) : Prop :=
  (s₁ = s₂ ∧ (step₁ = step₂ ∨ step₁.val + 1 = step₂.val ∨ step₂.val + 1 = step₁.val)) ∨
  (step₁.val = 3 * closure.word.length + 5 ∧ step₂.val = 0 ∧ closure.permutation.forward s₁ = s₂) ∨
  (step₂.val = 3 * closure.word.length + 5 ∧ step₁.val = 0 ∧ closure.permutation.forward s₂ = s₁)

/-- Propositional axis disjointness of two integer bounding boxes (gap ≥ 1 along some axis). -/
private def BoxDisjoint (b₁ b₂ : Box3) : Prop :=
  b₁.xMax + 1 ≤ b₂.xMin ∨ b₂.xMax + 1 ≤ b₁.xMin ∨
  b₁.yMax + 1 ≤ b₂.yMin ∨ b₂.yMax + 1 ≤ b₁.yMin ∨
  b₁.zMax + 1 ≤ b₂.zMin ∨ b₂.zMax + 1 ≤ b₁.zMin

/-- Symmetry of propositional box disjointness. -/
private theorem BoxDisjoint.symm {b₁ b₂ : Box3} (h : BoxDisjoint b₁ b₂) : BoxDisjoint b₂ b₁ := by
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- Constructively extract a `Box3.AxisSeparation` witness from `BoxDisjoint`. -/
private def findAxisSeparation (b₁ b₂ : Box3) (h : BoxDisjoint b₁ b₂) :
    Box3.AxisSeparation b₁ b₂ :=
  if h1 : b₁.xMax + 1 ≤ b₂.xMin then .xLt h1
  else if h2 : b₂.xMax + 1 ≤ b₁.xMin then .xGt h2
  else if h3 : b₁.yMax + 1 ≤ b₂.yMin then .yLt h3
  else if h4 : b₂.yMax + 1 ≤ b₁.yMin then .yGt h4
  else if h5 : b₁.zMax + 1 ≤ b₂.zMin then .zLt h5
  else .zGt (by
    rcases h with hx1 | hx2 | hy1 | hy2 | hz1 | hz2
    · exact False.elim (h1 hx1)
    · exact False.elim (h2 hx2)
    · exact False.elim (h3 hy1)
    · exact False.elim (h4 hy2)
    · exact False.elim (h5 hz1)
    · exact hz2)

/-- Recover the exact natural value of `step` from its `classifyStep` classification. -/
private theorem stepVal_of_classify (L : Nat) (step : Fin (3 * L + 6)) :
    match classifyStep L step with
    | .leadIn => step.val = 0
    | .slab0 t => step.val = 1 + 3 * t.val
    | .slab1 t => step.val = 2 + 3 * t.val
    | .slab2 t => step.val = 3 + 3 * t.val
    | .arcExit => step.val = 3 * L + 1
    | .arcDrop => step.val = 3 * L + 2
    | .arcReturn => step.val = 3 * L + 3
    | .arcRise => step.val = 3 * L + 4
    | .arcReenter => step.val = 3 * L + 5 := by
  have hLt := step.isLt
  unfold classifyStep
  by_cases h0 : step.val = 0
  · rw [dite_eq_left h0]; exact h0
  · rw [dite_eq_right h0]
    by_cases hSlab : step.val ≤ 3 * L
    · rw [dite_eq_left hSlab]
      have hDivMod := Division.mod_add_div (step.val - 1) 3
      have hModLt := Nat.mod_lt (step.val - 1) (by decide : 0 < 3)
      by_cases hp0 : (step.val - 1) % 3 = 0
      · rw [ite_eq_left hp0]; dsimp only; omega0
      · rw [ite_eq_right hp0]
        by_cases hp1 : (step.val - 1) % 3 = 1
        · rw [ite_eq_left hp1]; dsimp only; omega0
        · rw [ite_eq_right hp1]; dsimp only; omega0
    · rw [dite_eq_right hSlab]
      by_cases h1 : step.val = 3 * L + 1
      · rw [ite_eq_left h1]; exact h1
      · rw [ite_eq_right h1]
        by_cases h2 : step.val = 3 * L + 2
        · rw [ite_eq_left h2]; exact h2
        · rw [ite_eq_right h2]
          by_cases h3 : step.val = 3 * L + 3
          · rw [ite_eq_left h3]; exact h3
          · rw [ite_eq_right h3]
            by_cases h4 : step.val = 3 * L + 4
            · rw [ite_eq_left h4]; exact h4
            · rw [ite_eq_right h4]; omega0

/-- Helper: distinct natural numbers have integer gap at least `1` in one direction. -/
private theorem int_gap_of_nat_ne {a b : Nat} (h : a ≠ b) :
    (a : Int) + 1 ≤ (b : Int) ∨ (b : Int) + 1 ≤ (a : Int) := by
  by_cases hLt : a < b
  · exact Or.inl (by omega0)
  · exact Or.inr (by omega0)

/-- Helper: `intMin a b ≤ a`. -/
private theorem intMin_le_left (a b : Int) : intMin a b ≤ a := by
  unfold intMin; by_cases h : a ≤ b
  · exact (ite_eq_left h).symm ▸ Purelib.Data.Int.Order.le_refl a
  · exact (ite_eq_right h).symm ▸ (by omega0 : b ≤ a)

/-- Helper: `intMin a b ≤ b`. -/
private theorem intMin_le_right (a b : Int) : intMin a b ≤ b := by
  unfold intMin; by_cases h : a ≤ b
  · exact (ite_eq_left h).symm ▸ h
  · exact (ite_eq_right h).symm ▸ Purelib.Data.Int.Order.le_refl b

/-- Helper: `a ≤ intMax a b`. -/
private theorem le_intMax_left (a b : Int) : a ≤ intMax a b := by
  unfold intMax; by_cases h : a ≤ b
  · exact (ite_eq_left h).symm ▸ h
  · exact (ite_eq_right h).symm ▸ Purelib.Data.Int.Order.le_refl a

/-- Helper: `b ≤ intMax a b`. -/
private theorem le_intMax_right (a b : Int) : b ≤ intMax a b := by
  unfold intMax; by_cases h : a ≤ b
  · exact (ite_eq_left h).symm ▸ Purelib.Data.Int.Order.le_refl b
  · exact (ite_eq_right h).symm ▸ (by omega0 : b ≤ a)

/-- Helper: `intMin a a = a`. -/
private theorem intMin_self (a : Int) : intMin a a = a := by
  unfold intMin; rw [ite_eq_left (Purelib.Data.Int.Order.le_refl a)]

/-- Helper: `intMax a a = a`. -/
private theorem intMax_self (a : Int) : intMax a a = a := by
  unfold intMax; rw [ite_eq_left (Purelib.Data.Int.Order.le_refl a)]

/-- Helper: `intMin a b = a` when `a ≤ b`. -/
private theorem intMin_of_le {a b : Int} (h : a ≤ b) : intMin a b = a := by
  unfold intMin; rw [ite_eq_left h]

/-- Helper: `intMax a b = b` when `a ≤ b`. -/
private theorem intMax_of_le {a b : Int} (h : a ≤ b) : intMax a b = b := by
  unfold intMax; rw [ite_eq_left h]

/-- Helper: `intMin a b = b` when `b < a`. -/
private theorem intMin_of_gt {a b : Int} (h : ¬ a ≤ b) : intMin a b = b := by
  unfold intMin; rw [ite_eq_right h]

/-- Helper: `intMax a b = a` when `b < a`. -/
private theorem intMax_of_gt {a b : Int} (h : ¬ a ≤ b) : intMax a b = a := by
  unfold intMax; rw [ite_eq_right h]

/-- Within one generator slab `g`, a crossing strand (`u₁`) and a distinct strand (`u₂`) are separated
either in `z` (when both cross) or in `y` (when at least one is passive). -/
private theorem slab_cross_sep {strands : Nat} (g : Generator strands) {u₁ u₂ : Fin strands}
    (hNe : u₁ ≠ u₂) :
    let v₁ := g.permutation.forward u₁
    let v₂ := g.permutation.forward u₂
    let h₁ := crossingHeight g u₁
    let h₂ := crossingHeight g u₂
    (intMax (u₁.val : Int) (v₁.val : Int) + 1 ≤ intMin (u₂.val : Int) (v₂.val : Int) ∨
     intMax (u₂.val : Int) (v₂.val : Int) + 1 ≤ intMin (u₁.val : Int) (v₁.val : Int)) ∨
    (intMax 0 h₁ + 1 ≤ h₂ ∨ h₂ + 1 ≤ intMin 0 h₁) ∧
    (intMax 0 h₂ + 1 ≤ h₁ ∨ h₁ + 1 ≤ intMin 0 h₂) := by
  have hNeVal : u₁.val ≠ u₂.val := fun h => hNe (Fin.ext h)
  have hIdxLt : g.index.val + 1 < strands := by have := g.index.isLt; omega0
  dsimp only
  by_cases h1L : u₁ = g.left
  · have hv1 : g.permutation.forward u₁ = g.right := h1L ▸ generator_forward_left g
    have hu1Val : u₁.val = g.index.val := congrArg Fin.val h1L
    have hv1Val : (g.permutation.forward u₁).val = g.index.val + 1 := congrArg Fin.val hv1
    by_cases h2R : u₂ = g.right
    · right
      have h2NotL : u₂ ≠ g.left := fun h => hNe (h1L.trans h.symm)
      unfold crossingHeight
      rw [ite_eq_left h1L, ite_eq_right h2NotL, ite_eq_left h2R]
      cases g.sign with
      | positive =>
          dsimp only
          rw [intMin_of_le (by decide : (0 : Int) ≤ 1), intMax_of_le (by decide : (0 : Int) ≤ 1),
            intMin_of_gt (by decide : ¬ (0 : Int) ≤ -1), intMax_of_gt (by decide : ¬ (0 : Int) ≤ -1)]
          exact ⟨Or.inr (by decide), Or.inl (by decide)⟩
      | negative =>
          dsimp only
          rw [intMin_of_le (by decide : (0 : Int) ≤ 1), intMax_of_le (by decide : (0 : Int) ≤ 1),
            intMin_of_gt (by decide : ¬ (0 : Int) ≤ -1), intMax_of_gt (by decide : ¬ (0 : Int) ≤ -1)]
          exact ⟨Or.inl (by decide), Or.inr (by decide)⟩
    · left
      have h2NotL : u₂ ≠ g.left := fun h => hNe (h1L.trans h.symm)
      have hv2 : g.permutation.forward u₂ = u₂ := generator_forward_passive g h2NotL h2R
      have hu2NeL : u₂.val ≠ g.index.val := fun h => h2NotL (Fin.ext h)
      have hu2NeR : u₂.val ≠ g.index.val + 1 := fun h => h2R (Fin.ext h)
      rw [hv2, hu1Val, hv1Val, intMin_self, intMax_self,
        intMax_of_le (by omega0), intMin_of_le (by omega0)]
      clear hNe h1L h2R h2NotL hv1 hv2
      by_cases hLt : u₂.val < g.index.val
      · exact Or.inr (by omega0)
      · exact Or.inl (by omega0)
  · by_cases h1R : u₁ = g.right
    · have hv1 : g.permutation.forward u₁ = g.left := h1R ▸ generator_forward_right g
      have hu1Val : u₁.val = g.index.val + 1 := congrArg Fin.val h1R
      have hv1Val : (g.permutation.forward u₁).val = g.index.val := congrArg Fin.val hv1
      by_cases h2L : u₂ = g.left
      · right
        unfold crossingHeight
        rw [ite_eq_right h1L, ite_eq_left h1R, ite_eq_left h2L]
        cases g.sign with
        | positive =>
            dsimp only
            rw [intMin_of_le (by decide : (0 : Int) ≤ 1), intMax_of_le (by decide : (0 : Int) ≤ 1),
              intMin_of_gt (by decide : ¬ (0 : Int) ≤ -1), intMax_of_gt (by decide : ¬ (0 : Int) ≤ -1)]
            exact ⟨Or.inl (by decide), Or.inr (by decide)⟩
        | negative =>
            dsimp only
            rw [intMin_of_le (by decide : (0 : Int) ≤ 1), intMax_of_le (by decide : (0 : Int) ≤ 1),
              intMin_of_gt (by decide : ¬ (0 : Int) ≤ -1), intMax_of_gt (by decide : ¬ (0 : Int) ≤ -1)]
            exact ⟨Or.inr (by decide), Or.inl (by decide)⟩
      · left
        have h2NotR : u₂ ≠ g.right := fun h => hNe (h1R.trans h.symm)
        have hv2 : g.permutation.forward u₂ = u₂ := generator_forward_passive g h2L h2NotR
        have hu2NeL : u₂.val ≠ g.index.val := fun h => h2L (Fin.ext h)
        have hu2NeR : u₂.val ≠ g.index.val + 1 := fun h => h2NotR (Fin.ext h)
        rw [hv2, hu1Val, hv1Val, intMin_self, intMax_self,
          intMax_of_gt (by omega0), intMin_of_gt (by omega0)]
        clear hNe h1L h1R h2L h2NotR hv1 hv2
        by_cases hLt : u₂.val < g.index.val
        · exact Or.inr (by omega0)
        · exact Or.inl (by omega0)
    · left
      have hv1 : g.permutation.forward u₁ = u₁ := generator_forward_passive g h1L h1R
      have hu1NeL : u₁.val ≠ g.index.val := fun h => h1L (Fin.ext h)
      have hu1NeR : u₁.val ≠ g.index.val + 1 := fun h => h1R (Fin.ext h)
      rw [hv1, intMin_self, intMax_self]
      by_cases h2L : u₂ = g.left
      · have hv2 : g.permutation.forward u₂ = g.right := h2L ▸ generator_forward_left g
        have hu2Val : u₂.val = g.index.val := congrArg Fin.val h2L
        have hv2Val : (g.permutation.forward u₂).val = g.index.val + 1 := congrArg Fin.val hv2
        rw [hu2Val, hv2Val, intMin_of_le (by omega0), intMax_of_le (by omega0)]
        clear hNe h1L h1R h2L hv1 hv2
        by_cases hLt : u₁.val < g.index.val
        · exact Or.inl (by omega0)
        · exact Or.inr (by omega0)
      · by_cases h2R : u₂ = g.right
        · have hv2 : g.permutation.forward u₂ = g.left := h2R ▸ generator_forward_right g
          have hu2Val : u₂.val = g.index.val + 1 := congrArg Fin.val h2R
          have hv2Val : (g.permutation.forward u₂).val = g.index.val := congrArg Fin.val hv2
          rw [hu2Val, hv2Val, intMin_of_gt (by omega0), intMax_of_gt (by omega0)]
          clear hNe h1L h1R h2L h2R hv1 hv2
          by_cases hLt : u₁.val < g.index.val
          · exact Or.inl (by omega0)
          · exact Or.inr (by omega0)
        · have hv2 : g.permutation.forward u₂ = u₂ := generator_forward_passive g h2L h2R
          rw [hv2, intMin_self, intMax_self]
          exact int_gap_of_nat_ne hNeVal

/-- Bound `z`-interval of `slab0`/`slab2` inside `[-1, 1]`. -/
private theorem crossingHeight_bounds {strands : Nat} (g : Generator strands) (u : Fin strands) :
    -1 ≤ crossingHeight g u ∧ crossingHeight g u ≤ 1 := by
  unfold crossingHeight
  by_cases h1 : u = g.left
  · rw [ite_eq_left h1]; cases g.sign <;> decide
  · rw [ite_eq_right h1]
    by_cases h2 : u = g.right
    · rw [ite_eq_left h2]; cases g.sign <;> decide
    · rw [ite_eq_right h2]; decide

/-- Minimum of `0` and `h ∈ [-1, 1]` is at least `-1`. -/
private theorem intMin_zero_ge_neg_one {h : Int} (hLo : -1 ≤ h) : -1 ≤ intMin 0 h := by
  unfold intMin; by_cases hLe : 0 ≤ h
  · rw [ite_eq_left hLe]; omega0
  · rw [ite_eq_right hLe]; omega0

/-- Every pair of nonadjacent strand edges has axis-disjoint bounding boxes. -/
private theorem strandEdgeBox_disjoint (closure : Braid.Closure)
    (s₁ s₂ : Fin closure.strands) (step₁ step₂ : Fin (stepsPerStrand closure.word))
    (hNonAdj : ¬ StrandEdgeAdjacent closure s₁ s₂ step₁ step₂) :
    BoxDisjoint (strandEdgeBox closure s₁ step₁) (strandEdgeBox closure s₂ step₂) := by
  let L := closure.word.length
  have hv₁ := stepVal_of_classify L step₁
  have hv₂ := stepVal_of_classify L step₂
  -- Helper to contradict `hNonAdj` when `s₁ = s₂` and steps differ by ≤ 1.
  have hDiffStrandOfAdj (hAdj : step₁ = step₂ ∨ step₁.val + 1 = step₂.val ∨ step₂.val + 1 = step₁.val) :
      s₁ ≠ s₂ := fun hEq => hNonAdj (Or.inl ⟨hEq, hAdj⟩)
  -- Helper for `y`-separation between two distinct lanes.
  have hYGap {a b : Fin closure.strands} (hNe : a ≠ b) :
      (a.val : Int) + 1 ≤ (b.val : Int) ∨ (b.val : Int) + 1 ≤ (a.val : Int) :=
    int_gap_of_nat_ne (fun h => hNe (Fin.ext h))
  have hExitNe {a b : Fin closure.strands} (hNe : a ≠ b) :
      closure.permutation.forward a ≠ closure.permutation.forward b :=
    fun h => hNe (perm_forward_injective closure.permutation h)
  unfold strandEdgeBox
  -- Case split on the 9×9 classification of `(step₁, step₂)`.
  generalize hc₁ : classifyStep L step₁ = k₁ at hv₁ ⊢
  generalize hc₂ : classifyStep L step₂ = k₂ at hv₂ ⊢
  cases k₁ <;> cases k₂ <;> dsimp only [BoxDisjoint]
  -- 1. leadIn vs all 9
  · -- leadIn vs leadIn
    have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inl (Fin.ext (hv₁.trans hv₂.symm)))
    rcases hYGap hNe with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · -- leadIn vs slab0 t₂
    rename_i t₂
    by_cases ht0 : t₂.val = 0
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inl (by omega0)))
      have hU : strandPositionAfter closure.word t₂.val s₂ = s₂ := by rw [ht0, strandPositionAfter_zero]
      rw [hU]
      rcases hYGap hNe with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (by omega0)
  · -- leadIn vs slab1 t₂
    rename_i t₂; exact Or.inl (by omega0)
  · -- leadIn vs slab2 t₂
    rename_i t₂; exact Or.inl (by omega0)
  · -- leadIn vs arcExit
    by_cases hL0 : L = 0
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inl (by omega0)))
      have hPerm : closure.permutation.forward s₂ = s₂ := by
        have hW : closure.word = [] := List.eq_nil_of_length_eq_zero hL0
        change closure.word.permutation.forward s₂ = s₂
        rw [hW]; rfl
      rw [hPerm]
      rcases hYGap hNe with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (by omega0)
  · -- leadIn vs arcDrop
    exact Or.inl (by omega0)
  · -- leadIn vs arcReturn
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega0)))))
  · -- leadIn vs arcRise
    exact Or.inr (Or.inl (by omega0))
  · -- leadIn vs arcReenter
    have hNe : s₁ ≠ closure.permutation.forward s₂ := fun hEq =>
      hNonAdj (Or.inr (Or.inr ⟨hv₂, hv₁, hEq.symm⟩))
    rcases hYGap hNe with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  -- 2. slab0 t₁ vs all 9
  · -- slab0 vs leadIn
    rename_i t₁
    by_cases ht0 : t₁.val = 0
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inr (by omega0)))
      have hU : strandPositionAfter closure.word t₁.val s₁ = s₁ := by rw [ht0, strandPositionAfter_zero]
      rw [hU]
      rcases hYGap hNe with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl (by omega0))
  · -- slab0 t₁ vs slab0 t₂
    rename_i t₁ t₂
    by_cases hEqT : t₁.val = t₂.val
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inl (Fin.ext (by omega0)))
      have hTFin : t₁ = t₂ := Fin.ext hEqT
      subst hTFin
      have hUNe : strandPositionAfter closure.word t₁.val s₁ ≠ strandPositionAfter closure.word t₁.val s₂ :=
        fun h => hNe (strandPositionAfter_injective closure.word t₁.val h)
      rcases hYGap hUNe with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · by_cases hLt : t₁.val < t₂.val
      · exact Or.inl (by omega0)
      · exact Or.inr (Or.inl (by omega0))
  · -- slab0 t₁ vs slab1 t₂
    rename_i t₁ t₂
    by_cases hEqT : t₁.val = t₂.val
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inl (by omega0)))
      have hTFin : t₁ = t₂ := Fin.ext hEqT
      subst hTFin
      have hUNe : strandPositionAfter closure.word t₁.val s₁ ≠ strandPositionAfter closure.word t₁.val s₂ :=
        fun h => hNe (strandPositionAfter_injective closure.word t₁.val h)
      rcases slab_cross_sep (closure.word[t₁.val]'t₁.isLt) hUNe with (hy | hy) | ⟨hz, _⟩
      · have hMinLe := le_intMax_left ((strandPositionAfter closure.word t₁.val s₁).val : Int)
            (((closure.word[t₁.val]'t₁.isLt).permutation.forward
              (strandPositionAfter closure.word t₁.val s₁)).val : Int)
        exact Or.inr (Or.inr (Or.inl (by omega0)))
      · have hGeMin := intMin_le_left ((strandPositionAfter closure.word t₁.val s₁).val : Int)
            (((closure.word[t₁.val]'t₁.isLt).permutation.forward
              (strandPositionAfter closure.word t₁.val s₁)).val : Int)
        exact Or.inr (Or.inr (Or.inr (Or.inl (by omega0))))
      · rcases hz with hz1 | hz2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hz2))))
    · by_cases hLt : t₁.val < t₂.val
      · exact Or.inl (by omega0)
      · exact Or.inr (Or.inl (by omega0))
  · -- slab0 t₁ vs slab2 t₂
    rename_i t₁ t₂
    by_cases hAdjT : t₂.val + 1 = t₁.val
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inr (by omega0)))
      have hU2 : (closure.word[t₂.val]'t₂.isLt).permutation.forward (strandPositionAfter closure.word t₂.val s₂) =
          strandPositionAfter closure.word t₁.val s₂ := by
        rw [← hAdjT]
        exact (strandPositionAfter_succ closure.word t₂.val t₂.isLt s₂).symm
      rw [hU2]
      have hUNe : strandPositionAfter closure.word t₁.val s₁ ≠ strandPositionAfter closure.word t₁.val s₂ :=
        fun h => hNe (strandPositionAfter_injective closure.word t₁.val h)
      rcases hYGap hUNe with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · by_cases hLt : t₁.val ≤ t₂.val
      · exact Or.inl (by omega0)
      · exact Or.inr (Or.inl (by omega0))
  · -- slab0 t₁ vs arcExit
    rename_i t₁; have := t₁.isLt; exact Or.inl (by omega0)
  · -- slab0 t₁ vs arcDrop
    rename_i t₁; have := t₁.isLt; exact Or.inl (by omega0)
  · -- slab0 t₁ vs arcReturn
    rename_i t₁
    have hLo := (crossingHeight_bounds (closure.word[t₁.val]'t₁.isLt) (strandPositionAfter closure.word t₁.val s₁)).1
    have hMin := intMin_zero_ge_neg_one hLo
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega0)))))
  · -- slab0 t₁ vs arcRise
    rename_i t₁; exact Or.inr (Or.inl (by omega0))
  · -- slab0 t₁ vs arcReenter
    rename_i t₁; exact Or.inr (Or.inl (by omega0))
  -- 3. slab1 t₁ vs all 9
  · -- slab1 vs leadIn
    rename_i t₁; exact Or.inr (Or.inl (by omega0))
  · -- slab1 t₁ vs slab0 t₂
    rename_i t₁ t₂
    by_cases hEqT : t₁.val = t₂.val
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inr (by omega0)))
      have hTFin : t₁ = t₂ := Fin.ext hEqT
      subst hTFin
      have hUNe : strandPositionAfter closure.word t₁.val s₁ ≠ strandPositionAfter closure.word t₁.val s₂ :=
        fun h => hNe (strandPositionAfter_injective closure.word t₁.val h)
      rcases slab_cross_sep (closure.word[t₁.val]'t₁.isLt) hUNe with (hy | hy) | ⟨_, hz⟩
      · have hGeMin := intMin_le_left ((strandPositionAfter closure.word t₁.val s₂).val : Int)
            (((closure.word[t₁.val]'t₁.isLt).permutation.forward
              (strandPositionAfter closure.word t₁.val s₂)).val : Int)
        exact Or.inr (Or.inr (Or.inl (by omega0)))
      · have hMinLe := le_intMax_left ((strandPositionAfter closure.word t₁.val s₂).val : Int)
            (((closure.word[t₁.val]'t₁.isLt).permutation.forward
              (strandPositionAfter closure.word t₁.val s₂)).val : Int)
        exact Or.inr (Or.inr (Or.inr (Or.inl (by omega0))))
      · rcases hz with hz1 | hz2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hz1))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz2))))
    · by_cases hLt : t₁.val < t₂.val
      · exact Or.inl (by omega0)
      · exact Or.inr (Or.inl (by omega0))
  · -- slab1 t₁ vs slab1 t₂
    rename_i t₁ t₂
    by_cases hEqT : t₁.val = t₂.val
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inl (Fin.ext (by omega0)))
      have hTFin : t₁ = t₂ := Fin.ext hEqT
      subst hTFin
      have hUNe : strandPositionAfter closure.word t₁.val s₁ ≠ strandPositionAfter closure.word t₁.val s₂ :=
        fun h => hNe (strandPositionAfter_injective closure.word t₁.val h)
      rcases slab_cross_sep (closure.word[t₁.val]'t₁.isLt) hUNe with (hy | hy) | ⟨hz, _⟩
      · exact Or.inr (Or.inr (Or.inl hy))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))
      · rcases hz with hz1 | hz2
        · have hMax := le_intMax_right 0
              (crossingHeight (closure.word[t₁.val]'t₁.isLt) (strandPositionAfter closure.word t₁.val s₁))
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega0)))))
        · have hMin := intMin_le_right 0
              (crossingHeight (closure.word[t₁.val]'t₁.isLt) (strandPositionAfter closure.word t₁.val s₁))
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega0)))))
    · by_cases hLt : t₁.val < t₂.val
      · exact Or.inl (by omega0)
      · exact Or.inr (Or.inl (by omega0))
  · -- slab1 t₁ vs slab2 t₂
    rename_i t₁ t₂
    by_cases hEqT : t₁.val = t₂.val
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inl (by omega0)))
      have hTFin : t₁ = t₂ := Fin.ext hEqT
      subst hTFin
      have hUNe : strandPositionAfter closure.word t₁.val s₁ ≠ strandPositionAfter closure.word t₁.val s₂ :=
        fun h => hNe (strandPositionAfter_injective closure.word t₁.val h)
      rcases slab_cross_sep (closure.word[t₁.val]'t₁.isLt) hUNe with (hy | hy) | ⟨_, hz⟩
      · have hGeMin := intMin_le_right ((strandPositionAfter closure.word t₁.val s₂).val : Int)
            (((closure.word[t₁.val]'t₁.isLt).permutation.forward
              (strandPositionAfter closure.word t₁.val s₂)).val : Int)
        exact Or.inr (Or.inr (Or.inl (by omega0)))
      · have hMinLe := le_intMax_right ((strandPositionAfter closure.word t₁.val s₂).val : Int)
            (((closure.word[t₁.val]'t₁.isLt).permutation.forward
              (strandPositionAfter closure.word t₁.val s₂)).val : Int)
        exact Or.inr (Or.inr (Or.inr (Or.inl (by omega0))))
      · rcases hz with hz1 | hz2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hz1))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz2))))
    · by_cases hLt : t₁.val < t₂.val
      · exact Or.inl (by omega0)
      · exact Or.inr (Or.inl (by omega0))
  · -- slab1 t₁ vs arcExit
    rename_i t₁; have := t₁.isLt; exact Or.inl (by omega0)
  · -- slab1 t₁ vs arcDrop
    rename_i t₁; have := t₁.isLt; exact Or.inl (by omega0)
  · -- slab1 t₁ vs arcReturn
    rename_i t₁
    have hLo := (crossingHeight_bounds (closure.word[t₁.val]'t₁.isLt) (strandPositionAfter closure.word t₁.val s₁)).1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega0)))))
  · -- slab1 t₁ vs arcRise
    rename_i t₁; exact Or.inr (Or.inl (by omega0))
  · -- slab1 t₁ vs arcReenter
    rename_i t₁; exact Or.inr (Or.inl (by omega0))
  -- 4. slab2 t₁ vs all 9
  · -- slab2 vs leadIn
    rename_i t₁; exact Or.inr (Or.inl (by omega0))
  · -- slab2 t₁ vs slab0 t₂
    rename_i t₁ t₂
    by_cases hAdjT : t₁.val + 1 = t₂.val
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inl (by omega0)))
      have hU1 : (closure.word[t₁.val]'t₁.isLt).permutation.forward (strandPositionAfter closure.word t₁.val s₁) =
          strandPositionAfter closure.word t₂.val s₁ := by
        rw [← hAdjT]
        exact (strandPositionAfter_succ closure.word t₁.val t₁.isLt s₁).symm
      rw [hU1]
      have hUNe : strandPositionAfter closure.word t₂.val s₁ ≠ strandPositionAfter closure.word t₂.val s₂ :=
        fun h => hNe (strandPositionAfter_injective closure.word t₂.val h)
      rcases hYGap hUNe with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · by_cases hLt : t₂.val ≤ t₁.val
      · exact Or.inr (Or.inl (by omega0))
      · exact Or.inl (by omega0)
  · -- slab2 t₁ vs slab1 t₂
    rename_i t₁ t₂
    by_cases hEqT : t₁.val = t₂.val
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inr (by omega0)))
      have hTFin : t₁ = t₂ := Fin.ext hEqT
      subst hTFin
      have hUNe : strandPositionAfter closure.word t₁.val s₁ ≠ strandPositionAfter closure.word t₁.val s₂ :=
        fun h => hNe (strandPositionAfter_injective closure.word t₁.val h)
      rcases slab_cross_sep (closure.word[t₁.val]'t₁.isLt) hUNe with (hy | hy) | ⟨hz, _⟩
      · have hMinLe := le_intMax_right ((strandPositionAfter closure.word t₁.val s₁).val : Int)
            (((closure.word[t₁.val]'t₁.isLt).permutation.forward
              (strandPositionAfter closure.word t₁.val s₁)).val : Int)
        exact Or.inr (Or.inr (Or.inl (by omega0)))
      · have hGeMin := intMin_le_right ((strandPositionAfter closure.word t₁.val s₁).val : Int)
            (((closure.word[t₁.val]'t₁.isLt).permutation.forward
              (strandPositionAfter closure.word t₁.val s₁)).val : Int)
        exact Or.inr (Or.inr (Or.inr (Or.inl (by omega0))))
      · rcases hz with hz1 | hz2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hz2))))
    · by_cases hLt : t₁.val < t₂.val
      · exact Or.inl (by omega0)
      · exact Or.inr (Or.inl (by omega0))
  · -- slab2 t₁ vs slab2 t₂
    rename_i t₁ t₂
    by_cases hEqT : t₁.val = t₂.val
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inl (Fin.ext (by omega0)))
      have hTFin : t₁ = t₂ := Fin.ext hEqT
      subst hTFin
      have hVNe : (closure.word[t₁.val]'t₁.isLt).permutation.forward (strandPositionAfter closure.word t₁.val s₁) ≠
          (closure.word[t₁.val]'t₁.isLt).permutation.forward (strandPositionAfter closure.word t₁.val s₂) :=
        fun h => hNe (strandPositionAfter_injective closure.word t₁.val
          (perm_forward_injective (closure.word[t₁.val]'t₁.isLt).permutation h))
      rcases hYGap hVNe with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · by_cases hLt : t₁.val < t₂.val
      · exact Or.inl (by omega0)
      · exact Or.inr (Or.inl (by omega0))
  · -- slab2 t₁ vs arcExit
    rename_i t₁
    have htLt := t₁.isLt
    by_cases hLast : t₁.val + 1 = L
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inl (by omega0)))
      have hV1 : (closure.word[t₁.val]'t₁.isLt).permutation.forward (strandPositionAfter closure.word t₁.val s₁) =
          closure.permutation.forward s₁ := by
        have hStep := (strandPositionAfter_succ closure.word t₁.val t₁.isLt s₁).symm
        rw [hLast, strandPositionAfter_length] at hStep
        exact hStep
      rw [hV1]
      rcases hYGap (hExitNe hNe) with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (by omega0)
  · -- slab2 t₁ vs arcDrop
    rename_i t₁; have := t₁.isLt; exact Or.inl (by omega0)
  · -- slab2 t₁ vs arcReturn
    rename_i t₁
    have hLo := (crossingHeight_bounds (closure.word[t₁.val]'t₁.isLt) (strandPositionAfter closure.word t₁.val s₁)).1
    have hMin := intMin_zero_ge_neg_one hLo
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega0)))))
  · -- slab2 t₁ vs arcRise
    rename_i t₁; exact Or.inr (Or.inl (by omega0))
  · -- slab2 t₁ vs arcReenter
    rename_i t₁; exact Or.inr (Or.inl (by omega0))
  -- 5. arcExit vs all 9
  · -- arcExit vs leadIn
    by_cases hL0 : L = 0
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inr (by omega0)))
      have hPerm : closure.permutation.forward s₁ = s₁ := by
        have hW : closure.word = [] := List.eq_nil_of_length_eq_zero hL0
        change closure.word.permutation.forward s₁ = s₁
        rw [hW]; rfl
      rw [hPerm]
      rcases hYGap hNe with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl (by omega0))
  · -- arcExit vs slab0 t₂
    rename_i t₂; have := t₂.isLt; exact Or.inr (Or.inl (by omega0))
  · -- arcExit vs slab1 t₂
    rename_i t₂; have := t₂.isLt; exact Or.inr (Or.inl (by omega0))
  · -- arcExit vs slab2 t₂
    rename_i t₂
    have htLt := t₂.isLt
    by_cases hLast : t₂.val + 1 = L
    · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inr (by omega0)))
      have hV2 : (closure.word[t₂.val]'t₂.isLt).permutation.forward (strandPositionAfter closure.word t₂.val s₂) =
          closure.permutation.forward s₂ := by
        have hStep := (strandPositionAfter_succ closure.word t₂.val t₂.isLt s₂).symm
        rw [hLast, strandPositionAfter_length] at hStep
        exact hStep
      rw [hV2]
      rcases hYGap (hExitNe hNe) with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl (by omega0))
  · -- arcExit vs arcExit
    have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inl (Fin.ext (hv₁.trans hv₂.symm)))
    rcases hYGap (hExitNe hNe) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · -- arcExit vs arcDrop
    have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inl (by omega0)))
    rcases hYGap (hExitNe hNe) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · -- arcExit vs arcReturn
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega0)))))
  · -- arcExit vs arcRise
    exact Or.inr (Or.inl (by omega0))
  · -- arcExit vs arcReenter
    exact Or.inr (Or.inl (by omega0))
  -- 6. arcDrop vs all 9
  · exact Or.inr (Or.inl (by omega0))
  · rename_i t₂; have := t₂.isLt; exact Or.inr (Or.inl (by omega0))
  · rename_i t₂; have := t₂.isLt; exact Or.inr (Or.inl (by omega0))
  · rename_i t₂; have := t₂.isLt; exact Or.inr (Or.inl (by omega0))
  · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inr (by omega0)))
    rcases hYGap (hExitNe hNe) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inl (Fin.ext (hv₁.trans hv₂.symm)))
    rcases hYGap (hExitNe hNe) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inl (by omega0)))
    rcases hYGap (hExitNe hNe) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inl (by omega0))
  · exact Or.inr (Or.inl (by omega0))
  -- 7. arcReturn vs all 9
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega0)))))
  · rename_i t₂
    have hLo := (crossingHeight_bounds (closure.word[t₂.val]'t₂.isLt) (strandPositionAfter closure.word t₂.val s₂)).1
    have hMin := intMin_zero_ge_neg_one hLo
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega0)))))
  · rename_i t₂
    have hLo := (crossingHeight_bounds (closure.word[t₂.val]'t₂.isLt) (strandPositionAfter closure.word t₂.val s₂)).1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega0)))))
  · rename_i t₂
    have hLo := (crossingHeight_bounds (closure.word[t₂.val]'t₂.isLt) (strandPositionAfter closure.word t₂.val s₂)).1
    have hMin := intMin_zero_ge_neg_one hLo
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega0)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega0)))))
  · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inr (by omega0)))
    rcases hYGap (hExitNe hNe) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inl (Fin.ext (hv₁.trans hv₂.symm)))
    rcases hYGap (hExitNe hNe) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inl (by omega0)))
    rcases hYGap (hExitNe hNe) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega0)))))
  -- 8. arcRise vs all 9
  · exact Or.inl (by omega0)
  · rename_i t₂; exact Or.inl (by omega0)
  · rename_i t₂; exact Or.inl (by omega0)
  · rename_i t₂; exact Or.inl (by omega0)
  · exact Or.inl (by omega0)
  · exact Or.inl (by omega0)
  · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inr (by omega0)))
    rcases hYGap (hExitNe hNe) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inl (Fin.ext (hv₁.trans hv₂.symm)))
    rcases hYGap (hExitNe hNe) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inl (by omega0)))
    rcases hYGap (hExitNe hNe) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  -- 9. arcReenter vs all 9
  · have hNe : closure.permutation.forward s₁ ≠ s₂ := fun hEq =>
      hNonAdj (Or.inr (Or.inl ⟨hv₁, hv₂, hEq⟩))
    rcases hYGap hNe with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rename_i t₂; exact Or.inl (by omega0)
  · rename_i t₂; exact Or.inl (by omega0)
  · rename_i t₂; exact Or.inl (by omega0)
  · exact Or.inl (by omega0)
  · exact Or.inl (by omega0)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega0)))))
  · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inr (Or.inr (by omega0)))
    rcases hYGap (hExitNe hNe) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have hNe : s₁ ≠ s₂ := hDiffStrandOfAdj (Or.inl (Fin.ext (hv₁.trans hv₂.symm)))
    rcases hYGap (hExitNe hNe) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- Unit-margin rational separating plane between any two nonadjacent strand edges. -/
private def strandEdgeSeparation (closure : Braid.Closure)
    (s₁ s₂ : Fin closure.strands) (step₁ step₂ : Fin (stepsPerStrand closure.word))
    (hNonAdj : ¬ StrandEdgeAdjacent closure s₁ s₂ step₁ step₂) :
    PlaneSeparation (strandEdge closure s₁ step₁) (strandEdge closure s₂ step₂) :=
  Box3.toPlaneSeparation
    (strandEdge_in_box closure s₁ step₁)
    (strandEdge_in_box closure s₂ step₂)
    (findAxisSeparation _ _ (strandEdgeBox_disjoint closure s₁ s₂ step₁ step₂ hNonAdj))

/-! ## Assembling polygonal loops from orbit decomposition cycles -/

/-- Zero-axiom indexing readback for `List.ofFn`. -/
private theorem getElem_ofFn_direct {α : Type*} :
    ∀ {n : Nat} (f : Fin n → α) (i : Nat) (hi : i < (List.ofFn f).length),
      (List.ofFn f)[i]'hi = f ⟨i, by rw [OfFn.Basic.length_ofFn] at hi; exact hi⟩
  | 0, _, _, hi => by
      rw [OfFn.Basic.length_ofFn] at hi
      exact False.elim (Nat.not_lt_zero _ hi)
  | n + 1, f, i, hi => by
      cases i with
      | zero =>
          have h1 : (List.ofFn f)[0]'hi = (f 0 :: List.ofFn (fun j : Fin n => f j.succ))[0]'(by
            rw [← OfFn.Basic.ofFn_succ]; exact hi) := by
            congr 1; exact OfFn.Basic.ofFn_succ
          exact h1
      | succ i' =>
          have hi' : i' < (List.ofFn (fun j : Fin n => f j.succ)).length := by
            rw [OfFn.Basic.length_ofFn] at hi ⊢
            exact Nat.lt_of_succ_lt_succ hi
          have h1 : (List.ofFn f)[i' + 1]'hi =
              (f 0 :: List.ofFn (fun j : Fin n => f j.succ))[i' + 1]'(by
                rw [← OfFn.Basic.ofFn_succ]; exact hi) := by
            congr 1; exact OfFn.Basic.ofFn_succ
          rw [h1]
          exact getElem_ofFn_direct (fun j : Fin n => f j.succ) i' hi'

/-- Closed rational polygonal loop realizing one permutation cycle of `closure`. -/
@[expose] def cycleLoop (closure : Braid.Closure) (comp : Component closure.permutation) : PolygonalLoop :=
  let M := stepsPerStrand closure.word
  let k := comp.orbit.length
  { vertices := List.ofFn fun idx : Fin (k * M) =>
      let pass := idx.val / M
      let step := idx.val % M
      let strand := iterateForward closure.permutation pass comp.start
      strandVertex closure strand step
    lengthGeThree := by
      rw [OfFn.Basic.length_ofFn]
      have hk : 1 ≤ k := comp.orbit.positive
      have hM : 6 ≤ M := by change 6 ≤ 3 * closure.word.length + 6; omega0
      have h1 : 1 * M ≤ k * M := Nat.mul_le_mul_right M hk
      rw [Nat.one_mul] at h1
      omega0 }

/-- Canonical rational 3D spatial polygonal link realizing any `Braid.Closure`. -/
@[expose] def spatialClosure (closure : Braid.Closure) : SpatialLink where
  components := (Orbits.decomposition closure).components.map (cycleLoop closure)

/-- Zero-axiom length of `List.map`. -/
private theorem length_map_direct {α β : Type*} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: tail => congrArg Nat.succ (length_map_direct f tail)

/-- The spatial braid closure has the exact same component count as `Orbits.componentCount`. -/
theorem spatialClosure_componentCount (closure : Braid.Closure) :
    (spatialClosure closure).componentCount = Orbits.componentCount closure := by
  unfold spatialClosure SpatialLink.componentCount Orbits.componentCount
  exact length_map_direct (cycleLoop closure) _

/-- Zero-axiom self-modulo identity `m % m = 0` for positive `m`. -/
private theorem mod_self_direct {m : Nat} (hm : 0 < m) : m % m = 0 := by
  have h := Remainder.mul_add_mod m 1 0
  rw [Nat.mul_one, Nat.add_zero, Remainder.mod_eq_of_lt hm] at h
  exact h

/-- Every edge of `cycleLoop closure comp` equals the corresponding `strandEdge`. -/
private theorem cycleLoop_edge_eq (closure : Braid.Closure) (comp : Component closure.permutation)
    (idx : Fin (cycleLoop closure comp).edgeCount) :
    let M := stepsPerStrand closure.word
    let pass := idx.val / M
    let step : Fin M := ⟨idx.val % M, Nat.mod_lt _ (by change 0 < 3 * closure.word.length + 6; omega0)⟩
    let strand := iterateForward closure.permutation pass comp.start
    (cycleLoop closure comp).edge idx = strandEdge closure strand step := by
  dsimp only
  let M := stepsPerStrand closure.word
  let k := comp.orbit.length
  have hMPos : 0 < M := by change 0 < 3 * closure.word.length + 6; omega0
  have hkPos : 0 < k := comp.orbit.positive
  have hLen : (cycleLoop closure comp).edgeCount = k * M := OfFn.Basic.length_ofFn
  have hIdxLt : idx.val < k * M := hLen ▸ idx.isLt
  have hDivMod : idx.val % M + M * (idx.val / M) = idx.val := Division.mod_add_div idx.val M
  have hPassLt : idx.val / M < k := by
    by_cases hGe : k ≤ idx.val / M
    · have hMul : M * k ≤ M * (idx.val / M) := Nat.mul_le_mul_left M hGe
      rw [Nat.mul_comm] at hMul
      omega0
    · omega0
  unfold PolygonalLoop.edge PolygonalLoop.vertexAt strandEdge
  have hStart : (cycleLoop closure comp).vertices[idx.val]'idx.isLt =
      strandVertex closure (iterateForward closure.permutation (idx.val / M) comp.start) (idx.val % M) :=
    getElem_ofFn_direct _ idx.val idx.isLt
  have hFinish : (cycleLoop closure comp).vertices[((cycleLoop closure comp).nextIndex idx).val]'(
        (cycleLoop closure comp).nextIndex idx).isLt =
      strandVertex closure (iterateForward closure.permutation
        (((cycleLoop closure comp).nextIndex idx).val / M) comp.start)
        (((cycleLoop closure comp).nextIndex idx).val % M) :=
    getElem_ofFn_direct _ ((cycleLoop closure comp).nextIndex idx).val
      ((cycleLoop closure comp).nextIndex idx).isLt
  rw [hStart, hFinish]
  have hNextIdx : ((cycleLoop closure comp).nextIndex idx).val = (idx.val + 1) % (k * M) := by
    unfold PolygonalLoop.nextIndex
    exact congrArg ((idx.val + 1) % ·) hLen
  by_cases hWrap : idx.val % M + 1 < M
  · rw [ite_eq_left hWrap]
    have hNextLt : idx.val + 1 < k * M := by
      have h1 : idx.val / M + 1 ≤ k := by omega0
      have h2 : M * (idx.val / M + 1) ≤ M * k := Nat.mul_le_mul_left M h1
      rw [Nat.mul_succ, Nat.mul_comm M k] at h2
      omega0
    have hNextVal : ((cycleLoop closure comp).nextIndex idx).val = idx.val + 1 := by
      rw [hNextIdx, Remainder.mod_eq_of_lt hNextLt]
    rw [hNextVal]
    have hDecomp : idx.val + 1 = M * (idx.val / M) + (idx.val % M + 1) := by omega0
    have hNextDiv : (idx.val + 1) / M = idx.val / M := by
      rw [hDecomp]
      have h1 := Division.mul_add_div hMPos (idx.val / M) (idx.val % M + 1)
      have h2 := Division.div_eq_of_lt hWrap
      omega0
    have hNextMod : (idx.val + 1) % M = idx.val % M + 1 := by
      rw [hDecomp, Remainder.mul_add_mod, Remainder.mod_eq_of_lt hWrap]
    rw [hNextDiv, hNextMod]
  · rw [ite_eq_right hWrap]
    have hStepEnd : idx.val % M + 1 = M := by
      have := Nat.mod_lt idx.val hMPos; omega0
    have hIdxNext : idx.val + 1 = M * (idx.val / M + 1) := by
      rw [Nat.mul_succ]; omega0
    by_cases hLastPass : idx.val / M + 1 < k
    · have hNextLt : idx.val + 1 < k * M := by
        rw [hIdxNext, Nat.mul_comm k M]
        exact Nat.mul_lt_mul_of_pos_left hLastPass hMPos
      have hNextVal : ((cycleLoop closure comp).nextIndex idx).val = idx.val + 1 := by
        rw [hNextIdx, Remainder.mod_eq_of_lt hNextLt]
      rw [hNextVal, hIdxNext]
      have hNextDiv : (M * (idx.val / M + 1)) / M = idx.val / M + 1 :=
        Division.mul_div_cancel_left (idx.val / M + 1) hMPos
      have hNextMod : (M * (idx.val / M + 1)) % M = 0 := by
        have h0 : M * (idx.val / M + 1) = M * (idx.val / M + 1) + 0 := (Nat.add_zero _).symm
        rw [h0, Remainder.mul_add_mod, Remainder.mod_eq_of_lt hMPos]
      rw [hNextDiv, hNextMod]
      unfold strandVertex
      rw [dite_eq_left rfl, iterateForward_succ]
    · have hPassEq : idx.val / M + 1 = k := by omega0
      have hNextVal : ((cycleLoop closure comp).nextIndex idx).val = 0 := by
        rw [hNextIdx, hIdxNext, hPassEq, Nat.mul_comm]
        exact mod_self_direct (Nat.mul_pos hkPos hMPos)
      rw [hNextVal, Division.zero_div, Remainder.mod_eq_of_lt hMPos]
      unfold strandVertex
      rw [dite_eq_left rfl]
      have hRet : closure.permutation.forward (iterateForward closure.permutation (idx.val / M) comp.start) =
          comp.start := by
        rw [← iterateForward_succ, hPassEq]
        exact comp.orbit.returned
      rw [hRet]
      rfl

/-- Helper: `Nodup (a ++ b)` implies `Nodup b` and disjointness of `a` and `b`. -/
private theorem nodup_append_parts {α : Type*} :
    ∀ {a b : List α}, (a ++ b).Nodup → b.Nodup ∧ (∀ x ∈ a, x ∉ b)
  | [], _, hNodup => ⟨hNodup, fun _ hMem => nomatch hMem⟩
  | head :: tail, b, hNodup => by
      cases hNodup with
      | cons hNotMem hTail =>
          have hRec := nodup_append_parts hTail
          refine ⟨hRec.1, ?_⟩
          intro x hx hxb
          cases hx with
          | head => exact hNotMem head (Membership.mem_append.mpr (.inr hxb)) rfl
          | tail _ hxt => exact hRec.2 x hxt hxb

/-- Helper: `x ∈ f (xs[i])` implies `x ∈ xs.flatMap f`. -/
private theorem mem_flatMap_of_getElem {α β : Type*} (f : α → List β) :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length) {x : β},
      x ∈ f (xs[i]'hi) → x ∈ xs.flatMap f
  | [], _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _, _, hx => Membership.mem_append.mpr (.inl hx)
  | _ :: tail, i + 1, hi, _, hx =>
      Membership.mem_append.mpr (.inr (mem_flatMap_of_getElem f tail i (Nat.lt_of_succ_lt_succ hi) hx))

/-- Helper: distinct list elements of a `Nodup` `flatMap` of lists are disjoint. -/
private theorem flatMap_nodup_disjoint {α β : Type*} {f : α → List β} :
    ∀ {xs : List α}, (xs.flatMap f).Nodup →
      ∀ (c₁ c₂ : Fin xs.length), c₁ ≠ c₂ →
        ∀ {x : β}, x ∈ f (xs[c₁.val]'c₁.isLt) → x ∉ f (xs[c₂.val]'c₂.isLt)
  | [], _, c₁, _, _, _, _, _ => False.elim (Nat.not_lt_zero _ c₁.isLt)
  | head :: tail, hNodup, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, hNe, x, hMem1, hMem2 => by
      change (f head ++ tail.flatMap f).Nodup at hNodup
      have hParts := nodup_append_parts hNodup
      cases v₁ with
      | zero =>
          cases v₂ with
          | zero => exact hNe (Fin.ext rfl)
          | succ j₂ =>
              have hInTail : x ∈ tail.flatMap f :=
                mem_flatMap_of_getElem f tail j₂ (Nat.lt_of_succ_lt_succ hv₂) hMem2
              exact hParts.2 x hMem1 hInTail
      | succ j₁ =>
          cases v₂ with
          | zero =>
              have hInTail : x ∈ tail.flatMap f :=
                mem_flatMap_of_getElem f tail j₁ (Nat.lt_of_succ_lt_succ hv₁) hMem1
              exact hParts.2 x hMem2 hInTail
          | succ j₂ =>
              have hj₁ : j₁ < tail.length := Nat.lt_of_succ_lt_succ hv₁
              have hj₂ : j₂ < tail.length := Nat.lt_of_succ_lt_succ hv₂
              have hNe' : (⟨j₁, hj₁⟩ : Fin tail.length) ≠ ⟨j₂, hj₂⟩ := fun h =>
                hNe (Fin.ext (congrArg Nat.succ (congrArg (Fin.val (n := tail.length)) h)))
              exact flatMap_nodup_disjoint hParts.1 ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hNe' hMem1 hMem2

/-- Membership of an iterate in a component's stored orbit nodes. -/
private theorem iterate_mem_component_nodes {n : Nat}
    {perm : Bijection n n}
    (comp : Component perm) (r : Nat) (hr : r < comp.orbit.length) :
    iterateForward perm r comp.start ∈ comp.nodes := by
  unfold Component.nodes
  rw [comp.orbit.nodes_eq]
  exact OfFn.Basic.mem_ofFn.mpr ⟨⟨r, hr⟩, rfl⟩

/-- Zero-axiom indexing readback for `List.map`. -/
private theorem getElem_map_direct {α β : Type*} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (hi : i < (xs.map f).length),
      (xs.map f)[i]'hi = f (xs[i]'(by rw [length_map_direct] at hi; exact hi))
  | [], _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _ => rfl
  | _ :: tail, i + 1, hi => getElem_map_direct f tail i (Nat.lt_of_succ_lt_succ hi)

/-- Transport an edge across a loop equality. -/
private theorem loop_edge_congr {l₁ l₂ : PolygonalLoop} (h : l₁ = l₂) (i : Fin l₁.edgeCount) :
    l₁.edge i = l₂.edge ⟨i.val, by rw [← h]; exact i.isLt⟩ := by
  cases h; rfl

/-- Transport non-adjacency across a loop equality. -/
private theorem loop_not_adjacent_congr {l₁ l₂ : PolygonalLoop} (h : l₁ = l₂)
    {i j : Fin l₁.edgeCount} (hNonAdj : ¬ l₁.Adjacent i j) :
    ¬ l₂.Adjacent ⟨i.val, by rw [← h]; exact i.isLt⟩ ⟨j.val, by rw [← h]; exact j.isLt⟩ := by
  cases h; exact hNonAdj

/-- Constructive embeddedness certificate for the canonical spatial braid closure of ANY `Braid.Closure`. -/
def spatialClosureCertificate (closure : Braid.Closure) :
    SpatialLink.EmbeddingCertificate (spatialClosure closure) :=
  let decomp := Orbits.decomposition closure
  let M := stepsPerStrand closure.word
  have hMPos : 0 < M := by change 0 < 3 * closure.word.length + 6; omega0
  have hCompEq (c : Fin (spatialClosure closure).componentCount) :
      (spatialClosure closure).componentAt c =
        cycleLoop closure (decomp.components[c.val]'(by
          have h := c.isLt; change c.val < (decomp.components.map (cycleLoop closure)).length at h
          rw [length_map_direct] at h; exact h)) :=
    getElem_map_direct (cycleLoop closure) decomp.components c.val c.isLt
  { nondegenerate := fun c i => by
      have hcEq := hCompEq c
      let comp := decomp.components[c.val]'(by
        have h := c.isLt; change c.val < (decomp.components.map (cycleLoop closure)).length at h
        rw [length_map_direct] at h; exact h)
      let i' : Fin (cycleLoop closure comp).edgeCount := ⟨i.val, by rw [← hcEq]; exact i.isLt⟩
      have hEdgeEq : ((spatialClosure closure).componentAt c).edge i = (cycleLoop closure comp).edge i' :=
        loop_edge_congr hcEq i
      rw [hEdgeEq, cycleLoop_edge_eq closure comp i']
      exact strandEdge_nondegenerate closure _ _
    sameComponentSeparated := fun c i j hNonAdj => by
      let comp := decomp.components[c.val]'(by
        have h := c.isLt; change c.val < (decomp.components.map (cycleLoop closure)).length at h
        rw [length_map_direct] at h; exact h)
      have hcEq : (spatialClosure closure).componentAt c = cycleLoop closure comp := hCompEq c
      let i' : Fin (cycleLoop closure comp).edgeCount := ⟨i.val, by rw [← hcEq]; exact i.isLt⟩
      let j' : Fin (cycleLoop closure comp).edgeCount := ⟨j.val, by rw [← hcEq]; exact j.isLt⟩
      have hNonAdj' : ¬ (cycleLoop closure comp).Adjacent i' j' :=
        loop_not_adjacent_congr hcEq hNonAdj
      have hEdgeI : ((spatialClosure closure).componentAt c).edge i = (cycleLoop closure comp).edge i' :=
        loop_edge_congr hcEq i
      have hEdgeJ : ((spatialClosure closure).componentAt c).edge j = (cycleLoop closure comp).edge j' :=
        loop_edge_congr hcEq j
      rw [hEdgeI, hEdgeJ, cycleLoop_edge_eq closure comp i', cycleLoop_edge_eq closure comp j']
      apply strandEdgeSeparation closure
      intro hStrandAdj
      have hLen : (cycleLoop closure comp).edgeCount = comp.orbit.length * M := OfFn.Basic.length_ofFn
      have hiLt : i'.val < comp.orbit.length * M := hLen ▸ i'.isLt
      have hjLt : j'.val < comp.orbit.length * M := hLen ▸ j'.isLt
      have hDivI : i'.val % M + M * (i'.val / M) = i'.val := Division.mod_add_div i'.val M
      have hDivJ : j'.val % M + M * (j'.val / M) = j'.val := Division.mod_add_div j'.val M
      have hPassI : i'.val / M < comp.orbit.length := by
        by_cases hGe : comp.orbit.length ≤ i'.val / M
        · have := Nat.mul_le_mul_left M hGe; rw [Nat.mul_comm] at this; omega0
        · omega0
      have hPassJ : j'.val / M < comp.orbit.length := by
        by_cases hGe : comp.orbit.length ≤ j'.val / M
        · have := Nat.mul_le_mul_left M hGe; rw [Nat.mul_comm] at this; omega0
        · omega0
      have hIterInj {r₁ r₂ : Nat} (hr₁ : r₁ < comp.orbit.length) (hr₂ : r₂ < comp.orbit.length)
          (hEq : iterateForward closure.permutation r₁ comp.start =
            iterateForward closure.permutation r₂ comp.start) : r₁ = r₂ := by
        by_cases hE : r₁ = r₂
        · exact hE
        · by_cases hLt : r₁ < r₂
          · have hRet := return_of_iterate_eq closure.permutation comp.start r₁ r₂ (Nat.le_of_lt hLt) hEq
            exact False.elim (comp.orbit.minimal (r₂ - r₁) (by omega0) (by omega0) hRet)
          · have hRet := return_of_iterate_eq closure.permutation comp.start r₂ r₁ (by omega0) hEq.symm
            exact False.elim (comp.orbit.minimal (r₁ - r₂) (by omega0) (by omega0) hRet)
      rcases hStrandAdj with ⟨hSEq, hStep⟩ | ⟨hLastI, hZeroJ, hFwd⟩ | ⟨hLastJ, hZeroI, hFwd⟩
      · have hPassEq : i'.val / M = j'.val / M := hIterInj hPassI hPassJ hSEq
        have hMulEq : M * (i'.val / M) = M * (j'.val / M) := congrArg (M * ·) hPassEq
        rcases hStep with hS | hS | hS
        · have hModEq : i'.val % M = j'.val % M := congrArg Fin.val hS
          exact hNonAdj' (Or.inl (Fin.ext (by omega0)))
        · have hModNext : i'.val % M + 1 = j'.val % M := hS
          have hValNext : i'.val + 1 = j'.val := by omega0
          have hNext : (cycleLoop closure comp).nextIndex i' = j' := by
            apply Fin.ext
            change (i'.val + 1) % (cycleLoop closure comp).edgeCount = j'.val
            rw [hValNext, Remainder.mod_eq_of_lt j'.isLt]
          exact hNonAdj' (Or.inr (Or.inl hNext))
        · have hModNext : j'.val % M + 1 = i'.val % M := hS
          have hValNext : j'.val + 1 = i'.val := by omega0
          have hNext : (cycleLoop closure comp).nextIndex j' = i' := by
            apply Fin.ext
            change (j'.val + 1) % (cycleLoop closure comp).edgeCount = i'.val
            rw [hValNext, Remainder.mod_eq_of_lt i'.isLt]
          exact hNonAdj' (Or.inr (Or.inr hNext))
      · change i'.val % M = 3 * closure.word.length + 5 at hLastI
        change j'.val % M = 0 at hZeroJ
        have hMDef : M = 3 * closure.word.length + 6 := rfl
        have hFwdIter : iterateForward closure.permutation (i'.val / M + 1) comp.start =
            iterateForward closure.permutation (j'.val / M) comp.start := by
          rw [iterateForward_succ]; exact hFwd
        have hNext : (cycleLoop closure comp).nextIndex i' = j' := by
          apply Fin.ext
          change (i'.val + 1) % (cycleLoop closure comp).edgeCount = j'.val
          by_cases hWrapPass : i'.val / M + 1 < comp.orbit.length
          · have hPassEq : i'.val / M + 1 = j'.val / M := hIterInj hWrapPass hPassJ hFwdIter
            have hValEq : i'.val + 1 = j'.val := by
              have hMul : M * (j'.val / M) = M * (i'.val / M) + M := by
                rw [← hPassEq, Nat.mul_succ]
              omega0
            rw [hValEq, Remainder.mod_eq_of_lt j'.isLt]
          · have hPassEnd : i'.val / M + 1 = comp.orbit.length := by omega0
            have hStartEq : iterateForward closure.permutation 0 comp.start =
                iterateForward closure.permutation (j'.val / M) comp.start := by
              change comp.start = _
              exact comp.orbit.returned.symm.trans (hPassEnd ▸ hFwdIter)
            have hJPass0 : j'.val / M = 0 := (hIterInj comp.orbit.positive hPassJ hStartEq).symm
            have hJ0 : j'.val = 0 := by
              rw [hJPass0, Nat.mul_zero] at hDivJ; omega0
            have hISucc : i'.val + 1 = (cycleLoop closure comp).edgeCount := by
              have hMulEnd : M * (i'.val / M) + M = comp.orbit.length * M :=
                calc M * (i'.val / M) + M = M * (i'.val / M + 1) := (Nat.mul_succ M (i'.val / M)).symm
                _ = M * comp.orbit.length := congrArg (M * ·) hPassEnd
                _ = comp.orbit.length * M := Nat.mul_comm M comp.orbit.length
              omega0
            have hEdgePos : 0 < (cycleLoop closure comp).edgeCount := by
              have := (cycleLoop closure comp).lengthGeThree; omega0
            rw [hISucc, hJ0, mod_self_direct hEdgePos]
        exact hNonAdj' (Or.inr (Or.inl hNext))
      · change j'.val % M = 3 * closure.word.length + 5 at hLastJ
        change i'.val % M = 0 at hZeroI
        have hMDef : M = 3 * closure.word.length + 6 := rfl
        have hFwdIter : iterateForward closure.permutation (j'.val / M + 1) comp.start =
            iterateForward closure.permutation (i'.val / M) comp.start := by
          rw [iterateForward_succ]; exact hFwd
        have hNext : (cycleLoop closure comp).nextIndex j' = i' := by
          apply Fin.ext
          change (j'.val + 1) % (cycleLoop closure comp).edgeCount = i'.val
          by_cases hWrapPass : j'.val / M + 1 < comp.orbit.length
          · have hPassEq : j'.val / M + 1 = i'.val / M := hIterInj hWrapPass hPassI hFwdIter
            have hValEq : j'.val + 1 = i'.val := by
              have hMul : M * (i'.val / M) = M * (j'.val / M) + M := by
                rw [← hPassEq, Nat.mul_succ]
              omega0
            rw [hValEq, Remainder.mod_eq_of_lt i'.isLt]
          · have hPassEnd : j'.val / M + 1 = comp.orbit.length := by omega0
            have hStartEq : iterateForward closure.permutation 0 comp.start =
                iterateForward closure.permutation (i'.val / M) comp.start := by
              change comp.start = _
              exact comp.orbit.returned.symm.trans (hPassEnd ▸ hFwdIter)
            have hIPass0 : i'.val / M = 0 := (hIterInj comp.orbit.positive hPassI hStartEq).symm
            have hI0 : i'.val = 0 := by
              rw [hIPass0, Nat.mul_zero] at hDivI; omega0
            have hJSucc : j'.val + 1 = (cycleLoop closure comp).edgeCount := by
              have hMulEnd : M * (j'.val / M) + M = comp.orbit.length * M :=
                calc M * (j'.val / M) + M = M * (j'.val / M + 1) := (Nat.mul_succ M (j'.val / M)).symm
                _ = M * comp.orbit.length := congrArg (M * ·) hPassEnd
                _ = comp.orbit.length * M := Nat.mul_comm M comp.orbit.length
              omega0
            have hEdgePos : 0 < (cycleLoop closure comp).edgeCount := by
              have := (cycleLoop closure comp).lengthGeThree; omega0
            rw [hJSucc, hI0, mod_self_direct hEdgePos]
        exact hNonAdj' (Or.inr (Or.inr hNext))
    distinctComponentsSeparated := fun c₁ c₂ hDiff i j => by
      have hc₁Lt : c₁.val < decomp.components.length := by
        have h := c₁.isLt; change c₁.val < (decomp.components.map (cycleLoop closure)).length at h
        rw [length_map_direct] at h; exact h
      have hc₂Lt : c₂.val < decomp.components.length := by
        have h := c₂.isLt; change c₂.val < (decomp.components.map (cycleLoop closure)).length at h
        rw [length_map_direct] at h; exact h
      let comp₁ := decomp.components[c₁.val]'hc₁Lt
      let comp₂ := decomp.components[c₂.val]'hc₂Lt
      have hc₁Eq : (spatialClosure closure).componentAt c₁ = cycleLoop closure comp₁ := hCompEq c₁
      have hc₂Eq : (spatialClosure closure).componentAt c₂ = cycleLoop closure comp₂ := hCompEq c₂
      let i' : Fin (cycleLoop closure comp₁).edgeCount := ⟨i.val, by rw [← hc₁Eq]; exact i.isLt⟩
      let j' : Fin (cycleLoop closure comp₂).edgeCount := ⟨j.val, by rw [← hc₂Eq]; exact j.isLt⟩
      have hEdgeI : ((spatialClosure closure).componentAt c₁).edge i = (cycleLoop closure comp₁).edge i' :=
        loop_edge_congr hc₁Eq i
      have hEdgeJ : ((spatialClosure closure).componentAt c₂).edge j = (cycleLoop closure comp₂).edge j' :=
        loop_edge_congr hc₂Eq j
      rw [hEdgeI, hEdgeJ, cycleLoop_edge_eq closure comp₁ i', cycleLoop_edge_eq closure comp₂ j']
      apply strandEdgeSeparation closure
      intro hStrandAdj
      have hDiff' : (⟨c₁.val, hc₁Lt⟩ : Fin decomp.components.length) ≠ ⟨c₂.val, hc₂Lt⟩ := fun h =>
        hDiff (Fin.ext (congrArg (Fin.val (n := decomp.components.length)) h))
      have hLen1 : (cycleLoop closure comp₁).edgeCount = comp₁.orbit.length * M := OfFn.Basic.length_ofFn
      have hLen2 : (cycleLoop closure comp₂).edgeCount = comp₂.orbit.length * M := OfFn.Basic.length_ofFn
      have hPass1 : i'.val / M < comp₁.orbit.length := by
        have hiLt : i'.val < comp₁.orbit.length * M := hLen1 ▸ i'.isLt
        have hDiv := Division.mod_add_div i'.val M
        by_cases hGe : comp₁.orbit.length ≤ i'.val / M
        · have := Nat.mul_le_mul_left M hGe; rw [Nat.mul_comm] at this; omega0
        · omega0
      have hPass2 : j'.val / M < comp₂.orbit.length := by
        have hjLt : j'.val < comp₂.orbit.length * M := hLen2 ▸ j'.isLt
        have hDiv := Division.mod_add_div j'.val M
        by_cases hGe : comp₂.orbit.length ≤ j'.val / M
        · have := Nat.mul_le_mul_left M hGe; rw [Nat.mul_comm] at this; omega0
        · omega0
      have hMem1 : iterateForward closure.permutation (i'.val / M) comp₁.start ∈ comp₁.nodes :=
        iterate_mem_component_nodes comp₁ (i'.val / M) hPass1
      have hMem2 : iterateForward closure.permutation (j'.val / M) comp₂.start ∈ comp₂.nodes :=
        iterate_mem_component_nodes comp₂ (j'.val / M) hPass2
      rcases hStrandAdj with ⟨hSEq, _⟩ | ⟨_, _, hFwd⟩ | ⟨_, _, hFwd⟩
      · rw [hSEq] at hMem1
        exact flatMap_nodup_disjoint decomp.unique ⟨c₁.val, hc₁Lt⟩ ⟨c₂.val, hc₂Lt⟩ hDiff' hMem1 hMem2
      · have hMem1Next : closure.permutation.forward (iterateForward closure.permutation (i'.val / M) comp₁.start) ∈
            comp₁.nodes := comp₁.orbit.forward_closed hMem1
        rw [hFwd] at hMem1Next
        exact flatMap_nodup_disjoint decomp.unique ⟨c₁.val, hc₁Lt⟩ ⟨c₂.val, hc₂Lt⟩ hDiff' hMem1Next hMem2
      · have hMem2Next : closure.permutation.forward (iterateForward closure.permutation (j'.val / M) comp₂.start) ∈
            comp₂.nodes := comp₂.orbit.forward_closed hMem2
        rw [hFwd] at hMem2Next
        exact flatMap_nodup_disjoint decomp.unique ⟨c₁.val, hc₁Lt⟩ ⟨c₂.val, hc₂Lt⟩ hDiff' hMem1 hMem2Next }

/-- Every finite braid closure admits an embedded rational 3D polygonal realization. -/
theorem spatialClosure_embedded (closure : Braid.Closure) :
    (spatialClosure closure).Embedded :=
  Nonempty.intro (spatialClosureCertificate closure)

/-! ## Explicit rational polygonal embedding of every `(p, q)` torus link -/

/-- Canonical rational 3D polygonal link realizing the `(p, q)` torus singularity. -/
@[expose] def torusSpatialLink (singularity : PowerSingularity) : SpatialLink :=
  spatialClosure singularity.closure

/-- Every `(p, q)` torus link admits a certified rational 3D polygonal embedding. -/
def torusSpatialCertificate (singularity : PowerSingularity) :
    SpatialLink.EmbeddingCertificate (torusSpatialLink singularity) :=
  spatialClosureCertificate singularity.closure

/-- The spatial `(p, q)` torus link has exactly `gcd(p, q)` closed polygonal components. -/
theorem torusSpatialLink_componentCount (singularity : PowerSingularity) :
    (torusSpatialLink singularity).componentCount = singularity.componentCount :=
  (spatialClosure_componentCount singularity.closure).trans (orbits_componentCount_eq_gcd singularity)

/-- A spatial `(p, q)` torus link is a single embedded polygonal knot iff `gcd(p, q) = 1`. -/
theorem torusSpatialLink_singleComponent_iff (singularity : PowerSingularity) :
    (torusSpatialLink singularity).componentCount = 1 ↔ singularity.closure.IsKnot :=
  ⟨fun h => (closure_isKnot_iff_componentCount_one singularity).mpr
      ((torusSpatialLink_componentCount singularity).symm.trans h),
   fun h => (torusSpatialLink_componentCount singularity).trans
      ((closure_isKnot_iff_componentCount_one singularity).mp h)⟩

end

end Purelib.Topology.Knot.Spatial.BraidClosure
