module

public import Purelib.Dynamics.Interval.Entropy.OrbitFamily
public import Purelib.Dynamics.Interval.Markov.Pullback
import Purelib.Approximation.Gaussian.Equivalence.Observation
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Constructive `(n, ε)`-separated sets and topological entropy lower bounds

Establishes constructive positive topological entropy lower bounds via finite
`(n, ε)`-separated sets of real algebraic channels:

1. `SeparatedFamily polynomial n eps count`: `count` real algebraic channels in
   `[hullLower, hullUpper]` such that for every `i < j : Fin count`, there is an
   explicit step `step < n` with `OrbitSeparation (P^[step](x_i)) (P^[step](x_j))`
   satisfying `eps ≤ sep.gap` for a UNIFORM positive rational `eps > 0`.
2. `horseshoeSeparatedFamily`: any `MarkovGraph` with two non-adjacent regions
   `r0, r1` (`r0 + 1 < r1`) forming a complete `2 × 2` horseshoe yields a
   `SeparatedFamily polynomial n (gap / 16) (2 ^ n)` for every `n : Nat`
   (constructively certifying `h_top ≥ log 2`).
3. `threeCycleSeparatedFamily`: any validated three-cycle `Input` refines to a
   3-region covering partition `p_0 < p_1 < q < p_2` (or `p_0 < q < p_1 < p_2`)
   with `P(q) ≃ p_1`, yielding a uniform gap `threeCycleGap input > 0` and a
   `SeparatedFamily input.polynomial (3 * k + 1) (threeCycleGap input) (2 ^ k)`
   for every `k : Nat` (constructively certifying `h_top ≥ (1/3) log 2 > 0`).
4. `threeCycleFibonacciItineraries`: realizes ALL `fib (n + 2)` distinct
   admissible `{A, B}`-itineraries of length `n` into real algebraic channels
   in `[hullLower, hullUpper]` with `3 ^ n ≤ 2 ^ n * fib (n + 2)`.
-/

public section
namespace Purelib.Dynamics.Interval.Entropy

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration (iterateChannel)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict WeakThenStrict StrictThenWeak WeakThenWeak)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Dynamics.Interval
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.Dynamics.Interval.Itinerary
open Purelib.Dynamics.Interval.Markov

/-! ### Uniform gap preservation across weak-strict-weak chains -/

/-- Helper: dividing a weak inequality by 4 preserves order. -/
private theorem div_four_le_div_four {a b : Rational} (h : a ≤ b) : a / 4 ≤ b / 4 := by
  have hPos : (0 : Rational) ≤ (4 : Rational)⁻¹ := by decide
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct h hPos

/-- Helper: `g / 4 ≤ (g + h) / 4` for any positive rationals `g, h`. -/
private theorem quarter_le_add_right {g h : Rational} (ph : 0 < h) :
    g / 4 ≤ (g + h) / 4 := by
  have h1 : g + 0 ≤ g + h := Arithmetic.add_le_add_direct le_rfl ph.le
  have e : g + 0 = g := by ring1
  rw [e] at h1
  exact div_four_le_div_four h1

/-- Helper: `g / 4 ≤ (h + g) / 4` for any positive rationals `g, h`. -/
private theorem quarter_le_add_left {g h : Rational} (ph : 0 < h) :
    g / 4 ≤ (h + g) / 4 := by
  have h1 := quarter_le_add_right (g := g) ph
  have e : g + h = h + g := by ring1
  rwa [e] at h1

/-- Helper: `(g / 4) / 4 = g / 16`. -/
private theorem quarter_quarter_eq (g : Rational) : (g / 4) / 4 = g / 16 := by
  change (g * (4 : Rational)⁻¹) * (4 : Rational)⁻¹ = g * (16 : Rational)⁻¹
  have h4 : (4 : Rational)⁻¹ * (4 : Rational)⁻¹ = (16 : Rational)⁻¹ := by decide
  calc (g * (4 : Rational)⁻¹) * (4 : Rational)⁻¹
      = g * ((4 : Rational)⁻¹ * (4 : Rational)⁻¹) := by ring1
    _ = g * (16 : Rational)⁻¹ := by rw [h4]

/-- Positivity of `g / 16` from `0 < g`. -/
theorem sixteenth_pos {g : Rational} (pos : 0 < g) : 0 < g / 16 := by
  rw [← quarter_quarter_eq]
  exact Bounds.Quarter.quarter_pos (Bounds.Quarter.quarter_pos pos)

/-- Strict transitivity exposing the exact gap `(before.gap + after.gap) / 4`. -/
private def strictTransGap {first middle last : CoherentNamed}
    (before : Strict first middle) (after : Strict middle last) :
    { result : Strict first last // result.gap = (before.gap + after.gap) / 4 } := by
  let total := before.gap + after.gap
  have totalPositive : 0 < total :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct before.positive after.positive.le
  have quarterPositive := Bounds.Quarter.quarter_pos totalPositive
  let target := (total / 4) ^ 2 / 8
  have targetPositive : 0 < target := Bounds.Quarter.eighth_pos
    (Arithmetic.pow_pos_direct quarterPositive 2)
  let left := middle.based before.secondState
  let right := middle.based after.firstState
  let leftRequest := Purelib.Approximation.Gaussian.Equivalence.Observation.Request.build left target targetPositive
  let rightRequest := Purelib.Approximation.Gaussian.Equivalence.Observation.Request.build right target targetPositive
  have leftPossible : middle.name.process.Possible before.secondState leftRequest.reading.value :=
    leftRequest.reading.state.persists leftRequest.reading.possible
  have rightPossible : middle.name.process.Possible after.firstState rightRequest.reading.value :=
    rightRequest.reading.state.persists rightRequest.reading.possible
  have close := middle.coherent.possible_close leftRequest.reading.possible rightRequest.reading.possible
  have square : (leftRequest.reading.value.re - rightRequest.reading.value.re) ^ 2 ≤ (total / 4) ^ 2 := by
    calc _ ≤ Purelib.Data.Gaussian.Norm.Basic.normSq (leftRequest.reading.value - rightRequest.reading.value) :=
          Purelib.Data.Gaussian.Norm.Coordinates.re_sub_sq_le_basic_normSq _ _
      _ ≤ 4 * (middle.coherent.allowance leftRequest.reading.state.source +
          middle.coherent.allowance rightRequest.reading.state.source) := close
      _ ≤ 4 * (target + target) := Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct leftRequest.allowance_lt.le rightRequest.allowance_lt.le) (by decide)
      _ = (total / 4) ^ 2 := Bounds.Quarter.eight_eighths _
  have middleBound := (Bounds.Square.signed_bounds_of_sq_le_sq quarterPositive.le square).2
  have quarterLe : total / 4 ≤ total - total / 4 := by
    have nonnegative := Arithmetic.add_le_add_direct quarterPositive.le quarterPositive.le
    have shifted := Arithmetic.add_le_add_right_direct nonnegative (total / 4)
    calc total / 4 = (0 + 0) + total / 4 := by ring1
      _ ≤ (total / 4 + total / 4) + total / 4 := shifted
      _ = (total / 4) * 4 - total / 4 := by ring1
      _ = total - total / 4 := by
        rw [Fraction.Field.div_mul_cancel_of_ne total 4 (by decide)]
  refine ⟨⟨before.firstState, before.firstPersists, after.secondState, after.secondPersists,
    total / 4, quarterPositive, fun {x y} firstPossible lastPossible => ?_⟩, rfl⟩
  have paired := Arithmetic.add_le_add_direct
    (before.lower firstPossible leftPossible) (after.lower rightPossible lastPossible)
  have reduced := Arithmetic.sub_le_sub_direct paired middleBound
  have same : (leftRequest.reading.value.re - x.re) + (y.re - rightRequest.reading.value.re) -
      (leftRequest.reading.value.re - rightRequest.reading.value.re) = y.re - x.re := by ring1
  rw [same] at reduced
  exact quarterLe.trans reduced

/-- Combine `x ≤ a < b ≤ y` into a forward `OrbitSeparation x y` retaining at least `gap(a, b) / 16`. -/
def separationOfNonAdjacent {x a b y : CoherentNamed}
    (hXA : Weak x a) (hAB : Strict a b) (hBY : Weak b y) :
    { sep : OrbitSeparation x y // hAB.gap / 16 ≤ sep.gap } := by
  let s1Data : { s1 : Strict x b // hAB.gap / 4 ≤ s1.gap } :=
    match hXA with
    | .inl lt =>
      let tr := strictTransGap lt hAB
      ⟨tr.val, by rw [tr.property]; exact quarter_le_add_left lt.positive⟩
    | .inr eq =>
      let rep := hAB.replaceFirst eq.symm
      ⟨rep.2.val, by rw [rep.2.property.2.2]⟩
  let s1 := s1Data.val
  let s2Data : { s2 : Strict x y // s1.gap / 4 ≤ s2.gap } :=
    match hBY with
    | .inl lt =>
      let tr := strictTransGap s1 lt
      ⟨tr.val, by rw [tr.property]; exact quarter_le_add_right lt.positive⟩
    | .inr eq =>
      let rep := s1.replaceSecond eq
      ⟨rep.2.val, by rw [rep.2.property.2.2]⟩
  refine ⟨⟨.inl s2Data.val, Strict.paidReadings s2Data.val, rfl⟩, ?_⟩
  change hAB.gap / 16 ≤ s2Data.val.gap
  rw [← quarter_quarter_eq]
  exact (div_four_le_div_four s1Data.property).trans s2Data.property

/-- Combine `y ≤ a < b ≤ x` into a reverse `OrbitSeparation x y` retaining at least `gap(a, b) / 16`. -/
def separationOfNonAdjacentRev {x a b y : CoherentNamed}
    (hYA : Weak y a) (hAB : Strict a b) (hBX : Weak b x) :
    { sep : OrbitSeparation x y // hAB.gap / 16 ≤ sep.gap } := by
  let s1Data : { s1 : Strict y b // hAB.gap / 4 ≤ s1.gap } :=
    match hYA with
    | .inl lt =>
      let tr := strictTransGap lt hAB
      ⟨tr.val, by rw [tr.property]; exact quarter_le_add_left lt.positive⟩
    | .inr eq =>
      let rep := hAB.replaceFirst eq.symm
      ⟨rep.2.val, by rw [rep.2.property.2.2]⟩
  let s1 := s1Data.val
  let s2Data : { s2 : Strict y x // s1.gap / 4 ≤ s2.gap } :=
    match hBX with
    | .inl lt =>
      let tr := strictTransGap s1 lt
      ⟨tr.val, by rw [tr.property]; exact quarter_le_add_right lt.positive⟩
    | .inr eq =>
      let rep := s1.replaceSecond eq
      ⟨rep.2.val, by rw [rep.2.property.2.2]⟩
  refine ⟨⟨.inr s2Data.val, Strict.paidReadings s2Data.val, rfl⟩, ?_⟩
  change hAB.gap / 16 ≤ s2Data.val.gap
  rw [← quarter_quarter_eq]
  exact (div_four_le_div_four s1Data.property).trans s2Data.property

/-- Extract the left endpoint of an `IntervalWithin` as an `IntervalWithin.Point`. -/
private def leftEndpoint {lo hi : CoherentNamed} (iv : IntervalWithin lo hi) :
    IntervalWithin.Point iv where
  channel := iv.left
  owner := iv.leftOwner
  real := iv.leftReal
  lower := .inr (NamedEquivalent.refl iv.left.name)
  upper := .inl iv.order

/-! ### Constructive `(n, ε)`-separated family -/

set_option genInjectivity false in
/-- A certified finite `(n, eps)`-separated set of `count` real algebraic points in
`[hullLower, hullUpper]` under `polynomial`: every distinct pair `i < j` separates by at
least the uniform positive rational `eps` at some iterate `0 ≤ step < n`. -/
structure SeparatedFamily (polynomial : CoefficientPolynomial) (n : Nat)
    (eps : Rational) (count : Nat) : Type 2 where
  /-- Uniform separation threshold is strictly positive. -/
  epsPos : 0 < eps
  /-- Lower convex-hull endpoint. -/
  hullLower : CoherentNamed
  /-- Upper convex-hull endpoint. -/
  hullUpper : CoherentNamed
  /-- The `count` real algebraic channels. -/
  points : Fin count → CoherentNamed
  /-- Retained algebraic sidecars. -/
  owners : (i : Fin count) → Sidecar (points i)
  /-- Operational realness certificates. -/
  reals : (i : Fin count) → NamedEquivalent (points i).name (points i).conj.name
  /-- Containment of every point inside `[hullLower, hullUpper]`. -/
  inHull : (i : Fin count) → Weak hullLower (points i) × Weak (points i) hullUpper
  /-- Uniform `(n, eps)`-separation: every distinct pair separates by `≥ eps` at some step `< n`. -/
  separated : (i j : Fin count) → i.val < j.val →
    (step : Fin n) ×
      { sep : OrbitSeparation (iterateChannel polynomial step.val (points i))
          (iterateChannel polynomial step.val (points j)) // eps ≤ sep.gap }

constructive_injectivity SeparatedFamily

namespace SeparatedFamily

/-- Flip the orientation of an `OrbitSeparation` while preserving its exact positive gap. -/
private def swapSeparation {x y : CoherentNamed} (sep : OrbitSeparation x y) :
    { rev : OrbitSeparation y x // rev.gap = sep.gap } :=
  match sep with
  | ⟨.inl lt, _, _⟩ => ⟨⟨.inr lt, Strict.paidReadings lt, rfl⟩, rfl⟩
  | ⟨.inr gt, _, _⟩ => ⟨⟨.inl gt, Strict.paidReadings gt, rfl⟩, rfl⟩

/-- Symmetric uniform `(n, eps)`-separation for ANY distinct indices `i ≠ j`. -/
def separated_ne {polynomial : CoefficientPolynomial} {n : Nat} {eps : Rational} {count : Nat}
    (fam : SeparatedFamily polynomial n eps count) (i j : Fin count) (hNe : i ≠ j) :
    (step : Fin n) ×
      { sep : OrbitSeparation (iterateChannel polynomial step.val (fam.points i))
          (iterateChannel polynomial step.val (fam.points j)) // eps ≤ sep.gap } :=
  if hLt : i.val < j.val then
    fam.separated i j hLt
  else
    have hGt : j.val < i.val := by
      have hValNe : i.val ≠ j.val := fun h => hNe (Fin.ext h)
      omega0
    let ⟨step, ⟨sep, hGap⟩⟩ := fam.separated j i hGt
    let ⟨rev, hEq⟩ := swapSeparation sep
    ⟨step, ⟨rev, hEq ▸ hGap⟩⟩

end SeparatedFamily

/-! ### Theorem 1: Certified 2-branch disjoint horseshoe (`2 ^ n` separated points, `h_top ≥ log 2`) -/

/-- Build a certified `(n, gap / 16)`-separated family of exact size `2 ^ n` from ANY
`MarkovGraph` containing two non-adjacent regions `r0, r1` (`r0 + 1 < r1`) that both cover
both `r0` and `r1` (a complete disjoint `2 × 2` horseshoe). -/
def horseshoeSeparatedFamily {polynomial : CoefficientPolynomial} {k : Nat}
    {partition : OrderedPartition k} (graph : MarkovGraph polynomial partition)
    (r0 r1 : Fin k) (hFar : r0.val + 1 < r1.val)
    (e00 : graph.adj r0 r0 = true) (e01 : graph.adj r0 r1 = true)
    (e10 : graph.adj r1 r0 = true) (e11 : graph.adj r1 r1 = true)
    (n : Nat) :
    SeparatedFamily polynomial n ((partition.nonAdjacentStrict hFar).gap / 16) (2 ^ n) := by
  let gapStrict := partition.nonAdjacentStrict hFar
  let pathOf : (code : Fin (2 ^ n)) → Fin (n + 1) → Fin k := fun code j =>
    if bitAt code.val j.val then r1 else r0
  have validOf : (code : Fin (2 ^ n)) → (i : Fin n) →
      graph.adj (pathOf code i.castSucc) (pathOf code i.succ) = true := fun code i => by
    dsimp only [pathOf]
    cases bitAt code.val i.castSucc.val <;> cases bitAt code.val i.succ.val
    · exact e00
    · exact e01
    · exact e10
    · exact e11
  let chainOf : (code : Fin (2 ^ n)) →
      PathPullback graph (pathOf code) (partition.region (pathOf code ⟨n, Nat.lt_succ_self n⟩)).full :=
    fun code => PathPullback.build graph none n (pathOf code) (validOf code)
      (partition.region (pathOf code ⟨n, Nat.lt_succ_self n⟩)).full
  exact
    { epsPos := sixteenth_pos gapStrict.positive
      hullLower := partition.hullLower
      hullUpper := partition.hullUpper
      points := fun code => (chainOf code).interval.left
      owners := fun code => (chainOf code).interval.leftOwner
      reals := fun code => (chainOf code).interval.leftReal
      inHull := fun code =>
        let rHull := partition.regionInHull (pathOf code ⟨0, Nat.zero_lt_succ n⟩)
        let bnd := (chainOf code).visitBounds (leftEndpoint (chainOf code).interval) ⟨0, Nat.zero_lt_succ n⟩
        ⟨(WeakThenWeak.build rHull.1 bnd.1).bound, (WeakThenWeak.build bnd.2 rHull.2).bound⟩
      separated := fun i j hLt => by
        let ⟨r, hrLt, hrDiff, _⟩ := firstDiffBit n i.val j.val i.isLt j.isLt (by omega0)
        let step : Fin n := ⟨r, hrLt⟩
        have bi := (chainOf i).visitBounds (leftEndpoint (chainOf i).interval) step.castSucc
        have bj := (chainOf j).visitBounds (leftEndpoint (chainOf j).interval) step.castSucc
        cases hbi : bitAt i.val r with
        | false =>
          cases hbj : bitAt j.val r with
          | false => exact False.elim (hrDiff (hbi.trans hbj.symm))
          | true =>
            have hpi : pathOf i step.castSucc = r0 := by
              dsimp only [pathOf, step]; rw [Fin.val_castSucc, hbi]; rfl
            have hpj : pathOf j step.castSucc = r1 := by
              dsimp only [pathOf, step]; rw [Fin.val_castSucc, hbj]; rfl
            rw [hpi] at bi; rw [hpj] at bj
            exact ⟨step, separationOfNonAdjacent bi.2 gapStrict bj.1⟩
        | true =>
          cases hbj : bitAt j.val r with
          | false =>
            have hpi : pathOf i step.castSucc = r1 := by
              dsimp only [pathOf, step]; rw [Fin.val_castSucc, hbi]; rfl
            have hpj : pathOf j step.castSucc = r0 := by
              dsimp only [pathOf, step]; rw [Fin.val_castSucc, hbj]; rfl
            rw [hpi] at bi; rw [hpj] at bj
            exact ⟨step, separationOfNonAdjacentRev bj.2 gapStrict bi.1⟩
          | true => exact False.elim (hrDiff (hbi.trans hbj.symm)) }

/-! ### Theorem 2: Universal Three-Cycle Topological Entropy Lower Bound (`h_top ≥ (1/3) log 2`) -/

/-- Upgrade `Weak a b` + operational distinctness `a ≠ b` to `Strict a b`. -/
private def strictOfWeakNe {a b : CoherentNamed}
    (hWeak : Weak a b) (hNe : ¬ Nonempty (NamedEquivalent a.name b.name)) : Strict a b :=
  match hWeak with
  | .inl lt => lt
  | .inr eq => False.elim (hNe ⟨eq⟩)

set_option genInjectivity false in
/-- Refined 3-region partition extracted from any three-cycle `Input`:
inserts an interior preimage `q` of the middle point `p_1` (`P(q) ≃ p_1`) inside the covering
region `B`, producing non-adjacent regions `0` and `2` separated by a uniform positive gap. -/
structure RefinedThreeCycle (input : Input) : Type 2 where
  /-- Whether the three-cycle is oriented forward (`p_0 ↦ p_1 ↦ p_2 ↦ p_0`) or reverse. -/
  isForward : Bool
  /-- Ordered 4-point partition giving 3 adjacent regions `0, 1, 2`. -/
  partition : OrderedPartition 3
  /-- Lower convex-hull endpoint agrees with the original three-cycle partition. -/
  hullLower_eq : partition.hullLower = (threeCyclePartition input).hullLower
  /-- Upper convex-hull endpoint agrees with the original three-cycle partition. -/
  hullUpper_eq : partition.hullUpper = (threeCyclePartition input).hullUpper
  /-- Induced 3-region Markov covering graph. -/
  graph : MarkovGraph input.polynomial partition
  /-- Transition edge from region `A` (`0` forward, `2` reverse) to middle region `1`. -/
  edge_a_mid : graph.adj (if isForward then ⟨0, by decide⟩ else ⟨2, by decide⟩) ⟨1, by decide⟩ = true
  /-- Transition edge from region `A` to the non-adjacent far region (`2` forward, `0` reverse). -/
  edge_a_far : graph.adj (if isForward then ⟨0, by decide⟩ else ⟨2, by decide⟩)
    (if isForward then ⟨2, by decide⟩ else ⟨0, by decide⟩) = true
  /-- Self-covering loop `1 → 1` on the middle region. -/
  edge_mid_mid : graph.adj ⟨1, by decide⟩ ⟨1, by decide⟩ = true
  /-- Transition edge from middle region `1` to the far region. -/
  edge_mid_far : graph.adj ⟨1, by decide⟩ (if isForward then ⟨2, by decide⟩ else ⟨0, by decide⟩) = true
  /-- Transition edge from the far region back to region `A`. -/
  edge_far_a : graph.adj (if isForward then ⟨2, by decide⟩ else ⟨0, by decide⟩)
    (if isForward then ⟨0, by decide⟩ else ⟨2, by decide⟩) = true

/-- Construct the 3-region refinement `p_0 < p_1 < q < p_2` (forward) or `p_0 < q < p_1 < p_2` (reverse)
from any validated three-cycle `Input` using a single `Itinerary.pullbackStep`. -/
def buildRefinedThreeCycle (input : Input) : RefinedThreeCycle input := by
  let p := threeCyclePartition input
  let g := threeCycleGraph input
  let p0 := p.points ⟨0, by decide⟩
  let p1 := p.points ⟨1, by decide⟩
  let p2 := p.points ⟨2, by decide⟩
  have hS0 := threeCyclePermImage input ⟨0, by decide⟩
  have hS1 := threeCyclePermImage input ⟨1, by decide⟩
  have hS2 := threeCyclePermImage input ⟨2, by decide⟩
  cases hC : input.cover.graph with
  | inl fwd =>
    have ⟨e0, e1, e2⟩ := threeCyclePerm_forward input hC
    rw [e0] at hS0; rw [e1] at hS1; rw [e2] at hS2
    have hCovBA : g.adj ⟨1, by decide⟩ ⟨0, by decide⟩ = true := threeCycleGraph_forward_ba input hC
    let step := Itinerary.pullbackStep (p.region ⟨1, by decide⟩) (p.region ⟨0, by decide⟩)
      (g.cover ⟨1, by decide⟩ ⟨0, by decide⟩ hCovBA) (p.region ⟨0, by decide⟩).full none
    let qData : (q : CoherentNamed) × Sidecar q × NamedEquivalent q.name q.conj.name ×
        Weak p1 q × Weak q p2 × NamedEquivalent (output input.polynomial q).name p1.name :=
      match step.endpointImages with
      | .inl ⟨_, hR⟩ =>
        ⟨step.interval.right, step.interval.rightOwner, step.interval.rightReal,
         (WeakThenWeak.build step.interval.lowerInside (.inl step.interval.order)).bound,
         step.interval.upperInside, hR⟩
      | .inr ⟨hL, _⟩ =>
        ⟨step.interval.left, step.interval.leftOwner, step.interval.leftReal,
         step.interval.lowerInside,
         (WeakThenWeak.build (.inl step.interval.order) step.interval.upperInside).bound, hL⟩
    let q := qData.1
    let qOwn := qData.2.1
    let qReal := qData.2.2.1
    let hP1QWeak := qData.2.2.2.1
    let hQP2Weak := qData.2.2.2.2.1
    let hPq : NamedEquivalent (output input.polynomial q).name p1.name := qData.2.2.2.2.2
    have hP1NeQ : ¬ Nonempty (NamedEquivalent p1.name q.name) := fun ⟨hEq⟩ => by
      have hImg := (Itinerary.iterate_congr input.polynomial 1 hEq).trans hPq
      exact ((p.stepOrder ⟨1, by decide⟩).replaceSecond (hS1.symm.trans hImg)).2.val.false_of_self
    have hQNeP2 : ¬ Nonempty (NamedEquivalent q.name p2.name) := fun ⟨hEq⟩ => by
      have hImg := hPq.symm.trans ((Itinerary.iterate_congr input.polynomial 1 hEq).trans hS2)
      exact ((p.stepOrder ⟨0, by decide⟩).replaceFirst hImg.symm).2.val.false_of_self
    have hP1Q : Strict p1 q := strictOfWeakNe hP1QWeak hP1NeQ
    have hQP2 : Strict q p2 := strictOfWeakNe hQP2Weak hQNeP2
    let part3 : OrderedPartition 3 :=
      { points := fun i => match i with | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => q | ⟨3, _⟩ => p2
        owners := fun i => match i with
          | ⟨0, _⟩ => p.owners ⟨0, by decide⟩ | ⟨1, _⟩ => p.owners ⟨1, by decide⟩
          | ⟨2, _⟩ => qOwn | ⟨3, _⟩ => p.owners ⟨2, by decide⟩
        reals := fun i => match i with
          | ⟨0, _⟩ => p.reals ⟨0, by decide⟩ | ⟨1, _⟩ => p.reals ⟨1, by decide⟩
          | ⟨2, _⟩ => qReal | ⟨3, _⟩ => p.reals ⟨2, by decide⟩
        stepOrder := fun i => match i with
          | ⟨0, _⟩ => p.stepOrder ⟨0, by decide⟩
          | ⟨1, _⟩ => hP1Q
          | ⟨2, _⟩ => hQP2 }
    let img3 : Fin 4 → Fin 4
      | ⟨0, _⟩ => ⟨1, by decide⟩
      | ⟨1, _⟩ => ⟨3, by decide⟩
      | ⟨2, _⟩ => ⟨1, by decide⟩
      | ⟨3, _⟩ => ⟨0, by decide⟩
    let graph3 := MarkovGraph.ofVertexImages input.polynomial part3 img3 (fun v => match v with
      | ⟨0, _⟩ => hS0 | ⟨1, _⟩ => hS1 | ⟨2, _⟩ => hPq | ⟨3, _⟩ => hS2)
    exact
      { isForward := true
        partition := part3
        hullLower_eq := rfl
        hullUpper_eq := rfl
        graph := graph3
        edge_a_mid := by dsimp only [graph3]; rw [MarkovGraph.ofVertexImages_adj]; decide
        edge_a_far := by dsimp only [graph3]; rw [MarkovGraph.ofVertexImages_adj]; decide
        edge_mid_mid := by dsimp only [graph3]; rw [MarkovGraph.ofVertexImages_adj]; decide
        edge_mid_far := by dsimp only [graph3]; rw [MarkovGraph.ofVertexImages_adj]; decide
        edge_far_a := by dsimp only [graph3]; rw [MarkovGraph.ofVertexImages_adj]; decide }
  | inr rev =>
    have ⟨e0, e1, e2⟩ := threeCyclePerm_reverse input hC
    rw [e0] at hS0; rw [e1] at hS1; rw [e2] at hS2
    have hCovBA : g.adj ⟨0, by decide⟩ ⟨1, by decide⟩ = true := threeCycleGraph_reverse_ba input hC
    let step := Itinerary.pullbackStep (p.region ⟨0, by decide⟩) (p.region ⟨1, by decide⟩)
      (g.cover ⟨0, by decide⟩ ⟨1, by decide⟩ hCovBA) (p.region ⟨1, by decide⟩).full none
    let qData : (q : CoherentNamed) × Sidecar q × NamedEquivalent q.name q.conj.name ×
        Weak p0 q × Weak q p1 × NamedEquivalent (output input.polynomial q).name p1.name :=
      match step.endpointImages with
      | .inl ⟨hL, _⟩ =>
        ⟨step.interval.left, step.interval.leftOwner, step.interval.leftReal,
         step.interval.lowerInside,
         (WeakThenWeak.build (.inl step.interval.order) step.interval.upperInside).bound, hL⟩
      | .inr ⟨_, hR⟩ =>
        ⟨step.interval.right, step.interval.rightOwner, step.interval.rightReal,
         (WeakThenWeak.build step.interval.lowerInside (.inl step.interval.order)).bound,
         step.interval.upperInside, hR⟩
    let q := qData.1
    let qOwn := qData.2.1
    let qReal := qData.2.2.1
    let hP0QWeak := qData.2.2.2.1
    let hQP1Weak := qData.2.2.2.2.1
    let hPq : NamedEquivalent (output input.polynomial q).name p1.name := qData.2.2.2.2.2
    have hP0NeQ : ¬ Nonempty (NamedEquivalent p0.name q.name) := fun ⟨hEq⟩ => by
      have hImg := (Itinerary.iterate_congr input.polynomial 1 hEq).trans hPq
      exact ((p.stepOrder ⟨1, by decide⟩).replaceSecond (hS0.symm.trans hImg)).2.val.false_of_self
    have hQNeP1 : ¬ Nonempty (NamedEquivalent q.name p1.name) := fun ⟨hEq⟩ => by
      have hImg := hPq.symm.trans ((Itinerary.iterate_congr input.polynomial 1 hEq).trans hS1)
      exact ((p.stepOrder ⟨0, by decide⟩).replaceFirst hImg.symm).2.val.false_of_self
    have hP0Q : Strict p0 q := strictOfWeakNe hP0QWeak hP0NeQ
    have hQP1 : Strict q p1 := strictOfWeakNe hQP1Weak hQNeP1
    let part3 : OrderedPartition 3 :=
      { points := fun i => match i with | ⟨0, _⟩ => p0 | ⟨1, _⟩ => q | ⟨2, _⟩ => p1 | ⟨3, _⟩ => p2
        owners := fun i => match i with
          | ⟨0, _⟩ => p.owners ⟨0, by decide⟩ | ⟨1, _⟩ => qOwn
          | ⟨2, _⟩ => p.owners ⟨1, by decide⟩ | ⟨3, _⟩ => p.owners ⟨2, by decide⟩
        reals := fun i => match i with
          | ⟨0, _⟩ => p.reals ⟨0, by decide⟩ | ⟨1, _⟩ => qReal
          | ⟨2, _⟩ => p.reals ⟨1, by decide⟩ | ⟨3, _⟩ => p.reals ⟨2, by decide⟩
        stepOrder := fun i => match i with
          | ⟨0, _⟩ => hP0Q
          | ⟨1, _⟩ => hQP1
          | ⟨2, _⟩ => p.stepOrder ⟨1, by decide⟩ }
    let img3 : Fin 4 → Fin 4
      | ⟨0, _⟩ => ⟨3, by decide⟩
      | ⟨1, _⟩ => ⟨2, by decide⟩
      | ⟨2, _⟩ => ⟨0, by decide⟩
      | ⟨3, _⟩ => ⟨2, by decide⟩
    let graph3 := MarkovGraph.ofVertexImages input.polynomial part3 img3 (fun v => match v with
      | ⟨0, _⟩ => hS0 | ⟨1, _⟩ => hPq | ⟨2, _⟩ => hS1 | ⟨3, _⟩ => hS2)
    exact
      { isForward := false
        partition := part3
        hullLower_eq := rfl
        hullUpper_eq := rfl
        graph := graph3
        edge_a_mid := by dsimp only [graph3]; rw [MarkovGraph.ofVertexImages_adj]; decide
        edge_a_far := by dsimp only [graph3]; rw [MarkovGraph.ofVertexImages_adj]; decide
        edge_mid_mid := by dsimp only [graph3]; rw [MarkovGraph.ofVertexImages_adj]; decide
        edge_mid_far := by dsimp only [graph3]; rw [MarkovGraph.ofVertexImages_adj]; decide
        edge_far_a := by dsimp only [graph3]; rw [MarkovGraph.ofVertexImages_adj]; decide }

/-- Uniform positive rational separation threshold derived from any three-cycle `Input`
(completely independent of horizon `k`). -/
def threeCycleGap (input : Input) : Rational :=
  ((buildRefinedThreeCycle input).partition.nonAdjacentStrict (i := ⟨0, by decide⟩) (j := ⟨2, by decide⟩)
    (by decide)).gap / 16

/-- `threeCycleGap input` is strictly positive for every validated three-cycle `Input`. -/
theorem threeCycleGap_pos (input : Input) : 0 < threeCycleGap input :=
  sixteenth_pos ((buildRefinedThreeCycle input).partition.nonAdjacentStrict (i := ⟨0, by decide⟩)
    (j := ⟨2, by decide⟩) (by decide)).positive

/-- Encode `k` binary choices as a list of abstract states in `{0 = A, 1 = mid, 2 = far}`:
- bit `false` emits `[0, 2]` (length 2)
- bit `true`  emits `[0, 1, 2]` (length 3). -/
private def encodeBlocks (code : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => encodeBlocks code r ++ (if bitAt code r then [0, 1, 2] else [0, 2])

/-- Helper: length of `encodeBlocks code r` is at most `3 * r`. -/
private theorem encodeBlocks_len_le (code : Nat) : (r : Nat) → (encodeBlocks code r).length ≤ 3 * r
  | 0 => Nat.le_refl 0
  | r + 1 => by
    dsimp only [encodeBlocks]
    rw [List.length_append]
    have ih := encodeBlocks_len_le code r
    cases bitAt code r
    · change (encodeBlocks code r).length + 2 ≤ 3 * (r + 1); omega0
    · change (encodeBlocks code r).length + 3 ≤ 3 * (r + 1); omega0

/-- Helper: if `a` and `b` agree on all bits `< r`, then `encodeBlocks a r = encodeBlocks b r`. -/
private theorem encodeBlocks_eq_of_agree {a b : Nat} : (r : Nat) →
    (∀ s < r, bitAt a s = bitAt b s) → encodeBlocks a r = encodeBlocks b r
  | 0, _ => rfl
  | r + 1, hAgree => by
    dsimp only [encodeBlocks]
    rw [encodeBlocks_eq_of_agree r (fun s hs => hAgree s (Nat.lt_succ_of_lt hs)),
        hAgree r (Nat.lt_succ_self r)]

/-- Helper: `encodeBlocks code r` is a prefix of `encodeBlocks code k` for `r ≤ k`. -/
private theorem encodeBlocks_prefix (code : Nat) : (r k : Nat) → r ≤ k →
    ∃ tail : List Nat, encodeBlocks code k = encodeBlocks code r ++ tail
  | r, k, hLe => by
    induction k with
    | zero =>
      have hr0 : r = 0 := by omega0
      subst hr0; exact ⟨[], rfl⟩
    | succ k ih =>
      by_cases hEq : r = k + 1
      · subst hEq; exact ⟨[], (List.append_nil _).symm⟩
      · obtain ⟨tail, hT⟩ := ih (by omega0)
        dsimp only [encodeBlocks]
        rw [hT, List.append_assoc]
        exact ⟨tail ++ (if bitAt code k then [0, 1, 2] else [0, 2]), rfl⟩

/-- Padded state sequence of length `≥ 3 * k + 1`: `encodeBlocks code k` followed by `[0, 2]` repeated. -/
private def padAlt : Nat → List Nat
  | 0 => [0]
  | n + 1 => 0 :: 2 :: padAlt n

private theorem padAlt_length : (n : Nat) → (padAlt n).length = 2 * n + 1
  | 0 => rfl
  | n + 1 => by dsimp only [padAlt, List.length]; have ih := padAlt_length n; omega0

private def fullBlockList (k code : Nat) : List Nat :=
  encodeBlocks code k ++ padAlt (2 * k)

private theorem fullBlockList_length (k code : Nat) : 3 * k + 1 ≤ (fullBlockList k code).length := by
  unfold fullBlockList
  rw [List.length_append, padAlt_length]
  omega0

/-- Abstract valid transitions of `{0, 1, 2}`: `0 → 1`, `0 → 2`, `1 → 2`, `2 → 0`. -/
private def abstractEdge (u v : Nat) : Bool :=
  (u == 0 && v == 1) || (u == 0 && v == 2) || (u == 1 && v == 2) || (u == 2 && v == 0)

/-- Structural validity of a list of states starting with `0` and ending with `2` (or empty). -/
private theorem valid_list_append {l1 l2 : List Nat}
    (h1 : ∀ i (hi : i + 1 < l1.length), abstractEdge l1[i] l1[i + 1] = true)
    (h2 : ∀ i (hi : i + 1 < l2.length), abstractEdge l2[i] l2[i + 1] = true)
    (hJoin : ∀ (hl1 : 0 < l1.length) (hl2 : 0 < l2.length),
      abstractEdge (l1[l1.length - 1]'(by omega0)) (l2[0]'hl2) = true) :
    ∀ i (hi : i + 1 < (l1 ++ l2).length), abstractEdge (l1 ++ l2)[i] (l1 ++ l2)[i + 1] = true := by
  intro i hi
  have hiLen : i + 1 < l1.length + l2.length := by rw [List.length_append] at hi; exact hi
  by_cases hIn1 : i + 1 < l1.length
  · have hi1 : i < l1.length := by omega0
    rw [list_getElem_append_left l1 l2 i hi1 (by omega0),
        list_getElem_append_left l1 l2 (i + 1) hIn1 hi]
    exact h1 i hIn1
  · by_cases hEdge : i < l1.length
    · have hiLast : i = l1.length - 1 := by omega0
      have hl1 : 0 < l1.length := by omega0
      have hl2 : 0 < l2.length := by omega0
      rw [list_getElem_append_left l1 l2 i hEdge (by omega0),
          list_getElem_append_right l1 l2 (i + 1) (Nat.le_of_not_lt hIn1) hi (by omega0)]
      have hL1 : l1[i]'hEdge = l1[l1.length - 1]'(by omega0) := by congr 1
      have hL2 : l2[i + 1 - l1.length]'(by omega0) = l2[0]'hl2 := by congr 1; omega0
      rw [hL1, hL2]
      exact hJoin hl1 hl2
    · have hi1' : i - l1.length + 1 = i + 1 - l1.length := by omega0
      rw [list_getElem_append_right l1 l2 i (Nat.le_of_not_lt hEdge) (by omega0) (by omega0),
          list_getElem_append_right l1 l2 (i + 1) (Nat.le_of_not_lt hIn1) hi (by omega0)]
      have hStep := h2 (i - l1.length) (by omega0)
      have hE : l2[i + 1 - l1.length]'(by omega0) = l2[i - l1.length + 1]'(by omega0) := by congr 1; omega0
      rw [hE]
      exact hStep

/-- Step helper for appending a valid block `blk` starting at `0` and ending at `2`. -/
private theorem valid_append_block {prev blk : List Nat}
    (ihE : ∀ i (hi : i + 1 < prev.length), abstractEdge prev[i] prev[i + 1] = true)
    (ihF : ∀ (hl : 0 < prev.length), prev[0]'hl = 0)
    (ihL : ∀ (hl : 0 < prev.length), prev[prev.length - 1]'(by omega0) = 2)
    (hBlkE : ∀ i (hi : i + 1 < blk.length), abstractEdge blk[i] blk[i + 1] = true)
    (hBlkPos : 0 < blk.length)
    (hBlkF : blk[0]'hBlkPos = 0)
    (hBlkL : blk[blk.length - 1]'(by omega0) = 2) :
    (∀ i (hi : i + 1 < (prev ++ blk).length),
      abstractEdge (prev ++ blk)[i] (prev ++ blk)[i + 1] = true) ∧
    (∀ (hl : 0 < (prev ++ blk).length), (prev ++ blk)[0]'hl = 0) ∧
    (∀ (hl : 0 < (prev ++ blk).length),
      (prev ++ blk)[(prev ++ blk).length - 1]'(by omega0) = 2) := by
  refine ⟨valid_list_append ihE hBlkE (fun hl1 hl2 => by rw [ihL hl1, hBlkF]; decide), ?_, ?_⟩
  · intro hl
    by_cases h0 : 0 < prev.length
    · rw [list_getElem_append_left prev blk 0 h0 hl]; exact ihF h0
    · have hEmpty : prev.length = 0 := by omega0
      rw [list_getElem_append_right prev blk 0 (by omega0) hl (by omega0)]
      have hZ : 0 - prev.length = 0 := by omega0
      have hE : blk[0 - prev.length]'(by omega0) = blk[0]'hBlkPos := by congr 1
      rw [hE]; exact hBlkF
  · intro hl
    have hGe : prev.length ≤ (prev ++ blk).length - 1 := by rw [List.length_append]; omega0
    have hR : (prev ++ blk).length - 1 - prev.length < blk.length := by rw [List.length_append]; omega0
    rw [list_getElem_append_right prev blk ((prev ++ blk).length - 1) hGe (by omega0) hR]
    have hIdx : (prev ++ blk).length - 1 - prev.length = blk.length - 1 := by rw [List.length_append]; omega0
    have hE : blk[(prev ++ blk).length - 1 - prev.length]'hR = blk[blk.length - 1]'(by omega0) := by
      congr 1
    rw [hE]; exact hBlkL

/-- Helper: append a single conditional block `[0, 1, 2]` or `[0, 2]` preserving validity. -/
private theorem valid_append_bit {prev : List Nat}
    (ihE : ∀ i (hi : i + 1 < prev.length), abstractEdge prev[i] prev[i + 1] = true)
    (ihF : ∀ (hl : 0 < prev.length), prev[0]'hl = 0)
    (ihL : ∀ (hl : 0 < prev.length), prev[prev.length - 1]'(by omega0) = 2)
    (bit : Bool) :
    let blk := if bit then [0, 1, 2] else [0, 2]
    (∀ i (hi : i + 1 < (prev ++ blk).length), abstractEdge (prev ++ blk)[i] (prev ++ blk)[i + 1] = true) ∧
    (∀ (hl : 0 < (prev ++ blk).length), (prev ++ blk)[0]'hl = 0) ∧
    (∀ (hl : 0 < (prev ++ blk).length), (prev ++ blk)[(prev ++ blk).length - 1]'(by omega0) = 2) := by
  cases bit
  · dsimp only
    exact valid_append_block ihE ihF ihL
      (fun i hi => by
        have h0 : i = 0 := by change i + 1 < 2 at hi; omega0
        subst h0; rfl)
      (by decide) rfl rfl
  · dsimp only
    exact valid_append_block ihE ihF ihL
      (fun i hi => by
        change i + 1 < 3 at hi
        cases i with
        | zero => rfl
        | succ i' =>
          have h0 : i' = 0 := by omega0
          subst h0; rfl)
      (by decide) rfl rfl

private theorem encodeBlocks_valid (code : Nat) : (r : Nat) →
    (∀ i (hi : i + 1 < (encodeBlocks code r).length),
      abstractEdge (encodeBlocks code r)[i] (encodeBlocks code r)[i + 1] = true) ∧
    (∀ (hl : 0 < (encodeBlocks code r).length), (encodeBlocks code r)[0]'hl = 0) ∧
    (∀ (hl : 0 < (encodeBlocks code r).length),
      (encodeBlocks code r)[(encodeBlocks code r).length - 1]'(by omega0) = 2)
  | 0 => ⟨fun _ hi => False.elim (Nat.not_lt_zero _ hi),
          fun hl => False.elim (Nat.lt_irrefl 0 hl),
          fun hl => False.elim (Nat.lt_irrefl 0 hl)⟩
  | r + 1 => by
    have ⟨ihE, ihF, ihL⟩ := encodeBlocks_valid code r
    exact valid_append_bit ihE ihF ihL (bitAt code r)

private theorem padAlt_valid : (n : Nat) →
    (∀ i (hi : i + 1 < (padAlt n).length), abstractEdge (padAlt n)[i] (padAlt n)[i + 1] = true) ∧
    (∀ (hl : 0 < (padAlt n).length), (padAlt n)[0]'hl = 0)
  | 0 => ⟨fun _ hi => by dsimp only [padAlt, List.length] at hi; omega0, fun _ => rfl⟩
  | n + 1 => by
    have ⟨ihE, ihF⟩ := padAlt_valid n
    refine ⟨fun i hi => ?_, fun _ => rfl⟩
    dsimp only [padAlt] at hi ⊢
    cases i with
    | zero => change abstractEdge 0 2 = true; decide
    | succ i' =>
      cases i' with
      | zero =>
        have hP : 0 < (padAlt n).length := by rw [padAlt_length]; omega0
        change abstractEdge 2 ((padAlt n)[0]'hP) = true
        rw [ihF hP]; decide
      | succ i'' => exact ihE i'' (by dsimp only [List.length] at hi; omega0)

private theorem fullBlockList_valid (k code : Nat) (i : Nat) (hi : i + 1 < (fullBlockList k code).length) :
    abstractEdge (fullBlockList k code)[i] (fullBlockList k code)[i + 1] = true := by
  have ⟨hE1, _, hL1⟩ := encodeBlocks_valid code k
  have ⟨hE2, hF2⟩ := padAlt_valid (2 * k)
  exact valid_list_append hE1 hE2 (fun hl1 hl2 => by rw [hL1 hl1, hF2 hl2]; decide) i hi

/-- Helper: every entry of `prev ++ blk` is `< 3` if every entry of `prev` and `blk` is `< 3`. -/
private theorem lt3_append {prev blk : List Nat}
    (h1 : ∀ i (hi : i < prev.length), prev[i]'hi < 3)
    (h2 : ∀ i (hi : i < blk.length), blk[i]'hi < 3) :
    ∀ i (hi : i < (prev ++ blk).length), (prev ++ blk)[i]'hi < 3 := by
  intro i hi
  by_cases hL : i < prev.length
  · rw [list_getElem_append_left prev blk i hL hi]; exact h1 i hL
  · have hR : i - prev.length < blk.length := by rw [List.length_append] at hi; omega0
    rw [list_getElem_append_right prev blk i (Nat.le_of_not_lt hL) hi hR]
    exact h2 (i - prev.length) hR

private theorem lt3_append_bit {prev : List Nat}
    (h1 : ∀ i (hi : i < prev.length), prev[i]'hi < 3) (bit : Bool) :
    let blk := if bit then [0, 1, 2] else [0, 2]
    ∀ i (hi : i < (prev ++ blk).length), (prev ++ blk)[i]'hi < 3 := by
  cases bit
  · dsimp only
    exact lt3_append h1 (fun j hj => by
      change j < 2 at hj
      cases j with
      | zero => change 0 < 3; decide
      | succ j' =>
        have h0 : j' = 0 := by omega0
        subst h0; change 2 < 3; decide)
  · dsimp only
    exact lt3_append h1 (fun j hj => by
      change j < 3 at hj
      cases j with
      | zero => change 0 < 3; decide
      | succ j' =>
        cases j' with
        | zero => change 1 < 3; decide
        | succ j'' =>
          have h0 : j'' = 0 := by omega0
          subst h0; change 2 < 3; decide)

/-- Every entry of `encodeBlocks code r` is `< 3`. -/
private theorem encodeBlocks_lt3 (code : Nat) : (r : Nat) →
    ∀ i (hi : i < (encodeBlocks code r).length), (encodeBlocks code r)[i]'hi < 3
  | 0, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | r + 1, i, hi => lt3_append_bit (encodeBlocks_lt3 code r) (bitAt code r) i hi

private theorem padAlt_lt3 : (n : Nat) → ∀ i (hi : i < (padAlt n).length), (padAlt n)[i]'hi < 3
  | 0, i, hi => by
    have h0 : i = 0 := by dsimp only [padAlt, List.length] at hi; omega0
    subst h0; change 0 < 3; decide
  | n + 1, i, hi => by
    dsimp only [padAlt] at hi ⊢
    cases i with
    | zero => change 0 < 3; decide
    | succ i' =>
      cases i' with
      | zero => change 2 < 3; decide
      | succ i'' => exact padAlt_lt3 n i'' (by dsimp only [List.length] at hi; omega0)

private theorem fullBlockList_lt3 (k code i : Nat) (hi : i < (fullBlockList k code).length) :
    (fullBlockList k code)[i]'hi < 3 := by
  unfold fullBlockList at hi ⊢
  by_cases hL : i < (encodeBlocks code k).length
  · rw [list_getElem_append_left _ _ i hL hi]; exact encodeBlocks_lt3 code k i hL
  · have hR : i - (encodeBlocks code k).length < (padAlt (2 * k)).length := by
      rw [List.length_append] at hi; omega0
    rw [list_getElem_append_right _ _ i (Nat.le_of_not_lt hL) hi hR]
    exact padAlt_lt3 (2 * k) _ hR

/-- Helper: index transport across list equality. -/
private theorem list_getElem_eq_of_eq {α : Type} {l1 l2 : List α} (h : l1 = l2) (i : Nat)
    (h1 : i < l1.length) (h2 : i < l2.length) : l1[i]'h1 = l2[i]'h2 := by
  subst h; rfl

/-- At the first differing bit `r < k` with prefix offset `t = (encodeBlocks a r).length`,
position `t + 2 < 3 * k + 1` has abstract state `0` for `bit = false` and `2` for `bit = true`! -/
private theorem fullBlockList_diff_at_offset {k a b r : Nat}
    (hrLt : r < k) (hAgree : ∀ s < r, bitAt a s = bitAt b s)
    (hFalse : bitAt a r = false) (hTrue : bitAt b r = true) :
    let t := (encodeBlocks a r).length
    t + 2 < 3 * k + 1 ∧
    (fullBlockList k a)[t + 2]'(Nat.lt_of_lt_of_le (by have := encodeBlocks_len_le a r; omega0)
      (fullBlockList_length k a)) = 0 ∧
    (fullBlockList k b)[t + 2]'(Nat.lt_of_lt_of_le (by have := encodeBlocks_len_le a r; omega0)
      (fullBlockList_length k b)) = 2 := by
  intro t
  have htLe : t ≤ 3 * r := encodeBlocks_len_le a r
  have ht2Lt : t + 2 < 3 * k + 1 := by omega0
  have hSamePref : encodeBlocks a r = encodeBlocks b r := encodeBlocks_eq_of_agree r hAgree
  obtain ⟨tailA, hTailA⟩ := encodeBlocks_prefix a (r + 1) k hrLt
  obtain ⟨tailB, hTailB⟩ := encodeBlocks_prefix b (r + 1) k hrLt
  have hFullA : fullBlockList k a = encodeBlocks a r ++ ([0, 2] ++ (tailA ++ padAlt (2 * k))) := by
    unfold fullBlockList; rw [hTailA]; dsimp only [encodeBlocks]
    rw [hFalse]; change (encodeBlocks a r ++ [0, 2] ++ tailA) ++ padAlt (2 * k) = _
    rw [List.append_assoc, List.append_assoc]
  have hFullB : fullBlockList k b = encodeBlocks a r ++ ([0, 1, 2] ++ (tailB ++ padAlt (2 * k))) := by
    unfold fullBlockList; rw [hTailB]; dsimp only [encodeBlocks]
    rw [← hSamePref, hTrue]; change (encodeBlocks a r ++ [0, 1, 2] ++ tailB) ++ padAlt (2 * k) = _
    rw [List.append_assoc, List.append_assoc]
  have hLenA : t + 2 < (fullBlockList k a).length := Nat.lt_of_lt_of_le ht2Lt (fullBlockList_length k a)
  have hLenB : t + 2 < (fullBlockList k b).length := Nat.lt_of_lt_of_le ht2Lt (fullBlockList_length k b)
  have hAt1 : (fullBlockList k a)[t + 1]'(by omega0) = 2 := by
    have hEq := list_getElem_eq_of_eq hFullA (t + 1) (by omega0) (by rw [← hFullA]; omega0)
    have hSub : t + 1 - t = 1 := by omega0
    have hLenTail : 1 < ([0, 2] ++ (tailA ++ padAlt (2 * k))).length := by
      rw [List.length_append, List.length_append, padAlt_length]; change 1 < 2 + _; omega0
    rw [hEq, list_getElem_append_right _ _ (t + 1) (by omega0) _ (by rw [hSub]; exact hLenTail)]
    have hE : ([0, 2] ++ (tailA ++ padAlt (2 * k)))[t + 1 - t]'(by rw [hSub]; exact hLenTail) =
        ([0, 2] ++ (tailA ++ padAlt (2 * k)))[1]'hLenTail := by
      congr 1
    rw [hE]; rfl
  have hEdge := fullBlockList_valid k a (t + 1) hLenA
  rw [hAt1] at hEdge
  have hAVal : (fullBlockList k a)[t + 2]'hLenA = 0 := by
    unfold abstractEdge at hEdge
    cases hV : (fullBlockList k a)[t + 2]'hLenA with
    | zero => rfl
    | succ v' => rw [hV] at hEdge; nomatch hEdge
  have hBVal : (fullBlockList k b)[t + 2]'hLenB = 2 := by
    have hEq := list_getElem_eq_of_eq hFullB (t + 2) hLenB (by rw [← hFullB]; exact hLenB)
    have hSub : t + 2 - t = 2 := by omega0
    have hLenTail : 2 < ([0, 1, 2] ++ (tailB ++ padAlt (2 * k))).length := by
      rw [List.length_append, List.length_append, padAlt_length]; change 2 < 3 + _; omega0
    rw [hEq, list_getElem_append_right _ _ (t + 2) (by omega0) _ (by rw [hSub]; exact hLenTail)]
    have hE : ([0, 1, 2] ++ (tailB ++ padAlt (2 * k)))[t + 2 - t]'(by rw [hSub]; exact hLenTail) =
        ([0, 1, 2] ++ (tailB ++ padAlt (2 * k)))[2]'hLenTail := by
      congr 1
    rw [hE]; rfl
  exact ⟨ht2Lt, hAVal, hBVal⟩

/-- **Universal Three-Cycle Topological Entropy Lower Bound:**
For EVERY validated three-cycle `Input` and EVERY `k : Nat`, constructs a certified
`(3 * k + 1, threeCycleGap input)`-separated family of exact size `2 ^ k` inside
`[hullLower, hullUpper]` (constructively certifying `h_top ≥ (1/3) log 2 > 0`). -/
def threeCycleSeparatedFamily (input : Input) (k : Nat) :
    SeparatedFamily input.polynomial (3 * k + 1) (threeCycleGap input) (2 ^ k) := by
  let ref := buildRefinedThreeCycle input
  let gapStrict := ref.partition.nonAdjacentStrict (i := ⟨0, by decide⟩) (j := ⟨2, by decide⟩) (by decide)
  let mapState : Nat → Fin 3 := fun s =>
    if ref.isForward then
      if h : s < 3 then ⟨s, h⟩ else ⟨0, by decide⟩
    else
      if h : s < 3 then ⟨2 - s, by omega0⟩ else ⟨2, by decide⟩
  have mapState_edge : ∀ u v : Nat, u < 3 → v < 3 → abstractEdge u v = true →
      ref.graph.adj (mapState u) (mapState v) = true := fun u v hu hv hE => by
    unfold abstractEdge at hE
    cases u with
    | zero =>
      cases v with
      | zero => nomatch hE
      | succ v1 =>
        cases v1 with
        | zero =>
          dsimp only [mapState]
          cases hF : ref.isForward with
          | true =>
            have h := ref.edge_a_mid; rw [hF] at h; exact h
          | false =>
            have h := ref.edge_a_mid; rw [hF] at h; exact h
        | succ v2 =>
          have h0 : v2 = 0 := by omega0
          subst h0; dsimp only [mapState]
          cases hF : ref.isForward with
          | true => have h := ref.edge_a_far; rw [hF] at h; exact h
          | false => have h := ref.edge_a_far; rw [hF] at h; exact h
    | succ u1 =>
      cases u1 with
      | zero =>
        cases v with
        | zero => nomatch hE
        | succ v1 =>
          cases v1 with
          | zero => nomatch hE
          | succ v2 =>
            have h0 : v2 = 0 := by omega0
            subst h0; dsimp only [mapState]
            cases hF : ref.isForward with
            | true => have h := ref.edge_mid_far; rw [hF] at h; exact h
            | false => have h := ref.edge_mid_far; rw [hF] at h; exact h
      | succ u2 =>
        have h0 : u2 = 0 := by omega0
        subst h0
        cases v with
        | zero =>
          dsimp only [mapState]
          cases hF : ref.isForward with
          | true => have h := ref.edge_far_a; rw [hF] at h; exact h
          | false => have h := ref.edge_far_a; rw [hF] at h; exact h
        | succ v1 =>
          cases v1 with
          | zero => nomatch hE
          | succ v2 =>
            have h0' : v2 = 0 := by omega0
            subst h0'; nomatch hE
  let len := 3 * k
  let pathExact : Fin (2 ^ k) → Fin (len + 1) → Fin 3 := fun code j =>
    mapState ((fullBlockList k code.val)[j.val]'(Nat.lt_of_lt_of_le j.isLt
      (fullBlockList_length k code.val)))
  have validExact : (code : Fin (2 ^ k)) → (i : Fin len) →
      ref.graph.adj (pathExact code i.castSucc) (pathExact code i.succ) = true := fun code i => by
    dsimp only [pathExact]
    have hLt1 := fullBlockList_lt3 k code.val i.val
      (Nat.lt_of_lt_of_le i.castSucc.isLt (fullBlockList_length k code.val))
    have hLt2 := fullBlockList_lt3 k code.val (i.val + 1)
      (Nat.lt_of_lt_of_le i.succ.isLt (fullBlockList_length k code.val))
    have hEdge := fullBlockList_valid k code.val i.val
      (Nat.lt_of_lt_of_le i.succ.isLt (fullBlockList_length k code.val))
    exact mapState_edge _ _ hLt1 hLt2 hEdge
  let chainOf : (code : Fin (2 ^ k)) →
      PathPullback ref.graph (pathExact code)
        (ref.partition.region (pathExact code ⟨len, Nat.lt_succ_self len⟩)).full :=
    fun code => PathPullback.build ref.graph none len (pathExact code) (validExact code)
      (ref.partition.region (pathExact code ⟨len, Nat.lt_succ_self len⟩)).full
  exact
    { epsPos := threeCycleGap_pos input
      hullLower := ref.partition.hullLower
      hullUpper := ref.partition.hullUpper
      points := fun code => (chainOf code).interval.left
      owners := fun code => (chainOf code).interval.leftOwner
      reals := fun code => (chainOf code).interval.leftReal
      inHull := fun code =>
        let rHull := ref.partition.regionInHull (pathExact code ⟨0, Nat.zero_lt_succ len⟩)
        let bnd := (chainOf code).visitBounds (leftEndpoint (chainOf code).interval) ⟨0, Nat.zero_lt_succ len⟩
        ⟨(WeakThenWeak.build rHull.1 bnd.1).bound, (WeakThenWeak.build bnd.2 rHull.2).bound⟩
      separated := fun i j hLt => by
        let ⟨r, hrLt, hrDiff, hrAgree⟩ := firstDiffBit k i.val j.val i.isLt j.isLt (by omega0)
        cases hbi : bitAt i.val r with
        | false =>
          cases hbj : bitAt j.val r with
          | false => exact False.elim (hrDiff (hbi.trans hbj.symm))
          | true =>
            have ⟨htLt, hA0, hB2⟩ := fullBlockList_diff_at_offset hrLt hrAgree hbi hbj
            let step : Fin (3 * k + 1) := ⟨(encodeBlocks i.val r).length + 2, htLt⟩
            have bi := (chainOf i).visitBounds (leftEndpoint (chainOf i).interval) step
            have bj := (chainOf j).visitBounds (leftEndpoint (chainOf j).interval) step
            have hpi : pathExact i step = mapState 0 := by dsimp only [pathExact]; rw [hA0]
            have hpj : pathExact j step = mapState 2 := by dsimp only [pathExact]; rw [hB2]
            rw [hpi] at bi; rw [hpj] at bj
            cases hF : ref.isForward with
            | true =>
              have e0 : mapState 0 = ⟨0, by decide⟩ := by dsimp only [mapState]; rw [hF]; rfl
              have e2 : mapState 2 = ⟨2, by decide⟩ := by dsimp only [mapState]; rw [hF]; rfl
              rw [e0] at bi; rw [e2] at bj
              exact ⟨step, separationOfNonAdjacent bi.2 gapStrict bj.1⟩
            | false =>
              have e0 : mapState 0 = ⟨2, by decide⟩ := by dsimp only [mapState]; rw [hF]; rfl
              have e2 : mapState 2 = ⟨0, by decide⟩ := by dsimp only [mapState]; rw [hF]; rfl
              rw [e0] at bi; rw [e2] at bj
              exact ⟨step, separationOfNonAdjacentRev bj.2 gapStrict bi.1⟩
        | true =>
          cases hbj : bitAt j.val r with
          | false =>
            have hAgreeRev : ∀ s < r, bitAt j.val s = bitAt i.val s := fun s hs => (hrAgree s hs).symm
            have ⟨htLt, hB0, hA2⟩ := fullBlockList_diff_at_offset hrLt hAgreeRev hbj hbi
            let step : Fin (3 * k + 1) := ⟨(encodeBlocks j.val r).length + 2, htLt⟩
            have bi := (chainOf i).visitBounds (leftEndpoint (chainOf i).interval) step
            have bj := (chainOf j).visitBounds (leftEndpoint (chainOf j).interval) step
            have hpi : pathExact i step = mapState 2 := by dsimp only [pathExact]; rw [hA2]
            have hpj : pathExact j step = mapState 0 := by dsimp only [pathExact]; rw [hB0]
            rw [hpi] at bi; rw [hpj] at bj
            cases hF : ref.isForward with
            | true =>
              have e0 : mapState 0 = ⟨0, by decide⟩ := by dsimp only [mapState]; rw [hF]; rfl
              have e2 : mapState 2 = ⟨2, by decide⟩ := by dsimp only [mapState]; rw [hF]; rfl
              rw [e2] at bi; rw [e0] at bj
              exact ⟨step, separationOfNonAdjacentRev bj.2 gapStrict bi.1⟩
            | false =>
              have e0 : mapState 0 = ⟨2, by decide⟩ := by dsimp only [mapState]; rw [hF]; rfl
              have e2 : mapState 2 = ⟨0, by decide⟩ := by dsimp only [mapState]; rw [hF]; rfl
              rw [e2] at bi; rw [e0] at bj
              exact ⟨step, separationOfNonAdjacent bi.2 gapStrict bj.1⟩
          | true => exact False.elim (hrDiff (hbi.trans hbj.symm)) }

/-! ### Theorem 3: All `fib (n + 2)` admissible Fibonacci itineraries realized on any three-cycle -/

/-- Helper: `noAdjA w = true` implies no adjacent `false, false` entries in `w`. -/
private theorem noAdjA_step : (w : List Bool) → noAdjA w = true →
    (i : Nat) → (hi : i + 1 < w.length) →
    w[i]'(by omega0) = false → w[i + 1]'hi = true
  | [], _, _, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | [_], _, _, hi, _ => by dsimp only [List.length] at hi; omega0
  | false :: false :: _, hNo, _, _, _ => by dsimp only [noAdjA] at hNo; nomatch hNo
  | false :: true :: rest, hNo, 0, _, _ => rfl
  | false :: true :: rest, hNo, i + 1, hi, hF =>
    noAdjA_step (true :: rest) hNo i (by dsimp only [List.length] at hi ⊢; omega0) hF
  | true :: b :: rest, hNo, 0, _, hF => by nomatch hF
  | true :: b :: rest, hNo, i + 1, hi, hF =>
    noAdjA_step (b :: rest) (by cases b <;> exact hNo) i (by dsimp only [List.length] at hi ⊢; omega0) hF

set_option genInjectivity false in
/-- Realization of all `fib (n + 2)` distinct admissible length-`n` `{A, B}`-itineraries on a
validated three-cycle `Input`, with exponential growth bound `3 ^ n ≤ 2 ^ n * fib (n + 2)`. -/
structure FibonacciItineraryFamily (input : Input) (n : Nat) : Type 2 where
  /-- Exact `fib (n + 2)` admissible words of length `n`. -/
  words : Fin (fib (n + 2)) → List Bool
  /-- Exact word length `n` for every word. -/
  wordLen : (i : Fin (fib (n + 2))) → (words i).length = n
  /-- Pairwise distinctness of the `fib (n + 2)` words. -/
  wordsDistinct : ∀ i j : Fin (fib (n + 2)), i.val < j.val → words i ≠ words j
  /-- Real algebraic channels realizing each itinerary inside `[hullLower, hullUpper]`. -/
  points : Fin (fib (n + 2)) → CoherentNamed
  /-- Retained algebraic sidecars. -/
  owners : (i : Fin (fib (n + 2))) → Sidecar (points i)
  /-- Operational realness certificates. -/
  reals : (i : Fin (fib (n + 2))) → NamedEquivalent (points i).name (points i).conj.name
  /-- Per-step itinerary region membership for every `0 ≤ step < n`. -/
  itineraryBounds : (i : Fin (fib (n + 2))) → (step : Fin n) →
    let reg := (threeCyclePartition input).region
      (threeCycleSymbolRegion input ((words i)[step.val]'(by rw [wordLen i]; exact step.isLt)))
    Weak reg.left (iterateChannel input.polynomial step.val (points i)) ×
    Weak (iterateChannel input.polynomial step.val (points i)) reg.right
  /-- Constructive exponential growth bound `3 ^ n ≤ 2 ^ n * fib (n + 2)`. -/
  growthBound : 3 ^ n ≤ 2 ^ n * fib (n + 2)

/-- Realize all `fib (n + 2)` distinct admissible `{A, B}`-itineraries of length `n` on any `Input`. -/
def threeCycleFibonacciItineraries (input : Input) (n : Nat) :
    FibonacciItineraryFamily input n := by
  let g := threeCycleGraph input
  let p := threeCyclePartition input
  have hLen := fibWords_length n
  let wordOf : Fin (fib (n + 2)) → List Bool := fun i => (fibWords n)[i.val]'(by rw [hLen]; exact i.isLt)
  have hWordLen : ∀ i : Fin (fib (n + 2)), (wordOf i).length = n := fun i =>
    fibWords_word_length n i.val (by rw [hLen]; exact i.isLt)
  have hWordNoAA : ∀ i : Fin (fib (n + 2)), noAdjA (wordOf i) = true := fun i =>
    fibWords_noAdjA n i.val (by rw [hLen]; exact i.isLt)
  let symOf : Fin (fib (n + 2)) → Fin (n + 1) → Bool := fun i j =>
    if h : j.val < n then (wordOf i)[j.val]'(by rw [hWordLen i]; exact h) else true
  let pathOf : Fin (fib (n + 2)) → Fin (n + 1) → Fin 2 := fun i j =>
    threeCycleSymbolRegion input (symOf i j)
  have validOf : (i : Fin (fib (n + 2))) → (j : Fin n) →
      g.adj (pathOf i j.castSucc) (pathOf i j.succ) = true := fun i j => by
    apply threeCycleGraph_adj_of_noAdjA
    intro hFalse
    dsimp only [symOf] at hFalse ⊢
    simp only [Fin.val_castSucc, Fin.val_succ] at hFalse ⊢
    rw [dite_eq_left j.isLt] at hFalse
    by_cases hNext : j.val + 1 < n
    · rw [dite_eq_left hNext]
      exact noAdjA_step (wordOf i) (hWordNoAA i) j.val (by rw [hWordLen i]; exact hNext) hFalse
    · rw [dite_eq_right hNext]
  let chainOf : (i : Fin (fib (n + 2))) →
      PathPullback g (pathOf i) (p.region (pathOf i ⟨n, Nat.lt_succ_self n⟩)).full := fun i =>
    PathPullback.build g none n (pathOf i) (validOf i) (p.region (pathOf i ⟨n, Nat.lt_succ_self n⟩)).full
  exact
    { words := wordOf
      wordLen := hWordLen
      wordsDistinct := fun i j hLt =>
        fibWords_distinct n i.val j.val (by rw [hLen]; exact i.isLt) (by rw [hLen]; exact j.isLt) hLt
      points := fun i => (chainOf i).interval.left
      owners := fun i => (chainOf i).interval.leftOwner
      reals := fun i => (chainOf i).interval.leftReal
      itineraryBounds := fun i step => by
        have hBnd := (chainOf i).visitBounds (leftEndpoint (chainOf i).interval) step.castSucc
        have hSym : pathOf i step.castSucc =
            threeCycleSymbolRegion input ((wordOf i)[step.val]'(by rw [hWordLen i]; exact step.isLt)) := by
          dsimp only [pathOf, symOf]
          simp only [Fin.val_castSucc]
          rw [dite_eq_left step.isLt]
        rw [hSym] at hBnd
        exact hBnd
      growthBound := three_pow_le_two_pow_fib n }

end Purelib.Dynamics.Interval.Entropy
end
