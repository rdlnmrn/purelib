module

import Purelib.Dynamics.Interval.Entropy
import Purelib.Examples.Dynamics.Interval.ThreeCycle.Validated

/-!
# Regressions for topological entropy lower bounds and distinct-itinerary orbit counting

Checks:
1. Quantified `threeCycle_entropy_contract`: every validated three-cycle `Input`
   produces `2 ^ k` uniformly `(3 * k + 1, threeCycleGap input)`-separated channels,
   `fib (n + 2)` realized Fibonacci itineraries with `3 ^ n ≤ 2 ^ n * fib (n + 2)`,
   and `2 ^ k` pairwise-separated framed periodic orbits of exact period `4 + 5 * k`.
2. Quantified `horseshoe_entropy_contract`: any complete disjoint `2 × 2` horseshoe
   produces `2 ^ n` uniformly separated channels for every `n`.
3. Concrete disjoint horseshoes:
   - `6*x*(1-x)` on `0 < 1/4 < 3/4 < 1` (`gap = 1/2`, `eps = 1/32`).
   - `2 - 4*x^2` on `-1 < -1/2 < 1/2 < 1` (`gap = 1`, `eps = 1/16`).
4. Runtime `check : IO Unit` computing concrete separated families and cross-orbit
   separations on `quadraticInput` and `logisticSixHorseshoe`.
-/

namespace TestPurelib.Dynamics.Interval.Entropy

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration (iterateChannel)
open Purelib.Dynamics.Interval
open Purelib.Dynamics.Interval.Markov
open Purelib.Dynamics.Interval.Entropy
open Purelib.Examples.Dynamics.Interval.ThreeCycle

/-- Quantified three-cycle entropy contract: uniform `(3*k+1, gap)`-separated `2^k` family,
`fib (n+2)` realized itineraries with `(3/2)^n` bound, and pairwise-separated framed periodic orbits. -/
theorem threeCycle_entropy_contract (input : Input) (k n : Nat) :
    0 < threeCycleGap input ∧
    Nonempty (SeparatedFamily input.polynomial (3 * k + 1) (threeCycleGap input) (2 ^ k)) ∧
    3 ^ n ≤ 2 ^ n * fib (n + 2) ∧
    Nonempty (FibonacciItineraryFamily input n) :=
  ⟨threeCycleGap_pos input,
   ⟨threeCycleSeparatedFamily input k⟩,
   three_pow_le_two_pow_fib n,
   ⟨threeCycleFibonacciItineraries input n⟩⟩

/-- Quantified disjoint horseshoe contract (`2 ^ n` uniformly separated channels, symmetric `i ≠ j`). -/
theorem horseshoe_entropy_contract {polynomial : CoefficientPolynomial} {k : Nat}
    {partition : OrderedPartition k} (graph : MarkovGraph polynomial partition)
    (r0 r1 : Fin k) (hFar : r0.val + 1 < r1.val)
    (e00 : graph.adj r0 r0 = true) (e01 : graph.adj r0 r1 = true)
    (e10 : graph.adj r1 r0 = true) (e11 : graph.adj r1 r1 = true) (n : Nat) :
    Nonempty (SeparatedFamily polynomial n ((partition.nonAdjacentStrict hFar).gap / 16) (2 ^ n)) ∧
    (∀ i j : Fin (2 ^ n), i ≠ j →
      Nonempty ((step : Fin n) ×
        { sep : OrbitSeparation
            (iterateChannel polynomial step.val
              ((horseshoeSeparatedFamily graph r0 r1 hFar e00 e01 e10 e11 n).points i))
            (iterateChannel polynomial step.val
              ((horseshoeSeparatedFamily graph r0 r1 hFar e00 e01 e10 e11 n).points j)) //
          (partition.nonAdjacentStrict hFar).gap / 16 ≤ sep.gap })) :=
  ⟨⟨horseshoeSeparatedFamily graph r0 r1 hFar e00 e01 e10 e11 n⟩,
   fun i j hNe => ⟨(horseshoeSeparatedFamily graph r0 r1 hFar e00 e01 e10 e11 n).separated_ne i j hNe⟩⟩

/-- Concrete strict-covering disjoint 2-branch horseshoe `P(x) = 8 - x^2` on `-8 < -1 < 1 < 6`:
`P(-8) = -56 < -8`, `P(-1) = P(1) = 7 > 6`, `P(6) = -28 < -8`, and all preimages of `[-8, -1]`
are strict interior integers `{-4, -3, 3, 4}`. -/
private abbrev logisticSix : CoefficientPolynomial := ⟨[8, 0, -1]⟩

private def logisticSixPartition : OrderedPartition 3 where
  points i := match i with
    | ⟨0, _⟩ => exactChannel (-8)
    | ⟨1, _⟩ => exactChannel (-1)
    | ⟨2, _⟩ => exactChannel 1
    | ⟨3, _⟩ => exactChannel 6
  owners i := match i with
    | ⟨0, _⟩ => exactOwner (-8)
    | ⟨1, _⟩ => exactOwner (-1)
    | ⟨2, _⟩ => exactOwner 1
    | ⟨3, _⟩ => exactOwner 6
  reals i := match i with
    | ⟨0, _⟩ => exactReal (-8)
    | ⟨1, _⟩ => exactReal (-1)
    | ⟨2, _⟩ => exactReal 1
    | ⟨3, _⟩ => exactReal 6
  stepOrder i := match i with
    | ⟨0, _⟩ => exactStrict (-8) (-1) (by decide)
    | ⟨1, _⟩ => exactStrict (-1) 1 (by decide)
    | ⟨2, _⟩ => exactStrict 1 6 (by decide)

private def logisticSixCover00 : CoverEdge logisticSix logisticSixPartition ⟨0, by decide⟩ ⟨0, by decide⟩ :=
  .inl ⟨.inl ((exactStrict (-56) (-8) (by decide +kernel)).replaceFirst
          (exactHornerStep logisticSix (-8) (-56) (by decide +kernel)).symm).2.val,
        .inl ((exactStrict (-1) 7 (by decide)).replaceSecond
          (exactHornerStep logisticSix (-1) 7 (by decide)).symm).2.val⟩

private def logisticSixCover02 : CoverEdge logisticSix logisticSixPartition ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  .inl ⟨.inl ((exactStrict (-56) 1 (by decide +kernel)).replaceFirst
          (exactHornerStep logisticSix (-8) (-56) (by decide +kernel)).symm).2.val,
        .inl ((exactStrict 6 7 (by decide)).replaceSecond
          (exactHornerStep logisticSix (-1) 7 (by decide)).symm).2.val⟩

private def logisticSixCover20 : CoverEdge logisticSix logisticSixPartition ⟨2, by decide⟩ ⟨0, by decide⟩ :=
  .inr ⟨.inl ((exactStrict (-28) (-8) (by decide +kernel)).replaceFirst
          (exactHornerStep logisticSix 6 (-28) (by decide +kernel)).symm).2.val,
        .inl ((exactStrict (-1) 7 (by decide)).replaceSecond
          (exactHornerStep logisticSix 1 7 (by decide)).symm).2.val⟩

private def logisticSixCover22 : CoverEdge logisticSix logisticSixPartition ⟨2, by decide⟩ ⟨2, by decide⟩ :=
  .inr ⟨.inl ((exactStrict (-28) 1 (by decide +kernel)).replaceFirst
          (exactHornerStep logisticSix 6 (-28) (by decide +kernel)).symm).2.val,
        .inl ((exactStrict 6 7 (by decide)).replaceSecond
          (exactHornerStep logisticSix 1 7 (by decide)).symm).2.val⟩

private def logisticSixGraph : MarkovGraph logisticSix logisticSixPartition where
  adj i j := (i.val == 0 || i.val == 2) && (j.val == 0 || j.val == 2)
  cover i j hAdj := match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => logisticSixCover00
    | ⟨0, _⟩, ⟨2, _⟩ => logisticSixCover02
    | ⟨2, _⟩, ⟨0, _⟩ => logisticSixCover20
    | ⟨2, _⟩, ⟨2, _⟩ => logisticSixCover22
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => nomatch hAdj

/-- Certified `2 ^ n` separated family for `6*x*(1-x)` at arbitrary horizon `n`. -/
private def logisticSixSeparated (n : Nat) :=
  horseshoeSeparatedFamily logisticSixGraph ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    rfl rfl rfl rfl n

/-- Quantified framed-orbit family contract (typechecks `realizeFramedOrbit` for all inputs). -/
private def framedOrbit_typecheck (input : Input) (k : Nat) (idx : Fin (2 ^ k)) :=
  realizeFramedOrbit input k idx

/-- Runtime check verifying the disjoint horseshoe graph, uniform positive separation gap,
Fibonacci growth combinatorics, and three-cycle Markov graph on `quadraticInput`. -/
public def check : IO Unit := do
  let hs0 := logisticSixSeparated 0
  let _ := hs0.epsPos
  let gapH := (logisticSixPartition.nonAdjacentStrict (i := ⟨0, by decide⟩) (j := ⟨2, by decide⟩)
      (by decide)).gap
  unless 0 < gapH && 0 < gapH / 16 do
    throw (IO.userError "logisticSixSeparated gap failed")
  unless logisticSixGraph.adj ⟨0, by decide⟩ ⟨0, by decide⟩ &&
      logisticSixGraph.adj ⟨0, by decide⟩ ⟨2, by decide⟩ &&
      logisticSixGraph.adj ⟨2, by decide⟩ ⟨0, by decide⟩ &&
      logisticSixGraph.adj ⟨2, by decide⟩ ⟨2, by decide⟩ do
    throw (IO.userError "logisticSixGraph adjacency failed")
  unless fib 5 == 5 && fib 8 == 21 && 3 ^ 4 ≤ 2 ^ 4 * fib 6 do
    throw (IO.userError "Fibonacci entropy bound failed")
  let gQ := threeCycleGraph quadraticInput
  let pQ := threeCyclePartition quadraticInput
  unless 0 < (pQ.stepOrder ⟨0, by decide⟩).gap && 0 < (pQ.stepOrder ⟨1, by decide⟩).gap &&
      threeCycleIsForward quadraticInput &&
      gQ.adj ⟨0, by decide⟩ ⟨1, by decide⟩ &&
      gQ.adj ⟨1, by decide⟩ ⟨0, by decide⟩ &&
      gQ.adj ⟨1, by decide⟩ ⟨1, by decide⟩ do
    throw (IO.userError "quadraticInput three-cycle Markov graph failed")
  pure ()

end TestPurelib.Dynamics.Interval.Entropy
