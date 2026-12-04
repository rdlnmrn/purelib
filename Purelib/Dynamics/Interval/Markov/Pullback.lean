module

public import Purelib.Dynamics.Interval.Markov.Graph
public import Purelib.Dynamics.Interval.Itinerary.Pullback
public import Purelib.Dynamics.Interval.ReturnSite
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# General backward pullbacks along arbitrary Markov paths

Reuses `Itinerary.pullbackStep` to pull any inner subinterval backward along an
arbitrary finite admissible path `w_0 → w_1 → ... → w_len` in a `MarkovGraph`,
producing the starting subinterval `K_0 ⊆ region (w_0)`, composed endpoint-image
identities, forward region-membership bounds at every intermediate iterate, and
opposite return-endpoint bounds for closed cycles.
-/

public section
namespace Purelib.Dynamics.Interval.Markov

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (WeakThenWeak)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.Dynamics.Interval.Itinerary
open Purelib.Dynamics.Interval.SelectedReturnSite (EndpointReturnBounds)

/-- Compose two weak real-order bounds. -/
private def weakTrans {x y z : CoherentNamed} (h1 : Weak x y) (h2 : Weak y z) : Weak x z :=
  (WeakThenWeak.build h1 h2).bound

/-- Shift an admissible path forward by one vertex: `tail i = path (i + 1)`. -/
@[expose] def tailPath {k len : Nat} (path : Fin (len + 2) → Fin k) : Fin (len + 1) → Fin k :=
  fun i => path i.succ

/-- Admissibility of the shifted path. -/
theorem tailPath_valid {polynomial : CoefficientPolynomial} {k len : Nat}
    {partition : OrderedPartition k} {graph : MarkovGraph polynomial partition}
    {path : Fin (len + 2) → Fin k}
    (valid : (i : Fin (len + 1)) → graph.adj (path i.castSucc) (path i.succ) = true)
    (i : Fin len) :
    graph.adj (tailPath path i.castSucc) (tailPath path i.succ) = true :=
  valid i.succ

set_option genInjectivity false in
/-- Result of pulling an inner subinterval backward along an admissible path
`path 0 → path 1 → ... → path len` in a `MarkovGraph`. -/
structure PathPullback {polynomial : CoefficientPolynomial} {k len : Nat}
    {partition : OrderedPartition k} (graph : MarkovGraph polynomial partition)
    (path : Fin (len + 1) → Fin k)
    (inner : IntervalWithin (partition.region (path ⟨len, Nat.lt_succ_self len⟩)).left
      (partition.region (path ⟨len, Nat.lt_succ_self len⟩)).right) : Type 2 where
  /-- Starting pullback subinterval `K_0 ⊆ region (path 0)`. -/
  interval : IntervalWithin (partition.region (path ⟨0, Nat.zero_lt_succ len⟩)).left
    (partition.region (path ⟨0, Nat.zero_lt_succ len⟩)).right
  /-- Composed endpoint images mapping `K_0.{left, right}` onto `inner.{left, right}` in `len` steps. -/
  endpointImages :
    (NamedEquivalent (iterateChannel polynomial len interval.left).name inner.left.name ×
     NamedEquivalent (iterateChannel polynomial len interval.right).name inner.right.name) ⊕
    (NamedEquivalent (iterateChannel polynomial len interval.left).name inner.right.name ×
     NamedEquivalent (iterateChannel polynomial len interval.right).name inner.left.name)
  /-- Forward region membership along every step `0 ≤ j ≤ len` for any point in `K_0`. -/
  visitBounds : (pt : IntervalWithin.Point interval) → (j : Fin (len + 1)) →
    Weak (partition.region (path j)).left (iterateChannel polynomial j.val pt.channel) ×
    Weak (iterateChannel polynomial j.val pt.channel) (partition.region (path j)).right

constructive_injectivity PathPullback

namespace PathPullback

/-- Construct the backward pullback along any admissible path `path 0 → ... → path len`. -/
def build {polynomial : CoefficientPolynomial} {k : Nat}
    {partition : OrderedPartition k} (graph : MarkovGraph polynomial partition)
    (request : Option Rational) :
    (len : Nat) → (path : Fin (len + 1) → Fin k) →
    ((i : Fin len) → graph.adj (path i.castSucc) (path i.succ) = true) →
    (inner : IntervalWithin (partition.region (path ⟨len, Nat.lt_succ_self len⟩)).left
      (partition.region (path ⟨len, Nat.lt_succ_self len⟩)).right) →
    PathPullback graph path inner
  | 0, _, _, inner =>
    { interval := inner
      endpointImages := .inl ⟨NamedEquivalent.refl inner.left.name, NamedEquivalent.refl inner.right.name⟩
      visitBounds := fun pt j => by
        have h0 : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega0)
        subst h0
        let outer := pt.outer
        exact ⟨outer.lowerBound, outer.upperBound⟩ }
  | len + 1, path, valid, inner =>
    let rest := build graph request len (tailPath path) (tailPath_valid valid) inner
    let step := pullbackStep
      (partition.region (path ⟨0, Nat.zero_lt_succ (len + 1)⟩))
      (partition.region (path ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ len)⟩))
      (graph.cover (path ⟨0, Nat.zero_lt_succ (len + 1)⟩)
        (path ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ len)⟩)
        (valid ⟨0, Nat.zero_lt_succ len⟩))
      rest.interval
      request
    let imgs :=
      match step.endpointImages, rest.endpointImages with
      | .inl ⟨sL, sR⟩, .inl ⟨rL, rR⟩ =>
        .inl ⟨(iterate_congr polynomial len sL).trans rL,
              (iterate_congr polynomial len sR).trans rR⟩
      | .inl ⟨sL, sR⟩, .inr ⟨rL, rR⟩ =>
        .inr ⟨(iterate_congr polynomial len sL).trans rL,
              (iterate_congr polynomial len sR).trans rR⟩
      | .inr ⟨sL, sR⟩, .inl ⟨rL, rR⟩ =>
        .inr ⟨(iterate_congr polynomial len sL).trans rR,
              (iterate_congr polynomial len sR).trans rL⟩
      | .inr ⟨sL, sR⟩, .inr ⟨rL, rR⟩ =>
        .inl ⟨(iterate_congr polynomial len sL).trans rR,
              (iterate_congr polynomial len sR).trans rL⟩
    { interval := step.interval
      endpointImages := imgs
      visitBounds := fun pt j => by
        cases hJ : j.val with
        | zero =>
          have h0 : j = ⟨0, Nat.zero_lt_succ (len + 1)⟩ := Fin.ext hJ
          subst h0
          let outer := pt.outer
          exact ⟨outer.lowerBound, outer.upperBound⟩
        | succ m =>
          have hMLt : m < len + 1 := by omega0
          have hJeq : j = (⟨m, hMLt⟩ : Fin (len + 1)).succ := Fin.ext hJ
          subst hJeq
          let ⟨pt1, eq1⟩ := step.stepPoint pt
          have hIter : iterateChannel polynomial (m + 1) pt.channel =
              iterateChannel polynomial m pt1.channel := by
            change iterateChannel polynomial m (output polynomial pt.channel) =
              iterateChannel polynomial m pt1.channel
            rw [eq1]
          exact hIter.symm ▸ rest.visitBounds pt1 ⟨m, hMLt⟩ }

/-- Opposite return-endpoint bounds on `K_0 ⊆ region (cyc.word 0)` for any closed `AdmissibleCycle`. -/
def cycleReturnBounds {polynomial : CoefficientPolynomial} {k n : Nat} {pos : 0 < n}
    {partition : OrderedPartition k} {graph : MarkovGraph polynomial partition}
    (cyc : AdmissibleCycle graph n pos)
    (chain : PathPullback graph cyc.toPath
      (partition.region (cyc.toPath ⟨n, Nat.lt_succ_self n⟩)).full) :
    EndpointReturnBounds polynomial n chain.interval := by
  let k0 := chain.interval
  have hSameRegion : cyc.toPath ⟨n, Nat.lt_succ_self n⟩ = cyc.toPath ⟨0, Nat.zero_lt_succ n⟩ :=
    cyc.toPath_last.trans cyc.toPath_zero.symm
  have hLeftEq : (partition.region (cyc.toPath ⟨n, Nat.lt_succ_self n⟩)).left =
      (partition.region (cyc.toPath ⟨0, Nat.zero_lt_succ n⟩)).left :=
    congrArg (fun r => (partition.region r).left) hSameRegion
  have hRightEq : (partition.region (cyc.toPath ⟨n, Nat.lt_succ_self n⟩)).right =
      (partition.region (cyc.toPath ⟨0, Nat.zero_lt_succ n⟩)).right :=
    congrArg (fun r => (partition.region r).right) hSameRegion
  let eqLeft : NamedEquivalent (partition.region (cyc.toPath ⟨n, Nat.lt_succ_self n⟩)).left.name
      (partition.region (cyc.toPath ⟨0, Nat.zero_lt_succ n⟩)).left.name :=
    congrArg CoherentNamed.name hLeftEq ▸ NamedEquivalent.refl _
  let eqRight : NamedEquivalent (partition.region (cyc.toPath ⟨n, Nat.lt_succ_self n⟩)).right.name
      (partition.region (cyc.toPath ⟨0, Nat.zero_lt_succ n⟩)).right.name :=
    congrArg CoherentNamed.name hRightEq ▸ NamedEquivalent.refl _
  match chain.endpointImages with
  | .inl ⟨eqL, eqR⟩ =>
    let eqL' := eqL.trans eqLeft
    let eqR' := eqR.trans eqRight
    exact .inl ⟨weakTrans (.inr eqL') k0.lowerInside, weakTrans k0.upperInside (.inr eqR'.symm)⟩
  | .inr ⟨eqL, eqR⟩ =>
    let eqL' := eqL.trans eqRight
    let eqR' := eqR.trans eqLeft
    exact .inr ⟨weakTrans (.inl k0.order) (weakTrans k0.upperInside (.inr eqL'.symm)),
                weakTrans (.inr eqR') (weakTrans k0.lowerInside (.inl k0.order))⟩

end PathPullback
end Purelib.Dynamics.Interval.Markov
end
