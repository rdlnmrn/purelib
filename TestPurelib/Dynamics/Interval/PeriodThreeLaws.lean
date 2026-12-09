module

import Purelib.Examples.Dynamics.Interval.ThreeCycle.Validated
import Purelib.Examples.Dynamics.Interval.LogisticThreeCycle.Input
import Purelib.Dynamics.Interval

/-!
# Quantified period-three theorem and contract regressions

Checks the total period-three construction for arbitrary positive `n` across
all four validated examples (quadratic, cubic, reflected cubic, and nonrational
logistic), along with larger odd/composite itineraries, shared-endpoint
exclusions, separation accuracy conversions, and persistent CCL cursor laws.
-/

namespace TestPurelib.Dynamics.Interval.PeriodThreeLaws

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict
open Purelib.Dynamics.Interval
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.Dynamics.Interval.Itinerary
open Purelib.Examples.Dynamics.Interval.ThreeCycle
open Purelib.Examples.Dynamics.Interval.LogisticThreeCycle

/-- Quantified exact-period, convex-hull, region-itinerary, pairwise-distinctness,
all-time periodicity, and minimal-period divisibility contract for arbitrary `n > 0`
on any validated input. -/
theorem arbitrary_period_contract (input : Input) (n : Nat) (positive : 0 < n) :
    let orbit := PeriodThree.construct input n positive
    orbit.table.dense.isZero = false ∧
      Nonempty (NamedEquivalent (orbit.orbit.read ⟨n, Nat.lt_succ_self n⟩).name
        (orbit.orbit.read ⟨0, Nat.zero_lt_succ n⟩).name) ∧
      (∀ position : Fin (n + 1),
        Nonempty (NamedEquivalent (orbit.orbit.read position).name (orbit.orbit.read position).conj.name)) ∧
      Nonempty (Strict orbit.hullLower orbit.hullUpper) ∧
      (∀ position : Fin (n + 1),
        Nonempty (Weak orbit.hullLower (orbit.orbit.read position)) ∧
        Nonempty (Weak (orbit.orbit.read position) orbit.hullUpper)) ∧
      (∀ i j : Fin n, i.val < j.val →
        ¬ Nonempty (NamedEquivalent (orbit.orbit.read i.castSucc).name
          (orbit.orbit.read j.castSucc).name)) ∧
      (∀ k : Nat, Nonempty (NamedEquivalent
        (iterateChannel input.polynomial k orbit.base).name
        (iterateChannel input.polynomial (k % n) orbit.base).name)) ∧
      (∀ m : Nat, NamedEquivalent (iterateChannel input.polynomial m orbit.base).name orbit.base.name →
        n ∣ m) := by
  intro orbit
  refine ⟨orbit.equations.tableNonzero, ⟨orbit.returns⟩, fun position => ⟨orbit.coordinateReal position⟩,
    ⟨orbit.hullOrder⟩, ?_, ?_, ?_, ?_⟩
  · intro position
    let bounds := orbit.hullBounds position
    exact ⟨⟨bounds.1⟩, ⟨bounds.2⟩⟩
  · intro i j hLt
    exact orbit.pairwiseDistinct i j hLt
  · intro k
    exact ⟨orbit.iterate_mod_period k⟩
  · intro m hRet
    exact orbit.period_dvd_of_returns m hRet

/-- Quantified pairwise separation accuracy positivity for ALL distinct orbit pairs `0 ≤ i < j < n`. -/
theorem pairwise_separation_accuracy_positive (input : Input) (n : Nat) (positive : 0 < n)
    (i j : Fin n) (hLt : i.val < j.val) (normBound : Rational) (nonneg : 0 ≤ normBound) :
    let sep := (PeriodThree.construct input n positive).pairwiseSeparation i j hLt
    0 < sep.gap ∧ 0 < sep.squaredAllowance ∧ 0 < sep.projectiveAccuracy normBound := by
  intro sep
  exact ⟨sep.gap_positive, sep.squaredAllowance_positive, sep.projectiveAccuracy_positive nonneg⟩

/-- Quantified per-step symbolic region membership for every `0 ≤ k < n`. -/
theorem coordinate_in_region_contract (input : Input) (n : Nat) (positive : 0 < n) (position : Fin n) :
    let orbit := PeriodThree.construct input n positive
    Nonempty (match orbit.itinerary position with
      | .a => Weak orbit.regions.a.left (orbit.orbit.read position.castSucc) ×
              Weak (orbit.orbit.read position.castSucc) orbit.regions.a.right
      | .b => Weak orbit.regions.b.left (orbit.orbit.read position.castSucc) ×
              Weak (orbit.orbit.read position.castSucc) orbit.regions.b.right) :=
  ⟨(PeriodThree.construct input n positive).coordinateInRegion position⟩

/-- Every quadratic periodic orbit lies inside `[-1, 1]` directly via `coordinateBoundsIn`,
even though `[-1, 1]` is not a self-map interval of `quadratic` (`quadratic(-1/6) = 25/24 > 1`). -/
theorem quadratic_orbit_in_unit_hull (n : Nat) (positive : 0 < n) (position : Fin (n + 1)) :
    let tight : Rat.Interval.Bounds := ⟨-1, 1, by decide⟩
    Nonempty (IntervalSampler.LowerWeak tight ((quadraticOrbit n positive).orbit.read position)) ∧
    Nonempty (IntervalSampler.UpperWeak tight ((quadraticOrbit n positive).orbit.read position)) := by
  let tight : Rat.Interval.Bounds := ⟨-1, 1, by decide⟩
  have ⟨h1, h2, h3⟩ := quadraticInput_channels
  let h := (quadraticOrbit n positive).coordinateBoundsIn tight
    (h1.symm ▸ exactLower tight (-1) (by decide)) (h1.symm ▸ exactUpper tight (-1) (by decide))
    (h2.symm ▸ exactLower tight 0 (by decide)) (h2.symm ▸ exactUpper tight 0 (by decide))
    (h3.symm ▸ exactLower tight 1 (by decide)) (h3.symm ▸ exactUpper tight 1 (by decide)) position
  exact ⟨⟨h.1⟩, ⟨h.2⟩⟩

/-- Quantified contract specialized to the quadratic three-cycle for every positive `n`. -/
example (n : Nat) (positive : 0 < n) :
    (quadraticOrbit n positive).table.dense.isZero = false ∧
      ∀ index : Nat, 1 ≤ index → (earlier : index < n) →
        ¬ Nonempty (NamedEquivalent ((quadraticOrbit n positive).orbit.read ⟨0, Nat.zero_lt_succ n⟩).name
          ((quadraticOrbit n positive).orbit.read ⟨index, Nat.lt_trans earlier (Nat.lt_succ_self n)⟩).name) :=
  ⟨(quadraticOrbit n positive).equations.tableNonzero, fun index pos earlier =>
    (quadraticOrbit n positive).exactPeriod index pos earlier⟩

/-- Quantified contract specialized to the boundary-touching cubic for every positive `n`. -/
example (n : Nat) (positive : 0 < n) :
    (cubicOrbit n positive).table.dense.isZero = false ∧
      ∀ index : Nat, 1 ≤ index → (earlier : index < n) →
        ¬ Nonempty (NamedEquivalent ((cubicOrbit n positive).orbit.read ⟨0, Nat.zero_lt_succ n⟩).name
          ((cubicOrbit n positive).orbit.read ⟨index, Nat.lt_trans earlier (Nat.lt_succ_self n)⟩).name) :=
  ⟨(cubicOrbit n positive).equations.tableNonzero, fun index pos earlier =>
    (cubicOrbit n positive).exactPeriod index pos earlier⟩

/-- Quantified contract specialized to the reflected cubic (reverse orientation) for every positive `n`. -/
example (n : Nat) (positive : 0 < n) :
    (reflectedCubicOrbit n positive).table.dense.isZero = false ∧
      ∀ index : Nat, 1 ≤ index → (earlier : index < n) →
        ¬ Nonempty (NamedEquivalent ((reflectedCubicOrbit n positive).orbit.read ⟨0, Nat.zero_lt_succ n⟩).name
          ((reflectedCubicOrbit n positive).orbit.read ⟨index, Nat.lt_trans earlier (Nat.lt_succ_self n)⟩).name) :=
  ⟨(reflectedCubicOrbit n positive).equations.tableNonzero, fun index pos earlier =>
    (reflectedCubicOrbit n positive).exactPeriod index pos earlier⟩

/-- Quantified contract specialized to the nonrational logistic three-cycle for every positive `n`. -/
example (n : Nat) (positive : 0 < n) :
    (logisticOrbit n positive).table.dense.isZero = false ∧
      ∀ index : Nat, 1 ≤ index → (earlier : index < n) →
        ¬ Nonempty (NamedEquivalent ((logisticOrbit n positive).orbit.read ⟨0, Nat.zero_lt_succ n⟩).name
          ((logisticOrbit n positive).orbit.read ⟨index, Nat.lt_trans earlier (Nat.lt_succ_self n)⟩).name) :=
  ⟨(logisticOrbit n positive).equations.tableNonzero, fun index pos earlier =>
    (logisticOrbit n positive).exactPeriod index pos earlier⟩

/-- The logistic input's starting channel is certified nonrational. -/
example :
    ¬ Nonempty (Purelib.Approximation.Gaussian.Provenance.Rational.Basic.RationalSidecar
      (logisticInput ()).first.channel) :=
  logisticInput_first_nonrational

/-- Quantified persistent CCL cursor contract for arbitrary positive period and request schedule. -/
theorem persistent_request_laws (input : Input) (n : Nat) (positive : 0 < n)
    (eps1 eps2 : Rational) (pos1 : 0 < eps1) (pos2 : 0 < eps2) (bits1 bits2 : Nat) :
    let orbit := PeriodThree.construct input n positive
    let s0 := OrbitCursor.initial orbit
    let s1 := s0.request eps1 pos1 bits1
    let s2 := s1.request eps2 pos2 bits2
    let s3 := s2.requestBase eps2 pos2 bits1
    s1.baseWord.IsPrefix s2.baseWord ∧
      s2.baseWord.length = s1.baseWord.length + bits2 ∧
      (∀ p : Fin (n + 1), (s1.coordinateWord p).IsPrefix (s2.coordinateWord p)) ∧
      (∀ p : Fin (n + 1), s3.coordinateCursor p = s2.coordinateCursor p) :=
  ⟨OrbitCursor.request_base_extends _ eps2 pos2 bits2,
    OrbitCursor.request_base_length _ eps2 pos2 bits2,
    fun p => OrbitCursor.request_coordinate_extends _ p eps2 pos2 bits2,
    fun p => OrbitCursor.requestBase_preserves_coordinates _ p eps2 pos2 bits1⟩

/-- Quantified separation accuracy positivity: absolute gap, squared allowance and projective
tolerance stay distinct and positive. -/
theorem separation_accuracy_positive (input : Input) (n : Nat) (positive : 0 < n)
    (index : Nat) (indexPos : 1 ≤ index) (earlier : index < n) (normBound : Rational) (nonneg : 0 ≤ normBound) :
    let sep := (PeriodThree.construct input n positive).separation index indexPos earlier
    0 < sep.gap ∧ 0 < sep.squaredAllowance ∧ 0 < sep.projectiveAccuracy normBound := by
  intro sep
  exact ⟨sep.gap_positive, sep.squaredAllowance_positive, sep.projectiveAccuracy_positive nonneg⟩

/-- Larger odd (`n = 5`) and composite (`n = 6`) itineraries start in `A`, visit `B` at every
later position, and close cleanly. -/
example :
    (quadraticOrbit 5 (by decide)).itinerary ⟨0, by decide⟩ = .a ∧
    (quadraticOrbit 5 (by decide)).itinerary ⟨4, by decide⟩ = .b ∧
    (quadraticOrbit 6 (by decide)).itinerary ⟨0, by decide⟩ = .a ∧
    (quadraticOrbit 6 (by decide)).itinerary ⟨5, by decide⟩ = .b ∧
    (quadraticOrbit 1 (by decide)).itinerary ⟨0, by decide⟩ = .b :=
  ⟨Itinerary.word_first 4, Itinerary.word_later (extra := 4) ⟨4, by decide⟩ (by decide),
    Itinerary.word_first 5, Itinerary.word_later (extra := 5) ⟨5, by decide⟩ (by decide), rfl⟩

/-- Pullback construction is also directly available at `n = 3` (`extra = 1`), authenticating
`A B B` via a return bracket. -/
example (input : Input) :
    let orbit := constructPullbackWord input 1
    orbit.table.dense.isZero = false ∧
      (∀ index : Nat, 1 ≤ index → (earlier : index < 3) →
        ¬ Nonempty (NamedEquivalent (orbit.orbit.read ⟨0, by decide⟩).name
          (orbit.orbit.read ⟨index, Nat.lt_trans earlier (by decide)⟩).name)) :=
  ⟨(constructPullbackWord input 1).equations.tableNonzero,
    fun index pos earlier => (constructPullbackWord input 1).exactPeriod index pos earlier⟩

end TestPurelib.Dynamics.Interval.PeriodThreeLaws
