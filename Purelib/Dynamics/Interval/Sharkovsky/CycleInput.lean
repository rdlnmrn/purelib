module

public import Purelib.Dynamics.Interval.Markov
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Difference
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Data.Nat.Division
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.RationalAffine
import Purelib.Polynomial.Dense.Rational.Map.Gaussian.Degree
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign

/-!
# Arbitrary minimal `m`-cycle inputs, sorted Markov partitions, and minimal orbits

Generalizes the three-cycle `Input` to any admitted minimal `m`-cycle (`m ≥ 1`)
of a rational polynomial `P`:
1. `MinimalOrbit polynomial period`: canonical exact-period orbit returned by
   Sharkovsky's theorem (with `iterate_mod_period`, `period_dvd_of_returns`,
   and full `pairwiseSeparation`).
2. `CycleInput m`: minimal input hypotheses (`firstReal`, cycle steps, and
   `distinctFromFirst`), deriving all-point realness, pairwise distinctness,
   `2 ≤ natDegree P` for `m ≥ 3`, and square-iterate halving `CycleInput (2*m') → CycleInput m'`.
3. `SortedCycle input`: sorts the `m` cycle channels via `Sidecar.compareOrder`
   into an `OrderedPartition (m - 1)`, a cyclic permutation `perm : Fin m → Fin m`,
   and the canonical `MarkovGraph.ofVertexImages`, plus:
   - `realizeFixedPoint` (valid for all `m ≥ 2`, including degree-1 polynomials),
   - `shiftExclusionOfDistinctWord` (ruling out any shift `1 ≤ s < min(n, m)`
     whenever `word j ≠ word ((j + s) % n)`).
-/

public section
namespace Purelib.Dynamics.Interval.Sharkovsky

open Purelib.Data
open Purelib.Data.Function (iterateMap)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign (outputReal)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Dynamics.Interval
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.Dynamics.Interval.Itinerary
open Purelib.Dynamics.Interval.Markov

/-- Splitting `iterateChannel` over a sum of step counts. -/
theorem iterateChannel_add (polynomial : CoefficientPolynomial) :
    (first last : Nat) → (item : CoherentNamed) →
    iterateChannel polynomial (first + last) item =
      iterateChannel polynomial last (iterateChannel polynomial first item)
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | first + 1, last, item => by
    rw [Nat.succ_add]
    exact iterateChannel_add polynomial first last (output polynomial item)

/-- `iterateChannel (iterate P k) n x` is operationally equivalent to `iterateChannel P (n * k) x`. -/
def iterateChannel_iterate_eq (polynomial : CoefficientPolynomial) (k : Nat) :
    (n : Nat) → (x : CoherentNamed) →
    NamedEquivalent (iterateChannel (iterate polynomial k) n x).name
      (iterateChannel polynomial (n * k) x).name
  | 0, x => by
    have h0 : 0 * k = 0 := Nat.zero_mul k
    rw [h0]
    exact NamedEquivalent.refl x.name
  | n + 1, x => by
    have hMul : (n + 1) * k = n * k + k := Nat.succ_mul n k
    have hL : iterateChannel (iterate polynomial k) (n + 1) x =
        output (iterate polynomial k) (iterateChannel (iterate polynomial k) n x) :=
      iterateChannel_add (iterate polynomial k) n 1 x
    have hR : iterateChannel polynomial ((n + 1) * k) x =
        iterateChannel polynomial k (iterateChannel polynomial (n * k) x) :=
      hMul ▸ iterateChannel_add polynomial (n * k) k x
    rw [hL, hR]
    exact (coherent_agrees polynomial (iterateChannel (iterate polynomial k) n x) k).trans
      (Itinerary.iterate_congr polynomial k (iterateChannel_iterate_eq polynomial k n x))

set_option genInjectivity false in
/-- Canonical certified exact-period orbit of a rational polynomial `P`. -/
structure MinimalOrbit (polynomial : CoefficientPolynomial) (period : Nat) : Type 2 where
  /-- Positivity of the period. -/
  positive : 0 < period
  /-- Base periodic channel `x_0`. -/
  base : CoherentNamed
  /-- Retained algebraic sidecar for `x_0`. -/
  baseOwner : Sidecar base
  /-- Operational realness of `x_0`. -/
  baseReal : NamedEquivalent base.name base.conj.name
  /-- Exact return identity `P^[period](x_0) ≃ x_0`. -/
  returns : NamedEquivalent (iterateChannel polynomial period base).name base.name
  /-- Minimal period certificate: `x_0 ≠ P^[k](x_0)` for every `0 < k < period`. -/
  distinctFromBase : (k : Nat) → 0 < k → k < period →
    ¬ Nonempty (NamedEquivalent base.name (iterateChannel polynomial k base).name)

constructive_injectivity MinimalOrbit

namespace MinimalOrbit

private def iterate_mul_returns {polynomial : CoefficientPolynomial} {n : Nat}
    {base : CoherentNamed} (returns : NamedEquivalent (iterateChannel polynomial n base).name base.name) :
    (q : Nat) → NamedEquivalent (iterateChannel polynomial (q * n) base).name base.name
  | 0 => by
    have h0 : 0 * n = 0 := Nat.zero_mul n
    rw [h0]
    exact NamedEquivalent.refl base.name
  | q + 1 => by
    have hMul : (q + 1) * n = n + q * n := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hMul, iterateChannel_add]
    exact (Itinerary.iterate_congr polynomial (q * n) returns).trans (iterate_mul_returns returns q)

/-- All-time periodicity modulo `period`: `P^[k](x_0) ≃ P^[k % period](x_0)`. -/
def iterate_mod_period {polynomial : CoefficientPolynomial} {period : Nat}
    (orb : MinimalOrbit polynomial period) (k : Nat) :
    NamedEquivalent (iterateChannel polynomial k orb.base).name
      (iterateChannel polynomial (k % period) orb.base).name := by
  have hDiv : (k / period) * period + k % period = k := by
    rw [Nat.add_comm, Nat.mul_comm]
    exact Data.Nat.Division.mod_add_div k period
  have hEq : iterateChannel polynomial k orb.base =
      iterateChannel polynomial (k % period) (iterateChannel polynomial ((k / period) * period) orb.base) :=
    calc iterateChannel polynomial k orb.base
        = iterateChannel polynomial ((k / period) * period + k % period) orb.base :=
            congrArg (fun c => iterateChannel polynomial c orb.base) hDiv.symm
      _ = iterateChannel polynomial (k % period) (iterateChannel polynomial ((k / period) * period) orb.base) :=
            iterateChannel_add polynomial ((k / period) * period) (k % period) orb.base
  exact hEq.symm ▸ Itinerary.iterate_congr polynomial (k % period) (iterate_mul_returns orb.returns (k / period))

/-- Minimal-period divisibility: any return `P^[k](x_0) ≃ x_0` satisfies `period ∣ k`. -/
theorem period_dvd_of_returns {polynomial : CoefficientPolynomial} {period : Nat}
    (orb : MinimalOrbit polynomial period) {k : Nat}
    (ret : NamedEquivalent (iterateChannel polynomial k orb.base).name orb.base.name) :
    period ∣ k := by
  cases hRem : k % period with
  | zero =>
    refine ⟨k / period, ?_⟩
    have hEq := Data.Nat.Division.mod_add_div k period
    rw [hRem, Nat.zero_add] at hEq
    exact hEq.symm
  | succ r =>
    have hLt : r + 1 < period := hRem ▸ Nat.mod_lt k orb.positive
    have hRetR : NamedEquivalent (iterateChannel polynomial (r + 1) orb.base).name orb.base.name :=
      (hRem ▸ orb.iterate_mod_period k).symm.trans ret
    exact False.elim (orb.distinctFromBase (r + 1) (Nat.zero_lt_succ r) hLt ⟨hRetR.symm⟩)

/-- Full pairwise quantitative separation between any two distinct orbit iterates `0 ≤ i < j < period`. -/
def pairwiseSeparation {polynomial : CoefficientPolynomial} {period : Nat}
    (orb : MinimalOrbit polynomial period) {i j : Nat}
    (_hi : i < period) (hj : j < period) (hlt : i < j) :
    OrbitSeparation (iterateChannel polynomial i orb.base) (iterateChannel polynomial j orb.base) := by
  have distinct : ¬ Nonempty (NamedEquivalent (iterateChannel polynomial i orb.base).name
      (iterateChannel polynomial j orb.base).name) := by
    intro ⟨hEq⟩
    have hAddJ : j + (period - j) = period := by omega0
    have hAddI : i + (period - j) < period := by omega0
    have hAddIPos : 0 < i + (period - j) := by omega0
    have hLift := Itinerary.iterate_congr polynomial (period - j) hEq
    rw [← iterateChannel_add, ← iterateChannel_add, hAddJ] at hLift
    exact orb.distinctFromBase (i + (period - j)) hAddIPos hAddI ⟨(hLift.trans orb.returns).symm⟩
  exact separationOfDistinct
    (iterateSidecar polynomial i orb.baseOwner) (iterateSidecar polynomial j orb.baseOwner)
    (iterateReal polynomial i orb.baseReal) (iterateReal polynomial j orb.baseReal) distinct

/-- Convert any `MarkovOrbit` into a `MinimalOrbit`. -/
def ofMarkovOrbit {polynomial : CoefficientPolynomial} {k n : Nat} {pos : 0 < n}
    {partition : OrderedPartition k} {graph : MarkovGraph polynomial partition}
    {cyc : AdmissibleCycle graph n pos} {request rootRequest : Option Rational}
    (orb : MarkovOrbit cyc request rootRequest) : MinimalOrbit polynomial n where
  positive := pos
  base := orb.base
  baseOwner := orb.admission.owner
  baseReal := orb.baseReal
  returns := orb.iterateReturns
  distinctFromBase k kPos kLt := (orb.earlierSeparation k kPos kLt).distinct

/-- Convert any three-cycle `PeriodicOrbit` into a `MinimalOrbit`. -/
def ofPeriodicOrbit {input : Input} {n : Nat} {pos : 0 < n}
    {request rootRequest : Option Rational}
    (orb : PeriodicOrbit input n pos request rootRequest) : MinimalOrbit input.polynomial n where
  positive := pos
  base := orb.base
  baseOwner := orb.admission.owner
  baseReal := orb.baseReal
  returns := by
    have hRead := orb.orbit.read_eq_iterate ⟨n, Nat.lt_succ_self n⟩
    have h0 := orb.orbit.read_eq_iterate ⟨0, Nat.zero_lt_succ n⟩
    have hRet := orb.returns
    rw [hRead, h0] at hRet
    exact hRet
  distinctFromBase k kPos kLt := (orb.certificates.earlierSeparation k kPos kLt).distinct

end MinimalOrbit

set_option genInjectivity false in
/-- Minimal validated input for Sharkovsky's theorem: a rational polynomial `P` together
with `m ≥ 1` admitted real algebraic channels forming a minimal `m`-cycle. -/
structure CycleInput (m : Nat) : Type 2 where
  /-- Positivity of the cycle period `m`. -/
  pos : 0 < m
  /-- The underlying rational coefficient polynomial `P`. -/
  polynomial : CoefficientPolynomial
  /-- The `m` cycle channels `x_0, ..., x_{m-1}`. -/
  points : Fin m → CoherentNamed
  /-- Retained algebraic sidecar for every cycle channel. -/
  owners : (i : Fin m) → Sidecar (points i)
  /-- Operational realness of the first cycle channel `x_0`. -/
  firstReal : NamedEquivalent (points ⟨0, pos⟩).name (points ⟨0, pos⟩).conj.name
  /-- Cycle transition `P(x_i) ≃ x_{(i + 1) % m}`. -/
  step : (i : Fin m) →
    NamedEquivalent (output polynomial (points i)).name (points (nextCyclic pos i)).name
  /-- Exact-period distinctness: `x_0 ≠ x_i` for every `0 < i < m`. -/
  distinctFromFirst : (i : Fin m) → 0 < i.val →
    ¬ Nonempty (NamedEquivalent (points ⟨0, pos⟩).name (points i).name)

constructive_injectivity CycleInput

namespace CycleInput

/-- Operational realness of the `k`-th cycle point, derived inductively from `firstReal` and `step`. -/
private def pointRealAux {m : Nat} (input : CycleInput m) :
    (k : Nat) → (hk : k < m) →
    NamedEquivalent (input.points ⟨k, hk⟩).name (input.points ⟨k, hk⟩).conj.name
  | 0, _ => input.firstReal
  | k + 1, hk => by
    have hk' : k < m := by omega0
    have hPrev := pointRealAux input k hk'
    have hNext : nextCyclic input.pos ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
      apply Fin.ext
      unfold nextCyclic
      rw [dite_eq_left hk]
    have hStep : NamedEquivalent (output input.polynomial (input.points ⟨k, hk'⟩)).name
        (input.points ⟨k + 1, hk⟩).name := hNext ▸ input.step ⟨k, hk'⟩
    have hOutReal := outputReal (Ascending.ofAscending input.polynomial) (input.points ⟨k, hk'⟩) hPrev
    exact hStep.symm.trans (hOutReal.trans (CoherentNamed.conj_respects hStep))

/-- Operational realness of every cycle channel `points i`. -/
def pointReal {m : Nat} (input : CycleInput m) (i : Fin m) :
    NamedEquivalent (input.points i).name (input.points i).conj.name :=
  pointRealAux input i.val i.isLt

/-- Iterated cycle transport: `P^[k](x_i) ≃ x_{(i + k) % m}`. -/
def iterate_eq {m : Nat} (input : CycleInput m) :
    (k : Nat) → (i : Fin m) →
    NamedEquivalent (iterateChannel input.polynomial k (input.points i)).name
      (input.points (shiftCyclic input.pos i k)).name
  | 0, i => by
    rw [shiftCyclic_zero]
    exact NamedEquivalent.refl (input.points i).name
  | k + 1, i => by
    have hShift : shiftCyclic input.pos (nextCyclic input.pos i) k =
        shiftCyclic input.pos i (k + 1) := by
      apply Fin.ext
      unfold shiftCyclic nextCyclic
      split
      · rename_i hLt
        change (i.val + 1 + k) % m = (i.val + (k + 1)) % m
        have hEq : i.val + 1 + k = i.val + (k + 1) := by omega0
        rw [hEq]
      · rename_i hNotLt
        have hIm : i.val + 1 = m := by omega0
        change (0 + k) % m = (i.val + (k + 1)) % m
        have hEq : i.val + (k + 1) = m + k := by omega0
        rw [Nat.zero_add, hEq, Nat.add_mod_left]
    have h1 := Itinerary.iterate_congr input.polynomial k (input.step i)
    have h2 := iterate_eq input k (nextCyclic input.pos i)
    exact h1.trans (hShift ▸ h2)

/-- Pairwise distinctness of all `m` cycle channels. -/
theorem pairwiseDistinct {m : Nat} (input : CycleInput m) {i j : Fin m} (hne : i ≠ j) :
    ¬ Nonempty (NamedEquivalent (input.points i).name (input.points j).name) := by
  intro ⟨hEq⟩
  let d := m - i.val
  have hL : shiftCyclic input.pos i d = ⟨0, input.pos⟩ := by
    apply Fin.ext
    change (i.val + (m - i.val)) % m = 0
    have hSum : i.val + (m - i.val) = m := by omega0
    rw [hSum, Nat.mod_self]
  have hRPos : 0 < (shiftCyclic input.pos j d).val := by
    change 0 < (j.val + (m - i.val)) % m
    have hNeVal : i.val ≠ j.val := fun h => hne (Fin.ext h)
    by_cases hLt : i.val < j.val
    · have hEq : j.val + (m - i.val) = m + (j.val - i.val) := by omega0
      rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega0)]
      omega0
    · have hSumLt : j.val + (m - i.val) < m := by omega0
      rw [Nat.mod_eq_of_lt hSumLt]
      omega0
  have hLift := Itinerary.iterate_congr input.polynomial d hEq
  have hItI := input.iterate_eq d i
  rw [hL] at hItI
  exact input.distinctFromFirst (shiftCyclic input.pos j d) hRPos ⟨hItI.symm.trans (hLift.trans (input.iterate_eq d j))⟩

/-- Convert a `CycleInput m` into its `MinimalOrbit`. -/
def toMinimalOrbit {m : Nat} (input : CycleInput m) : MinimalOrbit input.polynomial m where
  positive := input.pos
  base := input.points ⟨0, input.pos⟩
  baseOwner := input.owners ⟨0, input.pos⟩
  baseReal := input.firstReal
  returns := by
    have h := input.iterate_eq m ⟨0, input.pos⟩
    have hS : shiftCyclic input.pos ⟨0, input.pos⟩ m = ⟨0, input.pos⟩ := by
      apply Fin.ext
      change (0 + m) % m = 0
      rw [Nat.zero_add, Nat.mod_self]
    rw [hS] at h
    exact h
  distinctFromBase k kPos kLt := by
    intro ⟨hEq⟩
    have hIt := input.iterate_eq k ⟨0, input.pos⟩
    have hS : shiftCyclic input.pos ⟨0, input.pos⟩ k = ⟨k, kLt⟩ := by
      apply Fin.ext
      change (0 + k) % m = k
      rw [Nat.zero_add, Nat.mod_eq_of_lt kLt]
    rw [hS] at hIt
    exact input.distinctFromFirst ⟨k, kLt⟩ kPos ⟨hEq.trans hIt⟩

/-- Build a `CycleInput m` from any `MinimalOrbit polynomial m`. -/
def ofMinimalOrbit {polynomial : CoefficientPolynomial} {m : Nat}
    (orb : MinimalOrbit polynomial m) : CycleInput m where
  pos := orb.positive
  polynomial := polynomial
  points i := iterateChannel polynomial i.val orb.base
  owners i := iterateSidecar polynomial i.val orb.baseOwner
  firstReal := orb.baseReal
  step i := by
    unfold nextCyclic
    split
    · rename_i hLt
      have hStep : output polynomial (iterateChannel polynomial i.val orb.base) =
          iterateChannel polynomial (i.val + 1) orb.base :=
        (iterateChannel_add polynomial i.val 1 orb.base).symm
      rw [hStep]
      exact NamedEquivalent.refl _
    · rename_i hNotLt
      have hEq : i.val + 1 = m := by omega0
      have hStep : output polynomial (iterateChannel polynomial i.val orb.base) =
          iterateChannel polynomial m orb.base :=
        (iterateChannel_add polynomial i.val 1 orb.base).symm.trans
          (congrArg (fun c => iterateChannel polynomial c orb.base) hEq)
      rw [hStep]
      exact orb.returns
  distinctFromFirst i iPos := orb.distinctFromBase i.val iPos i.isLt

/-- `CycleInput.ofMinimalOrbit` preserves the original polynomial. -/
theorem ofMinimalOrbit_polynomial {polynomial : CoefficientPolynomial} {m : Nat}
    (orb : MinimalOrbit polynomial m) : (ofMinimalOrbit orb).polynomial = polynomial := by
  unfold ofMinimalOrbit; rfl

/-- Construct a minimal `m`-cycle input from a single admitted real channel `first` with
`P^[m](first) ≃ first` and `first ≠ P^[k](first)` for all `0 < k < m` (mirroring `Input.ofStart`). -/
def ofStart (polynomial : CoefficientPolynomial) (m : Nat) (pos : 0 < m)
    (first : CoherentNamed) (firstOwner : Sidecar first)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (returns : NamedEquivalent (iterateChannel polynomial m first).name first.name)
    (distinctFromFirst : (k : Nat) → 0 < k → k < m →
      ¬ Nonempty (NamedEquivalent first.name (iterateChannel polynomial k first).name)) :
    CycleInput m :=
  ofMinimalOrbit ⟨pos, first, firstOwner, firstReal, returns, distinctFromFirst⟩

/-- `CycleInput.ofStart` preserves the original polynomial. -/
theorem ofStart_polynomial (polynomial : CoefficientPolynomial) (m : Nat) (pos : 0 < m)
    (first : CoherentNamed) (firstOwner : Sidecar first)
    (firstReal : NamedEquivalent first.name first.conj.name)
    (returns : NamedEquivalent (iterateChannel polynomial m first).name first.name)
    (distinctFromFirst : (k : Nat) → 0 < k → k < m →
      ¬ Nonempty (NamedEquivalent first.name (iterateChannel polynomial k first).name)) :
    (ofStart polynomial m pos first firstOwner firstReal returns distinctFromFirst).polynomial =
      polynomial := by
  unfold ofStart
  exact ofMinimalOrbit_polynomial _

/-- Convert a validated three-cycle `Input` into a `CycleInput 3`. -/
def ofThreeCycle (input : Input) : CycleInput 3 where
  pos := by decide
  polynomial := input.polynomial
  points i := Sidecar.threeChannels input.first.channel input.second.channel input.third.channel i
  owners i := input.ownerAt i
  firstReal := input.firstReal
  step i := by
    match i with
    | ⟨0, _⟩ => exact input.steps.firstToSecond
    | ⟨1, _⟩ => exact input.steps.secondToThird
    | ⟨2, _⟩ => exact input.steps.thirdToFirst
  distinctFromFirst i iPos := by
    match i with
    | ⟨0, _⟩ => exact False.elim (Nat.lt_irrefl 0 iPos)
    | ⟨1, _⟩ => exact input.firstSecondDistinct
    | ⟨2, _⟩ => exact input.firstThirdDistinct

/-- Extract the induced `m'`-cycle of `P^[2]` from an even `(2 * m')`-cycle of `P`
via the even-indexed points `y_j = x_{2*j}`. -/
def halfOfSquare {m' : Nat} (hm' : 0 < m') (input : CycleInput (2 * m')) : CycleInput m' where
  pos := hm'
  polynomial := iterate input.polynomial 2
  points j := input.points ⟨2 * j.val, by omega0⟩
  owners j := input.owners ⟨2 * j.val, by omega0⟩
  firstReal := by
    have h0 : (⟨2 * 0, by omega0⟩ : Fin (2 * m')) = ⟨0, input.pos⟩ := Fin.ext rfl
    exact h0 ▸ input.firstReal
  step j := by
    have hSq : NamedEquivalent (output (iterate input.polynomial 2) (input.points ⟨2 * j.val, by omega0⟩)).name
        (iterateChannel input.polynomial 2 (input.points ⟨2 * j.val, by omega0⟩)).name :=
      coherent_agrees input.polynomial (input.points ⟨2 * j.val, by omega0⟩) 2
    have hIt := input.iterate_eq 2 ⟨2 * j.val, by omega0⟩
    have hIdx : shiftCyclic input.pos ⟨2 * j.val, by omega0⟩ 2 =
        ⟨2 * (nextCyclic hm' j).val, by omega0⟩ := by
      apply Fin.ext
      unfold shiftCyclic nextCyclic
      split
      · rename_i hLt
        change (2 * j.val + 2) % (2 * m') = 2 * (j.val + 1)
        have hEq : 2 * j.val + 2 = 2 * (j.val + 1) := by omega0
        rw [hEq, Nat.mod_eq_of_lt (by omega0)]
      · rename_i hNotLt
        have hEq : 2 * j.val + 2 = 2 * m' := by omega0
        change (2 * j.val + 2) % (2 * m') = 2 * 0
        rw [hEq, Nat.mod_self]
    rw [hIdx] at hIt
    exact hSq.trans hIt
  distinctFromFirst j jPos := by
    have h0 : (⟨2 * 0, by omega0⟩ : Fin (2 * m')) = ⟨0, input.pos⟩ := Fin.ext rfl
    change ¬ Nonempty (NamedEquivalent (input.points ⟨2 * 0, by omega0⟩).name
      (input.points ⟨2 * j.val, by omega0⟩).name)
    rw [h0]
    exact input.distinctFromFirst ⟨2 * j.val, by omega0⟩ (by change 0 < 2 * j.val; omega0)

/-- `CycleInput.halfOfSquare` uses the squared polynomial `iterate input.polynomial 2`. -/
theorem halfOfSquare_polynomial {m' : Nat} (hm' : 0 < m') (input : CycleInput (2 * m')) :
    (input.halfOfSquare hm').polynomial = iterate input.polynomial 2 := by
  unfold halfOfSquare; rfl

/-- `CycleInput.ofThreeCycle` preserves the original polynomial. -/
theorem ofThreeCycle_polynomial (input : Input) :
    (ofThreeCycle input).polynomial = input.polynomial := by
  unfold ofThreeCycle; rfl

end CycleInput

/-! ### Insertion sort of distinct real algebraic channels -/

set_option genInjectivity false in
/-- Strictly sorted list of cycle indices, carrying type-level `Strict` order witnesses. -/
private structure SortedList {m : Nat} (input : CycleInput m) where
  list : List (Fin m)
  strict : (k : Nat) → (hk : k + 1 < list.length) →
    Strict (input.points (list.get ⟨k, by omega0⟩)) (input.points (list.get ⟨k + 1, hk⟩))

/-- Locate the unique index of `target` in a list. -/
private def findIndex {m : Nat} (target : Fin m) :
    (ys : List (Fin m)) → target ∈ ys → { r : Fin ys.length // ys.get r = target }
  | [], h => nomatch h
  | y :: ys, h =>
    if hEq : y = target then
      ⟨⟨0, Nat.zero_lt_succ ys.length⟩, hEq⟩
    else
      have hTail : target ∈ ys := by
        cases h with
        | head => exact False.elim (hEq rfl)
        | tail _ ht => exact ht
      let ⟨r, hr⟩ := findIndex target ys hTail
      ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, hr⟩

/-- Insert an index `a` into a strictly sorted list `xs` of distinct real channels
by structural recursion on the list spine. -/
private def insertSorted {m : Nat} (input : CycleInput m) (a : Fin m) :
    (l : List (Fin m)) →
    ((k : Nat) → (hk : k + 1 < l.length) →
      Strict (input.points (l.get ⟨k, by omega0⟩)) (input.points (l.get ⟨k + 1, hk⟩))) →
    (∀ x ∈ l, a ≠ x) →
    { ys : SortedList input // ys.list.length = l.length + 1 ∧
      ∀ z, z ∈ ys.list ↔ z = a ∨ z ∈ l }
  | [], _, _ => by
    refine ⟨⟨[a], fun _ hk => by simp only [List.length_cons, List.length_nil] at hk; omega0⟩, rfl, fun z => ?_⟩
    constructor
    · intro h
      cases h with
      | head => exact Or.inl rfl
      | tail _ ht => nomatch ht
    · intro h
      rcases h with rfl | ht
      · exact List.Mem.head []
      · nomatch ht
  | x :: tl, hSorted, hNe => by
    match (Sidecar.compareOrder (input.owners a) (input.owners x)
        (input.pointReal a) (input.pointReal x)).order with
    | .inl eq => exact False.elim (input.pairwiseDistinct (hNe x (List.Mem.head tl)) ⟨eq⟩)
    | .inr (.inl aLtX) =>
      refine ⟨⟨a :: x :: tl, fun k hk => ?_⟩, rfl, fun z => ?_⟩
      · cases k with
        | zero => exact aLtX
        | succ k' =>
          have hk' : k' + 1 < (x :: tl).length := by
            simp only [List.length_cons] at hk ⊢; omega0
          exact hSorted k' hk'
      · constructor
        · intro h
          cases h with
          | head => exact Or.inl rfl
          | tail _ ht => exact Or.inr ht
        · intro h
          rcases h with rfl | ht
          · exact List.Mem.head _
          · exact List.Mem.tail a ht
    | .inr (.inr xLtA) =>
      let ⟨rest, hLen, hMem⟩ := insertSorted input a tl
        (fun k hk => hSorted (k + 1) (by simp only [List.length_cons] at hk ⊢; omega0))
        (fun y hy => hNe y (List.Mem.tail x hy))
      refine ⟨⟨x :: rest.list, fun k hk => ?_⟩,
        by change rest.list.length + 1 = tl.length + 1 + 1; exact congrArg Nat.succ hLen, fun z => ?_⟩
      · cases k with
        | zero =>
          revert hk
          match rest with
          | ⟨[], _⟩ =>
            intro hk
            exfalso
            change 0 = tl.length + 1 at hLen
            omega0
          | ⟨hd :: tlR, _⟩ =>
            intro _
            have hHeadMem : hd ∈ hd :: tlR := List.Mem.head tlR
            if hEqA : hd = a then
              exact hEqA.symm ▸ xLtA
            else
              have hInTl : hd ∈ tl :=
                match (hMem hd).mp hHeadMem with
                | Or.inl h => False.elim (hEqA h)
                | Or.inr h => h
              let ⟨idx, hIdxEq⟩ := findIndex hd tl hInTl
              have hXltAll : ∀ (k : Nat) (hk : k < tl.length),
                  Strict (input.points x) (input.points (tl.get ⟨k, hk⟩)) := by
                intro k
                induction k with
                | zero =>
                  intro hk
                  exact hSorted 0 (by simp only [List.length_cons]; omega0)
                | succ k' ih =>
                  intro hk'
                  exact (ih (by omega0)).trans
                    (hSorted (k' + 1) (by simp only [List.length_cons]; omega0))
              exact hIdxEq ▸ hXltAll idx.val idx.isLt
        | succ k' =>
          exact rest.strict k' (by simp only [List.length_cons] at hk ⊢; omega0)
      · constructor
        · intro h
          cases h with
          | head => exact Or.inr (List.Mem.head tl)
          | tail _ ht =>
            rcases (hMem z).mp ht with rfl | hInTl
            · exact Or.inl rfl
            · exact Or.inr (List.Mem.tail x hInTl)
        · intro h
          rcases h with rfl | hIn
          · exact List.Mem.tail x ((hMem z).mpr (Or.inl rfl))
          · cases hIn with
            | head => exact List.Mem.head rest.list
            | tail _ hInTl => exact List.Mem.tail x ((hMem z).mpr (Or.inr hInTl))

/-- Sort the first `count` indices `0, ..., count - 1` of `Fin m` in strictly increasing real order. -/
private def sortPrefix {m : Nat} (input : CycleInput m) :
    (count : Nat) → (hLe : count ≤ m) →
    { ys : SortedList input // ys.list.length = count ∧ ∀ z : Fin m, z ∈ ys.list ↔ z.val < count }
  | 0, _ =>
    ⟨⟨[], fun _ hk => by simp only [List.length_nil] at hk; omega0⟩, rfl,
      fun _ => Iff.intro (fun h => nomatch h) (fun h => False.elim (Nat.not_lt_zero _ h))⟩
  | count + 1, hLe => by
    let ⟨xs, hLen, hMem⟩ := sortPrefix input count (by omega0)
    let a : Fin m := ⟨count, by omega0⟩
    have hNe : ∀ x ∈ xs.list, a ≠ x := fun x hx hEq => by
      have hLt := (hMem x).mp hx
      have hVal : count = x.val := congrArg (fun u : Fin m => u.val) hEq
      omega0
    let ⟨ys, hYLen, hYMem⟩ := insertSorted input a xs.list xs.strict hNe
    refine ⟨ys, by omega0, fun z => ?_⟩
    constructor
    · intro hz
      rcases (hYMem z).mp hz with rfl | hIn
      · exact Nat.lt_succ_self count
      · exact Nat.lt_succ_of_lt ((hMem z).mp hIn)
    · intro hz
      by_cases hEq : z.val = count
      · exact (hYMem z).mpr (Or.inl (Fin.ext hEq))
      · exact (hYMem z).mpr (Or.inr ((hMem z).mpr (by omega0)))

/-- Strict real order implies injectivity of `ys.get` on a `SortedList`. -/
private theorem strictlySorted_injective {m : Nat} (input : CycleInput m)
    (ys : SortedList input) :
    ∀ {r1 r2 : Fin ys.list.length}, ys.list.get r1 = ys.list.get r2 → r1 = r2 := by
  have hStep : ∀ (i d : Nat) (hi : i + d + 1 < ys.list.length),
      Strict (input.points (ys.list.get ⟨i, by omega0⟩))
        (input.points (ys.list.get ⟨i + d + 1, hi⟩)) := by
    intro i d
    induction d with
    | zero => intro hi; exact ys.strict i hi
    | succ d' ih =>
      intro hi
      exact (ih (by omega0)).trans (ys.strict (i + d' + 1) hi)
  intro r1 r2 hEq
  by_cases hLt : r1.val < r2.val
  · let d := r2.val - r1.val - 1
    have hD : r1.val + d + 1 = r2.val := by omega0
    have hS := hStep r1.val d (hD ▸ r2.isLt)
    have hR1 : (⟨r1.val, by omega0⟩ : Fin ys.list.length) = r1 := Fin.ext rfl
    have hR2 : (⟨r1.val + d + 1, hD ▸ r2.isLt⟩ : Fin ys.list.length) = r2 := Fin.ext hD
    rw [hR1, hR2, hEq] at hS
    exact False.elim (hS.false_of_self)
  · by_cases hGt : r2.val < r1.val
    · let d := r1.val - r2.val - 1
      have hD : r2.val + d + 1 = r1.val := by omega0
      have hS := hStep r2.val d (hD ▸ r1.isLt)
      have hR2 : (⟨r2.val, by omega0⟩ : Fin ys.list.length) = r2 := Fin.ext rfl
      have hR1 : (⟨r2.val + d + 1, hD ▸ r1.isLt⟩ : Fin ys.list.length) = r1 := Fin.ext hD
      rw [hR2, hR1, hEq] at hS
      exact False.elim (hS.false_of_self)
    · exact Fin.ext (by omega0)

set_option genInjectivity false in
/-- Bijection, vertex-correspondence, cyclic-order and Markov-adjacency laws for a sorted cycle. -/
structure SortedCycleLaws {m : Nat} (hm : 2 ≤ m) (input : CycleInput m)
    (partition : OrderedPartition (m - 1)) (sorted rankOf : Fin m → Fin m)
    (perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1))
    (graph : MarkovGraph input.polynomial partition) : Prop where
  /-- Left inverse identity `rankOf (sorted r) = r`. -/
  rankOf_sorted : (r : Fin m) → rankOf (sorted r) = r
  /-- Right inverse identity `sorted (rankOf i) = i`. -/
  sorted_rankOf : (i : Fin m) → sorted (rankOf i) = i
  /-- Exact vertex correspondence between `partition.points` and `input.points ∘ sorted`. -/
  points_eq : (r : Fin ((m - 1) + 1)) →
    partition.points r = input.points (sorted ⟨r.val, by omega0⟩)
  /-- `perm` has no fixed points or proper subcycles: `perm^[k] r ≠ r` for `0 < k < m`. -/
  perm_iterate_ne : (r : Fin ((m - 1) + 1)) → (k : Nat) → 0 < k → k < m →
    iterateMap perm k r ≠ r
  /-- `perm^[m] r = r` for every rank `r`. -/
  perm_iterate_m : (r : Fin ((m - 1) + 1)) → iterateMap perm m r = r
  /-- Exact adjacency formula for `graph`. -/
  graph_adj : (src dst : Fin (m - 1)) →
    graph.adj src dst =
      decide (((perm src.castSucc).val ≤ dst.val ∧ dst.val + 1 ≤ (perm src.succ).val) ∨
              ((perm src.succ).val ≤ dst.val ∧ dst.val + 1 ≤ (perm src.castSucc).val))

set_option genInjectivity false in
/-- Sorted real partition, cyclic permutation `perm : Fin m → Fin m`, and canonical
Markov covering graph induced by a minimal `m`-cycle (`m ≥ 2`). -/
structure SortedCycle {m : Nat} (hm : 2 ≤ m) (input : CycleInput m) : Type 2 where
  /-- Strictly ordered partition `p_0 < p_1 < ... < p_{m-1}` of the `m` cycle channels. -/
  partition : OrderedPartition (m - 1)
  /-- Bijection mapping sorted rank `r : Fin m` to original cycle index `sorted r : Fin m`. -/
  sorted : Fin m → Fin m
  /-- Inverse bijection mapping original cycle index `i : Fin m` to sorted rank `rankOf i : Fin m`. -/
  rankOf : Fin m → Fin m
  /-- The cyclic permutation induced on sorted vertex ranks `Fin ((m - 1) + 1)`. -/
  perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1)
  /-- Exact vertex image equivalence `P(p_r) ≃ p_{perm r}`. -/
  perm_image : (r : Fin ((m - 1) + 1)) →
    NamedEquivalent (output input.polynomial (partition.points r)).name
      (partition.points (perm r)).name
  /-- Canonical Markov covering graph built from `perm_image`. -/
  graph : MarkovGraph input.polynomial partition
  /-- Bijection, vertex-correspondence, cyclic-order and Markov-adjacency laws for this sorted cycle. -/
  laws : SortedCycleLaws hm input partition sorted rankOf perm graph

constructive_injectivity SortedCycle

/-- Construct the `SortedCycle` of any minimal `m`-cycle (`2 ≤ m`). -/
def sortCycle {m : Nat} (hm : 2 ≤ m) (input : CycleInput m) : SortedCycle hm input := by
  let ⟨ys, hLen, hMem⟩ := sortPrefix input m (Nat.le_refl m)
  let sorted : Fin m → Fin m := fun r => ys.list.get ⟨r.val, by omega0⟩
  let rankOf : Fin m → Fin m := fun i =>
    let ⟨r, _⟩ := findIndex i ys.list ((hMem i).mpr i.isLt)
    ⟨r.val, by omega0⟩
  have hSortedRankOf : ∀ i : Fin m, sorted (rankOf i) = i := fun i => by
    dsimp only [sorted, rankOf]
    exact (findIndex i ys.list ((hMem i).mpr i.isLt)).2
  have hRankOfSorted : ∀ r : Fin m, rankOf (sorted r) = r := fun r => by
    have hEq : sorted (rankOf (sorted r)) = sorted r := hSortedRankOf (sorted r)
    have hInj := strictlySorted_injective input ys
      (r1 := ⟨(rankOf (sorted r)).val, by omega0⟩) (r2 := ⟨r.val, by omega0⟩) hEq
    have hVal : (rankOf (sorted r)).val = r.val := congrArg (fun u : Fin ys.list.length => u.val) hInj
    exact Fin.ext hVal
  let partition : OrderedPartition (m - 1) :=
    { points := fun r => input.points (sorted ⟨r.val, by omega0⟩)
      owners := fun r => input.owners (sorted ⟨r.val, by omega0⟩)
      reals := fun r => input.pointReal (sorted ⟨r.val, by omega0⟩)
      stepOrder := fun i => ys.strict i.val (by omega0) }
  let perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1) := fun r =>
    let nxt := rankOf (nextCyclic input.pos (sorted ⟨r.val, by omega0⟩))
    ⟨nxt.val, by omega0⟩
  have hPermImage : (r : Fin ((m - 1) + 1)) →
      NamedEquivalent (output input.polynomial (partition.points r)).name
        (partition.points (perm r)).name := fun r => by
    have hS := input.step (sorted ⟨r.val, by omega0⟩)
    have hEq : sorted ⟨(perm r).val, by omega0⟩ = nextCyclic input.pos (sorted ⟨r.val, by omega0⟩) := by
      dsimp only [perm]
      exact hSortedRankOf _
    change NamedEquivalent (output input.polynomial (input.points (sorted ⟨r.val, by omega0⟩))).name
      (input.points (sorted ⟨(perm r).val, by omega0⟩)).name
    rw [hEq]
    exact hS
  have hPermIter : ∀ (k : Nat) (r : Fin ((m - 1) + 1)),
      sorted ⟨(iterateMap perm k r).val, by omega0⟩ =
        shiftCyclic input.pos (sorted ⟨r.val, by omega0⟩) k := by
    intro k
    induction k with
    | zero =>
      intro r
      rw [shiftCyclic_zero]
      rfl
    | succ k ih =>
      intro r
      change sorted ⟨(iterateMap perm k (perm r)).val, by omega0⟩ = _
      rw [ih (perm r)]
      have hOne : sorted ⟨(perm r).val, by omega0⟩ = nextCyclic input.pos (sorted ⟨r.val, by omega0⟩) := by
        dsimp only [perm]
        exact hSortedRankOf _
      rw [hOne]
      apply Fin.ext
      unfold shiftCyclic nextCyclic
      split
      · rename_i hLt
        change ((sorted ⟨r.val, by omega0⟩).val + 1 + k) % m = ((sorted ⟨r.val, by omega0⟩).val + (k + 1)) % m
        have hEq : (sorted ⟨r.val, by omega0⟩).val + 1 + k = (sorted ⟨r.val, by omega0⟩).val + (k + 1) := by omega0
        rw [hEq]
      · rename_i hNotLt
        have hEq : (sorted ⟨r.val, by omega0⟩).val + 1 = m := by omega0
        change (0 + k) % m = ((sorted ⟨r.val, by omega0⟩).val + (k + 1)) % m
        have hEq2 : (sorted ⟨r.val, by omega0⟩).val + (k + 1) = m + k := by omega0
        rw [Nat.zero_add, hEq2, Nat.add_mod_left]
  have hPermNe : (r : Fin ((m - 1) + 1)) → (k : Nat) → 0 < k → k < m →
      iterateMap perm k r ≠ r := fun r k kPos kLt hEq => by
    have hS := hPermIter k r
    have hArg : (⟨(iterateMap perm k r).val, by omega0⟩ : Fin m) = ⟨r.val, by omega0⟩ :=
      Fin.ext (congrArg (fun u : Fin ((m - 1) + 1) => u.val) hEq)
    rw [hArg] at hS
    have hVal : (sorted ⟨r.val, by omega0⟩).val =
        ((sorted ⟨r.val, by omega0⟩).val + k) % m := congrArg Fin.val hS
    by_cases hSum : (sorted ⟨r.val, by omega0⟩).val + k < m
    · rw [Nat.mod_eq_of_lt hSum] at hVal; omega0
    · have hSub : (sorted ⟨r.val, by omega0⟩).val + k =
          m + ((sorted ⟨r.val, by omega0⟩).val + k - m) := by omega0
      rw [hSub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega0)] at hVal
      omega0
  have hPermM : (r : Fin ((m - 1) + 1)) → iterateMap perm m r = r := fun r => by
    have hS := hPermIter m r
    have hMod : shiftCyclic input.pos (sorted ⟨r.val, by omega0⟩) m = sorted ⟨r.val, by omega0⟩ := by
      apply Fin.ext
      change ((sorted ⟨r.val, by omega0⟩).val + m) % m = (sorted ⟨r.val, by omega0⟩).val
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (sorted ⟨r.val, by omega0⟩).isLt]
    rw [hMod] at hS
    have hRank := congrArg rankOf hS
    rw [hRankOfSorted, hRankOfSorted] at hRank
    have hVal : (iterateMap perm m r).val = r.val := congrArg (fun u : Fin m => u.val) hRank
    exact Fin.ext hVal
  let graph := MarkovGraph.ofVertexImages input.polynomial partition perm hPermImage
  exact
    { partition := partition
      sorted := sorted
      rankOf := rankOf
      perm := perm
      perm_image := hPermImage
      graph := graph
      laws :=
        { rankOf_sorted := hRankOfSorted
          sorted_rankOf := hSortedRankOf
          points_eq := fun _ => rfl
          perm_iterate_ne := hPermNe
          perm_iterate_m := hPermM
          graph_adj := fun src dst =>
            MarkovGraph.ofVertexImages_adj input.polynomial partition perm hPermImage src dst } }

namespace SortedCycle

/-- Left inverse identity `rankOf (sorted r) = r`. -/
theorem rankOf_sorted {m : Nat} {hm : 2 ≤ m} {input : CycleInput m} (sc : SortedCycle hm input)
    (r : Fin m) : sc.rankOf (sc.sorted r) = r :=
  sc.laws.rankOf_sorted r

/-- Right inverse identity `sorted (rankOf i) = i`. -/
theorem sorted_rankOf {m : Nat} {hm : 2 ≤ m} {input : CycleInput m} (sc : SortedCycle hm input)
    (i : Fin m) : sc.sorted (sc.rankOf i) = i :=
  sc.laws.sorted_rankOf i

/-- Exact vertex correspondence between `partition.points` and `input.points ∘ sorted`. -/
theorem points_eq {m : Nat} {hm : 2 ≤ m} {input : CycleInput m} (sc : SortedCycle hm input)
    (r : Fin ((m - 1) + 1)) :
    sc.partition.points r = input.points (sc.sorted ⟨r.val, by omega0⟩) :=
  sc.laws.points_eq r

/-- `perm` has no fixed points or proper subcycles: `perm^[k] r ≠ r` for `0 < k < m`. -/
theorem perm_iterate_ne {m : Nat} {hm : 2 ≤ m} {input : CycleInput m} (sc : SortedCycle hm input)
    (r : Fin ((m - 1) + 1)) (k : Nat) (kPos : 0 < k) (kLt : k < m) :
    iterateMap sc.perm k r ≠ r :=
  sc.laws.perm_iterate_ne r k kPos kLt

/-- `perm^[m] r = r` for every rank `r`. -/
theorem perm_iterate_m {m : Nat} {hm : 2 ≤ m} {input : CycleInput m} (sc : SortedCycle hm input)
    (r : Fin ((m - 1) + 1)) : iterateMap sc.perm m r = r :=
  sc.laws.perm_iterate_m r

/-- Exact adjacency formula for `graph`. -/
theorem graph_adj {m : Nat} {hm : 2 ≤ m} {input : CycleInput m} (sc : SortedCycle hm input)
    (src dst : Fin (m - 1)) :
    sc.graph.adj src dst =
      decide (((sc.perm src.castSucc).val ≤ dst.val ∧ dst.val + 1 ≤ (sc.perm src.succ).val) ∨
              ((sc.perm src.succ).val ≤ dst.val ∧ dst.val + 1 ≤ (sc.perm src.castSucc).val)) :=
  sc.laws.graph_adj src dst

/-- Helper for rewriting step count in `iterateMap` without dependent motive issues. -/
private theorem iterateMap_step_eq {α : Type} (f : α → α) {a b : Nat} (h : a = b) (x : α) :
    iterateMap f a x = iterateMap f b x :=
  h ▸ rfl

/-- `perm` is injective on `Fin ((m - 1) + 1)`. -/
theorem perm_injective {m : Nat} {hm : 2 ≤ m} {input : CycleInput m}
    (sc : SortedCycle hm input) {r1 r2 : Fin ((m - 1) + 1)}
    (hEq : sc.perm r1 = sc.perm r2) : r1 = r2 := by
  have hSucc : (m - 1) + 1 = m := by omega0
  have hM1 : iterateMap sc.perm (m - 1) (sc.perm r1) = r1 :=
    (iterateMap_step_eq sc.perm hSucc r1).trans (sc.perm_iterate_m r1)
  have hM2 : iterateMap sc.perm (m - 1) (sc.perm r2) = r2 :=
    (iterateMap_step_eq sc.perm hSucc r2).trans (sc.perm_iterate_m r2)
  exact hM1.symm.trans ((congrArg (iterateMap sc.perm (m - 1)) hEq).trans hM2)

/-- Iterated vertex transport along `perm`: `P^[k](p_r) ≃ p_{perm^[k] r}`. -/
def perm_iterate_image {m : Nat} {hm : 2 ≤ m} {input : CycleInput m}
    (sc : SortedCycle hm input) :
    (k : Nat) → (r : Fin ((m - 1) + 1)) →
    NamedEquivalent (iterateChannel input.polynomial k (sc.partition.points r)).name
      (sc.partition.points (iterateMap sc.perm k r)).name
  | 0, _ => NamedEquivalent.refl _
  | k + 1, r =>
    (Itinerary.iterate_congr input.polynomial k (sc.perm_image r)).trans
      (perm_iterate_image sc k (sc.perm r))

/-- Vertex-period distinctness: `p_r ≠ P^[k](p_r)` for every `0 < k < m`. -/
theorem vertex_iterate_distinct {m : Nat} {hm : 2 ≤ m} {input : CycleInput m}
    (sc : SortedCycle hm input) (r : Fin ((m - 1) + 1)) {k : Nat} (kPos : 0 < k) (kLt : k < m) :
    ¬ Nonempty (NamedEquivalent (sc.partition.points r).name
      (iterateChannel input.polynomial k (sc.partition.points r)).name) := by
  intro ⟨hEq⟩
  have hNe : iterateMap sc.perm k r ≠ r := sc.perm_iterate_ne r k kPos kLt
  have hSame : NamedEquivalent (sc.partition.points r).name
      (sc.partition.points (iterateMap sc.perm k r)).name :=
    hEq.trans (sc.perm_iterate_image k r)
  by_cases hLt : r.val < (iterateMap sc.perm k r).val
  · exact ((sc.partition.orderOfLt hLt).replaceSecond hSame.symm).2.val.false_of_self
  · have hGt : (iterateMap sc.perm k r).val < r.val := by
      have hNeVal : (iterateMap sc.perm k r).val ≠ r.val := fun h => hNe (Fin.ext h)
      omega0
    exact ((sc.partition.orderOfLt hGt).replaceSecond hSame).2.val.false_of_self

/-- **Golden shift-exclusion lemma:** For any admissible cycle `cyc` of length `n` in `sc.graph`
and any shift `1 ≤ s < min(n, m)`, if `cyc.word j ≠ cyc.word ((j + s) % n)` at some index `j`,
then `ShiftExclusion cyc s` holds immediately (non-adjacent regions are disjoint, and any shared
vertex `p_b` cannot have period `s < m`). -/
def shiftExclusionOfDistinctWord {m n : Nat} {hm : 2 ≤ m} {pos : 0 < n}
    {input : CycleInput m} (sc : SortedCycle hm input)
    {cyc : AdmissibleCycle sc.graph n pos} {s : Nat} (sPos : 1 ≤ s) (sLtM : s < m)
    (j : Fin n) (hNe : cyc.word j ≠ cyc.word (shiftCyclic pos j s)) :
    ShiftExclusion cyc s := by
  let w1 := cyc.word j
  let w2 := cyc.word (shiftCyclic pos j s)
  have hNeVal : w1.val ≠ w2.val := fun h => hNe (Fin.ext h)
  by_cases hFar1 : w1.val + 1 < w2.val
  · exact .nonAdjacent j (Or.inl hFar1)
  · by_cases hFar2 : w2.val + 1 < w1.val
    · exact .nonAdjacent j (Or.inr hFar2)
    · exact .custom (fun base baseOwner baseReal returns inRegion ⟨baseEqS⟩ => by
        have hShiftEq : NamedEquivalent (iterateChannel input.polynomial j.val base).name
            (iterateChannel input.polynomial (shiftCyclic pos j s).val base).name := by
          have h1 := Itinerary.iterate_congr input.polynomial j.val baseEqS
          have h2 : iterateChannel input.polynomial j.val (iterateChannel input.polynomial s base) =
              iterateChannel input.polynomial (s + j.val) base :=
            (iterateChannel_add input.polynomial s j.val base).symm
          have hComm : s + j.val = j.val + s := Nat.add_comm s j.val
          have hMod : NamedEquivalent (iterateChannel input.polynomial (j.val + s) base).name
              (iterateChannel input.polynomial ((j.val + s) % n) base).name := by
            have hDiv : ((j.val + s) / n) * n + (j.val + s) % n = j.val + s := by
              rw [Nat.add_comm, Nat.mul_comm]
              exact Data.Nat.Division.mod_add_div (j.val + s) n
            have hEqD : iterateChannel input.polynomial (j.val + s) base =
                iterateChannel input.polynomial ((j.val + s) % n)
                  (iterateChannel input.polynomial (((j.val + s) / n) * n) base) :=
              calc iterateChannel input.polynomial (j.val + s) base
                  = iterateChannel input.polynomial (((j.val + s) / n) * n + (j.val + s) % n) base :=
                      congrArg (fun c => iterateChannel input.polynomial c base) hDiv.symm
                _ = _ := iterateChannel_add input.polynomial (((j.val + s) / n) * n) ((j.val + s) % n) base
            exact hEqD.symm ▸ Itinerary.iterate_congr input.polynomial ((j.val + s) % n)
              (MinimalOrbit.iterate_mul_returns returns ((j.val + s) / n))
          exact h1.trans ((hComm ▸ h2) ▸ hMod)
        have hXJ : ∀ b : Fin ((m - 1) + 1),
            Weak (sc.partition.points b) (iterateChannel input.polynomial j.val base) →
            Weak (iterateChannel input.polynomial j.val base) (sc.partition.points b) →
            False := fun b hLo hHi => by
          have hEqB : NamedEquivalent (iterateChannel input.polynomial j.val base).name
              (sc.partition.points b).name :=
            match (Sidecar.compareOrder (iterateSidecar input.polynomial j.val baseOwner)
                (sc.partition.owners b) (iterateReal input.polynomial j.val baseReal)
                (sc.partition.reals b)).order with
            | .inl eq => eq
            | .inr (.inl lt) =>
              False.elim (match hLo with
                | .inl gt => Strict.not_reverse gt ⟨lt⟩
                | .inr eq => (lt.replaceFirst eq.symm).2.val.false_of_self)
            | .inr (.inr gt) =>
              False.elim (match hHi with
                | .inl lt => Strict.not_reverse lt ⟨gt⟩
                | .inr eq => (gt.replaceSecond eq).2.val.false_of_self)
          have hBP : NamedEquivalent (sc.partition.points b).name
              (iterateChannel input.polynomial s (sc.partition.points b)).name := by
            have h1 := Itinerary.iterate_congr input.polynomial j.val baseEqS
            have hComm : s + j.val = j.val + s := Nat.add_comm s j.val
            have h2 : iterateChannel input.polynomial j.val (iterateChannel input.polynomial s base) =
                iterateChannel input.polynomial s (iterateChannel input.polynomial j.val base) := by
              rw [← iterateChannel_add, hComm, iterateChannel_add]
            have h3 := Itinerary.iterate_congr input.polynomial s hEqB
            exact hEqB.symm.trans ((h2 ▸ h1).trans h3)
          exact sc.vertex_iterate_distinct b sPos sLtM ⟨hBP⟩
        have bJ := inRegion j
        have bJS := inRegion (shiftCyclic pos j s)
        by_cases hAdj1 : w1.val + 1 = w2.val
        · have hB : w1.succ = w2.castSucc := Fin.ext hAdj1
          have hJS1 : Weak (sc.partition.points w2.castSucc)
              (iterateChannel input.polynomial (shiftCyclic pos j s).val base) := bJS.1
          rw [← hB] at hJS1
          have hLo : Weak (sc.partition.points w1.succ) (iterateChannel input.polynomial j.val base) :=
            match hJS1 with
            | .inl lt => .inl (lt.replaceSecond hShiftEq.symm).2.val
            | .inr eq => .inr (eq.trans hShiftEq.symm)
          exact hXJ w1.succ hLo bJ.2
        · have hAdj2 : w2.val + 1 = w1.val := by omega0
          have hB : w2.succ = w1.castSucc := Fin.ext hAdj2
          have hJS2 : Weak (iterateChannel input.polynomial (shiftCyclic pos j s).val base)
              (sc.partition.points w2.succ) := bJS.2
          rw [hB] at hJS2
          have hHi : Weak (iterateChannel input.polynomial j.val base) (sc.partition.points w1.castSucc) :=
            match hJS2 with
            | .inl lt => .inl (lt.replaceFirst hShiftEq.symm).2.val
            | .inr eq => .inr (hShiftEq.trans eq)
          exact hXJ w1.castSucc bJ.1 hHi)

/-- Helper scanning downward from `k` to find `c` with `c + 1 ≤ perm c` and `perm (c + 1) ≤ c`. -/
private def scanCenter {m : Nat} {hm : 2 ≤ m} {input : CycleInput m} (sc : SortedCycle hm input)
    (h0 : 0 < (sc.perm ⟨0, by omega0⟩).val) :
    (k : Nat) → (hk : k < m - 1) → ((sc.perm ⟨k + 1, by omega0⟩).val ≤ k) →
    { c : Fin (m - 1) // c.val + 1 ≤ (sc.perm c.castSucc).val ∧ (sc.perm c.succ).val ≤ c.val }
  | 0, hk, hNext =>
    ⟨⟨0, hk⟩, by
      change 0 + 1 ≤ (sc.perm ⟨0, by omega0⟩).val
      omega0, hNext⟩
  | k + 1, hk, hNext =>
    if hGt : k + 1 < (sc.perm ⟨k + 1, by omega0⟩).val then
      ⟨⟨k + 1, hk⟩, by
        change (k + 1) + 1 ≤ (sc.perm ⟨k + 1, by omega0⟩).val
        omega0, hNext⟩
    else
      have hNe : sc.perm ⟨k + 1, by omega0⟩ ≠ ⟨k + 1, by omega0⟩ :=
        sc.perm_iterate_ne ⟨k + 1, by omega0⟩ 1 (by decide) (by omega0)
      have hNeVal : (sc.perm ⟨k + 1, by omega0⟩).val ≠ k + 1 := fun h => hNe (Fin.ext h)
      scanCenter sc h0 k (by omega0) (by omega0)

/-- Locate the largest index `c : Fin (m - 1)` with `c < perm c` (so `perm (c + 1) ≤ c < c + 1 ≤ perm c`,
yielding the canonical self-covering interval `I_c → I_c`). -/
def centerIndex {m : Nat} {hm : 2 ≤ m} {input : CycleInput m} (sc : SortedCycle hm input) :
    { c : Fin (m - 1) // c.val + 1 ≤ (sc.perm c.castSucc).val ∧ (sc.perm c.succ).val ≤ c.val } := by
  have h0 : 0 < (sc.perm ⟨0, by omega0⟩).val := by
    have hNe : sc.perm ⟨0, by omega0⟩ ≠ ⟨0, by omega0⟩ :=
      sc.perm_iterate_ne ⟨0, by omega0⟩ 1 (by decide) (by omega0)
    have hNeVal : (sc.perm ⟨0, by omega0⟩).val ≠ 0 := fun h => hNe (Fin.ext h)
    omega0
  have hLast : (sc.perm ⟨m - 1, by omega0⟩).val < m - 1 := by
    have hNe : sc.perm ⟨m - 1, by omega0⟩ ≠ ⟨m - 1, by omega0⟩ :=
      sc.perm_iterate_ne ⟨m - 1, by omega0⟩ 1 (by decide) (by omega0)
    have hNeVal : (sc.perm ⟨m - 1, by omega0⟩).val ≠ m - 1 := fun h => hNe (Fin.ext h)
    have hLt := (sc.perm ⟨m - 1, by omega0⟩).isLt
    omega0
  have hEnd : (sc.perm ⟨(m - 2) + 1, by omega0⟩).val ≤ m - 2 := by
    have hEq : (⟨(m - 2) + 1, by omega0⟩ : Fin ((m - 1) + 1)) = ⟨m - 1, by omega0⟩ :=
      Fin.ext (by change (m - 2) + 1 = m - 1; omega0)
    rw [hEq]
    omega0
  exact scanCenter sc h0 (m - 2) (by omega0) hEnd

/-- The canonical center interval `I_c` always has a self-loop `c → c` in `sc.graph`. -/
theorem centerIndex_selfLoop {m : Nat} {hm : 2 ≤ m} {input : CycleInput m} (sc : SortedCycle hm input) :
    sc.graph.adj sc.centerIndex.val sc.centerIndex.val = true := by
  rw [sc.graph_adj]
  exact decide_eq_true (Or.inr ⟨sc.centerIndex.property.2, sc.centerIndex.property.1⟩)

/-- Strictly positive rational affine map preserves `Strict` real order. -/
private def strict_affine_pos {a : Rational} (ha : 0 < a) (b : Rational)
    {x y : CoherentNamed} (hOrd : Strict x y) :
    Strict (((Coherence.exact ⟨a, 0⟩).mul x).add (Coherence.exact ⟨b, 0⟩))
           (((Coherence.exact ⟨a, 0⟩).mul y).add (Coherence.exact ⟨b, 0⟩)) := by
  let d := Strict.paidReadings hOrd
  let aSrc := GeometricApproximation.exact (⟨a, 0⟩ : Canonical)
  let bSrc := GeometricApproximation.exact (⟨b, 0⟩ : Canonical)
  let srcX := GeometricApproximation.ofNamed x.name
  let srcY := GeometricApproximation.ofNamed y.name
  let affX := (aSrc.mul srcX).add bSrc
  let affY := (aSrc.mul srcY).add bSrc
  have aEq : NamedEquivalent (Coherence.exact ⟨a, 0⟩).name
      (CoherentNamed.ofApproximation aSrc.toApproximation).name := NamedEquivalent.refl _
  have bEq : NamedEquivalent (Coherence.exact ⟨b, 0⟩).name
      (CoherentNamed.ofApproximation bSrc.toApproximation).name := NamedEquivalent.refl _
  have mulX := CoherentEvaluation.mul_agrees (Coherence.exact ⟨a, 0⟩) x aSrc srcX aEq
    (CoherentEvaluation.named_agrees x)
  have mulY := CoherentEvaluation.mul_agrees (Coherence.exact ⟨a, 0⟩) y aSrc srcY aEq
    (CoherentEvaluation.named_agrees y)
  have addX := CoherentEvaluation.add_agrees ((Coherence.exact ⟨a, 0⟩).mul x) (Coherence.exact ⟨b, 0⟩)
    (aSrc.mul srcX) bSrc mulX bEq
  have addY := CoherentEvaluation.add_agrees ((Coherence.exact ⟨a, 0⟩).mul y) (Coherence.exact ⟨b, 0⟩)
    (aSrc.mul srcY) bSrc mulY bEq
  have hStrict : Strict (CoherentNamed.ofApproximation affX.toApproximation)
      (CoherentNamed.ofApproximation affY.toApproximation) :=
    { firstState := d.firstSide.floor
      firstPersists := fun ⟨k, _, heq⟩ => ⟨k, Nat.zero_le k, heq⟩
      secondState := d.secondSide.floor
      secondPersists := fun ⟨k, _, heq⟩ => ⟨k, Nat.zero_le k, heq⟩
      gap := a * (hOrd.gap / 2)
      positive := mul_pos_direct ha (div_pos_direct hOrd.positive (by decide))
      lower := fun {u v} hu hv => by
        obtain ⟨i, hi, rfl⟩ := hu
        obtain ⟨j, hj, rfl⟩ := hv
        have hSep := d.separated i j hi hj
        change a * (hOrd.gap / 2) ≤ (affY.sample j).re - (affX.sample i).re
        have hDiff : (affY.sample j).re - (affX.sample i).re =
            a * ((srcY.sample j).re - (srcX.sample i).re) := by
          dsimp only [affX, affY]
          rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample,
            GeometricApproximation.mul_sample, GeometricApproximation.mul_sample]
          change (a * (srcY.sample j).re - 0 * (srcY.sample j).im + b) -
            (a * (srcX.sample i).re - 0 * (srcX.sample i).im + b) = _
          ring1
        rw [hDiff]
        exact mul_le_mul_of_nonneg_left_direct hSep ha.le }
  exact ((hStrict.replaceFirst addX.symm).2.val.replaceSecond addY.symm).2.val

/-- Strictly negative rational affine map reverses `Strict` real order. -/
private def strict_affine_neg {a : Rational} (hNegPos : 0 < -a) (b : Rational)
    {x y : CoherentNamed} (hOrd : Strict x y) :
    Strict (((Coherence.exact ⟨a, 0⟩).mul y).add (Coherence.exact ⟨b, 0⟩))
           (((Coherence.exact ⟨a, 0⟩).mul x).add (Coherence.exact ⟨b, 0⟩)) := by
  let d := Strict.paidReadings hOrd
  let aSrc := GeometricApproximation.exact (⟨a, 0⟩ : Canonical)
  let bSrc := GeometricApproximation.exact (⟨b, 0⟩ : Canonical)
  let srcX := GeometricApproximation.ofNamed x.name
  let srcY := GeometricApproximation.ofNamed y.name
  let affX := (aSrc.mul srcX).add bSrc
  let affY := (aSrc.mul srcY).add bSrc
  have aEq : NamedEquivalent (Coherence.exact ⟨a, 0⟩).name
      (CoherentNamed.ofApproximation aSrc.toApproximation).name := NamedEquivalent.refl _
  have bEq : NamedEquivalent (Coherence.exact ⟨b, 0⟩).name
      (CoherentNamed.ofApproximation bSrc.toApproximation).name := NamedEquivalent.refl _
  have mulX := CoherentEvaluation.mul_agrees (Coherence.exact ⟨a, 0⟩) x aSrc srcX aEq
    (CoherentEvaluation.named_agrees x)
  have mulY := CoherentEvaluation.mul_agrees (Coherence.exact ⟨a, 0⟩) y aSrc srcY aEq
    (CoherentEvaluation.named_agrees y)
  have addX := CoherentEvaluation.add_agrees ((Coherence.exact ⟨a, 0⟩).mul x) (Coherence.exact ⟨b, 0⟩)
    (aSrc.mul srcX) bSrc mulX bEq
  have addY := CoherentEvaluation.add_agrees ((Coherence.exact ⟨a, 0⟩).mul y) (Coherence.exact ⟨b, 0⟩)
    (aSrc.mul srcY) bSrc mulY bEq
  have hStrict : Strict (CoherentNamed.ofApproximation affY.toApproximation)
      (CoherentNamed.ofApproximation affX.toApproximation) :=
    { firstState := d.secondSide.floor
      firstPersists := fun ⟨k, _, heq⟩ => ⟨k, Nat.zero_le k, heq⟩
      secondState := d.firstSide.floor
      secondPersists := fun ⟨k, _, heq⟩ => ⟨k, Nat.zero_le k, heq⟩
      gap := (-a) * (hOrd.gap / 2)
      positive := mul_pos_direct hNegPos (div_pos_direct hOrd.positive (by decide))
      lower := fun {u v} hu hv => by
        obtain ⟨j, hj, rfl⟩ := hu
        obtain ⟨i, hi, rfl⟩ := hv
        have hSep := d.separated i j hi hj
        change (-a) * (hOrd.gap / 2) ≤ (affX.sample i).re - (affY.sample j).re
        have hDiff : (affX.sample i).re - (affY.sample j).re =
            (-a) * ((srcY.sample j).re - (srcX.sample i).re) := by
          dsimp only [affX, affY]
          rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample,
            GeometricApproximation.mul_sample, GeometricApproximation.mul_sample]
          change (a * (srcX.sample i).re - 0 * (srcX.sample i).im + b) -
            (a * (srcY.sample j).re - 0 * (srcY.sample j).im + b) = _
          ring1
        rw [hDiff]
        exact mul_le_mul_of_nonneg_left_direct hSep hNegPos.le }
  exact ((hStrict.replaceFirst addY.symm).2.val.replaceSecond addX.symm).2.val

/-- `0 * x + b ≃ b` for coherent channels. -/
private def zero_mul_add_equiv (x : CoherentNamed) (b : Rational) :
    NamedEquivalent (((Coherence.exact ⟨0, 0⟩).mul x).add (Coherence.exact ⟨b, 0⟩)).name
      (Coherence.exact ⟨b, 0⟩).name := by
  change NamedEquivalent (((Coherence.exact 0).mul x).add (Coherence.exact ⟨b, 0⟩)).name
    (Coherence.exact ⟨b, 0⟩).name
  exact ((Law.Arithmetic.addition_respects ((Coherence.exact 0).mul x) (Coherence.exact 0)
    (Coherence.exact ⟨b, 0⟩) (Coherence.exact ⟨b, 0⟩)
    (Arithmetic.Mul.coherentMul_zero_left x) (NamedEquivalent.refl _)).equivalent).trans
    (Arithmetic.Add.coherentAdd_zero_left (Coherence.exact ⟨b, 0⟩))

/-- **Theorem A (Fixed Point):** Every minimal `m`-cycle (`m ≥ 2`) of a rational polynomial
forces an exact fixed point (`n = 1`), valid even for degree-1 polynomials such as `P(x) = -x`. -/
def realizeFixedPoint {m : Nat} {hm : 2 ≤ m} {input : CycleInput m} (sc : SortedCycle hm input) :
    MinimalOrbit input.polynomial 1 := by
  let c := sc.centerIndex.val
  let cyc : AdmissibleCycle sc.graph 1 (by decide) :=
    { word := fun _ => c
      stepValid := fun _ => sc.centerIndex_selfLoop }
  have degPos : 0 < (returnTable input.polynomial 1).gaussian.natDegree := by
    by_cases hZero : (returnTable input.polynomial 1).gaussian.natDegree = 0
    · exfalso
      let table := returnTable input.polynomial 1
      have hDenseZero : table.dense.natDegree = 0 := by
        have hZ : table.gaussian.natDegree = 0 := hZero
        rw [table.gaussian_eq, Map.Gaussian.gaussianPolynomial_natDegree] at hZ
        exact hZ
      have hShort : table.dense.degreeCount ≤ 2 := by
        cases hIsZ : table.dense.isZero with
        | true =>
          exact (Nat.le_of_eq (DensePolynomial.degreeCount_eq_zero_of_isZero hIsZ)).trans (Nat.zero_le 2)
        | false =>
          have h := DensePolynomial.natDegree_add_one_eq_degreeCount hIsZ
          omega0
      have hSlopeZero : Horner.RationalAffine.slope table.dense = 0 := by
        have hNorm := table.dense_eq ▸ Ascending.ofAscending_normalized _
        cases hC : table.dense.coeffs with
        | nil => unfold Horner.RationalAffine.slope; rw [hC]; rfl
        | cons a tl =>
          cases tl with
          | nil => unfold Horner.RationalAffine.slope; rw [hC]; rfl
          | cons b tl2 =>
            have hIsZ : table.dense.isZero = false := by
              have hNE : table.dense.normalize.coeffs ≠ [] := by
                rw [hNorm, hC]; intro h; nomatch h
              cases hZ : table.dense.isZero with
              | false => rfl
              | true =>
                have hEmpty := congrArg DensePolynomial.coeffs (DensePolynomial.normalize_eq_zero_of_isZero hZ)
                exact False.elim (hNE hEmpty)
            have hDegEq := DensePolynomial.natDegree_add_one_eq_degreeCount hIsZ
            have hLen : table.dense.degreeCount = tl2.length + 2 := by
              change table.dense.normalize.coeffs.length = tl2.length + 2
              rw [hNorm, hC]; rfl
            omega0
      have hNorm := table.dense_eq ▸ Ascending.ofAscending_normalized _
      have hEvC := table.gaussian_eq.symm ▸ Horner.RationalAffine.evaluate table.dense hNorm hShort
        (sc.partition.points c.castSucc)
      have hEvC1 := table.gaussian_eq.symm ▸ Horner.RationalAffine.evaluate table.dense hNorm hShort
        (sc.partition.points c.succ)
      rw [hSlopeZero] at hEvC hEvC1
      have hSameQ : NamedEquivalent
          (Horner.polynomialEval table.gaussian (sc.partition.points c.castSucc)).name
          (Horner.polynomialEval table.gaussian (sc.partition.points c.succ)).name :=
        (hEvC.trans (zero_mul_add_equiv _ _)).trans (hEvC1.trans (zero_mul_add_equiv _ _)).symm
      have hGtC : Strict (sc.partition.points c.castSucc) (output input.polynomial (sc.partition.points c.castSucc)) :=
        ((sc.partition.orderOfLt (i := c.castSucc) (j := sc.perm c.castSucc)
          (by have hP := sc.centerIndex.property.1; dsimp only [c]; simp only [Fin.val_castSucc]; omega0)).replaceSecond
            (sc.perm_image c.castSucc).symm).2.val
      have hLtC1 : Strict (output input.polynomial (sc.partition.points c.succ)) (sc.partition.points c.succ) :=
        ((sc.partition.orderOfLt (i := sc.perm c.succ) (j := c.succ)
          (by have hP := sc.centerIndex.property.2; dsimp only [c]; simp only [Fin.val_succ]; omega0)).replaceFirst
            (sc.perm_image c.succ).symm).2.val
      have hQ1Pos : Strict (Coherence.exact 0)
          (Horner.polynomialEval table.gaussian (sc.partition.points c.castSucc)) := by
        have hAg : NamedEquivalent (Horner.polynomialEval table.gaussian (sc.partition.points c.castSucc)).name
            (Difference.difference (sc.partition.points c.castSucc)
              (output input.polynomial (sc.partition.points c.castSucc))).name :=
          table.original.symm ▸ returnAscending_agrees input.polynomial 1 (sc.partition.points c.castSucc)
        exact ((Strict.positiveDifference hGtC).replaceSecond hAg.symm).2.val
      have hQ1Neg : Strict (Horner.polynomialEval table.gaussian (sc.partition.points c.succ))
          (Coherence.exact 0) := by
        have hAg : NamedEquivalent (Horner.polynomialEval table.gaussian (sc.partition.points c.succ)).name
            (Difference.difference (sc.partition.points c.succ)
              (output input.polynomial (sc.partition.points c.succ))).name :=
          table.original.symm ▸ returnAscending_agrees input.polynomial 1 (sc.partition.points c.succ)
        exact ((Strict.negativeDifference hLtC1).replaceFirst hAg.symm).2.val
      exact ((hQ1Neg.trans hQ1Pos).replaceFirst hSameQ.symm).2.val.false_of_self
    · omega0
  exact MinimalOrbit.ofMarkovOrbit (realizeCycle sc.graph cyc degPos (fun _ sPos sLt => by omega0))

/-- Any minimal `m`-cycle with `m ≥ 3` forces `2 ≤ natDegree P`. -/
theorem degree_ge_two_of_ge_three {m : Nat} {hm : 2 ≤ m} {input : CycleInput m}
    (sc : SortedCycle hm input) (hm3 : 3 ≤ m) :
    2 ≤ (Ascending.ofAscending input.polynomial).natDegree := by
  by_cases hSmall : (Ascending.ofAscending input.polynomial).natDegree ≤ 1
  · exfalso
    let dense := Ascending.ofAscending input.polynomial
    have hNorm : dense.normalize = dense := Ascending.ofAscending_normalized input.polynomial
    have hShort : dense.degreeCount ≤ 2 := by
      cases hZ : dense.isZero with
      | true =>
        exact (Nat.le_of_eq (DensePolynomial.degreeCount_eq_zero_of_isZero hZ)).trans (Nat.zero_le 2)
      | false =>
        have h := DensePolynomial.natDegree_add_one_eq_degreeCount hZ
        have hS : dense.natDegree ≤ 1 := hSmall
        omega0
    let a := Horner.RationalAffine.slope dense
    let b := Horner.RationalAffine.intercept dense
    have hAff : ∀ r : Fin ((m - 1) + 1),
        NamedEquivalent (sc.partition.points (sc.perm r)).name
          (((Coherence.exact ⟨a, 0⟩).mul (sc.partition.points r)).add (Coherence.exact ⟨b, 0⟩)).name :=
      fun r => (sc.perm_image r).symm.trans (Horner.RationalAffine.evaluate dense hNorm hShort (sc.partition.points r))
    by_cases hAZero : a = 0
    · have h0 := hAff ⟨0, by omega0⟩
      have h1 := hAff ⟨1, by omega0⟩
      rw [hAZero] at h0 h1
      have hSame : NamedEquivalent (sc.partition.points (sc.perm ⟨0, by omega0⟩)).name
          (sc.partition.points (sc.perm ⟨1, by omega0⟩)).name :=
        (h0.trans (zero_mul_add_equiv _ _)).trans (h1.trans (zero_mul_add_equiv _ _)).symm
      have hNe : sc.perm ⟨0, by omega0⟩ ≠ sc.perm ⟨1, by omega0⟩ := fun h => by
        have hEq := sc.perm_injective h
        have hVal : (0 : Nat) = 1 := congrArg Fin.val hEq
        omega0
      by_cases hLt : (sc.perm ⟨0, by omega0⟩).val < (sc.perm ⟨1, by omega0⟩).val
      · exact ((sc.partition.orderOfLt hLt).replaceSecond hSame.symm).2.val.false_of_self
      · have hGt : (sc.perm ⟨1, by omega0⟩).val < (sc.perm ⟨0, by omega0⟩).val := by
          have hNeVal : (sc.perm ⟨0, by omega0⟩).val ≠ (sc.perm ⟨1, by omega0⟩).val := fun h => hNe (Fin.ext h)
          omega0
        exact ((sc.partition.orderOfLt hGt).replaceSecond hSame).2.val.false_of_self
    · by_cases hAPos : 0 < a
      · have hMono : ∀ i j : Fin ((m - 1) + 1), i.val < j.val → (sc.perm i).val < (sc.perm j).val := by
          intro i j hLt
          have hAdd := strict_affine_pos hAPos b (sc.partition.orderOfLt hLt)
          have hImg : Strict (sc.partition.points (sc.perm i)) (sc.partition.points (sc.perm j)) :=
            ((hAdd.replaceFirst (hAff i).symm).2.val.replaceSecond (hAff j).symm).2.val
          by_cases hPermLt : (sc.perm i).val < (sc.perm j).val
          · exact hPermLt
          · exfalso
            by_cases hEq : sc.perm i = sc.perm j
            · exact (hEq ▸ hImg).false_of_self
            · have hGt : (sc.perm j).val < (sc.perm i).val := by
                have hNeVal : (sc.perm i).val ≠ (sc.perm j).val := fun h => hEq (Fin.ext h)
                omega0
              exact Strict.not_reverse hImg ⟨sc.partition.orderOfLt hGt⟩
        have hGe : ∀ (k : Nat) (hk : k < (m - 1) + 1), k ≤ (sc.perm ⟨k, hk⟩).val := by
          intro k
          induction k with
          | zero => intro _; exact Nat.zero_le _
          | succ k ih =>
            intro hk
            have hPrev := ih (by omega0)
            have hInc := hMono ⟨k, by omega0⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k)
            omega0
        have hLast := hGe (m - 1) (by omega0)
        have hLtM : (sc.perm ⟨m - 1, by omega0⟩).val < m := by
          have := (sc.perm ⟨m - 1, by omega0⟩).isLt; omega0
        have hFix : sc.perm ⟨m - 1, by omega0⟩ = ⟨m - 1, by omega0⟩ := Fin.ext (by change _ = m - 1; omega0)
        exact sc.perm_iterate_ne ⟨m - 1, by omega0⟩ 1 (by decide) (by omega0) hFix
      · have hNegPos : (0 : Rational) < -a := by
          rcases lt_trichotomy a 0 with hLt | hEq | hGt
          · have h := neg_lt_neg_direct hLt
            have hZ : -(0 : Rational) = 0 := by decide
            rwa [hZ] at h
          · exact False.elim (hAZero hEq)
          · exact False.elim (hAPos hGt)
        have hAnti : ∀ i j : Fin ((m - 1) + 1), i.val < j.val → (sc.perm j).val < (sc.perm i).val := by
          intro i j hLt
          have hAdd := strict_affine_neg hNegPos b (sc.partition.orderOfLt hLt)
          have hImg : Strict (sc.partition.points (sc.perm j)) (sc.partition.points (sc.perm i)) :=
            ((hAdd.replaceFirst (hAff j).symm).2.val.replaceSecond (hAff i).symm).2.val
          by_cases hPermLt : (sc.perm j).val < (sc.perm i).val
          · exact hPermLt
          · exfalso
            by_cases hEq : sc.perm j = sc.perm i
            · exact (hEq ▸ hImg).false_of_self
            · have hGt : (sc.perm i).val < (sc.perm j).val := by
                have hNeVal : (sc.perm j).val ≠ (sc.perm i).val := fun h => hEq (Fin.ext h)
                omega0
              exact Strict.not_reverse hImg ⟨sc.partition.orderOfLt hGt⟩
        have hUpper : ∀ (k : Nat) (hk : k < (m - 1) + 1), (sc.perm ⟨k, hk⟩).val ≤ (m - 1) - k := by
          intro k
          induction k with
          | zero => intro hk; have := (sc.perm ⟨0, hk⟩).isLt; omega0
          | succ k ih =>
            intro hk
            have hPrev := ih (by omega0)
            have hDec := hAnti ⟨k, by omega0⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k)
            omega0
        have hLower : ∀ (d : Nat) (hd : d < (m - 1) + 1), d ≤ (sc.perm ⟨(m - 1) - d, by omega0⟩).val := by
          intro d
          induction d with
          | zero => intro _; exact Nat.zero_le _
          | succ d ih =>
            intro hd
            have hPrev := ih (by omega0)
            have hDec := hAnti ⟨(m - 1) - (d + 1), by omega0⟩ ⟨(m - 1) - d, by omega0⟩
              (by change (m - 1) - (d + 1) < (m - 1) - d; omega0)
            omega0
        have hFormula : ∀ r : Fin ((m - 1) + 1), (sc.perm r).val = (m - 1) - r.val := fun r => by
          have hU := hUpper r.val r.isLt
          have hL := hLower ((m - 1) - r.val) (by omega0)
          have hIdx1 : (⟨r.val, r.isLt⟩ : Fin ((m - 1) + 1)) = r := Fin.ext rfl
          have hIdx2 : (⟨(m - 1) - ((m - 1) - r.val), by omega0⟩ : Fin ((m - 1) + 1)) = r :=
            Fin.ext (by change (m - 1) - ((m - 1) - r.val) = r.val; omega0)
          rw [hIdx1] at hU
          rw [hIdx2] at hL
          omega0
        have hInv : sc.perm (sc.perm ⟨0, by omega0⟩) = ⟨0, by omega0⟩ := by
          apply Fin.ext
          rw [hFormula, hFormula]
          change (m - 1) - ((m - 1) - 0) = 0
          omega0
        exact sc.perm_iterate_ne ⟨0, by omega0⟩ 2 (by decide) (by omega0) hInv
  · omega0

end SortedCycle

end Purelib.Dynamics.Interval.Sharkovsky
end
