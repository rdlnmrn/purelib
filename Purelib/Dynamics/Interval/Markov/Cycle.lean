module

public import Purelib.Dynamics.Interval.Markov.Pullback
public import Purelib.Dynamics.Interval.PeriodicOrbit
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Data.Nat.Division
import Purelib.Polynomial.Dense.Rational.Map.Gaussian.Degree
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign

/-!
# Realizing primitive Markov cycles as certified exact-period orbits

Given a finite `MarkovGraph`, an admissible cycle `cyc` of length `n > 0`, a
positive-degree return table `Q_n = P^[n] - X`, and shift-exclusion witnesses
ruling out all proper periods `1 ≤ s < n` (either via non-adjacent regions,
boundary-vertex escape signatures, or custom exclusion proofs), constructs a
`MarkovOrbit` with exact period `n`, per-step region membership, convex-hull
containment, full pairwise separation, all-time periodicity, and minimal-period
divisibility.
-/

public section
namespace Purelib.Dynamics.Interval.Markov

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign (outputReal)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict WeakThenWeak)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.Dynamics.Interval.Itinerary

/-- Propagate an algebraic `Sidecar` forward across `count` rational-polynomial Horner iterations. -/
def iterateSidecar (polynomial : CoefficientPolynomial) :
    (count : Nat) → {x : CoherentNamed} → Sidecar x →
    Sidecar (iterateChannel polynomial count x)
  | 0, _, own => own
  | count + 1, _, own =>
    let ev := Horner.AlgebraicInput.evaluate own (gaussianTable polynomial)
    iterateSidecar polynomial count ev.output

/-- Propagate operational realness forward across `count` rational-polynomial Horner iterations. -/
def iterateReal (polynomial : CoefficientPolynomial) :
    (count : Nat) → {x : CoherentNamed} →
    NamedEquivalent x.name x.conj.name →
    NamedEquivalent (iterateChannel polynomial count x).name
      (iterateChannel polynomial count x).conj.name
  | 0, _, r => r
  | count + 1, x, r =>
    iterateReal polynomial count (outputReal (Ascending.ofAscending polynomial) x r)

/-- Upgrade any `Prop`-level operational distinctness between two algebraic real channels into
an owned quantitative `OrbitSeparation` (trying fast direct state sampling first, falling back
to `Sidecar.compareOrder`). -/
def separationOfDistinct {x y : CoherentNamed}
    (xOwner : Sidecar x) (yOwner : Sidecar y)
    (xReal : NamedEquivalent x.name x.conj.name) (yReal : NamedEquivalent y.name y.conj.name)
    (distinct : ¬ Nonempty (NamedEquivalent x.name y.name)) :
    OrbitSeparation x y :=
  match Itinerary.trySeparateReal x y 12 0 with
  | some (.inl lt) => OrbitSeparation.ofForward lt
  | some (.inr gt) => OrbitSeparation.ofReverse gt
  | none =>
    match (Sidecar.compareOrder xOwner yOwner xReal yReal).order with
    | .inl eq => False.elim (distinct ⟨eq⟩)
    | .inr (.inl lt) => OrbitSeparation.ofForward lt
    | .inr (.inr gt) => OrbitSeparation.ofReverse gt

/-- Splitting an iteration count of `iterateChannel` into two sequential stages. -/
private theorem iterateChannel_add (polynomial : CoefficientPolynomial) :
    (first last : Nat) → (item : CoherentNamed) →
    iterateChannel polynomial (first + last) item =
      iterateChannel polynomial last (iterateChannel polynomial first item)
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | first + 1, last, item => by
    rw [Nat.succ_add]
    exact iterateChannel_add polynomial first last (output polynomial item)

/-- A strict real order excludes operational equivalence. -/
private theorem strict_not_equiv {x y : CoherentNamed} (lt : Strict x y)
    (eq : NamedEquivalent x.name y.name) : False :=
  (lt.replaceSecond eq.symm).2.val.false_of_self

/-- A point weakly below `b` and weakly above `b` is operationally equivalent to `b`. -/
private def equiv_of_weak_antisymm {x b : CoherentNamed}
    (xOwner : Sidecar x) (bOwner : Sidecar b)
    (xReal : NamedEquivalent x.name x.conj.name) (bReal : NamedEquivalent b.name b.conj.name)
    (lo : Weak b x) (hi : Weak x b) : NamedEquivalent x.name b.name :=
  match (Sidecar.compareOrder xOwner bOwner xReal bReal).order with
  | .inl eq => eq
  | .inr (.inl xLtB) =>
    False.elim (match lo with
      | .inl bLtX => Strict.not_reverse bLtX ⟨xLtB⟩
      | .inr eq => strict_not_equiv xLtB eq.symm)
  | .inr (.inr bLtX) =>
    False.elim (match hi with
      | .inl xLtB => Strict.not_reverse xLtB ⟨bLtX⟩
      | .inr eq => strict_not_equiv bLtX eq.symm)

/-- Contradiction from `x ≤ a < b ≤ x`. -/
private theorem disjoint_contradiction {x y a b : CoherentNamed}
    (xy : NamedEquivalent x.name y.name)
    (xLeA : Weak x a) (aLtB : Strict a b) (bLeY : Weak b y) : False := by
  have aLtY : Strict a y := match bLeY with
    | .inl bLtY => aLtB.trans bLtY
    | .inr bEqY => (aLtB.replaceSecond bEqY).2.val
  have xLtY : Strict x y := match xLeA with
    | .inl xLtA => xLtA.trans aLtY
    | .inr xEqA => (aLtY.replaceFirst xEqA.symm).2.val
  exact strict_not_equiv xLtY xy

/-- Contradiction from `x` strictly outside `[lo, hi]` while weakly inside `[lo, hi]`. -/
private theorem outside_region_contradiction {x lo hi : CoherentNamed}
    (inside : Weak lo x × Weak x hi) (outside : Strict x lo ⊕ Strict hi x) : False := by
  match outside with
  | .inl xLtLo =>
    match inside.1 with
    | .inl loLtX => exact Strict.not_reverse loLtX ⟨xLtLo⟩
    | .inr loEqX => exact strict_not_equiv xLtLo loEqX.symm
  | .inr hiLtX =>
    match inside.2 with
    | .inl xLtHi => exact Strict.not_reverse xLtHi ⟨hiLtX⟩
    | .inr xEqHi => exact strict_not_equiv hiLtX xEqHi.symm

set_option genInjectivity false in
/-- Constructive certificate ruling out an earlier return `x_0 ≃ x_s` (`1 ≤ s < n`) for an
admissible cycle `cyc` of length `n`.

Three independent mechanisms are supported:
1. `nonAdjacent`: some step `j` places `word j` and `word ((j + s) % n)` in non-adjacent
   (hence strictly disjoint) partition regions.
2. `sharedVertex`: some step `j` places `word j` and `word ((j + s) % n)` in adjacent
   regions sharing vertex `p_b`, and `P^[r](p_b)` exits `region (word ((j + r) % n))`
   strictly at some iterate `r`.
3. `custom`: any direct constructive refutation of `base ≃ P^[s](base)` from the return
   identity and region bounds.
-/
inductive ShiftExclusion {polynomial : CoefficientPolynomial} {k n : Nat} {pos : 0 < n}
    {partition : OrderedPartition k} {graph : MarkovGraph polynomial partition}
    (cyc : AdmissibleCycle graph n pos) (s : Nat) : Type 2 where
  /-- Non-adjacent regions at step `j` and `(j + s) % n` are strictly disjoint. -/
  | nonAdjacent (j : Fin n)
      (far : (cyc.word j).val + 1 < (cyc.word (shiftCyclic pos j s)).val ∨
             (cyc.word (shiftCyclic pos j s)).val + 1 < (cyc.word j).val) :
      ShiftExclusion cyc s
  /-- Adjacent regions at step `j` and `(j + s) % n` share vertex `b`, whose `r`-th iterate
  strictly exits `region (word ((j + r) % n))`. -/
  | sharedVertex (j : Fin n) (b : Fin (k + 1))
      (adjacent : ((cyc.word j).val + 1 = b.val ∧ (cyc.word (shiftCyclic pos j s)).val = b.val) ∨
                  ((cyc.word (shiftCyclic pos j s)).val + 1 = b.val ∧ (cyc.word j).val = b.val))
      (r : Nat)
      (exits : Strict (iterateChannel polynomial r (partition.points b))
                 (partition.region (cyc.word (shiftCyclic pos j r))).left ⊕
               Strict (partition.region (cyc.word (shiftCyclic pos j r))).right
                 (iterateChannel polynomial r (partition.points b))) :
      ShiftExclusion cyc s
  /-- Direct constructive refutation of `base ≃ P^[s](base)` from return and region bounds. -/
  | custom (refute : (base : CoherentNamed) → Sidecar base →
      NamedEquivalent base.name base.conj.name →
      NamedEquivalent (iterateChannel polynomial n base).name base.name →
      ((j : Fin n) →
        Weak (partition.region (cyc.word j)).left (iterateChannel polynomial j.val base) ×
        Weak (iterateChannel polynomial j.val base) (partition.region (cyc.word j)).right) →
      ¬ Nonempty (NamedEquivalent base.name (iterateChannel polynomial s base).name)) :
      ShiftExclusion cyc s

constructive_injectivity ShiftExclusion

/-- Every multiple `q * n` returns operationally to `base` when `P^[n](base) ≃ base`. -/
private def iterate_mul_returns {polynomial : CoefficientPolynomial} {n : Nat}
    {base : CoherentNamed} (returns : NamedEquivalent (iterateChannel polynomial n base).name base.name) :
    (q : Nat) → NamedEquivalent (iterateChannel polynomial (q * n) base).name base.name
  | 0 => by
    have h0 : 0 * n = 0 := Nat.zero_mul n
    rw [h0]
    exact NamedEquivalent.refl base.name
  | q + 1 => by
    have hMul : (q + 1) * n = n + q * n := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hMul, iterateChannel_add]
    exact (Itinerary.iterate_congr polynomial (q * n) returns).trans (iterate_mul_returns returns q)

/-- All-time reduction modulo `n`: `P^[m](base) ≃ P^[m % n](base)`. -/
private def iterate_mod_returns {polynomial : CoefficientPolynomial} {n : Nat}
    {base : CoherentNamed} (returns : NamedEquivalent (iterateChannel polynomial n base).name base.name)
    (m : Nat) :
    NamedEquivalent (iterateChannel polynomial m base).name
      (iterateChannel polynomial (m % n) base).name := by
  have hDiv : (m / n) * n + m % n = m := by
    rw [Nat.add_comm, Nat.mul_comm]
    exact Data.Nat.Division.mod_add_div m n
  have hEq : iterateChannel polynomial m base =
      iterateChannel polynomial (m % n) (iterateChannel polynomial ((m / n) * n) base) :=
    calc iterateChannel polynomial m base
        = iterateChannel polynomial ((m / n) * n + m % n) base :=
            congrArg (fun c => iterateChannel polynomial c base) hDiv.symm
      _ = iterateChannel polynomial (m % n) (iterateChannel polynomial ((m / n) * n) base) :=
            iterateChannel_add polynomial ((m / n) * n) (m % n) base
  exact hEq.symm ▸ Itinerary.iterate_congr polynomial (m % n) (iterate_mul_returns returns (m / n))

/-- A `ShiftExclusion cyc s` refutes operational equivalence `base ≃ P^[s](base)`. -/
theorem ShiftExclusion.refute {polynomial : CoefficientPolynomial} {k n : Nat} {pos : 0 < n}
    {partition : OrderedPartition k} {graph : MarkovGraph polynomial partition}
    {cyc : AdmissibleCycle graph n pos} {s : Nat}
    (excl : ShiftExclusion cyc s)
    {base : CoherentNamed} (baseOwner : Sidecar base)
    (baseReal : NamedEquivalent base.name base.conj.name)
    (returns : NamedEquivalent (iterateChannel polynomial n base).name base.name)
    (inRegion : (j : Fin n) →
      Weak (partition.region (cyc.word j)).left (iterateChannel polynomial j.val base) ×
      Weak (iterateChannel polynomial j.val base) (partition.region (cyc.word j)).right) :
    ¬ Nonempty (NamedEquivalent base.name (iterateChannel polynomial s base).name) := by
  match excl with
  | .custom fn => exact fn base baseOwner baseReal returns inRegion
  | .nonAdjacent j far =>
    intro ⟨baseEqS⟩
    have hShiftEq : NamedEquivalent (iterateChannel polynomial j.val base).name
        (iterateChannel polynomial (shiftCyclic pos j s).val base).name := by
      have h1 := Itinerary.iterate_congr polynomial j.val baseEqS
      have h2 : iterateChannel polynomial j.val (iterateChannel polynomial s base) =
          iterateChannel polynomial (s + j.val) base :=
        (iterateChannel_add polynomial s j.val base).symm
      have hComm : s + j.val = j.val + s := Nat.add_comm s j.val
      have h3 := iterate_mod_returns returns (j.val + s)
      exact h1.trans ((hComm ▸ h2) ▸ h3)
    have bJ := inRegion j
    have bJS := inRegion (shiftCyclic pos j s)
    cases far with
    | inl hFar =>
      exact disjoint_contradiction hShiftEq bJ.2 (partition.nonAdjacentStrict hFar) bJS.1
    | inr hFar =>
      exact disjoint_contradiction hShiftEq.symm bJS.2 (partition.nonAdjacentStrict hFar) bJ.1
  | .sharedVertex j b adjacent r exits =>
    intro ⟨baseEqS⟩
    have hShiftEq : NamedEquivalent (iterateChannel polynomial j.val base).name
        (iterateChannel polynomial (shiftCyclic pos j s).val base).name := by
      have h1 := Itinerary.iterate_congr polynomial j.val baseEqS
      have h2 : iterateChannel polynomial j.val (iterateChannel polynomial s base) =
          iterateChannel polynomial (s + j.val) base :=
        (iterateChannel_add polynomial s j.val base).symm
      have hComm : s + j.val = j.val + s := Nat.add_comm s j.val
      have h3 := iterate_mod_returns returns (j.val + s)
      exact h1.trans ((hComm ▸ h2) ▸ h3)
    have bJ := inRegion j
    have bJS := inRegion (shiftCyclic pos j s)
    have hXJeqB : NamedEquivalent (iterateChannel polynomial j.val base).name (partition.points b).name := by
      let xjOwner := iterateSidecar polynomial j.val baseOwner
      let xjReal := iterateReal polynomial j.val baseReal
      if hAdj : (cyc.word j).val + 1 = b.val ∧ (cyc.word (shiftCyclic pos j s)).val = b.val then
        have hRightB : (partition.region (cyc.word j)).right = partition.points b :=
          congrArg partition.points (Fin.ext hAdj.1)
        have hLeftB : (partition.region (cyc.word (shiftCyclic pos j s))).left = partition.points b :=
          congrArg partition.points (Fin.ext hAdj.2)
        have hHi : Weak (iterateChannel polynomial j.val base) (partition.points b) := hRightB ▸ bJ.2
        have hLoRaw : Weak (partition.points b) (iterateChannel polynomial (shiftCyclic pos j s).val base) :=
          hLeftB ▸ bJS.1
        have hLo : Weak (partition.points b) (iterateChannel polynomial j.val base) :=
          match hLoRaw with
          | .inl lt => .inl (lt.replaceSecond hShiftEq.symm).2.val
          | .inr eq => .inr (eq.trans hShiftEq.symm)
        exact equiv_of_weak_antisymm xjOwner (partition.owners b) xjReal (partition.reals b) hLo hHi
      else
        have hAdj' : (cyc.word (shiftCyclic pos j s)).val + 1 = b.val ∧ (cyc.word j).val = b.val :=
          match adjacent with
          | .inl h => False.elim (hAdj h)
          | .inr h => h
        have hRightB : (partition.region (cyc.word (shiftCyclic pos j s))).right = partition.points b :=
          congrArg partition.points (Fin.ext hAdj'.1)
        have hLeftB : (partition.region (cyc.word j)).left = partition.points b :=
          congrArg partition.points (Fin.ext hAdj'.2)
        have hLo : Weak (partition.points b) (iterateChannel polynomial j.val base) := hLeftB ▸ bJ.1
        have hHiRaw : Weak (iterateChannel polynomial (shiftCyclic pos j s).val base) (partition.points b) :=
          hRightB ▸ bJS.2
        have hHi : Weak (iterateChannel polynomial j.val base) (partition.points b) :=
          match hHiRaw with
          | .inl lt => .inl (lt.replaceFirst hShiftEq.symm).2.val
          | .inr eq => .inr (hShiftEq.trans eq)
        exact equiv_of_weak_antisymm xjOwner (partition.owners b) xjReal (partition.reals b) hLo hHi
    have hIterB : NamedEquivalent
        (iterateChannel polynomial (shiftCyclic pos j r).val base).name
        (iterateChannel polynomial r (partition.points b)).name := by
      have h1 := Itinerary.iterate_congr polynomial r hXJeqB
      have h2 : iterateChannel polynomial r (iterateChannel polynomial j.val base) =
          iterateChannel polynomial (j.val + r) base :=
        (iterateChannel_add polynomial j.val r base).symm
      have h3 := iterate_mod_returns returns (j.val + r)
      exact (h3.symm.trans (h2 ▸ h1))
    have bJR := inRegion (shiftCyclic pos j r)
    have hOutTransported :
        Strict (iterateChannel polynomial (shiftCyclic pos j r).val base)
          (partition.region (cyc.word (shiftCyclic pos j r))).left ⊕
        Strict (partition.region (cyc.word (shiftCyclic pos j r))).right
          (iterateChannel polynomial (shiftCyclic pos j r).val base) :=
      match exits with
      | .inl lt => .inl (lt.replaceFirst hIterB.symm).2.val
      | .inr gt => .inr (gt.replaceSecond hIterB.symm).2.val
    exact outside_region_contradiction bJR hOutTransported

set_option genInjectivity false in
/-- Return equivalence, Markov region bounds and earlier-iterate separations for a realized orbit. -/
structure MarkovOrbitDynamics {polynomial : CoefficientPolynomial} {k n : Nat} {pos : 0 < n}
    {partition : OrderedPartition k} {graph : MarkovGraph polynomial partition}
    (cyc : AdmissibleCycle graph n pos) (base : CoherentNamed)
    (orbit : Horner.Orbit (gaussianTable polynomial) base n) : Type 2 where
  /-- Operational return identity `P^[n](x_0) ≃ x_0`. -/
  iterateReturns : NamedEquivalent (iterateChannel polynomial n base).name base.name
  /-- Certified per-step Markov region membership `x_j ∈ region (cyc.word j)` for `0 ≤ j < n`. -/
  regionBounds : (j : Fin n) →
    Weak (partition.region (cyc.word j)).left (orbit.read j.castSucc) ×
    Weak (orbit.read j.castSucc) (partition.region (cyc.word j)).right
  /-- Owned positive rational separation between `x_0` and every earlier iterate `1 ≤ s < n`. -/
  earlierSeparation : (s : Nat) → (1 ≤ s) → (s < n) →
    OrbitSeparation base (iterateChannel polynomial s base)

set_option genInjectivity false in
/-- Table-identity, nonvanishing and Horner-orbit laws for a realized Markov orbit. -/
structure MarkovOrbitLaws (polynomial : CoefficientPolynomial) (n : Nat)
    (table : ReturnTable polynomial n) (base : CoherentNamed)
    (orbit : Horner.Orbit (gaussianTable polynomial) base n) : Prop where
  /-- The retained table is `returnTable polynomial n`. -/
  table_eq : table = returnTable polynomial n
  /-- Nonzero certificate for `Q_n`. -/
  tableNonzero : table.dense.isZero = false
  /-- The orbit is the literal Horner evaluation chain from `base`. -/
  orbit_eq : orbit = Horner.orbit (gaussianTable polynomial) base n

set_option genInjectivity false in
/-- Certified exact-period orbit realized from an admissible cycle of a finite `MarkovGraph`. -/
structure MarkovOrbit {polynomial : CoefficientPolynomial} {k n : Nat} {pos : 0 < n}
    {partition : OrderedPartition k} {graph : MarkovGraph polynomial partition}
    (cyc : AdmissibleCycle graph n pos) (request rootRequest : Option Rational := none) : Type 2 where
  /-- The cached return polynomial table `Q_n = P^[n] - X`. -/
  table : ReturnTable polynomial n
  /-- The periodic base channel `x_0`. -/
  base : CoherentNamed
  /-- Retained algebraic admission for `x_0`. -/
  admission : BaseAdmission table base
  /-- Operational realness of `x_0`. -/
  baseReal : NamedEquivalent base.name base.conj.name
  /-- The actual `n`-step Horner orbit `x_0, ..., x_n`. -/
  orbit : Horner.Orbit (gaussianTable polynomial) base n
  /-- Return equivalence, Markov region bounds and earlier-iterate separations for this orbit. -/
  dynamics : MarkovOrbitDynamics cyc base orbit
  /-- Table-identity, nonvanishing and Horner-orbit laws for this orbit. -/
  laws : MarkovOrbitLaws polynomial n table base orbit

constructive_injectivity MarkovOrbit

namespace MarkovOrbit

variable {polynomial : CoefficientPolynomial} {k n : Nat} {pos : 0 < n}
variable {partition : OrderedPartition k} {graph : MarkovGraph polynomial partition}
variable {cyc : AdmissibleCycle graph n pos} {request rootRequest : Option Rational}

/-- The retained table is `returnTable polynomial n`. -/
theorem table_eq (orb : MarkovOrbit cyc request rootRequest) :
    orb.table = returnTable polynomial n :=
  orb.laws.table_eq

/-- Nonzero certificate for `Q_n`. -/
theorem tableNonzero (orb : MarkovOrbit cyc request rootRequest) :
    orb.table.dense.isZero = false :=
  orb.laws.tableNonzero

/-- The orbit is the literal Horner evaluation chain from `base`. -/
theorem orbit_eq (orb : MarkovOrbit cyc request rootRequest) :
    orb.orbit = Horner.orbit (gaussianTable polynomial) orb.base n :=
  orb.laws.orbit_eq

/-- Operational return identity `P^[n](x_0) ≃ x_0`. -/
abbrev iterateReturns (orb : MarkovOrbit cyc request rootRequest) :
    NamedEquivalent (iterateChannel polynomial n orb.base).name orb.base.name :=
  orb.dynamics.iterateReturns

/-- Certified per-step Markov region membership `x_j ∈ region (cyc.word j)` for `0 ≤ j < n`. -/
abbrev regionBounds (orb : MarkovOrbit cyc request rootRequest) :
    (j : Fin n) →
      Weak (partition.region (cyc.word j)).left (orb.orbit.read j.castSucc) ×
      Weak (orb.orbit.read j.castSucc) (partition.region (cyc.word j)).right :=
  orb.dynamics.regionBounds

/-- Owned positive rational separation between `x_0` and every earlier iterate `1 ≤ s < n`. -/
abbrev earlierSeparation (orb : MarkovOrbit cyc request rootRequest) :
    (s : Nat) → (1 ≤ s) → (s < n) →
      OrbitSeparation orb.base (iterateChannel polynomial s orb.base) :=
  orb.dynamics.earlierSeparation

/-- Read the actual algebraic sidecar of `x_0`. -/
def baseOwner (orb : MarkovOrbit cyc request rootRequest) : Sidecar orb.base :=
  orb.admission.owner

/-- Read the operational `Q_n`-zero certificate of `x_0`. -/
def equation (orb : MarkovOrbit cyc request rootRequest) :
    NamedEquivalent (Horner.polynomialEval orb.table.gaussian orb.base).name
      (CoherentNamed.Coherence.exact 0).name :=
  orb.admission.equation

/-- Read operational return equivalence directly on the orbit endpoints `x_n ≃ x_0`. -/
def returns (orb : MarkovOrbit cyc request rootRequest) :
    NamedEquivalent (orb.orbit.read ⟨n, Nat.lt_succ_self n⟩).name
      (orb.orbit.read ⟨0, Nat.zero_lt_succ n⟩).name := by
  have endEq := orb.orbit.read_eq_iterate ⟨n, Nat.lt_succ_self n⟩
  have startEq := orb.orbit.read_zero
  rw [endEq, startEq]
  exact orb.iterateReturns

/-- Every orbit coordinate `0 ≤ j ≤ n` is operationally real. -/
def coordinateReal (orb : MarkovOrbit cyc request rootRequest) (position : Fin (n + 1)) :
    NamedEquivalent (orb.orbit.read position).name (orb.orbit.read position).conj.name :=
  orbitCoordinateReal polynomial orb.orbit orb.baseReal position

/-- Transport a weak `[lo, hi]` pair across an operational equivalence. -/
private def weakBoundsTransport {lo hi x y : CoherentNamed}
    (hLo : Weak lo x) (hHi : Weak x hi) (eq : NamedEquivalent y.name x.name) :
    Weak lo y × Weak y hi :=
  ⟨match hLo with | .inl lt => .inl (lt.replaceSecond eq.symm).2.val | .inr e => .inr (e.trans eq.symm),
   match hHi with | .inl lt => .inl (lt.replaceFirst eq.symm).2.val | .inr e => .inr (eq.trans e)⟩

/-- Every orbit coordinate `0 ≤ j ≤ n` lies weakly inside the partition convex hull `[p_0, p_k]`. -/
def hullBounds (orb : MarkovOrbit cyc request rootRequest) (position : Fin (n + 1)) :
    Weak partition.hullLower (orb.orbit.read position) ×
    Weak (orb.orbit.read position) partition.hullUpper := by
  let inHullFin : (j : Fin n) →
      Weak partition.hullLower (orb.orbit.read j.castSucc) ×
      Weak (orb.orbit.read j.castSucc) partition.hullUpper := fun j =>
    let rHull := partition.regionInHull (cyc.word j)
    let rBnd := orb.regionBounds j
    ⟨(WeakThenWeak.build rHull.1 rBnd.1).bound, (WeakThenWeak.build rBnd.2 rHull.2).bound⟩
  if hLt : position.val < n then
    have hEq : (⟨position.val, hLt⟩ : Fin n).castSucc = position := Fin.ext rfl
    exact hEq ▸ inHullFin ⟨position.val, hLt⟩
  else
    have hEnd : position = ⟨n, Nat.lt_succ_self n⟩ :=
      Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ position.isLt) (Nat.le_of_not_lt hLt))
    have hZero := inHullFin ⟨0, pos⟩
    exact hEnd ▸ weakBoundsTransport hZero.1 hZero.2 orb.returns

/-- Owned positive rational separation between `x_0` and `x_s` for every `1 ≤ s < n`. -/
def separation (orb : MarkovOrbit cyc request rootRequest)
    (s : Nat) (sPos : 1 ≤ s) (earlier : s < n) :
    OrbitSeparation (orb.orbit.read ⟨0, Nat.zero_lt_succ n⟩)
      (orb.orbit.read ⟨s, Nat.lt_trans earlier (Nat.lt_succ_self n)⟩) := by
  rw [orb.orbit.read_zero, orb.orbit.read_eq_iterate]
  exact orb.earlierSeparation s sPos earlier

/-- Exact period: no earlier positive iterate `1 ≤ s < n` equals `x_0`. -/
theorem exactPeriod (orb : MarkovOrbit cyc request rootRequest)
    (s : Nat) (sPos : 1 ≤ s) (earlier : s < n) :
    ¬ Nonempty (NamedEquivalent (orb.orbit.read ⟨0, Nat.zero_lt_succ n⟩).name
      (orb.orbit.read ⟨s, Nat.lt_trans earlier (Nat.lt_succ_self n)⟩).name) :=
  (orb.separation s sPos earlier).distinct

/-- Operational distinctness of any two distinct orbit coordinates `0 ≤ i < j < n`. -/
theorem pairwiseDistinct (orb : MarkovOrbit cyc request rootRequest)
    (i j : Fin n) (hLt : i.val < j.val) :
    ¬ Nonempty (NamedEquivalent (orb.orbit.read i.castSucc).name (orb.orbit.read j.castSucc).name) := by
  intro ⟨eqIJ⟩
  let steps := n - j.val
  let shift := i.val + steps
  have hStepsPos : 1 ≤ steps := Nat.sub_pos_of_lt j.isLt
  have hShiftPos : 1 ≤ shift := Nat.le_trans hStepsPos (Nat.le_add_left steps i.val)
  have hShiftLt : shift < n := by omega0
  have hIterI : iterateChannel polynomial steps (orb.orbit.read i.castSucc) =
      iterateChannel polynomial shift orb.base := by
    rw [orb.orbit.read_eq_iterate]
    exact (iterateChannel_add polynomial i.val steps orb.base).symm
  have hIterJ : iterateChannel polynomial steps (orb.orbit.read j.castSucc) =
      iterateChannel polynomial n orb.base :=
    calc iterateChannel polynomial steps (orb.orbit.read j.castSucc)
        = iterateChannel polynomial steps (iterateChannel polynomial j.val orb.base) :=
            congrArg (iterateChannel polynomial steps) (orb.orbit.read_eq_iterate j.castSucc)
      _ = iterateChannel polynomial (j.val + steps) orb.base :=
            (iterateChannel_add polynomial j.val steps orb.base).symm
      _ = iterateChannel polynomial n orb.base :=
            congrArg (fun m => iterateChannel polynomial m orb.base) (Nat.add_sub_of_le j.isLt.le)
  have hEqSteps := Itinerary.iterate_congr polynomial steps eqIJ
  have hBaseEqShift : NamedEquivalent orb.base.name (iterateChannel polynomial shift orb.base).name :=
    orb.iterateReturns.symm.trans ((hIterJ ▸ hEqSteps.symm).trans (hIterI ▸ NamedEquivalent.refl _))
  exact (orb.earlierSeparation shift hShiftPos hShiftLt).distinct ⟨hBaseEqShift⟩

/-- Owned positive rational separation between ANY two distinct orbit coordinates `0 ≤ i < j < n`. -/
def pairwiseSeparation (orb : MarkovOrbit cyc request rootRequest)
    (i j : Fin n) (hLt : i.val < j.val) :
    OrbitSeparation (orb.orbit.read i.castSucc) (orb.orbit.read j.castSucc) := by
  let ownI : Sidecar (orb.orbit.read i.castSucc) :=
    (orb.orbit.read_eq_iterate i.castSucc).symm ▸ iterateSidecar polynomial i.val orb.baseOwner
  let ownJ : Sidecar (orb.orbit.read j.castSucc) :=
    (orb.orbit.read_eq_iterate j.castSucc).symm ▸ iterateSidecar polynomial j.val orb.baseOwner
  exact separationOfDistinct ownI ownJ (orb.coordinateReal i.castSucc) (orb.coordinateReal j.castSucc)
    (orb.pairwiseDistinct i j hLt)

/-- Operational periodicity: shifting any iterate index by `n` yields an equivalent channel. -/
def iterate_add_period (orb : MarkovOrbit cyc request rootRequest) (m : Nat) :
    NamedEquivalent (iterateChannel polynomial (m + n) orb.base).name
      (iterateChannel polynomial m orb.base).name := by
  have hEq : iterateChannel polynomial (m + n) orb.base =
      iterateChannel polynomial m (iterateChannel polynomial n orb.base) := by
    rw [Nat.add_comm m n]
    exact iterateChannel_add polynomial n m orb.base
  exact hEq.symm ▸ Itinerary.iterate_congr polynomial m orb.iterateReturns

/-- All-time periodicity: `P^[m](x_0) ≃ P^[m % n](x_0)` for every `m : Nat`. -/
def iterate_mod_period (orb : MarkovOrbit cyc request rootRequest) (m : Nat) :
    NamedEquivalent (iterateChannel polynomial m orb.base).name
      (iterateChannel polynomial (m % n) orb.base).name :=
  iterate_mod_returns orb.iterateReturns m

/-- Minimal-period divisibility: any iterate `m` returning to `x_0` is a multiple of `n`. -/
theorem period_dvd_of_returns (orb : MarkovOrbit cyc request rootRequest) (m : Nat)
    (returnsAtM : NamedEquivalent (iterateChannel polynomial m orb.base).name orb.base.name) :
    n ∣ m := by
  cases hRem : m % n with
  | zero =>
    refine ⟨m / n, ?_⟩
    have hEq := Data.Nat.Division.mod_add_div m n
    rw [hRem, Nat.zero_add] at hEq
    exact hEq.symm
  | succ r =>
    have hLt : r + 1 < n := hRem ▸ Nat.mod_lt m pos
    have hRetR : NamedEquivalent (iterateChannel polynomial (r + 1) orb.base).name orb.base.name :=
      (hRem ▸ orb.iterate_mod_period m).symm.trans returnsAtM
    have hSep := orb.earlierSeparation (r + 1) (Nat.succ_le_succ (Nat.zero_le r)) hLt
    exact False.elim (hSep.distinct ⟨hRetR.symm⟩)

end MarkovOrbit

/-- Realize any admissible cycle of a finite `MarkovGraph` as a certified exact-period
`MarkovOrbit`, given a positive-degree witness for `Q_n = P^[n] - X` and shift exclusions
ruling out all proper periods `1 ≤ s < n`. -/
def realizeCycle {polynomial : CoefficientPolynomial} {k n : Nat} {pos : 0 < n}
    {partition : OrderedPartition k} (graph : MarkovGraph polynomial partition)
    (cyc : AdmissibleCycle graph n pos)
    (degPos : 0 < (returnTable polynomial n).gaussian.natDegree)
    (exclusions : (s : Nat) → (1 ≤ s) → (s < n) → ShiftExclusion cyc s)
    (request rootRequest : Option Rational := none) :
    MarkovOrbit cyc request rootRequest := by
  let inner := (partition.region (cyc.toPath ⟨n, Nat.lt_succ_self n⟩)).full
  let chain := PathPullback.build graph request n cyc.toPath cyc.toPath_valid inner
  let selected := SelectedReturnSite.selectOfDegPos chain.interval degPos rootRequest
    (fun _ => PathPullback.cycleReturnBounds cyc chain)
  let orbit := Horner.orbit (gaussianTable polynomial) selected.channel n
  have tableNz : selected.table.dense.isZero = false := by
    have hDegDense : 0 < selected.table.dense.natDegree := by
      have hDeg : 0 < selected.table.gaussian.natDegree := selected.table_eq.symm ▸ degPos
      rw [selected.table.gaussian_eq, Map.Gaussian.gaussianPolynomial_natDegree] at hDeg
      exact hDeg
    by_cases hD : selected.table.dense.isZero = true
    · have hZeroDeg : selected.table.dense.natDegree = 0 := by
        unfold Dense.Basic.DensePolynomial.natDegree Dense.Basic.DensePolynomial.degreeCount
        have hNorm := Dense.Basic.DensePolynomial.normalize_eq_zero_of_isZero hD
        rw [hNorm]
        rfl
      rw [hZeroDeg] at hDegDense
      exact False.elim (Nat.lt_irrefl 0 hDegDense)
    · cases hB : selected.table.dense.isZero
      · rfl
      · exact False.elim (hD hB)
  let inRegionIter : (j : Fin n) →
      Weak (partition.region (cyc.word j)).left (iterateChannel polynomial j.val selected.channel) ×
      Weak (iterateChannel polynomial j.val selected.channel) (partition.region (cyc.word j)).right := fun j => by
    have hBnd := chain.visitBounds selected.point j.castSucc
    have hPath : cyc.toPath j.castSucc = cyc.word j := by
      unfold AdmissibleCycle.toPath
      simp only [Fin.val_castSucc]
      rw [dite_eq_left j.isLt]
    rw [selected.point_channel, hPath] at hBnd
    exact hBnd
  let regBounds : (j : Fin n) →
      Weak (partition.region (cyc.word j)).left (orbit.read j.castSucc) ×
      Weak (orbit.read j.castSucc) (partition.region (cyc.word j)).right := fun j => by
    rw [orbit.read_eq_iterate]
    exact inRegionIter j
  let earlierSep : (s : Nat) → (1 ≤ s) → (s < n) →
      OrbitSeparation selected.channel (iterateChannel polynomial s selected.channel) := fun s sPos sLt =>
    let distinct := (exclusions s sPos sLt).refute selected.admitted.owner selected.real
      selected.returns inRegionIter
    separationOfDistinct selected.admitted.owner (iterateSidecar polynomial s selected.admitted.owner)
      selected.real (iterateReal polynomial s selected.real) distinct
  exact
    { table := selected.table
      base := selected.channel
      admission := BaseAdmission.ofReturnAdmission selected.admitted
      baseReal := selected.real
      orbit := orbit
      dynamics :=
        { iterateReturns := selected.returns
          regionBounds := regBounds
          earlierSeparation := earlierSep }
      laws :=
        { table_eq := selected.table_eq
          tableNonzero := tableNz
          orbit_eq := rfl } }

/-- Convenience wrapper for `realizeCycle` when `2 ≤ natDegree P` (automatically certifying
`0 < (returnTable polynomial n).gaussian.natDegree`). -/
def realizeCycleOfDegree {polynomial : CoefficientPolynomial} {k n : Nat} {pos : 0 < n}
    {partition : OrderedPartition k} (graph : MarkovGraph polynomial partition)
    (cyc : AdmissibleCycle graph n pos)
    (degree : 2 ≤ (Ascending.ofAscending polynomial).natDegree)
    (exclusions : (s : Nat) → (1 ≤ s) → (s < n) → ShiftExclusion cyc s)
    (request rootRequest : Option Rational := none) :
    MarkovOrbit cyc request rootRequest := by
  have degPos : 0 < (returnTable polynomial n).gaussian.natDegree := by
    let table := returnTable polynomial n
    rw [table.gaussian_eq, Map.Gaussian.gaussianPolynomial_natDegree, table.dense_eq, table.ascending_eq,
      ofAscending_returnAscending, (Degree.returnPolynomial_leading polynomial degree n pos).degree_eq]
    exact Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) degree)
  exact realizeCycle graph cyc degPos exclusions request rootRequest

end Purelib.Dynamics.Interval.Markov
end
