module

public import Purelib.Dynamics.Interval.Input
public import Purelib.Dynamics.Interval.PeriodOne
public import Purelib.Dynamics.Interval.DirectThree
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Interval
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Data.Nat.Division
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Total constructive period-three theorem and strengthened periodic-orbit contract

For every validated `Input` (requiring only a rational polynomial `P` and a
real algebraic three-cycle `first → second → third → first` with `firstReal`
and `first ≠ second`, with no interval self-map hypothesis) and every positive
period `n`, `PeriodThree.construct` produces a `PeriodicOrbit` satisfying:
1. Original input, requested period, authenticated symbolic itinerary, certified
   per-step region membership (`coordinateInRegion`), and construction evidence.
2. Computed `Q_n = P^[n] - X`, nonzero certificate, actual algebraic admission
   (`realIsolated`, `isolated`, or `cycleOwner` for direct `n = 3` reuse), and
   operational `Q_n`-zero certificate.
3. Actual Horner evaluation chain `x_0, ..., x_n`, return identity `x_n ≃ x_0`,
   all-time periodicity `P^[k](x_0) ≃ P^[k % n](x_0)`, and minimal-period
   divisibility `P^[m](x_0) ≃ x_0 → n ∣ m`.
4. Realness and tight containment inside the three-cycle convex hull
   `[hullLower, hullUpper]` (plus transport `coordinateBoundsIn` to any
   enclosing rational interval `[L, U]`).
5. Owned positive rational separation certificates between `x_0` and every
   earlier iterate `x_k` (`1 ≤ k < n`), strengthened to full pairwise
   constructive separation `pairwiseSeparation` for all `0 ≤ i < j < n`.
6. Persistent CCL refinement cursors (attached in `Persistent.lean`).
-/

public section
namespace Purelib.Dynamics.Interval

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.Dynamics.Interval.Itinerary
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic (NonzeroResult)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index.NonzeroResult (RootIndex)
open Purelib.RootIsolation.Real (RealBank)

set_option genInjectivity false in
/-- Algebraic admission of the periodic base channel for `Q_period = P^[period] - X`.

Newly isolated roots retain their computed root bank (`RealBank` or
`NonzeroResult`), dependent site index, admission and multiplicity. Direct
period-three reuse retains the original cycle sidecar and derived `Q_3`-zero
identity without fabricating a site index or copying a multiplicity from a
different annihilator.
-/
inductive BaseAdmission {polynomial : CoefficientPolynomial} {period : Nat}
    (table : ReturnTable polynomial period) (base : CoherentNamed) : Type 2 where
  /-- Newly isolated return-polynomial root retaining its full complex bank, site index, admission and multiplicity. -/
  | isolated (bank : NonzeroResult table.gaussian) (index : RootIndex bank)
      (admission : Admission bank index) (owner : Sidecar admission.channel)
      (channelEq : base = admission.channel) :
      BaseAdmission table base
  /-- Newly isolated return-polynomial root retaining its 1D real-axis bank, dependent site index and multiplicity. -/
  | realIsolated (bank : RealBank table.gaussian) (index : bank.SiteIndex)
      (channelEq : base = (bank.siteAt index).channel) :
      BaseAdmission table base
  /-- Reused original three-cycle owner with derived operational `Q_3`-zero certificate. -/
  | cycleOwner (owner : Sidecar base)
      (equation : NamedEquivalent (Horner.polynomialEval table.gaussian base).name (Coherence.exact 0).name) :
      BaseAdmission table base

constructive_injectivity BaseAdmission

namespace BaseAdmission

/-- Convert a retained `ReturnAdmission` into the public `BaseAdmission` view. -/
def ofReturnAdmission {polynomial : CoefficientPolynomial} {period : Nat}
    {table : ReturnTable polynomial period} (admitted : ReturnAdmission table) :
    BaseAdmission table admitted.channel :=
  match admitted with
  | .full bank index adm _ own _ => .isolated bank index adm own rfl
  | .real bank index => .realIsolated bank index rfl

/-- Read the actual algebraic sidecar of the periodic base channel. -/
def owner {polynomial : CoefficientPolynomial} {period : Nat}
    {table : ReturnTable polynomial period} {base : CoherentNamed}
    (admitted : BaseAdmission table base) : Sidecar base :=
  match admitted with
  | .isolated _ _ _ own channelEq => channelEq.symm ▸ own
  | .realIsolated bank index channelEq => channelEq.symm ▸ (bank.siteAt index).owner
  | .cycleOwner owner _ => owner

/-- Read the operational `Q_period`-zero certificate of the periodic base channel. -/
def equation {polynomial : CoefficientPolynomial} {period : Nat}
    {table : ReturnTable polynomial period} {base : CoherentNamed}
    (admitted : BaseAdmission table base) :
    NamedEquivalent (Horner.polynomialEval table.gaussian base).name (Coherence.exact 0).name :=
  match admitted with
  | .isolated _ _ adm _ channelEq => channelEq.symm ▸ adm.equation
  | .realIsolated bank index channelEq => channelEq.symm ▸ (bank.siteAt index).equation
  | .cycleOwner _ eq => eq

/-- Read the exact multiplicity for newly isolated return sites (`none` for direct three-cycle reuse). -/
def multiplicity? {polynomial : CoefficientPolynomial} {period : Nat}
    {table : ReturnTable polynomial period} {base : CoherentNamed} :
    BaseAdmission table base → Option Nat
  | .isolated _ _ adm _ _ => some adm.multiplicity
  | .realIsolated bank index _ => some (bank.siteAt index).multiplicity
  | .cycleOwner _ _ => none

end BaseAdmission

set_option genInjectivity false in
/-- Construction evidence accompanying a certified periodic orbit. -/
inductive ConstructionEvidence (input : Input) (period : Nat)
    (request rootRequest : Option Rational) : Type 2 where
  /-- Period-one fixed point isolated from the `B → B` self-cover return bracket. -/
  | fixedPoint (periodEq : period = 1) (regions : CoveringRegions input)
      (result : PeriodOne input.polynomial regions.b regions.covers.bToB input.degree rootRequest) :
      ConstructionEvidence input period request rootRequest
  /-- Direct period-three orbit reusing the sorted original three-cycle (`A B B`). -/
  | directThree (periodEq : period = 3)
      (covered : ThreeCycleCover.Result input.first.owner input.second.owner input.third.owner
        input.firstReal input.secondReal input.thirdReal (gaussianTable input.polynomial)
        input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
        input.firstSecondDistinct)
      (result : DirectThree input.polynomial input.first.owner input.second.owner input.third.owner
        input.firstReal input.secondReal input.thirdReal
        input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
        input.firstSecondDistinct covered) :
      ConstructionEvidence input period request rootRequest
  /-- Newly isolated period-`(extra + 2)` root authenticated by the `A B^(extra+1)` pullback chain. -/
  | pullbackWord (extra : Nat) (periodEq : period = extra + 2) (regions : CoveringRegions input)
      (result : PeriodWord input.polynomial regions.a regions.b regions.covers.aToB regions.covers.bToA
        regions.covers.bToB input.degree regions.boundary extra request rootRequest) :
      ConstructionEvidence input period request rootRequest

constructive_injectivity ConstructionEvidence

/-- The symbolic itinerary region (`A` or `B`) at position `k < period`. -/
@[expose] def itineraryAt (period : Nat) (positive : 0 < period) (position : Fin period) :
    Itinerary.Region :=
  match period with
  | 0 => False.elim (Nat.lt_irrefl 0 positive)
  | 1 => .b
  | k + 2 => Itinerary.word (k + 1) position

/-- Operational realness propagates along every coordinate of a rational-polynomial Horner orbit. -/
def orbitCoordinateReal (polynomial : CoefficientPolynomial)
    {start : CoherentNamed} : {count : Nat} →
    (orbit : Horner.Orbit (gaussianTable polynomial) start count) →
    (startReal : NamedEquivalent start.name start.conj.name) →
    (position : Fin (count + 1)) →
    NamedEquivalent (orbit.read position).name (orbit.read position).conj.name
  | 0, .zero _, startReal, _ => startReal
  | _ + 1, .step next nextEq tail, startReal, position =>
    Fin.casesDependent
      (motive := fun idx =>
        NamedEquivalent ((Data.Function.Orbit.step next nextEq tail).read idx).name
          ((Data.Function.Orbit.step next nextEq tail).read idx).conj.name)
      startReal
      (fun later =>
        let nextReal : NamedEquivalent next.name next.conj.name :=
          nextEq.symm ▸ Horner.AlgebraicInput.RealSign.outputReal (Ascending.ofAscending polynomial) start startReal
        orbitCoordinateReal polynomial tail nextReal later)
      position

/-- Splitting an iteration count of `iterateChannel` into two sequential stages. -/
private theorem iterateChannel_add (polynomial : CoefficientPolynomial) :
    (first last : Nat) → (item : CoherentNamed) →
    iterateChannel polynomial (first + last) item =
      iterateChannel polynomial last (iterateChannel polynomial first item)
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | first + 1, last, item => by
    rw [Nat.succ_add]
    exact iterateChannel_add polynomial first last (output polynomial item)

/-- Pull strict real ordering back across `steps` iterations of a rational polynomial. -/
private def orderOfIterateStrict (polynomial : CoefficientPolynomial) :
    (steps : Nat) → {x y : CoherentNamed} →
    NamedEquivalent x.name x.conj.name → NamedEquivalent y.name y.conj.name →
    RealOrder.Strict (iterateChannel polynomial steps x) (iterateChannel polynomial steps y) →
    RealOrder.Strict x y ⊕ RealOrder.Strict y x
  | 0, _, _, _, _, lt => .inl lt
  | steps + 1, x, y, xReal, yReal, lt =>
    let oxReal := Horner.AlgebraicInput.RealSign.outputReal (Ascending.ofAscending polynomial) x xReal
    let oyReal := Horner.AlgebraicInput.RealSign.outputReal (Ascending.ofAscending polynomial) y yReal
    match orderOfIterateStrict polynomial steps oxReal oyReal lt with
    | .inl ltOut => Itinerary.orderOfImageStrict polynomial xReal yReal ltOut
    | .inr gtOut =>
      match Itinerary.orderOfImageStrict polynomial yReal xReal gtOut with
      | .inl yLtX => .inr yLtX
      | .inr xLtY => .inl xLtY

/-- Transport weak subinterval bounds `[left, right] ⊆ [outerLeft, outerRight]` to `[outerLeft, outerRight]`. -/
private def boundsInOuter {outerLeft outerRight left right point : CoherentNamed}
    (leftLower : Weak outerLeft left) (rightUpper : Weak right outerRight)
    (pointLower : Weak left point) (pointUpper : Weak point right) :
    Weak outerLeft point × Weak point outerRight :=
  ⟨(RealOrder.WeakThenWeak.build leftLower pointLower).bound,
    (RealOrder.WeakThenWeak.build pointUpper rightUpper).bound⟩

/-- Transport weak bounds across an operational channel equivalence. -/
private def weakBoundsTransport {lower upper source target : CoherentNamed}
    (lowerBound : Weak lower source) (upperBound : Weak source upper)
    (same : NamedEquivalent target.name source.name) :
    Weak lower target × Weak target upper :=
  ⟨(RealOrder.WeakThenWeak.build lowerBound (.inr same.symm)).bound,
    (RealOrder.WeakThenWeak.build (.inr same) upperBound).bound⟩

/-- Select a value indexed over `Fin 3` from three explicit cases. -/
private def threePick {first second third : CoherentNamed} {P : CoherentNamed → Type _}
    (h0 : P first) (h1 : P second) (h2 : P third) (index : Fin 3) :
    P (Sidecar.threeChannels first second third index) :=
  Fin.casesDependent
    (motive := fun i => P (Sidecar.threeChannels first second third i))
    h0
    (Fin.casesDependent
      (motive := fun i => P (Sidecar.threeChannels first second third i.succ))
      h1 (fun _ => h2)) index

set_option genInjectivity false in
/-- Defining equations and nonzeroness witnesses for the cached return table and Horner orbit. -/
structure PeriodicOrbitEquations (input : Input) (period : Nat)
    (table : ReturnTable input.polynomial period) (base : CoherentNamed)
    (orbit : Horner.Orbit (gaussianTable input.polynomial) base period) : Prop where
  /-- The return table is computed from the original polynomial and period. -/
  table_eq : table = returnTable input.polynomial period
  /-- Nonzero witness for `Q_period`. -/
  tableNonzero : table.dense.isZero = false
  /-- The orbit is computed from the original polynomial and base channel. -/
  orbit_eq : orbit = Horner.orbit (gaussianTable input.polynomial) base period

set_option genInjectivity false in
/-- Dynamical return, region-containment, and earlier-iterate separation certificates for a periodic orbit. -/
structure PeriodicOrbitCertificates (input : Input) (period : Nat) (positive : 0 < period)
    (regions : CoveringRegions input) (base : CoherentNamed)
    (orbit : Horner.Orbit (gaussianTable input.polynomial) base period) where
  /-- Operational return equivalence `P^[period](x_0) ≃ x_0`. -/
  iterateReturns : NamedEquivalent (iterateChannel input.polynomial period base).name base.name
  /-- Certified itinerary-region containment (`A` or `B`) for every coordinate `0 ≤ k < period`. -/
  regionBounds : (position : Fin period) →
    match itineraryAt period positive position with
    | .a => Weak regions.a.left (orbit.read position.castSucc) ×
            Weak (orbit.read position.castSucc) regions.a.right
    | .b => Weak regions.b.left (orbit.read position.castSucc) ×
            Weak (orbit.read position.castSucc) regions.b.right
  /-- Owned positive rational separation between `x_0` and every earlier positive iterate `1 ≤ k < period`. -/
  earlierSeparation : (index : Nat) → (1 ≤ index) → (index < period) →
    OrbitSeparation base (iterateChannel input.polynomial index base)

set_option genInjectivity false in
/-- Complete certified periodic-orbit construction for a validated input and positive period `n`. -/
structure PeriodicOrbit (input : Input) (period : Nat) (positive : 0 < period)
    (request rootRequest : Option Rational := none) where
  /-- Authenticated construction evidence (fixed point, direct three-cycle, or pullback word). -/
  evidence : ConstructionEvidence input period request rootRequest
  /-- Oriented covering regions `A`, `B`, and three-cycle convex hull `[hullLower, hullUpper]`. -/
  regions : CoveringRegions input
  /-- Cached return polynomial table `Q_period = P^[period] - X`. -/
  table : ReturnTable input.polynomial period
  /-- The selected periodic base channel `x_0`. -/
  base : CoherentNamed
  /-- Actual algebraic owner/admission and `Q_period`-zero certificate for `x_0`. -/
  admission : BaseAdmission table base
  /-- Operational realness of the base channel `x_0`. -/
  baseReal : NamedEquivalent base.name base.conj.name
  /-- Actual Horner evaluation chain `x_0, x_1, ..., x_period`. -/
  orbit : Horner.Orbit (gaussianTable input.polynomial) base period
  /-- Defining equations and nonzeroness witnesses for `table` and `orbit`. -/
  equations : PeriodicOrbitEquations input period table base orbit
  /-- Return equivalence, itinerary region bounds, and earlier-iterate separations. -/
  certificates : PeriodicOrbitCertificates input period positive regions base orbit

constructive_injectivity PeriodicOrbit

namespace PeriodicOrbit

variable {input : Input} {period : Nat} {positive : 0 < period}
variable {request rootRequest : Option Rational}

/-- Read the authenticated symbolic itinerary region at each position `0 ≤ k < period`. -/
@[expose] def itinerary (_result : PeriodicOrbit input period positive request rootRequest)
    (position : Fin period) : Itinerary.Region :=
  itineraryAt period positive position

/-- Minimum endpoint of the three-cycle convex hull. -/
@[expose] def hullLower (result : PeriodicOrbit input period positive request rootRequest) : CoherentNamed :=
  result.regions.hull.lower

/-- Maximum endpoint of the three-cycle convex hull. -/
@[expose] def hullUpper (result : PeriodicOrbit input period positive request rootRequest) : CoherentNamed :=
  result.regions.hull.upper

/-- Strict ordering `hullLower < hullUpper` of the three-cycle convex hull. -/
def hullOrder (result : PeriodicOrbit input period positive request rootRequest) :
    RealOrder.Strict result.hullLower result.hullUpper :=
  result.regions.hull.order

/-- Read the actual algebraic sidecar of the periodic base channel `x_0`. -/
def baseOwner (result : PeriodicOrbit input period positive request rootRequest) :
    Sidecar result.base :=
  result.admission.owner

/-- Read the operational `Q_period`-zero certificate for `x_0`. -/
def equation (result : PeriodicOrbit input period positive request rootRequest) :
    NamedEquivalent (Horner.polynomialEval result.table.gaussian result.base).name (Coherence.exact 0).name :=
  result.admission.equation

/-- Read operational return equivalence directly on the orbit endpoints `x_period ≃ x_0`. -/
def returns (result : PeriodicOrbit input period positive request rootRequest) :
    NamedEquivalent (result.orbit.read ⟨period, Nat.lt_succ_self period⟩).name
      (result.orbit.read ⟨0, Nat.zero_lt_succ period⟩).name := by
  have endEq : result.orbit.read ⟨period, Nat.lt_succ_self period⟩ =
      iterateChannel input.polynomial period result.base :=
    result.orbit.read_eq_iterate ⟨period, Nat.lt_succ_self period⟩
  have startEq : result.orbit.read ⟨0, Nat.zero_lt_succ period⟩ = result.base :=
    result.orbit.read_zero
  rw [endEq, startEq]
  exact result.certificates.iterateReturns

/-- Every orbit coordinate `0 ≤ j ≤ period` is operationally real. -/
def coordinateReal (result : PeriodicOrbit input period positive request rootRequest)
    (position : Fin (period + 1)) :
    NamedEquivalent (result.orbit.read position).name (result.orbit.read position).conj.name :=
  orbitCoordinateReal input.polynomial result.orbit result.baseReal position

/-- Every orbit coordinate `0 ≤ k < period` lies weakly inside the region (`A` or `B`) named by `itinerary k`. -/
def coordinateInRegion (result : PeriodicOrbit input period positive request rootRequest)
    (position : Fin period) :
    match result.itinerary position with
    | .a => Weak result.regions.a.left (result.orbit.read position.castSucc) ×
            Weak (result.orbit.read position.castSucc) result.regions.a.right
    | .b => Weak result.regions.b.left (result.orbit.read position.castSucc) ×
            Weak (result.orbit.read position.castSucc) result.regions.b.right :=
  result.certificates.regionBounds position

/-- Every orbit coordinate `0 ≤ j ≤ period` lies weakly inside the three-cycle convex hull `[hullLower, hullUpper]`. -/
def hullBounds (result : PeriodicOrbit input period positive request rootRequest)
    (position : Fin (period + 1)) :
    Weak result.hullLower (result.orbit.read position) ×
      Weak (result.orbit.read position) result.hullUpper := by
  let inHullOfFin : (pos : Fin period) →
      Weak result.hullLower (result.orbit.read pos.castSucc) ×
        Weak (result.orbit.read pos.castSucc) result.hullUpper := fun pos => by
    have hReg := result.certificates.regionBounds pos
    cases hIt : itineraryAt period positive pos with
    | a =>
      rw [hIt] at hReg
      exact boundsInOuter result.regions.hullBounds.aLower result.regions.hullBounds.aUpper hReg.1 hReg.2
    | b =>
      rw [hIt] at hReg
      exact boundsInOuter result.regions.hullBounds.bLower result.regions.hullBounds.bUpper hReg.1 hReg.2
  if hLt : position.val < period then
    have hEq : (⟨position.val, hLt⟩ : Fin period).castSucc = position := Fin.ext rfl
    exact hEq ▸ inHullOfFin ⟨position.val, hLt⟩
  else
    have hEnd : position = ⟨period, Nat.lt_succ_self period⟩ :=
      Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ position.isLt) (Nat.le_of_not_lt hLt))
    have hZero := inHullOfFin ⟨0, positive⟩
    exact hEnd ▸ weakBoundsTransport hZero.1 hZero.2 result.returns

/-- Every orbit coordinate `0 ≤ j ≤ period` lies weakly inside any rational interval `[L, U]`
enclosing the three-cycle channels (requiring no self-map range hypothesis on `[L, U]`). -/
def coordinateBoundsIn (result : PeriodicOrbit input period positive request rootRequest)
    (bounds : Rat.Interval.Bounds)
    (firstLower : IntervalSampler.LowerWeak bounds input.first.channel)
    (firstUpper : IntervalSampler.UpperWeak bounds input.first.channel)
    (secondLower : IntervalSampler.LowerWeak bounds input.second.channel)
    (secondUpper : IntervalSampler.UpperWeak bounds input.second.channel)
    (thirdLower : IntervalSampler.LowerWeak bounds input.third.channel)
    (thirdUpper : IntervalSampler.UpperWeak bounds input.third.channel)
    (position : Fin (period + 1)) :
    IntervalSampler.LowerWeak bounds (result.orbit.read position) ×
      IntervalSampler.UpperWeak bounds (result.orbit.read position) := by
  have hHullLo : IntervalSampler.LowerWeak bounds result.regions.hull.lower :=
    result.regions.hull.lower_eq.symm ▸
      threePick (P := IntervalSampler.LowerWeak bounds) firstLower secondLower thirdLower
        result.regions.hull.lowerIndex
  have hHullHi : IntervalSampler.UpperWeak bounds result.regions.hull.upper :=
    result.regions.hull.upper_eq.symm ▸
      threePick (P := IntervalSampler.UpperWeak bounds) firstUpper secondUpper thirdUpper
        result.regions.hull.upperIndex
  let inHull := result.hullBounds position
  exact ⟨(RealOrder.WeakThenWeak.build hHullLo inHull.1).bound,
    (RealOrder.WeakThenWeak.build inHull.2 hHullHi).bound⟩

/-- Owned positive rational separation between `x_0` and `x_k` for every `1 ≤ k < period`. -/
def separation (result : PeriodicOrbit input period positive request rootRequest)
    (index : Nat) (indexPos : 1 ≤ index) (earlier : index < period) :
    OrbitSeparation (result.orbit.read ⟨0, Nat.zero_lt_succ period⟩)
      (result.orbit.read ⟨index, Nat.lt_trans earlier (Nat.lt_succ_self period)⟩) := by
  have startEq : result.orbit.read ⟨0, Nat.zero_lt_succ period⟩ = result.base :=
    result.orbit.read_zero
  have posEq : result.orbit.read ⟨index, Nat.lt_trans earlier (Nat.lt_succ_self period)⟩ =
      iterateChannel input.polynomial index result.base :=
    result.orbit.read_eq_iterate ⟨index, Nat.lt_trans earlier (Nat.lt_succ_self period)⟩
  rw [startEq, posEq]
  exact result.certificates.earlierSeparation index indexPos earlier

/-- Exact period: no earlier positive orbit coordinate `x_k` (`1 ≤ k < period`) is operationally equal to `x_0`. -/
theorem exactPeriod (result : PeriodicOrbit input period positive request rootRequest)
    (index : Nat) (indexPos : 1 ≤ index) (earlier : index < period) :
    ¬ Nonempty (NamedEquivalent (result.orbit.read ⟨0, Nat.zero_lt_succ period⟩).name
      (result.orbit.read ⟨index, Nat.lt_trans earlier (Nat.lt_succ_self period)⟩).name) :=
  (result.separation index indexPos earlier).distinct

/-- Owned positive rational separation between ANY two distinct orbit coordinates `0 ≤ i < j < period`. -/
def pairwiseSeparation (result : PeriodicOrbit input period positive request rootRequest)
    (i j : Fin period) (hLt : i.val < j.val) :
    OrbitSeparation (result.orbit.read i.castSucc) (result.orbit.read j.castSucc) := by
  match Itinerary.trySeparateReal (result.orbit.read i.castSucc) (result.orbit.read j.castSucc) 12 0 with
  | some (.inl iLtJ) => exact OrbitSeparation.ofForward iLtJ
  | some (.inr jLtI) => exact OrbitSeparation.ofReverse jLtI
  | none =>
    let iReal := result.coordinateReal i.castSucc
    let jReal := result.coordinateReal j.castSucc
    let steps := period - j.val
    let shift := i.val + steps
    have hStepsPos : 1 ≤ steps := Nat.sub_pos_of_lt j.isLt
    have hShiftPos : 1 ≤ shift := Nat.le_trans hStepsPos (Nat.le_add_left steps i.val)
    have hShiftLt : shift < period := by
      have h1 : i.val + steps < j.val + steps := Nat.add_lt_add_right hLt steps
      have h2 : j.val + steps = period := Nat.add_sub_of_le j.isLt.le
      exact h2 ▸ h1
    let sep := result.certificates.earlierSeparation shift hShiftPos hShiftLt
    have hIterI : iterateChannel input.polynomial steps (result.orbit.read i.castSucc) =
        iterateChannel input.polynomial shift result.base := by
      rw [result.orbit.read_eq_iterate]
      exact (iterateChannel_add input.polynomial i.val steps result.base).symm
    have hIterJ : iterateChannel input.polynomial steps (result.orbit.read j.castSucc) =
        iterateChannel input.polynomial period result.base :=
      calc iterateChannel input.polynomial steps (result.orbit.read j.castSucc)
          = iterateChannel input.polynomial steps (iterateChannel input.polynomial j.val result.base) :=
              congrArg (iterateChannel input.polynomial steps) (result.orbit.read_eq_iterate j.castSucc)
        _ = iterateChannel input.polynomial (j.val + steps) result.base :=
              (iterateChannel_add input.polynomial j.val steps result.base).symm
        _ = iterateChannel input.polynomial period result.base :=
              congrArg (fun n => iterateChannel input.polynomial n result.base) (Nat.add_sub_of_le j.isLt.le)
    have hJEquivBase :
        NamedEquivalent (iterateChannel input.polynomial steps (result.orbit.read j.castSucc)).name result.base.name :=
      hIterJ.symm ▸ result.certificates.iterateReturns
    have hIterOrder :
        RealOrder.Strict (iterateChannel input.polynomial steps (result.orbit.read j.castSucc))
          (iterateChannel input.polynomial steps (result.orbit.read i.castSucc)) ⊕
        RealOrder.Strict (iterateChannel input.polynomial steps (result.orbit.read i.castSucc))
          (iterateChannel input.polynomial steps (result.orbit.read j.castSucc)) :=
      match sep.order with
      | .inl baseLtShift =>
        .inl (hIterI.symm ▸ (baseLtShift.replaceFirst hJEquivBase.symm).2.val)
      | .inr shiftLtBase =>
        .inr (hIterI.symm ▸ (shiftLtBase.replaceSecond hJEquivBase.symm).2.val)
    exact match hIterOrder with
      | .inl jStepLtIStep =>
        match orderOfIterateStrict input.polynomial steps jReal iReal jStepLtIStep with
        | .inl jLtI => OrbitSeparation.ofReverse jLtI
        | .inr iLtJ => OrbitSeparation.ofForward iLtJ
      | .inr iStepLtJStep =>
        match orderOfIterateStrict input.polynomial steps iReal jReal iStepLtJStep with
        | .inl iLtJ => OrbitSeparation.ofForward iLtJ
        | .inr jLtI => OrbitSeparation.ofReverse jLtI

/-- Every two distinct orbit coordinates `0 ≤ i < j < period` are operationally distinct. -/
theorem pairwiseDistinct (result : PeriodicOrbit input period positive request rootRequest)
    (i j : Fin period) (hLt : i.val < j.val) :
    ¬ Nonempty (NamedEquivalent (result.orbit.read i.castSucc).name (result.orbit.read j.castSucc).name) :=
  (result.pairwiseSeparation i j hLt).distinct

/-- Operational periodicity: shifting any iterate index by `period` yields an equivalent channel. -/
def iterate_add_period (result : PeriodicOrbit input period positive request rootRequest) (k : Nat) :
    NamedEquivalent (iterateChannel input.polynomial (k + period) result.base).name
      (iterateChannel input.polynomial k result.base).name := by
  have hEq : iterateChannel input.polynomial (k + period) result.base =
      iterateChannel input.polynomial k (iterateChannel input.polynomial period result.base) := by
    rw [Nat.add_comm k period]
    exact iterateChannel_add input.polynomial period k result.base
  exact hEq.symm ▸ Itinerary.iterate_congr input.polynomial k result.certificates.iterateReturns

/-- Every multiple `q * period` returns operationally to `result.base`. -/
private def iterate_mul_period (result : PeriodicOrbit input period positive request rootRequest) :
    (q : Nat) → NamedEquivalent (iterateChannel input.polynomial (q * period) result.base).name result.base.name
  | 0 => by
    have h0 : 0 * period = 0 := Nat.zero_mul period
    rw [h0]
    exact NamedEquivalent.refl result.base.name
  | q + 1 => by
    have hMul : (q + 1) * period = q * period + period := Nat.succ_mul q period
    rw [hMul]
    exact (result.iterate_add_period (q * period)).trans (result.iterate_mul_period q)

/-- All-time periodicity: every iterate `P^[k](x_0)` agrees operationally with `P^[k % period](x_0)`. -/
def iterate_mod_period (result : PeriodicOrbit input period positive request rootRequest) (k : Nat) :
    NamedEquivalent (iterateChannel input.polynomial k result.base).name
      (iterateChannel input.polynomial (k % period) result.base).name := by
  have hDiv : (k / period) * period + k % period = k := by
    rw [Nat.add_comm, Nat.mul_comm]
    exact Data.Nat.Division.mod_add_div k period
  have hEq : iterateChannel input.polynomial k result.base =
      iterateChannel input.polynomial (k % period)
        (iterateChannel input.polynomial ((k / period) * period) result.base) :=
    calc iterateChannel input.polynomial k result.base
        = iterateChannel input.polynomial ((k / period) * period + k % period) result.base :=
            congrArg (fun n => iterateChannel input.polynomial n result.base) hDiv.symm
      _ = iterateChannel input.polynomial (k % period)
            (iterateChannel input.polynomial ((k / period) * period) result.base) :=
            iterateChannel_add input.polynomial ((k / period) * period) (k % period) result.base
  exact hEq.symm ▸ Itinerary.iterate_congr input.polynomial (k % period) (result.iterate_mul_period (k / period))

/-- Minimal-period divisibility: any iterate `m` with `P^[m](x_0) ≃ x_0` is a multiple of `period`. -/
theorem period_dvd_of_returns (result : PeriodicOrbit input period positive request rootRequest) (m : Nat)
    (returnsAtM : NamedEquivalent (iterateChannel input.polynomial m result.base).name result.base.name) :
    period ∣ m := by
  cases hRem : m % period with
  | zero =>
    refine ⟨m / period, ?_⟩
    have hEq := Data.Nat.Division.mod_add_div m period
    rw [hRem, Nat.zero_add] at hEq
    exact hEq.symm
  | succ k =>
    have hLt : k + 1 < period := hRem ▸ Nat.mod_lt m positive
    have hRetR : NamedEquivalent (iterateChannel input.polynomial (k + 1) result.base).name result.base.name :=
      (hRem ▸ result.iterate_mod_period m).symm.trans returnsAtM
    have hSep := result.certificates.earlierSeparation (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hLt
    exact False.elim (hSep.distinct ⟨hRetR.symm⟩)

end PeriodicOrbit

/-- Nonzero witness for any retained return table of a validated input and positive period. -/
private theorem tableDenseNonzero (input : Input) (period : Nat) (positive : 0 < period)
    (table : ReturnTable input.polynomial period) : table.dense.isZero = false := by
  rw [table.dense_eq, table.ascending_eq]
  exact input.returnNonzero period positive

/-- Assemble a `PeriodicOrbit` for `period = 1` from the `B → B` self-cover. -/
def constructPeriodOne (input : Input) (request rootRequest : Option Rational := none) :
    PeriodicOrbit input 1 (by decide) request rootRequest := by
  let regions := CoveringRegions.ofInput input
  let built := PeriodOne.build input.polynomial regions.b regions.covers.bToB input.degree rootRequest
  refine
    { evidence := .fixedPoint rfl regions built
      regions := regions
      table := built.table
      base := built.channel
      admission := BaseAdmission.ofReturnAdmission built.selected.admitted
      baseReal := built.selected.real
      orbit := built.orbit
      equations :=
        { table_eq := built.selected.table_eq
          tableNonzero := tableDenseNonzero input 1 (by decide) built.table
          orbit_eq := built.orbit_eq }
      certificates :=
        { iterateReturns := built.selected.returns
          regionBounds := fun position => built.inB position.castSucc
          earlierSeparation := fun index indexPos earlier =>
            False.elim (Nat.not_lt_of_ge indexPos earlier) } }

/-- Assemble a `PeriodicOrbit` for `period = 3` by reusing the sorted original three-cycle directly. -/
def constructDirectThree (input : Input) (request rootRequest : Option Rational := none) :
    PeriodicOrbit input 3 (by decide) request rootRequest := by
  let covered := input.cover
  let regions := CoveringRegions.ofCover input covered
  let built := DirectThree.build input.polynomial input.first.owner input.second.owner input.third.owner
    input.firstReal input.secondReal input.thirdReal
    input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
    input.firstSecondDistinct covered
  have regBounds : (position : Fin 3) →
      match itineraryAt 3 (by decide) position with
      | .a => Weak regions.a.left (built.ret.orbit.read position.castSucc) ×
              Weak (built.ret.orbit.read position.castSucc) regions.a.right
      | .b => Weak regions.b.left (built.ret.orbit.read position.castSucc) ×
              Weak (built.ret.orbit.read position.castSucc) regions.b.right := fun position => by
    let sorted := covered.sorted
    let low := Sidecar.threeChannels input.first.channel input.second.channel input.third.channel sorted.lower
    let mid := Sidecar.threeChannels input.first.channel input.second.channel input.third.channel sorted.middle
    let hi := Sidecar.threeChannels input.first.channel input.second.channel input.third.channel sorted.upper
    have hBase0 : built.ret.orbit.read ⟨0, by decide⟩ = built.base := built.ret.orbit.read_zero
    have hBase1 : built.ret.orbit.read ⟨1, by decide⟩ = iterateChannel input.polynomial 1 built.base :=
      built.ret.orbit.read_eq_iterate ⟨1, by decide⟩
    have hBase2 : built.ret.orbit.read ⟨2, by decide⟩ = iterateChannel input.polynomial 2 built.base :=
      built.ret.orbit.read_eq_iterate ⟨2, by decide⟩
    cases hGraph : covered.graph with
    | inl fwd =>
      have ⟨hAL, hAR, hBL, hBR⟩ := CoveringRegions.ofCover_forward input covered hGraph
      have hBaseEq : built.base = low := DirectThree.build_base_forward input.polynomial
        input.first.owner input.second.owner input.third.owner input.firstReal input.secondReal input.thirdReal
        input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
        input.firstSecondDistinct covered hGraph
      have hSecond : NamedEquivalent (iterateChannel input.polynomial 2 built.base).name hi.name := by
        have h := built.tracking.secondVisit; rw [hGraph] at h; exact h
      match position with
      | ⟨0, _⟩ =>
        change Weak regions.a.left (built.ret.orbit.read ⟨0, by decide⟩) ×
          Weak (built.ret.orbit.read ⟨0, by decide⟩) regions.a.right
        rw [hAL, hAR, hBase0, hBaseEq]
        exact ⟨.inr (NamedEquivalent.refl low.name), .inl sorted.lower_middle⟩
      | ⟨1, _⟩ =>
        change Weak regions.b.left (built.ret.orbit.read ⟨1, by decide⟩) ×
          Weak (built.ret.orbit.read ⟨1, by decide⟩) regions.b.right
        rw [hBL, hBR, hBase1]
        exact weakBoundsTransport (.inr (NamedEquivalent.refl mid.name)) (.inl sorted.middle_upper)
          built.tracking.firstVisit
      | ⟨2, _⟩ =>
        change Weak regions.b.left (built.ret.orbit.read ⟨2, by decide⟩) ×
          Weak (built.ret.orbit.read ⟨2, by decide⟩) regions.b.right
        rw [hBL, hBR, hBase2]
        exact weakBoundsTransport (.inl sorted.middle_upper) (.inr (NamedEquivalent.refl hi.name)) hSecond
    | inr rev =>
      have ⟨hAL, hAR, hBL, hBR⟩ := CoveringRegions.ofCover_reverse input covered hGraph
      have hBaseEq : built.base = hi := DirectThree.build_base_reverse input.polynomial
        input.first.owner input.second.owner input.third.owner input.firstReal input.secondReal input.thirdReal
        input.steps.firstToSecond input.steps.secondToThird input.steps.thirdToFirst
        input.firstSecondDistinct covered hGraph
      have hSecond : NamedEquivalent (iterateChannel input.polynomial 2 built.base).name low.name := by
        have h := built.tracking.secondVisit; rw [hGraph] at h; exact h
      match position with
      | ⟨0, _⟩ =>
        change Weak regions.a.left (built.ret.orbit.read ⟨0, by decide⟩) ×
          Weak (built.ret.orbit.read ⟨0, by decide⟩) regions.a.right
        rw [hAL, hAR, hBase0, hBaseEq]
        exact ⟨.inl sorted.middle_upper, .inr (NamedEquivalent.refl hi.name)⟩
      | ⟨1, _⟩ =>
        change Weak regions.b.left (built.ret.orbit.read ⟨1, by decide⟩) ×
          Weak (built.ret.orbit.read ⟨1, by decide⟩) regions.b.right
        rw [hBL, hBR, hBase1]
        exact weakBoundsTransport (.inl sorted.lower_middle) (.inr (NamedEquivalent.refl mid.name))
          built.tracking.firstVisit
      | ⟨2, _⟩ =>
        change Weak regions.b.left (built.ret.orbit.read ⟨2, by decide⟩) ×
          Weak (built.ret.orbit.read ⟨2, by decide⟩) regions.b.right
        rw [hBL, hBR, hBase2]
        exact weakBoundsTransport (.inr (NamedEquivalent.refl low.name)) (.inl sorted.lower_middle) hSecond
  refine
    { evidence := .directThree rfl covered built
      regions := regions
      table := built.ret.table
      base := built.base
      admission := .cycleOwner built.baseOwner built.ret.equation
      baseReal := built.baseReal
      orbit := built.ret.orbit
      equations :=
        { table_eq := built.ret.table_eq
          tableNonzero := tableDenseNonzero input 3 (by decide) built.ret.table
          orbit_eq := built.ret.orbit_eq }
      certificates :=
        { iterateReturns := built.ret.returns
          regionBounds := regBounds
          earlierSeparation := built.separation } }

/-- Assemble a `PeriodicOrbit` for any `extra + 2 ≥ 2` via the `A B^(extra+1)` pullback chain. -/
def constructPullbackWord (input : Input) (extra : Nat)
    (request rootRequest : Option Rational := none) :
    PeriodicOrbit input (extra + 2) (Nat.zero_lt_succ (extra + 1)) request rootRequest := by
  let regions := CoveringRegions.ofInput input
  let built := PeriodWord.build input.polynomial regions.a regions.b regions.covers.aToB regions.covers.bToA
    regions.covers.bToB input.degree regions.boundary extra request rootRequest
  have regBounds : (position : Fin (extra + 2)) →
      match itineraryAt (extra + 2) (Nat.zero_lt_succ (extra + 1)) position with
      | .a => Weak regions.a.left (built.orbit.read position.castSucc) ×
              Weak (built.orbit.read position.castSucc) regions.a.right
      | .b => Weak regions.b.left (built.orbit.read position.castSucc) ×
              Weak (built.orbit.read position.castSucc) regions.b.right := fun position => by
    match position with
    | ⟨0, _⟩ =>
      have hIt : itineraryAt (extra + 2) (Nat.zero_lt_succ (extra + 1)) ⟨0, Nat.zero_lt_succ (extra + 1)⟩ = .a := rfl
      change Weak regions.a.left (built.orbit.read ⟨0, Nat.zero_lt_succ (extra + 2)⟩) ×
        Weak (built.orbit.read ⟨0, Nat.zero_lt_succ (extra + 2)⟩) regions.a.right
      have hRead : built.orbit.read ⟨0, Nat.zero_lt_succ (extra + 2)⟩ = built.selected.point.channel := by
        rw [built.orbit.read_zero, built.selected.point_channel]
        rfl
      let outer := built.selected.point.outer
      exact hRead.symm ▸ ⟨outer.lowerBound, outer.upperBound⟩
    | ⟨k + 1, hLt⟩ =>
      change Weak regions.b.left (built.orbit.read ⟨k + 1, Nat.lt_succ_of_lt hLt⟩) ×
        Weak (built.orbit.read ⟨k + 1, Nat.lt_succ_of_lt hLt⟩) regions.b.right
      have hRead : built.orbit.read ⟨k + 1, Nat.lt_succ_of_lt hLt⟩ =
          iterateChannel input.polynomial (k + 1) built.selected.channel :=
        built.orbit.read_eq_iterate ⟨k + 1, Nat.lt_succ_of_lt hLt⟩
      exact hRead.symm ▸ built.bBounds (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hLt
  refine
    { evidence := .pullbackWord extra rfl regions built
      regions := regions
      table := built.table
      base := built.channel
      admission := BaseAdmission.ofReturnAdmission built.selected.admitted
      baseReal := built.selected.real
      orbit := built.orbit
      equations :=
        { table_eq := built.selected.table_eq
          tableNonzero := tableDenseNonzero input (extra + 2) (Nat.zero_lt_succ (extra + 1)) built.table
          orbit_eq := built.orbit_eq }
      certificates :=
        { iterateReturns := built.selected.returns
          regionBounds := regBounds
          earlierSeparation := built.separation } }

namespace PeriodThree

/-- Total constructive period-three theorem: every validated input yields an exactly `n`-periodic orbit for all `n > 0`.

Requires only a rational polynomial `P` and a real algebraic three-cycle
`first → second → third → first` with `firstReal` and `first ≠ second` (no
interval self-map hypothesis). Period `1` uses the `B → B` self-cover return
bracket; period `3` reuses the sorted original three-cycle directly; every
other period `n ≥ 2` constructs the `A B^(n-1)` pullback chain, return bracket,
single return-bank isolation and shared-boundary separation.
-/
def construct (input : Input) (period : Nat) (positive : 0 < period)
    (request rootRequest : Option Rational := none) :
    PeriodicOrbit input period positive request rootRequest :=
  match period, positive with
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 1, _ => constructPeriodOne input request rootRequest
  | 2, _ => constructPullbackWord input 0 request rootRequest
  | 3, _ => constructDirectThree input request rootRequest
  | k + 4, _ => constructPullbackWord input (k + 2) request rootRequest

end PeriodThree

end Purelib.Dynamics.Interval
end
