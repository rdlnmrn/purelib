module

public import Purelib.Polynomial.Ascending.Rational.Iteration.Return.Sign
public import Purelib.Polynomial.Ascending.Rational.Iteration.Return.Table
public import Purelib.Dynamics.Interval.EndpointCover
import Purelib.Dynamics.Interval.PolyIVT
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder
import Purelib.Polynomial.Ascending.Rational.Iteration.Return.Zero
public import Purelib.RootIsolation.Real.TotalBank
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Dense.Gaussian.Degree
import Purelib.Polynomial.Dense.Rational.Map.Gaussian.Degree
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Nominal return-site boundary for isolated periodic roots

Selects an original root site of `Q_n = P^[n] - X` inside a return bracket via
the total real-axis root isolation boundary `TotalRealBank` (trying 1D
slope-Horner isolation first and falling back to `Build.isolate` only on `none`),
using `PolyIVT.rootOfSignChange` inside the unreachable empty-scan proof.
-/

public section
namespace Purelib.Dynamics.Interval

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent Equivalent)
open Purelib.Approximation.Gaussian.Provenance
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow quarterRadius_pos)
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic (NonzeroResult)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index.NonzeroResult (RootIndex)
open Purelib.RootIsolation.Real (RealBank RealSite TotalRealBank TotalRealSite TotalSiteSource isolateTotal)

set_option genInjectivity false in
/-- Retained return-polynomial root-bank admission (1D real-axis isolation or full complex isolation). -/
inductive ReturnAdmission {polynomial : CoefficientPolynomial} {count : Nat}
    (table : ReturnTable polynomial count) : Type 2 where
  /-- Isolated via the full complex root bank `NonzeroResult`. -/
  | full (bank : NonzeroResult table.gaussian) (index : RootIndex bank)
      (admission : Admission bank index)
      (admission_eq : admission = Admission.ofResult bank index)
      (owner : Sidecar admission.channel)
      (owner_eq : owner = Sidecar.ofRoot (PolynomialRoot.Sidecar.ofAdmission admission)) :
      ReturnAdmission table
  /-- Isolated via the 1D real-axis root bank `RealBank` with exact multiplicity. -/
  | real (bank : RealBank table.gaussian) (index : bank.SiteIndex) : ReturnAdmission table

constructive_injectivity ReturnAdmission

namespace ReturnAdmission

variable {polynomial : CoefficientPolynomial} {count : Nat}
variable {table : ReturnTable polynomial count}

/-- Convert a `TotalSiteSource` for `table.gaussian` into a `ReturnAdmission`. -/
def ofTotalSource {ch : CoherentNamed} (src : TotalSiteSource table.gaussian ch) :
    ReturnAdmission table :=
  match ch, src with
  | _, .real bank index => .real bank index
  | _, .complex bank index adm admEq own ownEq => .full bank index adm admEq own ownEq

/-- The admitted coherent numerical channel. -/
@[expose] def channel : ReturnAdmission table → CoherentNamed
  | .full _ _ adm _ _ _ => adm.channel
  | .real bank index => (bank.siteAt index).channel

/-- `ofTotalSource` preserves the admitted channel. -/
theorem ofTotalSource_channel {ch : CoherentNamed} (src : TotalSiteSource table.gaussian ch) :
    (ofTotalSource (table := table) src).channel = ch := by
  cases src <;> rfl

/-- The actual algebraic sidecar of the admitted root. -/
def owner (admitted : ReturnAdmission table) : Sidecar admitted.channel :=
  match admitted with
  | .full _ _ _ _ own _ => own
  | .real bank index => (bank.siteAt index).owner

/-- Exact multiplicity of the admitted root in `table.gaussian`. -/
def multiplicity : ReturnAdmission table → Nat
  | .full _ _ adm _ _ _ => adm.multiplicity
  | .real bank index => (bank.siteAt index).multiplicity

/-- Operational zero certificate for `table.gaussian` on the admitted channel. -/
def equation (admitted : ReturnAdmission table) :
    NamedEquivalent (Horner.polynomialEval table.gaussian admitted.channel).name (Coherence.exact 0).name :=
  match admitted with
  | .full _ _ adm _ _ _ => adm.equation
  | .real bank index => (bank.siteAt index).equation

end ReturnAdmission

set_option genInjectivity false in
/-- Nominal boundary retaining one isolated return-polynomial root site and its `K_0` point. -/
structure SelectedReturnSite (polynomial : CoefficientPolynomial) (count : Nat)
    {outerLeft outerRight : CoherentNamed} (interval : IntervalWithin outerLeft outerRight) where
  /-- The cached return polynomial table `Q_count = P^[count] - X`. -/
  table : ReturnTable polynomial count
  /-- The return table is computed once from the original polynomial. -/
  table_eq : table = returnTable polynomial count
  /-- The retained root-bank admission (`RealBank` or `NonzeroResult`) and dependent site index. -/
  admitted : ReturnAdmission table
  /-- Operational realness of the selected root channel. -/
  real : NamedEquivalent admitted.channel.name admitted.channel.conj.name
  /-- Operational periodicity `P^[count](x_0) ≃ x_0` derived from `Q_count`-zero. -/
  returns : NamedEquivalent (iterateChannel polynomial count admitted.channel).name admitted.channel.name
  /-- The same admitted root packaged as a point weakly inside `interval`. -/
  point : IntervalWithin.Point interval
  /-- The packaged point retains the exact admitted site channel. -/
  point_channel : point.channel = admitted.channel

constructive_injectivity SelectedReturnSite

namespace SelectedReturnSite

/-- The admitted root channel of this selected return site. -/
@[expose] def channel {polynomial : CoefficientPolynomial} {count : Nat}
    {outerLeft outerRight : CoherentNamed} {interval : IntervalWithin outerLeft outerRight}
    (selected : SelectedReturnSite polynomial count interval) : CoherentNamed :=
  selected.admitted.channel

/-- Symmetric norm-square triangle helper `normSq (a - b) ≤ 2 * (normSq (a - c) + normSq (b - c))`. -/
private theorem normSq_sub_via_right (a b c : Canonical) :
    normSq (a - b) ≤ 2 * (normSq (a - c) + normSq (b - c)) := by
  have h := Data.Gaussian.Norm.Bounds.normSq_sub_le_via a c b
  have hSym : normSq (c - b) = normSq (b - c) := by
    have e : c - b = -(b - c) := by
      apply Gaussian.Basic.ext <;>
        (simp only [Canonical.sub_re, Canonical.sub_im, Canonical.neg_re, Canonical.neg_im]; ring1)
    rw [e]
    change (-(b - c).re) ^ 2 + (-(b - c).im) ^ 2 = (b - c).re ^ 2 + (b - c).im ^ 2
    ring1
  rwa [hSym] at h

/-- Construct a quantitative `Residual p r` from an operational zero `Horner.polynomialEval p r ≃ 0`. -/
private def residualOfZero {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    (degPos : 0 < p.natDegree) {r : CoherentNamed} (rReal : NamedEquivalent r.name r.conj.name)
    (eqZero : NamedEquivalent (Horner.polynomialEval p r).name (Coherence.exact 0).name) :
    Residual p r := by
  let src := RealProjection.source r
  let srcEq : NamedEquivalent r.name src.toApproximation.toNamed := RealProjection.equivalent r rReal
  let evaluated := Evaluation.evaluate p src
  let evalAgrees : NamedEquivalent (Horner.polynomialEval p r).name evaluated.toApproximation.toNamed :=
    CoherentEvaluation.evaluate_agrees p r src srcEq
  let eqZ : Equivalent evaluated.toApproximation (Name.Sampling.approximation (Coherence.exact 0).name) :=
    Equivalent.trans (Equivalent.toNamed_sampling evaluated.toApproximation).symm
      (evalAgrees.symm.trans eqZero)
  let stageCmp (idx : Nat) := eqZ.compare idx 0 (quarterRadius 1 idx) (quarterRadius_pos (by decide) idx)
  have errNonneg : 0 ≤ 4 * src.errorScale := mul_nonneg_direct (by decide) src.errorScale_nonneg
  let picked : GeometricApproximation :=
    { sample := fun idx => src.sample (stageCmp idx).leftIndex
      errorScale := 4 * src.errorScale
      errorScale_nonneg := errNonneg
      later_close := fun {i j} hij => by
        have h1 := src.later_close (stageCmp i).left_ge
        have h2 := src.later_close (hij.trans (stageCmp j).left_ge)
        have hTri := normSq_sub_via_right (src.sample (stageCmp j).leftIndex)
          (src.sample (stageCmp i).leftIndex) (src.sample i)
        have hSum := mul_le_mul_of_nonneg_left_direct (add_le_add_direct h2 h1)
          (by decide : (0 : Rational) ≤ 2)
        have hEq : 2 * (quarterRadius src.errorScale i + quarterRadius src.errorScale i) =
            quarterRadius (4 * src.errorScale) i := by
          rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1
        exact hTri.trans (hEq ▸ hSum)
      centerBound := src.centerBound
      centerBound_nonneg := src.centerBound_nonneg
      sample_bounded := fun idx => src.sample_bounded (stageCmp idx).leftIndex }
  let pickedEqSrc : Equivalent src.toApproximation picked.toApproximation := by
    refine ⟨fun i0 j0 eps epsPos => ?_⟩
    let k := (i0 + j0) + (Nat.log2 (Rounding.Floor.ceilNat ((4 * src.errorScale) / eps)) + 1)
    refine ⟨k, k, (Nat.le_add_right i0 j0).trans (Nat.le_add_right _ _),
      (Nat.le_add_left j0 i0).trans (Nat.le_add_right _ _), fun {i j} hi hj => ?_⟩
    have hSmall : quarterRadius (4 * src.errorScale) k < eps :=
      Search.terminal_quarterRadius_lt errNonneg epsPos (i0 + j0)
    have h1 := src.later_close hi
    have h2 := src.later_close (hj.trans (stageCmp j).left_ge)
    have hTri := normSq_sub_via_right (src.sample i) (src.sample (stageCmp j).leftIndex) (src.sample k)
    have hSum := mul_le_mul_of_nonneg_left_direct (add_le_add_direct h1 h2)
      (by decide : (0 : Rational) ≤ 2)
    have hEq : 2 * (quarterRadius src.errorScale k + quarterRadius src.errorScale k) =
        quarterRadius (4 * src.errorScale) k := by
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1
    exact (hTri.trans (hEq ▸ hSum)).trans_lt hSmall
  refine Residual.ofGeometric degPos picked (srcEq.trans pickedEqSrc.toNamed) 1 (by decide) (fun idx => ?_)
  let cmp := stageCmp idx
  have hClose := cmp.close (Nat.le_refl cmp.leftIndex) (Nat.le_refl cmp.rightIndex)
  change normSq ((Evaluation.evaluate p src).sample cmp.leftIndex -
    (Name.Sampling.approximation (Name.Basic.Named.exact 0)).sample cmp.rightIndex) <
    quarterRadius 1 idx at hClose
  rw [Evaluation.evaluate_sample, Sequence.Name.Exact.exactNamedSample 0 cmp.rightIndex] at hClose
  have hSub : p.eval (src.sample cmp.leftIndex) - 0 = p.eval (src.sample cmp.leftIndex) := by
    apply Gaussian.Basic.ext <;>
      (simp only [Canonical.sub_re, Canonical.sub_im, Canonical.zero_re, Canonical.zero_im]; ring1)
  rw [hSub] at hClose
  exact hClose.le

/-- Check whether one `RealSite` lies weakly inside `interval` using `Sidecar.compareOrder`. -/
private def checkRealSiteInInterval {polynomial : CoefficientPolynomial} {count : Nat}
    {outerLeft outerRight : CoherentNamed} (interval : IntervalWithin outerLeft outerRight)
    (table : ReturnTable polynomial count) (tableEq : table = returnTable polynomial count)
    (bank : RealBank table.gaussian) (index : bank.SiteIndex) :
    Option (SelectedReturnSite polynomial count interval) :=
  let site := bank.siteAt index
  match (Sidecar.compareOrder interval.leftOwner site.owner interval.leftReal site.real).order with
  | .inr (.inr _) => none
  | .inl eqL =>
    match (Sidecar.compareOrder site.owner interval.rightOwner site.real interval.rightReal).order with
    | .inr (.inr _) => none
    | .inl eqR =>
      let basePoint : IntervalWithin.Point interval := ⟨site.channel, site.owner, site.real, .inr eqL, .inr eqR⟩
      some ⟨table, tableEq, .real bank index, site.real,
        table.iterateEquivalentOfZero site.channel site.equation, basePoint, rfl⟩
    | .inr (.inl ltR) =>
      let basePoint : IntervalWithin.Point interval := ⟨site.channel, site.owner, site.real, .inr eqL, .inl ltR⟩
      some ⟨table, tableEq, .real bank index, site.real,
        table.iterateEquivalentOfZero site.channel site.equation, basePoint, rfl⟩
  | .inr (.inl ltL) =>
    match (Sidecar.compareOrder site.owner interval.rightOwner site.real interval.rightReal).order with
    | .inr (.inr _) => none
    | .inl eqR =>
      let basePoint : IntervalWithin.Point interval := ⟨site.channel, site.owner, site.real, .inl ltL, .inr eqR⟩
      some ⟨table, tableEq, .real bank index, site.real,
        table.iterateEquivalentOfZero site.channel site.equation, basePoint, rfl⟩
    | .inr (.inl ltR) =>
      let basePoint : IntervalWithin.Point interval := ⟨site.channel, site.owner, site.real, .inl ltL, .inl ltR⟩
      some ⟨table, tableEq, .real bank index, site.real,
        table.iterateEquivalentOfZero site.channel site.equation, basePoint, rfl⟩

/-- Scan indices `0 .. bank.sites.length - 1` for the first `RealSite` inside `interval`. -/
private def scanRealBankAux {polynomial : CoefficientPolynomial} {count : Nat}
    {outerLeft outerRight : CoherentNamed} (interval : IntervalWithin outerLeft outerRight)
    (table : ReturnTable polynomial count) (tableEq : table = returnTable polynomial count)
    (bank : RealBank table.gaussian) :
    (k : Nat) → (k ≤ bank.sites.length) → Option (SelectedReturnSite polynomial count interval)
  | 0, _ => none
  | k + 1, hk =>
    let idx : bank.SiteIndex := ⟨bank.sites.length - (k + 1),
      Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hk) (Nat.zero_lt_succ k)⟩
    match checkRealSiteInInterval interval table tableEq bank idx with
    | some found => some found
    | none => scanRealBankAux interval table tableEq bank k (Nat.le_of_succ_le hk)

/-- Try isolating and selecting a return root inside `interval` via fast 1D real-axis isolation. -/
def trySelectReal {polynomial : CoefficientPolynomial} {count : Nat}
    {outerLeft outerRight : CoherentNamed} (interval : IntervalWithin outerLeft outerRight)
    (table : ReturnTable polynomial count) (tableEq : table = returnTable polynomial count) :
    Option (SelectedReturnSite polynomial count interval) :=
  match Purelib.RootIsolation.Real.fastIntervalOfOrigin 8 interval.leftOwner.origin,
      Purelib.RootIsolation.Real.fastIntervalOfOrigin 8 interval.rightOwner.origin with
  | some bL, some bR =>
    match Purelib.RootIsolation.Real.dyadicOuter bL.lower bR.upper 8 with
    | some span =>
      match Purelib.RootIsolation.Real.tryIsolate table.gaussian span 2000 with
      | none => none
      | some bank => scanRealBankAux interval table tableEq bank bank.sites.length (Nat.le_refl _)
    | none => none
  | _, _ => none

/-- Check whether a `TotalRealSite` lies weakly inside `interval`, or else prove it lies strictly outside. -/
private def checkTotalSite {polynomial : CoefficientPolynomial} {count : Nat}
    {outerLeft outerRight : CoherentNamed} (interval : IntervalWithin outerLeft outerRight)
    (table : ReturnTable polynomial count) (tableEq : table = returnTable polynomial count)
    (site : TotalRealSite table.gaussian) :
    SelectedReturnSite polynomial count interval ⊕
      (RealOrder.Strict site.channel interval.left ⊕ RealOrder.Strict interval.right site.channel) := by
  let admitted := ReturnAdmission.ofTotalSource (table := table) site.source
  have hCh : admitted.channel = site.channel := ReturnAdmission.ofTotalSource_channel site.source
  let siteOwn : Sidecar site.channel := site.owner
  match (Sidecar.compareOrder interval.leftOwner siteOwn interval.leftReal site.real).order with
  | .inr (.inr gtLeft) => exact .inr (.inl gtLeft)
  | .inl eqL =>
    match (Sidecar.compareOrder siteOwn interval.rightOwner site.real interval.rightReal).order with
    | .inr (.inr gtRight) => exact .inr (.inr gtRight)
    | .inl eqR =>
      let basePoint : IntervalWithin.Point interval := ⟨site.channel, siteOwn, site.real, .inr eqL, .inr eqR⟩
      exact .inl ⟨table, tableEq, admitted, hCh.symm ▸ site.real,
        table.iterateEquivalentOfZero admitted.channel admitted.equation, basePoint, hCh.symm⟩
    | .inr (.inl ltR) =>
      let basePoint : IntervalWithin.Point interval := ⟨site.channel, siteOwn, site.real, .inr eqL, .inl ltR⟩
      exact .inl ⟨table, tableEq, admitted, hCh.symm ▸ site.real,
        table.iterateEquivalentOfZero admitted.channel admitted.equation, basePoint, hCh.symm⟩
  | .inr (.inl ltL) =>
    match (Sidecar.compareOrder siteOwn interval.rightOwner site.real interval.rightReal).order with
    | .inr (.inr gtRight) => exact .inr (.inr gtRight)
    | .inl eqR =>
      let basePoint : IntervalWithin.Point interval := ⟨site.channel, siteOwn, site.real, .inl ltL, .inr eqR⟩
      exact .inl ⟨table, tableEq, admitted, hCh.symm ▸ site.real,
        table.iterateEquivalentOfZero admitted.channel admitted.equation, basePoint, hCh.symm⟩
    | .inr (.inl ltR) =>
      let basePoint : IntervalWithin.Point interval := ⟨site.channel, siteOwn, site.real, .inl ltL, .inl ltR⟩
      exact .inl ⟨table, tableEq, admitted, hCh.symm ▸ site.real,
        table.iterateEquivalentOfZero admitted.channel admitted.equation, basePoint, hCh.symm⟩

/-- Scan a list of `TotalRealSite` entries for one weakly inside `interval`, or prove all lie strictly outside. -/
private def scanTotalSites {polynomial : CoefficientPolynomial} {count : Nat}
    {outerLeft outerRight : CoherentNamed} (interval : IntervalWithin outerLeft outerRight)
    (table : ReturnTable polynomial count) (tableEq : table = returnTable polynomial count) :
    (sites : List (TotalRealSite table.gaussian)) →
    SelectedReturnSite polynomial count interval ⊕
      PLift (∀ s ∈ sites,
        Nonempty (RealOrder.Strict s.channel interval.left) ∨
        Nonempty (RealOrder.Strict interval.right s.channel))
  | [] => .inr ⟨fun _ hm => by cases hm⟩
  | head :: tail =>
    match checkTotalSite interval table tableEq head with
    | .inl found => .inl found
    | .inr outHead =>
      match scanTotalSites interval table tableEq tail with
      | .inl found => .inl found
      | .inr ⟨outTail⟩ =>
        .inr ⟨fun s hm => by
          cases hm with
          | head =>
            cases outHead with
            | inl h => exact Or.inl ⟨h⟩
            | inr h => exact Or.inr ⟨h⟩
          | tail _ hTail => exact outTail s hTail⟩

/-- Weak opposite return-endpoint inequalities on `interval`: either `P^[n](left) ≤ left` and `right ≤ P^[n](right)`,
or `left ≤ P^[n](left)` and `P^[n](right) ≤ right`. -/
abbrev EndpointReturnBounds (polynomial : CoefficientPolynomial) (count : Nat)
    {outerLeft outerRight : CoherentNamed} (interval : IntervalWithin outerLeft outerRight) : Type :=
  (Weak (iterateChannel polynomial count interval.left) interval.left ×
   Weak interval.right (iterateChannel polynomial count interval.right)) ⊕
  (Weak interval.left (iterateChannel polynomial count interval.left) ×
   Weak (iterateChannel polynomial count interval.right) interval.right)

/-- Convert a weak endpoint comparison `P^[n](x) ≤ x` into `Q_n(x) ≤ 0`. -/
private def returnSignNonpos {polynomial : CoefficientPolynomial} {count : Nat}
    (table : ReturnTable polynomial count) (x : CoherentNamed)
    (w : Weak (iterateChannel polynomial count x) x) :
    Weak (Horner.polynomialEval table.gaussian x) (Coherence.exact 0) :=
  match w with
  | .inl lt => .inl ((RealOrder.Strict.negativeDifference lt).replaceFirst (table.agrees x).symm).2.val
  | .inr eq => .inr (table.zeroOfIterateEquivalent x eq)

/-- Convert a weak endpoint comparison `x ≤ P^[n](x)` into `0 ≤ Q_n(x)`. -/
private def returnSignNonneg {polynomial : CoefficientPolynomial} {count : Nat}
    (table : ReturnTable polynomial count) (x : CoherentNamed)
    (w : Weak x (iterateChannel polynomial count x)) :
    Weak (Coherence.exact 0) (Horner.polynomialEval table.gaussian x) :=
  match w with
  | .inl lt => .inl ((RealOrder.Strict.positiveDifference lt).replaceSecond (table.agrees x).symm).2.val
  | .inr eq => .inr (table.zeroOfIterateEquivalent x eq.symm).symm

/-- Select and admit one return-polynomial root inside `interval` via `TotalRealBank`,
given any positive-degree witness for `Q_count = P^[count] - X`. -/
def selectOfDegPos {polynomial : CoefficientPolynomial} {count : Nat}
    {outerLeft outerRight : CoherentNamed} (interval : IntervalWithin outerLeft outerRight)
    (degPos : 0 < (returnTable polynomial count).gaussian.natDegree)
    (rootRequest : Option Rational)
    (bounds : Unit → EndpointReturnBounds polynomial count interval) :
    SelectedReturnSite polynomial count interval := by
  let table := returnTable polynomial count
  have nonzero : table.gaussian.isZero = false := Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos degPos
  let ⟨span, loIn, hiIn⟩ := enclosingSpan interval.leftOwner interval.rightOwner interval.leftReal interval.rightReal
  let bank := isolateTotal table.gaussian nonzero span rootRequest 2000
  match scanTotalSites interval table rfl bank.sites with
  | .inl found => exact found
  | .inr ⟨allOut⟩ =>
    have impossible : False := by
      have leftNotZero : ∀ eqZero : NamedEquivalent (Horner.polynomialEval table.gaussian interval.left).name
          (Coherence.exact 0).name, False := fun eqZero =>
        bank.noRootAway interval.leftReal (residualOfZero degPos interval.leftReal eqZero)
          loIn (interval.order.trans hiIn) (fun s hm =>
            match allOut s hm with
            | .inl ⟨sLtL⟩ => Or.inr ⟨sLtL⟩
            | .inr ⟨rLtS⟩ => Or.inl ⟨interval.order.trans rLtS⟩)
      have rightNotZero : ∀ eqZero : NamedEquivalent (Horner.polynomialEval table.gaussian interval.right).name
          (Coherence.exact 0).name, False := fun eqZero =>
        bank.noRootAway interval.rightReal (residualOfZero degPos interval.rightReal eqZero)
          (loIn.trans interval.order) hiIn (fun s hm =>
            match allOut s hm with
            | .inl ⟨sLtL⟩ => Or.inr ⟨sLtL.trans interval.order⟩
            | .inr ⟨rLtS⟩ => Or.inl ⟨rLtS⟩)
      have hGaussEq : Map.Gaussian.gaussianPolynomial table.dense = table.gaussian := table.gaussian_eq.symm
      cases bounds () with
      | inl fwd =>
        cases returnSignNonpos table interval.left fwd.1 with
        | inr eqZero => exact leftNotZero eqZero
        | inl ltL =>
          cases returnSignNonneg table interval.right fwd.2 with
          | inr eqZero => exact rightNotZero eqZero.symm
          | inl gtR =>
            let ivt := PolyIVT.rootOfSignChange table.dense interval.leftReal interval.rightReal
              interval.order (.inl ⟨hGaussEq.symm ▸ ltL, hGaussEq.symm ▸ gtR⟩)
            exact bank.noRootAway ivt.rootReal (hGaussEq ▸ ivt.residual) (loIn.trans ivt.lowerStrict)
              (ivt.upperStrict.trans hiIn) (fun s hm =>
                match allOut s hm with
                | .inl ⟨sLtL⟩ => Or.inr ⟨sLtL.trans ivt.lowerStrict⟩
                | .inr ⟨rLtS⟩ => Or.inl ⟨ivt.upperStrict.trans rLtS⟩)
      | inr rev =>
        cases returnSignNonneg table interval.left rev.1 with
        | inr eqZero => exact leftNotZero eqZero.symm
        | inl gtL =>
          cases returnSignNonpos table interval.right rev.2 with
          | inr eqZero => exact rightNotZero eqZero
          | inl ltR =>
            let ivt := PolyIVT.rootOfSignChange table.dense interval.leftReal interval.rightReal
              interval.order (.inr ⟨hGaussEq.symm ▸ gtL, hGaussEq.symm ▸ ltR⟩)
            exact bank.noRootAway ivt.rootReal (hGaussEq ▸ ivt.residual) (loIn.trans ivt.lowerStrict)
              (ivt.upperStrict.trans hiIn) (fun s hm =>
                match allOut s hm with
                | .inl ⟨sLtL⟩ => Or.inr ⟨sLtL.trans ivt.lowerStrict⟩
                | .inr ⟨rLtS⟩ => Or.inl ⟨ivt.upperStrict.trans rLtS⟩)
    exact False.elim impossible

/-- Select and admit one return-polynomial root inside `interval` via `TotalRealBank`.

Isolates real roots of `Q_count = P^[count] - X` on an enclosing rational interval
(fast 1D slope-Horner first, full complex bank only on `none`) and returns the first
site weakly inside `interval`. The empty-scan branch is refuted via `PolyIVT.rootOfSignChange`
and `TotalRealBank.noRootAway`. -/
def select {polynomial : CoefficientPolynomial} {count : Nat}
    {outerLeft outerRight : CoherentNamed} (interval : IntervalWithin outerLeft outerRight)
    (degree : 2 ≤ (Ascending.ofAscending polynomial).natDegree) (positive : 0 < count)
    (rootRequest : Option Rational)
    (bounds : Unit → EndpointReturnBounds polynomial count interval) :
    SelectedReturnSite polynomial count interval :=
  let table := returnTable polynomial count
  have degPos : 0 < table.gaussian.natDegree := by
    rw [table.gaussian_eq, Map.Gaussian.gaussianPolynomial_natDegree, table.dense_eq, table.ascending_eq,
      ofAscending_returnAscending, (Degree.returnPolynomial_leading polynomial degree count positive).degree_eq]
    exact Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) degree)
  selectOfDegPos interval degPos rootRequest bounds

end SelectedReturnSite

end Purelib.Dynamics.Interval
end
