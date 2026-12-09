module

public import Purelib.Dynamics.Interval.AlgebraicCoeff.Pullback
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Dense.Gaussian.Degree
import Purelib.RootIsolation.Real.TotalBank
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Dynamics.Interval.RationalMap.IVT
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder

/-!
# Period Three Implies Chaos for quadratic-field polynomials

Constructs a certified prime period-`n` algebraic periodic orbit for every `n > 0`
from any polynomial `F ∈ ℚ(√d)[X]` having a real algebraic 3-cycle `p0 < p1 < p2`.
-/

public section
namespace Purelib.Dynamics.Interval.AlgebraicCoeff

open Purelib.Data
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_mul)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via normSq_sub_symm)
open Purelib.Data.Gaussian.Norm.Coordinates (re_sub_sq_le_basic_normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Dynamics.Interval.EndpointCover (Weak OwnedInterval IntervalWithin)
open Purelib.Dynamics.Interval.RationalMap (weakTrans strict_not_equiv weak_not_strict_rev
  strict_of_weak_strict strict_of_strict_weak strict_replace_both enclosingSpan residualOfZero)
open Purelib.RootIsolation.Real (TotalRealBank TotalRealSite isolateTotal)

set_option genInjectivity false in
/-- One certified algebraic cycle point with its coherent channel and algebraic sidecar. -/
structure QuadCyclePoint : Type 2 where
  /-- Coherent channel of the cycle point. -/
  point : CoherentNamed
  /-- Algebraic sidecar of the cycle point. -/
  owner : Sidecar point

set_option genInjectivity false in
/-- Strictly ordered triple of algebraic cycle points with operational realness of the leftmost point. -/
structure QuadCycleTriple : Type 2 where
  /-- Leftmost point and algebraic sidecar. -/
  first : QuadCyclePoint
  /-- Middle point and algebraic sidecar. -/
  second : QuadCyclePoint
  /-- Rightmost point and algebraic sidecar. -/
  third : QuadCyclePoint
  /-- Operational realness of `first.point`. -/
  p0Real : NamedEquivalent first.point.name first.point.conj.name
  /-- Strict order `first.point < second.point`. -/
  lt01 : Strict first.point second.point
  /-- Strict order `second.point < third.point`. -/
  lt12 : Strict second.point third.point

set_option genInjectivity false in
/-- Certified algebraic 3-cycle input for a polynomial `F ∈ ℚ(√d)[X]`. -/
structure QuadInput : Type 2 where
  /-- Certified quadratic field specification `ℚ(√d)`. -/
  spec : QuadSpec
  /-- The polynomial map `F ∈ ℚ(√d)[X]`. -/
  map : QuadPoly
  /-- Strictly ordered triple of cycle points, owners, realness and strict order witnesses. -/
  triple : QuadCycleTriple
  /-- Certified 3-cycle orientation: either `p0 → p1 → p2 → p0` or `p0 → p2 → p1 → p0`. -/
  cycle :
    (NamedEquivalent (map.evalCoherent spec.sqrtD triple.first.point).name triple.second.point.name ×
     NamedEquivalent (map.evalCoherent spec.sqrtD triple.second.point).name triple.third.point.name ×
     NamedEquivalent (map.evalCoherent spec.sqrtD triple.third.point).name triple.first.point.name) ⊕
    (NamedEquivalent (map.evalCoherent spec.sqrtD triple.first.point).name triple.third.point.name ×
     NamedEquivalent (map.evalCoherent spec.sqrtD triple.second.point).name triple.first.point.name ×
     NamedEquivalent (map.evalCoherent spec.sqrtD triple.third.point).name triple.second.point.name)

constructive_injectivity QuadInput

namespace QuadInput

/-- Leftmost point of the 3-cycle. -/
abbrev p0 (input : QuadInput) : CoherentNamed := input.triple.first.point

/-- Middle point of the 3-cycle. -/
abbrev p1 (input : QuadInput) : CoherentNamed := input.triple.second.point

/-- Rightmost point of the 3-cycle. -/
abbrev p2 (input : QuadInput) : CoherentNamed := input.triple.third.point

/-- Algebraic sidecar of `p0`. -/
abbrev p0Owner (input : QuadInput) : Sidecar input.p0 := input.triple.first.owner

/-- Algebraic sidecar of `p1`. -/
abbrev p1Owner (input : QuadInput) : Sidecar input.p1 := input.triple.second.owner

/-- Algebraic sidecar of `p2`. -/
abbrev p2Owner (input : QuadInput) : Sidecar input.p2 := input.triple.third.owner

/-- Operational realness of `p0`. -/
abbrev p0Real (input : QuadInput) : NamedEquivalent input.p0.name input.p0.conj.name := input.triple.p0Real

/-- Strict order `p0 < p1`. -/
abbrev lt01 (input : QuadInput) : Strict input.p0 input.p1 := input.triple.lt01

/-- Strict order `p1 < p2`. -/
abbrev lt12 (input : QuadInput) : Strict input.p1 input.p2 := input.triple.lt12

/-- Propagate operational realness across one `QuadPoly` evaluation step `F(a) ≃ b`. -/
private def realOfStep (spec : QuadSpec) (F : QuadPoly) {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name)
    (hStep : NamedEquivalent (F.evalCoherent spec.sqrtD a).name b.name) :
    NamedEquivalent b.name b.conj.name :=
  hStep.symm.trans ((F.evalCoherent_real spec ha).trans (CoherentNamed.conj_respects hStep))

/-- Derived operational realness of the middle cycle point `p1`. -/
def p1Real (input : QuadInput) : NamedEquivalent input.p1.name input.p1.conj.name :=
  match input.cycle with
  | .inl ⟨h01, _, _⟩ => realOfStep input.spec input.map input.p0Real h01
  | .inr ⟨h02, _, h21⟩ =>
    realOfStep input.spec input.map (realOfStep input.spec input.map input.p0Real h02) h21

/-- Derived operational realness of the rightmost cycle point `p2`. -/
def p2Real (input : QuadInput) : NamedEquivalent input.p2.name input.p2.conj.name :=
  match input.cycle with
  | .inl ⟨h01, h12, _⟩ =>
    realOfStep input.spec input.map (realOfStep input.spec input.map input.p0Real h01) h12
  | .inr ⟨h02, _, _⟩ => realOfStep input.spec input.map input.p0Real h02

/-- Construct a sorted `QuadInput` from ANY unordered 3-cycle `a → b → c → a` with `a ≠ b`,
automatically deriving realness of `b, c`, pairwise distinctness, and sorting `{a, b, c}` via
`Sidecar.compareOrder`. -/
def ofThreeCycle (spec : QuadSpec) (F : QuadPoly)
    (a b c : CoherentNamed)
    (aOwner : Sidecar a) (bOwner : Sidecar b) (cOwner : Sidecar c)
    (aReal : NamedEquivalent a.name a.conj.name)
    (hAB : NamedEquivalent (F.evalCoherent spec.sqrtD a).name b.name)
    (hBC : NamedEquivalent (F.evalCoherent spec.sqrtD b).name c.name)
    (hCA : NamedEquivalent (F.evalCoherent spec.sqrtD c).name a.name)
    (hABNe : ¬ Nonempty (NamedEquivalent a.name b.name)) : QuadInput := by
  have bReal : NamedEquivalent b.name b.conj.name := realOfStep spec F aReal hAB
  have cReal : NamedEquivalent c.name c.conj.name := realOfStep spec F bReal hBC
  have hBCNe : ¬ Nonempty (NamedEquivalent b.name c.name) := fun ⟨eqBC⟩ =>
    have hCEqA : NamedEquivalent c.name a.name :=
      hBC.symm.trans ((F.evalCoherent_congr spec eqBC).trans hCA)
    hABNe ⟨hCEqA.symm.trans eqBC.symm⟩
  have hCANe : ¬ Nonempty (NamedEquivalent c.name a.name) := fun ⟨eqCA⟩ =>
    have hAEqB : NamedEquivalent a.name b.name :=
      hCA.symm.trans ((F.evalCoherent_congr spec eqCA).trans hAB)
    hABNe ⟨hAEqB⟩
  let cmpAB : Strict a b ⊕ Strict b a :=
    match (Sidecar.compareOrder aOwner bOwner aReal bReal).order with
    | .inl eq => False.elim (hABNe ⟨eq⟩)
    | .inr dir => dir
  let cmpBC : Strict b c ⊕ Strict c b :=
    match (Sidecar.compareOrder bOwner cOwner bReal cReal).order with
    | .inl eq => False.elim (hBCNe ⟨eq⟩)
    | .inr dir => dir
  let cmpAC : Strict a c ⊕ Strict c a :=
    match (Sidecar.compareOrder aOwner cOwner aReal cReal).order with
    | .inl eq => False.elim (hCANe ⟨eq.symm⟩)
    | .inr dir => dir
  exact match cmpAB, cmpBC, cmpAC with
  | .inl ltAB, .inl ltBC, _ =>
    ⟨spec, F, ⟨⟨a, aOwner⟩, ⟨b, bOwner⟩, ⟨c, cOwner⟩, aReal, ltAB, ltBC⟩, .inl ⟨hAB, hBC, hCA⟩⟩
  | .inl _, .inr ltCB, .inl ltAC =>
    ⟨spec, F, ⟨⟨a, aOwner⟩, ⟨c, cOwner⟩, ⟨b, bOwner⟩, aReal, ltAC, ltCB⟩, .inr ⟨hAB, hCA, hBC⟩⟩
  | .inl ltAB, .inr _, .inr ltCA =>
    ⟨spec, F, ⟨⟨c, cOwner⟩, ⟨a, aOwner⟩, ⟨b, bOwner⟩, cReal, ltCA, ltAB⟩, .inl ⟨hCA, hAB, hBC⟩⟩
  | .inr ltBA, .inl _, .inl ltAC =>
    ⟨spec, F, ⟨⟨b, bOwner⟩, ⟨a, aOwner⟩, ⟨c, cOwner⟩, bReal, ltBA, ltAC⟩, .inr ⟨hBC, hAB, hCA⟩⟩
  | .inr _, .inl ltBC, .inr ltCA =>
    ⟨spec, F, ⟨⟨b, bOwner⟩, ⟨c, cOwner⟩, ⟨a, aOwner⟩, bReal, ltBC, ltCA⟩, .inl ⟨hBC, hCA, hAB⟩⟩
  | .inr ltBA, .inr ltCB, _ =>
    ⟨spec, F, ⟨⟨c, cOwner⟩, ⟨b, bOwner⟩, ⟨a, aOwner⟩, cReal, ltCB, ltBA⟩, .inr ⟨hCA, hBC, hAB⟩⟩

end QuadInput

set_option genInjectivity false in
/-- Certified algebraic periodic orbit of prime period `n` for a polynomial `F ∈ ℚ(√d)[X]`. -/
structure QuadPeriodicOrbit (spec : QuadSpec) (F : QuadPoly) (n : Nat) : Type 2 where
  /-- Algebraic initial point `r` of the periodic orbit. -/
  point : CoherentNamed
  /-- Algebraic sidecar of `point`. -/
  owner : Sidecar point
  /-- Operational realness of `point`. -/
  real : NamedEquivalent point.name point.conj.name
  /-- Exact trajectory `k ↦ F^[k](point)`. -/
  orbit : Nat → CoherentNamed
  /-- Operational realness of every iterate `orbit k`. -/
  orbitReal : ∀ k, NamedEquivalent (orbit k).name (orbit k).conj.name
  /-- Initial orbit equality `orbit 0 = point`. -/
  orbitZero : orbit 0 = point
  /-- Exact single-step dynamics `orbit (k + 1) ≃ F(orbit k)`. -/
  orbitStep : ∀ k, NamedEquivalent (orbit (k + 1)).name (F.evalCoherent spec.sqrtD (orbit k)).name
  /-- Periodicity `orbit (k + n) ≃ orbit k` for all `k`. -/
  periodic : ∀ k, NamedEquivalent (orbit (k + n)).name (orbit k).name
  /-- Prime-period separation: distinct indices `0 ≤ i < j < n` have strictly ordered iterates. -/
  separated : ∀ i j, i < j → j < n → Strict (orbit i) (orbit j) ⊕ Strict (orbit j) (orbit i)

constructive_injectivity QuadPeriodicOrbit

namespace QuadPeriodicOrbit

/-- Shifting by any multiple of the period preserves the orbit channel up to `NamedEquivalent`. -/
def orbit_add_mul {spec : QuadSpec} {F : QuadPoly} {n : Nat}
    (orb : QuadPeriodicOrbit spec F n) (k : Nat) :
    (q : Nat) → NamedEquivalent (orb.orbit (k + q * n)).name (orb.orbit k).name
  | 0 => by
    have h0 : k + 0 * n = k := by omega0
    rw [h0]
    exact NamedEquivalent.refl _
  | q + 1 => by
    have hEq : k + (q + 1) * n = (k + q * n) + n := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [hEq]
    exact (orb.periodic (k + q * n)).trans (orb.orbit_add_mul k q)

/-- All-time modular periodicity: `orbit m ≃ orbit (m % n)` for every `m : Nat`. -/
def iterate_mod_period {spec : QuadSpec} {F : QuadPoly} {n : Nat}
    (orb : QuadPeriodicOrbit spec F n) (m : Nat) :
    NamedEquivalent (orb.orbit m).name (orb.orbit (m % n)).name := by
  have hDiv : m % n + (m / n) * n = m := by
    have h := Nat.mod_add_div m n
    rw [Nat.mul_comm] at h
    exact h
  have hMod := orb.orbit_add_mul (m % n) (m / n)
  rw [hDiv] at hMod
  exact hMod

/-- Exact prime-period divisibility: any return time `orbit m ≃ point` is a multiple of `n`. -/
theorem period_dvd_of_returns {spec : QuadSpec} {F : QuadPoly} {n : Nat}
    (orb : QuadPeriodicOrbit spec F n) (nPos : 0 < n) (m : Nat)
    (hRet : NamedEquivalent (orb.orbit m).name orb.point.name) : n ∣ m := by
  have hModZero : m % n = 0 := by
    cases hR : m % n with
    | zero => rfl
    | succ r =>
      have hRLt : r + 1 < n := by
        have := Nat.mod_lt m nPos
        omega0
      have hModEq : NamedEquivalent (orb.orbit 0).name (orb.orbit (r + 1)).name := by
        have h0 := orb.orbitZero
        have h1 : NamedEquivalent orb.point.name (orb.orbit (m % n)).name :=
          hRet.symm.trans (orb.iterate_mod_period m)
        rw [hR] at h1
        rw [h0]
        exact h1
      exact False.elim (match orb.separated 0 (r + 1) (Nat.succ_pos r) hRLt with
        | .inl lt => strict_not_equiv lt hModEq
        | .inr gt => strict_not_equiv gt hModEq.symm)
  exact Nat.dvd_of_mod_eq_zero hModZero

end QuadPeriodicOrbit

/-! ### Helper arithmetic and root isolation for `QuadPoly` -/

private theorem nat_le_max_left' (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  split
  · assumption
  · exact Nat.le_refl a

private theorem nat_le_max_right' (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  split
  · exact Nat.le_refl b
  · omega0

private def real_sub' {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name) :
    NamedEquivalent (a.sub b).name (a.sub b).conj.name := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  have hAg : NamedEquivalent (a.sub b).name (CoherentNamed.ofApproximation (sa.sub sb).toApproximation).name :=
    CoherentEvaluation.add_agrees a b.neg sa sb.neg (RealProjection.equivalent a ha)
      (CoherentEvaluation.neg_agrees b sb (RealProjection.equivalent b hb))
  have hS : ∀ k, (sa.sub sb).sample k = Gaussian.Basic.conj ((sa.sub sb).sample k) := fun k => by
    rw [GeometricApproximation.sub_sample, Gaussian.Basic.conj_eq_canonical]
    have haIm := RealProjection.source_sample_im a k
    have hbIm := RealProjection.source_sample_im b k
    apply Gaussian.Basic.ext
    · rfl
    · change (sa.sample k).im - (sb.sample k).im = -((sa.sample k).im - (sb.sample k).im)
      rw [haIm, hbIm]; ring1
  exact hAg.trans ((CoherentNamed.conj_geometricWith (sa.sub sb) (sa.sub sb)
    (NamedEquivalent.refl _) hS).symm.trans
    (CoherentNamed.conj_respects (first := CoherentNamed.ofApproximation (sa.sub sb).toApproximation) hAg.symm))

private def sub_pos_of_strict' {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name)
    (hLt : Strict b a) : Strict (Coherence.exact 0) (a.sub b) := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  have hAg : NamedEquivalent (a.sub b).name (CoherentNamed.ofApproximation (sa.sub sb).toApproximation).name :=
    CoherentEvaluation.add_agrees a b.neg sa sb.neg (RealProjection.equivalent a ha)
      (CoherentEvaluation.neg_agrees b sb (RealProjection.equivalent b hb))
  have hLt' : Strict (CoherentNamed.ofApproximation sb.toApproximation)
      (CoherentNamed.ofApproximation sa.toApproximation) :=
    ((hLt.replaceFirst (target := CoherentNamed.ofApproximation sb.toApproximation)
      (RealProjection.equivalent b hb)).2.val.replaceSecond
      (target := CoherentNamed.ofApproximation sa.toApproximation) (RealProjection.equivalent a ha)).2.val
  let m0 : Nat := Nat.max (show Nat from hLt'.firstState) (show Nat from hLt'.secondState)
  have h0Sub : Strict (Coherence.exact 0) (CoherentNamed.ofApproximation (sa.sub sb).toApproximation) :=
    { firstState := (Coherence.exact 0).name.state
      firstPersists := fun hv => hv
      secondState := m0
      secondPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
      gap := hLt'.gap
      positive := hLt'.positive
      lower := fun {v0 vs} hv0 hvs => by
        have hv0Eq : v0 = 0 := hv0
        obtain ⟨k, hk, hvsEq⟩ := hvs
        have hGap := hLt'.lower ⟨k, Nat.le_trans (nat_le_max_left' _ _) hk, rfl⟩
          ⟨k, Nat.le_trans (nat_le_max_right' _ _) hk, rfl⟩
        rw [hv0Eq, hvsEq]
        change hLt'.gap ≤ ((sa.sub sb).sample k).re - 0
        rw [GeometricApproximation.sub_sample]
        change hLt'.gap ≤ ((sa.sample k).re - (sb.sample k).re) - 0
        have e : ((sa.sample k).re - (sb.sample k).re) - 0 = (sa.sample k).re - (sb.sample k).re := by ring1
        rw [e]; exact hGap }
  exact (h0Sub.replaceSecond hAg.symm).2.val

private def sub_neg_of_strict' {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name)
    (hLt : Strict a b) : Strict (a.sub b) (Coherence.exact 0) := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  have hAg : NamedEquivalent (a.sub b).name (CoherentNamed.ofApproximation (sa.sub sb).toApproximation).name :=
    CoherentEvaluation.add_agrees a b.neg sa sb.neg (RealProjection.equivalent a ha)
      (CoherentEvaluation.neg_agrees b sb (RealProjection.equivalent b hb))
  have hLt' : Strict (CoherentNamed.ofApproximation sa.toApproximation)
      (CoherentNamed.ofApproximation sb.toApproximation) :=
    ((hLt.replaceFirst (target := CoherentNamed.ofApproximation sa.toApproximation)
      (RealProjection.equivalent a ha)).2.val.replaceSecond
      (target := CoherentNamed.ofApproximation sb.toApproximation) (RealProjection.equivalent b hb)).2.val
  let m0 : Nat := Nat.max (show Nat from hLt'.firstState) (show Nat from hLt'.secondState)
  have hSub0 : Strict (CoherentNamed.ofApproximation (sa.sub sb).toApproximation) (Coherence.exact 0) :=
    { firstState := m0
      firstPersists := fun ⟨k, _, hk⟩ => ⟨k, Nat.zero_le k, hk⟩
      secondState := (Coherence.exact 0).name.state
      secondPersists := fun hv => hv
      gap := hLt'.gap
      positive := hLt'.positive
      lower := fun {vs v0} hvs hv0 => by
        have hv0Eq : v0 = 0 := hv0
        obtain ⟨k, hk, hvsEq⟩ := hvs
        have hGap := hLt'.lower ⟨k, Nat.le_trans (nat_le_max_left' _ _) hk, rfl⟩
          ⟨k, Nat.le_trans (nat_le_max_right' _ _) hk, rfl⟩
        rw [hv0Eq, hvsEq]
        change hLt'.gap ≤ 0 - ((sa.sub sb).sample k).re
        rw [GeometricApproximation.sub_sample]
        change hLt'.gap ≤ 0 - ((sa.sample k).re - (sb.sample k).re)
        have e : 0 - ((sa.sample k).re - (sb.sample k).re) = (sb.sample k).re - (sa.sample k).re := by ring1
        rw [e]; exact hGap }
  exact (hSub0.replaceFirst hAg.symm).2.val

private def equiv_of_sub_zero' {a b : CoherentNamed}
    (h : NamedEquivalent (a.sub b).name (Coherence.exact 0).name) :
    NamedEquivalent a.name b.name := by
  let sa := GeometricApproximation.ofNamed a.name
  let sb := GeometricApproximation.ofNamed b.name
  have eqA := CoherentEvaluation.named_agrees a
  have eqB := CoherentEvaluation.named_agrees b
  have hAddB := coherentAdd_respects (a.sub b) (Coherence.exact 0) b b h (NamedEquivalent.refl _)
  have hL : NamedEquivalent ((a.sub b).add b).name a.name := by
    have hAg := CoherentEvaluation.add_agrees (a.sub b) b (sa.add sb.neg) sb
      (CoherentEvaluation.add_agrees a b.neg sa sb.neg eqA (CoherentEvaluation.neg_agrees b sb eqB)) eqB
    have hS : ∀ k, ((sa.add sb.neg).add sb).sample k = sa.sample k := fun k => by
      rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample, GeometricApproximation.neg_sample]
      ring1
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans eqA.symm)
  have hR : NamedEquivalent ((Coherence.exact 0).add b).name b.name := by
    have hAg := CoherentEvaluation.add_agrees (Coherence.exact 0) b (GeometricApproximation.exact 0) sb
      (CoherentEvaluation.exact_agrees 0) eqB
    have hS : ∀ k, ((GeometricApproximation.exact 0).add sb).sample k = sb.sample k := fun k => by
      rw [GeometricApproximation.add_sample, GeometricApproximation.exact_sample, zero_add]
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans eqB.symm)
  exact hL.symm.trans (hAddB.trans hR)

private theorem gaussian_sub_zero (z : Gaussian.Basic.Canonical) : z - 0 = z := by
  ring1

/-- Cancel a factor `a` whose geometric samples have a uniform positive norm-squared lower bound
from `a · b ≃ 0`, proving `b ≃ 0` without algebraic resultants. -/
def cancel_normPos_mul_zero {a b : CoherentNamed}
    {sa : GeometricApproximation} (eqA : NamedEquivalent a.name sa.toApproximation.toNamed)
    (N0 : Nat) (g2 : Rational) (hg2Pos : 0 < g2)
    (hBound : ∀ k, N0 ≤ k → g2 ≤ normSq (sa.sample k))
    (hZero : NamedEquivalent (a.mul b).name (Coherence.exact 0).name) :
    NamedEquivalent b.name (Coherence.exact 0).name := by
  let sb := GeometricApproximation.ofNamed b.name
  let z0 := GeometricApproximation.exact 0
  have hProdZero : NamedEquivalent (CoherentNamed.ofApproximation (sa.mul sb).toApproximation).name
      (Coherence.exact 0).name :=
    (CoherentEvaluation.mul_agrees a b sa sb eqA (CoherentEvaluation.named_agrees b)).symm.trans hZero
  have hProdEq : Equivalence.Equivalent (sa.mul sb).toApproximation z0.toApproximation :=
    ((Equivalence.Equivalent.toNamed_sampling (sa.mul sb).toApproximation).symm.trans
      (hProdZero.trans (CoherentEvaluation.exact_agrees 0))).trans
        (Equivalence.Equivalent.toNamed_sampling z0.toApproximation)
  have hBZeroEq : Equivalence.Equivalent sb.toApproximation z0.toApproximation :=
    ⟨fun leftStart rightStart target hTarget =>
      have hPTPos : 0 < g2 * target := mul_pos_direct hg2Pos hTarget
      let cmp := hProdEq.compare (Nat.max leftStart N0) rightStart (g2 * target) hPTPos
      { leftIndex := cmp.leftIndex
        rightIndex := cmp.rightIndex
        left_ge := Nat.le_trans (nat_le_max_left' leftStart N0) cmp.left_ge
        right_ge := cmp.right_ge
        close := fun {i j} hi hj => by
          have hClose : normSq ((sa.mul sb).sample i - z0.sample j) < g2 * target := cmp.close hi hj
          have hiN0 : N0 ≤ i :=
            Nat.le_trans (Nat.le_trans (nat_le_max_right' leftStart N0) cmp.left_ge) hi
          have hNormA : g2 ≤ normSq (sa.sample i) := hBound i hiN0
          have hProdNorm : normSq ((sa.mul sb).sample i - z0.sample j) =
              normSq (sa.sample i) * normSq (sb.sample i - z0.sample j) := by
            dsimp only [z0]
            rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
                gaussian_sub_zero, gaussian_sub_zero]
            exact normSq_mul (sa.sample i) (sb.sample i)
          rw [hProdNorm] at hClose
          have hNormBNn : 0 ≤ normSq (sb.sample i - z0.sample j) := normSq_nonneg _
          have hLt : g2 * normSq (sb.sample i - z0.sample j) < g2 * target :=
            (mul_le_mul_of_nonneg_right_direct hNormA hNormBNn).trans_lt hClose
          have hInv := mul_lt_mul_of_pos_left_direct (inv_pos_direct hg2Pos) hLt
          rw [← mul_assoc, Rat.Fraction.Field.inv_mul_cancel g2 hg2Pos.ne', one_mul,
              ← mul_assoc, Rat.Fraction.Field.inv_mul_cancel g2 hg2Pos.ne', one_mul] at hInv
          exact hInv }⟩
  exact (CoherentEvaluation.named_agrees b).trans
    (hBZeroEq.toNamed.trans (CoherentEvaluation.exact_agrees 0).symm)

/-- Try to certify a uniform positive norm-squared lower bound on `GeometricApproximation.ofNamed y.name`
by inspecting stages upward from `k` for `fuel` steps without algebraic resultants. -/
private def tryDecideNormPosUp (y : CoherentNamed) :
    Nat → Nat → Option (Σ' (N0 : Nat) (g2 : Rational), 0 < g2 ∧
      ∀ m, N0 ≤ m → g2 ≤ normSq ((GeometricApproximation.ofNamed y.name).sample m))
  | _, 0 => none
  | k, fuel + 1 =>
    let sy := GeometricApproximation.ofNamed y.name
    let n := normSq (sy.sample k)
    let err := quarterRadius sy.errorScale k
    let qtr : Rational := 1 / 4
    if hPos : 4 * err < n then
      have hErrNn : 0 ≤ err := quarterRadius_nonneg sy.errorScale_nonneg k
      have hNPos : 0 < n := (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) hErrNn).trans_lt hPos
      some ⟨k, qtr * n, mul_pos_direct (by decide) hNPos, fun m hm => by
        have hTri := normSq_sub_le_via (sy.sample k) (sy.sample m) 0
        rw [gaussian_sub_zero, gaussian_sub_zero, normSq_sub_symm] at hTri
        have hClose : normSq (sy.sample m - sy.sample k) ≤ err := sy.later_close hm
        have h1 : n ≤ 2 * (err + normSq (sy.sample m)) :=
          hTri.trans (mul_le_mul_of_nonneg_left_direct (add_le_add_right_direct hClose _) (by decide))
        have h2 : 2 * n ≤ 4 * err + 4 * normSq (sy.sample m) := by
          have hM := mul_le_mul_of_nonneg_left_direct h1 (by decide : (0 : Rational) ≤ 2)
          have eR : 2 * (2 * (err + normSq (sy.sample m))) = 4 * err + 4 * normSq (sy.sample m) := by ring1
          rwa [eR] at hM
        have h3 : n < 4 * normSq (sy.sample m) := by
          have hLe := h2.trans_lt (add_lt_add_right_direct hPos (4 * normSq (sy.sample m)))
          have hSub := sub_lt_sub_right_direct hLe n
          have eL : 2 * n - n = n := by ring1
          have eR : n + 4 * normSq (sy.sample m) - n = 4 * normSq (sy.sample m) := by ring1
          rwa [eL, eR] at hSub
        have h4 := mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < qtr) h3
        have hQ4 : qtr * 4 = 1 := by decide
        have eR : qtr * (4 * normSq (sy.sample m)) = (qtr * 4) * normSq (sy.sample m) := by ring1
        rw [eR, hQ4, one_mul] at h4
        exact h4.le⟩
    else tryDecideNormPosUp y (k + 1) fuel

/-- Cancel a strictly nonzero real factor (`a > 0` or `a < 0`) from `a · b ≃ 0` via direct
Archimedean norm-squared division without algebraic resultants. -/
def cancel_nonzero_mul_zero {a b : CoherentNamed}
    (aReal : NamedEquivalent a.name a.conj.name)
    (haNz : Strict (Coherence.exact 0) a ⊕ Strict a (Coherence.exact 0))
    (hZero : NamedEquivalent (a.mul b).name (Coherence.exact 0).name) :
    NamedEquivalent b.name (Coherence.exact 0).name := by
  match tryDecideNormPosUp a 0 12 with
  | some ⟨N0, g2, hg2Pos, hBound⟩ =>
    exact cancel_normPos_mul_zero (CoherentEvaluation.named_agrees a) N0 g2 hg2Pos hBound hZero
  | none =>
  let sa := RealProjection.source a
  cases haNz with
  | inl haPos =>
    have h1 : Strict (Coherence.exact 0) (CoherentNamed.ofApproximation sa.toApproximation) :=
      (haPos.replaceSecond (RealProjection.equivalent a aReal)).2.val
    exact cancel_normPos_mul_zero (RealProjection.equivalent a aReal)
      h1.secondState (h1.gap * h1.gap) (mul_pos_direct h1.positive h1.positive)
      (fun k hk => by
        have hLow : h1.gap ≤ (sa.sample k).re - 0 := h1.lower rfl ⟨k, hk, rfl⟩
        have hGnn : 0 ≤ h1.gap := h1.positive.le
        have hReNn : 0 ≤ (sa.sample k).re - 0 := hGnn.trans hLow
        have hSq : h1.gap * h1.gap ≤ ((sa.sample k).re - 0) * ((sa.sample k).re - 0) :=
          (mul_le_mul_of_nonneg_left_direct hLow hGnn).trans
            (mul_le_mul_of_nonneg_right_direct hLow hReNn)
        have hPow : ((sa.sample k).re - 0) * ((sa.sample k).re - 0) = ((sa.sample k).re - 0) ^ 2 := by ring1
        rw [hPow] at hSq
        have hNorm := re_sub_sq_le_basic_normSq (sa.sample k) 0
        rw [gaussian_sub_zero] at hNorm
        exact hSq.trans hNorm) hZero
  | inr haNeg =>
    have h1 : Strict (CoherentNamed.ofApproximation sa.toApproximation) (Coherence.exact 0) :=
      (haNeg.replaceFirst (RealProjection.equivalent a aReal)).2.val
    exact cancel_normPos_mul_zero (RealProjection.equivalent a aReal)
      h1.firstState (h1.gap * h1.gap) (mul_pos_direct h1.positive h1.positive)
      (fun k hk => by
        have hLow : h1.gap ≤ 0 - (sa.sample k).re := h1.lower ⟨k, hk, rfl⟩ rfl
        have hGnn : 0 ≤ h1.gap := h1.positive.le
        have hNegNn : 0 ≤ 0 - (sa.sample k).re := hGnn.trans hLow
        have hSq : h1.gap * h1.gap ≤ (0 - (sa.sample k).re) * (0 - (sa.sample k).re) :=
          (mul_le_mul_of_nonneg_left_direct hLow hGnn).trans
            (mul_le_mul_of_nonneg_right_direct hLow hNegNn)
        have hPow : (0 - (sa.sample k).re) * (0 - (sa.sample k).re) = ((sa.sample k).re - 0) ^ 2 := by ring1
        rw [hPow] at hSq
        have hNorm := re_sub_sq_le_basic_normSq (sa.sample k) 0
        rw [gaussian_sub_zero] at hNorm
        exact hSq.trans hNorm) hZero

/-- Evaluating the exact-zero sidecar's linear factor `X - 0` at `valG` is equivalent to `valG`. -/
private def eval_zeroSidecar_id (valG : CoherentNamed) :
    NamedEquivalent
      (Horner.polynomialEval (Sidecar.ofRational (RationalSidecar.exact 0)).polynomial valG).name
      valG.name := by
  have hZPoly : (Sidecar.ofRational (RationalSidecar.exact 0)).polynomial.coeffs = [1, 0] := by
    change [1, -(0 : Data.Gaussian.Basic.Canonical)] = [1, 0]
    rw [neg_zero]
  unfold Horner.polynomialEval
  rw [hZPoly]
  let sv := GeometricApproximation.ofNamed valG.name
  let z0 := GeometricApproximation.exact 0
  let z1 := GeometricApproximation.exact 1
  have eqV := CoherentEvaluation.named_agrees valG
  have hAg := CoherentEvaluation.add_agrees _ _ (((z0.mul sv).add z1).mul sv) z0
    (CoherentEvaluation.mul_agrees _ _ ((z0.mul sv).add z1) sv
      (CoherentEvaluation.add_agrees _ _ (z0.mul sv) z1
        (CoherentEvaluation.mul_agrees _ _ z0 sv (CoherentEvaluation.exact_agrees 0) eqV)
        (CoherentEvaluation.exact_agrees 1)) eqV)
    (CoherentEvaluation.exact_agrees 0)
  have hS : ∀ k, ((((z0.mul sv).add z1).mul sv).add z0).sample k = sv.sample k := fun k => by
    dsimp only [z0, z1]
    simp only [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
        GeometricApproximation.exact_sample]
    ring1
  exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans eqV.symm)

/-- Coherent multiplication commutes up to operational equivalence. -/
private def mul_comm_coherent (a b : CoherentNamed) :
    NamedEquivalent (a.mul b).name (b.mul a).name := by
  let s1 := GeometricApproximation.ofNamed a.name
  let s2 := GeometricApproximation.ofNamed b.name
  have h1 := CoherentEvaluation.mul_agrees a b s1 s2
    (CoherentEvaluation.named_agrees a) (CoherentEvaluation.named_agrees b)
  have h2 := CoherentEvaluation.mul_agrees b a s2 s1
    (CoherentEvaluation.named_agrees b) (CoherentEvaluation.named_agrees a)
  have hS : ∀ k, (s1.mul s2).sample k = (s2.mul s1).sample k := fun k => by
    rw [GeometricApproximation.mul_sample, GeometricApproximation.mul_sample]; ring1
  exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq
    (s1.mul s2).toApproximation (s2.mul s1).toApproximation hS).toNamed.trans h2.symm)

/-- Isolate an algebraic real root `r ∈ (u, v)` of a quadratic-field polynomial `G ∈ ℚ(√d)[X]`
given strict opposite signs `G(u) < 0 < G(v)` or `G(v) < 0 < G(u)`. -/
def isolateQuadRootBetween (spec : QuadSpec) (G : QuadPoly) {u v : CoherentNamed}
    (uOwner : Sidecar u) (vOwner : Sidecar v)
    (uReal : NamedEquivalent u.name u.conj.name) (vReal : NamedEquivalent v.name v.conj.name)
    (uLtV : Strict u v)
    (hSign :
      (Strict (G.evalCoherent spec.sqrtD u) (Coherence.exact 0) ×
       Strict (Coherence.exact 0) (G.evalCoherent spec.sqrtD v)) ⊕
      (Strict (Coherence.exact 0) (G.evalCoherent spec.sqrtD u) ×
       Strict (G.evalCoherent spec.sqrtD v) (Coherence.exact 0))) :
    Σ (r : CoherentNamed), Sidecar r × NamedEquivalent r.name r.conj.name ×
      Strict u r × Strict r v × NamedEquivalent (G.evalCoherent spec.sqrtD r).name (Coherence.exact 0).name := by
  let zOwner : Sidecar (Coherence.exact 0) := Sidecar.ofRational (RationalSidecar.exact 0)
  have zReal : NamedEquivalent (Coherence.exact 0).name (Coherence.exact 0).conj.name :=
    CoherentNamed.conj_exact 0
  have hDiff : Strict (G.evalCoherent spec.sqrtD u) (G.evalCoherent spec.sqrtD v) ⊕
      Strict (G.evalCoherent spec.sqrtD v) (G.evalCoherent spec.sqrtD u) :=
    match hSign with
    | .inl ⟨hU, hV⟩ => .inl (hU.trans hV)
    | .inr ⟨hU, hV⟩ => .inr (hV.trans hU)
  have hZNz : zOwner.polynomial.isZero = false :=
    Polynomial.Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos zOwner.residual.degreePositive
  have ⟨hHNz, hHDegOfRoot⟩ :=
    gaussNormPoly_nonzero_of_imageDiff spec G zOwner.polynomial hZNz uReal vReal uLtV hDiff
  let H := QuadPoly.gaussNormPoly spec.d zOwner.polynomial G
  let ⟨span, loIn, hiIn⟩ := enclosingSpan uReal vReal
  let bank := isolateTotal H hHNz span none 2000
  let rec findIn :
      (sites : List (TotalRealSite H)) →
      (Σ (r : CoherentNamed), Sidecar r × NamedEquivalent r.name r.conj.name ×
        Strict u r × Strict r v × NamedEquivalent (G.evalCoherent spec.sqrtD r).name (Coherence.exact 0).name) ⊕
      PLift (∀ s ∈ sites,
        Nonempty (Weak s.channel u) ∨ Nonempty (Weak v s.channel) ∨
        Nonempty (Strict (G.evalCoherent spec.sqrtD s.channel) (Coherence.exact 0)) ∨
        Nonempty (Strict (Coherence.exact 0) (G.evalCoherent spec.sqrtD s.channel)))
    | [] => .inr ⟨fun _ hm => by cases hm⟩
    | s :: rest =>
      match (Sidecar.compareOrder uOwner s.owner uReal s.real).order with
      | .inl eqU =>
        match findIn rest with
        | .inl hit => .inl hit
        | .inr ⟨hRest⟩ => .inr ⟨fun x hx => by
            cases hx with
            | head => exact Or.inl ⟨.inr eqU.symm⟩
            | tail _ hm => exact hRest x hm⟩
      | .inr (.inr gtU) =>
        match findIn rest with
        | .inl hit => .inl hit
        | .inr ⟨hRest⟩ => .inr ⟨fun x hx => by
            cases hx with
            | head => exact Or.inl ⟨.inl gtU⟩
            | tail _ hm => exact hRest x hm⟩
      | .inr (.inl ltU) =>
        match (Sidecar.compareOrder s.owner vOwner s.real vReal).order with
        | .inl eqV =>
          match findIn rest with
          | .inl hit => .inl hit
          | .inr ⟨hRest⟩ => .inr ⟨fun x hx => by
              cases hx with
              | head => exact Or.inr (Or.inl ⟨.inr eqV.symm⟩)
              | tail _ hm => exact hRest x hm⟩
        | .inr (.inr gtV) =>
          match findIn rest with
          | .inl hit => .inl hit
          | .inr ⟨hRest⟩ => .inr ⟨fun x hx => by
              cases hx with
              | head => exact Or.inr (Or.inl ⟨.inl gtV⟩)
              | tail _ hm => exact hRest x hm⟩
        | .inr (.inl ltV) =>
          let valG := G.evalCoherent spec.sqrtD s.channel
          let valGReal := G.evalCoherent_real spec s.real
          let pairAB := QuadPoly.gaussSubstPair spec.d zOwner.polynomial G
          let conjVal := (Horner.polynomialEval pairAB.1 s.channel).sub
            (spec.sqrtD.mul (Horner.polynomialEval pairAB.2 s.channel))
          -- Fast Archimedean decision before invoking algebraic sidecar evaluation!
          let fastCheck :
              NamedEquivalent valG.name (Coherence.exact 0).name ⊕
              Strict valG (Coherence.exact 0) ⊕ Strict (Coherence.exact 0) valG :=
            match tryDecideSignUp valG (1 / 16) (by decide) 10 with
            | some (.inl gt0) => .inr (.inr gt0)
            | some (.inr lt0) => .inr (.inl lt0)
            | none =>
              match tryDecideNormPosUp conjVal 0 12 with
              | some ⟨N0, g2, hg2Pos, hBound⟩ =>
                .inl (by
                  have hHZero : NamedEquivalent (Horner.polynomialEval H s.channel).name (Coherence.exact 0).name :=
                    s.equation
                  have hFactor := (QuadPoly.eval_gaussNormPoly spec zOwner.polynomial G s.channel).2
                  have hMulZero : NamedEquivalent
                      ((Horner.polynomialEval zOwner.polynomial valG).mul conjVal).name (Coherence.exact 0).name :=
                    hFactor.symm.trans hHZero
                  have hComm := mul_comm_coherent conjVal (Horner.polynomialEval zOwner.polynomial valG)
                  have hEvalZ0 : NamedEquivalent (Horner.polynomialEval zOwner.polynomial valG).name
                      (Coherence.exact 0).name :=
                    cancel_normPos_mul_zero (CoherentEvaluation.named_agrees conjVal) N0 g2 hg2Pos hBound
                      (hComm.trans hMulZero)
                  exact (eval_zeroSidecar_id valG).symm.trans hEvalZ0)
              | none =>
                match (Sidecar.compareOrder (G.evalSidecar spec.sqrtDOwner s.owner) zOwner
                    valGReal zReal).order with
                | .inl eq0 => .inl eq0
                | .inr (.inl lt0) => .inr (.inl lt0)
                | .inr (.inr gt0) => .inr (.inr gt0)
          match fastCheck with
          | .inl eq0 => .inl ⟨s.channel, s.owner, s.real, ltU, ltV, eq0⟩
          | .inr (.inl lt0) =>
            match findIn rest with
            | .inl hit => .inl hit
            | .inr ⟨hRest⟩ => .inr ⟨fun x hx => by
                cases hx with
                | head => exact Or.inr (Or.inr (Or.inl ⟨lt0⟩))
                | tail _ hm => exact hRest x hm⟩
          | .inr (.inr gt0) =>
            match findIn rest with
            | .inl hit => .inl hit
            | .inr ⟨hRest⟩ => .inr ⟨fun x hx => by
                cases hx with
                | head => exact Or.inr (Or.inr (Or.inr ⟨gt0⟩))
                | tail _ hm => exact hRest x hm⟩
  match findIn bank.sites with
  | .inl hit => exact hit
  | .inr ⟨hAllOut⟩ =>
    exact False.elim (by
      let res := quadPreimageOfSignChange spec G uReal vReal zOwner zReal uLtV hSign
      have hHZero := gaussNormPoly_vanishes_of_hit spec G zOwner res.imageEq
      let hRes := residualOfZero H (hHDegOfRoot hHZero) hHZero
      refine bank.noRootAway res.rootReal hRes (loIn.trans res.leftStrict) (res.rightStrict.trans hiIn) ?_
      intro s hsMem
      cases hAllOut s hsMem with
      | inl hLeU => obtain ⟨w⟩ := hLeU; exact Or.inr ⟨strict_of_weak_strict w res.leftStrict⟩
      | inr hRest =>
        cases hRest with
        | inl hGeV => obtain ⟨w⟩ := hGeV; exact Or.inl ⟨strict_of_strict_weak res.rightStrict w⟩
        | inr hSignS =>
          cases hSignS with
          | inl hLt0 =>
            obtain ⟨lt0⟩ := hLt0
            match strictOrOfQuadEvalStrict spec G res.rootReal s.real
                (.inl (lt0.replaceSecond res.imageEq.symm).2.val) with
            | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩
          | inr hGt0 =>
            obtain ⟨gt0⟩ := hGt0
            match strictOrOfQuadEvalStrict spec G res.rootReal s.real
                (.inr (gt0.replaceFirst res.imageEq.symm).2.val) with
            | .inl h => exact Or.inl ⟨h⟩ | .inr h => exact Or.inr ⟨h⟩)

/-! ### Covering chains and closed-chain fixed points -/

/-- Iterate `F.evalCoherent spec.sqrtD` `k` times starting from `x`. -/
def evalIter (spec : QuadSpec) (F : QuadPoly) : Nat → CoherentNamed → CoherentNamed
  | 0, x => x
  | k + 1, x => F.evalCoherent spec.sqrtD (evalIter spec F k x)

/-- Operational realness of `evalIter spec F k x`. -/
def evalIter_real (spec : QuadSpec) (F : QuadPoly) {x : CoherentNamed}
    (xReal : NamedEquivalent x.name x.conj.name) :
    ∀ k, NamedEquivalent (evalIter spec F k x).name (evalIter spec F k x).conj.name
  | 0 => xReal
  | k + 1 => F.evalCoherent_real spec (evalIter_real spec F xReal k)

/-- Congruence of `evalIter spec F k` across `NamedEquivalent`. -/
def evalIter_congr (spec : QuadSpec) (F : QuadPoly) :
    ∀ (k : Nat) {x y : CoherentNamed},
      NamedEquivalent x.name y.name →
      NamedEquivalent (evalIter spec F k x).name (evalIter spec F k y).name
  | 0, _, _, h => h
  | k + 1, _, _, h => F.evalCoherent_congr spec (evalIter_congr spec F k h)

/-- `evalIter spec F k x` agrees with `(F.iterate spec.d k).evalCoherent spec.sqrtD x`. -/
def evalIter_eq_iterate (spec : QuadSpec) (F : QuadPoly) (x : CoherentNamed) :
    ∀ k, NamedEquivalent (evalIter spec F k x).name
      ((F.iterate spec.d k).evalCoherent spec.sqrtD x).name
  | 0 => (QuadPoly.evalCoherent_varX spec x).symm
  | k + 1 =>
    (F.evalCoherent_congr spec (evalIter_eq_iterate spec F x k)).trans
      (QuadPoly.evalCoherent_iterate_succ spec F k x).symm

/-- Algebraic `Sidecar` for `evalIter spec F k x`. -/
def evalIter_sidecar (spec : QuadSpec) (F : QuadPoly) {x : CoherentNamed} (xOwner : Sidecar x) :
    ∀ k, Sidecar (evalIter spec F k x)
  | 0 => xOwner
  | k + 1 => F.evalSidecar spec.sqrtDOwner (evalIter_sidecar spec F xOwner k)

set_option genInjectivity false in
/-- A covering chain `iv_0 → iv_1 → ... → iv_m` under `F ∈ ℚ(√d)[X]`. -/
private inductive QuadChain (spec : QuadSpec) (F : QuadPoly) : OwnedInterval → OwnedInterval → Nat → Type 2 where
  | single (iv : OwnedInterval) : QuadChain spec F iv iv 0
  | step {src mid last : OwnedInterval} {n : Nat}
      (cover : QuadCovers spec F src mid)
      (tail : QuadChain spec F mid last n) :
      QuadChain spec F src last (n + 1)

constructive_injectivity QuadChain

private def QuadChain.intervalAt {spec : QuadSpec} {F : QuadPoly} {first last : OwnedInterval} :
    {n : Nat} → QuadChain spec F first last n → (k : Nat) → k ≤ n → OwnedInterval
  | 0, .single iv, _, _ => iv
  | _ + 1, .step (src := src) _ _, 0, _ => src
  | _ + 1, .step _ tail, k + 1, hk => tail.intervalAt k (Nat.le_of_succ_le_succ hk)

private def QuadChain.pullback {spec : QuadSpec} {F : QuadPoly} {first last : OwnedInterval} :
    {n : Nat} → (ch : QuadChain spec F first last n) →
    Σ (iv : IntervalWithin first.left first.right),
      ((NamedEquivalent (evalIter spec F n iv.left).name last.left.name ×
        NamedEquivalent (evalIter spec F n iv.right).name last.right.name) ⊕
       (NamedEquivalent (evalIter spec F n iv.left).name last.right.name ×
        NamedEquivalent (evalIter spec F n iv.right).name last.left.name)) ×
      ((pt : IntervalWithin.Point iv) → ∀ k (hk : k ≤ n),
        Weak (ch.intervalAt k hk).left (evalIter spec F k pt.channel) ×
        Weak (evalIter spec F k pt.channel) (ch.intervalAt k hk).right)
  | 0, .single iv =>
    ⟨⟨iv.left, iv.right, iv.leftOwner, iv.rightOwner, iv.leftReal, iv.rightReal, iv.order,
      .inr (NamedEquivalent.refl _), .inr (NamedEquivalent.refl _)⟩,
      .inl ⟨NamedEquivalent.refl _, NamedEquivalent.refl _⟩,
      fun pt k hk => by
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0
        exact ⟨pt.lower, pt.upper⟩⟩
  | n + 1, .step (src := src) (mid := mid) cover tail =>
    let ⟨tailIv, tailEp, tailIn⟩ := tail.pullback
    let pb := quadPullbackStep spec F src mid cover tailIv
    let epImgs :
        (NamedEquivalent (evalIter spec F (n + 1) pb.interval.left).name last.left.name ×
         NamedEquivalent (evalIter spec F (n + 1) pb.interval.right).name last.right.name) ⊕
        (NamedEquivalent (evalIter spec F (n + 1) pb.interval.left).name last.right.name ×
         NamedEquivalent (evalIter spec F (n + 1) pb.interval.right).name last.left.name) := by
      have hShift : ∀ (k : Nat) (x : CoherentNamed),
          evalIter spec F (k + 1) x = evalIter spec F k (F.evalCoherent spec.sqrtD x) := fun k x => by
        induction k with
        | zero => rfl
        | succ m ih => change F.evalCoherent spec.sqrtD (evalIter spec F (m + 1) x) = _; rw [ih]; rfl
      have hStepL := hShift n pb.interval.left
      have hStepR := hShift n pb.interval.right
      cases pb.endpointImages with
      | inl p =>
        cases tailEp with
        | inl q =>
          exact .inl ⟨hStepL ▸ (evalIter_congr spec F n p.1).trans q.1,
                      hStepR ▸ (evalIter_congr spec F n p.2).trans q.2⟩
        | inr q =>
          exact .inr ⟨hStepL ▸ (evalIter_congr spec F n p.1).trans q.1,
                      hStepR ▸ (evalIter_congr spec F n p.2).trans q.2⟩
      | inr p =>
        cases tailEp with
        | inl q =>
          exact .inr ⟨hStepL ▸ (evalIter_congr spec F n p.1).trans q.2,
                      hStepR ▸ (evalIter_congr spec F n p.2).trans q.1⟩
        | inr q =>
          exact .inl ⟨hStepL ▸ (evalIter_congr spec F n p.1).trans q.2,
                      hStepR ▸ (evalIter_congr spec F n p.2).trans q.1⟩
    let memAt : (pt : IntervalWithin.Point pb.interval) → ∀ k (hk : k ≤ n + 1),
        Weak ((QuadChain.step cover tail).intervalAt k hk).left (evalIter spec F k pt.channel) ×
        Weak (evalIter spec F k pt.channel) ((QuadChain.step cover tail).intervalAt k hk).right := fun pt k hk =>
      match k with
      | 0 => ⟨pt.outer.lowerBound, pt.outer.upperBound⟩
      | j + 1 =>
        let imgIn := pb.imageIn pt
        let ptNext : IntervalWithin.Point tailIv :=
          ⟨F.evalCoherent spec.sqrtD pt.channel, F.evalSidecar spec.sqrtDOwner pt.owner,
            F.evalCoherent_real spec pt.real, imgIn.1, imgIn.2⟩
        let hTail := tailIn ptNext j (Nat.le_of_succ_le_succ hk)
        have hShift : evalIter spec F (j + 1) pt.channel =
            evalIter spec F j (F.evalCoherent spec.sqrtD pt.channel) := by
          clear hTail imgIn ptNext hk
          induction j with
          | zero => rfl
          | succ m ih => change F.evalCoherent spec.sqrtD (evalIter spec F (m + 1) pt.channel) = _; rw [ih]; rfl
        hShift ▸ hTail
    ⟨pb.interval, epImgs, memAt⟩

/-- Extract an algebraic fixed point `F^[n](r) ≃ r` with full itinerary containment from a closed
covering chain `iv0 → ... → iv0` of length `n > 0`. -/
private def fixedPointFromClosedQuadChain {spec : QuadSpec} {F : QuadPoly} {iv0 : OwnedInterval}
    {n : Nat} (_nPos : 0 < n) (ch : QuadChain spec F iv0 iv0 n) :
    Σ (r : CoherentNamed), Sidecar r × NamedEquivalent r.name r.conj.name ×
      NamedEquivalent (evalIter spec F n r).name r.name ×
      (∀ k (hk : k ≤ n),
        Weak (ch.intervalAt k hk).left (evalIter spec F k r) ×
        Weak (evalIter spec F k r) (ch.intervalAt k hk).right) := by
  let ⟨iv, epImgs, memAt⟩ := ch.pullback
  let G : QuadPoly := (F.iterate spec.d n).sub QuadPoly.varX
  let zOwner : Sidecar (Coherence.exact 0) := Sidecar.ofRational (RationalSidecar.exact 0)
  have zReal : NamedEquivalent (Coherence.exact 0).name (Coherence.exact 0).conj.name :=
    CoherentNamed.conj_exact 0
  have hGEq : ∀ (x : CoherentNamed),
      NamedEquivalent (G.evalCoherent spec.sqrtD x).name ((evalIter spec F n x).sub x).name := fun x =>
    (QuadPoly.evalCoherent_sub spec (F.iterate spec.d n) QuadPoly.varX x).trans
      (Name.Coherent.Law.Arithmetic.subtraction_respects _ _ _ _
        (evalIter_eq_iterate spec F x n).symm (QuadPoly.evalCoherent_varX spec x)).equivalent
  let hLeftPt : IntervalWithin.Point iv :=
    ⟨iv.left, iv.leftOwner, iv.leftReal, .inr (NamedEquivalent.refl _), .inl iv.order⟩
  let hRightPt : IntervalWithin.Point iv :=
    ⟨iv.right, iv.rightOwner, iv.rightReal, .inl iv.order, .inr (NamedEquivalent.refl _)⟩
  match (Sidecar.compareOrder (G.evalSidecar spec.sqrtDOwner iv.leftOwner) zOwner
      (G.evalCoherent_real spec iv.leftReal) zReal).order with
  | .inl eqL =>
    have hFix : NamedEquivalent (evalIter spec F n iv.left).name iv.left.name :=
      equiv_of_sub_zero' ((hGEq iv.left).symm.trans eqL)
    exact ⟨iv.left, iv.leftOwner, iv.leftReal, hFix, memAt hLeftPt⟩
  | .inr dirL =>
    match (Sidecar.compareOrder (G.evalSidecar spec.sqrtDOwner iv.rightOwner) zOwner
        (G.evalCoherent_real spec iv.rightReal) zReal).order with
    | .inl eqR =>
      have hFix : NamedEquivalent (evalIter spec F n iv.right).name iv.right.name :=
        equiv_of_sub_zero' ((hGEq iv.right).symm.trans eqR)
      exact ⟨iv.right, iv.rightOwner, iv.rightReal, hFix, memAt hRightPt⟩
    | .inr dirR =>
      have hSign :
          (Strict (G.evalCoherent spec.sqrtD iv.left) (Coherence.exact 0) ×
           Strict (Coherence.exact 0) (G.evalCoherent spec.sqrtD iv.right)) ⊕
          (Strict (Coherence.exact 0) (G.evalCoherent spec.sqrtD iv.left) ×
           Strict (G.evalCoherent spec.sqrtD iv.right) (Coherence.exact 0)) := by
        cases dirL with
        | inl ltL =>
          cases dirR with
          | inr gtR => exact .inl ⟨ltL, gtR⟩
          | inl ltR =>
            -- Both `G(u) < 0` and `G(v) < 0` contradicts `F^[n](u) ≥ u` or `F^[n](v) ≥ v`!
            exact False.elim (by
              cases epImgs with
              | inl p =>
                -- `F^[n](v) ≃ iv0.right ≥ v` ⇒ `0 ≤ F^[n](v) - v ≃ G(v)` contradicts `ltR`!
                have hGe : Weak iv.right (evalIter spec F n iv.right) :=
                  weakTrans iv.upperInside (.inr p.2.symm)
                cases hGe with
                | inl hLt =>
                  have hPos := (sub_pos_of_strict' (evalIter_real spec F iv.rightReal n) iv.rightReal hLt).replaceSecond
                    (hGEq iv.right).symm
                  exact ltR.not_reverse ⟨hPos.2.val⟩
                | inr hEq =>
                  have h0 : NamedEquivalent (G.evalCoherent spec.sqrtD iv.right).name (Coherence.exact 0).name := by
                    have hSub := (hGEq iv.right).trans
                      (Name.Coherent.Law.Arithmetic.subtraction_respects _ _ iv.right iv.right
                        hEq.symm (NamedEquivalent.refl _)).equivalent
                    let sr := GeometricApproximation.ofNamed iv.right.name
                    have hAg := CoherentEvaluation.add_agrees iv.right iv.right.neg sr sr.neg
                      (CoherentEvaluation.named_agrees _)
                      (CoherentEvaluation.neg_agrees _ _ (CoherentEvaluation.named_agrees _))
                    have hS : ∀ k, (sr.add sr.neg).sample k = (GeometricApproximation.exact 0).sample k := fun k => by
                      rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
                          GeometricApproximation.exact_sample]; ring1
                    have hEq0 := (Sequence.Equivalence.approximationEquivalentOfSamplesEq
                      (sr.add sr.neg).toApproximation (GeometricApproximation.exact 0).toApproximation hS).toNamed
                    exact hSub.trans (hAg.trans (hEq0.trans (CoherentEvaluation.exact_agrees 0).symm))
                  exact strict_not_equiv ltR h0
              | inr p =>
                -- `F^[n](u) ≃ iv0.right > u` ⇒ `0 < G(u)` contradicts `ltL`!
                have hLt : Strict iv.left (evalIter spec F n iv.left) :=
                  (strict_of_strict_weak iv.order iv.upperInside).replaceSecond p.1.symm |>.2.val
                have hPos := (sub_pos_of_strict' (evalIter_real spec F iv.leftReal n) iv.leftReal hLt).replaceSecond
                  (hGEq iv.left).symm
                exact ltL.not_reverse ⟨hPos.2.val⟩)
        | inr gtL =>
          cases dirR with
          | inl ltR => exact .inr ⟨gtL, ltR⟩
          | inr gtR =>
            -- Both `0 < G(u)` and `0 < G(v)` contradicts `F^[n](u) ≤ u` or `F^[n](v) ≤ v`!
            exact False.elim (by
              cases epImgs with
              | inl p =>
                -- `F^[n](u) ≃ iv0.left ≤ u` ⇒ `G(u) ≤ 0` contradicts `gtL`!
                have hLe : Weak (evalIter spec F n iv.left) iv.left :=
                  weakTrans (.inr p.1) iv.lowerInside
                cases hLe with
                | inl hLt =>
                  have hNeg := (sub_neg_of_strict' (evalIter_real spec F iv.leftReal n) iv.leftReal hLt).replaceFirst
                    (hGEq iv.left).symm
                  exact gtL.not_reverse ⟨hNeg.2.val⟩
                | inr hEq =>
                  have h0 : NamedEquivalent (G.evalCoherent spec.sqrtD iv.left).name (Coherence.exact 0).name := by
                    have hSub := (hGEq iv.left).trans
                      (Name.Coherent.Law.Arithmetic.subtraction_respects _ _ iv.left iv.left
                        hEq (NamedEquivalent.refl _)).equivalent
                    let sr := GeometricApproximation.ofNamed iv.left.name
                    have hAg := CoherentEvaluation.add_agrees iv.left iv.left.neg sr sr.neg
                      (CoherentEvaluation.named_agrees _)
                      (CoherentEvaluation.neg_agrees _ _ (CoherentEvaluation.named_agrees _))
                    have hS : ∀ k, (sr.add sr.neg).sample k = (GeometricApproximation.exact 0).sample k := fun k => by
                      rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
                          GeometricApproximation.exact_sample]; ring1
                    have hEq0 := (Sequence.Equivalence.approximationEquivalentOfSamplesEq
                      (sr.add sr.neg).toApproximation (GeometricApproximation.exact 0).toApproximation hS).toNamed
                    exact hSub.trans (hAg.trans (hEq0.trans (CoherentEvaluation.exact_agrees 0).symm))
                  exact strict_not_equiv gtL h0.symm
              | inr p =>
                -- `F^[n](v) ≃ iv0.left < v` ⇒ `G(v) < 0` contradicts `gtR`!
                have hLt : Strict (evalIter spec F n iv.right) iv.right :=
                  (strict_of_weak_strict iv.lowerInside iv.order).replaceFirst p.2.symm |>.2.val
                have hNeg := (sub_neg_of_strict' (evalIter_real spec F iv.rightReal n) iv.rightReal hLt).replaceFirst
                  (hGEq iv.right).symm
                exact gtR.not_reverse ⟨hNeg.2.val⟩)
      let ⟨r, rOwner, rReal, uLtR, rLtV, hG0⟩ :=
        isolateQuadRootBetween spec G iv.leftOwner iv.rightOwner iv.leftReal iv.rightReal iv.order hSign
      have hFix : NamedEquivalent (evalIter spec F n r).name r.name :=
        equiv_of_sub_zero' ((hGEq r).symm.trans hG0)
      let rPt : IntervalWithin.Point iv := ⟨r, rOwner, rReal, .inl uLtR, .inl rLtV⟩
      exact ⟨r, rOwner, rReal, hFix, memAt rPt⟩

/-! ### Prime-period orbit assembly -/

/-- Pull strict separation backward across `d` steps of `evalIter spec F`. -/
private def pullStrictBackward (spec : QuadSpec) (F : QuadPoly) :
    ∀ (d : Nat) {x y : CoherentNamed},
      NamedEquivalent x.name x.conj.name →
      NamedEquivalent y.name y.conj.name →
      (Strict (evalIter spec F d x) (evalIter spec F d y) ⊕
       Strict (evalIter spec F d y) (evalIter spec F d x)) →
      Strict x y ⊕ Strict y x
  | 0, _, _, _, _, h => h
  | d + 1, _, _, xReal, yReal, h =>
    have hStep := strictOrOfQuadEvalStrict spec F (evalIter_real spec F yReal d) (evalIter_real spec F xReal d) h
    pullStrictBackward spec F d xReal yReal (match hStep with | .inl lt => .inr lt | .inr gt => .inl gt)

/-- Additive split of `evalIter`: `evalIter (a + b) x = evalIter b (evalIter a x)`. -/
private theorem evalIter_add (spec : QuadSpec) (F : QuadPoly) (a b : Nat) (x : CoherentNamed) :
    evalIter spec F (a + b) x = evalIter spec F b (evalIter spec F a x) := by
  induction b with
  | zero => rfl
  | succ m ih =>
    change F.evalCoherent spec.sqrtD (evalIter spec F (a + m) x) =
      F.evalCoherent spec.sqrtD (evalIter spec F m (evalIter spec F a x))
    rw [ih]

/-- Build a periodic orbit of length `n` from a fixed point `evalIter n r ≃ r` and pairwise separation
on `0 ≤ i < j < n`. -/
private def buildOrbit {spec : QuadSpec} {F : QuadPoly} {n : Nat}
    (r : CoherentNamed) (rOwner : Sidecar r) (rReal : NamedEquivalent r.name r.conj.name)
    (hFix : NamedEquivalent (evalIter spec F n r).name r.name)
    (hSep : ∀ i j, i < j → j < n →
      Strict (evalIter spec F i r) (evalIter spec F j r) ⊕
      Strict (evalIter spec F j r) (evalIter spec F i r)) :
    QuadPeriodicOrbit spec F n :=
  { point := r
    owner := rOwner
    real := rReal
    orbit := fun k => evalIter spec F k r
    orbitReal := fun k => evalIter_real spec F rReal k
    orbitZero := rfl
    orbitStep := fun _ => NamedEquivalent.refl _
    periodic := fun k => by
      have hAdd : evalIter spec F (k + n) r = evalIter spec F k (evalIter spec F n r) := by
        rw [Nat.add_comm k n, evalIter_add]
      rw [hAdd]
      exact evalIter_congr spec F k hFix
    separated := hSep }

/-- Build a chain `inner → ... → inner → outer` of length `m + 1` (`m` self-loops on `inner`
followed by `inner → outer`). -/
private def innerLoopChain {spec : QuadSpec} {F : QuadPoly} {outer inner : OwnedInterval}
    (cII : QuadCovers spec F inner inner) (cIO : QuadCovers spec F inner outer) :
    (m : Nat) → QuadChain spec F inner outer (m + 1)
  | 0 => QuadChain.step cIO (QuadChain.single outer)
  | m + 1 => QuadChain.step cII (innerLoopChain cII cIO m)

private theorem innerLoopChain_intervalAt {spec : QuadSpec} {F : QuadPoly} {outer inner : OwnedInterval}
    (cII : QuadCovers spec F inner inner) (cIO : QuadCovers spec F inner outer) :
    ∀ (m k : Nat) (hk : k ≤ m),
      (innerLoopChain cII cIO m).intervalAt k (Nat.le_succ_of_le hk) = inner
  | 0, 0, _ => rfl
  | 0, _ + 1, hk => False.elim (Nat.not_succ_le_zero _ hk)
  | _ + 1, 0, _ => rfl
  | m + 1, k + 1, hk => innerLoopChain_intervalAt cII cIO m k (Nat.le_of_succ_le_succ hk)

/-- Fast process-ball replacement of the second endpoint of `Strict a b`, falling back to
`Strict.replaceSecond` when direct ball refinement needs more than 10 stages. -/
private def strictReplaceSecondFast {a b b' : CoherentNamed}
    (s : Strict a b) (hEq : NamedEquivalent b.name b'.name) : Strict a b' :=
  match tryStrictBetween a b' (1 / 16) (by decide) 10 with
  | some lt => lt
  | none => (s.replaceSecond hEq).2.val

/-- Fast process-ball replacement of the first endpoint of `Strict a b`, falling back to
`Strict.replaceFirst` when direct ball refinement needs more than 10 stages. -/
private def strictReplaceFirstFast {a a' b : CoherentNamed}
    (s : Strict a b) (hEq : NamedEquivalent a.name a'.name) : Strict a' b :=
  match tryStrictBetween a' b (1 / 16) (by decide) 10 with
  | some lt => lt
  | none => (s.replaceFirst hEq).2.val

/-- Fast process-ball replacement of both endpoints of `Strict a b`, falling back to
`strict_replace_both` when direct ball refinement needs more than 10 stages. -/
private def strictReplaceBothFast {a a' b b' : CoherentNamed}
    (s : Strict a b) (hA : NamedEquivalent a.name a'.name) (hB : NamedEquivalent b.name b'.name) :
    Strict a' b' :=
  match tryStrictBetween a' b' (1 / 16) (by decide) 10 with
  | some lt => lt
  | none => strict_replace_both s hA hB

/-- Construct a prime period-`n` algebraic periodic orbit for any `n > 0` from a certified
3-cycle input `QuadInput` for `F ∈ ℚ(√d)[X]`. -/
def construct (input : QuadInput) (n : Nat) (nPos : 0 < n) :
    QuadPeriodicOrbit input.spec input.map n := by
  let spec := input.spec
  let F := input.map
  let ivA : OwnedInterval :=
    ⟨input.p0, input.p1, input.p0Owner, input.p1Owner, input.p0Real, input.p1Real, input.lt01⟩
  let ivB : OwnedInterval :=
    ⟨input.p1, input.p2, input.p1Owner, input.p2Owner, input.p1Real, input.p2Real, input.lt12⟩
  -- Unified builder given `outer`, `inner`, covers `cOI, cIO, cII`, and strict separation of any
  -- point strictly outside `inner` from any point inside `inner`!
  let buildFromCovers (outer inner : OwnedInterval)
      (cOI : QuadCovers spec F outer inner)
      (cIO : QuadCovers spec F inner outer)
      (cII : QuadCovers spec F inner inner)
      (hMidNeFix : ∀ {x : CoherentNamed},
        Weak outer.left x → Weak x outer.right →
        Weak inner.left x → Weak x inner.right →
        NamedEquivalent (F.evalCoherent spec.sqrtD x).name x.name → False)
      (hStrictSepOfIter2In : ∀ {x : CoherentNamed},
        Weak outer.left x → Weak x outer.right →
        Weak inner.left (evalIter spec F 2 x) → Weak (evalIter spec F 2 x) inner.right →
        ∀ {y : CoherentNamed}, Weak inner.left y → Weak y inner.right →
          Strict x y ⊕ Strict y x) :
      QuadPeriodicOrbit spec F n := by
    match n with
    | 0 => exact False.elim (Nat.not_lt_zero 0 nPos)
    | 1 =>
      let ch := QuadChain.step cII (QuadChain.single inner)
      let ⟨r, rOwner, rReal, hFix, _⟩ := fixedPointFromClosedQuadChain (Nat.succ_pos 0) ch
      exact buildOrbit r rOwner rReal hFix (fun _ _ hij hj1 => False.elim (by omega0))
    | 2 =>
      let ch := QuadChain.step cOI (QuadChain.step cIO (QuadChain.single outer))
      let ⟨r, rOwner, rReal, hFix, hMem⟩ := fixedPointFromClosedQuadChain (Nat.succ_pos 1) ch
      have hRInO := hMem 0 (Nat.zero_le 2)
      have hFRInI := hMem 1 (Nat.le_succ 1)
      have hSep01 : Strict r (evalIter spec F 1 r) ⊕ Strict (evalIter spec F 1 r) r := by
        match (Sidecar.compareOrder rOwner (evalIter_sidecar spec F rOwner 1)
            rReal (evalIter_real spec F rReal 1)).order with
        | .inr (.inl lt) => exact .inl lt
        | .inr (.inr gt) => exact .inr gt
        | .inl eq01 =>
          have hInI : Weak inner.left r × Weak r inner.right :=
            ⟨weakTrans hFRInI.1 (.inr eq01.symm), weakTrans (.inr eq01) hFRInI.2⟩
          exact False.elim (hMidNeFix hRInO.1 hRInO.2 hInI.1 hInI.2 eq01.symm)
      exact buildOrbit r rOwner rReal hFix (fun i j hij hj2 => by
        have hi0 : i = 0 := by omega0
        have hj1 : j = 1 := by omega0
        subst hi0; subst hj1; exact hSep01)
    | 3 =>
      -- Direct reuse of `input.p0`!
      match input.cycle with
      | .inl ⟨h01, h12, h20⟩ =>
        have hIter1 : NamedEquivalent (evalIter spec F 1 input.p0).name input.p1.name := h01
        have hIter2 : NamedEquivalent (evalIter spec F 2 input.p0).name input.p2.name :=
          (F.evalCoherent_congr spec h01).trans h12
        have hIter3 : NamedEquivalent (evalIter spec F 3 input.p0).name input.p0.name :=
          (F.evalCoherent_congr spec hIter2).trans h20
        exact buildOrbit input.p0 input.p0Owner input.p0Real hIter3 (fun i j hij hj3 => by
          match i, j with
          | 0, 1 => exact .inl (strictReplaceSecondFast input.lt01 hIter1.symm)
          | 0, 2 => exact .inl (strictReplaceSecondFast (input.lt01.trans input.lt12) hIter2.symm)
          | 1, 2 => exact .inl (strictReplaceBothFast input.lt12 hIter1.symm hIter2.symm)
          | 0, 0 | 0, _ + 3 | 1, 0 | 1, 1 | 1, _ + 3 | _ + 2, _ => exact False.elim (by omega0))
      | .inr ⟨h02, h10, h21⟩ =>
        have hIter1 : NamedEquivalent (evalIter spec F 1 input.p0).name input.p2.name := h02
        have hIter2 : NamedEquivalent (evalIter spec F 2 input.p0).name input.p1.name :=
          (F.evalCoherent_congr spec h02).trans h21
        have hIter3 : NamedEquivalent (evalIter spec F 3 input.p0).name input.p0.name :=
          (F.evalCoherent_congr spec hIter2).trans h10
        exact buildOrbit input.p0 input.p0Owner input.p0Real hIter3 (fun i j hij hj3 => by
          match i, j with
          | 0, 1 => exact .inl (strictReplaceSecondFast (input.lt01.trans input.lt12) hIter1.symm)
          | 0, 2 => exact .inl (strictReplaceSecondFast input.lt01 hIter2.symm)
          | 1, 2 => exact .inr (strictReplaceBothFast input.lt12 hIter2.symm hIter1.symm)
          | 0, 0 | 0, _ + 3 | 1, 0 | 1, 1 | 1, _ + 3 | _ + 2, _ => exact False.elim (by omega0))
    | m + 4 =>
      let tailCh := innerLoopChain cII cIO (m + 2)
      let ch : QuadChain spec F outer outer (m + 4) := QuadChain.step cOI tailCh
      let ⟨r, rOwner, rReal, hFix, hMem⟩ := fixedPointFromClosedQuadChain (Nat.succ_pos (m + 3)) ch
      have hRInO : Weak outer.left r × Weak r outer.right := hMem 0 (Nat.zero_le _)
      have hKInI : ∀ k, 1 ≤ k → k ≤ m + 3 →
          Weak inner.left (evalIter spec F k r) × Weak (evalIter spec F k r) inner.right := fun k hk1 hkLe => by
        cases k with
        | zero => exact False.elim (Nat.not_succ_le_zero 0 hk1)
        | succ k' =>
          have hStep := hMem (k' + 1) (Nat.le_succ_of_le hkLe)
          have hAt : ch.intervalAt (k' + 1) (Nat.le_succ_of_le hkLe) = inner := by
            change tailCh.intervalAt k' (Nat.le_of_succ_le_succ (Nat.le_succ_of_le hkLe)) = inner
            exact innerLoopChain_intervalAt cII cIO (m + 2) k' (Nat.le_of_succ_le_succ hkLe)
          rw [hAt] at hStep
          exact hStep
      have hIter2InI := hKInI 2 (by omega0) (by omega0)
      have hSepFrom0 : ∀ k, 1 ≤ k → k ≤ m + 3 →
          Strict r (evalIter spec F k r) ⊕ Strict (evalIter spec F k r) r := fun k hk1 hkLe =>
        hStrictSepOfIter2In hRInO.1 hRInO.2 hIter2InI.1 hIter2InI.2 (hKInI k hk1 hkLe).1 (hKInI k hk1 hkLe).2
      exact buildOrbit r rOwner rReal hFix (fun i j hij hjLt => by
        cases i with
        | zero =>
          exact hSepFrom0 j (by omega0) (by omega0)
        | succ i' =>
          let d := (m + 4) - j
          have hjd : j + d = m + 4 := by dsimp only [d]; omega0
          have hid1 : 1 ≤ (i' + 1) + d := by dsimp only [d]; omega0
          have hidLe : (i' + 1) + d ≤ m + 3 := by dsimp only [d]; omega0
          have hSepEnd : Strict (evalIter spec F ((i' + 1) + d) r) (evalIter spec F (j + d) r) ⊕
              Strict (evalIter spec F (j + d) r) (evalIter spec F ((i' + 1) + d) r) := by
            rw [hjd]
            cases hSepFrom0 ((i' + 1) + d) hid1 hidLe with
            | inl lt => exact .inr (strictReplaceFirstFast lt hFix.symm)
            | inr gt => exact .inl (strictReplaceSecondFast gt hFix.symm)
          rw [evalIter_add spec F (i' + 1) d r, evalIter_add spec F j d r] at hSepEnd
          exact pullStrictBackward spec F d (evalIter_real spec F rReal (i' + 1))
            (evalIter_real spec F rReal j) hSepEnd)
  match input.cycle with
  | .inl ⟨h01, h12, h20⟩ =>
    -- Forward orientation `p0 → p1 → p2 → p0`: `outer = A = [p0, p1]`, `inner = B = [p1, p2]`.
    let cAB : QuadCovers spec F ivA ivB := .inl ⟨.inr h01, .inr h12.symm⟩
    let cBA : QuadCovers spec F ivB ivA := .inr ⟨.inr h20, .inl (strictReplaceSecondFast input.lt12 h12.symm)⟩
    let cBB : QuadCovers spec F ivB ivB := .inr ⟨.inl (strictReplaceFirstFast input.lt01 h20.symm), .inr h12.symm⟩
    exact buildFromCovers ivA ivB cAB cBA cBB
      (fun {x} _ hXLeP1 hP1LeX _ hFixX => by
        have hEqP1 : NamedEquivalent x.name input.p1.name := by
          cases hXLeP1 with
          | inr eq => exact eq
          | inl lt => exact False.elim (weak_not_strict_rev hP1LeX lt)
        have hF1 := (F.evalCoherent_congr spec hEqP1.symm).trans (hFixX.trans hEqP1)
        exact strict_not_equiv input.lt12 (h12.symm.trans hF1).symm)
      (fun {x} _ hXLeP1 hF2GeP1 _ {y} hP1LeY _ => by
        cases hXLeP1 with
        | inl lt => exact .inl (strict_of_strict_weak lt hP1LeY)
        | inr eqP1 =>
          have hF2EqP0 : NamedEquivalent (evalIter spec F 2 x).name input.p0.name :=
            (F.evalCoherent_congr spec ((F.evalCoherent_congr spec eqP1).trans h12)).trans h20
          have hGe : Weak input.p1 input.p0 := weakTrans hF2GeP1 (.inr hF2EqP0)
          exact False.elim (weak_not_strict_rev hGe input.lt01))
  | .inr ⟨h02, h10, h21⟩ =>
    -- Reverse orientation `p0 → p2 → p1 → p0`: `outer = B = [p1, p2]`, `inner = A = [p0, p1]`.
    let cBA : QuadCovers spec F ivB ivA := .inl ⟨.inr h10, .inr h21.symm⟩
    let cAB : QuadCovers spec F ivA ivB := .inr ⟨.inl (strictReplaceFirstFast input.lt01 h10.symm), .inr h02.symm⟩
    let cAA : QuadCovers spec F ivA ivA := .inr ⟨.inr h10, .inl (strictReplaceSecondFast input.lt12 h02.symm)⟩
    exact buildFromCovers ivB ivA cBA cAB cAA
      (fun {x} hP1LeX _ _ hXLeP1 hFixX => by
        have hEqP1 : NamedEquivalent x.name input.p1.name := by
          cases hXLeP1 with
          | inr eq => exact eq
          | inl lt => exact False.elim (weak_not_strict_rev hP1LeX lt)
        have hF1 := (F.evalCoherent_congr spec hEqP1.symm).trans (hFixX.trans hEqP1)
        exact strict_not_equiv input.lt01 (h10.symm.trans hF1))
      (fun {x} hP1LeX _ _ hF2LeP1 {y} _ hYLeP1 => by
        cases hP1LeX with
        | inl lt => exact .inr (strict_of_weak_strict hYLeP1 lt)
        | inr eqP1 =>
          have hF2EqP2 : NamedEquivalent (evalIter spec F 2 x).name input.p2.name :=
            (F.evalCoherent_congr spec ((F.evalCoherent_congr spec eqP1.symm).trans h10)).trans h02
          have hLe : Weak input.p2 input.p1 := weakTrans (.inr hF2EqP2.symm) hF2LeP1
          exact False.elim (weak_not_strict_rev hLe input.lt12))

end Purelib.Dynamics.Interval.AlgebraicCoeff
end
