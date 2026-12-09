module

public import Purelib.Dynamics.Interval.EndpointCover
public import Purelib.Dynamics.Interval.RationalMap.Iterate
import Purelib.Dynamics.Interval.RationalMap.IVT
import Purelib.Dynamics.Interval.RationalMap.Pullback
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.RootIsolation.Real.TotalBank
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Period Three Implies Chaos for pole-clear rational maps

Constructs a certified prime period-`n` algebraic periodic orbit for every `n > 0`
from any pole-clear rational map `f(x) = P(x) / Q(x)` (`Q > 0` on the hull `[p0, p2]`)
having an algebraic 3-cycle `p0 < p1 < p2`, together with a concrete non-polynomial
worked example `f(x) = ((-7/2)x^2 + (13/2)x + 1)/(x^2 + 1)`.
-/

public section
namespace Purelib.Dynamics.Interval.RationalMap

open Purelib.Data
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial)
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Dynamics.Interval.EndpointCover (Weak OwnedInterval IntervalWithin)
open Purelib.RootIsolation.Real (TotalRealBank TotalRealSite isolateTotal)

set_option genInjectivity false in
/-- Forward 3-cycle witness `p0 → p1 → p2 → p0` propagating operational realness along the cycle. -/
structure ForwardCycleWitness (map : Map) (p0 p1 p2 : CoherentNamed)
    (p0Real : NamedEquivalent p0.name p0.conj.name) (lt01 : Strict p0 p1) (lt12 : Strict p1 p2)
    (posOnHull : PositiveOn map.den p0 p2) : Type 1 where
  /-- First step `f(p0) = p1`. -/
  e0 :
    let hQ0 := posOnHull.strictZeroLt p0Real (.inr (NamedEquivalent.refl _)) (.inl (lt01.trans lt12))
    NamedEquivalent (map.eval p0 hQ0).name p1.name
  /-- Second step `f(p1) = p2`. -/
  e1 :
    let hQ0 := posOnHull.strictZeroLt p0Real (.inr (NamedEquivalent.refl _)) (.inl (lt01.trans lt12))
    let r1 := e0.symm.trans ((map.eval_real p0Real hQ0).trans (CoherentNamed.conj_respects e0))
    let hQ1 := posOnHull.strictZeroLt r1 (.inl lt01) (.inl lt12)
    NamedEquivalent (map.eval p1 hQ1).name p2.name
  /-- Third step `f(p2) = p0`. -/
  e2 :
    let hQ0 := posOnHull.strictZeroLt p0Real (.inr (NamedEquivalent.refl _)) (.inl (lt01.trans lt12))
    let r1 := e0.symm.trans ((map.eval_real p0Real hQ0).trans (CoherentNamed.conj_respects e0))
    let hQ1 := posOnHull.strictZeroLt r1 (.inl lt01) (.inl lt12)
    let r2 := e1.symm.trans ((map.eval_real r1 hQ1).trans (CoherentNamed.conj_respects e1))
    let hQ2 := posOnHull.strictZeroLt r2 (.inl (lt01.trans lt12)) (.inr (NamedEquivalent.refl _))
    NamedEquivalent (map.eval p2 hQ2).name p0.name

constructive_injectivity ForwardCycleWitness

set_option genInjectivity false in
/-- Backward 3-cycle witness `p0 → p2 → p1 → p0` propagating operational realness along the cycle. -/
structure BackwardCycleWitness (map : Map) (p0 p1 p2 : CoherentNamed)
    (p0Real : NamedEquivalent p0.name p0.conj.name) (lt01 : Strict p0 p1) (lt12 : Strict p1 p2)
    (posOnHull : PositiveOn map.den p0 p2) : Type 1 where
  /-- First step `f(p0) = p2`. -/
  e0 :
    let hQ0 := posOnHull.strictZeroLt p0Real (.inr (NamedEquivalent.refl _)) (.inl (lt01.trans lt12))
    NamedEquivalent (map.eval p0 hQ0).name p2.name
  /-- Second step `f(p2) = p1`. -/
  e2 :
    let hQ0 := posOnHull.strictZeroLt p0Real (.inr (NamedEquivalent.refl _)) (.inl (lt01.trans lt12))
    let r2 := e0.symm.trans ((map.eval_real p0Real hQ0).trans (CoherentNamed.conj_respects e0))
    let hQ2 := posOnHull.strictZeroLt r2 (.inl (lt01.trans lt12)) (.inr (NamedEquivalent.refl _))
    NamedEquivalent (map.eval p2 hQ2).name p1.name
  /-- Third step `f(p1) = p0`. -/
  e1 :
    let hQ0 := posOnHull.strictZeroLt p0Real (.inr (NamedEquivalent.refl _)) (.inl (lt01.trans lt12))
    let r2 := e0.symm.trans ((map.eval_real p0Real hQ0).trans (CoherentNamed.conj_respects e0))
    let hQ2 := posOnHull.strictZeroLt r2 (.inl (lt01.trans lt12)) (.inr (NamedEquivalent.refl _))
    let r1 := e2.symm.trans ((map.eval_real r2 hQ2).trans (CoherentNamed.conj_respects e2))
    let hQ1 := posOnHull.strictZeroLt r1 (.inl lt01) (.inl lt12)
    NamedEquivalent (map.eval p1 hQ1).name p0.name

constructive_injectivity BackwardCycleWitness

set_option genInjectivity false in
/-- One certified algebraic cycle point with its coherent channel and algebraic sidecar. -/
structure RationalCyclePoint : Type 2 where
  /-- Coherent channel of the cycle point. -/
  point : CoherentNamed
  /-- Algebraic sidecar of the cycle point. -/
  owner : Sidecar point

set_option genInjectivity false in
/-- Strictly ordered triple of algebraic cycle points with operational realness of the leftmost point. -/
structure RationalCycleTriple : Type 2 where
  /-- Leftmost point and algebraic sidecar. -/
  first : RationalCyclePoint
  /-- Middle point and algebraic sidecar. -/
  second : RationalCyclePoint
  /-- Rightmost point and algebraic sidecar. -/
  third : RationalCyclePoint
  /-- Operational realness of `first.point`. -/
  p0Real : NamedEquivalent first.point.name first.point.conj.name
  /-- Strict order `first.point < second.point`. -/
  lt01 : Strict first.point second.point
  /-- Strict order `second.point < third.point`. -/
  lt12 : Strict second.point third.point

set_option genInjectivity false in
/-- Certified algebraic 3-cycle input for a pole-clear rational map `f(x) = P(x) / Q(x)`
whose denominator `Q` is strictly positive on the entire orbit hull `[p0, p2]`. -/
structure RationalInput : Type 2 where
  /-- The rational map `f(x) = P(x) / Q(x)`. -/
  map : Map
  /-- Strictly ordered triple of cycle points, owners, realness and strict order witnesses. -/
  triple : RationalCycleTriple
  /-- Uniform strict positivity of `map.den` on the hull `[p0, p2]`. -/
  posOnHull : PositiveOn map.den triple.first.point triple.third.point
  /-- Certified 3-cycle orientation: either `p0 → p1 → p2 → p0` or `p0 → p2 → p1 → p0`,
  propagating operational realness from `p0Real` along the cycle. -/
  cycle :
    ForwardCycleWitness map triple.first.point triple.second.point triple.third.point
      triple.p0Real triple.lt01 triple.lt12 posOnHull ⊕
    BackwardCycleWitness map triple.first.point triple.second.point triple.third.point
      triple.p0Real triple.lt01 triple.lt12 posOnHull

constructive_injectivity RationalInput

namespace RationalInput

/-- Leftmost point of the 3-cycle. -/
abbrev p0 (input : RationalInput) : CoherentNamed := input.triple.first.point

/-- Middle point of the 3-cycle. -/
abbrev p1 (input : RationalInput) : CoherentNamed := input.triple.second.point

/-- Rightmost point of the 3-cycle. -/
abbrev p2 (input : RationalInput) : CoherentNamed := input.triple.third.point

/-- Algebraic sidecar of `p0`. -/
abbrev p0Owner (input : RationalInput) : Sidecar input.p0 := input.triple.first.owner

/-- Algebraic sidecar of `p1`. -/
abbrev p1Owner (input : RationalInput) : Sidecar input.p1 := input.triple.second.owner

/-- Algebraic sidecar of `p2`. -/
abbrev p2Owner (input : RationalInput) : Sidecar input.p2 := input.triple.third.owner

/-- Operational realness of `p0`. -/
abbrev p0Real (input : RationalInput) : NamedEquivalent input.p0.name input.p0.conj.name :=
  input.triple.p0Real

/-- Strict order `p0 < p1`. -/
abbrev lt01 (input : RationalInput) : Strict input.p0 input.p1 := input.triple.lt01

/-- Strict order `p1 < p2`. -/
abbrev lt12 (input : RationalInput) : Strict input.p1 input.p2 := input.triple.lt12

/-- Derived operational realness of the middle cycle point `p1`. -/
def p1Real (input : RationalInput) : NamedEquivalent input.p1.name input.p1.conj.name :=
  match input.cycle with
  | .inl ⟨e0, _, _⟩ =>
    let hQ0 := input.posOnHull.strictZeroLt input.p0Real (.inr (NamedEquivalent.refl _))
      (.inl (input.lt01.trans input.lt12))
    e0.symm.trans ((input.map.eval_real input.p0Real hQ0).trans (CoherentNamed.conj_respects e0))
  | .inr ⟨e0, e2, _⟩ =>
    let hQ0 := input.posOnHull.strictZeroLt input.p0Real (.inr (NamedEquivalent.refl _))
      (.inl (input.lt01.trans input.lt12))
    let r2 := e0.symm.trans ((input.map.eval_real input.p0Real hQ0).trans (CoherentNamed.conj_respects e0))
    let hQ2 := input.posOnHull.strictZeroLt r2 (.inl (input.lt01.trans input.lt12))
      (.inr (NamedEquivalent.refl _))
    e2.symm.trans ((input.map.eval_real r2 hQ2).trans (CoherentNamed.conj_respects e2))

/-- Derived operational realness of the rightmost cycle point `p2`. -/
def p2Real (input : RationalInput) : NamedEquivalent input.p2.name input.p2.conj.name :=
  match input.cycle with
  | .inl ⟨e0, e1, _⟩ =>
    let hQ0 := input.posOnHull.strictZeroLt input.p0Real (.inr (NamedEquivalent.refl _))
      (.inl (input.lt01.trans input.lt12))
    let r1 := e0.symm.trans ((input.map.eval_real input.p0Real hQ0).trans (CoherentNamed.conj_respects e0))
    let hQ1 := input.posOnHull.strictZeroLt r1 (.inl input.lt01) (.inl input.lt12)
    e1.symm.trans ((input.map.eval_real r1 hQ1).trans (CoherentNamed.conj_respects e1))
  | .inr ⟨e0, _, _⟩ =>
    let hQ0 := input.posOnHull.strictZeroLt input.p0Real (.inr (NamedEquivalent.refl _))
      (.inl (input.lt01.trans input.lt12))
    e0.symm.trans ((input.map.eval_real input.p0Real hQ0).trans (CoherentNamed.conj_respects e0))

end RationalInput

set_option genInjectivity false in
/-- Certified algebraic periodic orbit of prime period `n` for a pole-clear rational map `f`. -/
structure RationalPeriodicOrbit (f : Map) (n : Nat) : Type 2 where
  /-- Algebraic initial point `r` of the periodic orbit. -/
  point : CoherentNamed
  /-- Algebraic sidecar of `point`. -/
  owner : Sidecar point
  /-- Operational realness of `point`. -/
  real : NamedEquivalent point.name point.conj.name
  /-- Exact trajectory `k ↦ f^[k](point)`. -/
  orbit : Nat → CoherentNamed
  /-- Operational realness of every iterate `orbit k`. -/
  orbitReal : ∀ k, NamedEquivalent (orbit k).name (orbit k).conj.name
  /-- Initial orbit equality `orbit 0 = point`. -/
  orbitZero : orbit 0 = point
  /-- Strict positivity of `f.den` at every iterate `orbit k`. -/
  orbitDenPos : ∀ k, Strict (Coherence.exact 0) (polyEval f.den (orbit k))
  /-- Exact single-step dynamics `orbit (k + 1) ≃ f(orbit k)`. -/
  orbitStep : ∀ k, NamedEquivalent (orbit (k + 1)).name (f.eval (orbit k) (orbitDenPos k)).name
  /-- Periodicity `orbit (k + n) ≃ orbit k` for all `k`. -/
  periodic : ∀ k, NamedEquivalent (orbit (k + n)).name (orbit k).name
  /-- Prime-period separation: distinct indices `0 ≤ i < j < n` have strictly ordered iterates. -/
  separated : ∀ i j, i < j → j < n → Strict (orbit i) (orbit j) ⊕ Strict (orbit j) (orbit i)

constructive_injectivity RationalPeriodicOrbit

namespace RationalPeriodicOrbit

/-- Shifting by any multiple of the period preserves the orbit channel up to `NamedEquivalent`. -/
def orbit_add_mul {f : Map} {n : Nat} (orb : RationalPeriodicOrbit f n) (k : Nat) :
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
def iterate_mod_period {f : Map} {n : Nat} (orb : RationalPeriodicOrbit f n) (m : Nat) :
    NamedEquivalent (orb.orbit m).name (orb.orbit (m % n)).name := by
  have hDiv : m % n + (m / n) * n = m := by
    have h := Nat.mod_add_div m n
    rw [Nat.mul_comm] at h
    exact h
  have hMod := orb.orbit_add_mul (m % n) (m / n)
  rw [hDiv] at hMod
  exact hMod

/-- Exact prime-period divisibility: any return time `orbit m ≃ point` is a multiple of `n`. -/
theorem period_dvd_of_returns {f : Map} {n : Nat} (orb : RationalPeriodicOrbit f n)
    (nPos : 0 < n) (m : Nat) (hRet : NamedEquivalent (orb.orbit m).name orb.point.name) :
    n ∣ m := by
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

end RationalPeriodicOrbit

/-- Helper: operational realness of a coherent product of two operationally real channels. -/
private def real_mul' {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name) :
    NamedEquivalent (a.mul b).name (a.mul b).conj.name := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  have hAg : NamedEquivalent (a.mul b).name (CoherentNamed.ofApproximation (sa.mul sb).toApproximation).name :=
    CoherentEvaluation.mul_agrees a b sa sb (RealProjection.equivalent a ha) (RealProjection.equivalent b hb)
  have hS : ∀ k, (sa.mul sb).sample k = Gaussian.Basic.conj ((sa.mul sb).sample k) := fun k => by
    rw [GeometricApproximation.mul_sample, Gaussian.Basic.conj_eq_canonical]
    have haIm := RealProjection.source_sample_im a k
    have hbIm := RealProjection.source_sample_im b k
    apply Gaussian.Basic.ext
    · rfl
    · change (sa.sample k).re * (sb.sample k).im + (sa.sample k).im * (sb.sample k).re =
        -((sa.sample k).re * (sb.sample k).im + (sa.sample k).im * (sb.sample k).re)
      rw [haIm, hbIm]; ring1
  exact hAg.trans ((CoherentNamed.conj_geometricWith (sa.mul sb) (sa.mul sb)
    (NamedEquivalent.refl _) hS).symm.trans
    (CoherentNamed.conj_respects (first := CoherentNamed.ofApproximation (sa.mul sb).toApproximation) hAg.symm))

/-- Helper: operational realness of a coherent difference `a - b`. -/
private def real_sub' {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name) :
    NamedEquivalent (a.sub b).name (a.sub b).conj.name := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  have hAg : NamedEquivalent (a.sub b).name (CoherentNamed.ofApproximation (sa.sub sb).toApproximation).name := by
    have hNeg := CoherentEvaluation.neg_agrees b sb (RealProjection.equivalent b hb)
    exact CoherentEvaluation.add_agrees a b.neg sa sb.neg (RealProjection.equivalent a ha) hNeg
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

private theorem nat_le_max_left'' (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  split
  · assumption
  · exact Nat.le_refl a

private theorem nat_le_max_right'' (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  split
  · exact Nat.le_refl b
  · omega0

/-- Helper: exact `0 < (a - b)` from `Strict b a`. -/
private def sub_pos_of_strict' {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name)
    (hLt : Strict b a) : Strict (Coherence.exact 0) (a.sub b) := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  have hAg : NamedEquivalent (a.sub b).name (CoherentNamed.ofApproximation (sa.sub sb).toApproximation).name := by
    have hNeg := CoherentEvaluation.neg_agrees b sb (RealProjection.equivalent b hb)
    exact CoherentEvaluation.add_agrees a b.neg sa sb.neg (RealProjection.equivalent a ha) hNeg
  have hLt' : Strict (CoherentNamed.ofApproximation sb.toApproximation)
      (CoherentNamed.ofApproximation sa.toApproximation) :=
    strict_replace_both hLt (RealProjection.equivalent b hb) (RealProjection.equivalent a ha)
  let s1 : Nat := hLt'.firstState
  let s2 : Nat := hLt'.secondState
  let m0 : Nat := Nat.max s1 s2
  have hM1 : s1 ≤ m0 := nat_le_max_left'' s1 s2
  have hM2 : s2 ≤ m0 := nat_le_max_right'' s1 s2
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
        have hGap := hLt'.lower ⟨k, Nat.le_trans hM1 hk, rfl⟩ ⟨k, Nat.le_trans hM2 hk, rfl⟩
        rw [hv0Eq, hvsEq]
        change hLt'.gap ≤ ((sa.sub sb).sample k).re - 0
        rw [GeometricApproximation.sub_sample]
        change hLt'.gap ≤ ((sa.sample k).re - (sb.sample k).re) - 0
        have e : ((sa.sample k).re - (sb.sample k).re) - 0 = (sa.sample k).re - (sb.sample k).re := by ring1
        rw [e]; exact hGap }
  exact (h0Sub.replaceSecond hAg.symm).2.val

/-- Helper: exact `(a - b) < 0` from `Strict a b`. -/
private def sub_neg_of_strict' {a b : CoherentNamed}
    (ha : NamedEquivalent a.name a.conj.name) (hb : NamedEquivalent b.name b.conj.name)
    (hLt : Strict a b) : Strict (a.sub b) (Coherence.exact 0) := by
  let sa := RealProjection.source a
  let sb := RealProjection.source b
  have hAg : NamedEquivalent (a.sub b).name (CoherentNamed.ofApproximation (sa.sub sb).toApproximation).name := by
    have hNeg := CoherentEvaluation.neg_agrees b sb (RealProjection.equivalent b hb)
    exact CoherentEvaluation.add_agrees a b.neg sa sb.neg (RealProjection.equivalent a ha) hNeg
  have hLt' : Strict (CoherentNamed.ofApproximation sa.toApproximation)
      (CoherentNamed.ofApproximation sb.toApproximation) :=
    strict_replace_both hLt (RealProjection.equivalent a ha) (RealProjection.equivalent b hb)
  let s1 : Nat := hLt'.firstState
  let s2 : Nat := hLt'.secondState
  let m0 : Nat := Nat.max s1 s2
  have hM1 : s1 ≤ m0 := nat_le_max_left'' s1 s2
  have hM2 : s2 ≤ m0 := nat_le_max_right'' s1 s2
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
        have hGap := hLt'.lower ⟨k, Nat.le_trans hM1 hk, rfl⟩ ⟨k, Nat.le_trans hM2 hk, rfl⟩
        rw [hv0Eq, hvsEq]
        change hLt'.gap ≤ 0 - ((sa.sub sb).sample k).re
        rw [GeometricApproximation.sub_sample]
        change hLt'.gap ≤ 0 - ((sa.sample k).re - (sb.sample k).re)
        have e : 0 - ((sa.sample k).re - (sb.sample k).re) = (sb.sample k).re - (sa.sample k).re := by ring1
        rw [e]; exact hGap }
  exact (hSub0.replaceFirst hAg.symm).2.val

/-- Helper: `a < 0` and `0 < b` implies `a · b < 0`. -/
private def strict_neg_mul_pos {a b : CoherentNamed}
    (ha : Strict a (Coherence.exact 0)) (hb : Strict (Coherence.exact 0) b)
    (aReal : NamedEquivalent a.name a.conj.name) (bReal : NamedEquivalent b.name b.conj.name) :
    Strict (a.mul b) (Coherence.exact 0) := by
  have hZeroReal : NamedEquivalent (Coherence.exact 0).name (Coherence.exact 0).conj.name :=
    CoherentNamed.conj_exact 0
  have hMul := strict_mul_pos ha hb aReal hZeroReal bReal
  have hZeroMul : NamedEquivalent ((Coherence.exact 0).mul b).name (Coherence.exact 0).name := by
    let sb := GeometricApproximation.ofNamed b.name
    have hAg := CoherentEvaluation.mul_agrees (Coherence.exact 0) b (GeometricApproximation.exact 0) sb
      (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees b)
    have hS : ∀ k, ((GeometricApproximation.exact 0).mul sb).sample k =
        (GeometricApproximation.exact 0).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, zero_mul]
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.exact_agrees 0).symm)
  exact (hMul.replaceSecond hZeroMul).2.val

/-- Helper: constant denominator `1` (`⟨[1]⟩`) is strictly positive on every interval. -/
private def positiveOnConstOne (lo hi : CoherentNamed) : PositiveOn ⟨[1]⟩ lo hi :=
  { clearance := (2 : Rational)⁻¹
    clearancePos := by decide
    posAt := fun {x} xReal _ _ => by
      have hEval : NamedEquivalent (polyEval ⟨[1]⟩ x).name (Coherence.exact 1).name :=
        polyEval_constant 1 x xReal
      have hHalfLtOne : Strict (Coherence.exact (realPoint (2 : Rational)⁻¹)) (Coherence.exact 1) :=
        { firstState := (Coherence.exact (realPoint (2 : Rational)⁻¹)).name.state
          firstPersists := fun hv => hv
          secondState := (Coherence.exact 1).name.state
          secondPersists := fun hv => hv
          gap := (2 : Rational)⁻¹
          positive := by decide
          lower := fun {a b} ha hb => by
            have haEq : a = realPoint (2 : Rational)⁻¹ := ha
            have hbEq : b = 1 := hb
            rw [haEq, hbEq]; decide }
      exact (hHalfLtOne.replaceSecond hEval.symm).2.val }

/-- Helper: for the polynomial rational map `g(x) = P(x) / 1`, `g.eval x hQ ≃ P(x)`. -/
private def polyMapEvalEq (P : CoordinatePolynomial) (x : CoherentNamed)
    (xReal : NamedEquivalent x.name x.conj.name)
    (hQ : Strict (Coherence.exact 0) (polyEval ⟨[1]⟩ x)) :
    NamedEquivalent ((Map.mk P ⟨[1]⟩).eval x hQ).name (polyEval P x).name := by
  have h1 : NamedEquivalent (polyEval ⟨[1]⟩ x).name (Coherence.exact 1).name := polyEval_constant 1 x xReal
  have hMul := (Map.mk P ⟨[1]⟩).eval_mul_den x hQ
  have hOne : NamedEquivalent (((Map.mk P ⟨[1]⟩).eval x hQ).mul (Coherence.exact 1)).name
      ((Map.mk P ⟨[1]⟩).eval x hQ).name := by
    let sy := GeometricApproximation.ofNamed ((Map.mk P ⟨[1]⟩).eval x hQ).name
    have hAg := CoherentEvaluation.mul_agrees _ _ sy (GeometricApproximation.exact 1)
      (CoherentEvaluation.named_agrees _) (CoherentEvaluation.exact_agrees 1)
    have hS : ∀ k, (sy.mul (GeometricApproximation.exact 1)).sample k = sy.sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, mul_one]
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.named_agrees _).symm)
  exact hOne.symm.trans ((coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) h1.symm).trans hMul)

/-- Isolate an algebraic real root `r ∈ (u, v)` of a rational polynomial `R` given strict
opposite signs `R(u) < 0 < R(v)` or `R(v) < 0 < R(u)`. -/
private def isolatePolyRootBetween (R : CoordinatePolynomial) {u v : CoherentNamed}
    (uOwner : Sidecar u) (vOwner : Sidecar v)
    (uReal : NamedEquivalent u.name u.conj.name) (vReal : NamedEquivalent v.name v.conj.name)
    (uLtV : Strict u v)
    (hSign : (Strict (polyEval R u) (Coherence.exact 0) × Strict (Coherence.exact 0) (polyEval R v)) ⊕
             (Strict (Coherence.exact 0) (polyEval R u) × Strict (polyEval R v) (Coherence.exact 0))) :
    Σ (r : CoherentNamed), Sidecar r × NamedEquivalent r.name r.conj.name ×
      Strict u r × Strict r v × NamedEquivalent (polyEval R r).name (Coherence.exact 0).name := by
  let gMap : Map := ⟨R, ⟨[1]⟩⟩
  let pos1 : PositiveOn ⟨[1]⟩ u v := positiveOnConstOne u v
  let huQ := pos1.strictZeroLt uReal (.inr (NamedEquivalent.refl _)) (.inl uLtV)
  let hvQ := pos1.strictZeroLt vReal (.inl uLtV) (.inr (NamedEquivalent.refl _))
  have hDiff : Strict (gMap.eval u huQ) (gMap.eval v hvQ) ⊕ Strict (gMap.eval v hvQ) (gMap.eval u huQ) :=
    match hSign with
    | .inl ⟨hU, hV⟩ =>
      .inl (strict_replace_both (hU.trans hV) (polyMapEvalEq R u uReal huQ).symm (polyMapEvalEq R v vReal hvQ).symm)
    | .inr ⟨hU, hV⟩ =>
      .inr (strict_replace_both (hV.trans hU) (polyMapEvalEq R v vReal hvQ).symm (polyMapEvalEq R u uReal huQ).symm)
  let zOwner : Sidecar (Coherence.exact 0) := Sidecar.ofRational (RationalSidecar.exact 0)
  have zReal : NamedEquivalent (Coherence.exact 0).name (Coherence.exact 0).conj.name :=
    CoherentNamed.conj_exact 0
  -- Note: `gaussianPolynomial R` is directly nonzero since `R(u) ≠ R(v)`!
  -- Using `homogSubst` with `X` (`⟨[1, 0]⟩`, `d = 1`) OR directly `homogSubst_nonzero_of_imageDiff` on `gMap`:
  have hRNz : (gaussianPolynomial R).isZero = false := by
    cases hZ : (gaussianPolynomial R).isZero with
    | false => rfl
    | true =>
      exact False.elim (by
        have hNorm : (gaussianPolynomial R).normalize.coeffs = [] := by
          unfold DensePolynomial.isZero at hZ
          cases hC : (gaussianPolynomial R).normalize.coeffs with
          | nil => rfl
          | cons _ _ => rw [hC] at hZ; cases hZ
        have hZeroEval : ∀ {x : CoherentNamed},
            NamedEquivalent (polyEval R x).name (Coherence.exact 0).name := fun {x} => by
          let sx := GeometricApproximation.ofNamed x.name
          have hAg := CoherentEvaluation.evaluate_agrees (gaussianPolynomial R) x sx
            (CoherentEvaluation.named_agrees x)
          have hS : ∀ k, (Evaluation.evaluate (gaussianPolynomial R) sx).sample k =
              (GeometricApproximation.exact 0).sample k := fun k => by
            change (gaussianPolynomial R).eval (sx.sample k) = 0
            rw [← DensePolynomial.eval_normalize]
            change DensePolynomial.evalCoeffs (sx.sample k) (gaussianPolynomial R).normalize.coeffs = 0
            rw [hNorm]; rfl
          exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
            (CoherentEvaluation.exact_agrees 0).symm)
        cases hSign with
        | inl p => exact strict_not_equiv p.1 hZeroEval
        | inr p => exact strict_not_equiv p.1 hZeroEval.symm)
  have hRDegPos : 0 < (gaussianPolynomial R).natDegree := by
    cases hD : (gaussianPolynomial R).natDegree with
    | succ _ => exact Nat.succ_pos _
    | zero =>
      exact False.elim (by
        have hConst : ∀ x y : Gaussian.Basic.Canonical,
            (gaussianPolynomial R).eval x = (gaussianPolynomial R).eval y := by
          intro x y
          rw [← DensePolynomial.eval_normalize (gaussianPolynomial R) x,
              ← DensePolynomial.eval_normalize (gaussianPolynomial R) y]
          change DensePolynomial.evalCoeffs x (gaussianPolynomial R).normalize.coeffs =
            DensePolynomial.evalCoeffs y (gaussianPolynomial R).normalize.coeffs
          have hLen : (gaussianPolynomial R).normalize.coeffs.length ≤ 1 := by
            unfold DensePolynomial.natDegree DensePolynomial.degreeCount at hD
            omega0
          cases hC : (gaussianPolynomial R).normalize.coeffs with
          | nil => rfl
          | cons c cs =>
            cases cs with
            | nil =>
              change 0 * x + c = 0 * y + c; ring1
            | cons _ _ =>
              rw [hC] at hLen
              exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hLen))
        let su := GeometricApproximation.ofNamed u.name
        let sv := GeometricApproximation.ofNamed v.name
        have hAgU := CoherentEvaluation.evaluate_agrees (gaussianPolynomial R) u su
          (CoherentEvaluation.named_agrees u)
        have hAgV := CoherentEvaluation.evaluate_agrees (gaussianPolynomial R) v sv
          (CoherentEvaluation.named_agrees v)
        have hEqUV : NamedEquivalent (polyEval R u).name (polyEval R v).name :=
          hAgU.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _
            (fun k => hConst (su.sample k) (sv.sample k))).toNamed.trans hAgV.symm)
        cases hSign with
        | inl p => exact strict_not_equiv (p.1.trans p.2) hEqUV
        | inr p => exact strict_not_equiv (p.2.trans p.1) hEqUV.symm)
  let ⟨span, loIn, hiIn⟩ := enclosingSpan uReal vReal
  let bank := isolateTotal (gaussianPolynomial R) hRNz span none 2000
  -- Scan `bank.sites` for the first site strictly inside `(u, v)`.
  let rec findIn :
      (sites : List (TotalRealSite (gaussianPolynomial R))) →
      (Σ (r : CoherentNamed), Sidecar r × NamedEquivalent r.name r.conj.name ×
        Strict u r × Strict r v × NamedEquivalent (polyEval R r).name (Coherence.exact 0).name) ⊕
      PLift (∀ s ∈ sites, Nonempty (Weak s.channel u) ∨ Nonempty (Weak v s.channel))
    | [] => .inr ⟨fun _ h => by cases h⟩
    | s :: rest =>
      match (Sidecar.compareOrder uOwner s.owner uReal s.real).order with
      | .inl eqU =>
        match findIn rest with
        | .inl hit => .inl hit
        | .inr ⟨hRest⟩ => .inr ⟨fun x hx => by
            cases hx with
            | head => exact Or.inl ⟨.inr eqU.symm⟩
            | tail _ hIn => exact hRest x hIn⟩
      | .inr (.inr gtU) =>
        match findIn rest with
        | .inl hit => .inl hit
        | .inr ⟨hRest⟩ => .inr ⟨fun x hx => by
            cases hx with
            | head => exact Or.inl ⟨.inl gtU⟩
            | tail _ hIn => exact hRest x hIn⟩
      | .inr (.inl ltU) =>
        match (Sidecar.compareOrder s.owner vOwner s.real vReal).order with
        | .inr (.inl ltV) => .inl ⟨s.channel, s.owner, s.real, ltU, ltV, s.equation⟩
        | .inl eqV =>
          match findIn rest with
          | .inl hit => .inl hit
          | .inr ⟨hRest⟩ => .inr ⟨fun x hx => by
              cases hx with
              | head => exact Or.inr ⟨.inr eqV.symm⟩
              | tail _ hIn => exact hRest x hIn⟩
        | .inr (.inr gtV) =>
          match findIn rest with
          | .inl hit => .inl hit
          | .inr ⟨hRest⟩ => .inr ⟨fun x hx => by
              cases hx with
              | head => exact Or.inr ⟨.inl gtV⟩
              | tail _ hIn => exact hRest x hIn⟩
  match findIn bank.sites with
  | .inl hit => exact hit
  | .inr ⟨hAllOut⟩ =>
    exact False.elim (by
      -- Construct an interior root `r ∈ (u, v)` via `rationalPreimageOfSignChange` on `gMap`!
      have hSignG :=
        match hSign with
        | .inl ⟨hU, hV⟩ =>
          Sum.inl ((hU.replaceFirst (polyMapEvalEq R u uReal huQ).symm).2.val,
                   (hV.replaceSecond (polyMapEvalEq R v vReal hvQ).symm).2.val)
        | .inr ⟨hU, hV⟩ =>
          Sum.inr ((hU.replaceSecond (polyMapEvalEq R u uReal huQ).symm).2.val,
                   (hV.replaceFirst (polyMapEvalEq R v vReal hvQ).symm).2.val)
      let res := rationalPreimageOfSignChange gMap uReal vReal zOwner zReal uLtV pos1 hSignG
      have hRZero : NamedEquivalent (polyEval R res.root).name (Coherence.exact 0).name :=
        (polyMapEvalEq R res.root res.rootReal res.denPos).symm.trans res.imageEq
      let hRes := residualOfZero (gaussianPolynomial R) hRDegPos hRZero
      have hLoSpan : Strict (Coherence.exact (realPoint span.lower)) res.root := loIn.trans res.leftStrict
      have hHiSpan : Strict res.root (Coherence.exact (realPoint span.upper)) := res.rightStrict.trans hiIn
      refine bank.noRootAway res.rootReal hRes hLoSpan hHiSpan ?_
      intro s hsMem
      cases hAllOut s hsMem with
      | inl hLeU =>
        obtain ⟨wSU⟩ := hLeU
        exact Or.inr ⟨strict_of_weak_strict wSU res.leftStrict⟩
      | inr hVLe =>
        obtain ⟨wVS⟩ := hVLe
        exact Or.inl ⟨strict_of_strict_weak res.rightStrict wVS⟩)

/-- Construct an algebraic `Sidecar` for `f.eval x hQ` from `xOwner : Sidecar x` via
`Horner.AlgebraicInput.evaluate`, `Sidecar.inverse`, and `Sidecar.transport`. -/
private def evalSidecar (f : Map) {x : CoherentNamed} (xOwner : Sidecar x)
    (hQ : Strict (Coherence.exact 0) (polyEval f.den x)) : Sidecar (f.eval x hQ) := by
  let pRes := Horner.AlgebraicInput.evaluate xOwner (gaussianPolynomial f.num)
  let qRes := Horner.AlgebraicInput.evaluate xOwner (gaussianPolynomial f.den)
  match qRes.output.inverse with
  | .obstructed zero =>
    exact False.elim (strict_not_equiv hQ zero.symm)
  | .ready prepared _ invOwner _ =>
    let inv := divOfStrictPos (Coherence.exact 1) (polyEval f.den x) hQ
    have hInvMul : NamedEquivalent ((polyEval f.den x).mul inv).name (Coherence.exact 1).name := by
      have hComm : NamedEquivalent ((polyEval f.den x).mul inv).name (inv.mul (polyEval f.den x)).name := by
        let sq := GeometricApproximation.ofNamed (polyEval f.den x).name
        let si := GeometricApproximation.ofNamed inv.name
        have h1 := CoherentEvaluation.mul_agrees _ _ sq si
          (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _)
        have h2 := CoherentEvaluation.mul_agrees _ _ si sq
          (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _)
        have hS : ∀ k, (sq.mul si).sample k = (si.mul sq).sample k := fun k => by
          rw [GeometricApproximation.mul_sample, GeometricApproximation.mul_sample]; ring1
        exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans h2.symm)
      exact hComm.trans (divOfStrictPos_mul (Coherence.exact 1) (polyEval f.den x) hQ)
    have hPrepEq : NamedEquivalent (prepared.quotient (Coherence.exact 1)).name inv.name :=
      prepared.reciprocal_equivalent_of_product inv hInvMul
    have hProdEq : NamedEquivalent
        ((f.eval x hQ).mul (polyEval f.den x)).name
        (((polyEval f.num x).mul (prepared.quotient (Coherence.exact 1))).mul (polyEval f.den x)).name := by
      let sp := GeometricApproximation.ofNamed (polyEval f.num x).name
      let si := GeometricApproximation.ofNamed inv.name
      let sq := GeometricApproximation.ofNamed (polyEval f.den x).name
      have hAssoc : NamedEquivalent
          (((polyEval f.num x).mul inv).mul (polyEval f.den x)).name
          ((polyEval f.num x).mul ((polyEval f.den x).mul inv)).name := by
        have h1 := CoherentEvaluation.mul_agrees _ _ (sp.mul si) sq
          (CoherentEvaluation.mul_agrees _ _ sp si
            (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
          (CoherentEvaluation.named_agrees _)
        have h2 := CoherentEvaluation.mul_agrees _ _ sp (sq.mul si)
          (CoherentEvaluation.named_agrees _)
          (CoherentEvaluation.mul_agrees _ _ sq si
            (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
        have hS : ∀ k, ((sp.mul si).mul sq).sample k = (sp.mul (sq.mul si)).sample k := fun k => by
          rw [GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
              GeometricApproximation.mul_sample, GeometricApproximation.mul_sample]; ring1
        exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans h2.symm)
      have hMul1 : NamedEquivalent ((polyEval f.num x).mul (Coherence.exact 1)).name (polyEval f.num x).name := by
        have hAg := CoherentEvaluation.mul_agrees _ _ sp (GeometricApproximation.exact 1)
          (CoherentEvaluation.named_agrees _) (CoherentEvaluation.exact_agrees 1)
        have hS : ∀ k, (sp.mul (GeometricApproximation.exact 1)).sample k = sp.sample k := fun k => by
          rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, mul_one]
        exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
          (CoherentEvaluation.named_agrees _).symm)
      have hInvP : NamedEquivalent
          (((polyEval f.num x).mul inv).mul (polyEval f.den x)).name (polyEval f.num x).name :=
        hAssoc.trans ((coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) hInvMul).trans hMul1)
      have hPrepMul : NamedEquivalent
          ((polyEval f.num x).mul (prepared.quotient (Coherence.exact 1))).name
          ((polyEval f.num x).mul inv).name :=
        coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) hPrepEq
      have hQPrep : NamedEquivalent
          (((polyEval f.num x).mul (prepared.quotient (Coherence.exact 1))).mul (polyEval f.den x)).name
          (((polyEval f.num x).mul inv).mul (polyEval f.den x)).name :=
        coherentMul_respects _ _ _ _ hPrepMul (NamedEquivalent.refl _)
      exact (f.eval_mul_den x hQ).trans (hInvP.symm.trans hQPrep.symm)
    have hEq : NamedEquivalent (f.eval x hQ).name
        ((polyEval f.num x).mul (prepared.quotient (Coherence.exact 1))).name :=
      equiv_of_mul_equiv_pos hQ hProdEq
    exact (pRes.output.mul invOwner).transport hEq

/-! ### Multi-step pullback chain for rational maps -/

set_option genInjectivity false in
/-- Certified `k`-step endpoint trajectory `j ↦ f^[j](start)` for a rational map `f`. -/
structure EndpointTrajectory (f : Map) (k : Nat) (start : CoherentNamed) : Type 2 where
  /-- Exact trajectory `j ↦ f^[j](start)`. -/
  traj : Nat → CoherentNamed
  /-- Operational realness of every iterate `traj j`. -/
  real : ∀ j, NamedEquivalent (traj j).name (traj j).conj.name
  /-- Initial condition `traj 0 = start`. -/
  zero : traj 0 = start
  /-- Denominator positivity along `traj` for `j < k`. -/
  denPos : ∀ j, j < k → Strict (Coherence.exact 0) (polyEval f.den (traj j))
  /-- Step equations for `traj`. -/
  step : ∀ j (hj : j < k), NamedEquivalent (traj (j + 1)).name (f.eval (traj j) (denPos j hj)).name

constructive_injectivity EndpointTrajectory

set_option genInjectivity false in
/-- Certified `k`-step backward pullback chain along a finite region sequence
`regs 0 → regs 1 → ... → regs k` inside `[lo, hi]`. -/
structure RationalChain (f : Map) (lo hi : CoherentNamed) (pos : PositiveOn f.den lo hi)
    (k : Nat) (regs : Nat → OwnedInterval) : Type 2 where
  /-- Initial subinterval `K_0 ⊆ regs 0`. -/
  interval : IntervalWithin (regs 0).left (regs 0).right
  /-- Left-endpoint trajectory `j ↦ f^[j](interval.left)`. -/
  left : EndpointTrajectory f k interval.left
  /-- Right-endpoint trajectory `j ↦ f^[j](interval.right)`. -/
  right : EndpointTrajectory f k interval.right
  /-- Endpoint covering equations at step `k`. -/
  endpointImages :
    (NamedEquivalent (left.traj k).name (regs k).left.name ×
     NamedEquivalent (right.traj k).name (regs k).right.name) ⊕
    (NamedEquivalent (left.traj k).name (regs k).right.name ×
     NamedEquivalent (right.traj k).name (regs k).left.name)
  /-- Pointwise itinerary: every point `pt ∈ interval` has an orbit staying in `regs j` for all `j ≤ k`. -/
  pointwise : (pt : IntervalWithin.Point interval) →
    Σ (orb : Nat → CoherentNamed),
      (∀ j, NamedEquivalent (orb j).name (orb j).conj.name) ×
      PLift (orb 0 = pt.channel) ×
      (∀ j, j ≤ k → Weak (regs j).left (orb j) × Weak (orb j) (regs j).right) ×
      (∀ j, j < k →
        (hQ : Strict (Coherence.exact 0) (polyEval f.den (orb j))) ×
        NamedEquivalent (orb (j + 1)).name (f.eval (orb j) hQ).name)

constructive_injectivity RationalChain

/-- Helper: build an `IntervalWithin.Point` from a point `pt ∈ step.interval` pushed forward by `f`. -/
private def pushPoint {f : Map} {source target : OwnedInterval}
    {pos : PositiveOn f.den source.left source.right}
    {inner : IntervalWithin target.left target.right}
    (step : RationalPullbackStep f source target pos inner)
    (pt : IntervalWithin.Point step.interval) :
    IntervalWithin.Point inner :=
  let hQ := pos.strictZeroLt pt.real pt.outer.lowerBound pt.outer.upperBound
  let img := f.eval pt.channel hQ
  let imgOwner := evalSidecar f pt.owner hQ
  let imgReal := f.eval_real pt.real hQ
  let ⟨hLo, hHi⟩ := step.imageIn pt
  { channel := img
    owner := imgOwner
    real := imgReal
    lower := hLo
    upper := hHi }

/-- Pull a `RationalChain` back by one step across a covering edge `f(reg0) ⊇ reg1`. -/
private def prependRationalStep {f : Map} {lo hi : CoherentNamed} {pos : PositiveOn f.den lo hi}
    {k : Nat} {regs : Nat → OwnedInterval}
    (hReg0Lo : Weak lo (regs 0).left) (hReg0Hi : Weak (regs 0).right hi)
    (cover0 : RationalCovers f (regs 0) (pos.restrict hReg0Lo hReg0Hi) (regs 1))
    (tail : RationalChain f lo hi pos k (fun j => regs (j + 1))) :
    RationalChain f lo hi pos (k + 1) regs := by
  let pos0 := pos.restrict hReg0Lo hReg0Hi
  let step := rationalPullbackStep f (regs 0) (regs 1) pos0 cover0 tail.interval
  -- Left and right trajectories: `0 ↦ step.interval.{left, right}`, `j + 1 ↦ tail.{left, right}.traj j` (or swapped)!
  let leftTraj : Nat → CoherentNamed
    | 0 => step.interval.left
    | j + 1 =>
      match step.endpointImages with
      | .inl _ => tail.left.traj j
      | .inr _ => tail.right.traj j
  let rightTraj : Nat → CoherentNamed
    | 0 => step.interval.right
    | j + 1 =>
      match step.endpointImages with
      | .inl _ => tail.right.traj j
      | .inr _ => tail.left.traj j
  have hLeftReal : ∀ j, NamedEquivalent (leftTraj j).name (leftTraj j).conj.name := fun j => by
    cases j with
    | zero => exact step.interval.leftReal
    | succ j =>
      dsimp only [leftTraj]
      cases step.endpointImages with
      | inl _ => exact tail.left.real j
      | inr _ => exact tail.right.real j
  have hRightReal : ∀ j, NamedEquivalent (rightTraj j).name (rightTraj j).conj.name := fun j => by
    cases j with
    | zero => exact step.interval.rightReal
    | succ j =>
      dsimp only [rightTraj]
      cases step.endpointImages with
      | inl _ => exact tail.right.real j
      | inr _ => exact tail.left.real j
  let hLeftDenPos : ∀ j, j < k + 1 → Strict (Coherence.exact 0) (polyEval f.den (leftTraj j)) := fun j hj => by
    cases j with
    | zero => exact step.leftDenPos
    | succ j =>
      dsimp only [leftTraj]
      cases step.endpointImages with
      | inl _ => exact tail.left.denPos j (Nat.lt_of_succ_lt_succ hj)
      | inr _ => exact tail.right.denPos j (Nat.lt_of_succ_lt_succ hj)
  let hRightDenPos : ∀ j, j < k + 1 → Strict (Coherence.exact 0) (polyEval f.den (rightTraj j)) := fun j hj => by
    cases j with
    | zero => exact step.rightDenPos
    | succ j =>
      dsimp only [rightTraj]
      cases step.endpointImages with
      | inl _ => exact tail.right.denPos j (Nat.lt_of_succ_lt_succ hj)
      | inr _ => exact tail.left.denPos j (Nat.lt_of_succ_lt_succ hj)
  have hLeftStep : ∀ j (hj : j < k + 1),
      NamedEquivalent (leftTraj (j + 1)).name (f.eval (leftTraj j) (hLeftDenPos j hj)).name := fun j hj => by
    cases j with
    | zero =>
      dsimp only [leftTraj, hLeftDenPos]
      cases hEp : step.endpointImages with
      | inl p =>
        rw [tail.left.zero]
        exact p.1.symm
      | inr p =>
        rw [tail.right.zero]
        exact p.1.symm
    | succ j =>
      dsimp only [leftTraj, hLeftDenPos]
      cases step.endpointImages with
      | inl _ => exact tail.left.step j (Nat.lt_of_succ_lt_succ hj)
      | inr _ => exact tail.right.step j (Nat.lt_of_succ_lt_succ hj)
  have hRightStep : ∀ j (hj : j < k + 1),
      NamedEquivalent (rightTraj (j + 1)).name (f.eval (rightTraj j) (hRightDenPos j hj)).name := fun j hj => by
    cases j with
    | zero =>
      dsimp only [rightTraj, hRightDenPos]
      cases hEp : step.endpointImages with
      | inl p =>
        rw [tail.right.zero]
        exact p.2.symm
      | inr p =>
        rw [tail.left.zero]
        exact p.2.symm
    | succ j =>
      dsimp only [rightTraj, hRightDenPos]
      cases step.endpointImages with
      | inl _ => exact tail.right.step j (Nat.lt_of_succ_lt_succ hj)
      | inr _ => exact tail.left.step j (Nat.lt_of_succ_lt_succ hj)
  let hEpFinal :
      (NamedEquivalent (leftTraj (k + 1)).name (regs (k + 1)).left.name ×
       NamedEquivalent (rightTraj (k + 1)).name (regs (k + 1)).right.name) ⊕
      (NamedEquivalent (leftTraj (k + 1)).name (regs (k + 1)).right.name ×
       NamedEquivalent (rightTraj (k + 1)).name (regs (k + 1)).left.name) := by
    dsimp only [leftTraj, rightTraj]
    cases step.endpointImages with
    | inl _ => exact tail.endpointImages
    | inr _ =>
      exact match tail.endpointImages with
      | .inl ⟨hL, hR⟩ => .inr ⟨hR, hL⟩
      | .inr ⟨hL, hR⟩ => .inl ⟨hR, hL⟩
  let hPointwise : (pt : IntervalWithin.Point step.interval) →
      Σ (orb : Nat → CoherentNamed),
        (∀ j, NamedEquivalent (orb j).name (orb j).conj.name) ×
        PLift (orb 0 = pt.channel) ×
        (∀ j, j ≤ k + 1 → Weak (regs j).left (orb j) × Weak (orb j) (regs j).right) ×
        (∀ j, j < k + 1 →
          (hQ : Strict (Coherence.exact 0) (polyEval f.den (orb j))) ×
          NamedEquivalent (orb (j + 1)).name (f.eval (orb j) hQ).name) := fun pt => by
    let pt1 := pushPoint step pt
    let ⟨tailOrb, tailReal, ⟨tailZero⟩, tailIn, tailStep⟩ := tail.pointwise pt1
    let orb : Nat → CoherentNamed
      | 0 => pt.channel
      | j + 1 => tailOrb j
    refine ⟨orb, ?_, ⟨rfl⟩, ?_, ?_⟩
    · intro j
      cases j with
      | zero => exact pt.real
      | succ j => exact tailReal j
    · intro j hj
      cases j with
      | zero => exact ⟨pt.outer.lowerBound, pt.outer.upperBound⟩
      | succ j => exact tailIn j (Nat.le_of_succ_le_succ hj)
    · intro j hj
      cases j with
      | zero =>
        let hQ0 := pos0.strictZeroLt pt.real pt.outer.lowerBound pt.outer.upperBound
        refine ⟨hQ0, ?_⟩
        change NamedEquivalent (tailOrb 0).name (f.eval pt.channel hQ0).name
        rw [tailZero]
        exact NamedEquivalent.refl _
      | succ j => exact tailStep j (Nat.lt_of_succ_lt_succ hj)
  exact ⟨step.interval,
    ⟨leftTraj, hLeftReal, rfl, hLeftDenPos, hLeftStep⟩,
    ⟨rightTraj, hRightReal, rfl, hRightDenPos, hRightStep⟩,
    hEpFinal, hPointwise⟩

/-- Base 0-step chain: the full region `regs 0`. -/
private def baseRationalChain {f : Map} {lo hi : CoherentNamed} {pos : PositiveOn f.den lo hi}
    (regs : Nat → OwnedInterval) : RationalChain f lo hi pos 0 regs :=
  { interval :=
      { left := (regs 0).left
        right := (regs 0).right
        leftOwner := (regs 0).leftOwner
        rightOwner := (regs 0).rightOwner
        leftReal := (regs 0).leftReal
        rightReal := (regs 0).rightReal
        order := (regs 0).order
        lowerInside := .inr (NamedEquivalent.refl _)
        upperInside := .inr (NamedEquivalent.refl _) }
    left :=
      { traj := fun _ => (regs 0).left
        real := fun _ => (regs 0).leftReal
        zero := rfl
        denPos := fun _ h => False.elim (Nat.not_lt_zero _ h)
        step := fun _ h => False.elim (Nat.not_lt_zero _ h) }
    right :=
      { traj := fun _ => (regs 0).right
        real := fun _ => (regs 0).rightReal
        zero := rfl
        denPos := fun _ h => False.elim (Nat.not_lt_zero _ h)
        step := fun _ h => False.elim (Nat.not_lt_zero _ h) }
    endpointImages := .inl ⟨NamedEquivalent.refl _, NamedEquivalent.refl _⟩
    pointwise := fun pt =>
      ⟨fun _ => pt.channel, fun _ => pt.real, ⟨rfl⟩,
        fun j hj => by
          have h0 : j = 0 := Nat.eq_zero_of_le_zero hj
          subst h0
          exact ⟨pt.outer.lowerBound, pt.outer.upperBound⟩,
        fun _ h => False.elim (Nat.not_lt_zero _ h)⟩ }

/-- Build a `k`-step pullback chain along any covered path `regs 0 → regs 1 → ... → regs k`. -/
private def buildRationalChain {f : Map} {lo hi : CoherentNamed} {pos : PositiveOn f.den lo hi} :
    (k : Nat) → (regs : Nat → OwnedInterval) →
    (inHull : ∀ j, j < k → Weak lo (regs j).left × Weak (regs j).right hi) →
    (∀ j (hj : j < k),
      RationalCovers f (regs j) (pos.restrict (inHull j hj).1 (inHull j hj).2) (regs (j + 1))) →
    RationalChain f lo hi pos k regs
  | 0, regs, _, _ => baseRationalChain regs
  | k + 1, regs, inHull, covers =>
    let tail := buildRationalChain k (fun j => regs (j + 1))
      (fun j hj => inHull (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj => covers (j + 1) (Nat.succ_lt_succ hj))
    prependRationalStep (inHull 0 (Nat.zero_lt_succ k)).1 (inHull 0 (Nat.zero_lt_succ k)).2
      (covers 0 (Nat.zero_lt_succ k)) tail

/-- Helper: if `a ≃ b`, then `a - b ≃ 0`. -/
private def sub_eq_zero_of_equiv {a b : CoherentNamed} (hEq : NamedEquivalent a.name b.name) :
    NamedEquivalent (a.sub b).name (Coherence.exact 0).name := by
  let s2 := GeometricApproximation.ofNamed b.name
  have hZero : NamedEquivalent (b.sub b).name (Coherence.exact 0).name := by
    have hAg2 : NamedEquivalent (b.sub b).name (s2.sub s2).toApproximation.toNamed :=
      CoherentEvaluation.add_agrees _ _ s2 s2.neg (CoherentEvaluation.named_agrees _)
        (CoherentEvaluation.neg_agrees _ _ (CoherentEvaluation.named_agrees _))
    have hS : ∀ k, (s2.sub s2).sample k = (GeometricApproximation.exact 0).sample k := fun k => by
      rw [GeometricApproximation.sub_sample, GeometricApproximation.exact_sample, sub_self]
    exact hAg2.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.exact_agrees 0).symm)
  have hEqSub : NamedEquivalent (a.sub b).name (b.sub b).name :=
    (Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic.subtraction_respects
      _ _ _ _ hEq (NamedEquivalent.refl _)).equivalent
  exact hEqSub.trans hZero

/-- Helper: `0 * q ≃ 0`. -/
private def zero_mul_eq_zero (q : CoherentNamed) :
    NamedEquivalent ((Coherence.exact 0).mul q).name (Coherence.exact 0).name := by
  let sq := GeometricApproximation.ofNamed q.name
  have hAg := CoherentEvaluation.mul_agrees _ _ (GeometricApproximation.exact 0) sq
    (CoherentEvaluation.exact_agrees 0) (CoherentEvaluation.named_agrees _)
  have hS : ∀ k, ((GeometricApproximation.exact 0).mul sq).sample k =
      (GeometricApproximation.exact 0).sample k := fun k => by
    rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, zero_mul]
  exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
    (CoherentEvaluation.exact_agrees 0).symm)

/-- Refute `R_n(u) < 0` when `y ≥ u`, `0 < Q_n(u)`, and `R_n(u) ≃ (y - u) · Q_n(u)`. -/
private theorem refuteNegOfGe {u y ru qn : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name) (yReal : NamedEquivalent y.name y.conj.name)
    (qReal : NamedEquivalent qn.name qn.conj.name)
    (hQPos : Strict (Coherence.exact 0) qn)
    (hEq : NamedEquivalent ru.name ((y.sub u).mul qn).name)
    (hGe : Weak u y) (hNeg : Strict ru (Coherence.exact 0)) : False := by
  cases hGe with
  | inr eqUY =>
    have hZero : NamedEquivalent ru.name (Coherence.exact 0).name :=
      hEq.trans ((coherentMul_respects _ _ _ _ (sub_eq_zero_of_equiv eqUY.symm)
        (NamedEquivalent.refl _)).trans (zero_mul_eq_zero qn))
    exact strict_not_equiv hNeg hZero
  | inl ltUY =>
    have hSubPos := sub_pos_of_strict' yReal uReal ltUY
    have hProdPos := strict_pos_mul_pos hSubPos hQPos (real_sub' yReal uReal) qReal
    have hPos := (hProdPos.replaceSecond hEq.symm).2.val
    exact hNeg.not_reverse ⟨hPos⟩

/-- Refute `0 < R_n(u)` when `y ≤ u`, `0 < Q_n(u)`, and `R_n(u) ≃ (y - u) · Q_n(u)`. -/
private theorem refutePosOfLe {u y ru qn : CoherentNamed}
    (uReal : NamedEquivalent u.name u.conj.name) (yReal : NamedEquivalent y.name y.conj.name)
    (qReal : NamedEquivalent qn.name qn.conj.name)
    (hQPos : Strict (Coherence.exact 0) qn)
    (hEq : NamedEquivalent ru.name ((y.sub u).mul qn).name)
    (hLe : Weak y u) (hPos : Strict (Coherence.exact 0) ru) : False := by
  cases hLe with
  | inr eqYU =>
    have hZero : NamedEquivalent ru.name (Coherence.exact 0).name :=
      hEq.trans ((coherentMul_respects _ _ _ _ (sub_eq_zero_of_equiv eqYU)
        (NamedEquivalent.refl _)).trans (zero_mul_eq_zero qn))
    exact strict_not_equiv hPos hZero.symm
  | inl ltYU =>
    have hSubNeg := sub_neg_of_strict' yReal uReal ltYU
    have hProdNeg := strict_neg_mul_pos hSubNeg hQPos (real_sub' yReal uReal) qReal
    have hNeg := (hProdNeg.replaceFirst hEq.symm).2.val
    exact hPos.not_reverse ⟨hNeg⟩

/-- Extract a fixed point `r ∈ chain.interval` of `f^[n]` from a closed `n`-step chain
with `regs n = regs 0`. -/
private def fixedPointFromClosedChain {f : Map} {lo hi : CoherentNamed} {pos : PositiveOn f.den lo hi}
    {n : Nat} {regs : Nat → OwnedInterval} (hClosed : regs n = regs 0)
    (chain : RationalChain f lo hi pos n regs) :
    Σ (r : CoherentNamed), Sidecar r × NamedEquivalent r.name r.conj.name ×
      (pt : IntervalWithin.Point chain.interval) × PLift (pt.channel = r) ×
      (Σ (orb : Nat → CoherentNamed),
        (∀ j, NamedEquivalent (orb j).name (orb j).conj.name) ×
        PLift (orb 0 = r) ×
        (∀ j, j ≤ n → Weak (regs j).left (orb j) × Weak (orb j) (regs j).right) ×
        (∀ j, j < n →
          (hQ : Strict (Coherence.exact 0) (polyEval f.den (orb j))) ×
          NamedEquivalent (orb (j + 1)).name (f.eval (orb j) hQ).name) ×
        NamedEquivalent (orb n).name r.name) := by
  let iv := chain.interval
  let R := f.returnNumerator n
  let zOwner : Sidecar (Coherence.exact 0) := Sidecar.ofRational (RationalSidecar.exact 0)
  have zReal : NamedEquivalent (Coherence.exact 0).name (Coherence.exact 0).conj.name :=
    CoherentNamed.conj_exact 0
  let ruRes := Horner.AlgebraicInput.evaluate iv.leftOwner (gaussianPolynomial R)
  let rvRes := Horner.AlgebraicInput.evaluate iv.rightOwner (gaussianPolynomial R)
  have ruReal := polyEval_real R iv.leftReal
  have rvReal := polyEval_real R iv.rightReal
  have ⟨hQnLPos, hPnLEq⟩ := f.iteratePair_coherent chain.left.traj chain.left.real n
    (fun j hj => ⟨chain.left.denPos j hj, chain.left.step j hj⟩)
  have ⟨hQnRPos, hPnREq⟩ := f.iteratePair_coherent chain.right.traj chain.right.real n
    (fun j hj => ⟨chain.right.denPos j hj, chain.right.step j hj⟩)
  rw [chain.left.zero] at hQnLPos hPnLEq
  rw [chain.right.zero] at hQnRPos hPnREq
  let finishAt (r : CoherentNamed) (rOwn : Sidecar r) (rReal : NamedEquivalent r.name r.conj.name)
      (pt : IntervalWithin.Point iv) (hCh : pt.channel = r)
      (hRZero : NamedEquivalent (polyEval R r).name (Coherence.exact 0).name) :
      Σ (r : CoherentNamed), Sidecar r × NamedEquivalent r.name r.conj.name ×
        (pt : IntervalWithin.Point chain.interval) × PLift (pt.channel = r) ×
        (Σ (orb : Nat → CoherentNamed),
          (∀ j, NamedEquivalent (orb j).name (orb j).conj.name) ×
          PLift (orb 0 = r) ×
          (∀ j, j ≤ n → Weak (regs j).left (orb j) × Weak (orb j) (regs j).right) ×
          (∀ j, j < n →
            (hQ : Strict (Coherence.exact 0) (polyEval f.den (orb j))) ×
            NamedEquivalent (orb (j + 1)).name (f.eval (orb j) hQ).name) ×
          NamedEquivalent (orb n).name r.name) := by
    let ⟨orb, orbReal, ⟨orbZero⟩, orbIn, orbStep⟩ := chain.pointwise pt
    have orbZeroR : orb 0 = r := orbZero.trans hCh
    have ⟨hQnPos, hPnEq⟩ := f.iteratePair_coherent orb orbReal n orbStep
    rw [orbZeroR] at hQnPos hPnEq
    have hFix := f.eq_of_returnNumerator_zero n rReal (orbReal n) hQnPos hPnEq hRZero
    exact ⟨r, rOwn, rReal, pt, ⟨hCh⟩, orb, orbReal, ⟨orbZeroR⟩, orbIn, orbStep, hFix⟩
  let ptLeft : IntervalWithin.Point iv :=
    ⟨iv.left, iv.leftOwner, iv.leftReal, .inr (NamedEquivalent.refl _), .inl iv.order⟩
  let ptRight : IntervalWithin.Point iv :=
    ⟨iv.right, iv.rightOwner, iv.rightReal, .inl iv.order, .inr (NamedEquivalent.refl _)⟩
  match (Sidecar.compareOrder ruRes.output zOwner ruReal zReal).order with
  | .inl hEqU => exact finishAt iv.left iv.leftOwner iv.leftReal ptLeft rfl hEqU
  | .inr hU =>
    match (Sidecar.compareOrder rvRes.output zOwner rvReal zReal).order with
    | .inl hEqV => exact finishAt iv.right iv.rightOwner iv.rightReal ptRight rfl hEqV
    | .inr hV =>
      have hRLeftEq := f.returnNumerator_coherent_eq n iv.leftReal (chain.left.real n) hPnLEq
      have hRRightEq := f.returnNumerator_coherent_eq n iv.rightReal (chain.right.real n) hPnREq
      have hSign : (Strict (polyEval R iv.left) (Coherence.exact 0) ×
                    Strict (Coherence.exact 0) (polyEval R iv.right)) ⊕
                   (Strict (Coherence.exact 0) (polyEval R iv.left) ×
                    Strict (polyEval R iv.right) (Coherence.exact 0)) := by
        cases hU with
        | inl hULt =>
          cases hV with
          | inr hVGt => exact .inl ⟨hULt, hVGt⟩
          | inl hVLt =>
            exact False.elim (by
              have hEp := chain.endpointImages
              rw [hClosed] at hEp
              cases hEp with
              | inl p =>
                exact refuteNegOfGe iv.rightReal (chain.right.real n) (polyEval_real _ iv.rightReal)
                  hQnRPos hRRightEq (weakTrans iv.upperInside (.inr p.2.symm)) hVLt
              | inr p =>
                exact refuteNegOfGe iv.leftReal (chain.left.real n) (polyEval_real _ iv.leftReal)
                  hQnLPos hRLeftEq
                  (.inl (strict_of_strict_weak (strict_of_strict_weak iv.order iv.upperInside) (.inr p.1.symm))) hULt)
        | inr hUGt =>
          cases hV with
          | inl hVLt => exact .inr ⟨hUGt, hVLt⟩
          | inr hVGt =>
            exact False.elim (by
              have hEp := chain.endpointImages
              rw [hClosed] at hEp
              cases hEp with
              | inl p =>
                exact refutePosOfLe iv.leftReal (chain.left.real n) (polyEval_real _ iv.leftReal)
                  hQnLPos hRLeftEq (weakTrans (.inr p.1) iv.lowerInside) hUGt
              | inr p =>
                exact refutePosOfLe iv.rightReal (chain.right.real n) (polyEval_real _ iv.rightReal)
                  hQnRPos hRRightEq
                  (.inl (strict_of_weak_strict (weakTrans (.inr p.2) iv.lowerInside) iv.order)) hVGt)
      let ⟨r, rOwn, rReal, huR, hrV, hRZero⟩ :=
        isolatePolyRootBetween R iv.leftOwner iv.rightOwner iv.leftReal iv.rightReal iv.order hSign
      let ptR : IntervalWithin.Point iv := ⟨r, rOwn, rReal, .inl huR, .inl hrV⟩
      exact finishAt r rOwn rReal ptR rfl hRZero

/-- Cyclic index `k mod n` built by pure structural recursion (zero `Nat.mod` / `propext`). -/
private def cyclicIndex (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => let r := cyclicIndex n k; if r + 1 = n then 0 else r + 1

private theorem cyclicIndex_lt (n : Nat) (nPos : 0 < n) (k : Nat) : cyclicIndex n k < n := by
  induction k with
  | zero => exact nPos
  | succ k ih =>
    dsimp only [cyclicIndex]
    split
    · exact nPos
    · omega0

private theorem cyclicIndex_of_lt (n : Nat) {j : Nat} (hj : j < n) : cyclicIndex n j = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hPrev := ih (Nat.lt_of_succ_lt hj)
    dsimp only [cyclicIndex]
    rw [hPrev]
    split
    · omega0
    · rfl

private theorem cyclicIndex_add_le (n : Nat) (nPos : 0 < n) (k m : Nat) (hm : m ≤ n) :
    cyclicIndex n (k + m) =
      if cyclicIndex n k + m < n then cyclicIndex n k + m else cyclicIndex n k + m - n := by
  induction m with
  | zero =>
    have hLt : cyclicIndex n k + 0 < n := by
      have := cyclicIndex_lt n nPos k; omega0
    split
    · rfl
    · exfalso; omega0
  | succ m ih =>
    have hPrev := ih (Nat.le_of_succ_le hm)
    have hK := cyclicIndex_lt n nPos k
    change cyclicIndex n ((k + m) + 1) = _
    dsimp only [cyclicIndex]
    rw [hPrev]
    split
    · split
      · split
        · exfalso; omega0
        · omega0
      · split
        · omega0
        · exfalso; omega0
    · split
      · split
        · exfalso; omega0
        · omega0
      · split
        · exfalso; omega0
        · omega0

private theorem cyclicIndex_add_period (n : Nat) (nPos : 0 < n) (k : Nat) :
    cyclicIndex n (k + n) = cyclicIndex n k := by
  rw [cyclicIndex_add_le n nPos k n (Nat.le_refl n)]
  split
  · exfalso; omega0
  · omega0

/-- Extend a finite `n`-step closed orbit (`orb n ≃ orb 0`, `0 < n`) periodically to all `k : Nat`
via `k ↦ orb (cyclicIndex n k)`. -/
private def extendPeriodicOrbit (f : Map) (n : Nat) (nPos : 0 < n)
    (orb : Nat → CoherentNamed)
    (orbReal : ∀ j, NamedEquivalent (orb j).name (orb j).conj.name)
    (orbStep : ∀ j, j < n →
      (hQ : Strict (Coherence.exact 0) (polyEval f.den (orb j))) ×
      NamedEquivalent (orb (j + 1)).name (f.eval (orb j) hQ).name)
    (hFix : NamedEquivalent (orb n).name (orb 0).name) :
    Σ (ext : Nat → CoherentNamed),
      (∀ k, NamedEquivalent (ext k).name (ext k).conj.name) ×
      PLift (ext 0 = orb 0) ×
      PLift (∀ j, j < n → ext j = orb j) ×
      (hDen : ∀ k, Strict (Coherence.exact 0) (polyEval f.den (ext k))) ×
      (∀ k, NamedEquivalent (ext (k + 1)).name (f.eval (ext k) (hDen k)).name) ×
      (∀ k, NamedEquivalent (ext (k + n)).name (ext k).name) := by
  let ext : Nat → CoherentNamed := fun k => orb (cyclicIndex n k)
  have hModLt : ∀ k, cyclicIndex n k < n := fun k => cyclicIndex_lt n nPos k
  have hExtZero : ext 0 = orb 0 := rfl
  have hExtLt : ∀ j, j < n → ext j = orb j := fun j hj => by
    change orb (cyclicIndex n j) = orb j
    rw [cyclicIndex_of_lt n hj]
  have hExtReal : ∀ k, NamedEquivalent (ext k).name (ext k).conj.name := fun k => orbReal (cyclicIndex n k)
  let hDen : ∀ k, Strict (Coherence.exact 0) (polyEval f.den (ext k)) := fun k =>
    (orbStep (cyclicIndex n k) (hModLt k)).1
  have hExtStep : ∀ k, NamedEquivalent (ext (k + 1)).name (f.eval (ext k) (hDen k)).name := fun k => by
    let r := cyclicIndex n k
    have hrLt : r < n := hModLt k
    have hStepR := (orbStep r hrLt).2
    change NamedEquivalent (orb (if r + 1 = n then 0 else r + 1)).name (f.eval (orb r) (orbStep r hrLt).1).name
    split
    · rename_i hRN
      have hStepN : NamedEquivalent (orb n).name (f.eval (orb r) (orbStep r hrLt).1).name := by
        rw [← hRN]; exact hStepR
      exact hFix.symm.trans hStepN
    · exact hStepR
  have hPeriodic : ∀ k, NamedEquivalent (ext (k + n)).name (ext k).name := fun k => by
    change NamedEquivalent (orb (cyclicIndex n (k + n))).name (orb (cyclicIndex n k)).name
    rw [cyclicIndex_add_period n nPos k]
    exact NamedEquivalent.refl _
  exact ⟨ext, hExtReal, ⟨hExtZero⟩, ⟨hExtLt⟩, hDen, hExtStep, hPeriodic⟩

/-- Compare two iterates `orb i` and `orb j` decidably using `rOwner : Sidecar (orb 0)`
and cross-multiplication `P_i(r) · Q_j(r)` vs `P_j(r) · Q_i(r)`. -/
private def compareOrbitPoints (f : Map) {orb : Nat → CoherentNamed}
    (rOwner : Sidecar (orb 0)) (orbReal : ∀ k, NamedEquivalent (orb k).name (orb k).conj.name)
    (orbDenPos : ∀ k, Strict (Coherence.exact 0) (polyEval f.den (orb k)))
    (orbStep : ∀ k, NamedEquivalent (orb (k + 1)).name (f.eval (orb k) (orbDenPos k)).name)
    (i j : Nat) :
    NamedEquivalent (orb i).name (orb j).name ⊕
    (Strict (orb i) (orb j) ⊕ Strict (orb j) (orb i)) := by
  have ⟨hQiPos, hPiEq⟩ := f.iteratePair_coherent orb orbReal i (fun k _ => ⟨orbDenPos k, orbStep k⟩)
  have ⟨hQjPos, hPjEq⟩ := f.iteratePair_coherent orb orbReal j (fun k _ => ⟨orbDenPos k, orbStep k⟩)
  let piRes := Horner.AlgebraicInput.evaluate rOwner (gaussianPolynomial (f.iteratePair i).1)
  let qiRes := Horner.AlgebraicInput.evaluate rOwner (gaussianPolynomial (f.iteratePair i).2)
  let pjRes := Horner.AlgebraicInput.evaluate rOwner (gaussianPolynomial (f.iteratePair j).1)
  let qjRes := Horner.AlgebraicInput.evaluate rOwner (gaussianPolynomial (f.iteratePair j).2)
  let lhsOwner := Sidecar.mul piRes.output qjRes.output
  let rhsOwner := Sidecar.mul pjRes.output qiRes.output
  have hPiReal := polyEval_real (f.iteratePair i).1 (orbReal 0)
  have hQiReal := polyEval_real (f.iteratePair i).2 (orbReal 0)
  have hPjReal := polyEval_real (f.iteratePair j).1 (orbReal 0)
  have hQjReal := polyEval_real (f.iteratePair j).2 (orbReal 0)
  have lhsReal := real_mul' hPiReal hQjReal
  have rhsReal := real_mul' hPjReal hQiReal
  have hQQPos : Strict (Coherence.exact 0)
      ((polyEval (f.iteratePair i).2 (orb 0)).mul (polyEval (f.iteratePair j).2 (orb 0))) :=
    strict_pos_mul_pos hQiPos hQjPos hQiReal hQjReal
  -- Helper: `(orb i) · (Qi · Qj) ≃ Pi · Qj` and `(orb j) · (Qi · Qj) ≃ Pj · Qi`!
  have hMulI : NamedEquivalent
      ((orb i).mul ((polyEval (f.iteratePair i).2 (orb 0)).mul (polyEval (f.iteratePair j).2 (orb 0)))).name
      ((polyEval (f.iteratePair i).1 (orb 0)).mul (polyEval (f.iteratePair j).2 (orb 0))).name := by
    let sx := GeometricApproximation.ofNamed (orb i).name
    let sqi := GeometricApproximation.ofNamed (polyEval (f.iteratePair i).2 (orb 0)).name
    let sqj := GeometricApproximation.ofNamed (polyEval (f.iteratePair j).2 (orb 0)).name
    have hAssoc : NamedEquivalent
        ((orb i).mul ((polyEval (f.iteratePair i).2 (orb 0)).mul (polyEval (f.iteratePair j).2 (orb 0)))).name
        (((orb i).mul (polyEval (f.iteratePair i).2 (orb 0))).mul (polyEval (f.iteratePair j).2 (orb 0))).name := by
      have h1 := CoherentEvaluation.mul_agrees _ _ sx (sqi.mul sqj)
        (CoherentEvaluation.named_agrees _)
        (CoherentEvaluation.mul_agrees _ _ sqi sqj
          (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
      have h2 := CoherentEvaluation.mul_agrees _ _ (sx.mul sqi) sqj
        (CoherentEvaluation.mul_agrees _ _ sx sqi
          (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
        (CoherentEvaluation.named_agrees _)
      have hS : ∀ k, (sx.mul (sqi.mul sqj)).sample k = ((sx.mul sqi).mul sqj).sample k := fun k => by
        rw [GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
            GeometricApproximation.mul_sample, GeometricApproximation.mul_sample]; ring1
      exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans h2.symm)
    exact hAssoc.trans (coherentMul_respects _ _ _ _ hPiEq.symm (NamedEquivalent.refl _))
  have hMulJ : NamedEquivalent
      ((orb j).mul ((polyEval (f.iteratePair i).2 (orb 0)).mul (polyEval (f.iteratePair j).2 (orb 0)))).name
      ((polyEval (f.iteratePair j).1 (orb 0)).mul (polyEval (f.iteratePair i).2 (orb 0))).name := by
    let sy := GeometricApproximation.ofNamed (orb j).name
    let sqi := GeometricApproximation.ofNamed (polyEval (f.iteratePair i).2 (orb 0)).name
    let sqj := GeometricApproximation.ofNamed (polyEval (f.iteratePair j).2 (orb 0)).name
    have hSwap : NamedEquivalent
        ((orb j).mul ((polyEval (f.iteratePair i).2 (orb 0)).mul (polyEval (f.iteratePair j).2 (orb 0)))).name
        (((orb j).mul (polyEval (f.iteratePair j).2 (orb 0))).mul (polyEval (f.iteratePair i).2 (orb 0))).name := by
      have h1 := CoherentEvaluation.mul_agrees _ _ sy (sqi.mul sqj)
        (CoherentEvaluation.named_agrees _)
        (CoherentEvaluation.mul_agrees _ _ sqi sqj
          (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
      have h2 := CoherentEvaluation.mul_agrees _ _ (sy.mul sqj) sqi
        (CoherentEvaluation.mul_agrees _ _ sy sqj
          (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
        (CoherentEvaluation.named_agrees _)
      have hS : ∀ k, (sy.mul (sqi.mul sqj)).sample k = ((sy.mul sqj).mul sqi).sample k := fun k => by
        rw [GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
            GeometricApproximation.mul_sample, GeometricApproximation.mul_sample]; ring1
      exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans h2.symm)
    exact hSwap.trans (coherentMul_respects _ _ _ _ hPjEq.symm (NamedEquivalent.refl _))
  -- Helper: from `a · Q < b · Q` with `0 < Q`, deduce `a < b` via `strict_pos_of_mul_pos`!
  have cancelLt : ∀ {a b : CoherentNamed},
      NamedEquivalent a.name a.conj.name → NamedEquivalent b.name b.conj.name →
      Strict (a.mul ((polyEval (f.iteratePair i).2 (orb 0)).mul (polyEval (f.iteratePair j).2 (orb 0))))
             (b.mul ((polyEval (f.iteratePair i).2 (orb 0)).mul (polyEval (f.iteratePair j).2 (orb 0)))) →
      Strict a b := by
    intro a b haR hbR hLt
    let q := (polyEval (f.iteratePair i).2 (orb 0)).mul (polyEval (f.iteratePair j).2 (orb 0))
    have hqR := real_mul' hQiReal hQjReal
    have hSubPos := sub_pos_of_strict' (real_mul' hbR hqR) (real_mul' haR hqR) hLt
    have hDist : NamedEquivalent ((b.mul q).sub (a.mul q)).name ((b.sub a).mul q).name := by
      let sa := GeometricApproximation.ofNamed a.name
      let sb := GeometricApproximation.ofNamed b.name
      let sq := GeometricApproximation.ofNamed q.name
      have h1 := CoherentEvaluation.add_agrees (b.mul q) (a.mul q).neg (sb.mul sq) (sa.mul sq).neg
        (CoherentEvaluation.mul_agrees _ _ sb sq
          (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _))
        (CoherentEvaluation.neg_agrees _ _
          (CoherentEvaluation.mul_agrees _ _ sa sq
            (CoherentEvaluation.named_agrees _) (CoherentEvaluation.named_agrees _)))
      have h2 := CoherentEvaluation.mul_agrees (b.sub a) q (sb.sub sa) sq
        (CoherentEvaluation.add_agrees _ _ sb sa.neg (CoherentEvaluation.named_agrees _)
          (CoherentEvaluation.neg_agrees _ _ (CoherentEvaluation.named_agrees _)))
        (CoherentEvaluation.named_agrees _)
      have hS : ∀ k, ((sb.mul sq).add (sa.mul sq).neg).sample k = ((sb.sub sa).mul sq).sample k := fun k => by
        rw [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
            GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
            GeometricApproximation.mul_sample, GeometricApproximation.sub_sample]; ring1
      exact h1.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans h2.symm)
    have hProdPos := (hSubPos.replaceSecond hDist).2.val
    have hBaPos := strict_pos_of_mul_pos hQQPos hProdPos (real_sub' hbR haR) hqR
    exact strict_of_sub_pos hBaPos
  match (Sidecar.compareOrder lhsOwner rhsOwner lhsReal rhsReal).order with
  | .inl hEq =>
    exact .inl (equiv_of_mul_equiv_pos hQQPos (hMulI.trans (hEq.trans hMulJ.symm)))
  | .inr (.inl hLt) =>
    exact .inr (.inl (cancelLt (orbReal i) (orbReal j) (strict_replace_both hLt hMulI.symm hMulJ.symm)))
  | .inr (.inr hGt) =>
    exact .inr (.inr (cancelLt (orbReal j) (orbReal i) (strict_replace_both hGt hMulJ.symm hMulI.symm)))

/-- Main constructive Period-Three theorem for pole-clear rational maps:
given any pole-clear rational map `f` with an algebraic 3-cycle `p0 < p1 < p2` and
uniformly positive denominator on `[p0, p2]`, construct a certified prime period-`n`
algebraic periodic orbit for every `n > 0`. -/
def construct (input : RationalInput) (n : Nat) (nPos : 0 < n) :
    RationalPeriodicOrbit input.map n := by
  let f := input.map
  let pos := input.posOnHull
  let h02 : Strict input.p0 input.p2 := input.lt01.trans input.lt12
  let hQ0 := pos.strictZeroLt input.p0Real (.inr (NamedEquivalent.refl _)) (.inl h02)
  let hQ1 := pos.strictZeroLt input.p1Real (.inl input.lt01) (.inl input.lt12)
  let hQ2 := pos.strictZeroLt input.p2Real (.inl h02) (.inr (NamedEquivalent.refl _))
  -- Direct reuse of the input 3-cycle when `n = 3` (avoids 3-step algebraic pullback).
  if hN3 : n = 3 then
    subst hN3
    cases input.cycle with
    | inl cyc =>
      let ⟨e0, e1, e2⟩ := cyc
      let orb : Nat → CoherentNamed := fun k =>
        match k % 3 with
        | 0 => input.p0
        | 1 => input.p1
        | _ => input.p2
      let orbDen : ∀ k, Strict (Coherence.exact 0) (polyEval f.den (orb k)) := fun k => by
        dsimp only [orb]
        match h : k % 3 with
        | 0 => exact hQ0
        | 1 => exact hQ1
        | _ + 2 => exact hQ2
      exact
        { point := input.p0
          owner := input.p0Owner
          real := input.p0Real
          orbit := orb
          orbitReal := fun k => by
            dsimp only [orb]
            match k % 3 with
            | 0 => exact input.p0Real
            | 1 => exact input.p1Real
            | _ + 2 => exact input.p2Real
          orbitZero := rfl
          orbitDenPos := orbDen
          orbitStep := fun k => by
            match h : k % 3 with
            | 0 =>
              have h1 : (k + 1) % 3 = 1 := by omega0
              have ho1 : orb (k + 1) = input.p1 := by dsimp only [orb]; rw [h1] ; rfl
              have ho0 : orb k = input.p0 := by dsimp only [orb]; rw [h] ; rfl
              rw [ho1]
              exact ((f.eval_congr (orbDen k) _ (by rw [ho0]; exact NamedEquivalent.refl _)).trans e0).symm
            | 1 =>
              have h1 : (k + 1) % 3 = 2 := by omega0
              have ho1 : orb (k + 1) = input.p2 := by dsimp only [orb]; rw [h1] ; rfl
              have ho0 : orb k = input.p1 := by dsimp only [orb]; rw [h] ; rfl
              rw [ho1]
              exact ((f.eval_congr (orbDen k) _ (by rw [ho0]; exact NamedEquivalent.refl _)).trans e1).symm
            | 2 =>
              have h1 : (k + 1) % 3 = 0 := by omega0
              have ho1 : orb (k + 1) = input.p0 := by dsimp only [orb]; rw [h1] ; rfl
              have ho0 : orb k = input.p2 := by dsimp only [orb]; rw [h] ; rfl
              rw [ho1]
              exact ((f.eval_congr (orbDen k) _ (by rw [ho0]; exact NamedEquivalent.refl _)).trans e2).symm
            | m + 3 => exact False.elim (by omega0)
          periodic := fun k => by
            have hMod : (k + 3) % 3 = k % 3 := by omega0
            have hEq : orb (k + 3) = orb k := by dsimp only [orb]; rw [hMod]
            rw [hEq]
            exact NamedEquivalent.refl _
          separated := fun i j hij hj3 => by
            cases i with
            | zero =>
              cases j with
              | zero => exact False.elim (by omega0)
              | succ j =>
                cases j with
                | zero => exact .inl input.lt01
                | succ j =>
                  cases j with
                  | zero => exact .inl h02
                  | succ _ => exact False.elim (by omega0)
            | succ i =>
              cases i with
              | zero =>
                cases j with
                | zero => exact False.elim (by omega0)
                | succ j =>
                  cases j with
                  | zero => exact False.elim (by omega0)
                  | succ j =>
                    cases j with
                    | zero => exact .inl input.lt12
                    | succ _ => exact False.elim (by omega0)
              | succ _ => exact False.elim (by omega0) }
    | inr cyc =>
      let ⟨e0, e2, e1⟩ := cyc
      let orb : Nat → CoherentNamed := fun k =>
        match k % 3 with
        | 0 => input.p0
        | 1 => input.p2
        | _ => input.p1
      let orbDen : ∀ k, Strict (Coherence.exact 0) (polyEval f.den (orb k)) := fun k => by
        dsimp only [orb]
        match h : k % 3 with
        | 0 => exact hQ0
        | 1 => exact hQ2
        | _ + 2 => exact hQ1
      exact
        { point := input.p0
          owner := input.p0Owner
          real := input.p0Real
          orbit := orb
          orbitReal := fun k => by
            dsimp only [orb]
            match k % 3 with
            | 0 => exact input.p0Real
            | 1 => exact input.p2Real
            | _ + 2 => exact input.p1Real
          orbitZero := rfl
          orbitDenPos := orbDen
          orbitStep := fun k => by
            match h : k % 3 with
            | 0 =>
              have h1 : (k + 1) % 3 = 1 := by omega0
              have ho1 : orb (k + 1) = input.p2 := by dsimp only [orb]; rw [h1]; rfl
              have ho0 : orb k = input.p0 := by dsimp only [orb]; rw [h]; rfl
              rw [ho1]
              exact ((f.eval_congr (orbDen k) _ (by rw [ho0]; exact NamedEquivalent.refl _)).trans e0).symm
            | 1 =>
              have h1 : (k + 1) % 3 = 2 := by omega0
              have ho1 : orb (k + 1) = input.p1 := by dsimp only [orb]; rw [h1]; rfl
              have ho0 : orb k = input.p2 := by dsimp only [orb]; rw [h]; rfl
              rw [ho1]
              exact ((f.eval_congr (orbDen k) _ (by rw [ho0]; exact NamedEquivalent.refl _)).trans e2).symm
            | 2 =>
              have h1 : (k + 1) % 3 = 0 := by omega0
              have ho1 : orb (k + 1) = input.p0 := by dsimp only [orb]; rw [h1]; rfl
              have ho0 : orb k = input.p1 := by dsimp only [orb]; rw [h]; rfl
              rw [ho1]
              exact ((f.eval_congr (orbDen k) _ (by rw [ho0]; exact NamedEquivalent.refl _)).trans e1).symm
            | m + 3 => exact False.elim (by omega0)
          periodic := fun k => by
            have hMod : (k + 3) % 3 = k % 3 := by omega0
            have hEq : orb (k + 3) = orb k := by dsimp only [orb]; rw [hMod]
            rw [hEq]
            exact NamedEquivalent.refl _
          separated := fun i j hij hj3 => by
            cases i with
            | zero =>
              cases j with
              | zero => exact False.elim (by omega0)
              | succ j =>
                cases j with
                | zero => exact .inl h02
                | succ j =>
                  cases j with
                  | zero => exact .inl input.lt01
                  | succ _ => exact False.elim (by omega0)
            | succ i =>
              cases i with
              | zero =>
                cases j with
                | zero => exact False.elim (by omega0)
                | succ j =>
                  cases j with
                  | zero => exact False.elim (by omega0)
                  | succ j =>
                    cases j with
                    | zero => exact .inr input.lt12
                    | succ _ => exact False.elim (by omega0)
              | succ _ => exact False.elim (by omega0) }
  else
  -- Build the two Markov regions `regA` and `regB` with `f(A) ⊇ B`, `f(B) ⊇ A`, `f(B) ⊇ B`!
  let int01 : OwnedInterval :=
    ⟨input.p0, input.p1, input.p0Owner, input.p1Owner, input.p0Real, input.p1Real, input.lt01⟩
  let int12 : OwnedInterval :=
    ⟨input.p1, input.p2, input.p1Owner, input.p2Owner, input.p1Real, input.p2Real, input.lt12⟩
  let h01In : Weak input.p0 int01.left × Weak int01.right input.p2 :=
    ⟨.inr (NamedEquivalent.refl _), .inl input.lt12⟩
  let h12In : Weak input.p0 int12.left × Weak int12.right input.p2 :=
    ⟨.inl input.lt01, .inr (NamedEquivalent.refl _)⟩
  -- Unify both 3-cycle orientations into `(regA, regB, inA, inB, covAB, covBA, covBB)`!
  let ⟨regA, regB, inA, inB, covAB, covBA, covBB, hMeetRefute⟩ :
      Σ (regA regB : OwnedInterval)
        (inA : Weak input.p0 regA.left × Weak regA.right input.p2)
        (inB : Weak input.p0 regB.left × Weak regB.right input.p2),
        RationalCovers f regA (pos.restrict inA.1 inA.2) regB ×
        RationalCovers f regB (pos.restrict inB.1 inB.2) regA ×
        RationalCovers f regB (pos.restrict inB.1 inB.2) regB ×
        PLift (∀ {orb : Nat → CoherentNamed}
            (orbDen : ∀ k, Strict (Coherence.exact 0) (polyEval f.den (orb k))),
            (∀ k, NamedEquivalent (orb (k + 1)).name (f.eval (orb k) (orbDen k)).name) →
            Weak regA.left (orb 0) → Weak (orb 0) regA.right →
            Weak regB.left (orb 0) → Weak (orb 0) regB.right →
            (∀ k, NamedEquivalent (orb (k + n)).name (orb k).name) →
            (2 < n → Weak regB.left (orb 2) × Weak (orb 2) regB.right) →
            1 < n → False) := by
    cases input.cycle with
    | inl cyc =>
      -- `p0 → p1 → p2 → p0`: `A = [p0, p1]`, `B = [p1, p2]`
      let ⟨e0, e1, e2⟩ := cyc
      let posA := pos.restrict h01In.1 h01In.2
      let posB := pos.restrict h12In.1 h12In.2
      have c0 : NamedEquivalent (f.eval input.p0 (posA.strictZeroLt input.p0Real (.inr (NamedEquivalent.refl _))
          (.inl input.lt01))).name input.p1.name :=
        (f.eval_congr _ _ (NamedEquivalent.refl _)).trans e0
      have c1A : NamedEquivalent (f.eval input.p1 (posA.strictZeroLt input.p1Real (.inl input.lt01)
          (.inr (NamedEquivalent.refl _)))).name input.p2.name :=
        (f.eval_congr _ _ (NamedEquivalent.refl _)).trans e1
      have c1B : NamedEquivalent (f.eval input.p1 (posB.strictZeroLt input.p1Real (.inr (NamedEquivalent.refl _))
          (.inl input.lt12))).name input.p2.name :=
        (f.eval_congr _ _ (NamedEquivalent.refl _)).trans e1
      have c2 : NamedEquivalent (f.eval input.p2 (posB.strictZeroLt input.p2Real (.inl input.lt12)
          (.inr (NamedEquivalent.refl _)))).name input.p0.name :=
        (f.eval_congr _ _ (NamedEquivalent.refl _)).trans e2
      refine ⟨int01, int12, h01In, h12In,
        .inl ⟨.inr c0, .inr c1A.symm⟩,
        .inr ⟨.inr c2, weakTrans (.inl input.lt12) (.inr c1B.symm)⟩,
        .inr ⟨weakTrans (.inr c2) (.inl input.lt01), .inr c1B.symm⟩,
        ⟨fun {orb} orbDen orbStep _ h0AHi h0BLo _ hPer hIn2 h1LtN => ?_⟩⟩
      -- `orb 0 ∈ [p0, p1] ∩ [p1, p2]` ⇒ `orb 0 ≃ p1`!
      have h0EqP1 : NamedEquivalent (orb 0).name input.p1.name := by
        cases h0AHi with
        | inr eq => exact eq
        | inl lt => exact False.elim (weak_not_strict_rev h0BLo lt)
      have h1EqP2 : NamedEquivalent (orb 1).name input.p2.name :=
        (orbStep 0).trans ((f.eval_congr (orbDen 0) _ h0EqP1).trans e1)
      have h2EqP0 : NamedEquivalent (orb 2).name input.p0.name :=
        (orbStep 1).trans ((f.eval_congr (orbDen 1) _ h1EqP2).trans e2)
      cases hN2 : decide (n = 2) with
      | true =>
        have hEq2 : n = 2 := of_decide_eq_true hN2
        have hPer0 := hPer 0
        rw [Nat.zero_add, hEq2] at hPer0
        exact strict_not_equiv input.lt01 (h2EqP0.symm.trans (hPer0.trans h0EqP1))
      | false =>
        have hNe2 : n ≠ 2 := of_decide_eq_false hN2
        have h2LtN : 2 < n := by omega0
        have h2GeP1 := (hIn2 h2LtN).1
        exact weak_not_strict_rev (weakTrans h2GeP1 (.inr h2EqP0)) input.lt01
    | inr cyc =>
      -- `p0 → p2 → p1 → p0`: `A = [p1, p2]`, `B = [p0, p1]`
      let ⟨e0, e2, e1⟩ := cyc
      let posA := pos.restrict h12In.1 h12In.2
      let posB := pos.restrict h01In.1 h01In.2
      have c1A : NamedEquivalent (f.eval input.p1 (posA.strictZeroLt input.p1Real (.inr (NamedEquivalent.refl _))
          (.inl input.lt12))).name input.p0.name :=
        (f.eval_congr _ _ (NamedEquivalent.refl _)).trans e1
      have c2 : NamedEquivalent (f.eval input.p2 (posA.strictZeroLt input.p2Real (.inl input.lt12)
          (.inr (NamedEquivalent.refl _)))).name input.p1.name :=
        (f.eval_congr _ _ (NamedEquivalent.refl _)).trans e2
      have c0 : NamedEquivalent (f.eval input.p0 (posB.strictZeroLt input.p0Real (.inr (NamedEquivalent.refl _))
          (.inl input.lt01))).name input.p2.name :=
        (f.eval_congr _ _ (NamedEquivalent.refl _)).trans e0
      have c1B : NamedEquivalent (f.eval input.p1 (posB.strictZeroLt input.p1Real (.inl input.lt01)
          (.inr (NamedEquivalent.refl _)))).name input.p0.name :=
        (f.eval_congr _ _ (NamedEquivalent.refl _)).trans e1
      refine ⟨int12, int01, h12In, h01In,
        .inl ⟨.inr c1A, .inr c2.symm⟩,
        .inr ⟨weakTrans (.inr c1B) (.inl input.lt01), .inr c0.symm⟩,
        .inr ⟨.inr c1B, weakTrans (.inl input.lt12) (.inr c0.symm)⟩,
        ⟨fun {orb} orbDen orbStep h0ALo _ _ h0BHi hPer hIn2 h1LtN => ?_⟩⟩
      -- `orb 0 ∈ [p1, p2] ∩ [p0, p1]` ⇒ `orb 0 ≃ p1`!
      have h0EqP1 : NamedEquivalent (orb 0).name input.p1.name := by
        cases h0BHi with
        | inr eq => exact eq
        | inl lt => exact False.elim (weak_not_strict_rev h0ALo lt)
      have h1EqP0 : NamedEquivalent (orb 1).name input.p0.name :=
        (orbStep 0).trans ((f.eval_congr (orbDen 0) _ h0EqP1).trans e1)
      have h2EqP2 : NamedEquivalent (orb 2).name input.p2.name :=
        (orbStep 1).trans ((f.eval_congr (orbDen 1) _ h1EqP0).trans e0)
      cases hN2 : decide (n = 2) with
      | true =>
        have hEq2 : n = 2 := of_decide_eq_true hN2
        have hPer0 := hPer 0
        rw [Nat.zero_add, hEq2] at hPer0
        exact strict_not_equiv input.lt12 (h0EqP1.symm.trans (hPer0.symm.trans h2EqP2))
      | false =>
        have hNe2 : n ≠ 2 := of_decide_eq_false hN2
        have h2LtN : 2 < n := by omega0
        have h2LeP1 := (hIn2 h2LtN).2
        exact weak_not_strict_rev (weakTrans (.inr h2EqP2.symm) h2LeP1) input.lt12
  -- Case split: `n = 1` uses `B → B`; `n ≥ 2` uses `A → B → ... → B → A`!
  cases hN1 : decide (n = 1) with
  | true =>
    have hEq1 : n = 1 := of_decide_eq_true hN1
    subst hEq1
    let regs : Nat → OwnedInterval := fun _ => regB
    let chain := buildRationalChain 1 regs (fun _ _ => inB) (fun _ _ => covBB)
    let ⟨r, rOwn, rReal, _, _, orb, orbReal, ⟨orbZero⟩, _, orbStep, hFix⟩ :=
      fixedPointFromClosedChain (rfl : regs 1 = regs 0) chain
    have hFix0 : NamedEquivalent (orb 1).name (orb 0).name := by rw [orbZero]; exact hFix
    let ⟨ext, extReal, ⟨extZero⟩, _, extDen, extStep, extPer⟩ :=
      extendPeriodicOrbit f 1 (by omega0) orb orbReal orbStep hFix0
    exact
      { point := r
        owner := rOwn
        real := rReal
        orbit := ext
        orbitReal := extReal
        orbitZero := extZero.trans orbZero
        orbitDenPos := extDen
        orbitStep := extStep
        periodic := extPer
        separated := fun i j hij hj1 => False.elim (by omega0) }
  | false =>
    have hNe1 : n ≠ 1 := of_decide_eq_false hN1
    have h1LtN : 1 < n := by omega0
    let regs : Nat → OwnedInterval := fun j => if j = 0 ∨ j = n then regA else regB
    have hReg0 : regs 0 = regA := by
      dsimp only [regs]; split
      · rfl
      · exfalso; omega0
    have hRegN : regs n = regA := by
      dsimp only [regs]; split
      · rfl
      · exfalso; omega0
    have hRegMid : ∀ j, 0 < j → j < n → regs j = regB := fun j h0 hN => by
      dsimp only [regs]
      split
      · exfalso; omega0
      · rfl
    have hClosed : regs n = regs 0 := hRegN.trans hReg0.symm
    let inHull : ∀ j, j < n → Weak input.p0 (regs j).left × Weak (regs j).right input.p2 := fun j hj => by
      cases j with
      | zero => rw [hReg0]; exact inA
      | succ j => rw [hRegMid (j + 1) (Nat.succ_pos j) hj]; exact inB
    let transportCover {s1 s2 t1 t2 : OwnedInterval}
        {p1 : PositiveOn f.den s1.left s1.right} {p2 : PositiveOn f.den s2.left s2.right}
        (hs : s1 = s2) (ht : t1 = t2) (cov : RationalCovers f s1 p1 t1) :
        RationalCovers f s2 p2 t2 := by
      subst hs; subst ht
      exact match cov with
      | .inl ⟨hL, hR⟩ =>
        .inl ⟨weakTrans (.inr (f.eval_congr _ _ (NamedEquivalent.refl _))) hL,
              weakTrans hR (.inr (f.eval_congr _ _ (NamedEquivalent.refl _)))⟩
      | .inr ⟨hL, hR⟩ =>
        .inr ⟨weakTrans (.inr (f.eval_congr _ _ (NamedEquivalent.refl _))) hL,
              weakTrans hR (.inr (f.eval_congr _ _ (NamedEquivalent.refl _)))⟩
    let covers : ∀ j (hj : j < n),
        RationalCovers f (regs j) (pos.restrict (inHull j hj).1 (inHull j hj).2) (regs (j + 1)) := fun j hj => by
      cases j with
      | zero =>
        exact transportCover hReg0.symm (hRegMid 1 (by omega0) h1LtN).symm covAB
      | succ j =>
        have hRCur : regs (j + 1) = regB := hRegMid (j + 1) (Nat.succ_pos j) hj
        cases hLast : decide (j + 2 = n) with
        | true =>
          have hEq : j + 2 = n := of_decide_eq_true hLast
          have hRNext : regs (j + 2) = regA := by rw [hEq]; exact hRegN
          exact transportCover hRCur.symm hRNext.symm covBA
        | false =>
          have hNe : j + 2 ≠ n := of_decide_eq_false hLast
          have hLt : j + 2 < n := by omega0
          have hRNext : regs (j + 2) = regB := hRegMid (j + 2) (Nat.succ_pos _) hLt
          exact transportCover hRCur.symm hRNext.symm covBB
    let chain := buildRationalChain n regs inHull covers
    let ⟨r, rOwn, rReal, _, _, orb, orbReal, ⟨orbZero⟩, orbIn, orbStep, hFix⟩ :=
      fixedPointFromClosedChain hClosed chain
    have hFix0 : NamedEquivalent (orb n).name (orb 0).name := by rw [orbZero]; exact hFix
    let ⟨ext, extReal, ⟨extZero⟩, ⟨extLt⟩, extDen, extStep, extPer⟩ :=
      extendPeriodicOrbit f n nPos orb orbReal orbStep hFix0
    have hExtZeroR : ext 0 = r := extZero.trans orbZero
    have hExtOwner0 : Sidecar (ext 0) := by rw [hExtZeroR]; exact rOwn
    have hSep : ∀ i j, i < j → j < n → Strict (ext i) (ext j) ⊕ Strict (ext j) (ext i) := fun i j hij hjn => by
      match compareOrbitPoints f hExtOwner0 extReal extDen extStep i j with
      | .inr dir => exact dir
      | .inl hEqIJ =>
        exact False.elim (by
          -- Propagate `ext (i + t) ≃ ext (j + t)` for all `t`!
          have hShift : ∀ t, NamedEquivalent (ext (i + t)).name (ext (j + t)).name := fun t => by
            induction t with
            | zero => exact hEqIJ
            | succ t ih =>
              exact (extStep (i + t)).trans
                ((f.eval_congr (extDen (i + t)) (extDen (j + t)) ih).trans (extStep (j + t)).symm)
          let d := j - i
          have hdPos : 0 < d := by omega0
          have hdLt : d < n := by omega0
          -- At `t = n - i`: `i + t = n`, `j + t = d + n`, so `ext 0 ≃ ext n ≃ ext (d + n) ≃ ext d`!
          have hShiftN := hShift (n - i)
          have e1 : i + (n - i) = 0 + n := by omega0
          have e2 : j + (n - i) = d + n := by omega0
          rw [e1, e2] at hShiftN
          have h0EqD : NamedEquivalent (ext 0).name (ext d).name :=
            (extPer 0).symm.trans (hShiftN.trans (extPer d))
          -- `ext 0 ∈ regA` and `ext d ∈ regB`!
          have h0InA : Weak regA.left (ext 0) × Weak (ext 0) regA.right := by
            have h := orbIn 0 (Nat.zero_le n)
            rw [hReg0, ← extZero] at h
            exact h
          have hDInB : Weak regB.left (ext d) × Weak (ext d) regB.right := by
            have h := orbIn d (Nat.le_of_lt hdLt)
            rw [hRegMid d hdPos hdLt, ← extLt d hdLt] at h
            exact h
          have h0InB : Weak regB.left (ext 0) × Weak (ext 0) regB.right :=
            ⟨weakTrans hDInB.1 (.inr h0EqD.symm), weakTrans (.inr h0EqD) hDInB.2⟩
          have h2InB : 2 < n → Weak regB.left (ext 2) × Weak (ext 2) regB.right := fun h2Lt => by
            have h := orbIn 2 (Nat.le_of_lt h2Lt)
            rw [hRegMid 2 (by omega0) h2Lt, ← extLt 2 h2Lt] at h
            exact h
          exact hMeetRefute.down extDen extStep h0InA.1 h0InA.2 h0InB.1 h0InB.2 extPer h2InB h1LtN)
    exact
      { point := r
        owner := rOwn
        real := rReal
        orbit := ext
        orbitReal := extReal
        orbitZero := hExtZeroR
        orbitDenPos := extDen
        orbitStep := extStep
        periodic := extPer
        separated := hSep }

/-! ### Concrete non-polynomial worked example: `f(x) = ((-7/2)x^2 + (13/2)x + 1)/(x^2 + 1)` -/

/-- Concrete non-polynomial pole-clear rational map `f(x) = ((-7/2)x^2 + (13/2)x + 1)/(x^2 + 1)`
with exact 3-cycle `0 → 1 → 2 → 0` and denominator `x^2 + 1 ≥ 1` everywhere. -/
def exampleMap : Map :=
  ⟨⟨[-(7 : Rational) / 2, (13 : Rational) / 2, 1]⟩, ⟨[1, 0, 1]⟩⟩

/-- Helper: evaluate `exampleMap` on an exact rational point `Coherence.exact (realPoint r)`. -/
private def evalRationalExact (f : Map) (r v : Rational)
    (hQ : Strict (Coherence.exact 0) (polyEval f.den (Coherence.exact (realPoint r))))
    (hEq : f.num.eval r = v * f.den.eval r) :
    NamedEquivalent (f.eval (Coherence.exact (realPoint r)) hQ).name
      (Coherence.exact (realPoint v)).name := by
  have hNum : NamedEquivalent (polyEval f.num (Coherence.exact (realPoint r))).name
      (Coherence.exact (realPoint (f.num.eval r))).name := by
    have hAg := CoherentEvaluation.evaluate_agrees (gaussianPolynomial f.num)
      (Coherence.exact (realPoint r)) (GeometricApproximation.exact (realPoint r))
      (CoherentEvaluation.exact_agrees (realPoint r))
    have hS : ∀ k, (Evaluation.evaluate (gaussianPolynomial f.num)
        (GeometricApproximation.exact (realPoint r))).sample k =
        (GeometricApproximation.exact (realPoint (f.num.eval r))).sample k := fun k => by
      change (gaussianPolynomial f.num).eval (realPoint r) = realPoint (f.num.eval r)
      exact Purelib.Polynomial.Dense.Rational.Map.Gaussian.eval_gaussianPolynomial f.num r
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.exact_agrees _).symm)
  have hDen : NamedEquivalent (polyEval f.den (Coherence.exact (realPoint r))).name
      (Coherence.exact (realPoint (f.den.eval r))).name := by
    have hAg := CoherentEvaluation.evaluate_agrees (gaussianPolynomial f.den)
      (Coherence.exact (realPoint r)) (GeometricApproximation.exact (realPoint r))
      (CoherentEvaluation.exact_agrees (realPoint r))
    have hS : ∀ k, (Evaluation.evaluate (gaussianPolynomial f.den)
        (GeometricApproximation.exact (realPoint r))).sample k =
        (GeometricApproximation.exact (realPoint (f.den.eval r))).sample k := fun k => by
      change (gaussianPolynomial f.den).eval (realPoint r) = realPoint (f.den.eval r)
      exact Purelib.Polynomial.Dense.Rational.Map.Gaussian.eval_gaussianPolynomial f.den r
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.exact_agrees _).symm)
  have hMulExact : NamedEquivalent
      ((Coherence.exact (realPoint v)).mul (Coherence.exact (realPoint (f.den.eval r)))).name
      (Coherence.exact (realPoint (f.num.eval r))).name := by
    have hAg := CoherentEvaluation.mul_agrees (Coherence.exact (realPoint v))
      (Coherence.exact (realPoint (f.den.eval r)))
      (GeometricApproximation.exact (realPoint v))
      (GeometricApproximation.exact (realPoint (f.den.eval r)))
      (CoherentEvaluation.exact_agrees _) (CoherentEvaluation.exact_agrees _)
    have hS : ∀ k, ((GeometricApproximation.exact (realPoint v)).mul
        (GeometricApproximation.exact (realPoint (f.den.eval r)))).sample k =
        (GeometricApproximation.exact (realPoint (f.num.eval r))).sample k := fun k => by
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
          GeometricApproximation.exact_sample, GeometricApproximation.exact_sample, hEq]
      apply Gaussian.Basic.ext
      · change v * f.den.eval r - 0 * 0 = v * f.den.eval r; ring1
      · change v * 0 + 0 * f.den.eval r = 0; ring1
    exact hAg.trans ((Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ hS).toNamed.trans
      (CoherentEvaluation.exact_agrees _).symm)
  have hProd : NamedEquivalent
      ((f.eval (Coherence.exact (realPoint r)) hQ).mul (polyEval f.den (Coherence.exact (realPoint r)))).name
      ((Coherence.exact (realPoint v)).mul (polyEval f.den (Coherence.exact (realPoint r)))).name :=
    (f.eval_mul_den _ hQ).trans (hNum.trans (hMulExact.symm.trans
      (coherentMul_respects _ _ _ _ (NamedEquivalent.refl _) hDen.symm)))
  exact equiv_of_mul_equiv_pos hQ hProd

/-- Helper: strict order `Coherence.exact (realPoint a) < Coherence.exact (realPoint b)` from `a < b`. -/
private def exactRealStrict {a b : Rational} (h : a < b) :
    Strict (Coherence.exact (realPoint a)) (Coherence.exact (realPoint b)) :=
  { firstState := (Coherence.exact (realPoint a)).name.state
    firstPersists := fun hv => hv
    secondState := (Coherence.exact (realPoint b)).name.state
    secondPersists := fun hv => hv
    gap := b - a
    positive := by
      have hSub := Purelib.Data.Rat.Fraction.Order.Arithmetic.sub_lt_sub_right_direct h a
      have e : a - a = 0 := by ring1
      rwa [e] at hSub
    lower := fun {x y} hx hy => by
      have hxEq : x = realPoint a := hx
      have hyEq : y = realPoint b := hy
      rw [hxEq, hyEq]
      exact le_refl (b - a) }

/-- Helper: operational realness of `Coherence.exact (realPoint r)`. -/
private def exactReal_real (r : Rational) :
    NamedEquivalent (Coherence.exact (realPoint r)).name (Coherence.exact (realPoint r)).conj.name := by
  have hConj : Gaussian.Basic.Canonical.conj (realPoint r) = realPoint r := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Rational) = 0; decide
  exact (hConj ▸ (CoherentNamed.conj_exact (realPoint r))).symm

/-- Certified 3-cycle input `0 → 1 → 2 → 0` for `exampleMap`, with denominator positivity
certified by `PositiveOn.ofConstantPlusSq 1`. -/
def exampleInput : RationalInput :=
  { map := exampleMap
    triple :=
      { first := ⟨Coherence.exact (realPoint 0), Sidecar.ofRational (RationalSidecar.exact (realPoint 0))⟩
        second := ⟨Coherence.exact (realPoint 1), Sidecar.ofRational (RationalSidecar.exact (realPoint 1))⟩
        third := ⟨Coherence.exact (realPoint 2), Sidecar.ofRational (RationalSidecar.exact (realPoint 2))⟩
        p0Real := exactReal_real 0
        lt01 := exactRealStrict (by decide : (0 : Rational) < 1)
        lt12 := exactRealStrict (by decide : (1 : Rational) < 2) }
    posOnHull := PositiveOn.ofConstantPlusSq 1 (by decide) _ _
    cycle := .inl
      ⟨evalRationalExact exampleMap 0 1 _ (by decide),
       evalRationalExact exampleMap 1 2 _ (by decide),
       evalRationalExact exampleMap 2 0 _ (by decide)⟩ }

end Purelib.Dynamics.Interval.RationalMap
end

