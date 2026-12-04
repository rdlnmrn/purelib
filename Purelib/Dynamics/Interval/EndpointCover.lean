module

public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
public import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.Polynomial.Dense.Rational.Ascending
public import Purelib.Polynomial.Dense.Rational.Map.Gaussian
public import Purelib.RootIsolation.Real.Bank
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Endpoint covers from an ordered three-cycle

The covers record endpoint comparisons on the original coherent polynomial
evaluations. They do not claim that the image of a whole interval is contained
in another interval.
-/

public section
namespace Purelib.Dynamics.Interval.EndpointCover

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

/-- A witnessed weak endpoint comparison, using a positive gap or operational equivalence. -/
abbrev Weak (first second : CoherentNamed) :=
  Strict first second ⊕ NamedEquivalent first.name second.name

/-- One of the two orientations in which endpoint images cover target endpoints. -/
abbrev Covers (polynomial : CoefficientPolynomial) (left right low high : CoherentNamed) :=
  (Weak (Horner.polynomialEval polynomial left) low × Weak high (Horner.polynomialEval polynomial right)) ⊕
    (Weak (Horner.polynomialEval polynomial right) low × Weak high (Horner.polynomialEval polynomial left))

/-- The actual retained result of replacing the second endpoint of a strict comparison. -/
abbrev SecondReplacement {first second target : CoherentNamed} (original : Strict first second)
    (equivalent : NamedEquivalent second.name target.name) :=
  (aligned : Strict.Alignment second target original.secondState original.gap original.positive equivalent) ×
    { result : Strict first target // result.firstState = original.firstState ∧
      result.secondState = aligned.targetRequest.reading.state ∧ result.gap = original.gap / 4 }

/-- The actual retained result of replacing the first endpoint of a strict comparison. -/
abbrev FirstReplacement {first second target : CoherentNamed} (original : Strict first second)
    (equivalent : NamedEquivalent first.name target.name) :=
  (aligned : Strict.Alignment first target original.firstState original.gap original.positive equivalent) ×
    { result : Strict target second // result.firstState = aligned.targetRequest.reading.state ∧
      result.secondState = original.secondState ∧ result.gap = original.gap / 4 }

set_option genInjectivity false in
/-- Cached transports for the ordered cycle `x → y → z → x`.

The strict comparisons keep the original channels and their positive gaps.
The replacement caches use the actual polynomial evaluations and the supplied
cycle equivalences, with equations recording the selected operations.
-/
structure Forward (polynomial : CoefficientPolynomial) (x y z : CoherentNamed)
    (xy : Strict x y) (yz : Strict y z)
    (imageY : NamedEquivalent (Horner.polynomialEval polynomial y).name z.name)
    (imageZ : NamedEquivalent (Horner.polynomialEval polynomial z).name x.name) where
  /-- Transport `y < z` to `y < P(y)`. -/
  upper : SecondReplacement yz imageY.symm
  /-- The retained upper transport is the actual replacement operation. -/
  upper_eq : upper = yz.replaceSecond imageY.symm
  /-- Transport `x < y` to `P(z) < y`. -/
  lower : FirstReplacement xy imageZ.symm
  /-- The retained lower transport is the actual replacement operation. -/
  lower_eq : lower = xy.replaceFirst imageZ.symm

constructive_injectivity Forward

namespace Forward

/-- Compute both endpoint transports for a forward ordered three-cycle. -/
def build (polynomial : CoefficientPolynomial) (x y z : CoherentNamed)
    (xy : Strict x y) (yz : Strict y z)
    (imageY : NamedEquivalent (Horner.polynomialEval polynomial y).name z.name)
    (imageZ : NamedEquivalent (Horner.polynomialEval polynomial z).name x.name) :
    Forward polynomial x y z xy yz imageY imageZ :=
  ⟨yz.replaceSecond imageY.symm, rfl, xy.replaceFirst imageZ.symm, rfl⟩

/-- In the forward cycle, `[x,y]` covers `[y,z]` at its endpoints. -/
def aToB {polynomial : CoefficientPolynomial} {x y z : CoherentNamed}
    {xy : Strict x y} {yz : Strict y z}
    {imageY : NamedEquivalent (Horner.polynomialEval polynomial y).name z.name}
    {imageZ : NamedEquivalent (Horner.polynomialEval polynomial z).name x.name}
    (_graph : Forward polynomial x y z xy yz imageY imageZ)
    (imageX : NamedEquivalent (Horner.polynomialEval polynomial x).name y.name) :
    Covers polynomial x y y z :=
  Sum.inl ⟨Sum.inr imageX, Sum.inr imageY.symm⟩

/-- In the forward cycle, `[y,z]` covers `[x,y]` at its endpoints. -/
def bToA {polynomial : CoefficientPolynomial} {x y z : CoherentNamed}
    {xy : Strict x y} {yz : Strict y z}
    {imageY : NamedEquivalent (Horner.polynomialEval polynomial y).name z.name}
    {imageZ : NamedEquivalent (Horner.polynomialEval polynomial z).name x.name}
    (graph : Forward polynomial x y z xy yz imageY imageZ) : Covers polynomial y z x y :=
  Sum.inr ⟨Sum.inr imageZ, Sum.inl graph.upper.2.val⟩

/-- In the forward cycle, `[y,z]` covers itself at its endpoints. -/
def bToB {polynomial : CoefficientPolynomial} {x y z : CoherentNamed}
    {xy : Strict x y} {yz : Strict y z}
    {imageY : NamedEquivalent (Horner.polynomialEval polynomial y).name z.name}
    {imageZ : NamedEquivalent (Horner.polynomialEval polynomial z).name x.name}
    (graph : Forward polynomial x y z xy yz imageY imageZ) : Covers polynomial y z y z :=
  Sum.inr ⟨Sum.inl graph.lower.2.val, Sum.inr imageY.symm⟩

end Forward

set_option genInjectivity false in
/-- Cached transports for the ordered cycle `x → z → y → x`. -/
structure Reverse (polynomial : CoefficientPolynomial) (x y z : CoherentNamed)
    (xy : Strict x y) (yz : Strict y z)
    (imageX : NamedEquivalent (Horner.polynomialEval polynomial x).name z.name)
    (imageY : NamedEquivalent (Horner.polynomialEval polynomial y).name x.name) where
  /-- Transport `y < z` to `y < P(x)`. -/
  upper : SecondReplacement yz imageX.symm
  /-- The retained upper transport is the actual replacement operation. -/
  upper_eq : upper = yz.replaceSecond imageX.symm
  /-- Transport `x < y` to `P(y) < y`. -/
  lower : FirstReplacement xy imageY.symm
  /-- The retained lower transport is the actual replacement operation. -/
  lower_eq : lower = xy.replaceFirst imageY.symm

constructive_injectivity Reverse

namespace Reverse

/-- Compute both endpoint transports for a reverse ordered three-cycle. -/
def build (polynomial : CoefficientPolynomial) (x y z : CoherentNamed)
    (xy : Strict x y) (yz : Strict y z)
    (imageX : NamedEquivalent (Horner.polynomialEval polynomial x).name z.name)
    (imageY : NamedEquivalent (Horner.polynomialEval polynomial y).name x.name) :
    Reverse polynomial x y z xy yz imageX imageY :=
  ⟨yz.replaceSecond imageX.symm, rfl, xy.replaceFirst imageY.symm, rfl⟩

/-- In the reverse cycle, `[y,z]` covers `[x,y]` at its endpoints. -/
def aToB {polynomial : CoefficientPolynomial} {x y z : CoherentNamed}
    {xy : Strict x y} {yz : Strict y z}
    {imageX : NamedEquivalent (Horner.polynomialEval polynomial x).name z.name}
    {imageY : NamedEquivalent (Horner.polynomialEval polynomial y).name x.name}
    (_graph : Reverse polynomial x y z xy yz imageX imageY)
    (imageZ : NamedEquivalent (Horner.polynomialEval polynomial z).name y.name) :
    Covers polynomial y z x y :=
  Sum.inl ⟨Sum.inr imageY, Sum.inr imageZ.symm⟩

/-- In the reverse cycle, `[x,y]` covers `[y,z]` at its endpoints. -/
def bToA {polynomial : CoefficientPolynomial} {x y z : CoherentNamed}
    {xy : Strict x y} {yz : Strict y z}
    {imageX : NamedEquivalent (Horner.polynomialEval polynomial x).name z.name}
    {imageY : NamedEquivalent (Horner.polynomialEval polynomial y).name x.name}
    (graph : Reverse polynomial x y z xy yz imageX imageY) : Covers polynomial x y y z :=
  Sum.inr ⟨Sum.inl graph.lower.2.val, Sum.inr imageX.symm⟩

/-- In the reverse cycle, `[x,y]` covers itself at its endpoints. -/
def bToB {polynomial : CoefficientPolynomial} {x y z : CoherentNamed}
    {xy : Strict x y} {yz : Strict y z}
    {imageX : NamedEquivalent (Horner.polynomialEval polynomial x).name z.name}
    {imageY : NamedEquivalent (Horner.polynomialEval polynomial y).name x.name}
    (graph : Reverse polynomial x y z xy yz imageX imageY) : Covers polynomial x y x y :=
  Sum.inr ⟨Sum.inr imageY, Sum.inl graph.upper.2.val⟩

end Reverse
end Purelib.Dynamics.Interval.EndpointCover

namespace Purelib.Dynamics.Interval.EndpointCover

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (WeakThenWeak)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {polynomial : CoefficientPolynomial} {left right low high innerLow innerHigh : CoherentNamed}

set_option genInjectivity false in
/-- The exact paid restriction of one original endpoint cover. -/
inductive Restriction (lowerInside : Weak low innerLow) (upperInside : Weak innerHigh high) :
    Covers polynomial left right low high → Type 1 where
  /-- A forward cover retains both original endpoint bounds and their compositions. -/
  | forward (lower : Weak (Horner.polynomialEval polynomial left) low)
      (upper : Weak high (Horner.polynomialEval polynomial right))
      (lowerPaid : WeakThenWeak lower lowerInside) (lower_eq : lowerPaid = WeakThenWeak.build lower lowerInside)
      (upperPaid : WeakThenWeak upperInside upper) (upper_eq : upperPaid = WeakThenWeak.build upperInside upper) :
      Restriction lowerInside upperInside (.inl ⟨lower, upper⟩)
  /-- A reverse cover retains both original endpoint bounds and their compositions. -/
  | reverse (lower : Weak (Horner.polynomialEval polynomial right) low)
      (upper : Weak high (Horner.polynomialEval polynomial left))
      (lowerPaid : WeakThenWeak lower lowerInside) (lower_eq : lowerPaid = WeakThenWeak.build lower lowerInside)
      (upperPaid : WeakThenWeak upperInside upper) (upper_eq : upperPaid = WeakThenWeak.build upperInside upper) :
      Restriction lowerInside upperInside (.inr ⟨lower, upper⟩)

constructive_injectivity Restriction

/-- Restrict the same supplied cover using the supplied original inner bounds. -/
def restrict (lowerInside : Weak low innerLow) (upperInside : Weak innerHigh high) :
    (cover : Covers polynomial left right low high) → Restriction lowerInside upperInside cover
  | .inl ⟨lower, upper⟩ =>
    .forward lower upper (WeakThenWeak.build lower lowerInside) rfl (WeakThenWeak.build upperInside upper) rfl
  | .inr ⟨lower, upper⟩ =>
    .reverse lower upper (WeakThenWeak.build lower lowerInside) rfl (WeakThenWeak.build upperInside upper) rfl

/-- Read the inner-target cover from the same retained compositions. -/
def Restriction.cover {lowerInside : Weak low innerLow} {upperInside : Weak innerHigh high}
    {original : Covers polynomial left right low high} (retained : Restriction lowerInside upperInside original) :
    Covers polynomial left right innerLow innerHigh :=
  match retained with
  | .forward _ _ lowerPaid _ upperPaid _ => .inl ⟨lowerPaid.bound, upperPaid.bound⟩
  | .reverse _ _ lowerPaid _ upperPaid _ => .inr ⟨lowerPaid.bound, upperPaid.bound⟩

end Purelib.Dynamics.Interval.EndpointCover

namespace Purelib.Dynamics.Interval.EndpointCover

open Purelib.Data
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.RootIsolation.Real (fastIntervalOfOrigin dyadicOuter)

/-- The actual coherent Horner evaluation of an ascending rational polynomial. -/
abbrev output (polynomial : Ascending.Rational.Basic.CoefficientPolynomial) (input : CoherentNamed) :
    CoherentNamed :=
  Horner.polynomialEval (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) input

/-- Coherent Horner congruence for an ascending rational polynomial. -/
def endpointHorner {polynomial : Ascending.Rational.Basic.CoefficientPolynomial}
    (input endpoint : CoherentNamed) (same : NamedEquivalent input.name endpoint.name) :
    NamedEquivalent (output polynomial input).name (output polynomial endpoint).name :=
  Horner.horner_respects input endpoint (Coherence.exact 0) (Coherence.exact 0) same
    (NamedEquivalent.refl (Coherence.exact 0).name)
    (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)).coeffs

set_option genInjectivity false in
/-- Two original owned endpoints strictly ordered inside an original outer interval. -/
structure IntervalWithin (outerLeft outerRight : CoherentNamed) where
  /-- The original first selected channel. -/
  left : CoherentNamed
  /-- The original second selected channel. -/
  right : CoherentNamed
  /-- The original algebraic owner of the first selected channel. -/
  leftOwner : Sidecar left
  /-- The original algebraic owner of the second selected channel. -/
  rightOwner : Sidecar right
  /-- The first selected channel is operationally real. -/
  leftReal : NamedEquivalent left.name left.conj.name
  /-- The second selected channel is operationally real. -/
  rightReal : NamedEquivalent right.name right.conj.name
  /-- The original first channel strictly precedes the second. -/
  order : RealOrder.Strict left right
  /-- The original first channel is weakly inside the outer lower endpoint. -/
  lowerInside : Weak outerLeft left
  /-- The original second channel is weakly inside the outer upper endpoint. -/
  upperInside : Weak right outerRight

constructive_injectivity IntervalWithin

namespace IntervalWithin

/-- Read either endpoint of an `IntervalWithin` (`false` = left, `true` = right). -/
@[expose] def endpoint {outerLeft outerRight : CoherentNamed}
    (interval : IntervalWithin outerLeft outerRight) : Bool → CoherentNamed
  | false => interval.left
  | true => interval.right

set_option genInjectivity false in
/-- An actual real algebraic owner weakly between the retained original endpoints. -/
structure Point {outerLeft outerRight : CoherentNamed} (interval : IntervalWithin outerLeft outerRight) where
  /-- The original input channel. -/
  channel : CoherentNamed
  /-- The original input's algebraic sidecar. -/
  owner : Sidecar channel
  /-- The same original input is operationally real. -/
  real : NamedEquivalent channel.name channel.conj.name
  /-- The retained left endpoint weakly precedes the original input. -/
  lower : Weak interval.left channel
  /-- The original input weakly precedes the retained right endpoint. -/
  upper : Weak channel interval.right

constructive_injectivity Point

set_option genInjectivity false in
/-- A point's original weak bounds composed with the interval's outer bounds. -/
structure Outer {outerLeft outerRight : CoherentNamed} {interval : IntervalWithin outerLeft outerRight}
    (point : Point interval) where
  /-- The retained composition from the original outer lower endpoint. -/
  lower : RealOrder.WeakThenWeak interval.lowerInside point.lower
  /-- The lower composition consumes the two original bounds. -/
  lower_eq : lower = RealOrder.WeakThenWeak.build interval.lowerInside point.lower
  /-- The retained composition to the original outer upper endpoint. -/
  upper : RealOrder.WeakThenWeak point.upper interval.upperInside
  /-- The upper composition consumes the two original bounds. -/
  upper_eq : upper = RealOrder.WeakThenWeak.build point.upper interval.upperInside

constructive_injectivity Outer

/-- Compose the same point's interval bounds with its original outer bounds once. -/
def Point.outer {outerLeft outerRight : CoherentNamed} {interval : IntervalWithin outerLeft outerRight}
    (point : Point interval) : Outer point :=
  ⟨RealOrder.WeakThenWeak.build interval.lowerInside point.lower, rfl,
    RealOrder.WeakThenWeak.build point.upper interval.upperInside, rfl⟩

/-- Read the composed weak lower outer bound. -/
def Outer.lowerBound {outerLeft outerRight : CoherentNamed} {interval : IntervalWithin outerLeft outerRight}
    {point : Point interval} (outer : Outer point) : Weak outerLeft point.channel :=
  outer.lower.bound

/-- Read the composed weak upper outer bound. -/
def Outer.upperBound {outerLeft outerRight : CoherentNamed} {interval : IntervalWithin outerLeft outerRight}
    {point : Point interval} (outer : Outer point) : Weak point.channel outerRight :=
  outer.upper.bound

end IntervalWithin

set_option genInjectivity false in
/-- An original interval with its actual endpoint owners, realness and strict order. -/
structure OwnedInterval where
  /-- The original lower endpoint. -/
  left : CoherentNamed
  /-- The original upper endpoint. -/
  right : CoherentNamed
  /-- The original lower algebraic owner. -/
  leftOwner : Sidecar left
  /-- The original upper algebraic owner. -/
  rightOwner : Sidecar right
  /-- The original lower endpoint is real. -/
  leftReal : NamedEquivalent left.name left.conj.name
  /-- The original upper endpoint is real. -/
  rightReal : NamedEquivalent right.name right.conj.name
  /-- The original endpoints are strictly ordered. -/
  order : RealOrder.Strict left right

constructive_injectivity OwnedInterval

/-- Read the entire original interval as an interval inside itself. -/
@[expose] def OwnedInterval.full (interval : OwnedInterval) : IntervalWithin interval.left interval.right :=
  ⟨interval.left, interval.right, interval.leftOwner, interval.rightOwner, interval.leftReal, interval.rightReal,
    interval.order, .inr (NamedEquivalent.refl interval.left.name), .inr (NamedEquivalent.refl interval.right.name)⟩

/-- The whole-interval view retains the original left endpoint. -/
theorem OwnedInterval.full_left (interval : OwnedInterval) : interval.full.left = interval.left := rfl

/-- The whole-interval view retains the original right endpoint. -/
theorem OwnedInterval.full_right (interval : OwnedInterval) : interval.full.right = interval.right := rfl

/-- Operational realness of an exact rational point. -/
private def exactRealPoint (q : Rational) :
    NamedEquivalent (Coherence.exact (realPoint q)).name
      (Coherence.exact (realPoint q)).conj.name := by
  have hConj : Gaussian.Basic.Canonical.conj (realPoint q) = realPoint q := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Rational) = 0; decide
  exact (hConj ▸ (CoherentNamed.conj_exact (realPoint q))).symm

/-- Nonnegativity of a sum of two nonnegative rationals. -/
private theorem add_nonneg_rat {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add_direct ha hb
  have e : (0 : Rational) + 0 = 0 := by decide
  rwa [e] at h

/-- Every rational satisfies `|x| ≤ x^2 + 1`. -/
private theorem abs_le_sq_add_one_ec (x : Rational) : -(x ^ 2 + 1) ≤ x ∧ x ≤ x ^ 2 + 1 := by
  have half4 : (0 : Rational) ≤ (4 : Rational)⁻¹ := by decide
  constructor
  · have hPos : (0 : Rational) ≤ (2 * x + 1) ^ 2 + 3 :=
      add_nonneg_rat (sq_nonneg_direct (2 * x + 1)) (by decide)
    have hMul := mul_le_mul_of_nonneg_left_direct hPos half4
    have eL : (4 : Rational)⁻¹ * 0 = 0 := by decide
    have eR : (4 : Rational)⁻¹ * ((2 * x + 1) ^ 2 + 3) = x ^ 2 + 1 + x := by
      have h4 : (4 : Rational)⁻¹ * 4 = 1 := by decide
      calc (4 : Rational)⁻¹ * ((2 * x + 1) ^ 2 + 3)
          = ((4 : Rational)⁻¹ * 4) * (x ^ 2 + 1 + x) := by ring1
        _ = 1 * (x ^ 2 + 1 + x) := by rw [h4]
        _ = x ^ 2 + 1 + x := by ring1
    rw [eL, eR] at hMul
    have hSub := sub_le_sub_right_direct hMul (x ^ 2 + 1)
    have e1 : 0 - (x ^ 2 + 1) = -(x ^ 2 + 1) := by ring1
    have e2 : x ^ 2 + 1 + x - (x ^ 2 + 1) = x := by ring1
    rwa [e1, e2] at hSub
  · have hPos : (0 : Rational) ≤ (2 * x - 1) ^ 2 + 3 :=
      add_nonneg_rat (sq_nonneg_direct (2 * x - 1)) (by decide)
    have hMul := mul_le_mul_of_nonneg_left_direct hPos half4
    have eL : (4 : Rational)⁻¹ * 0 = 0 := by decide
    have eR : (4 : Rational)⁻¹ * ((2 * x - 1) ^ 2 + 3) = x ^ 2 + 1 - x := by
      have h4 : (4 : Rational)⁻¹ * 4 = 1 := by decide
      calc (4 : Rational)⁻¹ * ((2 * x - 1) ^ 2 + 3)
          = ((4 : Rational)⁻¹ * 4) * (x ^ 2 + 1 - x) := by ring1
        _ = 1 * (x ^ 2 + 1 - x) := by rw [h4]
        _ = x ^ 2 + 1 - x := by ring1
    rw [eL, eR] at hMul
    exact le_of_sub_nonneg_direct hMul

/-- Compute a rational interval `span` strictly enclosing `[u, v]` (`span.lower < u` and `v < span.upper`).

First tries a tight dyadic enclosure from `fastIntervalOfOrigin` verified via `Sidecar.compareOrder`
so 1D real root isolation works on a small span; falls back to `[-R, R]` derived from
`RealProjection.source` center bounds if the fast heuristic misses. -/
def enclosingSpan {u v : CoherentNamed} (uOwner : Sidecar u) (vOwner : Sidecar v)
    (uReal : NamedEquivalent u.name u.conj.name) (vReal : NamedEquivalent v.name v.conj.name) :
    Σ (span : Bounds),
      RealOrder.Strict (Coherence.exact (realPoint span.lower)) u ×
      RealOrder.Strict v (Coherence.exact (realPoint span.upper)) := by
  let fast? : Option (Σ (span : Bounds),
      RealOrder.Strict (Coherence.exact (realPoint span.lower)) u ×
      RealOrder.Strict v (Coherence.exact (realPoint span.upper))) :=
    match fastIntervalOfOrigin 8 uOwner.origin, fastIntervalOfOrigin 8 vOwner.origin with
    | some bL, some bR =>
      match dyadicOuter bL.lower bR.upper 8 with
      | some span =>
        let loOwner := Sidecar.ofRational (RationalSidecar.exact (realPoint span.lower))
        let hiOwner := Sidecar.ofRational (RationalSidecar.exact (realPoint span.upper))
        match (Sidecar.compareOrder loOwner uOwner (exactRealPoint span.lower) uReal).order,
              (Sidecar.compareOrder vOwner hiOwner vReal (exactRealPoint span.upper)).order with
        | .inr (.inl ltLo), .inr (.inl ltHi) => some ⟨span, ltLo, ltHi⟩
        | _, _ => none
      | none => none
    | _, _ => none
  match fast? with
  | some found => exact found
  | none =>
    let srcU := RealProjection.source u
    let srcV := RealProjection.source v
    let uProj := CoherentNamed.ofApproximation srcU.toApproximation
    let vProj := CoherentNamed.ofApproximation srcV.toApproximation
    let uEq : NamedEquivalent u.name uProj.name := RealProjection.equivalent u uReal
    let vEq : NamedEquivalent v.name vProj.name := RealProjection.equivalent v vReal
    let R := srcU.centerBound + srcV.centerBound + 3
    have RPos : 0 < R :=
      add_pos_of_nonneg_of_pos_direct (add_nonneg_rat srcU.centerBound_nonneg srcV.centerBound_nonneg) (by decide)
    have hNegLe : -R ≤ R := by
      have h := neg_lt_neg_direct RPos
      have e0 : -(0 : Rational) = 0 := by decide
      rw [e0] at h
      exact h.le.trans RPos.le
    let span : Bounds := ⟨-R, R, hNegLe⟩
    let loProj : RealOrder.Strict (Coherence.exact (realPoint (-R))) uProj :=
      { firstState := ()
        firstPersists := fun h => h
        secondState := uProj.name.state
        secondPersists := fun h => h
        gap := 1
        positive := by decide
        lower := fun {x y} hx hy => by
          have hxEq : x = realPoint (-R) := hx
          obtain ⟨k, _, hyEq⟩ := hy
          have hSq : ((srcU.sample k).re) ^ 2 ≤ srcU.centerBound := by
            have h1 : ((srcU.sample k).re) ^ 2 ≤ Data.Gaussian.Norm.Basic.normSq (srcU.sample k) := by
              change ((srcU.sample k).re) ^ 2 ≤ ((srcU.sample k).re) ^ 2 + ((srcU.sample k).im) ^ 2
              have h := add_le_add_right_direct (sq_nonneg_direct (srcU.sample k).im) (((srcU.sample k).re) ^ 2)
              have e1 : 0 + ((srcU.sample k).re) ^ 2 = ((srcU.sample k).re) ^ 2 := by ring1
              have e2 : ((srcU.sample k).im) ^ 2 + ((srcU.sample k).re) ^ 2 =
                  ((srcU.sample k).re) ^ 2 + ((srcU.sample k).im) ^ 2 := by ring1
              rwa [e1, e2] at h
            exact h1.trans (srcU.sample_bounded k)
          have hLo := (neg_le_neg_direct (add_le_add_right_direct hSq 1)).trans
            (abs_le_sq_add_one_ec (srcU.sample k).re).1
          rw [hxEq, hyEq]
          change (1 : Rational) ≤ (srcU.sample k).re - (-R)
          have hAdd := add_le_add_right_direct hLo R
          have hRem : -(srcU.centerBound + 1) + R = srcV.centerBound + 2 := by dsimp only [R]; ring1
          have hGe1 : (1 : Rational) ≤ srcV.centerBound + 2 := by
            have h := add_le_add_right_direct srcV.centerBound_nonneg 2
            have e : (0 : Rational) + 2 = 2 := by decide
            exact (by decide : (1 : Rational) ≤ 2).trans (e ▸ h)
          have eR : (srcU.sample k).re + R = (srcU.sample k).re - (-R) := by ring1
          exact hGe1.trans (hRem ▸ (eR ▸ hAdd)) }
    let hiProj : RealOrder.Strict vProj (Coherence.exact (realPoint R)) :=
      { firstState := vProj.name.state
        firstPersists := fun h => h
        secondState := ()
        secondPersists := fun h => h
        gap := 1
        positive := by decide
        lower := fun {x y} hx hy => by
          obtain ⟨k, _, hxEq⟩ := hx
          have hyEq : y = realPoint R := hy
          have hSq : ((srcV.sample k).re) ^ 2 ≤ srcV.centerBound := by
            have h1 : ((srcV.sample k).re) ^ 2 ≤ Data.Gaussian.Norm.Basic.normSq (srcV.sample k) := by
              change ((srcV.sample k).re) ^ 2 ≤ ((srcV.sample k).re) ^ 2 + ((srcV.sample k).im) ^ 2
              have h := add_le_add_right_direct (sq_nonneg_direct (srcV.sample k).im) (((srcV.sample k).re) ^ 2)
              have e1 : 0 + ((srcV.sample k).re) ^ 2 = ((srcV.sample k).re) ^ 2 := by ring1
              have e2 : ((srcV.sample k).im) ^ 2 + ((srcV.sample k).re) ^ 2 =
                  ((srcV.sample k).re) ^ 2 + ((srcV.sample k).im) ^ 2 := by ring1
              rwa [e1, e2] at h
            exact h1.trans (srcV.sample_bounded k)
          have hHi := (abs_le_sq_add_one_ec (srcV.sample k).re).2.trans (add_le_add_right_direct hSq 1)
          rw [hxEq, hyEq]
          change (1 : Rational) ≤ R - (srcV.sample k).re
          have hSub := sub_le_sub_left_direct hHi R
          have hRem : R - (srcV.centerBound + 1) = srcU.centerBound + 2 := by dsimp only [R]; ring1
          have hGe1 : (1 : Rational) ≤ srcU.centerBound + 2 := by
            have h := add_le_add_right_direct srcU.centerBound_nonneg 2
            have e : (0 : Rational) + 2 = 2 := by decide
            exact (by decide : (1 : Rational) ≤ 2).trans (e ▸ h)
          exact hGe1.trans (hRem ▸ hSub) }
    exact ⟨span, (loProj.replaceSecond uEq.symm).2.val, (hiProj.replaceFirst vEq.symm).2.val⟩

end Purelib.Dynamics.Interval.EndpointCover

end
