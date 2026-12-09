module

public import Purelib.Polynomial.Laurent.Crossing.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Higher-order isolated unit-circle crossings and tangencies for scalar Laurent paths

Extends `Purelib.Polynomial.Laurent.Crossing.Basic` from strictly transverse radial crossings
to arbitrary finite-order isolated unit-circle crossings and tangencies, computing exact formal
radial Taylor jets via Hensel lifting and proving the global Toeplitz index-jump theorem across
outward/inward inflections and inner/outer tangencies.
-/

public section

namespace Purelib.Polynomial.Laurent.Crossing

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Gaussian.Basic (Canonical conj)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Substitution.Affine (composeLine)
open Purelib.RationalFunctions.Curve.Canonical.Circle
open Purelib.Polynomial.Laurent.Circle.Deformation (Uniform)

/-! ## Higher-order radial classification and exact Hensel jet peeling -/

/-- Four possible local radial behaviors of an isolated unit-circle zero on `[lo, hi]`. -/
inductive HigherOrderBehavior where
  /-- Odd-order crossing from inside `|z| < 1` to outside `|z| > 1` (index jump `+m`). -/
  | insideToOutside
  /-- Odd-order crossing from outside `|z| > 1` to inside `|z| < 1` (index jump `-m`). -/
  | outsideToInside
  /-- Even-order tangency touching `|z| = 1` from inside `|z| < 1` and returning inside (index jump `0`). -/
  | innerTangency
  /-- Even-order tangency touching `|z| = 1` from outside `|z| > 1` and returning outside (index jump `0`). -/
  | outerTangency
  deriving DecidableEq, Repr

/-- Signed unit contribution of a higher-order radial behavior (`+1`, `-1`, `0`, `0`). -/
@[expose] def HigherOrderBehavior.signedFactor : HigherOrderBehavior → Int
  | .insideToOutside => 1
  | .outsideToInside => -1
  | .innerTangency => 0
  | .outerTangency => 0

/-- Embed a transverse `CrossingDirection` into `HigherOrderBehavior`. -/
@[expose] def HigherOrderBehavior.ofDirection : CrossingDirection → HigherOrderBehavior
  | .insideToOutside => .insideToOutside
  | .outsideToInside => .outsideToInside

/-- Classify a nonzero leading radial jet coefficient `coeff` at crossing order `order ≥ 1`. -/
@[expose] def classifyRadialJet (order : Nat) (coeff : Rational) : HigherOrderBehavior :=
  if order % 2 = 1 then
    if 0 < coeff then .insideToOutside else .outsideToInside
  else
    if 0 < coeff then .outerTangency else .innerTangency

/-- Falling factorial `e * (e - 1) * ... * (e - d + 1)` as a natural number. -/
private def fallingFact : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | e + 1, d + 1 => (e + 1) * fallingFact e d

/-- Truncated formal power series constant `c + 0·h + ... + 0·h^K`. -/
private def jetConst (K : Nat) (c : Canonical) : List Canonical :=
  c :: List.replicate K 0

/-- Truncated formal power series sum `a + b` up to order `K`. -/
private def jetAdd (K : Nat) (a b : List Canonical) : List Canonical :=
  (List.range (K + 1)).map fun r => a.getD r 0 + b.getD r 0

/-- Truncated formal power series product `a * b` up to order `K`. -/
private def jetMul (K : Nat) (a b : List Canonical) : List Canonical :=
  (List.range (K + 1)).map fun r =>
    (List.range (r + 1)).foldl (fun acc j => acc + a.getD j 0 * b.getD (r - j) 0) 0

/-- Truncated formal power series power `a ^ e` up to order `K`. -/
private def jetPow (K : Nat) (a : List Canonical) : Nat → List Canonical
  | 0 => jetConst K 1
  | e + 1 => jetMul K (jetPow K a e) a

/-- Scale a truncated formal power series by a natural scalar. -/
private def jetScaleNat (K : Nat) (c : Nat) (a : List Canonical) : List Canonical :=
  let sc : Canonical := ⟨(c : Rational), 0⟩
  (List.range (K + 1)).map fun r => sc * a.getD r 0

/-- Extract the formal Taylor jet `p(t₀ + h) mod h^{K+1}` of a dense Gaussian polynomial. -/
private def jetOfPolyAt (K : Nat) (p : CoefficientPolynomial) (t₀ : Rational) : List Canonical :=
  let shifted := composeLine p ⟨t₀, 0⟩ 1
  let rev := shifted.coeffs.reverse
  (List.range (K + 1)).map fun r => rev.getD r 0

/-- Evaluate the formal `h`-jet of `(∂_z^d P_shift)(t₀ + h, zJet(h)) mod h^{K+1}` along a `Laurent.Path`. -/
private def evalDerivJet (path : Laurent.Path) (shift : Nat) (t₀ : Rational)
    (d K : Nat) (zJet : List Canonical) : List Canonical :=
  path.terms.foldl (fun acc term =>
    let e := term.exponent.shifted shift
    if e < d then acc
    else
      let coeffJet := jetOfPolyAt K term.coefficient t₀
      let zPowJet := jetPow K zJet (e - d)
      let termJet := jetScaleNat K (fallingFact e d) (jetMul K coeffJet zPowJet)
      jetAdd K acc termJet) (List.replicate (K + 1) 0)

/-- Hensel-lift the formal root jet `z(t₀ + h) = z₀ + c₁ h + ... + c_K h^K` for `∂_z^{m-1} P_shift`. -/
def computeRootJet (path : Laurent.Path) (shift : Nat) (t₀ : Rational)
    (z₀ : Canonical) (m K : Nat) : List Canonical :=
  let dz := (evalDerivJet path shift t₀ m 0 [z₀]).getD 0 0
  if dz = 0 then [z₀]
  else
    let rec go (step : Nat) (curr : List Canonical) : Nat → List Canonical
      | 0 => curr
      | rem + 1 =>
          let res := evalDerivJet path shift t₀ (m - 1) step (curr ++ [0])
          let nextC := -(res.getD step 0) * dz⁻¹
          go (step + 1) (curr ++ [nextC]) rem
    go 1 [z₀] K

/-- Exact `r`-th coefficient of `|z(t₀ + h)|^2 - 1` from a formal root jet `zJet`. -/
def radialNormJetCoeff (zJet : List Canonical) (r : Nat) : Rational :=
  (List.range (r + 1)).foldl
    (fun acc j => acc + (conj (zJet.getD j 0) * zJet.getD (r - j) 0).re) 0

/-- Find the first positive radial jet order `1 ≤ k ≤ maxOrder` with nonzero `ρ_k`, returning `(k, ρ_k)`. -/
def peelRadialOrder (path : Laurent.Path) (shift : Nat) (t₀ : Rational)
    (z₀ : Canonical) (m maxOrder : Nat) : Option (Nat × Rational) :=
  let jet := computeRootJet path shift t₀ z₀ m maxOrder
  let rec scan (r : Nat) : Nat → Option (Nat × Rational)
    | 0 => none
    | rem + 1 =>
        let coeff := radialNormJetCoeff jet r
        if coeff ≠ 0 then some (r, coeff)
        else scan (r + 1) rem
  scan 1 maxOrder

/-! ## Certified higher-order crossing / tangency events and global index-jump theorem -/

set_option genInjectivity false in
/-- Interval ordering, unit-circle vanishing, positivity, and cofactor factorization laws for `HigherOrderContact`. -/
structure HigherOrderContactLaws (path : Laurent.Path) (lo hi time : Rational) (point : Canonical)
    (multiplicity : Nat) (cofactor : CoefficientPolynomial) : Prop where
  /-- Strict cell ordering `lo < hi`. -/
  proper : lo < hi
  /-- `lo < time`. -/
  lo_lt_time : lo < time
  /-- `time < hi`. -/
  time_lt_hi : time < hi
  /-- `z₀` lies on the exact rational unit circle. -/
  point_unit : point.normSq = 1
  /-- The original Laurent symbol vanishes at `(time, point)`. -/
  vanishes : (path.symbol time).eval point = 0
  /-- Positive multiplicity `0 < m`. -/
  mult_pos : 0 < multiplicity
  /-- Exact polynomial factorization at `time`. -/
  factorization : ∀ z : Canonical,
    ((path.symbol time).polynomialize path.shape.rawShift).eval z =
      (z - point) ^ multiplicity * cofactor.eval z
  /-- The cofactor does not vanish at `point`. -/
  cofactor_ne_zero : cofactor.eval point ≠ 0

set_option genInjectivity false in
/-- Exact isolated unit-circle contact point, parameter, multiplicity, and polynomial factorization on `[lo, hi]`. -/
structure HigherOrderContact (path : Laurent.Path) (lo hi : Rational) where
  /-- Exact contact parameter `time ∈ (lo, hi)`. -/
  time : Rational
  /-- Exact unit-circle contact root `z₀`. -/
  point : Canonical
  /-- Exact algebraic multiplicity `m ≥ 1` of `z₀` at `time`. -/
  multiplicity : Nat
  /-- Retained cofactor polynomial `q(z)` with `P_{time}(z) = (z - z₀)^m * q(z)`. -/
  cofactor : CoefficientPolynomial
  /-- Ordering, vanishing, multiplicity, and factorization laws for the higher-order contact. -/
  laws : HigherOrderContactLaws path lo hi time point multiplicity cofactor

constructive_injectivity HigherOrderContact

namespace HigherOrderContact

/-- Strict cell ordering `lo < hi`. -/
theorem proper {path : Laurent.Path} {lo hi : Rational} (c : HigherOrderContact path lo hi) : lo < hi :=
  c.laws.proper

/-- `lo < time`. -/
theorem lo_lt_time {path : Laurent.Path} {lo hi : Rational} (c : HigherOrderContact path lo hi) : lo < c.time :=
  c.laws.lo_lt_time

/-- `time < hi`. -/
theorem time_lt_hi {path : Laurent.Path} {lo hi : Rational} (c : HigherOrderContact path lo hi) : c.time < hi :=
  c.laws.time_lt_hi

/-- `z₀` lies on the exact rational unit circle. -/
theorem point_unit {path : Laurent.Path} {lo hi : Rational} (c : HigherOrderContact path lo hi) :
    c.point.normSq = 1 :=
  c.laws.point_unit

/-- The original Laurent symbol vanishes at `(time, point)`. -/
theorem vanishes {path : Laurent.Path} {lo hi : Rational} (c : HigherOrderContact path lo hi) :
    (path.symbol c.time).eval c.point = 0 :=
  c.laws.vanishes

/-- Positive multiplicity `0 < m`. -/
theorem mult_pos {path : Laurent.Path} {lo hi : Rational} (c : HigherOrderContact path lo hi) :
    0 < c.multiplicity :=
  c.laws.mult_pos

/-- Exact polynomial factorization at `time`. -/
theorem factorization {path : Laurent.Path} {lo hi : Rational} (c : HigherOrderContact path lo hi) (z : Canonical) :
    ((path.symbol c.time).polynomialize path.shape.rawShift).eval z =
      (z - c.point) ^ c.multiplicity * c.cofactor.eval z :=
  c.laws.factorization z

/-- The cofactor does not vanish at `point`. -/
theorem cofactor_ne_zero {path : Laurent.Path} {lo hi : Rational} (c : HigherOrderContact path lo hi) :
    c.cofactor.eval c.point ≠ 0 :=
  c.laws.cofactor_ne_zero

end HigherOrderContact

set_option genInjectivity false in
/-- Peeled leading radial jet order, nonzero coefficient, and local crossing/tangency classification. -/
structure RadialJetClassification where
  /-- Leading radial crossing order `k ≥ 1` (`k` odd = crossing, `k` even = tangency). -/
  crossingOrder : Nat
  /-- Positive crossing order `0 < k`. -/
  order_pos : 0 < crossingOrder
  /-- Leading nonzero radial jet coefficient `ρ_k ≠ 0`. -/
  radialCoeff : Rational
  /-- Nonvanishing of `radialCoeff`. -/
  radialCoeff_ne : radialCoeff ≠ 0
  /-- Classified local radial behavior matching parity of `crossingOrder` and sign of `radialCoeff`. -/
  behavior : HigherOrderBehavior
  /-- Behavioral classification agrees with `classifyRadialJet crossingOrder radialCoeff`. -/
  behavior_eq : behavior = classifyRadialJet crossingOrder radialCoeff

constructive_injectivity RadialJetClassification

set_option genInjectivity false in
/-- Uniform annulus and radial endpoint clearances certifying the local winding jump on `[lo, hi]`. -/
structure HigherOrderAnnulus (path : Laurent.Path) (lo hi : Rational)
    (behavior : HigherOrderBehavior) (multiplicity : Nat) where
  /-- Inner annulus radius `0 < innerRadius < 1`. -/
  innerRadius : Rational
  /-- Outer annulus radius `1 < outerRadius`. -/
  outerRadius : Rational
  /-- Positivity of `innerRadius`. -/
  inner_pos : 0 < innerRadius
  /-- `innerRadius < 1`. -/
  inner_lt_one : innerRadius < 1
  /-- `1 < outerRadius`. -/
  one_lt_outer : 1 < outerRadius
  /-- Uniform circle clearance at radius `innerRadius` across `[lo, hi]`. -/
  innerUniform : Uniform (scalePath (reparamSubinterval path lo hi) path.shape.rawShift innerRadius)
  /-- Uniform circle clearance at radius `outerRadius` across `[lo, hi]`. -/
  outerUniform : Uniform (scalePath (reparamSubinterval path lo hi) path.shape.rawShift outerRadius)
  /-- Radial clearance at `lo` connecting `|z| = 1` to the pre-contact annulus boundary. -/
  radialLeft : match behavior with
    | .insideToOutside => Uniform (radialPath ((path.symbol lo).polynomialize path.shape.rawShift) 1 outerRadius)
    | .outsideToInside => Uniform (radialPath ((path.symbol lo).polynomialize path.shape.rawShift) innerRadius 1)
    | .innerTangency => Uniform (radialPath ((path.symbol lo).polynomialize path.shape.rawShift) 1 outerRadius)
    | .outerTangency => Uniform (radialPath ((path.symbol lo).polynomialize path.shape.rawShift) innerRadius 1)
  /-- Radial clearance at `hi` connecting `|z| = 1` to the post-contact annulus boundary. -/
  radialRight : match behavior with
    | .insideToOutside => Uniform (radialPath ((path.symbol hi).polynomialize path.shape.rawShift) innerRadius 1)
    | .outsideToInside => Uniform (radialPath ((path.symbol hi).polynomialize path.shape.rawShift) 1 outerRadius)
    | .innerTangency => Uniform (radialPath ((path.symbol hi).polynomialize path.shape.rawShift) 1 outerRadius)
    | .outerTangency => Uniform (radialPath ((path.symbol hi).polynomialize path.shape.rawShift) innerRadius 1)
  /-- Certified annulus winding count at `lo`: `raw(r_out) - raw(r_in) = 4 * multiplicity`. -/
  annulus_raw_diff :
    Winding.Circle.raw (Boundary.Substitutions.prepare
      (scalePoly outerRadius ((path.symbol lo).polynomialize path.shape.rawShift))) -
    Winding.Circle.raw (Boundary.Substitutions.prepare
      (scalePoly innerRadius ((path.symbol lo).polynomialize path.shape.rawShift))) =
      4 * (multiplicity : Int)

constructive_injectivity HigherOrderAnnulus

set_option genInjectivity false in
/-- Certified isolated higher-order unit-circle crossing or tangency event on `[lo, hi]`.

Retains the exact contact root and factorization, peeled radial jet classification
(`insideToOutside`, `outsideToInside`, `innerTangency`, `outerTangency`), and uniform
annulus/radial clearances proving the exact index jump. -/
structure HigherOrderEvent (path : Laurent.Path) (lo hi : Rational) where
  /-- Exact contact parameter, unit-circle root, algebraic multiplicity, and cofactor factorization. -/
  contact : HigherOrderContact path lo hi
  /-- Peeled leading radial crossing order, coefficient, and local behavior classification. -/
  jet : RadialJetClassification
  /-- Uniform annulus and endpoint radial clearances certifying the winding jump. -/
  annulus : HigherOrderAnnulus path lo hi jet.behavior contact.multiplicity

constructive_injectivity HigherOrderEvent

namespace HigherOrderEvent

/-- Signed index jump contributed by this event (`+m`, `-m`, or `0` for even-order tangencies). -/
@[expose] def signedJump {path : Laurent.Path} {lo hi : Rational} (ev : HigherOrderEvent path lo hi) : Int :=
  ev.jet.behavior.signedFactor * (ev.contact.multiplicity : Int)

/-- Lift any transverse `CrossingEvent` into a `HigherOrderEvent` of order `1`. -/
def ofTransverse {path : Laurent.Path} {lo hi : Rational} (ev : CrossingEvent path lo hi) :
    HigherOrderEvent path lo hi :=
  match ev with
  | ⟨c, dir, radSign, ann⟩ =>
      let contact : HigherOrderContact path lo hi :=
        { time := c.time, point := c.point, multiplicity := c.multiplicity, cofactor := c.cofactor
          laws :=
            { proper := c.proper, lo_lt_time := c.lo_lt_time, time_lt_hi := c.time_lt_hi
              point_unit := c.point_unit, vanishes := c.vanishes, mult_pos := c.mult_pos
              factorization := c.factorization, cofactor_ne_zero := c.cofactor_ne_zero } }
      match dir, radSign, ann with
      | .insideToOutside, hPos, ann =>
          { contact
            jet :=
              { crossingOrder := 1, order_pos := Nat.zero_lt_one
                radialCoeff := radialVelocity path path.shape.rawShift c.time c.point c.multiplicity
                radialCoeff_ne := hPos.ne.symm
                behavior := .insideToOutside
                behavior_eq := by
                  unfold classifyRadialJet
                  rw [ite_eq_left (by decide : 1 % 2 = 1), ite_eq_left hPos] }
            annulus :=
              { innerRadius := ann.innerRadius, outerRadius := ann.outerRadius
                inner_pos := ann.inner_pos, inner_lt_one := ann.inner_lt_one, one_lt_outer := ann.one_lt_outer
                innerUniform := ann.innerUniform, outerUniform := ann.outerUniform
                radialLeft := ann.radialLeft, radialRight := ann.radialRight
                annulus_raw_diff := ann.annulus_raw_diff } }
      | .outsideToInside, hNeg, ann =>
          { contact
            jet :=
              { crossingOrder := 1, order_pos := Nat.zero_lt_one
                radialCoeff := radialVelocity path path.shape.rawShift c.time c.point c.multiplicity
                radialCoeff_ne := hNeg.ne
                behavior := .outsideToInside
                behavior_eq := by
                  unfold classifyRadialJet
                  rw [ite_eq_left (by decide : 1 % 2 = 1), ite_eq_right (not_lt_of_gt hNeg)] }
            annulus :=
              { innerRadius := ann.innerRadius, outerRadius := ann.outerRadius
                inner_pos := ann.inner_pos, inner_lt_one := ann.inner_lt_one, one_lt_outer := ann.one_lt_outer
                innerUniform := ann.innerUniform, outerUniform := ann.outerUniform
                radialLeft := ann.radialLeft, radialRight := ann.radialRight
                annulus_raw_diff := ann.annulus_raw_diff } }

/-- Exact common-polynomialization raw winding jump across a certified `HigherOrderEvent`. -/
theorem common_raw_jump {path : Laurent.Path} {lo hi : Rational} (ev : HigherOrderEvent path lo hi)
    (leftCommon : Boundary.Substitutions ((path.symbol lo).polynomialize path.shape.rawShift))
    (rightCommon : Boundary.Substitutions ((path.symbol hi).polynomialize path.shape.rawShift)) :
    Winding.Circle.raw leftCommon - Winding.Circle.raw rightCommon = 4 * ev.signedJump := by
  cases ev with
  | mk contact jet annulus =>
      cases contact with
      | mk _ _ mult _ _ =>
          cases jet with
          | mk _ _ _ _ beh _ =>
              cases annulus with
              | mk rIn rOut _ _ _ uIn uOut radL radR annDiff =>
                  let shift := path.shape.rawShift
                  let pL := (path.symbol lo).polynomialize shift
                  let pR := (path.symbol hi).polynomialize shift
                  let pL1 := Boundary.Substitutions.prepare (scalePoly 1 pL)
                  let pR1 := Boundary.Substitutions.prepare (scalePoly 1 pR)
                  let pLIn := Boundary.Substitutions.prepare (scalePoly rIn pL)
                  let pLOut := Boundary.Substitutions.prepare (scalePoly rOut pL)
                  let pRIn := Boundary.Substitutions.prepare (scalePoly rIn pR)
                  let pROut := Boundary.Substitutions.prepare (scalePoly rOut pR)
                  have hInEq : Winding.Circle.raw pRIn = Winding.Circle.raw pLIn :=
                    scalePath_raw_eq uIn pLIn pRIn
                  have hOutEq : Winding.Circle.raw pROut = Winding.Circle.raw pLOut :=
                    scalePath_raw_eq uOut pLOut pROut
                  cases beh with
                  | insideToOutside =>
                      have hL1 := scalePoly_one_raw_eq (CrossingEvent.radialPath_unit_cert_start radL) leftCommon pL1
                      have hR1 := scalePoly_one_raw_eq (CrossingEvent.radialPath_unit_cert_end radR) rightCommon pR1
                      have hLeftToOut := radialPath_raw_eq radL pL1 pLOut
                      have hRightToIn := radialPath_raw_eq radR pRIn pR1
                      change Winding.Circle.raw leftCommon - Winding.Circle.raw rightCommon =
                        4 * ((1 : Int) * (mult : Int))
                      rw [← hL1, ← hR1, ← hLeftToOut, hRightToIn, hInEq, one_mul]
                      exact annDiff
                  | outsideToInside =>
                      have hL1 := scalePoly_one_raw_eq (CrossingEvent.radialPath_unit_cert_end radL) leftCommon pL1
                      have hR1 := scalePoly_one_raw_eq (CrossingEvent.radialPath_unit_cert_start radR) rightCommon pR1
                      have hLeftToIn := radialPath_raw_eq radL pLIn pL1
                      have hRightToOut := radialPath_raw_eq radR pR1 pROut
                      change Winding.Circle.raw leftCommon - Winding.Circle.raw rightCommon =
                        4 * ((-1 : Int) * (mult : Int))
                      rw [← hL1, ← hR1, hLeftToIn, ← hRightToOut, hOutEq]
                      have hAnn : Winding.Circle.raw pLOut - Winding.Circle.raw pLIn = 4 * (mult : Int) := annDiff
                      omega0
                  | innerTangency =>
                      have hL1 := scalePoly_one_raw_eq (CrossingEvent.radialPath_unit_cert_start radL) leftCommon pL1
                      have hR1 := scalePoly_one_raw_eq (CrossingEvent.radialPath_unit_cert_start radR) rightCommon pR1
                      have hLeftToOut := radialPath_raw_eq radL pL1 pLOut
                      have hRightToOut := radialPath_raw_eq radR pR1 pROut
                      change Winding.Circle.raw leftCommon - Winding.Circle.raw rightCommon =
                        4 * ((0 : Int) * (mult : Int))
                      rw [← hL1, ← hR1, ← hLeftToOut, ← hRightToOut, hOutEq]
                      ring1
                  | outerTangency =>
                      have hL1 := scalePoly_one_raw_eq (CrossingEvent.radialPath_unit_cert_end radL) leftCommon pL1
                      have hR1 := scalePoly_one_raw_eq (CrossingEvent.radialPath_unit_cert_end radR) rightCommon pR1
                      have hLeftToIn := radialPath_raw_eq radL pLIn pL1
                      have hRightToIn := radialPath_raw_eq radR pRIn pR1
                      change Winding.Circle.raw leftCommon - Winding.Circle.raw rightCommon =
                        4 * ((0 : Int) * (mult : Int))
                      rw [← hL1, ← hR1, hLeftToIn, hRightToIn, hInEq]
                      ring1

/-- Exact actual `Toeplitz.Comparison.index` jump across a certified `HigherOrderEvent`. -/
theorem index_jump {path : Laurent.Path} {lo hi : Rational} (ev : HigherOrderEvent path lo hi)
    (left : EndpointLedger path lo) (right : EndpointLedger path hi) :
    right.ledger.index - left.ledger.index = ev.signedJump := by
  let leftCommon := Boundary.Substitutions.prepare ((path.symbol lo).polynomialize path.shape.rawShift)
  let rightCommon := Boundary.Substitutions.prepare ((path.symbol hi).polynomialize path.shape.rawShift)
  have hRaw := ev.common_raw_jump leftCommon rightCommon
  rw [left.common_raw_eq leftCommon, right.common_raw_eq rightCommon] at hRaw
  have hEq : 4 * (right.ledger.index - left.ledger.index) = 4 * ev.signedJump := by
    calc
      4 * (right.ledger.index - left.ledger.index)
          = 4 * ((path.shape.rawShift : Int) - left.ledger.index) -
              4 * ((path.shape.rawShift : Int) - right.ledger.index) := by ring1
      _ = 4 * ev.signedJump := hRaw
  exact Data.Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) hEq

end HigherOrderEvent

set_option genInjectivity false in
/-- Complete finite partition of `[lo, hi]` into clear segments and isolated higher-order events. -/
inductive IsolatedCrossingInventory (path : Laurent.Path) : Rational → Rational → Type 1 where
  /-- One uniformly clear subinterval `[lo, hi]` with zero index change. -/
  | clear {lo hi : Rational} (seg : ClearSegment path lo hi) : IsolatedCrossingInventory path lo hi
  /-- One certified isolated higher-order crossing or tangency cell `[lo, hi]`. -/
  | event {lo hi : Rational} (ev : HigherOrderEvent path lo hi) : IsolatedCrossingInventory path lo hi
  /-- Join two adjacent inventories at an intermediate boundary-clear cut `mid`. -/
  | join {lo mid hi : Rational} (midClear : EndpointLedger path mid)
      (left : IsolatedCrossingInventory path lo mid) (right : IsolatedCrossingInventory path mid hi) :
      IsolatedCrossingInventory path lo hi

constructive_injectivity IsolatedCrossingInventory

namespace IsolatedCrossingInventory

/-- Total number of certified isolated events (crossings and tangencies) in the inventory. -/
@[expose] def eventCount {path : Laurent.Path} : {lo hi : Rational} → IsolatedCrossingInventory path lo hi → Nat
  | _, _, .clear _ => 0
  | _, _, .event _ => 1
  | _, _, .join _ left right => left.eventCount + right.eventCount

/-- Net signed boundary-crossing index jump summed across all listed events. -/
@[expose] def signedCrossings {path : Laurent.Path} : {lo hi : Rational} → IsolatedCrossingInventory path lo hi → Int
  | _, _, .clear _ => 0
  | _, _, .event ev => ev.signedJump
  | _, _, .join _ left right => left.signedCrossings + right.signedCrossings

/-- Total inside-to-outside crossing multiplicity across odd-order events. -/
@[expose] def totalOutward {path : Laurent.Path} : {lo hi : Rational} → IsolatedCrossingInventory path lo hi → Nat
  | _, _, .clear _ => 0
  | _, _, .event ev => match ev.jet.behavior with
      | .insideToOutside => ev.contact.multiplicity
      | _ => 0
  | _, _, .join _ left right => left.totalOutward + right.totalOutward

/-- Total outside-to-inside crossing multiplicity across odd-order events. -/
@[expose] def totalInward {path : Laurent.Path} : {lo hi : Rational} → IsolatedCrossingInventory path lo hi → Nat
  | _, _, .clear _ => 0
  | _, _, .event ev => match ev.jet.behavior with
      | .outsideToInside => ev.contact.multiplicity
      | _ => 0
  | _, _, .join _ left right => left.totalInward + right.totalInward

/-- Total number of even-order tangency events (contributing zero net jump). -/
@[expose] def tangencyCount {path : Laurent.Path} : {lo hi : Rational} → IsolatedCrossingInventory path lo hi → Nat
  | _, _, .clear _ => 0
  | _, _, .event ev => match ev.jet.behavior with
      | .innerTangency | .outerTangency => 1
      | _ => 0
  | _, _, .join _ left right => left.tangencyCount + right.tangencyCount

/-- `signedCrossings` equals `totalOutward - totalInward` (tangencies contribute zero). -/
theorem signedCrossings_eq_outward_sub_inward {path : Laurent.Path} :
    {lo hi : Rational} → (inv : IsolatedCrossingInventory path lo hi) →
    inv.signedCrossings = (inv.totalOutward : Int) - (inv.totalInward : Int)
  | _, _, .clear _ => rfl
  | _, _, .event ev => by
      unfold signedCrossings totalOutward totalInward HigherOrderEvent.signedJump
      cases ev.jet.behavior <;> dsimp only [HigherOrderBehavior.signedFactor] <;> ring1
  | _, _, .join _ left right => by
      unfold signedCrossings totalOutward totalInward
      rw [signedCrossings_eq_outward_sub_inward left, signedCrossings_eq_outward_sub_inward right]
      change _ = ((left.totalOutward : Int) + (right.totalOutward : Int)) -
        ((left.totalInward : Int) + (right.totalInward : Int))
      ring1

/-- Global isolated-crossing Laurent boundary index-jump theorem:
the difference between the actual endpoint `Toeplitz.Comparison` indices equals the exact signed
crossing sum across all odd-order crossings, with even-order tangencies contributing zero. -/
theorem laurent_isolated_index_jump_eq_signedCrossings {path : Laurent.Path} :
    {lo hi : Rational} → (inv : IsolatedCrossingInventory path lo hi) →
    (left : EndpointLedger path lo) → (right : EndpointLedger path hi) →
    right.ledger.index - left.ledger.index = inv.signedCrossings
  | _, _, .clear seg, left, right => by
      unfold signedCrossings
      rw [seg.index_eq left right]
      ring1
  | _, _, .event ev, left, right => ev.index_jump left right
  | _, _, .join midClear leftInv rightInv, left, right => by
      unfold signedCrossings
      have hL := laurent_isolated_index_jump_eq_signedCrossings leftInv left midClear
      have hR := laurent_isolated_index_jump_eq_signedCrossings rightInv midClear right
      calc
        right.ledger.index - left.ledger.index
            = (midClear.ledger.index - left.ledger.index) + (right.ledger.index - midClear.ledger.index) := by ring1
        _ = leftInv.signedCrossings + rightInv.signedCrossings := by rw [hL, hR]

/-- Clean dot-notation alias for `laurent_isolated_index_jump_eq_signedCrossings`. -/
theorem index_jump_eq_signedCrossings {path : Laurent.Path} {lo hi : Rational}
    (inv : IsolatedCrossingInventory path lo hi)
    (left : EndpointLedger path lo) (right : EndpointLedger path hi) :
    right.ledger.index - left.ledger.index = inv.signedCrossings :=
  laurent_isolated_index_jump_eq_signedCrossings inv left right

end IsolatedCrossingInventory

end Purelib.Polynomial.Laurent.Crossing
