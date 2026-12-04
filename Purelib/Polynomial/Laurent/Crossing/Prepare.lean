module

public import Purelib.Polynomial.Laurent.Crossing.Basic
public import Purelib.Polynomial.Laurent.Crossing.HigherOrder
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Polynomial.Clearance.Pair.Cover.Leaf
import Purelib.Polynomial.Clearance.Pair.Cover.Prepare
import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Executable crossing-inventory preparation for scalar Laurent paths

Provides bounded finite circle-clearance checks, uniform perturbation certification,
unit-circle zero detection, tangential-touch obstruction certificates, and the
top-level `prepare` / `prepareOnInterval` entry points.
-/

public section

namespace Purelib.Polynomial.Laurent.Crossing

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Laurent.Basic (LaurentPolynomial)
open Purelib.Polynomial.Laurent.Normalization (Normalized)
open Purelib.Polynomial.Clearance.Circle (Certificate)
open Purelib.Polynomial.Clearance.Pair.Cover (Leaf)
open Purelib.RationalFunctions.Curve.Canonical.Circle
open Purelib.Polynomial.Laurent.Circle.Deformation (Uniform)

/-! ## Request configuration and typed outcome types -/

set_option genInjectivity false in
/-- Explicit finite budgets controlling scalar Laurent boundary-crossing preparation. -/
structure CrossingRequest where
  /-- Maximum recursive parameter-subdivision depth. -/
  searchDepth : Nat
  /-- Refinement depth passed to `Boundary.prepare` for whole-circle clearance checks. -/
  circleDepth : Nat

constructive_injectivity CrossingRequest

/-- Default finite budgets suitable for standard Laurent crossing families. -/
@[expose] def CrossingRequest.default : CrossingRequest := ⟨6, 6⟩

set_option genInjectivity false in
/-- An unresolved parameter subinterval retained when finite budgets are exhausted. -/
structure UnresolvedCell where
  /-- Left endpoint of the unresolved subinterval. -/
  lower : Rational
  /-- Right endpoint of the unresolved subinterval. -/
  upper : Rational
  /-- Strict ordering `lower < upper`. -/
  proper : lower < upper

constructive_injectivity UnresolvedCell

set_option genInjectivity false in
/-- Typed outcome of preparing a certified boundary-crossing inventory for `path` on `[0, 1]`.

Every failure branch carries an exact witness: endpoint boundary contact, a tangential unit-circle
touch with zero radial crossing velocity, or a nonempty list of unresolved parameter cells. -/
inductive CrossingOutcome (path : Laurent.Path) : Type 1 where
  /-- Complete certified crossing inventory with actual `Toeplitz.Comparison` endpoint ledgers. -/
  | success (initial : EndpointLedger path 0) (terminal : EndpointLedger path 1)
      (inventory : CrossingInventory path 0 1)
  /-- Exact unit-circle zero at the starting endpoint `t = 0`. -/
  | singularStart (point : Canonical) (unit : point.normSq = 1)
      (vanishes : (path.symbol 0).eval point = 0)
  /-- Exact unit-circle zero at the terminal endpoint `t = 1`. -/
  | singularEnd (point : Canonical) (unit : point.normSq = 1)
      (vanishes : (path.symbol 1).eval point = 0)
  /-- Certified tangential unit-circle touch at `(time, point)` with zero radial crossing velocity. -/
  | obstructedTangent (time : Rational) (zero_lt : 0 < time) (lt_one : time < 1)
      (point : Canonical) (unit : point.normSq = 1)
      (vanishes : (path.symbol time).eval point = 0)
      (multiplicity : Nat) (mult_pos : 0 < multiplicity)
      (radial_zero : radialVelocity path path.shape.rawShift time point multiplicity = 0)
  /-- Finite budget exhausted before resolving all parameter cells. -/
  | inconclusive (unresolved : List UnresolvedCell) (nonempty : unresolved ≠ [])
      (request : CrossingRequest)

constructive_injectivity CrossingOutcome

/-! ## Target-adaptive boundary clearance and subinterval uniform perturbation certifier -/

/-- Refine a clearance cover tree until every leaf exceeds `targetFloor` or `depth` reaches zero,
avoiding prematurely tiny `normFloor` values while stopping early away from near-zeros. -/
private def refineToTarget {re im : Dense.Rational.Basic.CoordinatePolynomial}
    {source : Leaf.Source re im} {interval : Rat.Interval.Bounds}
    (targetFloor : Rational) (leaf : Leaf source interval) :
    Nat → Clearance.Pair.Cover.Prepare.Prepared source interval
  | 0 => .ofLeaf leaf
  | depth + 1 =>
      if targetFloor < leaf.normFloor then .ofLeaf leaf
      else
        let left := refineToTarget targetFloor
          (Leaf.prepare source (Rat.Interval.Bisection.leftHalf interval)) depth
        let right := refineToTarget targetFloor
          (Leaf.prepare source (Rat.Interval.Bisection.rightHalf interval)) depth
        ⟨max leaf.normFloor (min left.normFloor right.normFloor),
         max leaf.coordinateFloor (min left.coordinateFloor right.coordinateFloor),
         .split leaf left.cover right.cover⟩

/-- Compute a whole-circle `Boundary.Clearance` for `poly` within `circleDepth`, refining leaves
until their quadrance floor beats `targetFloor` (or the depth budget is exhausted). -/
private def targetBoundaryClearance (poly : CoefficientPolynomial) (targetFloor : Rational)
    (circleDepth : Nat) :
    Option (Sigma (fun paths : Boundary.Substitutions poly => Boundary.Clearance paths)) :=
  let paths := Boundary.Substitutions.prepare poly
  let pSrc := Leaf.Source.prepare paths.primary.real paths.primary.imaginary
  let rSrc := Leaf.Source.prepare paths.reciprocal.real paths.reciprocal.imaginary
  let pPrep := refineToTarget targetFloor (Leaf.prepare pSrc Boundary.parameters) circleDepth
  if hp : 0 < pPrep.normFloor then
    let rPrep := refineToTarget targetFloor (Leaf.prepare rSrc Boundary.parameters) circleDepth
    if hr : 0 < rPrep.normFloor then
      some ⟨paths,
        { primary := ⟨pPrep.normFloor, hp, fun _ hx => pPrep.cover.norm_le hx⟩
          reciprocal := ⟨rPrep.normFloor, hr, fun _ hx => rPrep.cover.norm_le hx⟩ }⟩
    else none
  else none

/-- Non-strict midpoint inequalities `a ≤ (a + b) / 2 ≤ b` whenever `a ≤ b`. -/
private theorem midpoint_le_bounds {a b : Rational} (hab : a ≤ b) :
    a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
  have twoPos : (0 : Rational) < 2 := by decide
  constructor
  · apply (Field.le_div_iff_pos twoPos).mpr
    have h := add_le_add_direct (Basic.le_refl a) hab
    exact (show a * 2 = a + a by ring1).trans_le h
  · apply (Field.div_le_iff_pos twoPos).mpr
    have h := add_le_add_right_direct hab b
    exact h.trans_eq (by ring1)

/-- For any `u ∈ [a, b]`, `(u - (a + b) / 2)^2 ≤ ((b - a) / 2)^2`. -/
private theorem subinterval_centered_sq_le {a b u : Rational} (ha : a ≤ u) (hb : u ≤ b) :
    (u - (a + b) / 2) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
  let mid : Rational := (a + b) / 2
  let halfLen : Rational := (b - a) / 2
  have hSubL : a - mid = -halfLen := by
    apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
    dsimp only [mid, halfLen]
    calc
      (a - (a + b) / 2) * 2 = a * 2 - ((a + b) / 2) * 2 := by ring1
      _ = a * 2 - (a + b) := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
      _ = -(b - a) := by ring1
      _ = -(((b - a) / 2) * 2) := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
      _ = -((b - a) / 2) * 2 := by ring1
  have hSubU : b - mid = halfLen := by
    apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
    dsimp only [mid, halfLen]
    calc
      (b - (a + b) / 2) * 2 = b * 2 - ((a + b) / 2) * 2 := by ring1
      _ = b * 2 - (a + b) := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
      _ = b - a := by ring1
      _ = ((b - a) / 2) * 2 := (Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)).symm
  have hL : -halfLen ≤ u - mid := by
    have h := sub_le_sub_right_direct ha mid
    rwa [hSubL] at h
  have hU : u - mid ≤ halfLen := by
    have h := sub_le_sub_right_direct hb mid
    rwa [hSubU] at h
  cases Basic.le_total 0 (u - mid) with
  | inl hNonneg =>
      have h := mul_le_mul_direct hU hU hNonneg (hNonneg.trans hU)
      rw [pow_two, pow_two]
      exact h
  | inr hNonpos =>
      have hNegNonneg : 0 ≤ -(u - mid) := by
        have h := neg_le_neg_direct hNonpos
        rwa [_root_.neg_zero] at h
      have hNegLe : -(u - mid) ≤ halfLen := by
        have h := neg_le_neg_direct hL
        rwa [neg_neg] at h
      have h := mul_le_mul_direct hNegLe hNegLe hNegNonneg (hNegNonneg.trans hNegLe)
      have eqL : (-(u - mid)) * (-(u - mid)) = (u - mid) ^ 2 := by ring1
      rw [eqL, ← pow_two] at h
      exact h

/-- Pure rational perturbation bound: if `margin ≤ x ≤ 2 * (y + d)` and `d < margin / 4`, then `margin / 4 ≤ y`. -/
private theorem quarter_margin_of_variation {margin x y d : Rational}
    (hMid : margin ≤ x) (hTri : x ≤ 2 * (y + d)) (hDiff : d < margin / 4) :
    margin / 4 ≤ y := by
  have h2Diff : 2 * d < margin / 2 := by
    have h := mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2) hDiff
    exact h.trans_eq (by
      apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (4 : Rational) ≠ 0)
      calc
        2 * (margin / 4) * 4 = 2 * ((margin / 4) * 4) := by ring1
        _ = 2 * margin := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 4 (by decide)]
        _ = ((margin / 2) * 2) * 2 := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]; ring1
        _ = margin / 2 * 4 := by ring1)
  have hA : margin < 2 * y + margin / 2 := by
    have hStep := add_lt_add_left_direct h2Diff (2 * y)
    have eq1 : 2 * (y + d) = 2 * y + 2 * d := by ring1
    rw [eq1] at hTri
    exact hMid.trans_lt (hTri.trans_lt hStep)
  have hHalf : margin / 2 < 2 * y := by
    have hSub := sub_lt_sub_right_direct hA (margin / 2)
    have eqL : margin - margin / 2 = margin / 2 := by
      apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
      calc
        (margin - margin / 2) * 2 = margin * 2 - (margin / 2) * 2 := by ring1
        _ = margin * 2 - margin := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
        _ = margin := by ring1
        _ = (margin / 2) * 2 := (Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)).symm
    have eqR : 2 * y + margin / 2 - margin / 2 = 2 * y := by ring1
    rwa [eqL, eqR] at hSub
  have hScaled := mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < (1 : Rational) / 2) hHalf
  have eqL : (1 : Rational) / 2 * (margin / 2) = margin / 4 := by
    apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (4 : Rational) ≠ 0)
    calc
      ((1 : Rational) / 2 * (margin / 2)) * 4 =
          (((1 : Rational) / 2) * 2) * ((margin / 2) * 2) := by ring1
      _ = 1 * margin := by
          rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide),
            Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
      _ = margin := one_mul _
      _ = (margin / 4) * 4 := (Rat.Fraction.Field.div_mul_cancel_of_ne _ 4 (by decide)).symm
  have eqR : (1 : Rational) / 2 * (2 * y) = y := by
    calc
      (1 : Rational) / 2 * (2 * y) = (((1 : Rational) / 2) * 2) * y := by ring1
      _ = 1 * y := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)]
      _ = y := one_mul _
  rw [eqL, eqR] at hScaled
  exact hScaled.le

set_option genInjectivity false in
/-- Uniform positive whole-circle margin on a subinterval `[a, b] ⊆ [0, 1]` of `p`. -/
private structure SubUniform (p : Laurent.Path) (a b : Rational) where
  /-- Positive uniform quadrance lower bound on `[a, b]`. -/
  bound : Rational
  /-- Positivity of `bound`. -/
  positive : 0 < bound
  /-- Pointwise lower bound for every `u ∈ [a, b]` and unit-circle point `z`. -/
  lower : ∀ u, a ≤ u → u ≤ b → ∀ z : Canonical, z.normSq = 1 →
    bound ≤ normSq ((p.symbol u).eval z)

/-- Join adjacent subinterval uniform clearances `[a, mid]` and `[mid, b]` into `[a, b]`. -/
private def SubUniform.join {p : Laurent.Path} {a mid b : Rational}
    (uL : SubUniform p a mid) (uR : SubUniform p mid b) : SubUniform p a b where
  bound := min uL.bound uR.bound
  positive := Rat.Fraction.Order.Basic.lt_min uL.positive uR.positive
  lower := fun u ha hb z unit => by
    cases Basic.le_total u mid with
    | inl hLeft =>
        exact (Rat.Fraction.Order.Basic.min_le_left uL.bound uR.bound).trans (uL.lower u ha hLeft z unit)
    | inr hRight =>
        exact (Rat.Fraction.Order.Basic.min_le_right uL.bound uR.bound).trans (uR.lower u hRight hb z unit)

/-- Convert a full-interval `[0, 1]` `SubUniform` certificate into `Circle.Deformation.Uniform`. -/
private def SubUniform.toUniform {p : Laurent.Path} (su : SubUniform p 0 1) : Uniform p where
  bound := su.bound
  positive := su.positive
  lower := fun u hu z unit => su.lower u hu.1 hu.2 z unit

/-- Certify `SubUniform p a b` from an already-computed midpoint boundary clearance `bc`. -/
private def certifySubUniformOfClear (p : Laurent.Path) (prep : Laurent.Path.Prepared p)
    {a b : Rational} (h0a : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (paths : Boundary.Substitutions ((p.symbol ((a + b) / 2)).polynomialize prep.shift))
    (bc : Boundary.Clearance paths) : Option (SubUniform p a b) :=
  let mid : Rational := (a + b) / 2
  let halfLen : Rational := (b - a) / 2
  let midPoly := (p.symbol mid).polynomialize prep.shift
  let margin : Rational :=
    min bc.primary.bound bc.reciprocal.bound / (4 : Rational) ^ midPoly.coeffs.length
  have marginPos : 0 < margin :=
    Field.div_pos_direct
      (Rat.Fraction.Order.Basic.lt_min bc.primary.positive bc.reciprocal.positive)
      (pow_pos_direct (by decide : (0 : Rational) < 4) _)
  have hMidBounds := midpoint_le_bounds hab
  have hMidParam : Laurent.Path.Parameter mid :=
    ⟨h0a.trans hMidBounds.1, hMidBounds.2.trans hb1⟩
  if hDom : prep.coefficient * halfLen ^ 2 < margin / 4 then
    some
      { bound := margin / 4
        positive := Field.div_pos_direct marginPos (by decide)
        lower := fun u ha hb z unit => by
          have hu : Laurent.Path.Parameter u := ⟨h0a.trans ha, hb.trans hb1⟩
          have midLower : margin ≤ normSq (midPoly.eval z) :=
            Clearance.Circle.lower paths bc z unit
          have varBound : normSq (((p.symbol u).polynomialize prep.shift).eval z - midPoly.eval z) ≤
              prep.coefficient * (u - mid) ^ 2 :=
            prep.variation hu hMidParam z
              ((Gaussian.Norm.Basic.normSq_eq_canonical z).trans unit) prep.shift
          have diffSmall : normSq (((p.symbol u).polynomialize prep.shift).eval z - midPoly.eval z) <
              margin / 4 :=
            (varBound.trans (mul_le_mul_of_nonneg_left_direct
              (subinterval_centered_sq_le ha hb) prep.nonnegative)).trans_lt hDom
          have tri := Gaussian.Norm.Bounds.normSq_add_le_two
            (((p.symbol u).polynomialize prep.shift).eval z)
            (-(((p.symbol u).polynomialize prep.shift).eval z - midPoly.eval z))
          have hSum : ((p.symbol u).polynomialize prep.shift).eval z +
              -(((p.symbol u).polynomialize prep.shift).eval z - midPoly.eval z) = midPoly.eval z := by
            ring1
          rw [hSum, Gaussian.Norm.Basic.normSq_neg] at tri
          have hPolyBound : margin / 4 ≤ normSq (((p.symbol u).polynomialize prep.shift).eval z) :=
            quarter_margin_of_variation midLower tri diffSmall
          have hSuf : (p.symbol u).rawShift ≤ prep.shift := by
            rw [Laurent.Path.rawShift_symbol, prep.shift_eq]
          have hDef : (p.symbol u).DefinedAt z :=
            LaurentPolynomial.definedAt_of_nonzero _ (Circle.Substitutions.unit_ne_zero unit)
          have hPolyEq := LaurentPolynomial.eval_polynomialize (p.symbol u) prep.shift hSuf z hDef
          rw [hPolyEq, Gaussian.Norm.Basic.normSq_mul, Gaussian.Power.normSq_pow,
            Gaussian.Norm.Basic.normSq_eq_canonical, unit, one_pow, one_mul] at hPolyBound
          exact hPolyBound }
  else
    none

/-- Recursively bisect `[a, b] ⊆ [0, 1]` up to `splitDepth` times, reusing the single once-computed
`prep : Laurent.Path.Prepared p` without reparameterizing the path at each split. -/
private def certifyUniformSub (p : Laurent.Path) (prep : Laurent.Path.Prepared p) (circleDepth : Nat) :
    Nat → (a b : Rational) → 0 ≤ a → a ≤ b → b ≤ 1 → Option (SubUniform p a b)
  | 0, a, b, h0a, hab, hb1 =>
      let mid := (a + b) / 2
      let halfLen := (b - a) / 2
      let midPoly := (p.symbol mid).polynomialize prep.shift
      let targetFloor : Rational := 4 * prep.coefficient * halfLen ^ 2 * (4 : Rational) ^ midPoly.coeffs.length
      match targetBoundaryClearance midPoly targetFloor circleDepth with
      | some ⟨paths, bc⟩ => certifySubUniformOfClear p prep h0a hab hb1 paths bc
      | none => none
  | depth + 1, a, b, h0a, hab, hb1 =>
      let mid := (a + b) / 2
      let halfLen := (b - a) / 2
      let midPoly := (p.symbol mid).polynomialize prep.shift
      let targetFloor : Rational := 4 * prep.coefficient * halfLen ^ 2 * (4 : Rational) ^ midPoly.coeffs.length
      match targetBoundaryClearance midPoly targetFloor circleDepth with
      | some ⟨paths, bc⟩ =>
          match certifySubUniformOfClear p prep h0a hab hb1 paths bc with
          | some u => some u
          | none =>
              have hMid := midpoint_le_bounds hab
              match certifyUniformSub p prep circleDepth depth a mid h0a hMid.1 (hMid.2.trans hb1) with
              | none => none
              | some uL =>
                  match certifyUniformSub p prep circleDepth depth mid b (h0a.trans hMid.1) hMid.2 hb1 with
                  | none => none
                  | some uR => some (uL.join uR)
      | none => none

/-- Certify a `Circle.Deformation.Uniform` margin on any `Laurent.Path`, computing `Laurent.Path.prepare`
once and allowing bounded internal dyadic subdivision when a single perturbation cell is too coarse. -/
def certifyUniform (p : Laurent.Path) (circleDepth : Nat) (splitDepth : Nat := 10) : Option (Uniform p) :=
  let prep := Laurent.Path.prepare p
  match certifyUniformSub p prep circleDepth splitDepth 0 1 (Basic.le_refl 0) (by decide) (Basic.le_refl 1) with
  | some su => some su.toUniform
  | none => none

set_option genInjectivity false in
/-- Internal result of checking one parameter endpoint `t`. -/
private inductive EndpointCheck (path : Laurent.Path) (t : Rational) : Type 1 where
  /-- Endpoint is boundary-clear with retained actual `Toeplitz.Comparison` ledger. -/
  | clear (ledger : EndpointLedger path t)
  /-- Exact unit-circle zero discovered at `t`. -/
  | contact (point : Canonical) (unit : point.normSq = 1) (vanishes : (path.symbol t).eval point = 0)
  /-- Circle depth was insufficient to certify clearance at `t`. -/
  | inconclusive

/-- Check boundary clearance at parameter `t`, building the actual `EndpointLedger` on success. -/
private def checkEndpoint (path : Laurent.Path) (t : Rational) (circleDepth : Nat) :
    EndpointCheck path t :=
  match (path.symbol t).prepare with
  | .zero obs => .contact 1 Gaussian.Basic.Canonical.normSq_one obs.boundary_contact
  | .normalized norm =>
      let attempt := Boundary.Attempt.prepare norm.polynomial circleDepth
      match attempt.check with
      | .clear bc =>
          .clear (EndpointLedger.prepare norm attempt.paths rfl bc)
      | .contact pt unit hZero =>
          have hNz : pt ≠ 0 := Circle.Substitutions.unit_ne_zero unit
          have hDef : (path.symbol t).DefinedAt pt :=
            LaurentPolynomial.definedAt_of_nonzero _ hNz
          have hEval := norm.polynomial_eval pt hDef
          have hPowNe : pt ^ norm.poleOrder ≠ 0 :=
            Purelib.Algebra.Field.ExplicitField.pow_ne_zero_of_ne_zero hNz norm.poleOrder
          have hSymZero : (path.symbol t).eval pt = 0 :=
            Purelib.Algebra.Field.ExplicitField.eq_zero_of_mul_eq_zero_left hPowNe (hEval.symm.trans hZero)
          .contact pt unit hSymZero
      | .inconclusive .. => .inconclusive

/-! ## Rational unit-circle zero finder and crossing certifier -/

/-- Exact rational unit-circle point `((1 - u²)/(1 + u²), 2u/(1 + u²))` on the primary chart. -/
private def primaryUnitPoint (u : Rational) : { z : Canonical // z.normSq = 1 } :=
  let d : Rational := 1 + u ^ 2
  have dPos : 0 < d := by
    have h := add_le_add_direct (Basic.le_refl (1 : Rational)) (sq_nonneg_direct u)
    rw [add_zero] at h
    exact (by decide : (0 : Rational) < 1).trans_le h
  have dNe : d ≠ 0 := dPos.ne.symm
  ⟨⟨(1 - u ^ 2) / d, (2 * u) / d⟩, by
    change ((1 - u ^ 2) / d) * ((1 - u ^ 2) / d) + ((2 * u) / d) * ((2 * u) / d) = 1
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    have hNum : (1 - u ^ 2) ^ 2 + (2 * u) ^ 2 = d ^ 2 := by dsimp only [d]; ring1
    have hInv : d ^ 2 * (d⁻¹ * d⁻¹) = 1 := by
      calc
        d ^ 2 * (d⁻¹ * d⁻¹) = (d * d⁻¹) * (d * d⁻¹) := by ring1
        _ = 1 * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel _ dNe]
        _ = 1 := one_mul 1
    calc
      (1 - u ^ 2) * d⁻¹ * ((1 - u ^ 2) * d⁻¹) + 2 * u * d⁻¹ * (2 * u * d⁻¹)
          = ((1 - u ^ 2) ^ 2 + (2 * u) ^ 2) * (d⁻¹ * d⁻¹) := by ring1
      _ = d ^ 2 * (d⁻¹ * d⁻¹) := by rw [hNum]
      _ = 1 := hInv⟩

/-- Exact rational unit-circle point `((u² - 1)/(1 + u²), 2u/(1 + u²))` on the reciprocal chart. -/
private def reciprocalUnitPoint (u : Rational) : { z : Canonical // z.normSq = 1 } :=
  let p := primaryUnitPoint u
  ⟨⟨-p.1.re, p.1.im⟩, by
    have h := p.2
    change (-p.1.re) * (-p.1.re) + p.1.im * p.1.im = 1
    change p.1.re * p.1.re + p.1.im * p.1.im = 1 at h
    calc
      (-p.1.re) * (-p.1.re) + p.1.im * p.1.im = p.1.re * p.1.re + p.1.im * p.1.im := by ring1
      _ = 1 := h⟩

/-- Finite candidate list of exact rational unit-circle points (`±1`, `±i`, and Pythagorean triples). -/
private def unitCircleCandidates : List { z : Canonical // z.normSq = 1 } :=
  [primaryUnitPoint 0, reciprocalUnitPoint 0, primaryUnitPoint 1, primaryUnitPoint (-1),
   primaryUnitPoint ((1 : Rational) / 2), primaryUnitPoint (-(1 : Rational) / 2),
   reciprocalUnitPoint ((1 : Rational) / 2), reciprocalUnitPoint (-(1 : Rational) / 2),
   primaryUnitPoint ((1 : Rational) / 3), primaryUnitPoint (-(1 : Rational) / 3),
   reciprocalUnitPoint ((1 : Rational) / 3), reciprocalUnitPoint (-(1 : Rational) / 3)]

/-- Search candidate unit-circle points for an exact zero of `path.symbol t`. -/
private def findCandidateZero (path : Laurent.Path) (t : Rational) :
    List { z : Canonical // z.normSq = 1 } →
    Option { z : Canonical // z.normSq = 1 ∧ (path.symbol t).eval z = 0 }
  | [] => none
  | cand :: rest =>
      if hZ : (path.symbol t).eval cand.1 = 0 then
        some ⟨cand.1, cand.2, hZ⟩
      else
        findCandidateZero path t rest

/-- Search for an exact unit-circle zero of `path.symbol t`. -/
private def findCircleZero (path : Laurent.Path) (t : Rational) :
    Option { z : Canonical // z.normSq = 1 ∧ (path.symbol t).eval z = 0 } :=
  findCandidateZero path t unitCircleCandidates

set_option genInjectivity false in
/-- Outcome of attempting to certify a candidate crossing at `(mid, z₀)` on `[lo, hi]`. -/
private inductive CrossingTry (path : Laurent.Path) (lo hi : Rational) where
  /-- Certified isolated transverse crossing event on `[lo, hi]`. -/
  | certified (event : CrossingEvent path lo hi)
  /-- Certified tangential touch with zero radial crossing velocity at `mid`. -/
  | tangent (time : Rational) (lo_lt : lo < time) (lt_hi : time < hi)
      (point : Canonical) (unit : point.normSq = 1)
      (vanishes : (path.symbol time).eval point = 0)
      (multiplicity : Nat) (mult_pos : 0 < multiplicity)
      (radial_zero : radialVelocity path path.shape.rawShift time point multiplicity = 0)
  /-- Cell `[lo, hi]` needs further narrowing around `mid`. -/
  | retry

/-- Try a list of rational annulus widths `δ` (`0 < δ < 1`) to certify `CrossingEvent` on `[lo, hi]`. -/
private def tryAnnulusWidths (path : Laurent.Path) (lo hi mid : Rational)
    (hOrd : lo < hi) (hLoMid : lo < mid) (hMidHi : mid < hi)
    (z₀ : Canonical) (unit : z₀.normSq = 1) (hZero : (path.symbol mid).eval z₀ = 0)
    (m : Nat) (mPos : 0 < m) (cofactor : CoefficientPolynomial)
    (hFac : ∀ z, ((path.symbol mid).polynomialize path.shape.rawShift).eval z =
      (z - z₀) ^ m * cofactor.eval z)
    (hCofNe : cofactor.eval z₀ ≠ 0)
    (dir : CrossingDirection)
    (hRadSign : match dir with
      | .insideToOutside => 0 < radialVelocity path path.shape.rawShift mid z₀ m
      | .outsideToInside => radialVelocity path path.shape.rawShift mid z₀ m < 0)
    (circleDepth : Nat) :
    List { δ : Rational // 0 < δ ∧ δ < 1 } → Option (CrossingEvent path lo hi)
  | [] => none
  | ⟨δ, hδPos, hδLt1⟩ :: rest =>
      let rIn : Rational := 1 - δ
      let rOut : Rational := 1 + δ
      have rInPos : 0 < rIn := sub_pos_direct hδLt1
      have rInLt1 : rIn < 1 := by
        have h := add_lt_add_left_direct (neg_lt_neg_direct hδPos) (1 : Rational)
        have eq1 : (1 : Rational) + -δ = rIn := by dsimp only [rIn]; ring1
        have eq2 : (1 : Rational) + -0 = 1 := by ring1
        rwa [eq1, eq2] at h
      have oneLtROut : 1 < rOut := by
        have h := add_lt_add_left_direct hδPos (1 : Rational)
        rwa [add_zero] at h
      let shift := path.shape.rawShift
      let subPath := reparamSubinterval path lo hi
      let pL := (path.symbol lo).polynomialize shift
      let pR := (path.symbol hi).polynomialize shift
      match certifyUniform (scalePath subPath shift rIn) circleDepth,
            certifyUniform (scalePath subPath shift rOut) circleDepth with
      | some uIn, some uOut =>
          let rawDiff : Int :=
            Winding.Circle.raw (Boundary.Substitutions.prepare (scalePoly rOut pL)) -
              Winding.Circle.raw (Boundary.Substitutions.prepare (scalePoly rIn pL))
          if hDiff : rawDiff = 4 * (m : Int) then
            match dir, hRadSign with
            | .insideToOutside, hRadPos =>
                match certifyUniform (radialPath pL 1 rOut) circleDepth,
                      certifyUniform (radialPath pR rIn 1) circleDepth with
                | some uRadL, some uRadR =>
                    some
                      { proper := hOrd, time := mid, lo_lt_time := hLoMid, time_lt_hi := hMidHi
                        point := z₀, point_unit := unit, vanishes := hZero
                        multiplicity := m, mult_pos := mPos, cofactor, factorization := hFac
                        cofactor_ne_zero := hCofNe, direction := .insideToOutside
                        radial_sign := hRadPos
                        innerRadius := rIn, outerRadius := rOut
                        inner_pos := rInPos, inner_lt_one := rInLt1, one_lt_outer := oneLtROut
                        innerUniform := uIn, outerUniform := uOut
                        radialLeft := uRadL, radialRight := uRadR
                        annulus_raw_diff := hDiff }
                | _, _ => tryAnnulusWidths path lo hi mid hOrd hLoMid hMidHi z₀ unit hZero
                    m mPos cofactor hFac hCofNe .insideToOutside hRadPos circleDepth rest
            | .outsideToInside, hRadNeg =>
                match certifyUniform (radialPath pL rIn 1) circleDepth,
                      certifyUniform (radialPath pR 1 rOut) circleDepth with
                | some uRadL, some uRadR =>
                    some
                      { proper := hOrd, time := mid, lo_lt_time := hLoMid, time_lt_hi := hMidHi
                        point := z₀, point_unit := unit, vanishes := hZero
                        multiplicity := m, mult_pos := mPos, cofactor, factorization := hFac
                        cofactor_ne_zero := hCofNe, direction := .outsideToInside
                        radial_sign := hRadNeg
                        innerRadius := rIn, outerRadius := rOut
                        inner_pos := rInPos, inner_lt_one := rInLt1, one_lt_outer := oneLtROut
                        innerUniform := uIn, outerUniform := uOut
                        radialLeft := uRadL, radialRight := uRadR
                        annulus_raw_diff := hDiff }
                | _, _ => tryAnnulusWidths path lo hi mid hOrd hLoMid hMidHi z₀ unit hZero
                    m mPos cofactor hFac hCofNe .outsideToInside hRadNeg circleDepth rest
          else
            tryAnnulusWidths path lo hi mid hOrd hLoMid hMidHi z₀ unit hZero
              m mPos cofactor hFac hCofNe dir hRadSign circleDepth rest
      | _, _ => tryAnnulusWidths path lo hi mid hOrd hLoMid hMidHi z₀ unit hZero
          m mPos cofactor hFac hCofNe dir hRadSign circleDepth rest

/-- Standard descending rational annulus widths `1/2, 3/8, 1/4, 1/8, 1/16, 1/32, 1/64`. -/
private def defaultAnnulusWidths : List { δ : Rational // 0 < δ ∧ δ < 1 } :=
  [⟨(1 : Rational) / 2, by decide, by decide⟩,
   ⟨(3 : Rational) / 8, by decide, by decide⟩,
   ⟨(1 : Rational) / 4, by decide, by decide⟩,
   ⟨(1 : Rational) / 8, by decide, by decide⟩,
   ⟨(1 : Rational) / 16, by decide, by decide⟩,
   ⟨(1 : Rational) / 32, by decide, by decide⟩,
   ⟨(1 : Rational) / 64, by decide, by decide⟩]

/-- Attempt to classify and certify a detected unit-circle zero `(mid, z₀)` on `[lo, hi]`. -/
private def tryCertifyCrossing (path : Laurent.Path) (lo hi mid : Rational)
    (hOrd : lo < hi) (hLoMid : lo < mid) (hMidHi : mid < hi)
    (z₀ : Canonical) (unit : z₀.normSq = 1) (hZero : (path.symbol mid).eval z₀ = 0)
    (circleDepth : Nat) : CrossingTry path lo hi :=
  let shift := path.shape.rawShift
  let pMid := (path.symbol mid).polynomialize shift
  let factored := factorAtRoot pMid z₀
  let m := factored.1
  let cofactor := factored.2
  if hMPos : 0 < m then
    if hCofNe : cofactor.eval z₀ ≠ 0 then
      let hFac := eval_factorAtRoot pMid z₀
      let vel := radialVelocity path shift mid z₀ m
      if hVelPos : 0 < vel then
        match tryAnnulusWidths path lo hi mid hOrd hLoMid hMidHi z₀ unit hZero
            m hMPos cofactor hFac hCofNe .insideToOutside hVelPos circleDepth defaultAnnulusWidths with
        | some ev => .certified ev
        | none => .retry
      else if hVelNeg : vel < 0 then
        match tryAnnulusWidths path lo hi mid hOrd hLoMid hMidHi z₀ unit hZero
            m hMPos cofactor hFac hCofNe .outsideToInside hVelNeg circleDepth defaultAnnulusWidths with
        | some ev => .certified ev
        | none => .retry
      else
        have hVel0 : vel = 0 := by
          have hLe : vel ≤ 0 := le_of_not_gt hVelPos
          have hGe : 0 ≤ vel := le_of_not_gt hVelNeg
          exact Basic.le_antisymm vel 0 hLe hGe
        .tangent mid hLoMid hMidHi z₀ unit hZero m hMPos hVel0
    else .retry
  else .retry

/-! ## Recursive parameter-subdivision resolver and public `prepare` -/

set_option genInjectivity false in
/-- Internal outcome of resolving a parameter subinterval `[lo, hi]`. -/
private inductive SegmentResult (path : Laurent.Path) (lo hi : Rational) : Type 1 where
  /-- Subinterval completely resolved into a certified `CrossingInventory`. -/
  | resolved (inventory : CrossingInventory path lo hi)
  /-- Certified tangential unit-circle touch inside `(lo, hi)`. -/
  | tangent (time : Rational) (lo_lt : lo < time) (lt_hi : time < hi)
      (point : Canonical) (unit : point.normSq = 1)
      (vanishes : (path.symbol time).eval point = 0)
      (multiplicity : Nat) (mult_pos : 0 < multiplicity)
      (radial_zero : radialVelocity path path.shape.rawShift time point multiplicity = 0)
  /-- Budget exhausted with nonempty list of unresolved cells. -/
  | inconclusive (unresolved : List UnresolvedCell) (nonempty : unresolved ≠ [])

/-- Strict midpoint inequalities `lo < (lo + hi) / 2 < hi` whenever `lo < hi`. -/
private theorem midpoint_bounds {lo hi : Rational} (hLt : lo < hi) :
    lo < (lo + hi) / 2 ∧ (lo + hi) / 2 < hi := by
  have twoPos : (0 : Rational) < 2 := by decide
  constructor
  · apply (Field.lt_div_iff_pos twoPos).mpr
    have h := add_lt_add_left_direct hLt lo
    exact (show lo * 2 = lo + lo by ring1).trans_lt h
  · apply (Field.div_lt_iff_pos twoPos).mpr
    have h := add_lt_add_right_direct hLt hi
    exact h.trans_eq (by ring1)

/-- Append a nonempty list to any list yields a nonempty list. -/
private theorem append_ne_nil_left {α : Type} {xs ys : List α} (h : xs ≠ []) : xs ++ ys ≠ [] := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons _ _ => intro hEq; cases hEq

/-- Structurally recursive subinterval resolver on `searchDepth : Nat`. -/
private def resolveSegment (path : Laurent.Path) (circleDepth : Nat) :
    Nat → (lo hi : Rational) → lo < hi → SegmentResult path lo hi
  | 0, lo, hi, hLt =>
      match certifyUniform (reparamSubinterval path lo hi) circleDepth 0 with
      | some u => .resolved (.clear ⟨hLt, u⟩)
      | none => .inconclusive [⟨lo, hi, hLt⟩] (by intro h; cases h)
  | depth + 1, lo, hi, hLt =>
      match certifyUniform (reparamSubinterval path lo hi) circleDepth with
      | some u => .resolved (.clear ⟨hLt, u⟩)
      | none =>
          let mid := (lo + hi) / 2
          have hMid := midpoint_bounds hLt
          let handleContact (z₀ : Canonical) (unit : z₀.normSq = 1) (hZero : (path.symbol mid).eval z₀ = 0) :
              SegmentResult path lo hi :=
            match tryCertifyCrossing path lo hi mid hLt hMid.1 hMid.2 z₀ unit hZero circleDepth with
            | .certified ev => .resolved (.crossing ev)
            | .tangent t h1 h2 pt u hZ m mP hV => .tangent t h1 h2 pt u hZ m mP hV
            | .retry =>
                -- Narrow symmetrically around `mid` so `mid` remains strictly interior to `[qL, qR]`.
                let qL := (lo + mid) / 2
                let qR := (mid + hi) / 2
                have hQL := midpoint_bounds hMid.1
                have hQR := midpoint_bounds hMid.2
                have hQLR : qL < qR := hQL.2.trans hQR.1
                match checkEndpoint path qL circleDepth, checkEndpoint path qR circleDepth with
                | .clear epL, .clear epR =>
                    match resolveSegment path circleDepth depth lo qL hQL.1,
                          resolveSegment path circleDepth depth qL qR hQLR,
                          resolveSegment path circleDepth depth qR hi hQR.2 with
                    | .resolved i1, .resolved i2, .resolved i3 =>
                        .resolved (.join epL i1 (.join epR i2 i3))
                    | .tangent t h1 h2 pt u hZ m mP hV, _, _ =>
                        .tangent t h1 (h2.trans (hQLR.trans hQR.2)) pt u hZ m mP hV
                    | _, .tangent t h1 h2 pt u hZ m mP hV, _ =>
                        .tangent t (hQL.1.trans h1) (h2.trans hQR.2) pt u hZ m mP hV
                    | _, _, .tangent t h1 h2 pt u hZ m mP hV =>
                        .tangent t ((hQL.1.trans hQLR).trans h1) h2 pt u hZ m mP hV
                    | .inconclusive u1 h1, r2, r3 =>
                        let u2 := match r2 with | .inconclusive u _ => u | _ => []
                        let u3 := match r3 with | .inconclusive u _ => u | _ => []
                        .inconclusive (u1 ++ u2 ++ u3) (append_ne_nil_left (append_ne_nil_left h1))
                    | _, .inconclusive u2 h2, r3 =>
                        let u3 := match r3 with | .inconclusive u _ => u | _ => []
                        .inconclusive (u2 ++ u3) (append_ne_nil_left h2)
                    | _, _, .inconclusive u3 h3 => .inconclusive u3 h3
                | _, _ => .inconclusive [⟨lo, hi, hLt⟩] (by intro h; cases h)
          match findCircleZero path mid with
          | some ⟨z₀, unit, hZero⟩ => handleContact z₀ unit hZero
          | none =>
              match checkEndpoint path mid circleDepth with
              | .contact z₀ unit hZero => handleContact z₀ unit hZero
              | .clear midEp =>
                  match resolveSegment path circleDepth depth lo mid hMid.1,
                        resolveSegment path circleDepth depth mid hi hMid.2 with
                  | .resolved i1, .resolved i2 => .resolved (.join midEp i1 i2)
                  | .tangent t h1 h2 pt u hZ m mP hV, _ =>
                      .tangent t h1 (h2.trans hMid.2) pt u hZ m mP hV
                  | _, .tangent t h1 h2 pt u hZ m mP hV =>
                      .tangent t (hMid.1.trans h1) h2 pt u hZ m mP hV
                  | .inconclusive u1 h1, .inconclusive u2 _ =>
                      .inconclusive (u1 ++ u2) (append_ne_nil_left h1)
                  | .inconclusive u1 h1, _ => .inconclusive u1 h1
                  | _, .inconclusive u2 h2 => .inconclusive u2 h2
              | .inconclusive => .inconclusive [⟨lo, hi, hLt⟩] (by intro h; cases h)

/-- Prepare a complete certified boundary-crossing inventory and actual `Toeplitz.Comparison`
endpoint ledgers for `path` on `[0, 1]`. -/
def prepare (path : Laurent.Path) (req : CrossingRequest) : CrossingOutcome path :=
  match checkEndpoint path 0 req.circleDepth with
  | .contact pt unit hZero => .singularStart pt unit hZero
  | .inconclusive => .inconclusive [⟨0, 1, by decide⟩] (by intro h; cases h) req
  | .clear initEp =>
      match checkEndpoint path 1 req.circleDepth with
      | .contact pt unit hZero => .singularEnd pt unit hZero
      | .inconclusive => .inconclusive [⟨0, 1, by decide⟩] (by intro h; cases h) req
      | .clear termEp =>
          match resolveSegment path req.circleDepth req.searchDepth 0 1 (by decide) with
          | .resolved inv => .success initEp termEp inv
          | .tangent t h0 h1 pt unit hZ m mP hV => .obstructedTangent t h0 h1 pt unit hZ m mP hV
          | .inconclusive unres hNe => .inconclusive unres hNe req

/-- Prepare a certified boundary-crossing inventory on an arbitrary parameter interval `[a, b]`
by affine reparameterization onto `[0, 1]`. -/
def prepareOnInterval (path : Laurent.Path) (a b : Rational) (req : CrossingRequest) :
    CrossingOutcome (reparamSubinterval path a b) :=
  prepare (reparamSubinterval path a b) req

/-! ## Isolated higher-order crossing and tangency preparation (`prepareIsolated`) -/

set_option genInjectivity false in
/-- Typed outcome of `prepareIsolated` allowing arbitrary finite-order isolated unit-circle
crossings and even-order tangencies. -/
inductive IsolatedCrossingOutcome (path : Laurent.Path) : Type 1 where
  /-- Complete certified isolated higher-order crossing inventory with endpoint ledgers. -/
  | success (initial : EndpointLedger path 0) (terminal : EndpointLedger path 1)
      (inventory : IsolatedCrossingInventory path 0 1)
  /-- Exact unit-circle zero at the starting endpoint `t = 0`. -/
  | singularStart (point : Canonical) (unit : point.normSq = 1)
      (vanishes : (path.symbol 0).eval point = 0)
  /-- Exact unit-circle zero at the terminal endpoint `t = 1`. -/
  | singularEnd (point : Canonical) (unit : point.normSq = 1)
      (vanishes : (path.symbol 1).eval point = 0)
  /-- Finite budgets exhausted; retains all unresolved parameter cells and the original request. -/
  | inconclusive (unresolved : List UnresolvedCell) (nonempty : unresolved ≠ [])
      (request : CrossingRequest)

constructive_injectivity IsolatedCrossingOutcome

/-- Halve a valid rational annulus width `0 < δ < 1`. -/
private def halveWidth (w : { δ : Rational // 0 < δ ∧ δ < 1 }) : { δ : Rational // 0 < δ ∧ δ < 1 } :=
  ⟨w.1 / 2,
    Field.div_pos_direct w.2.1 (by decide : (0 : Rational) < 2),
    (Field.div_lt_iff_pos (by decide : (0 : Rational) < 2)).mpr
      (w.2.2.trans (by decide : (1 : Rational) < 1 * 2))⟩

/-- Extended rational annulus widths down to `1/128` for higher-order crossings and tangencies. -/
private def higherOrderAnnulusWidths : List { δ : Rational // 0 < δ ∧ δ < 1 } :=
  let d2 : { δ : Rational // 0 < δ ∧ δ < 1 } := ⟨(1 : Rational) / 2, by decide, by decide⟩
  let d4 := halveWidth d2
  let d8 := halveWidth d4
  let d16 := halveWidth d8
  let d32 := halveWidth d16
  let d64 := halveWidth d32
  let d128 := halveWidth d64
  [d2, d4, d8, d16, d32, d64, d128]

/-- Try rational annulus widths `δ` to certify a `HigherOrderEvent` on `[lo, hi]`. -/
private def tryAnnulusWidthsHigher (path : Laurent.Path) (lo hi mid : Rational)
    (hOrd : lo < hi) (hLoMid : lo < mid) (hMidHi : mid < hi)
    (z₀ : Canonical) (unit : z₀.normSq = 1) (hZero : (path.symbol mid).eval z₀ = 0)
    (m : Nat) (mPos : 0 < m) (cofactor : CoefficientPolynomial)
    (hFac : ∀ z, ((path.symbol mid).polynomialize path.shape.rawShift).eval z =
      (z - z₀) ^ m * cofactor.eval z)
    (hCofNe : cofactor.eval z₀ ≠ 0)
    (order : Nat) (orderPos : 0 < order) (coeff : Rational) (coeffNe : coeff ≠ 0)
    (beh : HigherOrderBehavior) (behEq : beh = classifyRadialJet order coeff)
    (circleDepth : Nat) :
    List { δ : Rational // 0 < δ ∧ δ < 1 } → Option (HigherOrderEvent path lo hi)
  | [] => none
  | ⟨δ, hδPos, hδLt1⟩ :: rest =>
      let rIn : Rational := 1 - δ
      let rOut : Rational := 1 + δ
      have rInPos : 0 < rIn := sub_pos_direct hδLt1
      have rInLt1 : rIn < 1 := by
        have h := add_lt_add_left_direct (neg_lt_neg_direct hδPos) (1 : Rational)
        have eq1 : (1 : Rational) + -δ = rIn := by dsimp only [rIn]; ring1
        have eq2 : (1 : Rational) + -0 = 1 := by ring1
        rwa [eq1, eq2] at h
      have oneLtROut : 1 < rOut := by
        have h := add_lt_add_left_direct hδPos (1 : Rational)
        rwa [add_zero] at h
      let shift := path.shape.rawShift
      let subPath := reparamSubinterval path lo hi
      let pL := (path.symbol lo).polynomialize shift
      let pM := (path.symbol mid).polynomialize shift
      let pR := (path.symbol hi).polynomialize shift
      let isBoundaryClear (poly : CoefficientPolynomial) : Bool :=
        match (Boundary.Attempt.prepare poly circleDepth).check with
        | .clear _ => true
        | _ => false
      let retry := tryAnnulusWidthsHigher path lo hi mid hOrd hLoMid hMidHi z₀ unit hZero
        m mPos cofactor hFac hCofNe order orderPos coeff coeffNe beh behEq circleDepth rest
      -- Fast 1-ms filter: verify both annulus boundaries clear at `lo`, `mid`, `hi` with matching raw windings.
      if isBoundaryClear (scalePoly rIn pL) = true then
        if isBoundaryClear (scalePoly rOut pL) = true then
          if isBoundaryClear (scalePoly rIn pM) = true then
            if isBoundaryClear (scalePoly rOut pM) = true then
              if isBoundaryClear (scalePoly rIn pR) = true then
                if isBoundaryClear (scalePoly rOut pR) = true then
                  let rawInL := Winding.Circle.raw (Boundary.Substitutions.prepare (scalePoly rIn pL))
                  let rawOutL := Winding.Circle.raw (Boundary.Substitutions.prepare (scalePoly rOut pL))
                  let rawInM := Winding.Circle.raw (Boundary.Substitutions.prepare (scalePoly rIn pM))
                  let rawOutM := Winding.Circle.raw (Boundary.Substitutions.prepare (scalePoly rOut pM))
                  let rawInR := Winding.Circle.raw (Boundary.Substitutions.prepare (scalePoly rIn pR))
                  let rawOutR := Winding.Circle.raw (Boundary.Substitutions.prepare (scalePoly rOut pR))
                  let rawDiff : Int := rawOutL - rawInL
                  if hDiff : rawDiff = 4 * (m : Int) then
                    if rawInL = rawInM then
                      if rawOutL = rawOutM then
                        if rawInL = rawInR then
                          if rawOutL = rawOutR then
            match beh, behEq with
            | .insideToOutside, hBeh =>
                match certifyUniform (radialPath pL 1 rOut) circleDepth,
                      certifyUniform (radialPath pR rIn 1) circleDepth with
                | some uRadL, some uRadR =>
                    match certifyUniform (scalePath subPath shift rIn) circleDepth,
                          certifyUniform (scalePath subPath shift rOut) circleDepth with
                    | some uIn, some uOut =>
                        some
                          { proper := hOrd, time := mid, lo_lt_time := hLoMid, time_lt_hi := hMidHi
                            point := z₀, point_unit := unit, vanishes := hZero
                            multiplicity := m, mult_pos := mPos, cofactor, factorization := hFac
                            cofactor_ne_zero := hCofNe, crossingOrder := order, order_pos := orderPos
                            radialCoeff := coeff, radialCoeff_ne := coeffNe, behavior := .insideToOutside
                            behavior_eq := hBeh, innerRadius := rIn, outerRadius := rOut
                            inner_pos := rInPos, inner_lt_one := rInLt1, one_lt_outer := oneLtROut
                            innerUniform := uIn, outerUniform := uOut
                            radialLeft := uRadL, radialRight := uRadR, annulus_raw_diff := hDiff }
                    | _, _ => retry
                | _, _ => retry
            | .outsideToInside, hBeh =>
                match certifyUniform (radialPath pL rIn 1) circleDepth,
                      certifyUniform (radialPath pR 1 rOut) circleDepth with
                | some uRadL, some uRadR =>
                    match certifyUniform (scalePath subPath shift rIn) circleDepth,
                          certifyUniform (scalePath subPath shift rOut) circleDepth with
                    | some uIn, some uOut =>
                        some
                          { proper := hOrd, time := mid, lo_lt_time := hLoMid, time_lt_hi := hMidHi
                            point := z₀, point_unit := unit, vanishes := hZero
                            multiplicity := m, mult_pos := mPos, cofactor, factorization := hFac
                            cofactor_ne_zero := hCofNe, crossingOrder := order, order_pos := orderPos
                            radialCoeff := coeff, radialCoeff_ne := coeffNe, behavior := .outsideToInside
                            behavior_eq := hBeh, innerRadius := rIn, outerRadius := rOut
                            inner_pos := rInPos, inner_lt_one := rInLt1, one_lt_outer := oneLtROut
                            innerUniform := uIn, outerUniform := uOut
                            radialLeft := uRadL, radialRight := uRadR, annulus_raw_diff := hDiff }
                    | _, _ => retry
                | _, _ => retry
            | .innerTangency, hBeh =>
                match certifyUniform (radialPath pL 1 rOut) circleDepth,
                      certifyUniform (radialPath pR 1 rOut) circleDepth with
                | some uRadL, some uRadR =>
                    match certifyUniform (scalePath subPath shift rIn) circleDepth,
                          certifyUniform (scalePath subPath shift rOut) circleDepth with
                    | some uIn, some uOut =>
                        some
                          { proper := hOrd, time := mid, lo_lt_time := hLoMid, time_lt_hi := hMidHi
                            point := z₀, point_unit := unit, vanishes := hZero
                            multiplicity := m, mult_pos := mPos, cofactor, factorization := hFac
                            cofactor_ne_zero := hCofNe, crossingOrder := order, order_pos := orderPos
                            radialCoeff := coeff, radialCoeff_ne := coeffNe, behavior := .innerTangency
                            behavior_eq := hBeh, innerRadius := rIn, outerRadius := rOut
                            inner_pos := rInPos, inner_lt_one := rInLt1, one_lt_outer := oneLtROut
                            innerUniform := uIn, outerUniform := uOut
                            radialLeft := uRadL, radialRight := uRadR, annulus_raw_diff := hDiff }
                    | _, _ => retry
                | _, _ => retry
            | .outerTangency, hBeh =>
                match certifyUniform (radialPath pL rIn 1) circleDepth,
                      certifyUniform (radialPath pR rIn 1) circleDepth with
                | some uRadL, some uRadR =>
                    match certifyUniform (scalePath subPath shift rIn) circleDepth,
                          certifyUniform (scalePath subPath shift rOut) circleDepth with
                    | some uIn, some uOut =>
                        some
                          { proper := hOrd, time := mid, lo_lt_time := hLoMid, time_lt_hi := hMidHi
                            point := z₀, point_unit := unit, vanishes := hZero
                            multiplicity := m, mult_pos := mPos, cofactor, factorization := hFac
                            cofactor_ne_zero := hCofNe, crossingOrder := order, order_pos := orderPos
                            radialCoeff := coeff, radialCoeff_ne := coeffNe, behavior := .outerTangency
                            behavior_eq := hBeh, innerRadius := rIn, outerRadius := rOut
                            inner_pos := rInPos, inner_lt_one := rInLt1, one_lt_outer := oneLtROut
                            innerUniform := uIn, outerUniform := uOut
                            radialLeft := uRadL, radialRight := uRadR, annulus_raw_diff := hDiff }
                    | _, _ => retry
                | _, _ => retry
                          else retry
                        else retry
                      else retry
                    else retry
                  else retry
                else retry
              else retry
            else retry
          else retry
        else retry
      else retry

/-- Attempt to classify and certify a detected unit-circle zero `(mid, z₀)` of arbitrary finite radial order. -/
private def tryCertifyIsolated (path : Laurent.Path) (lo hi mid : Rational)
    (hOrd : lo < hi) (hLoMid : lo < mid) (hMidHi : mid < hi)
    (z₀ : Canonical) (unit : z₀.normSq = 1) (hZero : (path.symbol mid).eval z₀ = 0)
    (circleDepth maxOrder : Nat) : Option (HigherOrderEvent path lo hi) :=
  let shift := path.shape.rawShift
  let pMid := (path.symbol mid).polynomialize shift
  let factored := factorAtRoot pMid z₀
  let m := factored.1
  let cofactor := factored.2
  if hMPos : 0 < m then
    if hCofNe : cofactor.eval z₀ ≠ 0 then
      let hFac := eval_factorAtRoot pMid z₀
      match peelRadialOrder path shift mid z₀ m maxOrder with
      | none => none
      | some (order, coeff) =>
          if hOrdPos : 0 < order then
            if hCoeffNe : coeff ≠ 0 then
              tryAnnulusWidthsHigher path lo hi mid hOrd hLoMid hMidHi z₀ unit hZero
                m hMPos cofactor hFac hCofNe order hOrdPos coeff hCoeffNe
                (classifyRadialJet order coeff) rfl circleDepth higherOrderAnnulusWidths
            else none
          else none
    else none
  else none

set_option genInjectivity false in
/-- Internal outcome of resolving a parameter subinterval `[lo, hi]` with higher-order peeling. -/
private inductive IsolatedSegmentResult (path : Laurent.Path) (lo hi : Rational) : Type 1 where
  /-- Subinterval completely resolved into an `IsolatedCrossingInventory`. -/
  | resolved (inventory : IsolatedCrossingInventory path lo hi)
  /-- Budget exhausted with nonempty list of unresolved cells. -/
  | inconclusive (unresolved : List UnresolvedCell) (nonempty : unresolved ≠ [])

/-- Structurally recursive subinterval resolver for `prepareIsolated` on `searchDepth : Nat`. -/
private def resolveIsolatedSegment (path : Laurent.Path) (circleDepth maxOrder : Nat) :
    Nat → (lo hi : Rational) → lo < hi → IsolatedSegmentResult path lo hi
  | 0, lo, hi, hLt =>
      match certifyUniform (reparamSubinterval path lo hi) circleDepth 0 with
      | some u => .resolved (.clear ⟨hLt, u⟩)
      | none => .inconclusive [⟨lo, hi, hLt⟩] (by intro h; cases h)
  | depth + 1, lo, hi, hLt =>
      let mid := (lo + hi) / 2
      have hMid := midpoint_bounds hLt
      let handleContact (z₀ : Canonical) (unit : z₀.normSq = 1) (hZero : (path.symbol mid).eval z₀ = 0) :
          IsolatedSegmentResult path lo hi :=
        match tryCertifyIsolated path lo hi mid hLt hMid.1 hMid.2 z₀ unit hZero circleDepth maxOrder with
        | some ev => .resolved (.event ev)
        | none =>
            let qL := (lo + mid) / 2
            let qR := (mid + hi) / 2
            have hQL := midpoint_bounds hMid.1
            have hQR := midpoint_bounds hMid.2
            have hQLR : qL < qR := hQL.2.trans hQR.1
            match checkEndpoint path qL circleDepth, checkEndpoint path qR circleDepth with
            | .clear epL, .clear epR =>
                match resolveIsolatedSegment path circleDepth maxOrder depth lo qL hQL.1,
                      resolveIsolatedSegment path circleDepth maxOrder depth qL qR hQLR,
                      resolveIsolatedSegment path circleDepth maxOrder depth qR hi hQR.2 with
                | .resolved i1, .resolved i2, .resolved i3 =>
                    .resolved (.join epL i1 (.join epR i2 i3))
                | .inconclusive u1 h1, r2, r3 =>
                    let u2 := match r2 with | .inconclusive u _ => u | _ => []
                    let u3 := match r3 with | .inconclusive u _ => u | _ => []
                    .inconclusive (u1 ++ u2 ++ u3) (append_ne_nil_left (append_ne_nil_left h1))
                | _, .inconclusive u2 h2, r3 =>
                    let u3 := match r3 with | .inconclusive u _ => u | _ => []
                    .inconclusive (u2 ++ u3) (append_ne_nil_left h2)
                | _, _, .inconclusive u3 h3 => .inconclusive u3 h3
            | _, _ => .inconclusive [⟨lo, hi, hLt⟩] (by intro h; cases h)
      match findCircleZero path mid with
      | some ⟨z₀, unit, hZero⟩ => handleContact z₀ unit hZero
      | none =>
          match certifyUniform (reparamSubinterval path lo hi) circleDepth 2 with
          | some u => .resolved (.clear ⟨hLt, u⟩)
          | none =>
              match checkEndpoint path mid circleDepth with
              | .contact z₀ unit hZero => handleContact z₀ unit hZero
              | .clear midEp =>
                  match resolveIsolatedSegment path circleDepth maxOrder depth lo mid hMid.1,
                        resolveIsolatedSegment path circleDepth maxOrder depth mid hi hMid.2 with
                  | .resolved i1, .resolved i2 => .resolved (.join midEp i1 i2)
                  | .inconclusive u1 h1, .inconclusive u2 _ =>
                      .inconclusive (u1 ++ u2) (append_ne_nil_left h1)
                  | .inconclusive u1 h1, _ => .inconclusive u1 h1
                  | _, .inconclusive u2 h2 => .inconclusive u2 h2
              | .inconclusive => .inconclusive [⟨lo, hi, hLt⟩] (by intro h; cases h)

/-- Prepare a complete certified isolated higher-order boundary-crossing inventory on `[0, 1]`,
peeling radial crossing orders up to `maxOrder` (default `8`) to handle even-order tangencies
and odd-order inflections alongside transverse crossings. -/
def prepareIsolated (path : Laurent.Path) (req : CrossingRequest) (maxOrder : Nat := 8) :
    IsolatedCrossingOutcome path :=
  match checkEndpoint path 0 req.circleDepth with
  | .contact pt unit hZero => .singularStart pt unit hZero
  | .inconclusive => .inconclusive [⟨0, 1, by decide⟩] (by intro h; cases h) req
  | .clear initEp =>
      match checkEndpoint path 1 req.circleDepth with
      | .contact pt unit hZero => .singularEnd pt unit hZero
      | .inconclusive => .inconclusive [⟨0, 1, by decide⟩] (by intro h; cases h) req
      | .clear termEp =>
          match resolveIsolatedSegment path req.circleDepth maxOrder req.searchDepth 0 1 (by decide) with
          | .resolved inv => .success initEp termEp inv
          | .inconclusive unres hNe => .inconclusive unres hNe req

/-- Prepare a certified isolated higher-order boundary-crossing inventory on `[a, b]` by affine
reparameterization onto `[0, 1]`. -/
def prepareIsolatedOnInterval (path : Laurent.Path) (a b : Rational)
    (req : CrossingRequest) (maxOrder : Nat := 8) :
    IsolatedCrossingOutcome (reparamSubinterval path a b) :=
  prepareIsolated (reparamSubinterval path a b) req maxOrder

end Purelib.Polynomial.Laurent.Crossing
