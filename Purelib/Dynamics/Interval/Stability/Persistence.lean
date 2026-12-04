module

public import Purelib.Dynamics.Interval.PolyIVT
public import Purelib.Dynamics.Interval.ReturnSite
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.RootIsolation.Real.SlopeHorner
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Dense.Rational.Bounds.Taylor
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Quantitative perturbation persistence for simple periodic orbits

Given a rational polynomial `P`, a period `n > 0`, and a rational bracket
`[u, v]` on which `Q_n = P^[n] - X` changes sign strictly with uniform nonzero
derivative `|Q_n'| ≥ c > 0` (certifying a unique simple periodic root `x_0`),
any perturbed rational polynomial `P̃` whose return polynomial `Q̃_n = P̃^[n] - X`
stays within the explicit endpoint margin `m = min(|Q_n(u)|, |Q_n(v)|)` and
derivative margin `c / 2` on `[u, v]` preserves:
1. Strict opposite endpoint signs of `Q̃_n` on `[u, v]`,
2. Strict monotonicity of `Q̃_n` (`|Q̃_n'| ≥ c / 2 > 0`) on `[u, v]`,
3. A constructively isolated, unique real periodic point `x̃_0 ∈ (u, v)` of `P̃`
   satisfying `P̃^[n](x̃_0) ≃ x̃_0` with the same derivative sign (non-degenerate).
-/

public section
namespace Purelib.Dynamics.Interval.Stability

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Name.Coherent.RealProjection (source equivalent source_sample_im)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Dynamics.Interval.EndpointCover

/-- Exact real channel at a rational coordinate. -/
@[expose] def ratChan (q : Rational) : CoherentNamed :=
  Coherence.exact (realPoint q)

/-- Exact rational algebraic owner at a rational coordinate. -/
private def ratOwn (q : Rational) : Sidecar (ratChan q) :=
  Sidecar.ofRational (RationalSidecar.exact (realPoint q))

/-- Operational realness of a rational channel. -/
private def ratReal (q : Rational) : NamedEquivalent (ratChan q).name (ratChan q).conj.name := by
  have same : Canonical.conj (realPoint q) = realPoint q := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Rational) = 0; decide
  exact (same ▸ CoherentNamed.conj_exact (realPoint q)).symm

/-- Strict real-coordinate order between two rational channels. -/
private def ratStrict {a b : Rational} (hLt : a < b) : Strict (ratChan a) (ratChan b) :=
  { firstState := ()
    firstPersists := fun h => h
    secondState := ()
    secondPersists := fun h => h
    gap := b - a
    positive := sub_pos_direct hLt
    lower := fun hx hy => by
      have hx' : _ = realPoint a := hx
      have hy' : _ = realPoint b := hy
      rw [hx', hy']
      exact le_refl (b - a) }

/-- Horner evaluation of `gaussianPolynomial P` at `ratChan q` agrees with `ratChan (P.eval q)`. -/
private def ratHornerEval (p : Basic.CoordinatePolynomial) (q : Rational) :
    NamedEquivalent (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial p) (ratChan q)).name
      (ratChan (p.eval q)).name := by
  have hEv : (Map.Gaussian.gaussianPolynomial p).eval (realPoint q) = realPoint (p.eval q) := by
    change (Map.Gaussian.gaussianPolynomial p).eval (Gaussian.Cast.CoordinateTaylor.ofCoordinate q) =
      Gaussian.Cast.CoordinateTaylor.ofCoordinate (p.eval q)
    exact Map.Gaussian.eval_gaussianPolynomial p q
  have actual := Horner.polynomialEval_exact (Map.Gaussian.gaussianPolynomial p) (realPoint q)
  rw [hEv] at actual
  exact actual

set_option genInjectivity false in
/-- A certified non-degenerate monotone return bracket `[u, v]` for `Q_n = P^[n] - X`,
witnessing strict opposite endpoint signs (margin `m > 0`) and uniform nonzero derivative
(`|Q_n'(x)| ≥ slopeFloor > 0` for all rational `x ∈ [u, v]`). -/
structure MonotoneReturnBracket (polynomial : CoefficientPolynomial) (n : Nat) where
  /-- Rational bracket `[u, v]` with `u < v`. -/
  bracket : Interval.Bounds
  /-- Strict bracket width `u < v`. -/
  strict : bracket.lower < bracket.upper
  /-- Positive endpoint-value margin `m > 0`. -/
  margin : Rational
  /-- Positivity of `margin`. -/
  marginPos : 0 < margin
  /-- Positive uniform derivative lower bound `c > 0` on `[u, v]`. -/
  slopeFloor : Rational
  /-- Positivity of `slopeFloor`. -/
  slopeFloorPos : 0 < slopeFloor
  /-- Orientation: `true` for increasing (`Q_n(u) ≤ -m`, `m ≤ Q_n(v)`, `c ≤ Q_n'`),
  `false` for decreasing (`m ≤ Q_n(u)`, `Q_n(v) ≤ -m`, `Q_n' ≤ -c`). -/
  increasing : Bool
  /-- Endpoint margin certificate for `Q_n = (returnTable polynomial n).dense`. -/
  endpointMargin :
    let q := (returnTable polynomial n).dense
    if increasing then
      q.eval bracket.lower ≤ -margin ∧ margin ≤ q.eval bracket.upper
    else
      margin ≤ q.eval bracket.lower ∧ q.eval bracket.upper ≤ -margin
  /-- Uniform derivative clearance on `[u, v]`. -/
  slopeClearance :
    let dq := Derivative.derivative (returnTable polynomial n).dense
    ∀ x : Rational, bracket.Contains x →
      if increasing then slopeFloor ≤ dq.eval x else dq.eval x ≤ -slopeFloor

constructive_injectivity MonotoneReturnBracket

set_option genInjectivity false in
/-- Certified persisted periodic point of a perturbed polynomial `P̃` inside the same
rational bracket `[u, v]`, retaining the preserved monotone bracket, isolated return site,
return equivalence `P̃^[n](x̃) ≃ x̃`, and preserved derivative clearance `≥ slopeFloor / 2`. -/
structure PersistedOrbit (perturbed : CoefficientPolynomial) (n : Nat)
    (sourceBracket : Interval.Bounds) (increasing : Bool) (halfSlope : Rational) : Type 2 where
  /-- The preserved monotone bracket for `P̃` on the same `[u, v]` with half the slope floor. -/
  preserved : MonotoneReturnBracket perturbed n
  /-- Same underlying rational bracket. -/
  bracket_eq : preserved.bracket = sourceBracket
  /-- Same orientation (`increasing`). -/
  increasing_eq : preserved.increasing = increasing
  /-- Preserved slope floor equals `halfSlope`. -/
  slopeFloor_eq : preserved.slopeFloor = halfSlope
  /-- The persisted periodic channel `x̃ ∈ (u, v)`. -/
  channel : CoherentNamed
  /-- Operational realness of `x̃`. -/
  real : NamedEquivalent channel.name channel.conj.name
  /-- Strict lower bound `u < x̃`. -/
  lowerStrict : Strict (ratChan sourceBracket.lower) channel
  /-- Strict upper bound `x̃ < v`. -/
  upperStrict : Strict channel (ratChan sourceBracket.upper)
  /-- Operational `Q̃_n`-zero identity `Q̃_n(x̃) ≃ 0`. -/
  returnZero : NamedEquivalent
    (Horner.polynomialEval (returnTable perturbed n).gaussian channel).name
    (Coherence.exact 0).name
  /-- Quantitative residual certifying `x̃` as an algebraic root of `Q̃_n`. -/
  residual : Polynomial.Approximation.Gaussian.Residual (returnTable perturbed n).gaussian channel

constructive_injectivity PersistedOrbit

/-- Construct a unique persisted periodic point inside a `MonotoneReturnBracket` via `PolyIVT`. -/
def MonotoneReturnBracket.realize {polynomial : CoefficientPolynomial} {n : Nat}
    (b : MonotoneReturnBracket polynomial n) :
    PersistedOrbit polynomial n b.bracket b.increasing b.slopeFloor := by
  let table := returnTable polynomial n
  let q := table.dense
  have hGauss : Map.Gaussian.gaussianPolynomial q = table.gaussian := table.gaussian_eq.symm
  have hNegMargin : -b.margin < 0 := by
    have h := neg_lt_neg_direct b.marginPos
    have e : -(0 : Rational) = 0 := by decide
    rwa [e] at h
  have hSigns :
      (Strict (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial q) (ratChan b.bracket.lower))
          (Coherence.exact 0) ×
       Strict (Coherence.exact 0)
          (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial q) (ratChan b.bracket.upper))) ⊕
      (Strict (Coherence.exact 0)
          (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial q) (ratChan b.bracket.lower)) ×
       Strict (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial q) (ratChan b.bracket.upper))
          (Coherence.exact 0)) := by
    cases hInc : b.increasing with
    | true =>
      have hM := b.endpointMargin
      rw [hInc] at hM
      have hLo : q.eval b.bracket.lower < 0 := hM.1.trans_lt hNegMargin
      have hHi : 0 < q.eval b.bracket.upper := b.marginPos.trans_le hM.2
      have sLo : Strict (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial q) (ratChan b.bracket.lower))
          (Coherence.exact 0) :=
        ((ratStrict hLo).replaceFirst (ratHornerEval q b.bracket.lower).symm).2.val
      have sHi : Strict (Coherence.exact 0)
          (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial q) (ratChan b.bracket.upper)) :=
        ((ratStrict hHi).replaceSecond (ratHornerEval q b.bracket.upper).symm).2.val
      exact .inl ⟨sLo, sHi⟩
    | false =>
      have hM := b.endpointMargin
      rw [hInc] at hM
      have hLo : 0 < q.eval b.bracket.lower := b.marginPos.trans_le hM.1
      have hHi : q.eval b.bracket.upper < 0 := hM.2.trans_lt hNegMargin
      have sLo : Strict (Coherence.exact 0)
          (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial q) (ratChan b.bracket.lower)) :=
        ((ratStrict hLo).replaceSecond (ratHornerEval q b.bracket.lower).symm).2.val
      have sHi : Strict (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial q) (ratChan b.bracket.upper))
          (Coherence.exact 0) :=
        ((ratStrict hHi).replaceFirst (ratHornerEval q b.bracket.upper).symm).2.val
      exact .inr ⟨sLo, sHi⟩
  let ivt := PolyIVT.rootOfSignChange q (ratReal b.bracket.lower) (ratReal b.bracket.upper)
    (ratStrict b.strict) hSigns
  exact
    { preserved := b
      bracket_eq := rfl
      increasing_eq := rfl
      slopeFloor_eq := rfl
      channel := ivt.root
      real := ivt.rootReal
      lowerStrict := ivt.lowerStrict
      upperStrict := ivt.upperStrict
      returnZero := hGauss ▸ ivt.imageEq
      residual := hGauss ▸ ivt.residual }

/-- **Perturbation persistence theorem:** Any perturbed polynomial `P̃` whose return polynomial
`Q̃_n` stays within `margin / 2` of `Q_n` at the bracket endpoints and whose derivative `Q̃_n'`
stays within `slopeFloor / 2` of `Q_n'` on `[u, v]` preserves the monotone return bracket and
admits a constructively isolated periodic root `x̃ ∈ (u, v)` with the same orientation. -/
def persistUnderPerturbation {polynomial perturbed : CoefficientPolynomial} {n : Nat}
    (b : MonotoneReturnBracket polynomial n)
    (endpointClose :
      -(b.margin / 2) ≤ (returnTable perturbed n).dense.eval b.bracket.lower -
          (returnTable polynomial n).dense.eval b.bracket.lower ∧
      (returnTable perturbed n).dense.eval b.bracket.lower -
          (returnTable polynomial n).dense.eval b.bracket.lower ≤ b.margin / 2 ∧
      -(b.margin / 2) ≤ (returnTable perturbed n).dense.eval b.bracket.upper -
          (returnTable polynomial n).dense.eval b.bracket.upper ∧
      (returnTable perturbed n).dense.eval b.bracket.upper -
          (returnTable polynomial n).dense.eval b.bracket.upper ≤ b.margin / 2)
    (slopeClose :
      ∀ x : Rational, b.bracket.Contains x →
        -(b.slopeFloor / 2) ≤ (Derivative.derivative (returnTable perturbed n).dense).eval x -
            (Derivative.derivative (returnTable polynomial n).dense).eval x ∧
        (Derivative.derivative (returnTable perturbed n).dense).eval x -
            (Derivative.derivative (returnTable polynomial n).dense).eval x ≤ b.slopeFloor / 2) :
    PersistedOrbit perturbed n b.bracket b.increasing (b.slopeFloor / 2) := by
  have pos2 : (0 : Rational) < 2 := by decide
  have halfMarginPos : 0 < b.margin / 2 := div_pos_direct b.marginPos pos2
  have halfSlopePos : 0 < b.slopeFloor / 2 := div_pos_direct b.slopeFloorPos pos2
  have halfAdd : ∀ r : Rational, r / 2 + r / 2 = r := fun r => by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
    calc r * (2 : Rational)⁻¹ + r * (2 : Rational)⁻¹ = r * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring1
      _ = r * 1 := by rw [h2]
      _ = r := by ring1
  let b' : MonotoneReturnBracket perturbed n :=
    { bracket := b.bracket
      strict := b.strict
      margin := b.margin / 2
      marginPos := halfMarginPos
      slopeFloor := b.slopeFloor / 2
      slopeFloorPos := halfSlopePos
      increasing := b.increasing
      endpointMargin := by
        dsimp only
        cases hInc : b.increasing with
        | true =>
          have hM := b.endpointMargin
          rw [hInc] at hM
          constructor
          · have h1 := add_le_add_direct hM.1 endpointClose.2.1
            have eL : (returnTable polynomial n).dense.eval b.bracket.lower +
                ((returnTable perturbed n).dense.eval b.bracket.lower -
                  (returnTable polynomial n).dense.eval b.bracket.lower) =
                (returnTable perturbed n).dense.eval b.bracket.lower := by ring1
            have eR : -b.margin + b.margin / 2 = -(b.margin / 2) := by
              have h := halfAdd b.margin
              calc -b.margin + b.margin / 2 = -(b.margin / 2 + b.margin / 2) + b.margin / 2 := by rw [h]
                _ = -(b.margin / 2) := by ring1
            rwa [eL, eR] at h1
          · have h2 := add_le_add_direct hM.2 endpointClose.2.2.1
            have eL : b.margin + -(b.margin / 2) = b.margin / 2 := by
              have h := halfAdd b.margin
              calc b.margin + -(b.margin / 2) = (b.margin / 2 + b.margin / 2) + -(b.margin / 2) := by rw [h]
                _ = b.margin / 2 := by ring1
            have eR : (returnTable polynomial n).dense.eval b.bracket.upper +
                ((returnTable perturbed n).dense.eval b.bracket.upper -
                  (returnTable polynomial n).dense.eval b.bracket.upper) =
                (returnTable perturbed n).dense.eval b.bracket.upper := by ring1
            rwa [eL, eR] at h2
        | false =>
          have hM := b.endpointMargin
          rw [hInc] at hM
          constructor
          · have h1 := add_le_add_direct hM.1 endpointClose.1
            have eL : b.margin + -(b.margin / 2) = b.margin / 2 := by
              have h := halfAdd b.margin
              calc b.margin + -(b.margin / 2) = (b.margin / 2 + b.margin / 2) + -(b.margin / 2) := by rw [h]
                _ = b.margin / 2 := by ring1
            have eR : (returnTable polynomial n).dense.eval b.bracket.lower +
                ((returnTable perturbed n).dense.eval b.bracket.lower -
                  (returnTable polynomial n).dense.eval b.bracket.lower) =
                (returnTable perturbed n).dense.eval b.bracket.lower := by ring1
            rwa [eL, eR] at h1
          · have h2 := add_le_add_direct hM.2 endpointClose.2.2.2
            have eL : (returnTable polynomial n).dense.eval b.bracket.upper +
                ((returnTable perturbed n).dense.eval b.bracket.upper -
                  (returnTable polynomial n).dense.eval b.bracket.upper) =
                (returnTable perturbed n).dense.eval b.bracket.upper := by ring1
            have eR : -b.margin + b.margin / 2 = -(b.margin / 2) := by
              have h := halfAdd b.margin
              calc -b.margin + b.margin / 2 = -(b.margin / 2 + b.margin / 2) + b.margin / 2 := by rw [h]
                _ = -(b.margin / 2) := by ring1
            rwa [eL, eR] at h2
      slopeClearance := fun x hx => by
        have hC := slopeClose x hx
        have hS := b.slopeClearance x hx
        cases hInc : b.increasing with
        | true =>
          rw [hInc] at hS
          have h1 := add_le_add_direct hS hC.1
          have eL : b.slopeFloor + -(b.slopeFloor / 2) = b.slopeFloor / 2 := by
            have h := halfAdd b.slopeFloor
            calc b.slopeFloor + -(b.slopeFloor / 2) =
                (b.slopeFloor / 2 + b.slopeFloor / 2) + -(b.slopeFloor / 2) := by rw [h]
              _ = b.slopeFloor / 2 := by ring1
          have eR : (Derivative.derivative (returnTable polynomial n).dense).eval x +
              ((Derivative.derivative (returnTable perturbed n).dense).eval x -
                (Derivative.derivative (returnTable polynomial n).dense).eval x) =
              (Derivative.derivative (returnTable perturbed n).dense).eval x := by ring1
          rwa [eL, eR] at h1
        | false =>
          rw [hInc] at hS
          have h1 := add_le_add_direct hS hC.2
          have eL : (Derivative.derivative (returnTable polynomial n).dense).eval x +
              ((Derivative.derivative (returnTable perturbed n).dense).eval x -
                (Derivative.derivative (returnTable polynomial n).dense).eval x) =
              (Derivative.derivative (returnTable perturbed n).dense).eval x := by ring1
          have eR : -b.slopeFloor + b.slopeFloor / 2 = -(b.slopeFloor / 2) := by
            have h := halfAdd b.slopeFloor
            calc -b.slopeFloor + b.slopeFloor / 2 =
                -(b.slopeFloor / 2 + b.slopeFloor / 2) + b.slopeFloor / 2 := by rw [h]
              _ = -(b.slopeFloor / 2) := by ring1
          rwa [eL, eR] at h1 }
  exact b'.realize

/-! ### Exact periodic return and constructive uniqueness inside a monotone return bracket -/

private theorem nat_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  split
  · assumption
  · exact Nat.le_refl a

private theorem nat_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  split
  · exact Nat.le_refl b
  · omega0

/-- Finite midpoint subdivision removing a one-sided quadratic remainder on `[first, last]`. -/
private theorem increment_at_depth (val : Rational → Rational) (first last bound rem : Rational)
    (hRem : 0 ≤ rem)
    (hLoc : ∀ x y : Rational, first ≤ x → x ≤ y → y ≤ last →
      val y - val x ≤ bound * (y - x) + rem * (y - x) ^ 2)
    (depth : Nat) {x y : Rational} (hLo : first ≤ x) (hXY : x ≤ y) (hHi : y ≤ last) :
    val y - val x ≤ bound * (y - x) + rem * (2 / 3 : Rational) ^ depth * (y - x) ^ 2 := by
  induction depth generalizing x y with
  | zero =>
    rw [pow_zero, Fraction.Field.mul_one_direct]
    exact hLoc x y hLo hXY hHi
  | succ depth ih =>
    let mid := (x + y) / 2
    have h2m : mid * 2 = x + y := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
    have hXM : x ≤ mid := by
      apply le_of_mul_le_mul_right_direct (c := 2) _ (by decide)
      rw [h2m]
      exact (show x * 2 = x + x by ring1).trans_le (add_le_add_direct (le_refl x) hXY)
    have hMY : mid ≤ y := by
      apply le_of_mul_le_mul_right_direct (c := 2) _ (by decide)
      rw [h2m]
      exact (add_le_add_direct hXY (le_refl y)).trans_eq (by ring1)
    have hHalf : (mid - x) * 2 = y - x := by
      calc (mid - x) * 2 = mid * 2 - x * 2 := by ring1
        _ = y - x := by rw [h2m]; ring1
    have hEq : y - mid = mid - x := by
      apply Fraction.Field.mul_right_cancel_of_ne (c := 2) (by decide)
      calc (y - mid) * 2 = y * 2 - mid * 2 := by ring1
        _ = y - x := by rw [h2m]; ring1
        _ = (mid - x) * 2 := hHalf.symm
    have hSq : (mid - x) ^ 2 + (y - mid) ^ 2 ≤ (2 / 3 : Rational) * (y - x) ^ 2 := by
      have h4 : 4 * (mid - x) ^ 2 = (y - x) ^ 2 := by
        calc 4 * (mid - x) ^ 2 = ((mid - x) * 2) ^ 2 := by ring1
          _ = (y - x) ^ 2 := by rw [hHalf]
      rw [hEq, ← h4]
      have hS := mul_le_mul_of_nonneg_right_direct
        (by decide : (2 : Rational) ≤ (2 / 3 : Rational) * 4) (sq_nonneg_direct (mid - x))
      exact (show (mid - x) ^ 2 + (mid - x) ^ 2 = 2 * (mid - x) ^ 2 by ring1).trans_le
        (hS.trans_eq (by ring1))
    have h1 := ih hLo hXM (hMY.trans hHi)
    have h2 := ih (hLo.trans hXM) hMY hHi
    have hSum := add_le_add_direct h1 h2
    have hPaid := mul_le_mul_of_nonneg_left_direct hSq
      (mul_nonneg_direct hRem (pow_nonneg_direct (by decide : (0 : Rational) ≤ 2 / 3) depth))
    calc val y - val x = (val mid - val x) + (val y - val mid) := by ring1
      _ ≤ (bound * (mid - x) + rem * (2 / 3 : Rational) ^ depth * (mid - x) ^ 2) +
          (bound * (y - mid) + rem * (2 / 3 : Rational) ^ depth * (y - mid) ^ 2) := hSum
      _ = bound * (y - x) + (rem * (2 / 3 : Rational) ^ depth) * ((mid - x) ^ 2 + (y - mid) ^ 2) := by ring1
      _ ≤ bound * (y - x) + (rem * (2 / 3 : Rational) ^ depth) * ((2 / 3 : Rational) * (y - x) ^ 2) :=
        add_le_add_direct (le_refl _) hPaid
      _ = bound * (y - x) + rem * (2 / 3 : Rational) ^ (depth + 1) * (y - x) ^ 2 := by
        rw [pow_succ]; ring1

/-- Constructive removal of the quadratic remainder via finite midpoint subdivision. -/
private theorem increment_le (val : Rational → Rational) (first last bound rem : Rational)
    (hOrd : first ≤ last) (hRem : 0 ≤ rem)
    (hLoc : ∀ x y : Rational, first ≤ x → x ≤ y → y ≤ last →
      val y - val x ≤ bound * (y - x) + rem * (y - x) ^ 2) :
    val last - val first ≤ bound * (last - first) := by
  apply le_of_not_gt_direct
  intro hGt
  let gap := val last - val first - bound * (last - first)
  have hGapPos : 0 < gap := sub_pos_direct hGt
  let depth := Data.Rat.Geometric.Depth.geometricDepth (rem * (last - first) ^ 2) (gap / 2)
  have hSmall := Data.Rat.Geometric.Depth.geometricDepth_sufficient
    (mul_nonneg_direct hRem (sq_nonneg_direct (last - first)))
    (div_pos_direct hGapPos (by decide : (0 : Rational) < 2))
  change (2 / 3 : Rational) ^ depth * (rem * (last - first) ^ 2) ≤ gap / 2 at hSmall
  have hHalfLt : gap / 2 < gap :=
    (div_lt_iff_pos (by decide : (0 : Rational) < 2)).mpr (by
      have h1 := add_lt_add_left_direct hGapPos gap
      have eL : gap + 0 = gap := by ring1
      have eR : gap + gap = gap * 2 := by ring1
      rwa [eL, eR] at h1)
  have hStep := increment_at_depth val first last bound rem hRem hLoc depth (le_refl first) hOrd (le_refl last)
  have hGapLe : gap ≤ (2 / 3 : Rational) ^ depth * (rem * (last - first) ^ 2) := by
    have hSub := sub_le_sub_right_direct hStep (bound * (last - first))
    have eR : bound * (last - first) + rem * (2 / 3 : Rational) ^ depth * (last - first) ^ 2 -
        bound * (last - first) = (2 / 3 : Rational) ^ depth * (rem * (last - first) ^ 2) := by ring1
    rwa [eR] at hSub
  exact lt_irrefl gap ((hGapLe.trans hSmall).trans_lt hHalfLt)

/-- Global secant lower bound on a `MonotoneReturnBracket`:
for ALL rationals `x, y ∈ b.bracket`, `b.slopeFloor ^ 2 * (x - y) ^ 2 ≤ (q(x) - q(y)) ^ 2`. -/
private theorem bracket_secant_sq {polynomial : CoefficientPolynomial} {n : Nat}
    (b : MonotoneReturnBracket polynomial n) {x y : Rational}
    (hx : b.bracket.Contains x) (hy : b.bracket.Contains y) :
    b.slopeFloor ^ 2 * (x - y) ^ 2 ≤
      ((returnTable polynomial n).dense.eval x - (returnTable polynomial n).dense.eval y) ^ 2 := by
  let q := (returnTable polynomial n).dense
  let M := Bounds.Taylor.taylorRemainderBound q b.bracket
  have hMPos : 0 < M := Bounds.Taylor.taylorRemainderBound_pos q b.bracket
  let R : Rational := M + 1
  have hRPos : 0 < R := add_pos_of_pos_of_nonneg_direct hMPos (by decide)
  have hMLeRSq : M ≤ R ^ 2 := by
    have h1 : 0 ≤ M ^ 2 + M + 1 := by
      have hA : (0 : Rational) + 0 ≤ M ^ 2 + M := add_le_add_direct (sq_nonneg_direct M) hMPos.le
      have hB : (0 : Rational) + 0 + 0 ≤ M ^ 2 + M + 1 := add_le_add_direct hA (by decide)
      have e0 : (0 : Rational) + 0 + 0 = 0 := by decide
      rwa [e0] at hB
    have h2 := add_le_add_direct (le_refl M) h1
    have eL : M + 0 = M := by ring1
    have eR : M + (M ^ 2 + M + 1) = R ^ 2 := by dsimp only [R]; ring1
    rwa [eL, eR] at h2
  have hTaylorAbs : ∀ a c : Rational, b.bracket.Contains a → b.bracket.Contains c →
      q.eval c - q.eval a - (Derivative.derivative q).eval a * (c - a) ≤ R * (c - a) ^ 2 ∧
      -(R * (c - a) ^ 2) ≤ q.eval c - q.eval a - (Derivative.derivative q).eval a * (c - a) := fun a c ha hc => by
    have hSq := Bounds.Taylor.taylor_error_sq_le q hc ha
    have hBound : (q.eval c - q.eval a - (Derivative.derivative q).eval a * (c - a)) ^ 2 ≤
        (R * (c - a) ^ 2) ^ 2 := by
      have hMul := mul_le_mul_of_nonneg_right_direct hMLeRSq (sq_nonneg_direct ((c - a) ^ 2))
      have eL : M * ((c - a) ^ 2) ^ 2 = M * (c - a) ^ 4 := by ring1
      have eR : R ^ 2 * ((c - a) ^ 2) ^ 2 = (R * (c - a) ^ 2) ^ 2 := by ring1
      rw [eL, eR] at hMul
      exact hSq.trans hMul
    have hNonneg : 0 ≤ R * (c - a) ^ 2 := mul_nonneg_direct hRPos.le (sq_nonneg_direct _)
    have h1 := le_of_sq_le_sq_direct hNonneg hBound
    have h2 : -(q.eval c - q.eval a - (Derivative.derivative q).eval a * (c - a)) ≤ R * (c - a) ^ 2 := by
      have hNegSq : (-(q.eval c - q.eval a - (Derivative.derivative q).eval a * (c - a))) ^ 2 =
          (q.eval c - q.eval a - (Derivative.derivative q).eval a * (c - a)) ^ 2 := by ring1
      rw [← hNegSq] at hBound
      exact le_of_sq_le_sq_direct hNonneg hBound
    have h3 := neg_le_neg_direct h2
    have e3 : -(-(q.eval c - q.eval a - (Derivative.derivative q).eval a * (c - a))) =
        q.eval c - q.eval a - (Derivative.derivative q).eval a * (c - a) := by ring1
    rw [e3] at h3
    exact ⟨h1, h3⟩
  have hOrdered : ∀ a c : Rational, b.bracket.Contains a → b.bracket.Contains c → a ≤ c →
      b.slopeFloor * (c - a) ≤ (if b.increasing then q.eval c - q.eval a else q.eval a - q.eval c) := by
    intro a c ha hc hAC
    cases hInc : b.increasing with
    | true =>
      have hIncLe := increment_le (fun t => -(q.eval t)) a c (-b.slopeFloor) R hAC hRPos.le (fun u v hAU hUV hVC => by
        have hu : b.bracket.Contains u := ⟨ha.1.trans hAU, (hUV.trans hVC).trans hc.2⟩
        have hv : b.bracket.Contains v := ⟨(ha.1.trans hAU).trans hUV, hVC.trans hc.2⟩
        have hS := b.slopeClearance u hu
        rw [hInc] at hS
        have hT := (hTaylorAbs u v hu hv).2
        have hMul := mul_le_mul_of_nonneg_right_direct hS (sub_nonneg_direct hUV)
        have hSum := add_le_add_direct hT hMul
        have hNeg := neg_le_neg_direct hSum
        have eL : -(q.eval v - q.eval u - (Derivative.derivative q).eval u * (v - u) +
            (Derivative.derivative q).eval u * (v - u)) = -(q.eval v) - -(q.eval u) := by ring1
        have eR : -(-(R * (v - u) ^ 2) + b.slopeFloor * (v - u)) =
            -b.slopeFloor * (v - u) + R * (v - u) ^ 2 := by ring1
        rwa [eL, eR] at hNeg)
      have hNeg := neg_le_neg_direct hIncLe
      have eL : -(-b.slopeFloor * (c - a)) = b.slopeFloor * (c - a) := by ring1
      have eR : -(-(q.eval c) - -(q.eval a)) = q.eval c - q.eval a := by ring1
      rwa [eL, eR] at hNeg
    | false =>
      have hIncLe := increment_le (fun t => q.eval t) a c (-b.slopeFloor) R hAC hRPos.le (fun u v hAU hUV hVC => by
        have hu : b.bracket.Contains u := ⟨ha.1.trans hAU, (hUV.trans hVC).trans hc.2⟩
        have hv : b.bracket.Contains v := ⟨(ha.1.trans hAU).trans hUV, hVC.trans hc.2⟩
        have hS := b.slopeClearance u hu
        rw [hInc] at hS
        have hT := (hTaylorAbs u v hu hv).1
        have hMul := mul_le_mul_of_nonneg_right_direct hS (sub_nonneg_direct hUV)
        have hSum := add_le_add_direct hT hMul
        have eL : q.eval v - q.eval u - (Derivative.derivative q).eval u * (v - u) +
            (Derivative.derivative q).eval u * (v - u) = q.eval v - q.eval u := by ring1
        have eR : R * (v - u) ^ 2 + -b.slopeFloor * (v - u) = -b.slopeFloor * (v - u) + R * (v - u) ^ 2 := by ring1
        rwa [eL, eR] at hSum)
      have hNeg := neg_le_neg_direct hIncLe
      have eL : -(-b.slopeFloor * (c - a)) = b.slopeFloor * (c - a) := by ring1
      have eR : -(q.eval c - q.eval a) = q.eval a - q.eval c := by ring1
      rwa [eL, eR] at hNeg
  have hSqFrom : ∀ a c : Rational, b.bracket.Contains a → b.bracket.Contains c → a ≤ c →
      b.slopeFloor ^ 2 * (c - a) ^ 2 ≤ (q.eval c - q.eval a) ^ 2 := fun a c ha hc hAC => by
    have hLin := hOrdered a c ha hc hAC
    have hNn : 0 ≤ b.slopeFloor * (c - a) := mul_nonneg_direct b.slopeFloorPos.le (sub_nonneg_direct hAC)
    have hSq := pow_le_pow_direct hNn hLin 2
    have eL : (b.slopeFloor * (c - a)) ^ 2 = b.slopeFloor ^ 2 * (c - a) ^ 2 := by ring1
    rw [eL] at hSq
    cases hInc : b.increasing
    · rw [hInc] at hSq
      change b.slopeFloor ^ 2 * (c - a) ^ 2 ≤ (q.eval a - q.eval c) ^ 2 at hSq
      have eR : (q.eval a - q.eval c) ^ 2 = (q.eval c - q.eval a) ^ 2 := by ring1
      rwa [eR] at hSq
    · rw [hInc] at hSq
      exact hSq
  cases Basic.le_total x y with
  | inl hXY =>
    have h := hSqFrom x y hx hy hXY
    have eL : (y - x) ^ 2 = (x - y) ^ 2 := by ring1
    have eR : (q.eval y - q.eval x) ^ 2 = (q.eval x - q.eval y) ^ 2 := by ring1
    rwa [eL, eR] at h
  | inr hYX => exact hSqFrom y x hy hx hYX

/-- Nonzero rational endpoint cannot satisfy `q(ratChan r) ≃ 0`. -/
private theorem rat_ne_zero_of_pos_or_neg {r : Rational} (hNe : r < 0 ∨ 0 < r)
    (hZero : NamedEquivalent (ratChan r).name (Coherence.exact 0).name) : False := by
  have noSelf : ∀ s : Strict (Coherence.exact 0) (Coherence.exact 0), False := fun s => by
    have hLow : s.gap ≤ (0 : Rational) - 0 := s.lower rfl rfl
    have e0 : (0 : Rational) - 0 = 0 := by decide
    rw [e0] at hLow
    exact not_lt_of_ge hLow s.positive
  cases hNe with
  | inl hNeg =>
    let s : Strict (ratChan r) (Coherence.exact 0) := ratStrict hNeg
    exact noSelf (s.replaceFirst hZero).2.val
  | inr hPos =>
    let s : Strict (Coherence.exact 0) (ratChan r) := ratStrict hPos
    exact noSelf (s.replaceSecond hZero).2.val

namespace PersistedOrbit

/-- Exact operational periodic return identity `P̃^[n](x̃) ≃ x̃` derived from `returnZero`. -/
def returns {perturbed : CoefficientPolynomial} {n : Nat}
    {sourceBracket : Interval.Bounds} {increasing : Bool} {halfSlope : Rational}
    (orb : PersistedOrbit perturbed n sourceBracket increasing halfSlope) :
    NamedEquivalent (iterateChannel perturbed n orb.channel).name orb.channel.name := by
  have hRetOrig : NamedEquivalent
      (Horner.polynomialEval (gaussianTable (returnAscending perturbed n)) orb.channel).name
      (Coherence.exact 0).name :=
    (returnTable perturbed n).original ▸ orb.returnZero
  have hDiffZero : NamedEquivalent
      (Difference.difference orb.channel (iterateChannel perturbed n orb.channel)).name
      (Coherence.exact 0).name :=
    (returnAscending_agrees perturbed n orb.channel).symm.trans hRetOrig
  have hAddZero : NamedEquivalent
      (orb.channel.add
        (Difference.difference orb.channel (iterateChannel perturbed n orb.channel))).name
      (orb.channel.add (Coherence.exact 0)).name :=
    Arithmetic.Sum.Congruence.coherentAdd_respects
      orb.channel orb.channel _ (Coherence.exact 0) (NamedEquivalent.refl _) hDiffZero
  exact (Difference.add_difference_cancel orb.channel
    (iterateChannel perturbed n orb.channel)).symm.trans
    (hAddZero.trans (Purelib.Approximation.Gaussian.Arithmetic.Add.coherentAdd_zero_right orb.channel))

/-- Constructive uniqueness of the persisted periodic point inside `[u, v]`:
ANY operationally real channel `y ∈ [u, v]` (even with weak endpoint bounds) satisfying
`Q̃_n(y) ≃ 0` is operationally equivalent to `orb.channel`, using only the retained
`slopeClearance` with zero additional hypotheses. -/
def uniqueInBracket {perturbed : CoefficientPolynomial} {n : Nat}
    {sourceBracket : Interval.Bounds} {increasing : Bool} {halfSlope : Rational}
    (orb : PersistedOrbit perturbed n sourceBracket increasing halfSlope)
    {y : CoherentNamed} (yReal : NamedEquivalent y.name y.conj.name)
    (yLo : Weak (ratChan sourceBracket.lower) y) (yHi : Weak y (ratChan sourceBracket.upper))
    (yReturnZero : NamedEquivalent
      (Horner.polynomialEval (returnTable perturbed n).gaussian y).name
      (Coherence.exact 0).name) :
    NamedEquivalent y.name orb.channel.name := by
  let b := orb.preserved
  let q := (returnTable perturbed n).dense
  have hGauss : Map.Gaussian.gaussianPolynomial q = (returnTable perturbed n).gaussian :=
    (returnTable perturbed n).gaussian_eq.symm
  -- Upgrade weak bounds on `y` to strict bounds using the nonzero endpoint margins of `b`.
  have hNegMargin : -b.margin < 0 := by
    have h := neg_lt_neg_direct b.marginPos
    have e : -(0 : Rational) = 0 := by decide
    rwa [e] at h
  have hQLoNe : q.eval b.bracket.lower < 0 ∨ 0 < q.eval b.bracket.lower := by
    have hM := b.endpointMargin
    cases hInc : b.increasing <;> rw [hInc] at hM
    · exact Or.inr (b.marginPos.trans_le hM.1)
    · exact Or.inl (hM.1.trans_lt hNegMargin)
  have hQHiNe : q.eval b.bracket.upper < 0 ∨ 0 < q.eval b.bracket.upper := by
    have hM := b.endpointMargin
    cases hInc : b.increasing <;> rw [hInc] at hM
    · exact Or.inl (hM.2.trans_lt hNegMargin)
    · exact Or.inr (b.marginPos.trans_le hM.2)
  have evalOfEqRat : ∀ (r : Rational), NamedEquivalent (ratChan r).name y.name →
      NamedEquivalent (ratChan (q.eval r)).name (Coherence.exact 0).name := fun r eq => by
    let srcR := GeometricApproximation.exact (realPoint r)
    have hAgY := CoherentEvaluation.evaluate_agrees (Map.Gaussian.gaussianPolynomial q)
      y srcR (eq.symm.trans (CoherentEvaluation.exact_agrees (realPoint r)))
    have hAgR := CoherentEvaluation.evaluate_agrees (Map.Gaussian.gaussianPolynomial q)
      (ratChan r) srcR (CoherentEvaluation.exact_agrees (realPoint r))
    exact (ratHornerEval q r).symm.trans (hAgR.trans (hAgY.symm.trans (hGauss ▸ yReturnZero)))
  have hLoEq : b.bracket.lower = sourceBracket.lower := congrArg Interval.Bounds.lower orb.bracket_eq
  have hHiEq : b.bracket.upper = sourceBracket.upper := congrArg Interval.Bounds.upper orb.bracket_eq
  have yLoStrict : Strict (ratChan b.bracket.lower) y := by
    cases hLoEq.symm ▸ yLo with
    | inl lt => exact lt
    | inr eq => exact False.elim (rat_ne_zero_of_pos_or_neg hQLoNe (evalOfEqRat b.bracket.lower eq))
  have yHiStrict : Strict y (ratChan b.bracket.upper) := by
    cases hHiEq.symm ▸ yHi with
    | inl lt => exact lt
    | inr eq => exact False.elim (rat_ne_zero_of_pos_or_neg hQHiNe (evalOfEqRat b.bracket.upper eq.symm))
  have xLoStrict : Strict (ratChan b.bracket.lower) orb.channel := hLoEq.symm ▸ orb.lowerStrict
  have xHiStrict : Strict orb.channel (ratChan b.bracket.upper) := hHiEq.symm ▸ orb.upperStrict
  -- Extract real-projected geometric approximations `sy` and `sx` eventually inside `b.bracket`.
  let sy := source y
  let sx := source orb.channel
  have eqY : NamedEquivalent y.name (CoherentNamed.ofApproximation sy.toApproximation).name := equivalent y yReal
  have eqX : NamedEquivalent orb.channel.name (CoherentNamed.ofApproximation sx.toApproximation).name :=
    equivalent orb.channel orb.real
  let yLoS := (yLoStrict.replaceSecond eqY).2.val
  let yHiS := (yHiStrict.replaceFirst eqY).2.val
  let xLoS := (xLoStrict.replaceSecond eqX).2.val
  let xHiS := (xHiStrict.replaceFirst eqX).2.val
  let Ny := Nat.max yLoS.secondState yHiS.firstState
  let Nx := Nat.max xLoS.secondState xHiS.firstState
  have hyIn : ∀ i, Ny ≤ i → b.bracket.Contains (sy.sample i).re := fun i hi => by
    have h1 : yLoS.gap ≤ (sy.sample i).re - b.bracket.lower :=
      yLoS.lower rfl ⟨i, (nat_le_max_left _ _).trans hi, rfl⟩
    have h2 : yHiS.gap ≤ b.bracket.upper - (sy.sample i).re :=
      yHiS.lower ⟨i, (nat_le_max_right _ _).trans hi, rfl⟩ rfl
    exact ⟨le_of_sub_nonneg_direct (yLoS.positive.le.trans h1),
           le_of_sub_nonneg_direct (yHiS.positive.le.trans h2)⟩
  have hxIn : ∀ j, Nx ≤ j → b.bracket.Contains (sx.sample j).re := fun j hj => by
    have h1 : xLoS.gap ≤ (sx.sample j).re - b.bracket.lower :=
      xLoS.lower rfl ⟨j, (nat_le_max_left _ _).trans hj, rfl⟩
    have h2 : xHiS.gap ≤ b.bracket.upper - (sx.sample j).re :=
      xHiS.lower ⟨j, (nat_le_max_right _ _).trans hj, rfl⟩ rfl
    exact ⟨le_of_sub_nonneg_direct (xLoS.positive.le.trans h1),
           le_of_sub_nonneg_direct (xHiS.positive.le.trans h2)⟩
  -- Both `q(sy)` and `q(sx)` converge to `0`, hence to each other!
  let evY := Evaluation.evaluate (Map.Gaussian.gaussianPolynomial q) sy
  let evX := Evaluation.evaluate (Map.Gaussian.gaussianPolynomial q) sx
  have hEvY0 : NamedEquivalent (CoherentNamed.ofApproximation evY.toApproximation).name
      (Coherence.exact 0).name :=
    (CoherentEvaluation.evaluate_agrees (Map.Gaussian.gaussianPolynomial q) y sy eqY).symm.trans
      (hGauss ▸ yReturnZero)
  have hEvX0 : NamedEquivalent (CoherentNamed.ofApproximation evX.toApproximation).name
      (Coherence.exact 0).name :=
    (CoherentEvaluation.evaluate_agrees (Map.Gaussian.gaussianPolynomial q) orb.channel sx eqX).symm.trans
      (hGauss ▸ orb.returnZero)
  have hEvEq : Equivalence.Equivalent evY.toApproximation evX.toApproximation :=
    ((Equivalence.Equivalent.toNamed_sampling evY.toApproximation).symm.trans
      (hEvY0.trans hEvX0.symm)).trans
      (Equivalence.Equivalent.toNamed_sampling evX.toApproximation)
  let c2 : Rational := b.slopeFloor ^ 2
  have hc2Pos : 0 < c2 := pow_pos_direct b.slopeFloorPos 2
  have hSeqEq : Equivalence.Equivalent sy.toApproximation sx.toApproximation :=
    ⟨fun leftStart rightStart target hTarget =>
      let cmp := hEvEq.compare (Nat.max leftStart Ny) (Nat.max rightStart Nx) (c2 * target)
        (mul_pos_direct hc2Pos hTarget)
      { leftIndex := cmp.leftIndex
        rightIndex := cmp.rightIndex
        left_ge := (nat_le_max_left leftStart Ny).trans cmp.left_ge
        right_ge := (nat_le_max_left rightStart Nx).trans cmp.right_ge
        close := fun {i j} hi hj => by
          have hiNy : Ny ≤ i := (nat_le_max_right leftStart Ny).trans (cmp.left_ge.trans hi)
          have hjNx : Nx ≤ j := (nat_le_max_right rightStart Nx).trans (cmp.right_ge.trans hj)
          have hClose : normSq (evY.sample i - evX.sample j) < c2 * target := cmp.close hi hj
          have hSyReal : sy.sample i = realPoint (sy.sample i).re := by
            apply Gaussian.Basic.ext
            · rfl
            · exact source_sample_im y i
          have hSxReal : sx.sample j = realPoint (sx.sample j).re := by
            apply Gaussian.Basic.ext
            · rfl
            · exact source_sample_im orb.channel j
          have hNormXY : normSq (sy.sample i - sx.sample j) =
              ((sy.sample i).re - (sx.sample j).re) ^ 2 := by
            rw [hSyReal, hSxReal]
            dsimp only [normSq, realPoint, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
            ring1
          have hNormQ : normSq (evY.sample i - evX.sample j) =
              (q.eval (sy.sample i).re - q.eval (sx.sample j).re) ^ 2 := by
            change normSq
              ((Map.Gaussian.gaussianPolynomial q).eval (sy.sample i) -
               (Map.Gaussian.gaussianPolynomial q).eval (sx.sample j)) = _
            rw [hSyReal, hSxReal]
            have e1 : (Map.Gaussian.gaussianPolynomial q).eval (realPoint (sy.sample i).re) =
                realPoint (q.eval (sy.sample i).re) := Map.Gaussian.eval_gaussianPolynomial q (sy.sample i).re
            have e2 : (Map.Gaussian.gaussianPolynomial q).eval (realPoint (sx.sample j).re) =
                realPoint (q.eval (sx.sample j).re) := Map.Gaussian.eval_gaussianPolynomial q (sx.sample j).re
            rw [e1, e2]
            dsimp only [normSq, realPoint, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
            ring1
          rw [hNormQ] at hClose
          have hSec := bracket_secant_sq b (hyIn i hiNy) (hxIn j hjNx)
          have hLt : c2 * normSq (sy.sample i - sx.sample j) < c2 * target := by
            rw [hNormXY]
            exact hSec.trans_lt hClose
          have hInv := mul_lt_mul_of_pos_left_direct (inv_pos_direct hc2Pos) hLt
          rw [← mul_assoc, Fraction.Field.inv_mul_cancel c2 hc2Pos.ne', one_mul,
              ← mul_assoc, Fraction.Field.inv_mul_cancel c2 hc2Pos.ne', one_mul] at hInv
          exact hInv }⟩
  exact eqY.trans (hSeqEq.toNamed.trans eqX.symm)

end PersistedOrbit

end Purelib.Dynamics.Interval.Stability
end
