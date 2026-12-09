module

public import Purelib.RootIsolation.Track.Inverse.Trace
public import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational

open Purelib.Approximation
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction

/-!
# Inverse jets at the displayed target increment

Finite residual payments turn the original retained inverse samples into
quadratic certificates at the displayed target difference. The factor is
uniform on the original small source occurrence; the positive target
quadrance determines only how far its existing sample caches must advance.
-/

public section

namespace Purelib.RootIsolation.Track.Inverse.Neighborhood

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Sequence.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Calculus.Jet.Progressive.Quadratic
open Purelib.Riemann.RootContinuation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
  {track : Basic.WindingOneTrack polynomial ambient}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial ambient}
  {neighborhood : Neighborhood track separation}
  {firstTarget secondTarget : Basic.Canonical}
  {firstInside : neighborhood.fibre.box.Contains firstTarget}
  {secondInside : neighborhood.fibre.box.Contains secondTarget}

/-- A point-independent quadratic factor for inverse jets at their displayed target difference. -/
@[expose] def targetFactor (neighborhood : Neighborhood track separation) : Fraction.Rational :=
  128 * (16 * neighborhood.remainder / separation.margin ^ 3) + 1

/-- The original retained Taylor coefficient and derivative margin give a nonnegative target-jet factor. -/
theorem targetFactor_nonnegative (neighborhood : Neighborhood track separation) : 0 ≤ neighborhood.targetFactor := by
  change 0 ≤ 128 * (16 * neighborhood.remainder / separation.margin ^ 3) + 1
  have coefficientNonnegative : 0 ≤ neighborhood.remainder := by
    rw [neighborhood.remainder_eq]
    exact (Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound_pos polynomial ambient).le
  have factorNonnegative := Fraction.Order.Field.div_nonneg_direct
    (Order.Arithmetic.mul_nonneg_direct (show (0 : Fraction.Rational) ≤ 16 by decide) coefficientNonnegative)
    (Order.Arithmetic.pow_nonneg_direct separation.margin_pos.le 3)
  have scaledNonnegative : 0 ≤ 128 * (16 * neighborhood.remainder / separation.margin ^ 3) :=
    Order.Arithmetic.mul_nonneg_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 128) (by decide : 0 < 128)).le factorNonnegative
  exact (Fraction.Field.zero_add 0).symm.trans_le
    (Order.Arithmetic.add_le_add_direct
      scaledNonnegative
      (show (0 : Fraction.Rational) ≤ 1 by decide))

/-- A paid pair of sample residuals gives a uniform quadratic bound at the actual displayed target increment.

The sum of the two original residual allowances is at most the target
quadrance and at most one quarter of its squared quadrance times the retained
derivative margin. These finite payments absorb both error terms without
changing the original inverse coordinate programs or their point-independent
Taylor coefficient.
-/
theorem sample_target_remainder_le
    (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside) (firstIndex secondStart : Nat)
    (small : residualAllowance first firstIndex + residualAllowance second (second.derivativeIndex secondStart) ≤
      Gaussian.Norm.Basic.normSq (firstTarget - secondTarget))
    (paid : residualAllowance first firstIndex + residualAllowance second (second.derivativeIndex secondStart) ≤
      separation.margin * Gaussian.Norm.Basic.normSq (firstTarget - secondTarget) ^ 2 / 4) :
    Gaussian.Norm.Basic.normSq
        (first.input.sample firstIndex - second.input.sample (second.derivativeIndex secondStart) -
          (firstTarget - secondTarget) / (Dense.Gaussian.GCD.derivative polynomial).eval
            (second.input.sample (second.derivativeIndex secondStart))) ≤
      neighborhood.targetFactor * Gaussian.Norm.Basic.normSq (firstTarget - secondTarget) ^ 2 := by
  let difference := Gaussian.Norm.Basic.normSq (firstTarget - secondTarget)
  let residuals := residualAllowance first firstIndex + residualAllowance second (second.derivativeIndex secondStart)
  let factor := 16 * neighborhood.remainder / separation.margin ^ 3
  have differenceNonnegative : 0 ≤ difference := Gaussian.Norm.Basic.normSq_nonneg _
  have firstNonnegative : 0 ≤ residualAllowance first firstIndex :=
    quarterRadius_nonneg (CoherentRoot.residualScale_nonneg _ _ first.source) _
  have secondNonnegative : 0 ≤ residualAllowance second (second.derivativeIndex secondStart) :=
    quarterRadius_nonneg (CoherentRoot.residualScale_nonneg _ _ second.source) _
  have residualsNonnegative : 0 ≤ residuals := (Fraction.Field.zero_add 0).symm.trans_le
    (Order.Arithmetic.add_le_add_direct firstNonnegative secondNonnegative)
  have totalNonnegative : 0 ≤ difference + residuals := (Fraction.Field.zero_add 0).symm.trans_le
    (Order.Arithmetic.add_le_add_direct differenceNonnegative residualsNonnegative)
  have totalSmall : difference + residuals ≤ 2 * difference := by
    have added : difference + residuals ≤ difference + difference :=
      Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl difference) small
    exact added.trans_eq (by ring1)
  have squared := Order.Arithmetic.pow_le_pow_direct totalNonnegative totalSmall 2
  have factorNonnegative : 0 ≤ factor := (sampleJet first second firstIndex secondStart).factor_nonneg
  have scaleNonnegative : 0 ≤ 32 * factor := Order.Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide : 0 < 32)).le factorNonnegative
  have scaled : 32 * factor * (difference + residuals) ^ 2 ≤ 32 * factor * (2 * difference) ^ 2 :=
    Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squared scaleNonnegative
  have payment : 4 * residuals / separation.margin ≤ difference ^ 2 := by
    apply (Fraction.Order.Field.div_le_iff_pos separation.margin_pos).mpr
    have cleared := (Fraction.Order.Field.le_div_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mp paid
    calc
      4 * residuals = residuals * 4 := by ring1
      _ ≤ separation.margin * difference ^ 2 := cleared
      _ = difference ^ 2 * separation.margin := by ring1
  have bound := sample_inverse_remainder_le first second firstIndex secondStart
  calc
    _ ≤ 32 * factor * (difference + residuals) ^ 2 + 4 * residuals / separation.margin :=
      bound.trans_eq (by unfold factor difference residuals; ring1)
    _ ≤ 32 * factor * (2 * difference) ^ 2 + difference ^ 2 :=
      Order.Arithmetic.add_le_add_direct scaled payment
    _ = neighborhood.targetFactor * difference ^ 2 := by
      unfold targetFactor factor
      ring1

set_option genInjectivity false in
/-- A progressive inverse jet at the displayed target difference, retaining both original coordinates.

The stored common sampling floor advances the original input caches. Every
certificate uses that same sample index for its base and output, the actual
source derivative for its slope, and the stored point-independent factor.
The two original inverse programs and their source neighborhood remain indices.
-/
structure TargetJet (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside) where
  /-- The common original-cache sampling floor. -/
  floor : Nat
  /-- The common floor also pays the original second coordinate's derivative floor. -/
  floor_ge : second.floor ≤ floor
  /-- The cached point-independent quadratic factor. -/
  factor : Fraction.Rational
  /-- The cached factor is the original neighborhood's computed target factor. -/
  factor_eq : factor = neighborhood.targetFactor
  /-- The retained factor is nonnegative. -/
  factor_nonnegative : 0 ≤ factor
  /-- Exact quadratic certificates at the displayed target increment. -/
  certificate : Nat → Calculus.Jet.Quadratic.Basic.Certificate (firstTarget - secondTarget)
  /-- Every base is the original second coordinate's retained sample. -/
  base_eq : ∀ index, (certificate index).base = second.input.sample (max floor index)
  /-- Every output is the original first coordinate's retained sample. -/
  output_eq : ∀ index, (certificate index).output = first.input.sample (max floor index)
  /-- Every slope is the reciprocal actual source derivative at the same retained base sample. -/
  slope_eq : ∀ index, (certificate index).slope =
    ((Dense.Gaussian.GCD.derivative polynomial).eval (second.input.sample (max floor index)))⁻¹
  /-- Every certificate consumes the same cached uniform factor. -/
  factor_used : ∀ index, (certificate index).factor = factor

constructive_injectivity TargetJet

namespace TargetJet

/-- The common retained sampling floor already pays the original derivative floor. -/
theorem derivativeIndex_eq {first : Coordinate neighborhood.fibre firstTarget firstInside}
    {second : Coordinate neighborhood.fibre secondTarget secondInside} (jet : TargetJet first second) (index : Nat) :
    second.derivativeIndex (max jet.floor index) = max jet.floor index :=
  second.derivativeIndex_eq_of_le _ (jet.floor_ge.trans
    ((Nat.Order.max_eq_natMax jet.floor index).symm ▸ Nat.Order.le_max_left jet.floor index))

/-- Construct target-increment jets from a retained common floor paying both original residual allowances. -/
@[expose] def ofPaid (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside) (floor : Nat) (floor_ge : second.floor ≤ floor)
    (small : ∀ index, residualAllowance first (max floor index) + residualAllowance second (max floor index) ≤
      Gaussian.Norm.Basic.normSq (firstTarget - secondTarget))
    (paid : ∀ index, residualAllowance first (max floor index) + residualAllowance second (max floor index) ≤
      separation.margin * Gaussian.Norm.Basic.normSq (firstTarget - secondTarget) ^ 2 / 4) :
    TargetJet first second :=
  let factor := neighborhood.targetFactor
  let certificates := fun index =>
    let stage := max floor index
    let output := first.input.sample stage
    let base := second.input.sample stage
    let slope := ((Dense.Gaussian.GCD.derivative polynomial).eval base)⁻¹
    have floor_le_stage : floor ≤ stage := by
      change floor ≤ max floor index
      rw [Nat.Order.max_eq_natMax]
      exact Nat.Order.le_max_left floor index
    have stage_eq : second.derivativeIndex stage = stage :=
      second.derivativeIndex_eq_of_le stage (floor_ge.trans floor_le_stage)
    show Calculus.Jet.Quadratic.Basic.Certificate (firstTarget - secondTarget) from
      { base := base
        output := output
        slope := slope
        remainder := output - base - (firstTarget - secondTarget) * slope
        expansion := rfl
        factor := factor
        factor_nonneg := neighborhood.targetFactor_nonnegative
        remainder_le := by
          have smallAt : residualAllowance first stage + residualAllowance second (second.derivativeIndex stage) ≤
              Gaussian.Norm.Basic.normSq (firstTarget - secondTarget) := by
            rw [stage_eq]
            exact small index
          have paidAt : residualAllowance first stage + residualAllowance second (second.derivativeIndex stage) ≤
              separation.margin * Gaussian.Norm.Basic.normSq (firstTarget - secondTarget) ^ 2 / 4 := by
            rw [stage_eq]
            exact paid index
          have bound := sample_target_remainder_le first second stage stage smallAt paidAt
          rw [stage_eq, Gaussian.Norm.Basic.normSq_eq_canonical,
            Gaussian.Norm.Basic.normSq_eq_canonical] at bound
          exact bound }
  { floor := floor
    floor_ge := floor_ge
    factor := factor
    factor_eq := rfl
    factor_nonnegative := neighborhood.targetFactor_nonnegative
    certificate := certificates
    base_eq := by intro index; rfl
    output_eq := by intro index; rfl
    slope_eq := by intro index; rfl
    factor_used := by intro index; rfl }

/-- Construct exact zero-increment inverse jets from the two original coincident target programs.

Their original geometric-input identities identify each pair of same-index
readings. The construction retains both original caches and the same prepared
derivative floor; no residual is silently identified with an exact root.
-/
@[expose] def ofCoincident (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside) (zero : firstTarget - secondTarget = 0) :
    TargetJet first second :=
  have sameInput : first.input = second.input := by
    have sameTargets := Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero
    subst secondTarget
    exact first.input_eq.trans second.input_eq.symm
  let floor := second.floor
  let factor := neighborhood.targetFactor
  let certificates := fun index =>
    let stage := max floor index
    let output := first.input.sample stage
    let base := second.input.sample stage
    let slope := ((Dense.Gaussian.GCD.derivative polynomial).eval base)⁻¹
    show Calculus.Jet.Quadratic.Basic.Certificate (firstTarget - secondTarget) from
      { base := base
        output := output
        slope := slope
        remainder := output - base - (firstTarget - secondTarget) * slope
        expansion := rfl
        factor := factor
        factor_nonneg := neighborhood.targetFactor_nonnegative
        remainder_le := by
          have sampleEq := congrArg (fun input => input.sample stage) sameInput
          change Basic.Canonical.normSq (output - base - (firstTarget - secondTarget) * slope) ≤
            factor * Basic.Canonical.normSq (firstTarget - secondTarget) ^ 2
          have output_eq : output = base := sampleEq
          rewrite [output_eq, zero, Gaussian.Basic.sub_self, Gaussian.Basic.zero_mul, Gaussian.Basic.sub_zero,
            Basic.Canonical.normSq_zero, zero_pow (by decide : (2 : Nat) ≠ 0),
            Fraction.Field.mul_zero_direct]
          exact Fraction.Order.Basic.le_refl 0 }
  { floor := floor
    floor_ge := Nat.le_refl floor
    factor := factor
    factor_eq := rfl
    factor_nonnegative := neighborhood.targetFactor_nonnegative
    certificate := certificates
    base_eq := by intro index; rfl
    output_eq := by intro index; rfl
    slope_eq := by intro index; rfl
    factor_used := by intro index; rfl }

/-- Compute a finite target-increment inverse jet from the two original retained coordinate programs.

Coincident targets use their original sample identities. A nonzero target
increment gives a positive residual payment; two original quarter-radius
searches and the retained derivative floor determine one common sampling
floor. Every later original reading pays the same uniform quadratic bound.
-/
@[expose] def ofCoordinates (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside) : TargetJet first second :=
  if zero : firstTarget - secondTarget = 0 then ofCoincident first second zero
  else
    let difference := Gaussian.Norm.Basic.normSq (firstTarget - secondTarget)
    have differencePositive : 0 < difference := Gaussian.Norm.Basic.normSq_pos zero
    let payment := min (difference / 2) (separation.margin * difference ^ 2 / 8)
    have paymentPositive : 0 < payment := Fraction.Order.Basic.lt_min
      (Fraction.Order.Field.div_pos_direct differencePositive (by decide))
      (Fraction.Order.Field.div_pos_direct
        (Order.Arithmetic.mul_pos_direct separation.margin_pos
          (Order.Arithmetic.pow_pos_direct differencePositive 2)) (by decide))
    let firstScale := CoherentRoot.residualScale (Dense.Gaussian.Fibre.polynomial polynomial firstTarget)
      neighborhood.state.box first.source
    let secondScale := CoherentRoot.residualScale (Dense.Gaussian.Fibre.polynomial polynomial secondTarget)
      neighborhood.state.box second.source
    have firstNonnegative : 0 ≤ firstScale := CoherentRoot.residualScale_nonneg _ _ first.source
    have secondNonnegative : 0 ≤ secondScale := CoherentRoot.residualScale_nonneg _ _ second.source
    let firstFloor := Rational.Geometric.Search.firstQuarterBelow firstScale 0 payment
    let secondFloor := Rational.Geometric.Search.firstQuarterBelow secondScale 0 payment
    have firstAccurate := Rational.Geometric.Search.firstQuarterBelow_accurate
      firstScale firstNonnegative 0 payment paymentPositive
    have secondAccurate := Rational.Geometric.Search.firstQuarterBelow_accurate
      secondScale secondNonnegative 0 payment paymentPositive
    let floor := Nat.max second.floor (Nat.max firstFloor secondFloor)
    have floor_ge : second.floor ≤ floor := Nat.Order.le_max_left _ _
    have first_ge : firstFloor ≤ floor :=
      (Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_right _ _)
    have second_ge : secondFloor ≤ floor :=
      (Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _)
    have firstPaid : ∀ index, residualAllowance first (max floor index) ≤ payment := by
      intro index
      have stage_ge : floor ≤ max floor index :=
        (Nat.Order.max_eq_natMax floor index).symm ▸ Nat.Order.le_max_left floor index
      exact (quarterRadius_antitone firstNonnegative
        (first_ge.trans stage_ge)).trans firstAccurate.le
    have secondPaid : ∀ index, residualAllowance second (max floor index) ≤ payment := by
      intro index
      have stage_ge : floor ≤ max floor index :=
        (Nat.Order.max_eq_natMax floor index).symm ▸ Nat.Order.le_max_left floor index
      exact (quarterRadius_antitone secondNonnegative
        (second_ge.trans stage_ge)).trans secondAccurate.le
    ofPaid first second floor floor_ge (by
      intro index
      have firstSmall := (firstPaid index).trans (Fraction.Order.Basic.min_le_left _ _)
      have secondSmall := (secondPaid index).trans (Fraction.Order.Basic.min_le_left _ _)
      exact (Order.Arithmetic.add_le_add_direct firstSmall secondSmall).trans_eq (by
        calc
          difference / 2 + difference / 2 = (difference / 2) * 2 := by ring1
          _ = difference := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))) (by
      intro index
      have firstSmall := (firstPaid index).trans (Fraction.Order.Basic.min_le_right _ _)
      have secondSmall := (secondPaid index).trans (Fraction.Order.Basic.min_le_right _ _)
      exact (Order.Arithmetic.add_le_add_direct firstSmall secondSmall).trans_eq (by
        rw [Fraction.Field.div_eq_mul_inv_direct _ 8, Fraction.Field.div_eq_mul_inv_direct _ 4]
        calc
          _ = (separation.margin * difference ^ 2) * ((8 : Fraction.Rational)⁻¹ + 8⁻¹) := by ring1
          _ = (separation.margin * difference ^ 2) * (4 : Fraction.Rational)⁻¹ := by
            rw [show (8 : Fraction.Rational)⁻¹ + 8⁻¹ = 4⁻¹ by decide]))

variable {first : Coordinate neighborhood.fibre firstTarget firstInside}
  {second : Coordinate neighborhood.fibre secondTarget secondInside}

/-- Construct all five progressive channels at the actual displayed target increment.

The retained floor advances both original input caches, and the same actual
source derivative supplies reciprocal transport. Each finite certificate uses
the displayed target difference exactly; the paid residuals remain accounted
for by the retained uniform factor.
-/
@[expose] def trace (jet : TargetJet first second) : Trace (fun _ => firstTarget - secondTarget) :=
  let output := first.input.tail jet.floor
  let base := second.input.tail jet.floor
  let derivative := Geometric.polynomialEval (Dense.Gaussian.GCD.derivative polynomial) base
  let slopeField := (Channel.ofGeometric derivative).reciprocal separation.margin separation.margin_pos (by
    intro index
    rw [Geometric.polynomialEval_sample]
    have lower := Coordinate.input_derivative_lower second (max jet.floor index)
    rw [jet.derivativeIndex_eq index] at lower
    exact lower)
  let outputField := Channel.ofGeometric output
  let baseField := Channel.ofGeometric base
  let incrementField := Channel.exact (firstTarget - secondTarget)
  let remainderField := (outputField.sub baseField).sub (incrementField.mul slopeField)
  Trace.ofTransport (Trace.Transport.Channel.transportOfChannels incrementField
    (baseField.map jet.base_eq)
    (outputField.map jet.output_eq)
    (slopeField.map (by
      intro index
      rw [Geometric.polynomialEval_sample, ← Gaussian.Field.inv_eq]
      exact jet.slope_eq index))
    (remainderField.map (by
      intro index
      rw [← (jet.certificate index).expansion, jet.output_eq index, jet.base_eq index, jet.slope_eq index,
        Geometric.polynomialEval_sample, ← Gaussian.Field.inv_eq]
      rfl)) : Trace.Transport (fun _ => firstTarget - secondTarget) jet.certificate)

/-- Target-increment progressive certificates use the same stored point-independent factor. -/
theorem trace_factor (jet : TargetJet first second) (index : Nat) :
    (jet.trace.certificate index).factor = jet.factor := jet.factor_used index

/-- Every retained inverse-jet slope has quadrance bounded by the reciprocal original derivative margin. -/
theorem slope_bound (jet : TargetJet first second) (index : Nat) :
    Basic.Canonical.normSq (jet.trace.certificate index).slope ≤ separation.margin⁻¹ := by
  let source := (Dense.Gaussian.GCD.derivative polynomial).eval
    (second.input.sample (max jet.floor index))
  have lower : separation.margin ≤ Gaussian.Norm.Basic.normSq source := by
    have retained := Coordinate.input_derivative_lower second (max jet.floor index)
    rw [jet.derivativeIndex_eq index] at retained
    exact retained
  have nonzero : source ≠ 0 := by
    intro zero
    rw [zero, Gaussian.Norm.Basic.normSq_zero] at lower
    exact (not_le_of_gt separation.margin_pos) lower
  change Basic.Canonical.normSq (jet.certificate index).slope ≤ separation.margin⁻¹
  rw [jet.slope_eq index, Basic.Canonical.normSq_inv _ nonzero]
  exact Fraction.Order.Field.inv_le_inv_of_pos_direct separation.margin_pos
    (lower.trans_eq (Gaussian.Norm.Basic.normSq_eq_canonical source))

/-- The target-increment trace output agrees with the original first inverse coordinate program. -/
@[expose] def trace_output_equivalent (jet : TargetJet first second) :
    NamedEquivalent jet.trace.outputApproximation.toNamed first.value.name :=
  (Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.trace.outputApproximation
      (first.input.tail jet.floor).toApproximation jet.output_eq)).trans
    ((Name.Equivalence.approximationEquivalent_toNamed (first.input.tail_equivalent jet.floor)).symm.trans
      first.value_equivalent_input.symm)

/-- The target-increment trace base agrees with the original second inverse coordinate program. -/
@[expose] def trace_base_equivalent (jet : TargetJet first second) :
    NamedEquivalent jet.trace.baseApproximation.toNamed second.value.name :=
  (Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.trace.baseApproximation
      (second.input.tail jet.floor).toApproximation jet.base_eq)).trans
    ((Name.Equivalence.approximationEquivalent_toNamed (second.input.tail_equivalent jet.floor)).symm.trans
      second.value_equivalent_input.symm)

/-- The target-increment trace slope agrees with the original prepared reciprocal of its actual base derivative. -/
@[expose] def trace_slope_equivalent (jet : TargetJet first second) :
    NamedEquivalent jet.trace.slopeApproximation.toNamed second.inverseDerivative.name :=
  let original := Neighborhood.trace first second
  (Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.trace.slopeApproximation
      (original.slopeApproximation.tail jet.floor) (by
        intro index
        change (jet.certificate index).slope =
          ((Dense.Gaussian.GCD.derivative polynomial).eval
            (second.input.sample (second.derivativeIndex (max jet.floor index))))⁻¹
        rw [jet.derivativeIndex_eq index]
        exact jet.slope_eq index))).trans
    ((Name.Equivalence.approximationEquivalent_toNamed
      (original.slopeApproximation.tail_equivalent jet.floor)).symm.trans
        (Neighborhood.trace_slope_equivalent first second))

end TargetJet

namespace CoordinateSamples

variable {input otherInput : GeometricApproximation}
  {inside : ∀ index, neighborhood.fibre.box.Contains (input.sample index)}
  {otherInside : ∀ index, neighborhood.fibre.box.Contains (otherInput.sample index)}

/-- Two retained inverse readings satisfy the first-order target estimate with both actual residual payments.

Both source programs and their paid observation stages remain unchanged.
The second retained stage already pays its derivative floor; the original
inverse Taylor estimate therefore controls the actual displayed target
increment without identifying a finite reading with an exact inverse.
-/
theorem readings_remainder_bound
    (first : CoordinateSamples neighborhood input inside)
    (second : CoordinateSamples neighborhood otherInput otherInside) (firstIndex secondIndex : Nat) :
    Gaussian.Norm.Basic.normSq
      (first.geometric.sample firstIndex - second.geometric.sample secondIndex -
        (input.sample firstIndex - otherInput.sample secondIndex) /
          (Dense.Gaussian.GCD.derivative polynomial).eval (second.geometric.sample secondIndex)) ≤
      32 * (16 * neighborhood.remainder / separation.margin ^ 3) *
        (Gaussian.Norm.Basic.normSq (input.sample firstIndex - otherInput.sample secondIndex) +
          quarterRadius 1 firstIndex +
          quarterRadius 1 secondIndex) ^ 2 +
        4 * (quarterRadius 1 firstIndex +
          quarterRadius 1 secondIndex) / separation.margin := by
  let firstCoordinate := (first firstIndex).1
  let secondCoordinate := (second secondIndex).1
  let firstStage := firstCoordinate.derivativeIndex (first firstIndex).2.val
  let secondStage := secondCoordinate.derivativeIndex (second secondIndex).2.val
  have secondFloor : secondCoordinate.floor ≤ secondStage := by
    change secondCoordinate.floor ≤ max secondCoordinate.floor (second secondIndex).2.val
    rewrite [Nat.Order.max_eq_natMax]
    exact Nat.Order.le_max_left _ _
  have secondStage_eq : secondCoordinate.derivativeIndex secondStage = secondStage :=
    secondCoordinate.derivativeIndex_eq_of_le secondStage secondFloor
  have firstRead : firstCoordinate.input.sample firstStage = first.geometric.sample firstIndex :=
    (first.geometric_sample firstIndex).symm
  have secondRead : secondCoordinate.input.sample secondStage = second.geometric.sample secondIndex :=
    (second.geometric_sample secondIndex).symm
  let difference := Gaussian.Norm.Basic.normSq (input.sample firstIndex - otherInput.sample secondIndex)
  let firstResidual := residualAllowance firstCoordinate firstStage
  let secondResidual := residualAllowance secondCoordinate secondStage
  have estimate := sample_inverse_remainder_le firstCoordinate secondCoordinate firstStage secondStage
  rewrite [secondStage_eq] at estimate
  have actual : Gaussian.Norm.Basic.normSq
      (first.geometric.sample firstIndex - second.geometric.sample secondIndex -
        (input.sample firstIndex - otherInput.sample secondIndex) /
          (Dense.Gaussian.GCD.derivative polynomial).eval (second.geometric.sample secondIndex)) ≤
      32 * (16 * neighborhood.remainder / separation.margin ^ 3) *
        (difference + firstResidual + secondResidual) ^ 2 +
        4 * (firstResidual + secondResidual) / separation.margin :=
    Eq.mp (congrArg₂ (fun firstValue secondValue : Basic.Canonical =>
      Gaussian.Norm.Basic.normSq (firstValue - secondValue -
        (input.sample firstIndex - otherInput.sample secondIndex) /
          (Dense.Gaussian.GCD.derivative polynomial).eval secondValue) ≤
        32 * (16 * neighborhood.remainder / separation.margin ^ 3) *
          (difference + firstResidual + secondResidual) ^ 2 +
          4 * (firstResidual + secondResidual) / separation.margin) firstRead secondRead) estimate
  have firstNonnegative : 0 ≤ firstResidual :=
    quarterRadius_nonneg
      (CoherentRoot.residualScale_nonneg _ _ firstCoordinate.source) firstStage
  have secondNonnegative : 0 ≤ secondResidual :=
    quarterRadius_nonneg
      (CoherentRoot.residualScale_nonneg _ _ secondCoordinate.source) secondStage
  have firstSum : 0 ≤ difference + firstResidual :=
    (Fraction.Field.zero_add 0).symm.trans_le
      (Order.Arithmetic.add_le_add_direct
        (Gaussian.Norm.Basic.normSq_nonneg _) firstNonnegative)
  have totalNonnegative : 0 ≤ difference + firstResidual + secondResidual :=
    (Fraction.Field.zero_add 0).symm.trans_le
      (Order.Arithmetic.add_le_add_direct firstSum secondNonnegative)
  have totalOrder := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl difference)
      (first firstIndex).2.property) (second secondIndex).2.property
  have squareOrder := Order.Arithmetic.pow_le_pow_direct totalNonnegative totalOrder 2
  have factorNonnegative : 0 ≤ 16 * neighborhood.remainder / separation.margin ^ 3 :=
    (sampleJet firstCoordinate secondCoordinate firstStage secondStage).factor_nonneg
  have coefficientNonnegative := Order.Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 32) (by decide)) factorNonnegative
  have quadraticOrder := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    squareOrder coefficientNonnegative
  have residualOrder := Order.Arithmetic.add_le_add_direct
    (first firstIndex).2.property (second secondIndex).2.property
  have dividedOrder := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct residualOrder
      (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 4) (by decide)))
    (Fraction.Order.Field.inv_pos_direct separation.margin_pos).le
  exact actual.trans (Order.Arithmetic.add_le_add_direct quadraticOrder dividedOrder)

end CoordinateSamples

end Purelib.RootIsolation.Track.Inverse.Neighborhood
