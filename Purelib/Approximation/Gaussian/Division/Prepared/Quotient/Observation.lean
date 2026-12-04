module

public import Purelib.Approximation.Gaussian.Division.Prepared.Quotient
public import Purelib.Approximation.Gaussian.Process.Observation
import Purelib.Approximation.Gaussian.Process.Observation.Operations
import Purelib.Approximation.Gaussian.Request.Division
import Purelib.Approximation.Gaussian.Process.Coherence.Division
import Purelib.Approximation.Rational.Budget.Quotient.Semantic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Original cached observations of a prepared quotient -/

public section

namespace Purelib.Approximation.Gaussian.Division.Prepared.Quotient

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Request.Basic (Name)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)

/-- Divide the actual numerator and prepared denominator observations in the original quotient.

The paired state, ball and witness use those same caches. Preparation and
the original two process observations are consumed directly.
-/
def observe {numerator channel : CoherentNamed} (quotient : Quotient numerator channel)
    {numeratorState : numerator.name.process.State}
    (first : Process.Observation numerator.name.process numeratorState)
    {denominatorState : quotient.prepared.denominator.name.process.State}
    (last : Process.Observation quotient.prepared.denominator.name.process denominatorState) :
    (state : quotient.output.name.process.State) ×
      {saved : Process.Observation quotient.output.name.process state //
        saved.witness.val = first.witness.val / last.witness.val} := by
  rcases quotient with ⟨prepared, output, outputOriginal⟩
  subst output
  exact ⟨(numeratorState, denominatorState), ⟨first.div last prepared.apart.certificate, rfl⟩⟩

/-- The actual prepared denominator carries a finite numerator error into the original period units.

Both displayed values divide by the same retained prepared denominator
witness. Its original positive lower quadrance pays the same numerator error.
-/
theorem observed_numerator_bound {numerator channel : CoherentNamed} (quotient : Quotient numerator channel)
    {state : quotient.prepared.denominator.name.process.State}
    (denominator : Process.Observation quotient.prepared.denominator.name.process state)
    {left right : Basic.Canonical} {bound : Rational}
    (paid : Norm.Basic.normSq (left - right) ≤ bound) :
    Norm.Basic.normSq (left / denominator.witness.val - right / denominator.witness.val) ≤
      bound / quotient.prepared.apart.certificate.lowerSq := by
  let actual := denominator.witness.val
  let apart := quotient.prepared.apart.certificate
  have lower : apart.lowerSq ≤ Norm.Basic.normSq actual :=
    apart.lower state (quotient.prepared.denominator.name.process.possible_inside denominator.witness.property)
  have positive : 0 < Norm.Basic.normSq actual := apart.positive.trans_le lower
  have nonzero : actual ≠ 0 := by
    intro zero
    rw [zero, Norm.Basic.normSq_zero] at positive
    exact (lt_irrefl _ positive).elim
  change Norm.Basic.normSq (left / actual - right / actual) ≤ _
  have difference : left / actual - right / actual = (left - right) / actual := by
    simp only [Purelib.Algebra.Field.ExplicitField.div_eq_mul_inv]
    apply Basic.ext <;> simp only [Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im] <;> ring1
  rw [difference, Field.normSq_div _ _ nonzero]
  change Norm.Basic.normSq (left - right) / Norm.Basic.normSq actual ≤ bound / apart.lowerSq
  apply le_trans _ (Fraction.Order.Field.div_le_div_of_nonneg_left_direct
    ((Norm.Basic.normSq_nonneg (left - right)).trans paid) apart.positive lower)
  apply (Fraction.Order.Field.div_le_iff_pos positive).2
  exact paid.trans_eq (Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne').symm

/-- The division request model keeps the original process's global centre bound. -/
private def operandName (process : Process) : Name :=
  Name.centerOnly 0 process.centerBound process.centerBound_nonneg
    (Norm.Basic.normSq_zero.symm ▸ process.centerBound_nonneg)

/-- Transporting an apart ball preserves its certified lower quadrance. -/
private theorem transported_lower {first last : Enclosure.Ball} (same : first = last)
    (apart : Enclosure.Ball.Apart first) :
    (same ▸ apart : Enclosure.Ball.Apart last).lowerSq = apart.lowerSq := by
  cases same
  rfl

/-- The original division budget pays both retained operand observations. -/
def observationInputTarget {numerator channel : CoherentNamed}
    (quotient : Quotient numerator channel) (target : Rational) : Rational :=
  Name.divisionInputTarget (operandName numerator.name.process)
    (operandName quotient.prepared.denominator.name.process) quotient.prepared.apart.certificate.lowerSq target

/-- The original prepared denominator makes the operand observation request positive. -/
theorem observationInputTarget_positive {numerator channel : CoherentNamed}
    (quotient : Quotient numerator channel) {target : Rational} (positive : 0 < target) :
    0 < quotient.observationInputTarget target :=
  Name.divisionInputTarget_pos (operandName numerator.name.process)
    (operandName quotient.prepared.denominator.name.process)
    quotient.prepared.apart.certificate.lowerSq quotient.prepared.apart.certificate.positive positive

/-- The original two operand observations pay the requested radius of their observed prepared quotient. -/
theorem observe_radius_lt {numerator channel : CoherentNamed} (quotient : Quotient numerator channel)
    {numeratorState : numerator.name.process.State}
    (first : Process.Observation numerator.name.process numeratorState)
    {denominatorState : quotient.prepared.denominator.name.process.State}
    (last : Process.Observation quotient.prepared.denominator.name.process denominatorState)
    {target : Rational} (positive : 0 < target)
    (firstPaid : first.ball.radiusSq < quotient.observationInputTarget target)
    (lastPaid : last.ball.radiusSq < quotient.observationInputTarget target) :
    (quotient.observe first last).2.val.ball.radiusSq < target := by
  rcases quotient with ⟨prepared, output, original⟩
  subst output
  let certificate := prepared.apart.certificate
  let apart : Enclosure.Ball.Apart last.ball := last.ballEq.symm ▸ certificate.atState denominatorState
  let left := operandName numerator.name.process
  let right := operandName prepared.denominator.name.process
  have firstCenter : Norm.Basic.normSq first.ball.center ≤ left.centerBound := by
    rw [first.ballEq]
    exact numerator.name.process.center_bounded numeratorState
  have lastCenter : Norm.Basic.normSq last.ball.center ≤ right.centerBound := by
    rw [last.ballEq]
    exact prepared.denominator.name.process.center_bounded denominatorState
  have lower : apart.lowerSq = certificate.lowerSq :=
    transported_lower last.ballEq.symm (certificate.atState denominatorState)
  change (first.ball.div last.ball apart).radiusSq < target
  exact Name.div_radius_lt left right certificate.lowerSq certificate.positive first.ball last.ball
    positive firstPaid lastPaid firstCenter lastCenter apart lower

open Purelib.Approximation.Gaussian.Process.Coherence.Basic.Coherent
open Purelib.Approximation.Rational.Request
open Purelib.Data.Rat.Fraction.Order

/-- One original operand target controls the quotient's displayed and semantic allowances. -/
def observedAllowanceInputTarget {numerator channel : CoherentNamed} (quotient : Quotient numerator channel)
    (target : Rational) : Rational :=
  min (quotient.observationInputTarget (target / 2))
    (productInputTarget numerator.name.process quotient.prepared.denominator.name.process
      (divisionSemanticTarget quotient.prepared.apart.certificate.lowerSq target))

/-- Every positive quotient allowance admits a positive original operand target. -/
theorem observedAllowanceInputTarget_positive {numerator channel : CoherentNamed}
    (quotient : Quotient numerator channel) {target : Rational} (positive : 0 < target) :
    0 < quotient.observedAllowanceInputTarget target :=
  Basic.lt_min (quotient.observationInputTarget_positive (Field.div_pos_direct positive (by decide +kernel)))
    (productInputTarget_pos _ _ (divisionSemanticTarget_pos quotient.prepared.apart.certificate.positive positive))

/-- The actual paired observations give a semantically paid originally prepared quotient state.

Both operand bounds refer to the actual supplied states. They pay both
parts of the quotient's semantic allowance using the original apartness
certificate, with the existing cached radius payment for the same pair.
-/
theorem observe_allowance_lt {numerator channel : CoherentNamed} (quotient : Quotient numerator channel)
    {numeratorState : numerator.name.process.State}
    (first : Process.Observation numerator.name.process numeratorState)
    {denominatorState : quotient.prepared.denominator.name.process.State}
    (last : Process.Observation quotient.prepared.denominator.name.process denominatorState)
    {target : Rational} (positive : 0 < target)
    (firstPaid : numerator.coherent.allowance numeratorState < quotient.observedAllowanceInputTarget target)
    (lastPaid : quotient.prepared.denominator.coherent.allowance denominatorState <
      quotient.observedAllowanceInputTarget target) :
    quotient.output.coherent.allowance (quotient.observe first last).1 < target := by
  have radiusFirst : first.ball.radiusSq < quotient.observationInputTarget (target / 2) := by
    rw [first.ballEq]
    exact ((numerator.coherent.ball_radius_le numeratorState).trans_lt firstPaid).trans_le (Basic.min_le_left _ _)
  have radiusLast : last.ball.radiusSq < quotient.observationInputTarget (target / 2) := by
    rw [last.ballEq]
    exact ((quotient.prepared.denominator.coherent.ball_radius_le denominatorState).trans_lt lastPaid).trans_le
      (Basic.min_le_left _ _)
  have radius := quotient.observe_radius_lt first last (Field.div_pos_direct positive (by decide +kernel))
    radiusFirst radiusLast
  have semantic := divisionSemanticAllowance_lt_quarter quotient.prepared.apart.certificate positive
    (firstPaid.trans_le (Basic.min_le_right _ _)) (lastPaid.trans_le (Basic.min_le_right _ _))
    (numerator.coherent.allowance_nonneg numeratorState)
    (quotient.prepared.denominator.coherent.allowance_nonneg denominatorState)
  rw [(quotient.observe first last).2.val.ballEq] at radius
  have combined := Arithmetic.add_lt_add_direct radius semantic
  have smaller : target / 2 + target / 4 < target := by
    rw [show target / 2 + target / 4 = target * ((2 : Rational)⁻¹ + (4 : Rational)⁻¹) by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1]
    exact (Arithmetic.mul_lt_mul_of_pos_left_direct positive (by decide +kernel)).trans_eq
      (Fraction.Field.mul_one_direct _)
  have paid := combined.trans smaller
  rcases quotient with ⟨prepared, output, original⟩
  subst output
  exact paid

end Purelib.Approximation.Gaussian.Division.Prepared.Quotient
