module

public import Purelib.NumberTheory.Dirichlet.ComplexExp
public import Purelib.Calculus.Analytic.ComplexVal.Cursor
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Logarithm.Local.Primitive
public import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic
public import Purelib.Approximation.Rat.Logarithm.Reduction
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.NumberTheory.Dirichlet.ComplexLog.Chart
import Purelib.NumberTheory.Dirichlet.ComplexLog.Horner
import Purelib.Approximation.Gaussian.Name.Coherent.Based
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.Name
import Purelib.Approximation.Gaussian.Name.PositiveReal.Preparation
import Purelib.Calculus.Analytic.ComplexVal.CCL
import Purelib.Data.Rat.Dyadic.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Sharp real logarithms of positive rationals from their automatic CCL range charts. -/

public section
namespace Purelib.NumberTheory.Dirichlet

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic (BitLaw)
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Data.Gaussian.RationalEmbedding (realPoint coordinate_mul)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_pos_direct)
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne)
open Purelib.Data.Rat.Dyadic.Basic (Direction factor power power_pos)

/-- Read the native positive logarithm at an arbitrary finite bit count using its automatic range chart. -/
@[expose] def positiveLogVal (q : Rational) (positive : 0 < q) (bits : Nat) : ComplexVal :=
  ofChannel (Positive.Coherent.exact q positive) bits

private def period : CoherentNamed := ⟨Dyadic.Name.logTwo, Dyadic.Coherent.logTwoCoherent⟩

private theorem period_spec (bits : Nat) :
    IsRealVal (ofChannel period bits) ∧ Eqv (expVal (ofChannel period bits)) (ofGaussian (realPoint 2)) := by
  let chart := Local.Domain.Chart.exact 2 (by decide) le_rfl
  let two := CoherentNamed.Coherence.exact (realPoint 2)
  have read : Eqv (ofChannel period bits) (chartLogVal two.name chart bits) :=
    ofChannel_congr (Equivalence.NamedEquivalent.refl period.name) bits bits
  exact ⟨IsRealVal.of_eqv read (chartLogVal_isReal chart bits),
    eqv_trans (expVal_congr read) (eqv_trans (expVal_chartLogVal two chart bits bits)
      (ofChannel_eqv (toChannel_ofGaussian (realPoint 2)).symm bits))⟩

private theorem exp_period_multiple (n bits : Nat) :
    Eqv (expVal (mul (ofGaussian (realPoint (n : Rational))) (ofChannel period bits)))
      (ofGaussian (realPoint (power n))) := by
  let z := ofChannel period bits
  induction n with
  | zero => exact eqv_trans (expVal_congr (zero_mul z)) expVal_zero
  | succ n ih =>
    apply eqv_trans (expVal_congr (eqv_symm (add_natCast_mul z n)))
    apply eqv_trans (expVal_add _ z)
    apply eqv_trans (mul_congr ih (period_spec bits).2)
    apply eqv_trans (eqv_symm (ofGaussian_mul _ _))
    have identity : realPoint (power (n + 1)) = realPoint (power n) * realPoint 2 := by
      change realPoint ((2 : Rational) ^ (n + 1)) = _
      rw [pow_succ]
      exact coordinate_mul _ _
    rw [identity]
    exact eqv_refl _

private def correction (direction : Direction) (n : Nat) : CoherentNamed :=
  (CoherentNamed.Coherence.exact (Dyadic.Name.correctionCoefficient direction n)).mul period

private def undo : Direction → Nat → Rational
  | .down, n => power n
  | .up, n => 1 / power n

private theorem factor_undo (direction : Direction) (n : Nat) : factor direction n * undo direction n = 1 := by
  cases direction with
  | down => exact div_mul_cancel_of_ne _ _ (power_pos n).ne'
  | up =>
    rw [Purelib.Data.Rat.Fraction.Field.mul_comm]
    exact div_mul_cancel_of_ne _ _ (power_pos n).ne'

private theorem correction_spec (direction : Direction) (n bits : Nat) :
    IsRealVal (ofChannel (correction direction n) bits) ∧
      Eqv (expVal (ofChannel (correction direction n) bits)) (ofGaussian (realPoint (undo direction n))) := by
  let coeff := Dyadic.Name.correctionCoefficient direction n
  let z := ofChannel period bits
  have read : Eqv (ofChannel (correction direction n) bits) (mul (ofGaussian coeff) z) :=
    eqv_trans (ofChannel_mul _ period bits bits bits)
      (mul_congr (ofChannel_eqv (toChannel_ofGaussian coeff).symm bits) (eqv_refl z))
  have real := (period_spec bits).1.natCast_mul n
  have endpoint := exp_period_multiple n bits
  cases direction with
  | down => exact ⟨IsRealVal.of_eqv read real, eqv_trans (expVal_congr read) endpoint⟩
  | up =>
    have opposite : Eqv (ofChannel (correction .up n) bits) (neg (mul (ofGaussian (realPoint (n : Rational))) z)) :=
      eqv_trans read (eqv_trans (mul_congr (ofGaussian_neg (realPoint (n : Rational))) (eqv_refl z)) (neg_mul _ z))
    have reciprocal : realPoint (power n) * realPoint (undo .up n) = 1 :=
      (coordinate_mul _ _).symm.trans (congrArg realPoint (factor_undo .up n))
    exact ⟨IsRealVal.of_eqv opposite real.neg,
      eqv_trans (expVal_congr opposite) (expVal_neg_of_exact endpoint reciprocal)⟩

/-- The automatic positive logarithm of a coherent input is real and its exponential recovers the original input.

Each input witness belongs to the controller's scaled chart. The signed
logarithm-of-two correction cancels its original dyadic scaling. -/
theorem positiveLog_spec (input : CoherentNamed) (positive : Name.PositiveReal input.name) (bits sourceBits : Nat) :
    let output := ofChannel (Positive.Coherent.positiveLog input.name positive) bits
    IsRealVal output ∧ Eqv (expVal output) (ofChannel input sourceBits) := by
  let refined : CoherentNamed := ⟨Name.PositiveReal.Preparation.refinedInput positive, input.coherent⟩
  let chart := Positive.Name.automaticChart positive
  let f := factor chart.direction chart.exponent
  let scale := CoherentNamed.Coherence.exact (realPoint f)
  let scaled := scale.mul refined
  let localName := CoherentNamed.ofApproximation (Local.Name.approximation scaled.name chart.localChart)
  let adjustment := correction chart.direction chart.exponent
  let output := Positive.Coherent.positiveLog input.name positive
  let u := undo chart.direction chart.exponent
  let x := ofChannel input sourceBits
  have split : Eqv (ofChannel output bits) (add (chartLogVal scaled.name chart.localChart bits)
      (ofChannel adjustment bits)) :=
    eqv_trans (ofChannel_congr (Equivalence.NamedEquivalent.refl output.name) bits bits)
      (ofChannel_add localName adjustment bits bits bits)
  have adjust := correction_spec chart.direction chart.exponent bits
  refine ⟨IsRealVal.of_eqv split ((chartLogVal_isReal chart.localChart bits).add adjust.1), ?_⟩
  have rebase : Eqv (ofChannel refined bits) x :=
    ofChannel_congr (input.rebaseEquivalent (Name.PositiveReal.Preparation.refinedState positive)).symm bits sourceBits
  have scaleRead : Eqv (ofChannel scaled bits) (mul x (ofGaussian (realPoint f))) :=
    eqv_trans (ofChannel_mul scale refined bits bits bits)
      (eqv_trans (mul_congr (ofChannel_eqv (toChannel_ofGaussian _).symm bits) rebase) (mul_comm _ _))
  have recovered := eqv_trans (expVal_chartLogVal scaled chart.localChart bits bits) scaleRead
  have cancel : realPoint f * realPoint u = 1 :=
    (coordinate_mul _ _).symm.trans (congrArg realPoint (factor_undo chart.direction chart.exponent))
  have unit : Eqv (mul (ofGaussian (realPoint f)) (ofGaussian (realPoint u))) one := by
    apply eqv_trans (eqv_symm (ofGaussian_mul _ _))
    rw [cancel]
    exact eqv_refl _
  exact eqv_trans (expVal_congr split) (eqv_trans (expVal_add _ _) (eqv_trans (mul_congr recovered adjust.2)
    (eqv_trans (mul_assoc x _ _) (eqv_trans (mul_congr (eqv_refl x) unit) (mul_one x)))))

/-- Exponentiating the native positive logarithm recovers the original input on finite CCL prefixes. -/
def positiveLog_exp (input : CoherentNamed) (positive : Name.PositiveReal input.name) :
    let output := Positive.Coherent.positiveLog input.name positive
    BitLaw (Exponential.Progressive.Range.Coherent.exp output.name) input := by
  let output := Positive.Coherent.positiveLog input.name positive
  have same := eqv_trans (expVal_ofChannel output 0 0) (positiveLog_spec input positive 0 0).2
  exact BitLaw.ofEquivalent (equivalent_ofChannel (a := Exponential.Progressive.Range.Coherent.exp output.name)
    (b := input) (left := 0) (right := 0) same)

/-- Conjugating the native logarithm of a positive name preserves its output on every finite prefix. -/
def positiveLog_conj (input : CoherentNamed) (positive : Name.PositiveReal input.name) :
    let output := Positive.Coherent.positiveLog input.name positive
    Equivalence.NamedEquivalent output.conj.name output.name :=
  equivalent_ofChannel (eqv_trans (ofChannel_conj _ 0 0) (positiveLog_spec input positive 0 0).1)

/-- Equivalent positive inputs have equivalent native logarithms even when they select different dyadic charts. -/
def positiveLog_congr {a b : CoherentNamed} (ha : Name.PositiveReal a.name) (hb : Name.PositiveReal b.name)
    (same : Equivalence.NamedEquivalent a.name b.name) :
    BitLaw (Positive.Coherent.positiveLog a.name ha) (Positive.Coherent.positiveLog b.name hb) := by
  have l := positiveLog_spec a ha 0 0
  have r := positiveLog_spec b hb 0 0
  exact BitLaw.ofEquivalent (equivalent_ofChannel (expVal_real_inj l.1 r.1
    (eqv_trans l.2 (eqv_trans (ofChannel_congr same 0 0) (eqv_symm r.2)))))

/-- The three independently charted native logarithms of two positive names and their product satisfy the
multiplication law on finite prefixes. The inputs supply their positive lower bounds. -/
def positiveLog_mul (a b : CoherentNamed) (ha : Name.PositiveReal a.name) (hb : Name.PositiveReal b.name) :
    BitLaw (Positive.Coherent.positiveLog (a.mul b).name (ha.mul hb))
      ((Positive.Coherent.positiveLog a.name ha).add (Positive.Coherent.positiveLog b.name hb)) := by
  let left := Positive.Coherent.positiveLog a.name ha
  let right := Positive.Coherent.positiveLog b.name hb
  let whole := Positive.Coherent.positiveLog (a.mul b).name (ha.mul hb)
  have l := positiveLog_spec a ha 0 0
  have r := positiveLog_spec b hb 0 0
  have w := positiveLog_spec (a.mul b) (ha.mul hb) 0 0
  have sum : Eqv (ofChannel whole 0) (add (ofChannel left 0) (ofChannel right 0)) := by
    apply expVal_real_inj w.1 (l.1.add r.1)
    exact eqv_trans w.2 (eqv_trans (ofChannel_mul a b 0 0 0)
      (eqv_trans (mul_congr (eqv_symm l.2) (eqv_symm r.2)) (eqv_symm (expVal_add _ _))))
  have same := eqv_trans sum (eqv_symm (ofChannel_add left right 0 0 0))
  exact BitLaw.ofEquivalent (equivalent_ofChannel same)

/-- The native positive logarithm is real and exponentiates to its original rational at every bit count. -/
theorem positiveLogVal_spec (q : Rational) (positive : 0 < q) (bits : Nat) :
    IsRealVal (positiveLogVal q positive bits) ∧
      Eqv (expVal (positiveLogVal q positive bits)) (ofGaussian (realPoint q)) := by
  let input := CoherentNamed.Coherence.exact (realPoint q)
  have result := positiveLog_spec input (Name.PositiveReal.exact q positive) bits bits
  exact ⟨result.1, eqv_trans result.2 (ofChannel_eqv (toChannel_ofGaussian (realPoint q)).symm bits)⟩

/-- On the real Cayley disk the automatic positive chart agrees with the single local Horner source.

Both native logarithms are real and exponentiate to the original rational input. -/
def positiveLog_exact_local (q : Rational) (positive : 0 < q)
    (safe : Purelib.Data.Gaussian.Norm.Basic.normSq
      (realPoint (Purelib.Approximation.Rat.Logarithm.Reduction.reducedArgument q)) ≤ 1 / 9) :
    let z := realPoint (Purelib.Approximation.Rat.Logarithm.Reduction.reducedArgument q)
    BitLaw (Positive.Coherent.exact q positive)
      (CoherentNamed.ofApproximation (Logarithm.Local.Primitive.source z safe).toApproximation) := by
  let actual := positiveLogVal_spec q positive 0
  have endpoint := expVal_localLogVal_reduced q
    (Purelib.Data.Rat.Fraction.Order.Arithmetic.add_pos_of_nonneg_of_pos_direct positive.le (by decide)).ne' safe 0
  exact BitLaw.ofEquivalent (equivalent_ofChannel (left := 0) (right := 0)
    (expVal_real_inj actual.1 (localLogVal_isReal _ safe 0) (eqv_trans actual.2 (eqv_symm endpoint))))

/-- The three exact positive inputs use independent logarithm charts and satisfy the product law on finite prefixes. -/
def positiveLog_exact_mul (a b : Rational) (ha : 0 < a) (hb : 0 < b) :
    BitLaw (Positive.Coherent.exact (a * b) (mul_pos_direct ha hb))
      ((Positive.Coherent.exact a ha).add (Positive.Coherent.exact b hb)) := by
  let x := CoherentNamed.Coherence.exact (realPoint a)
  let y := CoherentNamed.Coherence.exact (realPoint b)
  let z := CoherentNamed.Coherence.exact (realPoint (a * b))
  let px := Name.PositiveReal.exact a ha
  let py := Name.PositiveReal.exact b hb
  let pz := Name.PositiveReal.exact (a * b) (mul_pos_direct ha hb)
  have prod : Equivalence.NamedEquivalent (x.mul y).name z.name := by
    have h := Name.Coherent.Exact.Arithmetic.exact_mul (realPoint a) (realPoint b)
    have hprod : realPoint a * realPoint b = realPoint (a * b) := (coordinate_mul a b).symm
    rwa [hprod] at h
  have align := positiveLog_congr (a := x.mul y) (b := z) (px.mul py) pz prod
  have law := positiveLog_mul x y px py
  exact BitLaw.ofEquivalent (align.equivalent.symm.trans law.equivalent)

/-- The sharp logarithm carries rational multiplication to addition for independently chosen finite bit counts. -/
theorem positiveLogVal_mul (a b : Rational) (ha : 0 < a) (hb : 0 < b) (bits left right : Nat) :
    Eqv (positiveLogVal (a * b) (mul_pos_direct ha hb) bits)
      (add (positiveLogVal a ha left) (positiveLogVal b hb right)) := by
  exact eqv_trans (ofChannel_congr (positiveLog_exact_mul a b ha hb).equivalent bits bits)
    (ofChannel_add _ _ bits left right)

end Purelib.NumberTheory.Dirichlet
