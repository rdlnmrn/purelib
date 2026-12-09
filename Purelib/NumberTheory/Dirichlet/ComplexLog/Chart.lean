module

public import Purelib.NumberTheory.Dirichlet.ComplexExp
public import Purelib.Calculus.Analytic.ComplexVal.Cursor
public import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Local.Name
import Purelib.NumberTheory.Dirichlet.ComplexLog.Horner
import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Local.Sampling
import Purelib.Approximation.Gaussian.Process.Coherence.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Calculus.Analytic.ComplexVal.CCL
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Tactic.Ring

/-! Sharp logarithm and exponential inversion for varying finite real readings in a single chart. -/

public section
namespace Purelib.NumberTheory.Dirichlet

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Rational.Geometric.Search
open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.RationalEmbedding (realPoint normSq_realPoint)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- Read the native local logarithm of a named input in the closed real chart from one half to two. -/
@[expose] def chartLogVal (input : Name.Basic.Named) (chart : Local.Domain.Chart input) (bits : Nat) : ComplexVal :=
  ofChannel (CoherentNamed.ofApproximation (Local.Name.approximation input chart)) bits

private theorem chartLogVal_bounded {input : Name.Basic.Named} (chart : Local.Domain.Chart input) (bits : Nat) :
    NormLe (chartLogVal input chart bits) 2 := by
  apply normLe_ofChannel_of_possible _ _ (by decide : (0 : Rational) ≤ 2)
  intro q possible
  obtain ⟨j, _, rfl⟩ := possible
  exact Local.Name.domainSample_bounded chart j

/-- Every sharp finite reading of the local logarithm lies on the real axis. -/
theorem chartLogVal_isReal {input : Name.Basic.Named} (chart : Local.Domain.Chart input) (bits : Nat) :
    IsRealVal (chartLogVal input chart bits) := by
  let channel := CoherentNamed.ofApproximation (Local.Name.approximation input chart)
  let z := chartLogVal input chart bits
  intro a b ha hb
  let reading := cursorReading channel a ha bits
  obtain ⟨j, _, sample⟩ := reading.property
  have imag : (z.approx a ha).im = 0 := (congrArg Basic.im sample).trans rfl
  rw [conj_approx]
  change Norm.Basic.normSq (⟨(z.approx a ha).re, -(z.approx a ha).im⟩ - z.approx b hb) ≤ _
  have original : (⟨(z.approx a ha).re, -(z.approx a ha).im⟩ : Basic.Canonical) = z.approx a ha :=
    Basic.ext rfl (by change -(z.approx a ha).im = (z.approx a ha).im; rw [imag]; decide)
  rw [original]
  exact z.cauchy a b ha hb

private theorem exp_chart_exact (q : Rational) (lower : 1 / 2 ≤ q) (upper : q ≤ 2) (bits : Nat) :
    Eqv (expVal (chartLogVal (Name.Basic.Named.exact (realPoint q)) (Local.Domain.Chart.exact q lower upper) bits))
      (ofGaussian (realPoint q)) := by
  let r := Purelib.Approximation.Rat.Logarithm.Reduction.reducedArgument q
  have safe : Norm.Basic.normSq (realPoint r) ≤ 1 / 9 := by
    rw [normSq_realPoint]
    exact Purelib.Approximation.Rat.Logarithm.Reduction.squaredArgument_le_ninth lower upper
  let src := Logarithm.Local.Primitive.source (realPoint r) safe
  have same := Local.Name.source_equivalent_ofExact _ (Local.Domain.Chart.exact q lower upper) q
    (fun _ possible => possible) (realPoint r) rfl safe src rfl
  have read : Eqv (chartLogVal _ (Local.Domain.Chart.exact q lower upper) bits) (localLogVal r safe bits) :=
    ofChannel_congr same.symm bits bits
  exact eqv_trans (expVal_congr read)
    (expVal_localLogVal_reduced q
      (Arithmetic.add_pos_of_nonneg_of_pos_direct ((by decide : (0 : Rational) ≤ 1 / 2).trans lower) (by decide)).ne'
      safe bits)

/-- Exponentiating the native local logarithm recovers the original named input at independent bit counts.

At each tolerance the two logarithm controllers share a Horner sample with the
same depth and rational input witness. The bounded exponential pays their two remaining tails. -/
theorem expVal_chartLogVal (input : CoherentNamed) (chart : Local.Domain.Chart input.name) (bits sourceBits : Nat) :
    Eqv (expVal (chartLogVal input.name chart bits)) (ofChannel input sourceBits) := by
  let a := Local.Name.approximation input.name chart
  apply eqv_of_forall_normLe_sub
  intro eps he
  let L := expLipConst 2
  let c := 2 * L + 1
  have hc : 0 < c := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.mul_nonneg_direct (by decide) (expLipConst_pos 2).le) (by decide)
  let r := eps / c
  have hr : 0 < r := Field.div_pos_direct he hc
  let payment := r ^ 2 / 4
  have hp : 0 < payment := Field.div_pos_direct (Arithmetic.pow_pos_direct hr 2) (by decide)
  let k := firstQuarterBelow 1 0 (input.coherent.accuracyRequest payment)
  let j := a.refineIndex k payment hp
  have ordered := a.refineIndex_ge k payment hp
  have paid := (a.refineIndex_accurate k payment hp).le
  let q := Local.Sampling.inputSample input.name j
  let exactInput := Name.Basic.Named.exact (realPoint q)
  have lower := Local.Sampling.inputSample_half chart j
  have upper := Local.Sampling.inputSample_two chart j
  let exactChart := Local.Domain.Chart.exact q lower upper
  let b := Local.Name.approximation exactInput exactChart
  have original : Name.Sampling.Log.inputWitness exactInput j = realPoint q :=
    Name.Sampling.Log.inputWitness_possible_start exactInput j
  have witness := congrArg Basic.re original
  change Local.Sampling.inputSample exactInput j = q at witness
  have same : b.sample j = a.sample j := congrArg (fun y => Logarithm.Rational.Sample.sample y j) witness
  have near := normLe_ofChannel_sub_sample b bits j hr.le (show b.radiusSq j ≤ payment from paid)
  rw [same] at near
  have diff := normLe_sub_trans (normLe_ofChannel_sub_sample a bits j hr.le paid) (normLe_sub_symm near)
  have image := expVal_lipschitz (by decide : (0 : Rational) ≤ 2)
    (chartLogVal_bounded chart bits) (chartLogVal_bounded exactChart bits) diff
  have toExact := normLe_of_eqv (sub_congr (eqv_refl _) (exp_chart_exact q lower upper bits)) image
  let s := Process.Sampling.stateAt input.name.process input.name.state j
  have allowed := input.coherent.stateAt_allowance_lt input.name.state j payment hp
    ((Geometric.QuarterRadius.quarterRadius_antitone (by decide) ordered).trans_lt
      (firstQuarterBelow_accurate 1 (by decide) _ _ (input.coherent.accuracyRequest_pos hp)))
  have source := normLe_ofChannel_sub_reading input sourceBits (input.name.process.witness s).property hr.le allowed.le
  have reading : (input.name.process.witness s).val = realPoint q :=
    Basic.ext rfl (Local.Sampling.inputWitness_chart chart j).1
  rw [reading] at source
  apply normLe_mono (normLe_sub_trans toExact (normLe_sub_symm source))
  exact (show (r + r) * L + r = r * c by dsimp only [c]; ring1).trans_le
    (Fraction.Field.div_mul_cancel_of_ne eps c hc.ne').le

end Purelib.NumberTheory.Dirichlet
