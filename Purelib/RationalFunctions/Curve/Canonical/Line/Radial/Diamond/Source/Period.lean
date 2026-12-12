module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
public import Purelib.Integration.CertifiedProgram.Process
public import Purelib.Integration.Program.Gaussian.Cached.Basic
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Matrix.Operational.Named
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Equivalence.Zero
import Purelib.Data.Gaussian.Constants
import Purelib.Integration.Program.Gaussian.Combination

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Certified periods retaining four original source caches

A stage retains the four actual original path-model caches. Its outer
certified cache adds their stored readings and allowances, without rereading
those models. The original ordered geometric source supplies movement and
magnitude bounds for these same samples.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

open Purelib.Approximation.Matrix.Operational

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Four original certified program views retain the actual source producers and stage caches. -/
abbrev Views := VectorData (CertifiedProgram.View RefinementProgram Cached.Basic.modelOperations
  (fun owner index => owner.model index)) 4

/-- The original four-cache period model reads only the stored samples and allowances in occurrence order. -/
@[expose] def periodOperations : CertifiedProgram.ModelOperations (VectorData Cached.Basic.CachedModel 4) where
  sample entries := (entries 0).sample + ((entries 1).sample + ((entries 2).sample + ((entries 3).sample + 0)))
  allowance entries := (entries 0).allowance +
    ((entries 1).allowance + ((entries 2).allowance + ((entries 3).allowance + 0)))

/-- Materialize the four actual original stage caches once, then add those same stored readings. -/
@[expose] def periodStage (views : Views) (index : Nat) : CertifiedProgram.CachedModel periodOperations :=
  let entries := vectorOfFn fun entry : Fin 4 => (views entry).program.stage index
  CertifiedProgram.CachedModel.canonical entries

/-- Every retained period entry is the same supplied original program view's actual selected cache. -/
theorem periodStage_entry (views : Views) (index : Nat) (entry : Fin 4) :
    (periodStage views index).model entry = (views entry).program.stage index := by
  change (vectorOfFn (fun position : Fin 4 => (views position).program.stage index)) entry = _
  exact vectorOfFn_apply _ _

/-- Supplied original view provenance identifies each same retained path model with its source occurrence. -/
theorem periodStage_model {parameter : Rational} (source : Source parameter) (views : Views)
    (original : ∀ entry, (views entry).producer = source.programs entry) (index : Nat) (entry : Fin 4) :
    ((periodStage views index).model entry).model = (source.programs entry).model index := by
  rewrite [periodStage_entry, (views entry).model_eq index, original entry]
  rfl

/-- The period cache adds exactly the same original ordered source samples. -/
theorem periodStage_sample {parameter : Rational} (source : Source parameter) (views : Views)
    (original : ∀ entry, (views entry).producer = source.programs entry) (index : Nat) :
    (periodStage views index).sample = (RefinementProgram.geometricSum source.word).sample index := by
  have entry (position : Fin 4) : ((views position).program.stage index).sample =
      ((source.programs position).model index).integralSample := by
    exact ((views position).program.stage index).sample_eq.trans
      (congrArg PathModel.integralSample
        (((views position).model_eq index).trans (congrArg (fun program => program.model index) (original position))))
  change ((views 0).program.stage index).sample + (((views 1).program.stage index).sample +
    (((views 2).program.stage index).sample + (((views 3).program.stage index).sample + 0))) = _
  rewrite [entry 0, entry 1, entry 2, entry 3]
  rfl

/-- Two original allowance bounds fit the same doubled geometric sum scale. -/
private theorem pair_allowance (first last firstScale lastScale : Rational)
    (firstNonnegative : 0 ≤ firstScale) (lastNonnegative : 0 ≤ lastScale) (index : Nat)
    (firstBound : first ≤ quarterRadius firstScale index)
    (lastBound : last ≤ quarterRadius lastScale index) :
    first + last ≤ quarterRadius (2 * (firstScale + lastScale)) index := by
  have nonnegative := Arithmetic.add_le_add_direct
    (quarterRadius_nonneg firstNonnegative index)
    (quarterRadius_nonneg lastNonnegative index)
  have twice : quarterRadius firstScale index + quarterRadius lastScale index ≤
      2 * (quarterRadius firstScale index + quarterRadius lastScale index) :=
    (show quarterRadius firstScale index +
        quarterRadius lastScale index =
      (quarterRadius firstScale index +
        quarterRadius lastScale index) + 0 by ring1).trans_le
        ((Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) nonnegative).trans_eq (by ring1))
  exact (Arithmetic.add_le_add_direct firstBound lastBound).trans
    (twice.trans_eq (by rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow]; ring1))

/-- The four actual cached allowances obey the original ordered geometric source's scale. -/
theorem periodStage_allowance {parameter : Rational} (source : Source parameter) (views : Views)
    (original : ∀ entry, (views entry).producer = source.programs entry) (index : Nat) :
    (periodStage views index).allowance ≤
      quarterRadius (RefinementProgram.geometricSum source.word).errorScale index := by
  have entry (position : Fin 4) : ((views position).program.stage index).allowance ≤
      quarterRadius (source.programs position).errorScale index := by
    rewrite [((views position).program.stage index).allowance_eq, (views position).model_eq index, original position]
    exact (source.programs position).modelAllowance_le index
  change ((views 0).program.stage index).allowance + (((views 1).program.stage index).allowance +
    (((views 2).program.stage index).allowance + (((views 3).program.stage index).allowance + 0))) ≤ _
  exact pair_allowance _ _ _ _ (source.programs 0).errorScale_nonneg
    (RefinementProgram.geometricSum [source.programs 1, source.programs 2, source.programs 3]).errorScale_nonneg index
    (entry 0) (pair_allowance _ _ _ _ (source.programs 1).errorScale_nonneg
      (RefinementProgram.geometricSum [source.programs 2, source.programs 3]).errorScale_nonneg index
      (entry 1) (pair_allowance _ _ _ _ (source.programs 2).errorScale_nonneg
        (RefinementProgram.geometricSum [source.programs 3]).errorScale_nonneg index
        (entry 2) (pair_allowance _ _ _ _ (source.programs 3).errorScale_nonneg (by decide) index
          (entry 3) (quarterRadius_nonneg (by decide) index))))

/-- Adopt original certified views to construct the same actual four-side source period program.

The stage closure retains the supplied views. Their original producer
identities derive all cache readbacks; the original geometric sum computes
the common error and magnitude scales once, outside stage construction.
-/
@[expose] def periodProgramOfViews {parameter : Rational} (source : Source parameter) (views : Views)
    (original : ∀ entry, (views entry).producer = source.programs entry) : CertifiedProgram.Program periodOperations :=
  let geometric := RefinementProgram.geometricSum source.word
  { stage := periodStage views
    errorScale := geometric.errorScale
    errorScale_nonneg := geometric.errorScale_nonneg
    modelAllowance_le := periodStage_allowance source views original
    later_close := by
      intro earlier later order
      rewrite [periodStage_sample source views original earlier, periodStage_sample source views original later]
      exact geometric.later_close order
    centerBound := geometric.centerBound
    centerBound_nonneg := geometric.centerBound_nonneg
    sample_bounded := by
      intro index
      rewrite [periodStage_sample source views original index]
      exact geometric.sample_bounded index }

/-- Cache each original source program's certified view once before constructing the retained period program. -/
@[expose] def periodProgram {parameter : Rational} (source : Source parameter) :
    CertifiedProgram.Program periodOperations :=
  let views := vectorOfFn fun index : Fin 4 => (source.programs index).certifiedView
  periodProgramOfViews source views (fun index => congrArg CertifiedProgram.View.producer (vectorOfFn_apply _ index))

/-- Each original period-stage entry retains its actual source program's same-stage path model. -/
theorem periodProgram_model {parameter : Rational} (source : Source parameter) (index : Nat) (entry : Fin 4) :
    ((source.periodProgram.stage index).model entry).model = (source.programs entry).model index :=
  periodStage_model source _
    (fun position => congrArg CertifiedProgram.View.producer (vectorOfFn_apply _ position)) index entry

/-- The computing period program reads the same actual ordered source sample at every original stage. -/
theorem periodProgram_sample {parameter : Rational} (source : Source parameter) (index : Nat) :
    (source.periodProgram.stage index).sample = (RefinementProgram.geometricSum source.word).sample index :=
  periodStage_sample source _
    (fun entry => congrArg CertifiedProgram.View.producer (vectorOfFn_apply _ entry)) index

/-- The original parameter's positive floor applies to these same retained program samples. -/
theorem periodProgram_lower {parameter : Rational} (source : Source parameter) (index : Nat) :
    4 * source.reciprocal ≤ (source.periodProgram.stage index).sample.re := by
  rewrite [periodProgram_sample]
  exact source.period_sample_lower index

/-- The actual cached period channel realizes the same original ordered source bank.

Equal original stage samples give a finite operational comparison with
the geometric bank. The cache-aware channel comparison preserves its
supplied original prepared state; no integral output equality is assumed.
-/
def periodChannel_equivalent {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    (state : program.State) : Equivalence.NamedEquivalent
    (RefinementProgram.outputSum source.word).name (program.channel state).name := by
  have samples (index : Nat) : program.approximation.sample index =
      (RefinementProgram.geometricSum source.word).toApproximation.sample index := by
    cases original
    exact source.periodProgram_sample index
  have equivalent := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq program.approximation
      (RefinementProgram.geometricSum source.word).toApproximation samples)
  have actual : Equivalence.NamedEquivalent (program.channel state).name
      (Named.geometricNamed (RefinementProgram.geometricSum source.word)).name :=
    (program.channel_equivalent state).trans equivalent
  exact (RefinementProgram.outputSum_equivalent_geometricSum source.word).trans actual.symm

/-- Each supplied original period preparation retains the same source occurrence's actual stage model. -/
theorem prepared_model {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (entry : Fin 4) :
    (prepared.cache.model entry).model = (source.programs entry).model prepared.index := by
  have cached := congrArg (fun cache : CertifiedProgram.CachedModel periodOperations =>
    (cache.model entry).model) prepared.cache_eq
  have same := congrArg (fun actual : CertifiedProgram.Program periodOperations =>
    ((actual.stage prepared.index).model entry).model) original
  exact cached.trans (same.trans (source.periodProgram_model prepared.index entry))

/-- Read one actual singleton source cell from the supplied original period preparation.

The exact original program, request, preparation and quarter occurrence
remain indices. This operation reads that preparation's stored path model;
it constructs no stage, program, preparation or replacement polynomial.
-/
def preparedCell {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (entry : Fin 4) :
    CellModel :=
  (source.admitted entry).cellOfModel prepared.index (prepared.cache.model entry).model
    (source.prepared_model program original prepared entry)

/-- The actual retained source path model is the singleton containing this same bounded cell read. -/
theorem preparedCell_original {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (entry : Fin 4) :
    (prepared.cache.model entry).model.cells = [source.preparedCell program original prepared entry] :=
  (source.admitted entry).cellOfModel_original prepared.index (prepared.cache.model entry).model
    (source.prepared_model program original prepared entry)

/-- A supplied singleton readback identifies the same original prepared source cell. -/
theorem preparedCell_eq {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request) (entry : Fin 4)
    (cell : CellModel) (singleton : (prepared.cache.model entry).model.cells = [cell]) :
    source.preparedCell program original prepared entry = cell :=
  (source.admitted entry).cellOfModel_eq prepared.index (prepared.cache.model entry).model
    (source.prepared_model program original prepared entry) cell singleton

/-- Genuine source admission pays the residual with the same retained cell's polynomial and allowance. -/
theorem preparedCell_paid {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request) (entry : Fin 4)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Norm.Basic.normSq ((source.preparedCell program original prepared entry).displacement *
      Evaluation.eval (source.preparedCell program original prepared entry).polynomial ⟨time, 0⟩ -
      (source.preparations.get entry).turningCoefficient parameter time) ≤
        (source.preparedCell program original prepared entry).weightedAllowance :=
  (source.admitted entry).cellOfModel_paid prepared.index (prepared.cache.model entry).model
    (source.prepared_model program original prepared entry) time lower upper

/-- The retained cell's exact integral is the same original quarter cache's stored sample. -/
theorem preparedCell_sample {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (entry : Fin 4) :
    (source.preparedCell program original prepared entry).integralSample = (prepared.cache.model entry).sample := by
  have singleton := source.preparedCell_original program original prepared entry
  have integral : (prepared.cache.model entry).model.integralSample =
      (source.preparedCell program original prepared entry).integralSample := by
    change (PathModel.mk (prepared.cache.model entry).model.cells).integralSample = _
    rewrite [singleton]
    exact PathModel.singleton_integralSample _
  exact integral.symm.trans (prepared.cache.model entry).sample_eq.symm

/-- The supplied original whole-period cache stores the ordered sum of its same four quarter samples. -/
theorem prepared_sample {request : CertifiedProgram.Request}
    {program : CertifiedProgram.Program periodOperations}
    (prepared : CertifiedProgram.Program.Prepared program request) :
    prepared.cache.sample = (prepared.cache.model 0).sample + ((prepared.cache.model 1).sample +
      ((prepared.cache.model 2).sample + ((prepared.cache.model 3).sample + 0))) :=
  prepared.cache.sample_eq

section SignedPeriods

open Purelib
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Rotating the same canonical source samples gives their genuine positive imaginary floor. -/
private theorem imaginary_period_sample {parameter : Rational} (source : Source parameter) (stage : Nat) :
    4 * source.reciprocal ≤
      ((RefinementProgram.geometricSum
        (source.word.map (fun program => program.scale Constants.imaginaryUnit))).sample stage).im := by
  have rotation (value : Canonical) : (Constants.imaginaryUnit * value).im = value.re := by
    change (0 : Rational) * value.im + 1 * value.re = value.re
    exact (congrArg₂ (fun first last : Rational => first + last)
      (Fraction.Field.zero_mul_direct value.im) (Fraction.Field.one_mul value.re)).trans
        (Fraction.Field.zero_add value.re)
  have same := congrArg Basic.im
    (RefinementProgram.geometricSum_scale_sample source.word Constants.imaginaryUnit stage)
  exact (source.period_sample_lower stage).trans_eq (same.trans (rotation _)).symm

/-- Signed operational multiples of the same retained imaginary canonical period have unique integer coefficients.

The original four-quarter bank supplies a strictly positive finite-sample
floor. Rotation by the actual imaginary unit gives the original signed-copy
separation theorem its genuine sample bound. Both cached period names and
their exact source/output equations remain retained; no nonzero period,
source reading or branch integer is supplied as an extra hypothesis.
-/
theorem imaginaryPeriod_injective {parameter : Rational} (source : Source parameter)
    (output period : CoherentNamed) (outputOriginal : output = RefinementProgram.outputSum source.word)
    (periodOriginal : period = CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) output)
    (first second : Int)
    (equivalent : NamedEquivalent (Multiple.intMultiple first period).name
      (Multiple.intMultiple second period).name) : first = second := by
  let programs := source.word.map (fun program => program.scale Constants.imaginaryUnit)
  have scaled := RefinementProgram.outputSum_scale_ofOutputs source.word programs Constants.imaginaryUnit rfl
    output (RefinementProgram.outputSum programs) (RefinementProgram.geometricSum source.word)
    (RefinementProgram.geometricSum programs) outputOriginal rfl rfl rfl
  have units := Eq.ndrec (motive := fun target : CoherentNamed =>
    NamedEquivalent (RefinementProgram.outputSum programs).name target.name) scaled periodOriginal.symm
  have left := Multiple.intMultiple_respects (RefinementProgram.outputSum programs) period units first
  have right := Multiple.intMultiple_respects (RefinementProgram.outputSum programs) period units second
  have retained := (RefinementProgram.outputSum_signedCopies programs first).trans
    (left.trans (equivalent.trans (right.symm.trans
      (RefinementProgram.outputSum_signedCopies programs second).symm)))
  exact RefinementProgram.signedCopies_injective programs (4 * source.reciprocal) source.period_floor_pos
    (imaginary_period_sample source) first second retained

/-- A signed multiple of the same cached canonical imaginary period vanishes exactly at integer zero.

The nonzero direction uses the actual quarter source floor and its finite
signed-copy separation. The zero direction is the original empty multiple.
No exponential or separate fixed circle-loop period is used.
-/
theorem imaginaryPeriod_zero_iff {parameter : Rational} (source : Source parameter)
    (output period : CoherentNamed) (outputOriginal : output = RefinementProgram.outputSum source.word)
    (periodOriginal : period = CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) output)
    (count : Int) : Equivalence.Zero.IsZero (Multiple.intMultiple count period) ↔ count = 0 := by
  constructor
  · intro ⟨zero⟩
    exact imaginaryPeriod_injective source output period outputOriginal periodOriginal count 0 zero
  · intro zero
    cases zero
    exact ⟨NamedEquivalent.refl _⟩

end SignedPeriods

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
