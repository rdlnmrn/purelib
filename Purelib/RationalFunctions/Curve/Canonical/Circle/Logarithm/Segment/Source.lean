module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Segment.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Admission
public import Purelib.Integration.Program.Gaussian.Admission.Reparameterization.Chain
import Purelib.Integration.Partition.Interval.Chain
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source.Affine
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Integration.CertifiedProgram
import Purelib.Integration.Path.Primitive
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Source.Endpoint
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Data.List.OfFn.Basic
import Mathlib.Data.List.Forall2
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Tactic.Ring

/-!
# Whole-source meaning of retained signed Cayley segments

The actual ordered original logarithm programs retain their original charts,
restoring windows and source cells. Their true coefficient pullbacks and
finite polynomial primitive estimates compare them with an independently
admitted whole signed circle source, with all observations supplied caches.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Segment.Source

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.List
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Logarithm

/-- The genuine imaginary circle-kernel coefficient along the original signed affine segment. -/
@[expose] def coefficient (endpoint time : Rational) : Canonical :=
  ⟨0, endpoint * (kernel.eval (Cast.Path.ofCoordinate (endpoint * time))).re⟩

/-- Every normalized original window retains the same actual restoring derivative and signed kernel coefficient. -/
theorem coefficient_pullback (base : Canonical) (baseNonzero : base ≠ 0)
    (differential : RationalCurve.Differential (circle base)) (endpoint : Rational) {parts : Nat}
    (positive : 0 < parts) (index : Nat) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨0, increment (width endpoint parts) index * restoredTurning base differential
      (parameter (width endpoint parts) index) (time * increment (width endpoint parts) index)⟩ : Canonical) =
        coefficient endpoint (Parameter.map (width endpoint parts) parts index time) *
          (⟨Parameter.tangent (width endpoint parts) parts index time, 0⟩ : Canonical) := by
  let step := width endpoint parts
  have endpoint_eq : (parts : Rational) * step = endpoint := parameter_finish endpoint parts positive
  have guard := (restore_denominator_pos step index time lower upper).ne'
  have mapped := Parameter.physical_map step positive index time lower upper
  have differentiated := Parameter.physical_tangent step positive index time lower upper
  rewrite [endpoint_eq] at mapped differentiated
  have kernelIdentity := Circle.Parameter.kernel_restore (parameter step index) (time * increment step index) guard
  rewrite [restored_eta base baseNonzero differential _ _ guard, kernel_eval]
  apply Data.Gaussian.Basic.ext
  · change (0 : Rational) = 0 * _ - _ * 0
    ring1
  · change increment step index * (2 / (1 + (time * increment step index) ^ 2)) =
      0 * 0 + (endpoint * (kernel.eval (Cast.Path.ofCoordinate
        (endpoint * Parameter.map step parts index time))).re) * Parameter.tangent step parts index time
    rewrite [mapped, kernel_eval]
    calc
      _ = increment step index *
          (((1 + (parameter step index) ^ 2) / (1 - parameter step index * (time * increment step index)) ^ 2) *
            (2 / (1 + ((parameter step index + time * increment step index) /
              (1 - parameter step index * (time * increment step index))) ^ 2))) :=
        congrArg (fun value => increment step index * value) kernelIdentity.symm
      _ = (endpoint * Parameter.tangent step parts index time) *
          (2 / (1 + ((parameter step index + time * increment step index) /
            (1 - parameter step index * (time * increment step index))) ^ 2)) := by
        rewrite [differentiated]
        ring1
      _ = _ := by
        dsimp only [RationalEmbedding.PolynomialEmbedding.coordinate]
        ring1

/-- The actual bounded program occurrence retains its original word and explicit list bound. -/
@[expose] def program (word : List RefinementProgram) (index : Fin word.length) : RefinementProgram :=
  word[index.val]'index.isLt

/-- The actual original program word is exactly its retained finite occurrence inventory. -/
theorem program_word (word : List RefinementProgram) :
    word = (List.ofFn (fun index : Fin word.length => index)).map (program word) :=
  (OfFn.Basic.map_ofFn.trans (OfFn.Basic.ofFn_getElem word)).symm

/-- Actual normalized restoring endpoints form the same original whole-unit chain. -/
theorem parameter_chain (step : Rational) (parts : Nat) (positive : 0 < parts) :
    Partition.Interval.Chain 0 1 ((List.ofFn (fun index : Fin parts => index)).map (fun index =>
      (⟨Parameter.map step parts index.val 0, Parameter.map step parts index.val 1⟩ : Partition.Interval))) := by
  have actual := Partition.Interval.Chain.ofFn (fun index => (index : Rational) / (parts : Rational)) parts
  have terminal : (parts : Rational) / (parts : Rational) = 1 :=
    Fraction.Field.mul_inv_cancel _ (Fraction.Cast.Order.natCast_pos_direct positive).ne'
  change Partition.Interval.Chain ((0 : Rational) / (parts : Rational)) ((parts : Rational) / (parts : Rational))
    (List.ofFn (fun index : Fin parts =>
      (⟨(index.val : Rational) / (parts : Rational), ((index.val + 1 : Nat) : Rational) /
        (parts : Rational)⟩ : Partition.Interval))) at actual
  rewrite [Fraction.Field.zero_div_direct, terminal] at actual
  have same : ((List.ofFn (fun index : Fin parts => index)).map (fun index =>
      (⟨Parameter.map step parts index.val 0, Parameter.map step parts index.val 1⟩ : Partition.Interval))) =
      List.ofFn (fun index : Fin parts =>
        (⟨(index.val : Rational) / (parts : Rational), ((index.val + 1 : Nat) : Rational) /
          (parts : Rational)⟩ : Partition.Interval)) := by
    rewrite [OfFn.Basic.map_ofFn]
    apply OfFn.Basic.ofFn_congr
    intro index
    change (⟨Parameter.map step parts index.val 0, Parameter.map step parts index.val 1⟩ : Partition.Interval) = _
    rewrite [Parameter.map_zero, Parameter.map_one]
    rfl
  rewrite [same]
  exact actual

/-- Each actual signed window inherits its original singleton admission through the genuine normalized map. -/
theorem program_admitted (base : Canonical) (baseNonzero : base ≠ 0)
    (differential : RationalCurve.Differential (circle base)) (endpoint : Rational)
    (word : List RefinementProgram) (positive : 0 < word.length)
    (singletons : ∀ entry, entry ∈ word → ∀ stage, ∃ cell, (entry.model stage).cells = [cell])
    (admission : List.Forall₂ (fun entry (window : Rational × Rational) =>
      RestoredAdmission differential entry window.1 window.2) word
        (windows (width endpoint word.length) word.length 0)) (index : Fin word.length) :
    (program word index).Admits (fun time =>
      coefficient endpoint (Parameter.map (width endpoint word.length) word.length index.val time) *
        (⟨Parameter.tangent (width endpoint word.length) word.length index.val time, 0⟩ : Canonical)) := by
  have bound : index.val < (windows (width endpoint word.length) word.length 0).length := by
    rewrite [windows_length]
    exact index.isLt
  have actual := admission.get index.isLt bound
  change RestoredAdmission differential (program word index)
    ((windows (width endpoint word.length) word.length 0)[index.val]'bound).1
    ((windows (width endpoint word.length) word.length 0)[index.val]'bound).2 at actual
  rewrite [windows_get _ _ _ index bound, Nat.zero_add] at actual
  have admitted := actual.admits (singletons (program word index) (List.getElem_mem _))
  apply admitted.congr
  intro time lower upper
  exact coefficient_pullback base baseNonzero differential endpoint positive index.val time lower upper

/-- Compare the actual signed Segment word and an independently admitted whole coefficient through retained caches.

The actual singleton and restoring admissions supply the local source
meanings. The normalized maps and original endpoint chain derive the
finite sample comparison; no output relation, winding or integer is an
input. Original program heads and both whole observations stay supplied.
-/
def output_equivalent (base : Canonical) (baseNonzero : base ≠ 0)
    (differential : RationalCurve.Differential (circle base)) (endpoint : Rational)
    (word : List RefinementProgram) (positive : 0 < word.length)
    (singletons : ∀ entry, entry ∈ word → ∀ stage, ∃ cell, (entry.model stage).cells = [cell])
    (admission : List.Forall₂ (fun entry (window : Rational × Rational) =>
      RestoredAdmission differential entry window.1 window.2) word
        (windows (width endpoint word.length) word.length 0))
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (coefficient endpoint))
    (heads : Fin word.length → CoherentNamed) (heads_eq : ∀ index, heads index = (program word index).output)
    (first last : CoherentNamed) (first_eq : first = whole.output)
    (last_eq : last = RefinementProgram.outputSum word)
    (before after : Geometric.GeometricApproximation) (before_eq : before = whole.geometric)
    (after_eq : after = RefinementProgram.geometricSum word) : Equivalence.NamedEquivalent first.name last.name :=
  let step := width endpoint word.length
  RefinementProgram.Admits.chain_reparameterization_output_equivalent_ofObservations wholeAdmitted
    (program word) (List.ofFn (fun index : Fin word.length => index))
    (fun index => Parameter.map step word.length index.val)
    (fun index => Parameter.tangent step word.length index.val)
    (parameter_chain _ _ positive)
    (fun index => Parameter.tangentFactor step word.length index.val ^ 2)
    (fun index => Parameter.tangentFactor step word.length index.val ^ 2)
    (fun index => (Parameter.tangentFactor step word.length index.val *
      Parameter.variation step index.val) ^ 2)
    (program_admitted base baseNonzero differential endpoint word positive singletons admission)
    (fun index time lower upper => Parameter.map_inside _ index.isLt time lower upper)
    (fun _ => Arithmetic.sq_nonneg_direct _) (fun _ => Arithmetic.sq_nonneg_direct _)
    (fun _ time _ upper => Parameter.tangent_bound _ _ _ time upper)
    (fun index x y _ xUpper _ yUpper => Parameter.displacement_bound _ positive index.val x y xUpper yUpper)
    (fun index x y _ xUpper _ yUpper => Parameter.remainder_bound _ positive index.val x y xUpper yUpper)
    word (program_word word) heads heads_eq first last first_eq last_eq before after before_eq after_eq

/-- Adopt the actual constructed Segment and derive its whole signed circle-source meaning.

The supplied realization, original curve/differential, initial chart/output
and every source observation remain the actual retained owners. Constructor
provenance is used only to recover the derived singleton/window laws; the
comparison constructs no segment, source stage, output or geometric fold.
-/
def ofCurve_output_equivalent (base : Canonical) (baseNonzero : base ≠ 0)
    (curve : RationalCurve) (curve_eq : curve = circle base) (endpoint : Rational)
    (initialPoint : Canonical) (initialPoint_eq : initialPoint = curve.point 0)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact initialPoint))
    (sourceOutput : CoherentNamed) (sourceOutput_eq : sourceOutput = source.output)
    (retained : Realization sourceOutput (curve.point endpoint))
    (retained_eq : retained = ofCurve base baseNonzero curve curve_eq endpoint initialPoint initialPoint_eq
      source sourceOutput sourceOutput_eq)
    (word : List RefinementProgram) (word_eq : word = retained.programs) (differential : curve.Differential)
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (coefficient endpoint))
    (heads : Fin word.length → CoherentNamed)
    (heads_eq : ∀ index, heads index = (program word index).output)
    (first last : CoherentNamed) (first_eq : first = whole.output)
    (last_eq : last = RefinementProgram.outputSum word)
    (before after : Geometric.GeometricApproximation) (before_eq : before = whole.geometric)
    (after_eq : after = RefinementProgram.geometricSum word) :
    Equivalence.NamedEquivalent first.name last.name := by
  have lengthEq : word.length = count endpoint :=
    (congrArg List.length word_eq).trans ((congrArg (fun actual => actual.programs.length) retained_eq).trans
      (ofCurve_programs_length base baseNonzero curve curve_eq endpoint initialPoint initialPoint_eq
        source sourceOutput sourceOutput_eq))
  have singletons := ofCurve_model_singletons base baseNonzero curve curve_eq endpoint initialPoint initialPoint_eq
    source sourceOutput sourceOutput_eq
  have admission := ofCurve_admission base baseNonzero curve curve_eq endpoint initialPoint initialPoint_eq
    source sourceOutput sourceOutput_eq differential
  rewrite [← retained_eq, ← word_eq] at singletons admission
  rewrite [← lengthEq] at admission
  exact output_equivalent base baseNonzero (differential.cast curve_eq) endpoint word
    (lengthEq.symm ▸ count_pos endpoint) singletons admission whole wholeAdmitted heads heads_eq
    first last first_eq last_eq before after before_eq after_eq

section Endpoint

open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Projective
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

variable {count : Nat} (endpoint : Rational)
    (canonical : Diamond.Source 1)
    (period : CertifiedProgram.Program Diamond.Source.periodOperations)
    (period_original : period = canonical.periodProgram)
    (items : List (Quadrant × Partition.Interval)) (original : items = Parameter.quadrantIntervals endpoint)
    (occurrences : Fin count → Quadrant × Partition.Interval) (inventory : items = List.ofFn occurrences)
    (matrices : Fin count → Matrix2 Rational)
    (matrices_original : ∀ index, matrices index = Homography.Parameter.restrict
      (Parameter.quadrantMatrix (occurrences index).1) (occurrences index).2.start (occurrences index).2.finish)
    (partials : ∀ index, Prepared (circle 1) (occurrences index).2.start (occurrences index).2.finish)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((partials index).turningCoefficient 1))
    (geometric : Geometric.GeometricApproximation)
    (geometric_original : geometric = RefinementProgram.geometricSum (List.ofFn programs))
    {curve : RationalCurve} (physical : Prepared curve 0 1)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (points : ∀ time, 0 ≤ time → time ≤ 1 → curve.point time = (circle 1).point (endpoint * (time - 0)))
    (comparison : Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison physical.edge (1 : Rational))
    (entry : Quadrant) (inside : Parameter.quadrantDomain entry endpoint)
    (radial : Rational) (radial_original : radial = Parameter.quadrantValue entry endpoint)
    (initialPreparation : Prepared (canonical.curves entry) 0 radial)
    (prefixProgram : RefinementProgram)
    (prefixAdmitted : prefixProgram.Admits (initialPreparation.turningCoefficient 1))
    (raw periodFold actual : CoherentNamed × Geometric.GeometricApproximation)
    (raw_original : raw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences entry).map (Endpoint.program canonical prefixProgram)))
    (period_original_fold : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (actual_original : actual = Endpoint.ofFolds entry radial raw periodFold)
    (headOutputs : Fin count → CoherentNamed)
    (heads_original : ∀ index, headOutputs index = (programs index).output)
    (sourceOutput : CoherentNamed)
    (sourceOutput_original : sourceOutput = RefinementProgram.outputSum (List.ofFn programs))
    (quarterOutputs : VectorData CoherentNamed 4)
    (quarters_original : ∀ position, quarterOutputs position = (canonical.programs position).output)
    (prefixOutput : CoherentNamed) (prefixOutput_original : prefixOutput = prefixProgram.output)
    (rawOutput_original : raw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences entry).map (Endpoint.program canonical prefixProgram)))
    (periodOutput_original : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (result : CoherentNamed × Geometric.GeometricApproximation)
    (resultOutput_original : result.1 = CoherentNamed.add actual.1
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (comparison.traversal.crossings : Canonical)) periodFold.1))
    (resultGeometric_original : result.2 = actual.2.add
      ((Geometric.GeometricApproximation.exact (comparison.traversal.crossings : Canonical)).mul periodFold.2))
    (wholeSource : RefinementProgram.AffineSource kernel (⟨0, endpoint⟩ : Partition.Interval)
      1 (1 + endpoint ^ 2) (4 * endpoint ^ 2))
    (windows : List Partition.Interval) (windows_original : windows = Parameter.quadrantWindows endpoint items)
    (wholeOutput : CoherentNamed) (wholeOutput_original : wholeOutput = wholeSource.program.output)
    (wholeGeometric : Geometric.GeometricApproximation)
    (wholeGeometric_original : wholeGeometric = wholeSource.program.geometric)
    (base : Canonical) (baseNonzero : base ≠ 0)
    (logCurve : RationalCurve) (logCurve_original : logCurve = circle base)
    (anchorPoint : Canonical) (anchorPoint_original : anchorPoint = logCurve.point 0)
    (anchor : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact anchorPoint))
    (anchorOutput : CoherentNamed) (anchorOutput_original : anchorOutput = anchor.output)
    (retained : Realization anchorOutput (logCurve.point endpoint))
    (retained_original : retained = ofCurve base baseNonzero logCurve logCurve_original endpoint
      anchorPoint anchorPoint_original anchor anchorOutput anchorOutput_original)
    (logWord : List RefinementProgram) (logWord_original : logWord = retained.programs)
    (differential : logCurve.Differential)
    (imaginaryProgram : RefinementProgram)
    (imaginaryProgram_original : imaginaryProgram = wholeSource.program.scale (⟨0, 1⟩ : Canonical))
    (logHeads : Fin logWord.length → CoherentNamed)
    (logHeads_original : ∀ index, logHeads index = (program logWord index).output)
    (imaginaryOutput logOutput : CoherentNamed)
    (imaginaryOutput_original : imaginaryOutput = imaginaryProgram.output)
    (logOutput_original : logOutput = RefinementProgram.outputSum logWord)
    (imaginaryGeometric logGeometric : Geometric.GeometricApproximation)
    (imaginaryGeometric_original : imaginaryGeometric = imaginaryProgram.geometric)
    (logGeometric_original : logGeometric = RefinementProgram.geometricSum logWord)

/-- Adopt genuine completed signed-circle comparison and FTC stages to derive the same anchored endpoint meaning.

Each supplied stage is tied to its original constructor on these same
source, scaling, physical scan and canonical endpoint caches. The original
anchored charts and path retain their actual factor, correction, programs,
heads and whole folds. No desired reading, integer or source equality is a
premise. Both returned relations use the same once-composed comparison;
the second consumes that retained path's original completed finite FTC.
-/
def endpointOfComparisons
    (angular : Equivalence.NamedEquivalent wholeOutput.name result.1.name)
    (_angular_original : angular = Circle.Source.affine_endpoint_output_equivalent
      endpoint canonical period period_original items
      original occurrences inventory matrices matrices_original
      partials programs admitted geometric geometric_original
      physical defined points comparison entry
      inside radial radial_original initialPreparation prefixProgram
      prefixAdmitted raw periodFold actual raw_original
      period_original_fold actual_original headOutputs heads_original sourceOutput
      sourceOutput_original quarterOutputs quarters_original prefixOutput prefixOutput_original
      rawOutput_original periodOutput_original result resultOutput_original resultGeometric_original
      wholeSource windows windows_original wholeOutput wholeOutput_original
      wholeGeometric wholeGeometric_original)
    (scaled : Equivalence.NamedEquivalent (Arithmetic.Mul.scaleName (⟨0, 1⟩ : Canonical) wholeOutput).name
      imaginaryOutput.name)
    (_scaled_original : scaled = Program.Comparison.scaleProgram_output_equivalent_ofObservations (⟨0, 1⟩ : Canonical)
      wholeSource.program imaginaryProgram imaginaryProgram_original wholeOutput imaginaryOutput
      wholeGeometric imaginaryGeometric wholeOutput_original imaginaryOutput_original
      wholeGeometric_original imaginaryGeometric_original)
    (logarithm : Equivalence.NamedEquivalent imaginaryOutput.name logOutput.name)
    (_logarithm_original : logarithm = ofCurve_output_equivalent base baseNonzero logCurve logCurve_original endpoint
      anchorPoint anchorPoint_original anchor anchorOutput anchorOutput_original retained retained_original
      logWord logWord_original differential imaginaryProgram
      (Circle.Source.affine_imaginary_admits endpoint wholeSource imaginaryProgram imaginaryProgram_original)
      logHeads logHeads_original imaginaryOutput logOutput imaginaryOutput_original logOutput_original
      imaginaryGeometric logGeometric imaginaryGeometric_original logGeometric_original)
    (pathFTC : Equivalence.NamedEquivalent retained.path.integralSum.name
      (Integration.Path.Primitive.primitiveDifference anchorOutput retained.output).name)
    (_pathFTC_original : pathFTC = retained.path.integralSum_eq_difference) :
    Equivalence.NamedEquivalent logOutput.name (Arithmetic.Mul.scaleName (⟨0, 1⟩ : Canonical) result.1).name ×
      Equivalence.NamedEquivalent (Integration.Path.Primitive.primitiveDifference anchorOutput retained.output).name
        (Arithmetic.Mul.scaleName (⟨0, 1⟩ : Canonical) result.1).name := by
  let source := logarithm.symm.trans (scaled.symm.trans
    (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
      (CoherentNamed.Coherence.exact (⟨0, 1⟩ : Canonical))
      (CoherentNamed.Coherence.exact (⟨0, 1⟩ : Canonical))
      wholeOutput result.1 (Equivalence.NamedEquivalent.refl _) angular))
  have pathPrograms : retained.path.programs = logWord := logWord_original.symm
  have output_eq : retained.path.integralSum = logOutput :=
    retained.path.integralSum_eq_outputSum.trans
      ((congrArg RefinementProgram.outputSum pathPrograms).trans logOutput_original.symm)
  have ftc : Equivalence.NamedEquivalent logOutput.name
      (Integration.Path.Primitive.primitiveDifference anchorOutput retained.output).name :=
    Eq.ndrec (motive := fun output : CoherentNamed => Equivalence.NamedEquivalent output.name
      (Integration.Path.Primitive.primitiveDifference anchorOutput retained.output).name)
      pathFTC output_eq
  exact ⟨source, ftc.symm.trans source⟩

/-- Construct the genuine signed-circle stages once and derive both original source and anchored endpoint meanings.

The endpoint is any signed rational, including zero. Source admission comes
from the original restoring windows and actual imaginary scaling; genuine
finite geometric comparison supplies the endpoint potential and independent
scan count. All preparation, program, observation and period data are the
supplied original caches. No path/observer or whole fold is reconstructed.
-/
def ofCurve_endpoint :
    Equivalence.NamedEquivalent logOutput.name (Arithmetic.Mul.scaleName (⟨0, 1⟩ : Canonical) result.1).name ×
      Equivalence.NamedEquivalent (Integration.Path.Primitive.primitiveDifference anchorOutput retained.output).name
        (Arithmetic.Mul.scaleName (⟨0, 1⟩ : Canonical) result.1).name :=
  let angular := Circle.Source.affine_endpoint_output_equivalent
      endpoint canonical period period_original items
      original occurrences inventory matrices matrices_original
      partials programs admitted geometric geometric_original
      physical defined points comparison entry
      inside radial radial_original initialPreparation prefixProgram
      prefixAdmitted raw periodFold actual raw_original
      period_original_fold actual_original headOutputs heads_original sourceOutput
      sourceOutput_original quarterOutputs quarters_original prefixOutput prefixOutput_original
      rawOutput_original periodOutput_original result resultOutput_original resultGeometric_original
      wholeSource windows windows_original wholeOutput wholeOutput_original
      wholeGeometric wholeGeometric_original
  let scaled := Program.Comparison.scaleProgram_output_equivalent_ofObservations (⟨0, 1⟩ : Canonical)
      wholeSource.program imaginaryProgram imaginaryProgram_original wholeOutput imaginaryOutput
      wholeGeometric imaginaryGeometric wholeOutput_original imaginaryOutput_original
      wholeGeometric_original imaginaryGeometric_original
  let logarithm := ofCurve_output_equivalent base baseNonzero logCurve logCurve_original endpoint
      anchorPoint anchorPoint_original anchor anchorOutput anchorOutput_original retained retained_original
      logWord logWord_original differential imaginaryProgram
      (Circle.Source.affine_imaginary_admits endpoint wholeSource imaginaryProgram imaginaryProgram_original)
      logHeads logHeads_original imaginaryOutput logOutput imaginaryOutput_original logOutput_original
      imaginaryGeometric logGeometric imaginaryGeometric_original logGeometric_original
  endpointOfComparisons
    (count := count) (endpoint := endpoint)
    (canonical := canonical) (period := period)
    (period_original := period_original) (items := items)
    (original := original) (occurrences := occurrences)
    (inventory := inventory) (matrices := matrices)
    (matrices_original := matrices_original) (partials := partials)
    (programs := programs) (admitted := admitted)
    (geometric := geometric) (geometric_original := geometric_original)
    (curve := curve) (physical := physical)
    (defined := defined) (points := points)
    (comparison := comparison) (entry := entry)
    (inside := inside) (radial := radial)
    (radial_original := radial_original) (initialPreparation := initialPreparation)
    (prefixProgram := prefixProgram) (prefixAdmitted := prefixAdmitted)
    (raw := raw) (periodFold := periodFold)
    (actual := actual) (raw_original := raw_original)
    (period_original_fold := period_original_fold) (actual_original := actual_original)
    (headOutputs := headOutputs) (heads_original := heads_original)
    (sourceOutput := sourceOutput) (sourceOutput_original := sourceOutput_original)
    (quarterOutputs := quarterOutputs) (quarters_original := quarters_original)
    (prefixOutput := prefixOutput) (prefixOutput_original := prefixOutput_original)
    (rawOutput_original := rawOutput_original) (periodOutput_original := periodOutput_original)
    (result := result) (resultOutput_original := resultOutput_original)
    (resultGeometric_original := resultGeometric_original) (wholeSource := wholeSource)
    (windows := windows) (windows_original := windows_original)
    (wholeOutput := wholeOutput) (wholeOutput_original := wholeOutput_original)
    (wholeGeometric := wholeGeometric) (wholeGeometric_original := wholeGeometric_original)
    (base := base) (baseNonzero := baseNonzero)
    (logCurve := logCurve) (logCurve_original := logCurve_original)
    (anchorPoint := anchorPoint) (anchorPoint_original := anchorPoint_original)
    (anchor := anchor) (anchorOutput := anchorOutput)
    (anchorOutput_original := anchorOutput_original) (retained := retained)
    (retained_original := retained_original) (logWord := logWord)
    (logWord_original := logWord_original) (differential := differential)
    (imaginaryProgram := imaginaryProgram) (imaginaryProgram_original := imaginaryProgram_original)
    (logHeads := logHeads) (logHeads_original := logHeads_original)
    (imaginaryOutput := imaginaryOutput) (logOutput := logOutput)
    (imaginaryOutput_original := imaginaryOutput_original) (logOutput_original := logOutput_original)
    (imaginaryGeometric := imaginaryGeometric) (logGeometric := logGeometric)
    (imaginaryGeometric_original := imaginaryGeometric_original) (logGeometric_original := logGeometric_original)
    angular rfl scaled rfl logarithm rfl retained.path.integralSum_eq_difference rfl

end Endpoint

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Segment.Source
