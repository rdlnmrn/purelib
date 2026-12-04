module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Cast
public import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.Domain
import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Local.Domain
public import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Local.Name
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.DyadicScaling
import Purelib.Data.Rat.Dyadic.Basic
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Approximation.Gaussian.Logarithm.Local.Primitive
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Integration.Polynomial.Gaussian.Cell.Spatial
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Approximation.Rat.Logarithm.Reduction

public import Purelib.Integration.Program.Gaussian.Rational.Affine

import Purelib.Approximation.Gaussian.Arithmetic.Mul

open Purelib

open Purelib.Approximation

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Local

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Local.Domain

open Purelib.Approximation.Gaussian.Name

open Purelib.Approximation.Gaussian.Name.Basic

open Purelib.Data.Rat

section
@[expose] public section

/-!
# Finite dyadic range reduction for the progressive logarithm

A logarithm needs branch information.  This module records that information
as one finite dyadic chart: a natural exponent, a scaling direction, and a
proof that every candidate at the displayed input state is carried into the
overlapping real interval `[1/2,2]`.

The output is the local finite logarithm of the scaled input plus or minus an
explicit natural multiple of the independently generated finite `log 2`
samples.  No completed logarithm, limiting value, or infinite functional
equation appears in the construction.
-/

namespace Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.Name

/-- The local finite logarithm stream at the exact rational input `2`. -/
def logTwo : Gaussian.Name.Basic.Named :=
  Local.Name.named
    (Named.exact ⟨2, 0⟩)
    (Chart.exact 2 (by decide) le_rfl)

/-- Signed finite correction coefficient. Downscaling gives `log(x / 2^n) + n log 2`; upscaling gives `log(2^n x) - n
log 2`. -/
def correctionCoefficient (direction :
  Dyadic.Basic.Direction)
    (exponent : Nat) : Data.Gaussian.Basic.Canonical :=
  match direction with
  | .down => ⟨(exponent : Fraction.Rational), 0⟩
  | .up => ⟨-(exponent : Fraction.Rational), 0⟩

/-- Multiply the exact signed dyadic exponent coefficient by the independently generated finite logarithm-of-two name.
-/
def correction (direction :
  Dyadic.Basic.Direction) (exponent : Nat) : Gaussian.Name.Basic.Named :=
  Named.mul
    (Named.exact
      (correctionCoefficient direction exponent))
        logTwo

/-- Global finite logarithm output from one explicit branch-safe dyadic chart. -/
def named (input :
  Gaussian.Name.Basic.Named) (chart : Domain.DyadicChart input) : Gaussian.Name.Basic.Named :=
  Named.add
    (Local.Name.named
      (DyadicScaling.scaledInput input chart.direction chart.exponent) chart.localChart)
    (correction chart.direction chart.exponent)
end Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.Name

end

public section

namespace Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.Name

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat

/-- The original downward correction coefficient reads the same finite integer cast.

Both scalar coordinates retain the original canonical cast operations.
The equality identifies the computed rational exponent with the Gaussian
integer coefficient used by an ordered finite source-period fold.
-/
theorem correctionCoefficient_down (count : Nat) :
    correctionCoefficient .down count = ((count : Int) : Canonical) := by
  apply Basic.ext
  · change (count : Fraction.Rational) = (((count : Int) : Canonical)).re
    rewrite [Cast.gaussian_int_re, Fraction.Cast.intCast_eq_fromInt, Fraction.Cast.natCast_eq_fromInt]
    rfl
  · change (0 : Fraction.Rational) = (((count : Int) : Canonical)).im
    exact (Cast.intCast_im _).symm

/-- The original upward correction coefficient reads the negative finite integer cast.

The original real and imaginary coordinate laws retain the signed
coefficient rather than selecting it from logarithm or exponential output.
-/
theorem correctionCoefficient_up (count : Nat) :
    correctionCoefficient .up count = -((count : Int) : Canonical) := by
  apply Basic.ext
  · change -(count : Fraction.Rational) = (-((count : Int) : Canonical)).re
    rewrite [Basic.neg_re, Cast.gaussian_int_re, Fraction.Cast.intCast_eq_fromInt, Fraction.Cast.natCast_eq_fromInt]
    rfl
  · change (0 : Fraction.Rational) = (-((count : Int) : Canonical)).im
    rewrite [Basic.neg_im, Cast.intCast_im]
    rfl

end Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.Name

end

public section

namespace Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.Name

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Approximation.Rat.Logarithm
open Purelib.Riemann.Periods

/-- A supplied original local primitive output names the original exact logarithm-of-two stream.

The same retained source polynomial stages, programme, endpoint source and
observations certify the actual finite FTC. Both saved controllers have
their exact original primitive and exact-input naming factory equations;
the operation composes them without preparing any stage or observation.
-/
def program_output_equivalent_ofObservations (reduced : Canonical)
    (reducedOriginal : reduced = coordinate (Reduction.reducedArgument 2))
    (bound : normSq reduced ≤ 1 / 9)
    (sourceCoordinate : Cell.Spatial.Coordinate 0 reduced)
    (stages : ∀ depth, Primitive.Stage sourceCoordinate depth)
    (program : RefinementProgram) (programOriginal : program = Primitive.program stages (by decide) bound)
    (source : GeometricApproximation) (sourceOriginal : source = Primitive.source reduced bound)
    (output : CoherentNamed) (geometric : GeometricApproximation)
    (outputOriginal : output = program.output) (geometricOriginal : geometric = program.geometric)
    (comparison : NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name)
    (comparisonOriginal : comparison = Comparison.output_equivalent_geometric_ofObservations
      program output geometric outputOriginal geometricOriginal)
    (primitiveMeaning : NamedEquivalent output.name (PeriodMatrix.geometricNamed source).name)
    (_primitiveMeaningOriginal : primitiveMeaning = Primitive.output_equivalent_source_ofObservations
      stages bound program programOriginal source sourceOriginal output geometric outputOriginal geometricOriginal
      comparison comparisonOriginal)
    (sourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed source).name logTwo)
    (_sourceMeaningOriginal : sourceMeaning = Local.Name.source_equivalent_ofExact
      (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (by decide) (by decide)) 2
      (fun candidate possible => possible) reduced reducedOriginal bound source sourceOriginal) :
    NamedEquivalent output.name logTwo :=
  primitiveMeaning.trans sourceMeaning

/-- The all-input naming adopter preserves the complete original two-controller composition. -/
theorem program_output_equivalent_ofObservations_original (reduced : Canonical)
    (reducedOriginal : reduced = coordinate (Reduction.reducedArgument 2))
    (bound : normSq reduced ≤ 1 / 9)
    (sourceCoordinate : Cell.Spatial.Coordinate 0 reduced)
    (stages : ∀ depth, Primitive.Stage sourceCoordinate depth)
    (program : RefinementProgram) (programOriginal : program = Primitive.program stages (by decide) bound)
    (source : GeometricApproximation) (sourceOriginal : source = Primitive.source reduced bound)
    (output : CoherentNamed) (geometric : GeometricApproximation)
    (outputOriginal : output = program.output) (geometricOriginal : geometric = program.geometric)
    (comparison : NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name)
    (comparisonOriginal : comparison = Comparison.output_equivalent_geometric_ofObservations
      program output geometric outputOriginal geometricOriginal)
    (primitiveMeaning : NamedEquivalent output.name (PeriodMatrix.geometricNamed source).name)
    (primitiveMeaningOriginal : primitiveMeaning = Primitive.output_equivalent_source_ofObservations
      stages bound program programOriginal source sourceOriginal output geometric outputOriginal geometricOriginal
      comparison comparisonOriginal)
    (sourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed source).name logTwo)
    (sourceMeaningOriginal : sourceMeaning = Local.Name.source_equivalent_ofExact
      (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (by decide) (by decide)) 2
      (fun candidate possible => possible) reduced reducedOriginal bound source sourceOriginal) :
    program_output_equivalent_ofObservations reduced reducedOriginal bound sourceCoordinate stages program
      programOriginal source sourceOriginal output geometric outputOriginal geometricOriginal comparison
      comparisonOriginal primitiveMeaning primitiveMeaningOriginal sourceMeaning sourceMeaningOriginal =
        primitiveMeaning.trans sourceMeaning := by
  exact Eq.trans rfl rfl

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Arithmetic

section

variable (reference : RefinementProgram)
variable (unit : RefinementProgram)
variable (localProgram : RefinementProgram)
variable (first : Rational → Canonical)
variable (second : Rational → Canonical)
variable (third : Rational → Canonical)
variable (referenceAdmitted : reference.Admits first)
variable (unitAdmitted : unit.Admits second)
variable (reduced : Canonical)
variable (reducedOriginal : reduced = coordinate (Reduction.reducedArgument 2))
variable (bound : normSq reduced ≤ 1 / 9)
variable (sourceCoordinate : Cell.Spatial.Coordinate 0 reduced)
variable (localStages : ∀ depth, Primitive.Stage sourceCoordinate depth)
variable (localProgramOriginal : localProgram = Primitive.program localStages (by decide) bound)
variable (thirdOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
    (reduced - 0) * (2 / (1 - (Affine.line 0 (reduced - 0) time) ^ 2)) = third time)
variable (referenceStages : ∀ depth, RefinementProgram.PrimitiveStage reference depth)
variable (map : Rational → Rational)
variable (tangent : Rational → Rational)
variable (initial : Rational)
variable (terminal : Rational)
variable (initial_eq : map 0 = initial)
variable (terminal_eq : map 1 = terminal)
variable (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1)
variable (tangentBound : Rational)
variable (displacementBound : Rational)
variable (remainderBound : Rational)
variable (tangentNonnegative : 0 ≤ tangentBound)
variable (remainderNonnegative : 0 ≤ remainderBound)
variable (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
variable (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
variable (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
variable (intervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
    second time = first (initial + (terminal - initial) * time) * (⟨terminal - initial, 0⟩ : Canonical))
variable (mappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
    third time = first (map time) * (⟨tangent time, 0⟩ : Canonical))
variable (payment : Rational)
variable (paymentOriginal : payment = 8 * ((tangentBound + (terminal - initial) ^ 2) *
    reference.errorScale + unit.errorScale + localProgram.errorScale))
variable (unitHead : CoherentNamed)
variable (localHead : CoherentNamed)
variable (unitGeometric : GeometricApproximation)
variable (localGeometric : GeometricApproximation)
variable (unitHeadOriginal : unitHead = unit.output)
variable (localHeadOriginal : localHead = localProgram.output)
variable (unitGeometricOriginal : unitGeometric = unit.geometric)
variable (localGeometricOriginal : localGeometric = localProgram.geometric)
variable (unitCompared : NamedEquivalent unitHead.name unitGeometric.toApproximation.toNamed)
variable (unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
    unit unitHead unitGeometric unitHeadOriginal unitGeometricOriginal)
variable (localCompared : NamedEquivalent localHead.name localGeometric.toApproximation.toNamed)
variable (localComparedOriginal : localCompared = Comparison.output_equivalent_geometric_ofObservations
    localProgram localHead localGeometric localHeadOriginal localGeometricOriginal)
variable (localSource : GeometricApproximation)
variable (localSourceOriginal : localSource = Primitive.source reduced bound)
variable (primitiveMeaning : NamedEquivalent localHead.name (PeriodMatrix.geometricNamed localSource).name)
variable (primitiveMeaningOriginal : primitiveMeaning = Primitive.output_equivalent_source_ofObservations
    localStages bound localProgram localProgramOriginal localSource localSourceOriginal localHead localGeometric
    localHeadOriginal localGeometricOriginal localCompared localComparedOriginal)
variable (sourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed localSource).name logTwo)
variable (sourceMeaningOriginal : sourceMeaning = Local.Name.source_equivalent_ofExact
    (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (by decide) (by decide)) 2
    (fun candidate possible => possible) reduced reducedOriginal bound localSource localSourceOriginal)

namespace Calibration

/-- Exact provenance of a supplied unit-to-local programme controller.

The original common-reference primitive, genuine source admissions,
formal coefficient chains and C1 bounds determine this factory. The local
programme admission is derived from its retained polynomial stages.
-/
abbrev UnitOriginal (unitMeaning : NamedEquivalent unitHead.name localHead.name) : Prop :=
  unitMeaning = RefinementProgram.PrimitiveStage.interval_output_equivalent_ofObservations
      (source := reference) (interval := unit) (target := localProgram) (first := first) (second := second)
      (third := third) (sourceAdmitted := referenceAdmitted) (intervalAdmitted := unitAdmitted)
      (targetAdmitted := by
        have admitted : localProgram.Admits (fun time =>
            (reduced - 0) * (2 / (1 - (Affine.line 0 (reduced - 0) time) ^ 2))) := by
          rewrite [localProgramOriginal]
          exact Primitive.program_admitted localStages (by decide) bound
        exact admitted.congr thirdOriginal)
      (map := map) (tangent := tangent) (initial := initial) (terminal := terminal) (initial_eq := initial_eq)
      (terminal_eq := terminal_eq) (inside := inside) (tangentBound := tangentBound)
      (displacementBound := displacementBound) (remainderBound := remainderBound)
      (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
      (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
      (intervalChain := intervalChain) (mappedChain := mappedChain) (stages := referenceStages)
      (payment := payment) (paymentOriginal := paymentOriginal) (intervalOutput := unitHead)
      (targetOutput := localHead) (intervalGeometric := unitGeometric) (targetGeometric := localGeometric)
      (intervalOutputOriginal := unitHeadOriginal) (targetOutputOriginal := localHeadOriginal)
      (intervalGeometricOriginal := unitGeometricOriginal) (targetGeometricOriginal := localGeometricOriginal)
      (intervalComparison := unitCompared) (_intervalComparisonOriginal := unitComparedOriginal)
      (targetComparison := localCompared) (_targetComparisonOriginal := localComparedOriginal)

/-- Exact provenance of a supplied original local-programme logarithm-of-two naming controller.

The retained original primitive and exact-input2 source-naming factories
certify this same controller, rather than assuming a logarithm reading.
-/
abbrev LocalOriginal (localMeaning : NamedEquivalent localHead.name logTwo) : Prop :=
  localMeaning = program_output_equivalent_ofObservations reduced reducedOriginal bound sourceCoordinate localStages
      localProgram localProgramOriginal localSource localSourceOriginal localHead localGeometric
      localHeadOriginal localGeometricOriginal localCompared localComparedOriginal
      primitiveMeaning primitiveMeaningOriginal sourceMeaning sourceMeaningOriginal

end Calibration

/-- A completed unit logarithm calibration with its original two-factory provenance.

This reducible view retains exactly one original completed comparison.
Its index includes the original programme/head/geometric caches, actual
reference stages, coefficient admissions/maps/C1 bounds and both saved
factory equations. It creates no source, chart, path or programme owner.
-/
@[expose] def Calibration (unitMeaning : NamedEquivalent unitHead.name localHead.name)
    (_unitOriginal : Calibration.UnitOriginal
    (reference := reference) (unit := unit) (localProgram := localProgram) (first := first) (second := second)
    (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (bound := bound) (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitGeometric) (localGeometric := localGeometric) (unitHeadOriginal := unitHeadOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitGeometricOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal)
    unitMeaning)
    (localMeaning : NamedEquivalent localHead.name logTwo)
    (_localOriginal : Calibration.LocalOriginal
    (localProgram := localProgram) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (localHead := localHead) (localGeometric := localGeometric)
    (localHeadOriginal := localHeadOriginal) (localGeometricOriginal := localGeometricOriginal)
    (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
    (localSource := localSource) (localSourceOriginal := localSourceOriginal)
    (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
    (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
    localMeaning) :=
  {actual : NamedEquivalent unitHead.name logTwo // actual = unitMeaning.trans localMeaning}

variable (unitMeaning : NamedEquivalent unitHead.name localHead.name)
variable (unitOriginal : Calibration.UnitOriginal
    (reference := reference) (unit := unit) (localProgram := localProgram) (first := first) (second := second)
    (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (bound := bound) (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitGeometric) (localGeometric := localGeometric) (unitHeadOriginal := unitHeadOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitGeometricOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal)
    unitMeaning)
variable (localMeaning : NamedEquivalent localHead.name logTwo)
variable (localOriginal : Calibration.LocalOriginal
    (localProgram := localProgram) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (localHead := localHead) (localGeometric := localGeometric)
    (localHeadOriginal := localHeadOriginal) (localGeometricOriginal := localGeometricOriginal)
    (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
    (localSource := localSource) (localSourceOriginal := localSourceOriginal)
    (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
    (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
    localMeaning)

namespace Calibration

variable {reference unit localProgram first second third referenceAdmitted unitAdmitted reduced}
variable {reducedOriginal bound sourceCoordinate localStages localProgramOriginal thirdOriginal}
variable {referenceStages map tangent initial terminal initial_eq terminal_eq inside tangentBound}
variable {displacementBound remainderBound tangentNonnegative remainderNonnegative tangent_le displacement}
variable {remainder intervalChain mappedChain payment paymentOriginal unitHead localHead unitGeometric}
variable {localGeometric unitHeadOriginal localHeadOriginal unitGeometricOriginal localGeometricOriginal}
variable {unitCompared unitComparedOriginal localCompared localComparedOriginal localSource}
variable {localSourceOriginal primitiveMeaning primitiveMeaningOriginal sourceMeaning sourceMeaningOriginal}
variable {unitMeaning unitOriginal localMeaning localOriginal}

/-- Adopt the same already-completed calibration and its whole original composition equation.

No controller or observation is prepared. The original two saved
controllers and their genuine factory equations remain correctness indices.
-/
def ofCaches (meaning : NamedEquivalent unitHead.name logTwo)
    (meaningOriginal : meaning = unitMeaning.trans localMeaning) :
    Calibration
    (reference := reference) (unit := unit) (localProgram := localProgram) (first := first) (second := second)
    (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitGeometric) (localGeometric := localGeometric) (unitHeadOriginal := unitHeadOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitGeometricOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitOriginal localMeaning localOriginal :=
  ⟨meaning, meaningOriginal⟩

/-- Compute only the missing composition of the two supplied genuine original controllers once. -/
def prepare : Calibration
    (reference := reference) (unit := unit) (localProgram := localProgram) (first := first) (second := second)
    (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitGeometric) (localGeometric := localGeometric) (unitHeadOriginal := unitHeadOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitGeometricOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitOriginal localMeaning localOriginal :=
  let meaning := unitMeaning.trans localMeaning
  ofCaches
    (reference := reference) (unit := unit) (localProgram := localProgram) (first := first) (second := second)
    (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitGeometric) (localGeometric := localGeometric) (unitHeadOriginal := unitHeadOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitGeometricOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    (unitMeaning := unitMeaning) (unitOriginal := unitOriginal)
    (localMeaning := localMeaning) (localOriginal := localOriginal) meaning rfl

/-- Read the same retained completed unit-to-logarithm-of-two controller. -/
def meaning (actual : Calibration
    (reference := reference) (unit := unit) (localProgram := localProgram) (first := first) (second := second)
    (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitGeometric) (localGeometric := localGeometric) (unitHeadOriginal := unitHeadOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitGeometricOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitOriginal localMeaning localOriginal) :
    NamedEquivalent unitHead.name logTwo := actual.val

/-- The saved calibration is exactly the original two-controller composition. -/
theorem meaning_original (actual : Calibration
    (reference := reference) (unit := unit) (localProgram := localProgram) (first := first) (second := second)
    (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitGeometric) (localGeometric := localGeometric) (unitHeadOriginal := unitHeadOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitGeometricOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitOriginal localMeaning localOriginal) :
    meaning actual = unitMeaning.trans localMeaning := actual.property

/-- Derive the original coefficient-one period row from the same completed genuine calibration.

This operation computes the same finite coherent multiplication-unit
comparison and trans composition once. A count fold can adopt the saved
row without repeating either original controller construction.
-/
def unitReading (actual : Calibration
    (reference := reference) (unit := unit) (localProgram := localProgram) (first := first) (second := second)
    (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitGeometric) (localGeometric := localGeometric) (unitHeadOriginal := unitHeadOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitGeometricOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitOriginal localMeaning localOriginal)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = logTwo) :
    NamedEquivalent unitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) periodName).name :=
  (let actualMeaning : NamedEquivalent unitHead.name periodName.name := by
     rewrite [periodOriginal]
     exact meaning
       (reference := reference) (unit := unit) (localProgram := localProgram) (first := first)
       (second := second) (third := third) (referenceAdmitted := referenceAdmitted)
       (unitAdmitted := unitAdmitted) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
       (sourceCoordinate := sourceCoordinate) (localStages := localStages)
       (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
       (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
       (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
       (tangentBound := tangentBound) (displacementBound := displacementBound)
       (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
       (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
       (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
       (payment := payment) (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
       (unitGeometric := unitGeometric) (localGeometric := localGeometric)
       (unitHeadOriginal := unitHeadOriginal) (localHeadOriginal := localHeadOriginal)
       (unitGeometricOriginal := unitGeometricOriginal) (localGeometricOriginal := localGeometricOriginal)
       (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
       (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
       (localSource := localSource) (localSourceOriginal := localSourceOriginal)
       (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
       (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
       (unitMeaning := unitMeaning) (unitOriginal := unitOriginal)
       (localMeaning := localMeaning) (localOriginal := localOriginal) actual
   actualMeaning.trans (Mul.coherentMul_one_left periodName).symm)

/-- The period row retains the complete original calibrated coefficient-one composition. -/
theorem unitReading_original (actual : Calibration
    (reference := reference) (unit := unit) (localProgram := localProgram) (first := first) (second := second)
    (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitGeometric) (localGeometric := localGeometric) (unitHeadOriginal := unitHeadOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitGeometricOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitOriginal localMeaning localOriginal)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = logTwo) :
    unitReading
      (reference := reference) (unit := unit) (localProgram := localProgram) (first := first)
      (second := second) (third := third) (referenceAdmitted := referenceAdmitted)
      (unitAdmitted := unitAdmitted) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
      (unitGeometric := unitGeometric) (localGeometric := localGeometric)
      (unitHeadOriginal := unitHeadOriginal) (localHeadOriginal := localHeadOriginal)
      (unitGeometricOriginal := unitGeometricOriginal) (localGeometricOriginal := localGeometricOriginal)
      (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
      (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
      (localSource := localSource) (localSourceOriginal := localSourceOriginal)
      (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
      (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitOriginal := unitOriginal)
      (localMeaning := localMeaning) (localOriginal := localOriginal) actual periodName periodOriginal =
  (let actualMeaning : NamedEquivalent unitHead.name periodName.name := by
     rewrite [periodOriginal]
     exact meaning
       (reference := reference) (unit := unit) (localProgram := localProgram) (first := first)
       (second := second) (third := third) (referenceAdmitted := referenceAdmitted)
       (unitAdmitted := unitAdmitted) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
       (sourceCoordinate := sourceCoordinate) (localStages := localStages)
       (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
       (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
       (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
       (tangentBound := tangentBound) (displacementBound := displacementBound)
       (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
       (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
       (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
       (payment := payment) (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
       (unitGeometric := unitGeometric) (localGeometric := localGeometric)
       (unitHeadOriginal := unitHeadOriginal) (localHeadOriginal := localHeadOriginal)
       (unitGeometricOriginal := unitGeometricOriginal) (localGeometricOriginal := localGeometricOriginal)
       (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
       (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
       (localSource := localSource) (localSourceOriginal := localSourceOriginal)
       (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
       (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
       (unitMeaning := unitMeaning) (unitOriginal := unitOriginal)
       (localMeaning := localMeaning) (localOriginal := localOriginal) actual
   actualMeaning.trans (Mul.coherentMul_one_left periodName).symm) := by
  exact Eq.trans rfl rfl

/-- Adoption retains the entire supplied completed controller value. -/
theorem ofCaches_original (actual : NamedEquivalent unitHead.name logTwo)
    (actualOriginal : actual = unitMeaning.trans localMeaning) :
    ofCaches
      (reference := reference) (unit := unit) (localProgram := localProgram) (first := first)
      (second := second) (third := third) (referenceAdmitted := referenceAdmitted)
      (unitAdmitted := unitAdmitted) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
      (unitGeometric := unitGeometric) (localGeometric := localGeometric)
      (unitHeadOriginal := unitHeadOriginal) (localHeadOriginal := localHeadOriginal)
      (unitGeometricOriginal := unitGeometricOriginal) (localGeometricOriginal := localGeometricOriginal)
      (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
      (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
      (localSource := localSource) (localSourceOriginal := localSourceOriginal)
      (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
      (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitOriginal := unitOriginal)
      (localMeaning := localMeaning) (localOriginal := localOriginal) actual actualOriginal =
      (⟨actual, actualOriginal⟩ : Calibration
    (reference := reference) (unit := unit) (localProgram := localProgram) (first := first) (second := second)
    (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitGeometric) (localGeometric := localGeometric) (unitHeadOriginal := unitHeadOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitGeometricOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitOriginal localMeaning localOriginal) := by
  exact Eq.trans rfl rfl

/-- Preparation preserves the complete original once-computed composition with its certificate. -/
theorem prepare_original : prepare
      (reference := reference) (unit := unit) (localProgram := localProgram) (first := first)
      (second := second) (third := third) (referenceAdmitted := referenceAdmitted)
      (unitAdmitted := unitAdmitted) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
      (unitGeometric := unitGeometric) (localGeometric := localGeometric)
      (unitHeadOriginal := unitHeadOriginal) (localHeadOriginal := localHeadOriginal)
      (unitGeometricOriginal := unitGeometricOriginal) (localGeometricOriginal := localGeometricOriginal)
      (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
      (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
      (localSource := localSource) (localSourceOriginal := localSourceOriginal)
      (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
      (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitOriginal := unitOriginal)
      (localMeaning := localMeaning) (localOriginal := localOriginal) =
      (let actual := unitMeaning.trans localMeaning
       ⟨actual, rfl⟩ : Calibration
    (reference := reference) (unit := unit) (localProgram := localProgram) (first := first) (second := second)
    (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitGeometric) (localGeometric := localGeometric) (unitHeadOriginal := unitHeadOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitGeometricOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitOriginal localMeaning localOriginal) := by
  exact Eq.trans rfl rfl

end Calibration

end

end Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.Name

end
