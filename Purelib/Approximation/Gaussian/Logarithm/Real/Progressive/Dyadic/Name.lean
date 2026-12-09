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

namespace Calibration

set_option genInjectivity false in
/-- Retained local logarithm-of-two primitive programme, stages and coefficient provenance. -/
structure LocalProgram where
  /-- The reduced Cayley endpoint coordinate of `2`. -/
  reduced : Canonical
  /-- Provenance identifying `reduced` with the canonical reduced argument of `2`. -/
  reducedOriginal : reduced = coordinate (Reduction.reducedArgument 2)
  /-- Disk bound keeping `reduced` inside the local primitive convergence ball. -/
  bound : normSq reduced ≤ 1 / 9
  /-- Spatial coordinate from zero to `reduced`. -/
  sourceCoordinate : Cell.Spatial.Coordinate 0 reduced
  /-- Local primitive polynomial stages along `sourceCoordinate`. -/
  stages : ∀ depth, Primitive.Stage sourceCoordinate depth
  /-- The local finite primitive refinement programme. -/
  program : RefinementProgram
  /-- Provenance identifying `program` with the staged primitive construction. -/
  programOriginal : program = Primitive.program stages (by decide) bound
  /-- The local target integrand coefficient on the unit interval. -/
  third : Rational → Canonical
  /-- Pointwise agreement of `third` with the reduced local logarithm differential. -/
  thirdOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
    (reduced - 0) * (2 / (1 - (Affine.line 0 (reduced - 0) time) ^ 2)) = third time

set_option genInjectivity false in
/-- Exact factory-provenance equations for the retained observations and controllers of `localProgram`. -/
structure LocalObservationsLaws (localProgram : LocalProgram) (head : CoherentNamed)
    (geometric : GeometricApproximation)
    (compared : NamedEquivalent head.name geometric.toApproximation.toNamed)
    (source : GeometricApproximation)
    (primitiveMeaning : NamedEquivalent head.name (PeriodMatrix.geometricNamed source).name)
    (sourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed source).name logTwo) : Prop where
  /-- Provenance identifying `head` with `localProgram.program.output`. -/
  head_eq : head = localProgram.program.output
  /-- Provenance identifying `geometric` with `localProgram.program.geometric`. -/
  geometric_eq : geometric = localProgram.program.geometric
  /-- Factory provenance of `compared`. -/
  compared_eq : compared = Comparison.output_equivalent_geometric_ofObservations
    localProgram.program head geometric head_eq geometric_eq
  /-- Provenance identifying `source` with `Primitive.source`. -/
  source_eq : source = Primitive.source localProgram.reduced localProgram.bound
  /-- Factory provenance of `primitiveMeaning`. -/
  primitiveMeaning_eq : primitiveMeaning = Primitive.output_equivalent_source_ofObservations
    localProgram.stages localProgram.bound localProgram.program localProgram.programOriginal source source_eq
    head geometric head_eq geometric_eq compared compared_eq
  /-- Exact-input naming factory provenance of `sourceMeaning`. -/
  sourceMeaning_eq : sourceMeaning = Local.Name.source_equivalent_ofExact
    (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (by decide) (by decide)) 2
    (fun _candidate possible => possible) localProgram.reduced localProgram.reducedOriginal
    localProgram.bound source source_eq

set_option genInjectivity false in
/-- Retained observations, source stream and two naming controllers of the local primitive programme. -/
structure LocalObservations (localProgram : LocalProgram) where
  /-- Completed output head of the local programme. -/
  head : CoherentNamed
  /-- Completed geometric stream of the local programme. -/
  geometric : GeometricApproximation
  /-- Completed output-to-geometric comparison controller for the local programme. -/
  compared : NamedEquivalent head.name geometric.toApproximation.toNamed
  /-- Retained local primitive geometric source stream. -/
  source : GeometricApproximation
  /-- Equivalence from `head` to the retained local primitive source stream. -/
  primitiveMeaning : NamedEquivalent head.name (PeriodMatrix.geometricNamed source).name
  /-- Equivalence from the retained local source stream to `logTwo`. -/
  sourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed source).name logTwo
  /-- Exact factory-provenance equations for the retained observations and controllers. -/
  laws : LocalObservationsLaws localProgram head geometric compared source primitiveMeaning sourceMeaning

namespace LocalObservations

/-- Provenance identifying `head` with `localProgram.program.output`. -/
theorem headOriginal {localProgram : LocalProgram} (obs : LocalObservations localProgram) :
    obs.head = localProgram.program.output :=
  obs.laws.head_eq

/-- Provenance identifying `geometric` with `localProgram.program.geometric`. -/
theorem geometricOriginal {localProgram : LocalProgram} (obs : LocalObservations localProgram) :
    obs.geometric = localProgram.program.geometric :=
  obs.laws.geometric_eq

/-- Factory provenance of `compared`. -/
theorem comparedOriginal {localProgram : LocalProgram} (obs : LocalObservations localProgram) :
    obs.compared = Comparison.output_equivalent_geometric_ofObservations
      localProgram.program obs.head obs.geometric obs.headOriginal obs.geometricOriginal :=
  obs.laws.compared_eq

/-- Provenance identifying `source` with `Primitive.source`. -/
theorem sourceOriginal {localProgram : LocalProgram} (obs : LocalObservations localProgram) :
    obs.source = Primitive.source localProgram.reduced localProgram.bound :=
  obs.laws.source_eq

/-- Factory provenance of `primitiveMeaning`. -/
theorem primitiveMeaningOriginal {localProgram : LocalProgram} (obs : LocalObservations localProgram) :
    obs.primitiveMeaning = Primitive.output_equivalent_source_ofObservations
      localProgram.stages localProgram.bound localProgram.program localProgram.programOriginal
      obs.source obs.sourceOriginal obs.head obs.geometric obs.headOriginal obs.geometricOriginal
      obs.compared obs.comparedOriginal :=
  obs.laws.primitiveMeaning_eq

/-- Exact-input naming factory provenance of `sourceMeaning`. -/
theorem sourceMeaningOriginal {localProgram : LocalProgram} (obs : LocalObservations localProgram) :
    obs.sourceMeaning = Local.Name.source_equivalent_ofExact
      (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (by decide) (by decide)) 2
      (fun _candidate possible => possible) localProgram.reduced localProgram.reducedOriginal
      localProgram.bound obs.source obs.sourceOriginal :=
  obs.laws.sourceMeaning_eq

end LocalObservations

set_option genInjectivity false in
/-- Endpoint, range-containment and nonnegativity laws for a C1 reparameterization. -/
structure ReparameterizationLaws (map : Rational → Rational)
    (initial terminal tangentBound remainderBound : Rational) : Prop where
  /-- Endpoint agreement `map 0 = initial`. -/
  initial_eq : map 0 = initial
  /-- Endpoint agreement `map 1 = terminal`. -/
  terminal_eq : map 1 = terminal
  /-- Containment of `map` in the unit reference interval. -/
  inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1
  /-- Nonnegativity of `tangentBound`. -/
  tangentNonnegative : 0 ≤ tangentBound
  /-- Nonnegativity of `remainderBound`. -/
  remainderNonnegative : 0 ≤ remainderBound

set_option genInjectivity false in
/-- Retained C1 reparameterization map, endpoints and scalar error budgets on the unit interval. -/
structure Reparameterization where
  /-- Reparameterization map from the unit interval into the reference interval. -/
  map : Rational → Rational
  /-- Formal derivative of `map` on the unit interval. -/
  tangent : Rational → Rational
  /-- Image of the initial endpoint `0`. -/
  initial : Rational
  /-- Image of the terminal endpoint `1`. -/
  terminal : Rational
  /-- Upper bound for `tangent time ^ 2`. -/
  tangentBound : Rational
  /-- Lipschitz squared-displacement constant for `map`. -/
  displacementBound : Rational
  /-- Quadratic Taylor remainder constant for `map` and `tangent`. -/
  remainderBound : Rational
  /-- Endpoint, range-containment and nonnegativity laws for this reparameterization. -/
  laws : ReparameterizationLaws map initial terminal tangentBound remainderBound

namespace Reparameterization

/-- Endpoint agreement `map 0 = initial`. -/
theorem initial_eq (reparam : Reparameterization) : reparam.map 0 = reparam.initial :=
  reparam.laws.initial_eq

/-- Endpoint agreement `map 1 = terminal`. -/
theorem terminal_eq (reparam : Reparameterization) : reparam.map 1 = reparam.terminal :=
  reparam.laws.terminal_eq

/-- Containment of `map` in the unit reference interval. -/
theorem inside (reparam : Reparameterization) :
    ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ reparam.map time ∧ reparam.map time ≤ 1 :=
  reparam.laws.inside

/-- Nonnegativity of `tangentBound`. -/
theorem tangentNonnegative (reparam : Reparameterization) : 0 ≤ reparam.tangentBound :=
  reparam.laws.tangentNonnegative

/-- Nonnegativity of `remainderBound`. -/
theorem remainderNonnegative (reparam : Reparameterization) : 0 ≤ reparam.remainderBound :=
  reparam.laws.remainderNonnegative

end Reparameterization

set_option genInjectivity false in
/-- Quantitative C1 bounds and coefficient chain laws for a supplied reparameterization. -/
structure ReparameterizationBounds (first second third : Rational → Canonical)
    (reparam : Reparameterization) where
  /-- Uniform squared-tangent bound on the unit interval. -/
  tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → reparam.tangent time ^ 2 ≤ reparam.tangentBound
  /-- Uniform squared-displacement bound on the unit interval. -/
  displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (reparam.map x - reparam.map y) ^ 2 ≤ reparam.displacementBound * (x - y) ^ 2
  /-- Uniform quadratic Taylor remainder bound on the unit interval. -/
  remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (reparam.map x - reparam.map y - reparam.tangent y * (x - y)) ^ 2 ≤
      reparam.remainderBound * (x - y) ^ 4
  /-- Affine subinterval coefficient chain from `first` to `second`. -/
  intervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
    second time = first (reparam.initial + (reparam.terminal - reparam.initial) * time) *
      (⟨reparam.terminal - reparam.initial, 0⟩ : Canonical)
  /-- Nonlinear reparameterized coefficient chain from `first` to `third`. -/
  mappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
    third time = first (reparam.map time) * (⟨reparam.tangent time, 0⟩ : Canonical)

set_option genInjectivity false in
/-- Shared-reference programme, admissions, reparameterization and payment linking unit and local programmes. -/
structure ReferenceTransfer (unit : RefinementProgram) (localProgram : LocalProgram) where
  /-- Shared enclosing reference refinement programme. -/
  reference : RefinementProgram
  /-- Integrand coefficient admitted by `reference`. -/
  first : Rational → Canonical
  /-- Integrand coefficient admitted by `unit`. -/
  second : Rational → Canonical
  /-- Admission of `first` by `reference`. -/
  referenceAdmitted : reference.Admits first
  /-- Admission of `second` by `unit`. -/
  unitAdmitted : unit.Admits second
  /-- Retained primitive stages of `reference` at every depth. -/
  referenceStages : ∀ depth, RefinementProgram.PrimitiveStage reference depth
  /-- C1 reparameterization map and scalar budget constants. -/
  reparam : Reparameterization
  /-- Quantitative C1 bounds and formal coefficient chain identities. -/
  bounds : ReparameterizationBounds first second localProgram.third reparam
  /-- Total sample-comparison payment across `reference`, `unit` and `localProgram`. -/
  payment : Rational
  /-- Provenance formula identifying `payment` from programme error scales and map bounds. -/
  paymentOriginal : payment = 8 * ((reparam.tangentBound + (reparam.terminal - reparam.initial) ^ 2) *
    reference.errorScale + unit.errorScale + localProgram.program.errorScale)

/-- Exact provenance of a supplied unit-to-local programme controller.

The original common-reference primitive, genuine source admissions,
formal coefficient chains and C1 bounds determine this factory. The local
programme admission is derived from its retained polynomial stages.
-/
abbrev UnitOriginal {unit : RefinementProgram} {unitHead : CoherentNamed}
    {unitGeometric : GeometricApproximation}
    (unitHeadOriginal : unitHead = unit.output)
    (unitGeometricOriginal : unitGeometric = unit.geometric)
    {unitCompared : NamedEquivalent unitHead.name unitGeometric.toApproximation.toNamed}
    (unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
      unit unitHead unitGeometric unitHeadOriginal unitGeometricOriginal)
    (localProgram : LocalProgram) (localObs : LocalObservations localProgram)
    (transfer : ReferenceTransfer unit localProgram)
    (unitMeaning : NamedEquivalent unitHead.name localObs.head.name) : Prop :=
  unitMeaning = RefinementProgram.PrimitiveStage.interval_output_equivalent_ofObservations
      (source := transfer.reference) (interval := unit) (target := localProgram.program)
      (first := transfer.first) (second := transfer.second) (third := localProgram.third)
      (sourceAdmitted := transfer.referenceAdmitted) (intervalAdmitted := transfer.unitAdmitted)
      (targetAdmitted := by
        have admitted : localProgram.program.Admits (fun time =>
            (localProgram.reduced - 0) * (2 / (1 - (Affine.line 0 (localProgram.reduced - 0) time) ^ 2))) := by
          rewrite [localProgram.programOriginal]
          exact Primitive.program_admitted localProgram.stages (by decide) localProgram.bound
        exact admitted.congr localProgram.thirdOriginal)
      (map := transfer.reparam.map) (tangent := transfer.reparam.tangent)
      (initial := transfer.reparam.initial) (terminal := transfer.reparam.terminal)
      (initial_eq := transfer.reparam.initial_eq) (terminal_eq := transfer.reparam.terminal_eq)
      (inside := transfer.reparam.inside)
      (tangentBound := transfer.reparam.tangentBound)
      (displacementBound := transfer.reparam.displacementBound)
      (remainderBound := transfer.reparam.remainderBound)
      (tangentNonnegative := transfer.reparam.tangentNonnegative)
      (remainderNonnegative := transfer.reparam.remainderNonnegative)
      (tangent_le := transfer.bounds.tangent_le)
      (displacement := transfer.bounds.displacement)
      (remainder := transfer.bounds.remainder)
      (intervalChain := transfer.bounds.intervalChain)
      (mappedChain := transfer.bounds.mappedChain)
      (stages := transfer.referenceStages)
      (payment := transfer.payment) (paymentOriginal := transfer.paymentOriginal)
      (intervalOutput := unitHead) (targetOutput := localObs.head)
      (intervalGeometric := unitGeometric) (targetGeometric := localObs.geometric)
      (intervalOutputOriginal := unitHeadOriginal) (targetOutputOriginal := localObs.headOriginal)
      (intervalGeometricOriginal := unitGeometricOriginal)
      (targetGeometricOriginal := localObs.geometricOriginal)
      (intervalComparison := unitCompared) (_intervalComparisonOriginal := unitComparedOriginal)
      (targetComparison := localObs.compared) (_targetComparisonOriginal := localObs.comparedOriginal)

/-- Exact provenance of a supplied original local-programme logarithm-of-two naming controller.

The retained original primitive and exact-input2 source-naming factories
certify this same controller, rather than assuming a logarithm reading.
-/
abbrev LocalOriginal (localProgram : LocalProgram) (localObs : LocalObservations localProgram)
    (localMeaning : NamedEquivalent localObs.head.name logTwo) : Prop :=
  localMeaning = program_output_equivalent_ofObservations localProgram.reduced localProgram.reducedOriginal
    localProgram.bound localProgram.sourceCoordinate localProgram.stages localProgram.program
    localProgram.programOriginal localObs.source localObs.sourceOriginal localObs.head localObs.geometric
    localObs.headOriginal localObs.geometricOriginal localObs.compared localObs.comparedOriginal
    localObs.primitiveMeaning localObs.primitiveMeaningOriginal localObs.sourceMeaning
    localObs.sourceMeaningOriginal

set_option genInjectivity false in
/-- Bundled calibration provenance context indexed by the supplied unit programme and its observations. -/
structure Context (unit : RefinementProgram) (unitHead : CoherentNamed)
    (unitGeometric : GeometricApproximation)
    (unitHeadOriginal : unitHead = unit.output)
    (unitGeometricOriginal : unitGeometric = unit.geometric)
    (unitCompared : NamedEquivalent unitHead.name unitGeometric.toApproximation.toNamed)
    (unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
      unit unitHead unitGeometric unitHeadOriginal unitGeometricOriginal) where
  /-- Retained local logarithm-of-two primitive programme and coefficient provenance. -/
  localProgram : LocalProgram
  /-- Retained observations, source stream and naming controllers of `localProgram`. -/
  localObs : LocalObservations localProgram
  /-- Shared reference programme, reparameterization and payment linking `unit` and `localProgram`. -/
  transfer : ReferenceTransfer unit localProgram
  /-- Supplied unit-to-local programme equivalence controller. -/
  unitMeaning : NamedEquivalent unitHead.name localObs.head.name
  /-- Exact original factory provenance of `unitMeaning`. -/
  unitOriginal : UnitOriginal unitHeadOriginal unitGeometricOriginal unitComparedOriginal
    localProgram localObs transfer unitMeaning
  /-- Supplied local-programme logarithm-of-two equivalence controller. -/
  localMeaning : NamedEquivalent localObs.head.name logTwo
  /-- Exact original factory provenance of `localMeaning`. -/
  localOriginal : LocalOriginal localProgram localObs localMeaning

end Calibration

/-- A completed unit logarithm calibration with its original two-factory provenance.

This reducible view retains exactly one original completed comparison.
Its index includes the original programme/head/geometric caches, actual
reference stages, coefficient admissions/maps/C1 bounds and both saved
factory equations. It creates no source, chart, path or programme owner.
-/
@[expose] def Calibration {unit : RefinementProgram} {unitHead : CoherentNamed}
    {unitGeometric : GeometricApproximation}
    {unitHeadOriginal : unitHead = unit.output}
    {unitGeometricOriginal : unitGeometric = unit.geometric}
    {unitCompared : NamedEquivalent unitHead.name unitGeometric.toApproximation.toNamed}
    {unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
      unit unitHead unitGeometric unitHeadOriginal unitGeometricOriginal}
    (ctx : Calibration.Context unit unitHead unitGeometric unitHeadOriginal unitGeometricOriginal
      unitCompared unitComparedOriginal) :=
  {actual : NamedEquivalent unitHead.name logTwo // actual = ctx.unitMeaning.trans ctx.localMeaning}

namespace Calibration

variable {unit : RefinementProgram} {unitHead : CoherentNamed}
  {unitGeometric : GeometricApproximation}
  {unitHeadOriginal : unitHead = unit.output}
  {unitGeometricOriginal : unitGeometric = unit.geometric}
  {unitCompared : NamedEquivalent unitHead.name unitGeometric.toApproximation.toNamed}
  {unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
    unit unitHead unitGeometric unitHeadOriginal unitGeometricOriginal}

/-- Adopt the same already-completed calibration and its whole original composition equation.

No controller or observation is prepared. The original two saved
controllers and their genuine factory equations remain correctness indices.
-/
def ofCaches {ctx : Context unit unitHead unitGeometric unitHeadOriginal unitGeometricOriginal
      unitCompared unitComparedOriginal}
    (meaning : NamedEquivalent unitHead.name logTwo)
    (meaningOriginal : meaning = ctx.unitMeaning.trans ctx.localMeaning) :
    Calibration ctx :=
  ⟨meaning, meaningOriginal⟩

/-- Compute only the missing composition of the two supplied genuine original controllers once. -/
def prepare (ctx : Context unit unitHead unitGeometric unitHeadOriginal unitGeometricOriginal
    unitCompared unitComparedOriginal) : Calibration ctx :=
  let meaning := ctx.unitMeaning.trans ctx.localMeaning
  ofCaches (ctx := ctx) meaning rfl

/-- Read the same retained completed unit-to-logarithm-of-two controller. -/
def meaning {ctx : Context unit unitHead unitGeometric unitHeadOriginal unitGeometricOriginal
      unitCompared unitComparedOriginal}
    (actual : Calibration ctx) :
    NamedEquivalent unitHead.name logTwo := actual.val

/-- The saved calibration is exactly the original two-controller composition. -/
theorem meaning_original {ctx : Context unit unitHead unitGeometric unitHeadOriginal unitGeometricOriginal
      unitCompared unitComparedOriginal}
    (actual : Calibration ctx) :
    meaning actual = ctx.unitMeaning.trans ctx.localMeaning := actual.property

/-- Derive the original coefficient-one period row from the same completed genuine calibration.

This operation computes the same finite coherent multiplication-unit
comparison and trans composition once. A count fold can adopt the saved
row without repeating either original controller construction.
-/
def unitReading {ctx : Context unit unitHead unitGeometric unitHeadOriginal unitGeometricOriginal
      unitCompared unitComparedOriginal}
    (actual : Calibration ctx)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = logTwo) :
    NamedEquivalent unitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) periodName).name :=
  (let actualMeaning : NamedEquivalent unitHead.name periodName.name := by
     rewrite [periodOriginal]
     exact meaning actual
   actualMeaning.trans (Mul.coherentMul_one_left periodName).symm)

/-- The period row retains the complete original calibrated coefficient-one composition. -/
theorem unitReading_original {ctx : Context unit unitHead unitGeometric unitHeadOriginal unitGeometricOriginal
      unitCompared unitComparedOriginal}
    (actual : Calibration ctx)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = logTwo) :
    unitReading actual periodName periodOriginal =
  (let actualMeaning : NamedEquivalent unitHead.name periodName.name := by
     rewrite [periodOriginal]
     exact meaning actual
   actualMeaning.trans (Mul.coherentMul_one_left periodName).symm) := by
  exact Eq.trans rfl rfl

/-- Adoption retains the entire supplied completed controller value. -/
theorem ofCaches_original {ctx : Context unit unitHead unitGeometric unitHeadOriginal unitGeometricOriginal
      unitCompared unitComparedOriginal}
    (actual : NamedEquivalent unitHead.name logTwo)
    (actualOriginal : actual = ctx.unitMeaning.trans ctx.localMeaning) :
    ofCaches (ctx := ctx) actual actualOriginal =
      (⟨actual, actualOriginal⟩ : Calibration ctx) := by
  exact Eq.trans rfl rfl

/-- Preparation preserves the complete original once-computed composition with its certificate. -/
theorem prepare_original (ctx : Context unit unitHead unitGeometric unitHeadOriginal unitGeometricOriginal
    unitCompared unitComparedOriginal) :
    prepare ctx =
      (let actual := ctx.unitMeaning.trans ctx.localMeaning
       ⟨actual, rfl⟩ : Calibration ctx) := by
  exact Eq.trans rfl rfl

end Calibration

end

end Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.Name

end
