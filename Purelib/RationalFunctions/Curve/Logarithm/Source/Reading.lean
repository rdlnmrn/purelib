module

public import Purelib.RationalFunctions.Curve.Logarithm.Radius
public import Purelib.RationalFunctions.Curve.Logarithm.Radius.Potentials.Stationary
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Source
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning.Loop
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Data.Rat.Fraction.Field

/-!
# Original logarithm source readings on heterogeneous paths

The same retained primitive paths and Integrals keep their actual word
or Circle-period factories, independently scanned counts and endpoint
potentials. Certified views store only the existing completed comparison;
erased witnesses retain original geometry and factory provenance.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Integration.Path.Primitive
open Purelib.Integration.Program
open Purelib.Integration.CertifiedProgram
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.Periods
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Rational

section SourceReadings

open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Real
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rat.Logarithm
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat (Interval)
open Purelib.Integration
open Purelib.Geometry.Rational.Plane
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data.Rat.Geometric
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Topology.Chain
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Approximation.Gaussian.Coherent
open Line.Radial (CellPrograms)
open Line.Radial.Diamond (Source)
open Line.Radial.Diamond.Source
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Word (Oriented)
open Word.Oriented
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Data.Gaussian

section LoopSource

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive

variable
  {diamond :
    Line.Radial.Diamond.Source 1}
  {seed :
    Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)}
  {loop :
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) ×
    PrimitivePath seed.output terminal.output}
  {loopOriginal :
    loop = Circle.Logarithm.unitLoop seed}
  {programs :
    List RefinementProgram}
  {programsOriginal :
    programs = loop.2.programs}
  {integral :
    PrimitivePath.Integral loop.2}
  {firstDifferential :
    RationalCurve.Differential (Circle.circle 1)}
  {secondDifferential :
    RationalCurve.Differential (Circle.circle Gaussian.Constants.imaginaryUnit)}
  {thirdDifferential :
    RationalCurve.Differential (Circle.circle (-1))}
  {fourthDifferential :
    RationalCurve.Differential (Circle.circle (-Gaussian.Constants.imaginaryUnit))}
  {kernelProgram :
    RefinementProgram}
  {kernelAdmitted :
    kernelProgram.Admits (fun time => Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time))}
  {kernels :
    List RefinementProgram}
  {scaledPrograms :
    List RefinementProgram}
  {kernelsOriginal :
    kernels = [kernelProgram, kernelProgram, kernelProgram, kernelProgram]}
  {scaledOriginal :
    scaledPrograms = (Circle.Logarithm.unitLoop seed).2.programs.map
    (fun program => program.scale (⟨0, -1⟩ : Canonical))}
  {diamondObservations :
    VectorData CoherentNamed 4}
  {kernelObservations :
    VectorData CoherentNamed kernels.length}
  {observations :
    VectorData CoherentNamed scaledPrograms.length}
  {diamondObservationsOriginal :
    ∀ index : Quadrant,
    diamondObservations index = (diamond.programs index).output}
  {kernelObservationsOriginal :
    ∀ index : Fin kernels.length,
    kernelObservations index = (kernels[index.val]'index.isLt).output}
  {observationsOriginal :
    ∀ index : Fin scaledPrograms.length,
    observations index = (scaledPrograms[index.val]'index.isLt).output}
  {diamondOutput :
    CoherentNamed}
  {kernelOutput :
    CoherentNamed}
  {scaledOutput :
    CoherentNamed}
  {kernelGeometric :
    GeometricApproximation}
  {scaledGeometric :
    GeometricApproximation}
  {diamondOriginal :
    diamondOutput = RefinementProgram.outputSum diamond.word}
  {kernelOriginal :
    kernelOutput = RefinementProgram.outputSum kernels}
  {outputOriginal :
    scaledOutput = RefinementProgram.outputSum scaledPrograms}
  {kernelGeometricOriginal :
    kernelGeometric = RefinementProgram.geometricSum kernels}
  {scaledGeometricOriginal :
    scaledGeometric = RefinementProgram.geometricSum scaledPrograms}
  {unscaledGeometric :
    GeometricApproximation}
  {unscaledGeometricOriginal :
    unscaledGeometric = RefinementProgram.geometricSum programs}
  {comparison :
    RefinementProgram.OutputSumComparison scaledPrograms diamond.word}
  {comparisonOriginal :
    comparison = Circle.Logarithm.unitLoop_diamond_compare diamond seed firstDifferential secondDifferential
    thirdDifferential fourthDifferential kernelProgram kernelAdmitted kernels scaledPrograms kernelsOriginal
    scaledOriginal diamondObservations kernelObservations observations diamondObservationsOriginal
    kernelObservationsOriginal observationsOriginal diamondOutput kernelOutput scaledOutput kernelGeometric
    scaledGeometric diamondOriginal kernelOriginal outputOriginal kernelGeometricOriginal
    scaledGeometricOriginal}
  {scaling :
    Equivalence.NamedEquivalent scaledOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical))
    (primitiveDifference seed.output loop.1.output)).name}
  {scalingOriginal :
    scaling = integral.scaledComparison programs programsOriginal (⟨0, -1⟩ : Canonical)
    scaledPrograms (scaledOriginal.trans (congrArg (fun word : List RefinementProgram =>
    word.map (fun program => program.scale (⟨0, -1⟩ : Canonical)))
    (programsOriginal.trans (congrArg (fun actual => actual.2.programs) loopOriginal)).symm))
    observations observationsOriginal scaledOutput unscaledGeometric scaledGeometric
    outputOriginal unscaledGeometricOriginal scaledGeometricOriginal}
  {increment :
    CoherentNamed}
  {incrementOriginal :
    increment = primitiveDifference seed.output loop.1.output}
  {result :
    CoherentNamed}
  {resultOriginal :
    result = CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
    diamondOutput}
  {firstPrepared : Turning.Prepared (Circle.circle 1) 0 1}
  {secondPrepared : Turning.Prepared (Circle.circle Gaussian.Constants.imaginaryUnit) 0 1}
  {thirdPrepared : Turning.Prepared (Circle.circle (-1)) 0 1}
  {fourthPrepared : Turning.Prepared (Circle.circle (-Gaussian.Constants.imaginaryUnit)) 0 1}
  {firstReduction : Turning.Reduction firstPrepared Circle.kernel 1}
  {secondReduction : Turning.Reduction secondPrepared Circle.kernel 1}
  {thirdReduction : Turning.Reduction thirdPrepared Circle.kernel 1}
  {fourthReduction : Turning.Reduction fourthPrepared Circle.kernel 1}

/-- The genuine four retained axis-quarter scans determine one positive loop count. -/
private theorem SourceReading.loopCrossings_one :
    ((firstReduction.1.traversal.crossings + secondReduction.1.traversal.crossings) +
        (thirdReduction.1.traversal.crossings + fourthReduction.1.traversal.crossings)) = 1 := by
  have retained := congrArg Turn.Lifted.winding
    (Circle.unitTurn_readback firstReduction secondReduction thirdReduction fourthReduction)
  change (Circle.unitTurn firstReduction secondReduction thirdReduction fourthReduction).winding =
    ((firstReduction.1.traversal.crossings + secondReduction.1.traversal.crossings) +
        (thirdReduction.1.traversal.crossings + fourthReduction.1.traversal.crossings)) at retained
  exact retained.symm.trans
    (Circle.unitTurn_winding firstReduction secondReduction thirdReduction fourthReduction)

/-- Read the genuine original twelve-programme loop in the same canonical period and independently scanned count.

The same supplied unit-loop Integral and completed source/scaling
controllers retain their exact original period factory. Its four genuine
quarter reductions derive the coefficient from the original raw scanner
normalization. A common potential cancels only its self-difference; no
endpoint, initial branch integer or exponential identity selects a count.
-/
def SourceReading.unitLoop_ofComparisons
    (sourceCompared : NamedEquivalent integral.output.name result.name)
    (sourceComparedOriginal : sourceCompared =
      Circle.Logarithm.unitLoop_period_ofComparisons diamond seed loop loopOriginal programs programsOriginal
        integral firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram
        kernelAdmitted kernels scaledPrograms kernelsOriginal scaledOriginal diamondObservations kernelObservations
        observations diamondObservationsOriginal kernelObservationsOriginal observationsOriginal diamondOutput
        kernelOutput scaledOutput kernelGeometric scaledGeometric diamondOriginal kernelOriginal outputOriginal
        kernelGeometricOriginal scaledGeometricOriginal unscaledGeometric unscaledGeometricOriginal comparison
        comparisonOriginal scaling scalingOriginal increment incrementOriginal result resultOriginal)
    (anchor : CoherentNamed) :
    Endpoint.Reading integral.output anchor anchor result
      ((firstReduction.1.traversal.crossings + secondReduction.1.traversal.crossings) +
        (thirdReduction.1.traversal.crossings + fourthReduction.1.traversal.crossings)) := by
  let source := Eq.ndrec (motive := fun _ : NamedEquivalent integral.output.name result.name =>
    NamedEquivalent integral.output.name result.name) sourceCompared sourceComparedOriginal
  let increment := CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) result
  have periodReading := (Multiple.intMultiple_respects integral.output result source (1 : Int)).trans
    (Multiple.intMultiple_mul result (1 : Int))
  have original : NamedEquivalent integral.output.name increment.name :=
    (Arithmetic.Add.coherentAdd_zero_right integral.output).symm.trans periodReading
  have cancel : NamedEquivalent
      (CoherentNamed.add (Coherent.Additive.subtractName anchor anchor) increment).name increment.name :=
    (Congruence.coherentAdd_respects (Coherent.Additive.subtractName anchor anchor)
      (CoherentNamed.Coherence.exact 0) increment increment (Arithmetic.Neg.coherentAdd_neg_right anchor)
        (NamedEquivalent.refl increment.name)).trans (Arithmetic.Add.coherentAdd_zero_left increment)
  have one : Endpoint.Reading integral.output anchor anchor result 1 := original.trans cancel.symm
  exact Eq.ndrec (motive := fun count : Int => Endpoint.Reading integral.output anchor anchor result count)
    one (SourceReading.loopCrossings_one
      (firstReduction := firstReduction) (secondReduction := secondReduction)
      (thirdReduction := thirdReduction) (fourthReduction := fourthReduction)).symm

/-- Count transport preserves the complete same original reading before changing its scalar index. -/
private theorem SourceReading.countTransport_heq (head first last period : CoherentNamed) {count other : Int}
    (value : Endpoint.Reading head first last period count) (same : count = other) :
    HEq (Eq.ndrec (motive := fun index : Int => Endpoint.Reading head first last period index) value same) value := by
  cases same
  rfl

/-- The geometric loop reader retains the complete original one-period controller, including request chronology.

Only its integer index is transported through the independently scanned
four-quarter equality. The original Integral, period/source comparisons
and arithmetic controller terms remain exactly the same complete value.
-/
theorem SourceReading.unitLoop_ofComparisons_heq
    (sourceCompared : NamedEquivalent integral.output.name result.name)
    (sourceComparedOriginal : sourceCompared =
      Circle.Logarithm.unitLoop_period_ofComparisons diamond seed loop loopOriginal programs programsOriginal
        integral firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram
        kernelAdmitted kernels scaledPrograms kernelsOriginal scaledOriginal diamondObservations kernelObservations
        observations diamondObservationsOriginal kernelObservationsOriginal observationsOriginal diamondOutput
        kernelOutput scaledOutput kernelGeometric scaledGeometric diamondOriginal kernelOriginal outputOriginal
        kernelGeometricOriginal scaledGeometricOriginal unscaledGeometric unscaledGeometricOriginal comparison
        comparisonOriginal scaling scalingOriginal increment incrementOriginal result resultOriginal)
    (anchor : CoherentNamed) :
    HEq (@SourceReading.unitLoop_ofComparisons diamond seed loop loopOriginal programs programsOriginal integral
      firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram kernelAdmitted kernels
      scaledPrograms kernelsOriginal scaledOriginal diamondObservations kernelObservations observations
      diamondObservationsOriginal kernelObservationsOriginal observationsOriginal diamondOutput kernelOutput
      scaledOutput kernelGeometric scaledGeometric diamondOriginal kernelOriginal outputOriginal
      kernelGeometricOriginal scaledGeometricOriginal unscaledGeometric unscaledGeometricOriginal comparison
      comparisonOriginal scaling scalingOriginal increment incrementOriginal result resultOriginal firstPrepared
      secondPrepared thirdPrepared fourthPrepared firstReduction secondReduction thirdReduction fourthReduction
      sourceCompared sourceComparedOriginal anchor)
      (show Endpoint.Reading integral.output anchor anchor result 1 from by
  let source := Eq.ndrec (motive := fun _ : NamedEquivalent integral.output.name result.name =>
    NamedEquivalent integral.output.name result.name) sourceCompared sourceComparedOriginal
  let increment := CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) result
  have periodReading := (Multiple.intMultiple_respects integral.output result source (1 : Int)).trans
    (Multiple.intMultiple_mul result (1 : Int))
  have original : NamedEquivalent integral.output.name increment.name :=
    (Arithmetic.Add.coherentAdd_zero_right integral.output).symm.trans periodReading
  have cancel : NamedEquivalent
      (CoherentNamed.add (Coherent.Additive.subtractName anchor anchor) increment).name increment.name :=
    (Congruence.coherentAdd_respects (Coherent.Additive.subtractName anchor anchor)
      (CoherentNamed.Coherence.exact 0) increment increment (Arithmetic.Neg.coherentAdd_neg_right anchor)
        (NamedEquivalent.refl increment.name)).trans (Arithmetic.Add.coherentAdd_zero_left increment)
  have one : Endpoint.Reading integral.output anchor anchor result 1 := original.trans cancel.symm
  exact one
  ) := by
  dsimp only [SourceReading.unitLoop_ofComparisons]
  exact SourceReading.countTransport_heq _ _ _ _ _ _

end LoopSource

section PositiveSources

open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Approximation.Gaussian.Name.Coherent.Exact

/-- Half the actual operational sum of two copies retains the original coherent name. -/
private def halfDouble (value : CoherentNamed) : NamedEquivalent
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) (CoherentNamed.add value value)).name
    value.name := by
  let half := CoherentNamed.Coherence.exact Constants.half
  have coefficient : NamedEquivalent (CoherentNamed.add half half).name
      (CoherentNamed.Coherence.exact 1).name :=
    Eq.ndrec (motive := fun scalar : Canonical => NamedEquivalent (CoherentNamed.add half half).name
      (CoherentNamed.Coherence.exact scalar).name)
      (Arithmetic.exact_add Constants.half Constants.half) (show Constants.half + Constants.half = 1 by decide)
  exact (Distributive.coherentMul_add_left half value value).trans
    ((Distributive.coherentAdd_mul_right half half value).symm.trans
      ((Product.Congruence.coherentMul_respects (CoherentNamed.add half half)
        (CoherentNamed.Coherence.exact 1) value value coefficient (NamedEquivalent.refl _)).trans
        (Mul.coherentMul_one_left value)))

/-- The same retained positive-line preparation and independent scan have zero complete cut crossings. -/
private theorem positiveLineCrossings (value : Rational) (prepared : Prepared (Line.imaginaryLine 0) 1 value)
    (comparison : Path.Winding.Comparison prepared.edge (1 : Rational)) : comparison.traversal.crossings = 0 := by
  apply comparison.crossings_of_positive_ray (⟨1, 0⟩ : Pair Rational 1) (fun time => time)
  · intro time inside
    have lower := inside.1
    rewrite [comparison.start_eq, prepared.edge_start] at lower
    exact (of_decide_eq_true rfl : (0 : Rational) < 1).trans_le lower
  · intro time _inside
    rewrite [prepared.value_eq 1 time (Line.imaginaryLine_denominator_ne 0 time),
      Line.imaginaryLine_denominatorAt]
    dsimp only [Prepared.position]
    rewrite [Line.imaginaryLine_point]
    apply Pair.ext
    · change (1 : Rational) * time = time * 1
      exact (Fraction.Field.one_mul time).trans (Fraction.Field.mul_one_direct time).symm
    · change (1 : Rational) * 0 = time * 0
      exact (Fraction.Field.mul_zero_direct 1).trans (Fraction.Field.mul_zero_direct time).symm

variable {unit : DyadicSource 1} {unitHead : CoherentNamed} {unitView : GeometricApproximation}
variable {unitOriginal : unitHead = unit.program.output} {unitViewOriginal : unitView = unit.program.geometric}
variable {unitCompared : NamedEquivalent unitHead.name unitView.toApproximation.toNamed}
variable {unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
  unit.program unitHead unitView unitOriginal unitViewOriginal} {count : Nat}

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rat.Logarithm
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)

variable {reference : RefinementProgram}
variable {localProgram : RefinementProgram}
variable {first : Rational → Canonical}
variable {second : Rational → Canonical}
variable {third : Rational → Canonical}
variable {referenceAdmitted : reference.Admits first}
variable {unitAdmitted : unit.program.Admits second}
variable {reduced : Canonical}
variable {reducedOriginal : reduced = coordinate (Reduction.reducedArgument 2)}
variable {bound : Gaussian.Norm.Basic.normSq reduced ≤ 1 / 9}
variable {sourceCoordinate : Cell.Spatial.Coordinate 0 reduced}
variable {localStages : ∀ depth, Primitive.Stage sourceCoordinate depth}
variable {localProgramOriginal : localProgram = Primitive.program localStages (of_decide_eq_true rfl) bound}
variable {thirdOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
    (reduced - 0) * (2 / (1 - (Geometry.Rational.Affine.line 0 (reduced - 0) time) ^ 2)) = third time}
variable {referenceStages : ∀ depth, RefinementProgram.PrimitiveStage reference depth}
variable {map : Rational → Rational}
variable {tangent : Rational → Rational}
variable {initial : Rational}
variable {terminal : Rational}
variable {initial_eq : map 0 = initial}
variable {terminal_eq : map 1 = terminal}
variable {inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1}
variable {tangentBound : Rational}
variable {displacementBound : Rational}
variable {remainderBound : Rational}
variable {tangentNonnegative : 0 ≤ tangentBound}
variable {remainderNonnegative : 0 ≤ remainderBound}
variable {tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound}
variable {displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2}
variable {remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4}
variable {intervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
    second time = first (initial + (terminal - initial) * time) * (⟨terminal - initial, 0⟩ : Canonical)}
variable {mappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
    third time = first (map time) * (⟨tangent time, 0⟩ : Canonical)}
variable {payment : Rational}
variable {paymentOriginal : payment = 8 * ((tangentBound + (terminal - initial) ^ 2) *
    reference.errorScale + unit.program.errorScale + localProgram.errorScale)}
variable {localHead : CoherentNamed}
variable {localGeometric : GeometricApproximation}
variable {localHeadOriginal : localHead = localProgram.output}
variable {localGeometricOriginal : localGeometric = localProgram.geometric}
variable {localCompared : NamedEquivalent localHead.name localGeometric.toApproximation.toNamed}
variable {localComparedOriginal : localCompared = Comparison.output_equivalent_geometric_ofObservations
    localProgram localHead localGeometric localHeadOriginal localGeometricOriginal}
variable {localSource : GeometricApproximation}
variable {localSourceOriginal : localSource = Primitive.source reduced bound}
variable {primitiveMeaning : NamedEquivalent localHead.name (PeriodMatrix.geometricNamed localSource).name}
variable {primitiveMeaningOriginal : primitiveMeaning = Primitive.output_equivalent_source_ofObservations
    localStages bound localProgram localProgramOriginal localSource localSourceOriginal localHead localGeometric
    localHeadOriginal localGeometricOriginal localCompared localComparedOriginal}
variable {sourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed localSource).name Dyadic.Name.logTwo}
variable {sourceMeaningOriginal : sourceMeaning = Local.Name.source_equivalent_ofExact
    (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl)) 2
    (fun _candidate possible => possible) reduced reducedOriginal bound localSource localSourceOriginal}
variable {unitMeaning : NamedEquivalent unitHead.name localHead.name}
variable {unitMeaningOriginal : Dyadic.Name.Calibration.UnitOriginal
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (bound := bound) (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal)
    unitMeaning}
variable {localMeaning : NamedEquivalent localHead.name Dyadic.Name.logTwo}
variable {localMeaningOriginal : Dyadic.Name.Calibration.LocalOriginal
    (localProgram := localProgram) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (localHead := localHead) (localGeometric := localGeometric)
    (localHeadOriginal := localHeadOriginal) (localGeometricOriginal := localGeometricOriginal)
    (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
    (localSource := localSource) (localSourceOriginal := localSourceOriginal)
    (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
    (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
    localMeaning}

open Purelib.Approximation.Gaussian.Coherent.Additive (equivalent_neg_of_add_zero coherentNeg_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

variable (calibration : Dyadic.Name.Calibration
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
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
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitMeaningOriginal localMeaning localMeaningOriginal)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = Dyadic.Name.logTwo)
    (row : NamedEquivalent unitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) periodName).name)
    (rowOriginal : row = Dyadic.Name.Calibration.unitReading
      (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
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
      (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
      (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
      (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
      (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localOriginal := localMeaningOriginal) calibration periodName periodOriginal)

/-- Genuine positive-axis primitive and norm sources derive the same retained complex endpoint reading.

The original local stages, saved head, geometric comparison and automatic
positive naming are retained. Genuine source multiplication identifies
its squared norm; the same saved positive-cut observation supplies its
Prefix. The original independent scan derives its own zero coefficient
from the true whole positive ray, without an assumed count or Reading.
-/
def SourceReading.positive_interval_ofObservations
    (value : Rational) (positive : 0 < value)
    (input : IntervalSource.Observed 1 value (of_decide_eq_true rfl) positive)
    (squared : IntervalSource.Observed 1 (value * value) (of_decide_eq_true rfl)
      (Arithmetic.mul_pos_direct positive positive))
    (scaled : IntervalSource.Observed value (value * value) positive
      (Arithmetic.mul_pos_direct positive positive))
    (outerFirst outerLast : Rational) (outerPositive : 0 < outerFirst) (outerOrdered : outerFirst < outerLast)
    (outer : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered))
    (oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast)
    (valueInside : outerFirst ≤ value ∧ value ≤ outerLast)
    (squareInside : outerFirst ≤ value * value ∧ value * value ≤ outerLast)
    (stages : ∀ depth, RefinementProgram.RationalSource.PrimitiveStage outer depth)
    (sourceCompared : NamedEquivalent (IntervalSource.Observed.output squared).name
      (CoherentNamed.add (IntervalSource.Observed.output input) (IntervalSource.Observed.output input)).name)
    (sourceComparedOriginal : sourceCompared = IntervalSource.Observed.mul_output_equivalent_ofObservations
      value value positive positive input input squared scaled outerFirst outerLast outerPositive outerOrdered outer
      oneInside valueInside squareInside stages)
    (name squaredName oneName : CoherentNamed)
    (nameOriginal : name = Positive.Coherent.positiveLog (Named.exact (coordinate value))
      (PositiveReal.exact value positive))
    (squaredNameOriginal : squaredName = Positive.Coherent.positiveLog (Named.exact (coordinate (value * value)))
      (PositiveReal.exact (value * value) (Arithmetic.mul_pos_direct positive positive)))
    (oneNameOriginal : oneName = Positive.Coherent.positiveLog (Named.exact (coordinate 1))
      (PositiveReal.exact 1 (of_decide_eq_true rfl)))
    (oneZero : NamedEquivalent oneName.name (CoherentNamed.Coherence.exact 0).name)
    (oneZeroOriginal : oneZero = Positive.Coherent.one_ofOutput (of_decide_eq_true rfl) oneName oneNameOriginal)
    (inputInterval : NamedEquivalent (IntervalSource.Observed.output input).name
      (CoherentNamed.add name (CoherentNamed.neg oneName)).name)
    (squaredInterval : NamedEquivalent (IntervalSource.Observed.output squared).name
      (CoherentNamed.add squaredName (CoherentNamed.neg oneName)).name)
    (inputIntervalOriginal : IntervalSource.Observed.IntervalOriginal calibration periodName periodOriginal row
      rowOriginal value positive input name oneName nameOriginal oneNameOriginal inputInterval)
    (squaredIntervalOriginal : IntervalSource.Observed.IntervalOriginal calibration periodName periodOriginal row
      rowOriginal (value * value) (Arithmetic.mul_pos_direct positive positive) squared squaredName oneName
      squaredNameOriginal oneNameOriginal squaredInterval)
    (normCompared : NamedEquivalent squaredName.name (CoherentNamed.add name name).name)
    (normComparedOriginal : normCompared =
      IntervalSource.Observed.positive_mul_interval_output_equivalent_ofObservations
        calibration periodName periodOriginal row rowOriginal value value positive positive input input squared scaled
        outerFirst outerLast outerPositive outerOrdered outer oneInside valueInside squareInside stages
        sourceCompared sourceComparedOriginal name name squaredName nameOriginal nameOriginal squaredNameOriginal
        oneName oneNameOriginal oneZero oneZeroOriginal inputInterval inputInterval squaredInterval
        inputIntervalOriginal inputIntervalOriginal squaredIntervalOriginal)
    (argument : Canonical) (argumentOriginal : argument = coordinate (Reduction.reducedArgument (1 * value)))
    (argumentBound : Gaussian.Norm.Basic.normSq argument ≤ 1 / 9)
    (argumentCoordinate : Spatial.Coordinate 0 argument)
    (argumentStages : ∀ depth, Local.Primitive.Stage argumentCoordinate depth)
    (sourceProgram : RefinementProgram)
    (sourceProgramOriginal : sourceProgram = Local.Primitive.program argumentStages
      (of_decide_eq_true rfl) argumentBound)
    (sourceHead : CoherentNamed) (sourceGeometric argumentSource : GeometricApproximation)
    (sourceHeadOriginal : sourceHead = sourceProgram.output)
    (sourceGeometricOriginal : sourceGeometric = sourceProgram.geometric)
    (argumentSourceOriginal : argumentSource = Local.Primitive.source argument argumentBound)
    (sourceComparison : NamedEquivalent sourceHead.name sourceGeometric.toApproximation.toNamed)
    (sourceComparisonOriginal : sourceComparison = Comparison.output_equivalent_geometric_ofObservations
      sourceProgram sourceHead sourceGeometric sourceHeadOriginal sourceGeometricOriginal)
    (primitiveCompared : NamedEquivalent sourceHead.name (PeriodMatrix.geometricNamed argumentSource).name)
    (primitiveComparedOriginal : primitiveCompared = Local.Primitive.output_equivalent_source_ofObservations
      argumentStages argumentBound sourceProgram sourceProgramOriginal argumentSource argumentSourceOriginal
      sourceHead sourceGeometric sourceHeadOriginal sourceGeometricOriginal sourceComparison sourceComparisonOriginal)
    (chart : Dyadic.Domain.DyadicChart (PositiveReal.Preparation.refinedInput (PositiveReal.exact value positive)))
    (chartOriginal : chart = Positive.Name.automaticChart (PositiveReal.exact value positive))
    (chartExponent : chart.exponent = 0)
    (scaledInput : Named)
    (scaledInputOriginal : scaledInput = Name.DyadicScaling.scaledInput
      (PositiveReal.Preparation.refinedInput (PositiveReal.exact value positive)) chart.direction chart.exponent)
    (factorOriginal : (1 : Rational) = Data.Rat.Dyadic.Basic.factor chart.direction chart.exponent)
    (correction : CoherentNamed)
    (correctionOriginal : correction.name = Dyadic.Name.correction chart.direction chart.exponent)
    (positiveCompared : NamedEquivalent (CoherentNamed.add (PeriodMatrix.geometricNamed argumentSource) correction).name
      name.name)
    (positiveComparedOriginal : positiveCompared = Eq.ndrec
      (motive := fun target => NamedEquivalent
        (CoherentNamed.add (PeriodMatrix.geometricNamed argumentSource) correction).name target)
      (Positive.Coherent.source_equivalent_ofExact (Named.exact (coordinate value)) (PositiveReal.exact value positive)
        chart chartOriginal scaledInput scaledInputOriginal value (fun _ possible => possible) 1 factorOriginal
        argument argumentOriginal argumentBound argumentSource argumentSourceOriginal correction correctionOriginal)
      (congrArg CoherentNamed.name nameOriginal.symm))
    (differential : RationalCurve.Differential (Line.imaginaryLine 0))
    (firstBranch lastBranch : BranchAt (Line.imaginaryLine 0))
    (word : Word.Oriented differential firstBranch [lastBranch])
    (path : PrimitivePath (BranchAt.output firstBranch) (BranchAt.output (Word.Oriented.terminal word)))
    (pathOriginal : path = Word.Oriented.primitive word)
    (firstPoint : firstBranch.1 = 1) (lastPoint : (Word.Oriented.terminal word).1 = value)
    (integral : PrimitivePath.Integral path)
    (programsOriginal : path.programs = [sourceProgram])
    (wholeOutputOriginal : integral.output = CoherentNamed.add sourceHead (CoherentNamed.Coherence.exact 0))
    (prepared : Prepared (Line.imaginaryLine 0) 1 value)
    (scan : Path.Winding.Comparison prepared.edge (1 : Rational))
    (canonical : Source 1) (period : CertifiedProgram.Program periodOperations)
    (periodOriginalProgram : period = canonical.periodProgram)
    (periodFold : CoherentNamed × GeometricApproximation)
    (periodOutput : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (phase : Direction 1) (unitPhase : phase.value = ⟨1, 0⟩)
    (initialPrefix : Endpoint.Prefix canonical phase) (head : CoherentNamed)
    (headOriginal : head = initialPrefix.program.output)
    (raw : CoherentNamed × GeometricApproximation)
    (rawOutput : raw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences initialPrefix.quadrant).map (Endpoint.program canonical initialPrefix.program)))
    (rawGeometric : raw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences initialPrefix.quadrant).map (Endpoint.program canonical initialPrefix.program)))
    (fold : CoherentNamed × GeometricApproximation)
    (foldOriginal : fold = Endpoint.ofFolds initialPrefix.quadrant initialPrefix.time raw periodFold)
    (endpoint : Endpoint.Observation canonical periodFold phase)
    (endpointOriginal : endpoint = Endpoint.Observation.ofCaches
      initialPrefix head headOriginal raw rawOutput rawGeometric fold foldOriginal)
    (endpointFoldOriginal : endpoint.fold = fold)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (rawCompared : NamedEquivalent raw.1.name (PeriodMatrix.geometricNamed raw.2).name)
    (rawComparedOriginal : rawCompared = Endpoint.folds_equivalent canonical initialPrefix.quadrant
      initialPrefix.program quarterHeads head quartersOriginal headOriginal
      raw rawOutput rawGeometric)
    (periodCompared : NamedEquivalent periodFold.1.name (PeriodMatrix.geometricNamed periodFold.2).name)
    (periodComparedOriginal : periodCompared = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
      (fun entry : Fin 4 => canonical.programs entry) quarterHeads quartersOriginal [0, 1, 2, 3]
      periodFold.1 periodFold.2 periodOutput periodGeometric)
    (prefixCompared : NamedEquivalent fold.1.name (PeriodMatrix.geometricNamed fold.2).name)
    (prefixComparedOriginal : prefixCompared = Endpoint.equivalent initialPrefix.quadrant initialPrefix.time
      raw periodFold fold foldOriginal rawCompared periodCompared)
    (prefixZero : NamedEquivalent fold.1.name (CoherentNamed.Coherence.exact 0).name)
    (prefixZeroOriginal : prefixZero = Eq.ndrec
      (motive := fun saved : CoherentNamed × GeometricApproximation =>
        NamedEquivalent saved.1.name (CoherentNamed.Coherence.exact 0).name)
      (Endpoint.Observation.zero_ofComparison canonical period periodOriginalProgram periodFold periodGeometric phase
        unitPhase endpoint (Eq.ndrec
          (motive := fun saved : CoherentNamed × GeometricApproximation => NamedEquivalent saved.1.name
            (PeriodMatrix.geometricNamed saved.2).name) prefixCompared endpointFoldOriginal.symm))
      endpointFoldOriginal)
    (firstPotential lastPotential complexPeriod : CoherentNamed)
    (firstPotentialOriginal : firstPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) oneName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) fold.1))
    (lastPotentialOriginal : lastPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) squaredName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) fold.1))
    (complexPeriodOriginal : complexPeriod = CoherentNamed.mul
      (CoherentNamed.Coherence.exact Constants.imaginaryUnit) periodFold.1)
    (firstZero : NamedEquivalent firstPotential.name (CoherentNamed.Coherence.exact 0).name)
    (firstZeroOriginal : firstZero = Word.Oriented.unitPotentialZero oneName fold.1 firstPotential
      firstPotentialOriginal oneZero prefixZero) :
    Endpoint.Reading integral.output firstPotential lastPotential complexPeriod scan.traversal.crossings := by
  let _ := endpointOriginal
  let _ := pathOriginal
  let _ := firstPoint
  let _ := lastPoint
  let _ := programsOriginal
  let _ := complexPeriodOriginal
  let retainedNorm := Eq.ndrec (motive := fun _ => NamedEquivalent squaredName.name
    (CoherentNamed.add name name).name) normCompared normComparedOriginal
  let retainedPrimitive := Eq.ndrec (motive := fun _ => NamedEquivalent sourceHead.name
    (PeriodMatrix.geometricNamed argumentSource).name) primitiveCompared primitiveComparedOriginal
  let retainedPositive := Eq.ndrec (motive := fun _ => NamedEquivalent
    (CoherentNamed.add (PeriodMatrix.geometricNamed argumentSource) correction).name name.name)
    positiveCompared positiveComparedOriginal
  have coefficient : Dyadic.Name.correctionCoefficient chart.direction chart.exponent = 0 := by
    rewrite [chartExponent]
    cases chart.direction <;> rfl
  have correctionZero : NamedEquivalent correction.name (CoherentNamed.Coherence.exact 0).name := by
    rewrite [correctionOriginal]
    change NamedEquivalent (Named.mul (Named.exact (Dyadic.Name.correctionCoefficient chart.direction chart.exponent))
      Dyadic.Name.logTwo) (Named.exact 0)
    rewrite [coefficient]
    exact Mul.coherentMul_zero_left ⟨Dyadic.Name.logTwo, Dyadic.Coherent.logTwoCoherent⟩
  let source := PeriodMatrix.geometricNamed argumentSource
  let drop := (Congruence.coherentAdd_respects source source correction (CoherentNamed.Coherence.exact 0)
    (NamedEquivalent.refl _) correctionZero).trans (Add.coherentAdd_zero_right source)
  let headNamed := retainedPrimitive.trans (drop.symm.trans retainedPositive)
  let wholeNamed := (NamedEquivalent.refl integral.output.name).trans
    ((Eq.ndrec (motive := fun actual => NamedEquivalent actual.name sourceHead.name)
      (Add.coherentAdd_zero_right sourceHead) wholeOutputOriginal.symm).trans headNamed)
  let half := CoherentNamed.Coherence.exact Constants.half
  let imaginary := CoherentNamed.Coherence.exact Constants.imaginaryUnit
  let zero := CoherentNamed.Coherence.exact 0
  let halfNamed := (Product.Congruence.coherentMul_respects half half squaredName (CoherentNamed.add name name)
    (NamedEquivalent.refl _) retainedNorm).trans (halfDouble name)
  let retainedPrefix := Eq.ndrec (motive := fun _ => NamedEquivalent fold.1.name zero.name)
    prefixZero prefixZeroOriginal
  let retainedPrefix := Eq.ndrec (motive := fun _ => NamedEquivalent fold.1.name zero.name)
    retainedPrefix prefixComparedOriginal
  let retainedPrefix := Eq.ndrec (motive := fun _ => NamedEquivalent fold.1.name zero.name)
    retainedPrefix rawComparedOriginal
  let retainedPrefix := Eq.ndrec (motive := fun _ => NamedEquivalent fold.1.name zero.name)
    retainedPrefix periodComparedOriginal
  let imaginaryZero := (Product.Congruence.coherentMul_respects imaginary imaginary fold.1 zero
    (NamedEquivalent.refl _) retainedPrefix).trans (Mul.coherentMul_zero_right imaginary)
  let potentialNamed := Eq.ndrec (motive := fun target => NamedEquivalent target.name name.name)
    ((Congruence.coherentAdd_respects (CoherentNamed.mul half squaredName) name
      (CoherentNamed.mul imaginary fold.1) zero halfNamed imaginaryZero).trans
      (Add.coherentAdd_zero_right name)) lastPotentialOriginal.symm
  let retainedFirst := Eq.ndrec (motive := fun _ => NamedEquivalent firstPotential.name zero.name)
    firstZero firstZeroOriginal
  let negativeFirst := (Coherent.Additive.coherentNeg_respects firstPotential zero retainedFirst).trans
    Coherent.Additive.zero_equivalent_neg_zero.symm
  let residual := (Congruence.coherentAdd_respects lastPotential lastPotential (CoherentNamed.neg firstPotential)
    zero (NamedEquivalent.refl _) negativeFirst).trans (Add.coherentAdd_zero_right lastPotential)
  let toLast := (Congruence.coherentAdd_respects (CoherentNamed.add lastPotential (CoherentNamed.neg firstPotential))
    lastPotential (CoherentNamed.mul (CoherentNamed.Coherence.exact 0) complexPeriod) zero
    residual (Mul.coherentMul_zero_left complexPeriod)).trans (Add.coherentAdd_zero_right lastPotential)
  let reading : Endpoint.Reading integral.output firstPotential lastPotential complexPeriod 0 :=
    wholeNamed.trans (potentialNamed.symm.trans toLast.symm)
  exact Eq.ndrec
    (motive := fun count => Endpoint.Reading integral.output firstPotential lastPotential complexPeriod count)
    reading (positiveLineCrossings value prepared scan).symm

end PositiveSources

namespace Word

/-- Coincident physical parameter endpoints force the supplied original scan to have no crossings.

The word, preparation and independently certified traversal remain the
original inputs. The cover's actual imaginary signs agree because every
parameter in its retained interval equals its common parameter endpoint.
Equality of curve points alone is not sufficient.
-/
theorem stationary_crossings {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Word differential source targets) {start stop : Rational}
    (prepared : Turning.Prepared curve start stop)
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational))
    (source_eq : source.1 = start) (terminal_eq : (terminal word).1 = stop)
    (stationary : source.1 = (terminal word).1) : comparison.traversal.crossings = 0 := by
  have ends : comparison.interval.lower = comparison.interval.upper :=
    comparison.start_eq.trans (prepared.edge_start.trans
      (source_eq.symm.trans (stationary.trans (terminal_eq.trans
        (prepared.edge_stop.symm.trans comparison.stop_eq.symm)))))
  apply comparison.traversal.crossings_eq.trans
  apply comparison.traversal.cover.crossings_zero_of_imaginary_sign
    (Sign.ofCoordinate (prepared.edge.imagPart.eval comparison.interval.lower))
  intro time inside
  have same : time = comparison.interval.lower :=
    Basic.le_antisymm _ _ (ends ▸ inside.2) inside.1
  rw [same]

/-- The empty original word has zero crossings in its independently supplied scan. -/
theorem nil_crossings {curve : RationalCurve} {differential : Differential curve}
    (source : BranchAt curve) (included : curve.point source.1 ≠ 0)
    {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational))
    (source_eq : source.1 = start) (terminal_eq : source.1 = stop) :
    comparison.traversal.crossings = 0 :=
  stationary_crossings (.nil source included : Word differential source []) prepared comparison
    source_eq terminal_eq rfl

end Word

/-- The empty original primitive path compares its saved output with a zero increment.

The supplied Integral keeps its actual empty programme and output cache.
The same potential appears at both ends, and the period term is zero.
-/
def SourceReading.emptyComparison {curve : RationalCurve} {differential : Differential curve}
    (source : BranchAt curve) (included : curve.point source.1 ≠ 0)
    (integral : PrimitivePath.Integral (Word.primitive (.nil source included : Word differential source [])))
    (potential period : CoherentNamed) : Endpoint.Reading integral.output potential potential period 0 := by
  let zero := CoherentNamed.Coherence.exact 0
  have output : integral.output = zero := integral.output_original
  have residual : NamedEquivalent (Coherent.Additive.subtractName potential potential).name zero.name :=
    Arithmetic.Neg.coherentAdd_neg_right potential
  have target : NamedEquivalent
      (CoherentNamed.add (Coherent.Additive.subtractName potential potential)
        (CoherentNamed.mul zero period)).name zero.name :=
    (Congruence.coherentAdd_respects _ _ _ _ residual (Arithmetic.Mul.coherentMul_zero_left period)).trans
      (Arithmetic.Add.coherentAdd_zero_left zero)
  exact Eq.ndrec (motive := fun head : CoherentNamed =>
    Endpoint.Reading head potential potential period 0) target.symm output.symm

/-- Read the same empty Integral with the count of its independently supplied zero-span scan. -/
def SourceReading.emptyWordComparison {curve : RationalCurve} {differential : Differential curve}
    (source : BranchAt curve) (included : curve.point source.1 ≠ 0)
    (integral : PrimitivePath.Integral (Word.primitive (.nil source included : Word differential source [])))
    (potential period : CoherentNamed) {start stop : Rational} (prepared : Prepared curve start stop)
    (scan : Turn.Path.Winding.Comparison prepared.edge (1 : Rational))
    (source_eq : source.1 = start) (terminal_eq : source.1 = stop) :
    Endpoint.Reading integral.output potential potential period scan.traversal.crossings :=
  Eq.ndrec (motive := fun count : Int => Endpoint.Reading integral.output potential potential period count)
    (SourceReading.emptyComparison source included integral potential period)
    (Word.nil_crossings (differential := differential) source included prepared scan source_eq terminal_eq).symm

set_option genInjectivity false in
/-- Erased original source factories retain the same path, Integral and independently computed geometric reading.

A constructor supplies every original geometry, source, observation and
completed factory equation. The proposition selects no runtime data;
its comparison is the same supplied paid source value.
-/
private inductive SourceReading.Witness : {start finish : CoherentNamed} →
    {path : PrimitivePath start finish} → (integral : PrimitivePath.Integral path) →
    (firstPotential lastPotential period : CoherentNamed) → (count : Int) →
    Endpoint.Reading integral.output firstPotential lastPotential period count → Prop where
  /-- Retain the original empty word, its Integral and its independent zero-span scan. -/
  | emptyWord
      {curve : RationalCurve} {differential : Differential curve}
      (source : BranchAt curve) (included : curve.point source.1 ≠ 0)
      (integral : PrimitivePath.Integral (Word.primitive (.nil source included : Word differential source [])))
      (potential period : CoherentNamed) {start stop : Rational} (prepared : Prepared curve start stop)
      (scan : Turn.Path.Winding.Comparison prepared.edge (1 : Rational))
      (source_eq : source.1 = start) (terminal_eq : source.1 = stop)
      (differential_eq : prepared.differential = differential) :
      SourceReading.Witness integral potential potential period scan.traversal.crossings
        (SourceReading.emptyWordComparison source included integral potential period prepared scan
          source_eq terminal_eq)
  /-- Retain the original stationary word and its independently prepared physical scan. -/
  | stationary
      {curve : RationalCurve} {differential : Differential curve}
      {source : BranchAt curve} {targets : List (BranchAt curve)}
      (word : Oriented differential source targets)
      (same : ∀ index, (word.sourceIndex index).1 = (word.targetIndex index).1)
      {start stop : Rational} (prepared : Prepared curve start stop)
      (scan : Turn.Path.Winding.Comparison prepared.edge 1)
      (source_eq : source.1 = start) (terminal_eq : (terminal word).1 = stop)
      (differential_eq : prepared.differential = differential)
      (canonical : Source 1) (period : Program Source.periodOperations)
      (periodOriginal : period = canonical.periodProgram)
      (periodFold : CoherentNamed × Geometric.GeometricApproximation)
      (periodGeometricOriginal : periodFold.2 = RefinementProgram.geometricSum canonical.word)
      (first : Source.Endpoint.Observation canonical periodFold scan.traversal.initial.direction)
      (last : Source.Endpoint.Observation canonical periodFold scan.traversal.terminal.direction)
      (firstCompared : NamedEquivalent first.fold.1.name (PeriodMatrix.geometricNamed first.fold.2).name)
      (lastCompared : NamedEquivalent last.fold.1.name (PeriodMatrix.geometricNamed last.fold.2).name)
      (firstPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point source.1))
      (lastPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point (terminal word).1))
      (firstPotential lastPotential : CoherentNamed)
      (firstOriginal : firstPotential = CoherentNamed.add
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
          (Positive.Coherent.positiveLog (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point source.1))))
            (PositiveReal.exact _ firstPositive)))
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) first.fold.1))
      (lastOriginal : lastPotential = CoherentNamed.add
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
          (Positive.Coherent.positiveLog
            (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point (terminal word).1))))
            (PositiveReal.exact _ lastPositive)))
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) last.fold.1))
      (integral : PrimitivePath.Integral word.primitive)
      (geometric : Fin targets.length → Geometric.GeometricApproximation)
      (geometricOriginal : ∀ index, geometric index = (Cell.Oriented.primitive (word.step index)).program.geometric)
      (periodOutputOriginal : periodFold.1 = RefinementProgram.outputSum canonical.word)
      (complexPeriod : CoherentNamed)
      (periodNameOriginal : complexPeriod = CoherentNamed.mul
        (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) periodFold.1) :
      SourceReading.Witness integral firstPotential lastPotential complexPeriod scan.traversal.crossings
        (Word.Oriented.stationary_reading word same prepared scan source_eq terminal_eq canonical period
          periodOriginal periodFold periodGeometricOriginal first last firstCompared lastCompared firstPositive
          lastPositive firstPotential lastPotential firstOriginal lastOriginal integral geometric geometricOriginal
          periodOutputOriginal complexPeriod periodNameOriginal)
  /-- Retain the actual oriented-word radius/canonical source factory. -/
  | word
      {unit :
        DyadicSource 1}
      {unitUnitHead :
        CoherentNamed}
      {unitUnitView :
        GeometricApproximation}
      {unitUnitOriginal :
        unitUnitHead = unit.program.output}
      {unitUnitViewOriginal :
        unitUnitView =
        unit.program.geometric}
      {unitUnitCompared :
        NamedEquivalent unitUnitHead.name unitUnitView.toApproximation.toNamed}
      {unitUnitComparedOriginal :
        unitUnitCompared = Comparison.output_equivalent_geometric_ofObservations
        unit.program unitUnitHead unitUnitView unitUnitOriginal unitUnitViewOriginal}
      {unitReference :
        RefinementProgram}
      {unitLocalProgram :
        RefinementProgram}
      {unitFirst :
        Rational → Canonical}
      {unitSecond :
        Rational → Canonical}
      {unitThird :
        Rational → Canonical}
      {unitReferenceAdmitted :
        unitReference.Admits unitFirst}
      {unitUnitAdmitted :
        unit.program.Admits unitSecond}
      {unitReduced :
        Canonical}
      {unitReducedOriginal :
        unitReduced = coordinate (Reduction.reducedArgument 2)}
      {unitBound :
        Gaussian.Norm.Basic.normSq unitReduced ≤ 1 / 9}
      {unitSourceCoordinate :
        Spatial.Coordinate 0 unitReduced}
      {unitLocalStages :
        ∀ depth, Local.Primitive.Stage
        unitSourceCoordinate depth}
      {unitLocalProgramOriginal :
        unitLocalProgram =
        Local.Primitive.program unitLocalStages (of_decide_eq_true
        rfl) unitBound}
      {unitThirdOriginal :
        ∀ time, 0 ≤ time → time ≤ 1 →
        (unitReduced - 0) * (2 / (1 - (Geometry.Rational.Affine.line 0 (unitReduced - 0) time) ^ 2)) = unitThird
        time}
      {unitReferenceStages :
        ∀ depth, RefinementProgram.PrimitiveStage unitReference depth}
      {unitMap :
        Rational → Rational}
      {unitTangent :
        Rational → Rational}
      {unitInitial :
        Rational}
      {unitTerminal :
        Rational}
      {unitInitial_eq :
        unitMap 0 = unitInitial}
      {unitTerminal_eq :
        unitMap 1 = unitTerminal}
      {unitInside :
        ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ unitMap time ∧ unitMap time ≤ 1}
      {unitTangentBound :
        Rational}
      {unitDisplacementBound :
        Rational}
      {unitRemainderBound :
        Rational}
      {unitTangentNonnegative :
        0 ≤ unitTangentBound}
      {unitRemainderNonnegative :
        0 ≤ unitRemainderBound}
      {unitTangent_le :
        ∀ time, 0 ≤ time → time ≤ 1 → unitTangent time ^ 2 ≤ unitTangentBound}
      {unitDisplacement :
        ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        (unitMap x - unitMap y) ^ 2 ≤ unitDisplacementBound * (x - y) ^ 2}
      {unitRemainder :
        ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        (unitMap x - unitMap y - unitTangent y * (x - y)) ^ 2 ≤ unitRemainderBound * (x - y) ^ 4}
      {unitIntervalChain :
        ∀ time, 0 ≤ time → time ≤ 1 →
        unitSecond time = unitFirst (unitInitial + (unitTerminal - unitInitial) * time) * (⟨unitTerminal -
        unitInitial, 0⟩ : Canonical)}
      {unitMappedChain :
        ∀ time, 0 ≤ time → time ≤ 1 →
        unitThird time = unitFirst (unitMap time) * (⟨unitTangent time, 0⟩ : Canonical)}
      {unitPayment :
        Rational}
      {unitPaymentOriginal :
        unitPayment = 8 * ((unitTangentBound + (unitTerminal - unitInitial) ^ 2) *
        unitReference.errorScale + unit.program.errorScale + unitLocalProgram.errorScale)}
      {unitLocalHead :
        CoherentNamed}
      {unitLocalGeometric :
        GeometricApproximation}
      {unitLocalHeadOriginal :
        unitLocalHead = unitLocalProgram.output}
      {unitLocalGeometricOriginal :
        unitLocalGeometric = unitLocalProgram.geometric}
      {unitLocalCompared :
        NamedEquivalent unitLocalHead.name unitLocalGeometric.toApproximation.toNamed}
      {unitLocalComparedOriginal :
        unitLocalCompared = Comparison.output_equivalent_geometric_ofObservations
        unitLocalProgram unitLocalHead unitLocalGeometric unitLocalHeadOriginal unitLocalGeometricOriginal}
      {unitLocalSource :
        GeometricApproximation}
      {unitLocalSourceOriginal :
        unitLocalSource =
        Local.Primitive.source unitReduced unitBound}
      {unitPrimitiveMeaning :
        NamedEquivalent unitLocalHead.name (PeriodMatrix.geometricNamed
        unitLocalSource).name}
      {unitPrimitiveMeaningOriginal :
        unitPrimitiveMeaning =
        Local.Primitive.output_equivalent_source_ofObservations
        unitLocalStages unitBound unitLocalProgram unitLocalProgramOriginal unitLocalSource
        unitLocalSourceOriginal
        unitLocalHead unitLocalGeometric
        unitLocalHeadOriginal unitLocalGeometricOriginal unitLocalCompared unitLocalComparedOriginal}
      {unitSourceMeaning :
        NamedEquivalent (PeriodMatrix.geometricNamed unitLocalSource).name Dyadic.Name.logTwo}
      {unitSourceMeaningOriginal :
        unitSourceMeaning = Local.Name.source_equivalent_ofExact
        (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (of_decide_eq_true rfl) (of_decide_eq_true
        rfl)) 2
        (fun _candidate possible => possible) unitReduced unitReducedOriginal unitBound unitLocalSource
        unitLocalSourceOriginal}
      {unitUnitMeaning :
        NamedEquivalent unitUnitHead.name unitLocalHead.name}
      {unitUnitMeaningOriginal :
        Dyadic.Name.Calibration.UnitOriginal
        (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first :=
        unitFirst)
        (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted) (unitAdmitted
        :=
        unitUnitAdmitted)
        (reduced := unitReduced) (bound := unitBound) (sourceCoordinate := unitSourceCoordinate) (localStages :=
        unitLocalStages)
        (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
        (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial :=
        unitInitial)
        (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside :=
        unitInside)
        (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound) (remainderBound :=
        unitRemainderBound)
        (tangentNonnegative := unitTangentNonnegative) (remainderNonnegative := unitRemainderNonnegative)
        (tangent_le := unitTangent_le) (displacement := unitDisplacement) (remainder := unitRemainder)
        (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain) (payment := unitPayment)
        (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead := unitLocalHead)
        (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal :=
        unitUnitOriginal)
        (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
        (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
        (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
        (localComparedOriginal := unitLocalComparedOriginal)
        unitUnitMeaning}
      {unitLocalMeaning :
        NamedEquivalent unitLocalHead.name Dyadic.Name.logTwo}
      {unitLocalMeaningOriginal :
        Dyadic.Name.Calibration.LocalOriginal
        (localProgram := unitLocalProgram) (reduced := unitReduced) (reducedOriginal := unitReducedOriginal)
        (bound
        := unitBound)
        (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
        (localProgramOriginal := unitLocalProgramOriginal) (localHead := unitLocalHead) (localGeometric :=
        unitLocalGeometric)
        (localHeadOriginal := unitLocalHeadOriginal) (localGeometricOriginal := unitLocalGeometricOriginal)
        (localCompared := unitLocalCompared) (localComparedOriginal := unitLocalComparedOriginal)
        (localSource := unitLocalSource) (localSourceOriginal := unitLocalSourceOriginal)
        (primitiveMeaning := unitPrimitiveMeaning) (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal)
        (sourceMeaning := unitSourceMeaning) (sourceMeaningOriginal := unitSourceMeaningOriginal)
        unitLocalMeaning}
      {unitCalibration :
        Dyadic.Name.Calibration
        (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first :=
        unitFirst)
        (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted) (unitAdmitted
        :=
        unitUnitAdmitted)
        (reduced := unitReduced) (reducedOriginal := unitReducedOriginal) (bound := unitBound)
        (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
        (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
        (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial :=
        unitInitial)
        (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside :=
        unitInside)
        (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound) (remainderBound :=
        unitRemainderBound)
        (tangentNonnegative := unitTangentNonnegative) (remainderNonnegative := unitRemainderNonnegative)
        (tangent_le := unitTangent_le) (displacement := unitDisplacement) (remainder := unitRemainder)
        (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain) (payment := unitPayment)
        (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead := unitLocalHead)
        (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal :=
        unitUnitOriginal)
        (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
        (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
        (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
        (localComparedOriginal := unitLocalComparedOriginal) (localSource := unitLocalSource)
        (localSourceOriginal := unitLocalSourceOriginal) (primitiveMeaning := unitPrimitiveMeaning)
        (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal) (sourceMeaning := unitSourceMeaning)
        (sourceMeaningOriginal := unitSourceMeaningOriginal)
        unitUnitMeaning unitUnitMeaningOriginal unitLocalMeaning unitLocalMeaningOriginal}
      {unitPeriodName :
        CoherentNamed}
      {unitPeriodOriginal :
        unitPeriodName.name = Dyadic.Name.logTwo}
      {unitRow :
        NamedEquivalent unitUnitHead.name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) unitPeriodName).name}
      {unitRowOriginal :
        unitRow = Dyadic.Name.Calibration.unitReading
        (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first :=
        unitFirst)
        (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted)
        (unitAdmitted := unitUnitAdmitted) (reduced := unitReduced) (reducedOriginal := unitReducedOriginal)
        (bound := unitBound)
        (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
        (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
        (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial :=
        unitInitial)
        (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside :=
        unitInside)
        (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound)
        (remainderBound := unitRemainderBound) (tangentNonnegative := unitTangentNonnegative)
        (remainderNonnegative := unitRemainderNonnegative) (tangent_le := unitTangent_le) (displacement :=
        unitDisplacement)
        (remainder := unitRemainder) (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain)
        (payment := unitPayment) (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead
        := unitLocalHead)
        (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal :=
        unitUnitOriginal)
        (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
        (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
        (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
        (localComparedOriginal := unitLocalComparedOriginal) (localSource := unitLocalSource)
        (localSourceOriginal := unitLocalSourceOriginal) (primitiveMeaning := unitPrimitiveMeaning)
        (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal) (sourceMeaning := unitSourceMeaning)
        (sourceMeaningOriginal := unitSourceMeaningOriginal)
        (unitMeaning := unitUnitMeaning) (unitOriginal := unitUnitMeaningOriginal)
        (localMeaning := unitLocalMeaning) (localOriginal := unitLocalMeaningOriginal) unitCalibration
        unitPeriodName unitPeriodOriginal}
      {curve :
        RationalCurve}
      {start :
        Rational}
      {stop :
        Rational}
      {first :
        BranchAt curve}
      {targets :
        List (BranchAt curve)}
      {prepared :
        Turning.Prepared curve start stop}
      {word :
        Oriented prepared.differential first targets}
      {positions :
        List (Fin targets.length)}
      {positionsOriginal :
        positions = word.positions}
      {partials :
        Data.Vector (DensePolynomial Rational) 2}
      {partialsOriginal :
        partials = prepared.edge.derivatives}
      {raw :
        RationalPolynomial}
      {rawOriginal :
        raw = prepared.turningExpression partials 1}
      {defined :
        ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (start + (stop - start) * time) ≠ 0}
      {singletons :
        ∀ index : Fin targets.length, ∀ stage, ∃ model,
        ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model]}
      {firstOriginal :
        first.1 = start}
      {lastOriginal :
        (Word.Oriented.terminal word).1 = stop}
      {factor :
        Rational}
      {factorOriginal :
        factor = (stop - start)⁻¹}
      {spanNonzero :
        stop - start ≠ 0}
      {parameter :
        Fin targets.length → Rational → Rational}
      {tangent :
        Fin targets.length → Rational → Rational}
      {parameterOriginal :
        ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time =
        factor * (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re -
        start)}
      {tangentOriginal :
        ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time =
        factor * ((Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate
        time)).re}
      {inside :
        ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1}
      {tangentBound :
        Fin targets.length → Rational}
      {displacementBound :
        Fin targets.length → Rational}
      {remainderBound :
        Fin targets.length → Rational}
      {tangent_le :
        ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index}
      {displacement :
        ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        (parameter index x - parameter index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2}
      {remainder :
        ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        (parameter index x - parameter index y - tangent index y * (x - y)) ^ 2 ≤
        remainderBound index * (x - y) ^ 4}
      {path :
        PrimitivePath (BranchAt.output first) (BranchAt.output (Word.Oriented.terminal word))}
      {pathOriginal :
        path = primitiveTo word (Word.Oriented.terminal word) rfl}
      {integral :
        PrimitivePath.Integral path}
      {sourceGeometric :
        GeometricApproximation}
      {referenceGeometric :
        GeometricApproximation}
      {projected :
        GeometricApproximation}
      {sourceOriginal :
        sourceGeometric = RefinementProgram.geometricSum path.programs}
      {sourceComparison :
        Equivalence.NamedEquivalent integral.output.name
        (PeriodMatrix.geometricNamed sourceGeometric).name}
      {comparisonOriginal :
        sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal}
      {projectionOriginal :
        projected = (GeometricApproximation.exact Gaussian.Constants.inverseTwoI).mul
        (sourceGeometric.sub sourceGeometric.conj)}
      {interval :
        Interval.Bounds}
      {cover :
        Turn.Path.Cover prepared.edge interval}
      {leaves :
        List (Turn.Path.Cover.Leaf prepared.edge)}
      {physical :
        Fin leaves.length → Partition.Interval}
      {floor :
        Rational}
      {upper :
        Rational}
      {numeratorFactor :
        Rational}
      {bank :
        Turning.Prepared.CoverSources prepared interval cover leaves physical raw floor upper
        numeratorFactor}
      {referenceGeometricOriginal :
        referenceGeometric = bank.whole.program.geometric}
      {sourceMeaning :
        Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
        Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name bank.output.name}
      {sourceMeaningOriginal :
        sourceMeaning = imaginary_whole_outputs_ofObservations prepared word
        positions positionsOriginal partials partialsOriginal raw rawOriginal
        floor upper ((stop - start) ^ 2 * numeratorFactor) bank.whole defined singletons
        firstOriginal lastOriginal factor factorOriginal spanNonzero parameter tangent parameterOriginal
        tangentOriginal
        inside tangentBound displacementBound remainderBound tangent_le displacement remainder
        path pathOriginal integral sourceGeometric referenceGeometric projected sourceOriginal sourceComparison
        comparisonOriginal projectionOriginal bank.output bank.output_original referenceGeometricOriginal}
      {initial :
        interval.lower = start}
      {terminal :
        interval.upper = stop}
      {proper :
        start < stop}
      {reciprocal :
        Rational}
      {reciprocalOriginal :
        reciprocal = (stop - start)⁻¹}
      {normalized :
        List Partition.Interval}
      {countOriginal :
        normalized.length = leaves.length}
      {normalizedOriginal :
        ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
        Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal (physical (Fin.cast countOriginal
        index))}
      {coverWord :
        List RefinementProgram}
      {coverWordOriginal :
        coverWord = bank.word}
      {leafOutput :
        CoherentNamed}
      {leafOutputOriginal :
        leafOutput = RefinementProgram.outputSum coverWord}
      {leafGeometric :
        GeometricApproximation}
      {leafGeometricOriginal :
        leafGeometric = RefinementProgram.geometricSum coverWord}
      {coverComparison :
        Equivalence.NamedEquivalent bank.output.name leafOutput.name}
      {coverComparisonOriginal :
        coverComparison = bank.output_equivalent_ofObservations
        (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
        partials partialsOriginal rawOriginal initial terminal proper defined reciprocal reciprocalOriginal
        normalized countOriginal normalizedOriginal coverWord coverWordOriginal leafOutput leafOutputOriginal
        referenceGeometric leafGeometric referenceGeometricOriginal leafGeometricOriginal}
      {stageCount :
        Nat}
      {stageCurves :
        Fin stageCount → Fin 2 → RationalCurve}
      {stageIntervals :
        Fin stageCount → Fin 2 → Interval.Bounds}
      {stagePreparations :
        ∀ occurrence side,
        Prepared (stageCurves occurrence side) (stageIntervals occurrence side).lower (stageIntervals occurrence
        side).upper}
      {stageImaginary :
        Fin stageCount → Bool}
      {stagePartials :
        Fin stageCount → Fin 2 → VectorData CoordinatePolynomial 2}
      {stagePartials_original :
        ∀ occurrence side,
        stagePartials occurrence side = (stagePreparations occurrence side).edge.derivatives}
      {stagePivots :
        Fin stageCount → Fin 2 →
        CoordinatePolynomial}
      {stageTransverses :
        Fin stageCount → Fin 2 →
        CoordinatePolynomial}
      {stagePivotDerivatives :
        Fin stageCount → Fin 2 →
        CoordinatePolynomial}
      {stageTransverseDerivatives :
        Fin stageCount → Fin 2 →
        CoordinatePolynomial}
      {stagePivots_original :
        ∀ occurrence side, stagePivots occurrence side =
        if stageImaginary occurrence then (stagePreparations occurrence side).edge.imagPart else
        (stagePreparations occurrence side).edge.realPart}
      {stageTransverses_original :
        ∀ occurrence side, stageTransverses occurrence side =
        if stageImaginary occurrence then -(stagePreparations occurrence side).edge.realPart else
        (stagePreparations occurrence side).edge.imagPart}
      {stagePivotDerivatives_original :
        ∀ occurrence side,
        stagePivotDerivatives occurrence side = Dense.Derivative.derivative (stagePivots occurrence side)}
      {stageTransverseDerivatives_original :
        ∀ occurrence side,
        stageTransverseDerivatives occurrence side = Dense.Derivative.derivative (stageTransverses occurrence
        side)}
      {stageRadii :
        Fin stageCount → Rational}
      {stageFactors :
        Fin stageCount → Rational}
      {stageFactors_original :
        ∀ occurrence, stageFactors occurrence = 1 / (2 * stageRadii occurrence)}
      {stageCells :
        ∀ occurrence,
        Turn.Path.HalfPlane (stagePreparations occurrence 0).edge (stageIntervals occurrence 0)}
      {stageSourcePivots_original :
        ∀ occurrence, stagePivots occurrence 0 = (stageCells occurrence).pivot}
      {stageSourceTransverses_original :
        ∀ occurrence, stageTransverses occurrence 0 = (stageCells
        occurrence).transverse}
      {stageFirstPoints :
        Fin stageCount → Canonical}
      {stageLastPoints :
        Fin stageCount → Canonical}
      {stageFirstPoints_original :
        ∀ occurrence,
        stageFirstPoints occurrence = (stageCurves occurrence 0).point (stageIntervals occurrence 0).lower}
      {stageLastPoints_original :
        ∀ occurrence,
        stageLastPoints occurrence = (stageCurves occurrence 0).point (stageIntervals occurrence 0).upper}
      {stageDefined :
        ∀ occurrence time,
        (stageIntervals occurrence 0).Contains time → (stageCurves occurrence 0).denominatorAt time ≠ 0}
      {stageChords_original :
        ∀ occurrence, stageCurves occurrence 1 =
        Line.segment (stageFirstPoints occurrence) (stageLastPoints occurrence)}
      {stageChordIntervals_original :
        ∀ occurrence,
        stageIntervals occurrence 1 = (⟨0, 1, Data.Rat.Fraction.Order.Arithmetic.instZeroLEOneClass.zero_le_one⟩
        :
        Interval.Bounds)}
      {stageValues :
        ∀ occurrence side, Quotient.Values (stageTransverses occurrence side) (stagePivots occurrence
        side)
        (stageTransverseDerivatives occurrence side) (stagePivotDerivatives occurrence side) (stageIntervals
        occurrence
        side)}
      {stageFloors :
        Fin stageCount → Fin 2 → Rational}
      {stageSourceFloors_original :
        ∀ occurrence, stageFloors occurrence 0 =
        (stageCells occurrence).pivotCertificate.squaredFloor}
      {stageChordFloors_original :
        ∀ occurrence, stageFloors occurrence 1 =
        min ((if stageImaginary occurrence then (stageFirstPoints occurrence).im else (stageFirstPoints
        occurrence).re) ^ 2)
        ((if stageImaginary occurrence then (stageLastPoints occurrence).im else (stageLastPoints
        occurrence).re) ^ 2)}
      {stageRadiusBounds :
        ∀ occurrence,
        Turn.Path.HalfPlane.ratioRadius (stageValues occurrence 0).numeratorBounds (stageFloors occurrence 0) ≤
        stageRadii
        occurrence}
      {stagePrograms :
        Fin stageCount → Fin 2 → RefinementProgram}
      {stageCommon :
        Fin stageCount → RefinementProgram}
      {stageSourceHeads :
        Fin stageCount → CoherentNamed}
      {stageTargetHeads :
        Fin stageCount → CoherentNamed}
      {stageSourceHeads_original :
        ∀ occurrence, stageSourceHeads occurrence = (stagePrograms occurrence 0).output}
      {stageTargetHeads_original :
        ∀ occurrence, stageTargetHeads occurrence = (stagePrograms occurrence 1).output}
      {stageRaw :
        Fin stageCount → RationalPolynomial}
      {stageRawOriginal :
        ∀ index, stageRaw index = (stagePreparations index 0).turningExpression (stagePartials
        index 0) 1}
      {stageLower :
        Fin stageCount → Rational}
      {stageUpper :
        Fin stageCount → Rational}
      {stageNumeratorBound :
        Fin stageCount → Rational}
      {stageSources :
        ∀ index, RefinementProgram.AffineSource (stageRaw index)
        ⟨(stageIntervals index 0).lower, (stageIntervals index 0).upper⟩ (stageLower index) (stageUpper index)
        (stageNumeratorBound index)}
      {stageSourceProgramsOriginal :
        ∀ index, stagePrograms index 0 = (stageSources index).program}
      {stageChords :
        ∀ index, Prepared (stageCurves index 1) 0 1}
      {stageChordPivots :
        Fin stageCount → CoordinatePolynomial}
      {stageChordPivotsOriginal :
        ∀ index, stageChordPivots index =
        if (stageCells index).axis then (stageChords index).edge.imagPart else (stageChords index).edge.realPart}
      {stageChordMinimum :
        Fin stageCount → Rational}
      {stageChordCeiling :
        Fin stageCount → Rational}
      {stageChordMinimumOriginal :
        ∀ index, stageChordMinimum index =
        min ((if (stageCells index).axis then (stageFirstPoints index).im else (stageFirstPoints index).re) ^ 2)
        ((if (stageCells index).axis then (stageLastPoints index).im else (stageLastPoints index).re) ^ 2)}
      {stageChordCeilingOriginal :
        ∀ index,
        stageChordCeiling index = (stageFirstPoints index).normSq + (stageLastPoints index).normSq}
      {stageChordExpressions :
        Fin stageCount → RationalPolynomial}
      {stageChordExpressionsOriginal :
        ∀ index,
        stageChordExpressions index = Line.turningExpression (stageFirstPoints index) (stageLastPoints index) 1
        0 1}
      {stageChordNumeratorBound :
        Fin stageCount → Rational}
      {stageChordNumeratorBoundOriginal :
        ∀ index, stageChordNumeratorBound index =
        ((1 - 0) * ((stageFirstPoints index).re * (stageLastPoints index).im -
        (stageFirstPoints index).im * (stageLastPoints index).re)) ^ 2}
      {stageChordReciprocal :
        Fin stageCount → Rational}
      {stageChordReciprocalOriginal :
        ∀ index, stageChordReciprocal index = (stageChordCeiling index)⁻¹}
      {stageChordScaled :
        Fin stageCount → ScalarPolynomial}
      {stageChordResidual :
        Fin stageCount → ScalarPolynomial}
      {stageChordScaledOriginal :
        ∀ index,
        stageChordScaled index = Purelib.Polynomial.Ascending.Rational.Basic.scale (stageChordReciprocal index)
        (stageChordExpressions index).numerator}
      {stageChordResidualOriginal :
        ∀ index, stageChordResidual index =
        Reciprocal.residual (stageChordExpressions index).denominator (stageChordReciprocal index)}
      {stageChordBlock :
        Fin stageCount → Nat}
      {stageChordBlockOriginal :
        ∀ index, stageChordBlock index = Contraction.block (stageChordMinimum index)
        (stageChordCeiling index)}
      {stageChordConstructorOriginal :
        ∀ index,
        segmentProgramOriginal (stagePreparations index 0) (stageCells index) (stageFirstPoints index)
        (stageLastPoints
        index)
        (stageFirstPoints_original index) (stageLastPoints_original index) (stageDefined index)
        (stageCurves index 1) (stageChords_original index) (stageChords index) (stageChordPivots index)
        (stageChordPivotsOriginal index)
        (stageChordMinimum index) (stageChordCeiling index) (stageChordMinimumOriginal index)
        (stageChordCeilingOriginal
        index)
        (stageChordExpressions index) (stageChordExpressionsOriginal index) (stageChordNumeratorBound index)
        (stageChordNumeratorBoundOriginal index) (stageChordReciprocal index) (stageChordReciprocalOriginal
        index)
        (stageChordScaled index) (stageChordResidual index) (stageChordScaledOriginal index)
        (stageChordResidualOriginal
        index)
        (stageChordBlock index) (stageChordBlockOriginal index) (stagePrograms index 1)}
      {stageCommonLower :
        Fin stageCount → Rational}
      {stageCommonUpper :
        Fin stageCount → Rational}
      {stageCommonBound :
        Fin stageCount → Rational}
      {stageCommonSources :
        ∀ index, RefinementProgram.AffineSource Circle.kernel
        ⟨-stageRadii index, stageRadii index⟩ (stageCommonLower index) (stageCommonUpper index)
        (stageCommonBound index)}
      {stageCommonOriginal :
        ∀ index, stageCommon index = (stageCommonSources index).program.scale (⟨1 / 2, 0⟩ :
        Canonical)}
      {stageVertex :
        Type}
      {stagePoint :
        stageVertex → Canonical}
      {stageStarts :
        Fin stageCount → stageVertex}
      {stageFinishes :
        Fin stageCount → stageVertex}
      {stagePointFirstOriginal :
        ∀ index, stageFirstPoints index = stagePoint (stageStarts index)}
      {stagePointLastOriginal :
        ∀ index, stageLastPoints index = stagePoint (stageFinishes index)}
      {stageRadialCurves :
        VectorData RationalCurve stageCount}
      {stageRadialCurvesOriginal :
        ∀ index,
        stageRadialCurves index = Line.segment (stagePoint (stageStarts index)) (stagePoint (stageFinishes
        index))}
      {stageRadialWhole :
        DependentVector fun index : Fin stageCount => Prepared (stageRadialCurves index) 0 1}
      {stageRadialPartitions :
        DependentVector fun index : Fin stageCount =>
        AxisPartition 0 1 (Line.Radial.cuts (stagePoint (stageStarts index)) (stagePoint (stageFinishes index)))}
      {stageRadialBanks :
        DependentVector fun index : Fin stageCount =>
        Line.Radial.CellPrograms (stageRadialCurves index) (stagePoint (stageStarts index)) (stagePoint
        (stageFinishes
        index)) 1
        (stageRadialPartitions.get index)}
      {stageRadialPhysical :
        DependentVector fun index : Fin stageCount =>
        DependentVector fun cell : Fin (stageRadialPartitions.get index).count =>
        Prepared (stageRadialCurves index) (Line.Radial.cellAt (stageRadialPartitions.get index) cell).lower
        (Line.Radial.cellAt (stageRadialPartitions.get index) cell).upper}
      {stageRadialPhysicalOriginal :
        ∀ index cell, (stageRadialPhysical.get index).get cell =
        Line.Radial.CellPrograms.physical (stageRadialBanks.get index) cell}
      {stageRadialPrograms :
        DependentVector fun index : Fin stageCount =>
        VectorData RefinementProgram (stageRadialPartitions.get index).count}
      {stageRadialProgramsOriginal :
        ∀ index cell, (stageRadialPrograms.get index) cell =
        Line.Radial.CellPrograms.program (stageRadialBanks.get index) cell}
      {stageChordPrograms :
        VectorData RefinementProgram stageCount}
      {stageChordProgramsOriginal :
        ∀ index, stageChordPrograms index = stagePrograms index 1}
      {stageWord :
        List (Fin stageCount)}
      {stageChordOutput :
        CoherentNamed}
      {stageRadialOutput :
        CoherentNamed}
      {stageSourceOutputOriginal :
        leafOutput = RefinementProgram.outputSum
        (stageWord.map (fun index => stagePrograms index 0))}
      {stageChordOutputOriginal :
        stageChordOutput = RefinementProgram.outputSum
        (stageWord.map (fun index => stagePrograms index 1))}
      {stageRadialOccurrences :
        List (Source.Primitive.CellOccurrence stageRadialPartitions)}
      {stageRadialInventory :
        stageRadialOccurrences =
        Source.Primitive.wordCells stageRadialPartitions stageWord}
      {stageRadialOutputOriginal :
        stageRadialOutput = RefinementProgram.outputSum
        (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
      {stageChordHeads :
        VectorData CoherentNamed stageCount}
      {stageChordHeadsOriginal :
        ∀ index, stageChordHeads index = (stageChordPrograms index).output}
      {stageRadialHeads :
        DependentVector fun index : Fin stageCount =>
        VectorData CoherentNamed (stageRadialPartitions.get index).count}
      {stageRadialHeadsOriginal :
        ∀ index cell,
        (stageRadialHeads.get index) cell = ((stageRadialPrograms.get index) cell).output}
      {stageRadialRows :
        VectorData (List RefinementProgram) stageCount}
      {stageRadialRowsOriginal :
        ∀ index, stageRadialRows index =
        List.ofFn (fun cell => (stageRadialPrograms.get index) cell)}
      {stageChordGeometric :
        GeometricApproximation}
      {stageRadialGeometric :
        GeometricApproximation}
      {stageChordGeometricOriginal :
        stageChordGeometric =
        RefinementProgram.geometricSum (stageWord.map stageChordPrograms)}
      {stageRadialGeometricOriginal :
        stageRadialGeometric = RefinementProgram.geometricSum
        (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
      {stageRadialComparison :
        RefinementProgram.OutputSumComparison (stageWord.map stageChordPrograms)
        (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
      {stageRadialComparisonOriginal :
        stageRadialComparison = partition_word_compare stageRadialCurves
        (fun index => Line.Radial.cuts (stagePoint (stageStarts index)) (stagePoint (stageFinishes index)))
        stageRadialPartitions (fun index => Line.Radial.cellAt (stageRadialPartitions.get index)) (fun _ _ =>
        rfl)
        stageRadialWhole stageRadialPhysical stageChordPrograms stageRadialPrograms 1
        (canonicalChordAdmissions (curves := stageCurves) (preparations := stagePreparations) (cells :=
        stageCells)
        (firstPoints :=
        stageFirstPoints) (lastPoints := stageLastPoints) (firstPoints_original := stageFirstPoints_original)
        (lastPoints_original :=
        stageLastPoints_original) (defined := stageDefined) (chords_original := stageChords_original) (programs
        :=
        stagePrograms) (chords
        := stageChords) (chordPivots := stageChordPivots) (chordPivotsOriginal := stageChordPivotsOriginal)
        (chordMinimum :=
        stageChordMinimum) (chordCeiling := stageChordCeiling) (chordMinimumOriginal :=
        stageChordMinimumOriginal)
        (chordCeilingOriginal := stageChordCeilingOriginal) (chordExpressions := stageChordExpressions)
        (chordExpressionsOriginal
        := stageChordExpressionsOriginal) (chordNumeratorBound := stageChordNumeratorBound)
        (chordNumeratorBoundOriginal
        :=
        stageChordNumeratorBoundOriginal) (chordReciprocal := stageChordReciprocal) (chordReciprocalOriginal :=
        stageChordReciprocalOriginal) (chordScaled := stageChordScaled) (chordResidual := stageChordResidual)
        (chordScaledOriginal :=
        stageChordScaledOriginal) (chordResidualOriginal := stageChordResidualOriginal) (chordBlock :=
        stageChordBlock)
        (chordBlockOriginal := stageChordBlockOriginal) (chordConstructorOriginal :=
        stageChordConstructorOriginal)
        (pointFirstOriginal := stagePointFirstOriginal) (pointLastOriginal := stagePointLastOriginal)
        (radialCurves :=
        stageRadialCurves) (radialCurvesOriginal := stageRadialCurvesOriginal) (radialWhole := stageRadialWhole)
        (chordPrograms :=
        stageChordPrograms) (chordProgramsOriginal := stageChordProgramsOriginal))
        (canonicalCellAdmissions (radialPartitions := stageRadialPartitions) (radialBanks := stageRadialBanks)
        (radialPhysical :=
        stageRadialPhysical) (radialPhysicalOriginal := stageRadialPhysicalOriginal) (radialPrograms :=
        stageRadialPrograms)
        (radialProgramsOriginal := stageRadialProgramsOriginal)) stageRadialRows stageRadialRowsOriginal
        stageWord
        stageRadialOccurrences
        (stageRadialInventory.trans (Source.Primitive.wordCells_eq _ _))
        stageChordHeads stageChordHeadsOriginal stageRadialHeads stageRadialHeadsOriginal stageChordOutput
        stageRadialOutput
        stageChordGeometric stageRadialGeometric (canonicalChordOutputOriginal (chordPrograms :=
        stageChordPrograms)
        (chordProgramsOriginal := stageChordProgramsOriginal) (word := stageWord) (chordOutput :=
        stageChordOutput)
        (chordOutputOriginal := stageChordOutputOriginal)) stageRadialOutputOriginal
        stageChordGeometricOriginal stageRadialGeometricOriginal}
      {stageSourceComparison :
        RefinementProgram.OutputSumComparison
        (stageWord.map (fun index => stagePrograms index 0)) (stageWord.map (fun index => stagePrograms index
        1))}
      {stageSourceGeometric :
        GeometricApproximation}
      {stageSourceGeometricOriginal :
        stageSourceGeometric = RefinementProgram.geometricSum
        (stageWord.map (fun index => stagePrograms index 0))}
      {stageSourceChordGeometricOriginal :
        stageChordGeometric = RefinementProgram.geometricSum
        (stageWord.map (fun index => stagePrograms index 1))}
      {stageSourceComparisonOriginal :
        stageSourceComparison =
        segment_word_compare_ofSourcesAndWholeObservations stageCurves stageIntervals stagePreparations
        stageImaginary stagePartials stagePartials_original
        stagePivots stageTransverses stagePivotDerivatives stageTransverseDerivatives stagePivots_original
        stageTransverses_original
        stagePivotDerivatives_original stageTransverseDerivatives_original stageRadii stageFactors
        stageFactors_original
        stageCells stageSourcePivots_original stageSourceTransverses_original stageFirstPoints stageLastPoints
        stageFirstPoints_original stageLastPoints_original stageDefined stageChords_original
        stageChordIntervals_original
        stageValues stageFloors stageSourceFloors_original stageChordFloors_original stageRadiusBounds
        stagePrograms
        stageCommon
        stageSourceHeads stageTargetHeads stageSourceHeads_original stageTargetHeads_original
        stageRaw stageRawOriginal stageLower stageUpper stageNumeratorBound stageSources
        stageSourceProgramsOriginal
        stageChords stageChordPivots
        stageChordPivotsOriginal stageChordMinimum stageChordCeiling stageChordMinimumOriginal
        stageChordCeilingOriginal
        stageChordExpressions
        stageChordExpressionsOriginal stageChordNumeratorBound stageChordNumeratorBoundOriginal
        stageChordReciprocal
        stageChordReciprocalOriginal
        stageChordScaled stageChordResidual stageChordScaledOriginal stageChordResidualOriginal stageChordBlock
        stageChordBlockOriginal
        stageChordConstructorOriginal
        stageCommonLower stageCommonUpper stageCommonBound stageCommonSources stageCommonOriginal stageWord
        leafOutput
        stageChordOutput
        stageSourceOutputOriginal stageChordOutputOriginal
        stageSourceGeometric stageChordGeometric
        stageSourceGeometricOriginal
        stageSourceChordGeometricOriginal}
      {stageSourceFields :
        stageSourceComparison.first = leafOutput ∧
        stageSourceComparison.last = stageChordOutput}
      {stageSourceController :
        Equivalence.NamedEquivalent leafOutput.name stageChordOutput.name}
      {stageSourceControllerOriginal :
        stageSourceController = stageSourceComparison.onOutputs
        leafOutput stageChordOutput stageSourceFields.1 stageSourceFields.2}
      {stageRadialFields :
        stageRadialComparison.first = stageChordOutput ∧
        stageRadialComparison.last = stageRadialOutput}
      {stageRadialController :
        Equivalence.NamedEquivalent stageChordOutput.name stageRadialOutput.name}
      {stageRadialControllerOriginal :
        stageRadialController = stageRadialComparison.onOutputs
        stageChordOutput stageRadialOutput stageRadialFields.1 stageRadialFields.2}
      {canonicalChords :
        Turning.Prepared.CoverSources.Chords bank}
      {canonicalWhole :
        Turn.Path.Winding.Comparison prepared.edge 1}
      {canonicalIntervalOriginal :
        canonicalWhole.interval = interval}
      {canonicalCoverOriginal :
        cover = Eq.ndrec (motive := fun span => Turn.Path.Cover prepared.edge span)
        canonicalWhole.traversal.cover canonicalIntervalOriginal}
      {canonicalDomain :
        ∀ index : Fin leaves.length, ∀ time,
        (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0}
      {canonicalFirstPoint :
        Canonical}
      {canonicalLastPoint :
        Canonical}
      {canonicalFirstPointOriginal :
        canonicalFirstPoint = canonicalChords.points 0}
      {canonicalLastPointOriginal :
        canonicalLastPoint = canonicalChords.points (Fin.last
        canonicalChords.word.length)}
      {canonicalFirstDefined :
        curve.denominatorAt canonicalWhole.interval.lower ≠ 0}
      {canonicalLastDefined :
        curve.denominatorAt canonicalWhole.interval.upper ≠ 0}
      {canonicalPartitions :
        DependentVector fun index : Fin leaves.length =>
        AxisPartition 0 1 (Line.Radial.cuts (canonicalChords.first index) (canonicalChords.last index))}
      {canonicalRadial :
        DependentVector fun index : Fin leaves.length =>
        CellPrograms (canonicalChords.curves index) (canonicalChords.first index) (canonicalChords.last index) 1
        (canonicalPartitions.get index)}
      {canonicalMatrices :
        DependentVector fun index : Fin leaves.length =>
        VectorData (Matrix2 Rational) (canonicalPartitions.get index).count}
      {canonicalRestricted :
        DependentVector fun index : Fin leaves.length =>
        VectorData (Matrix2 Rational) (canonicalPartitions.get index).count}
      {canonicalMinimum :
        DependentVector fun index : Fin leaves.length => VectorData Rational
        (canonicalPartitions.get index).count}
      {canonicalMatrixOriginal :
        ∀ index, canonicalMatrices.get index = CellPrograms.matrices (canonicalRadial.get
        index)}
      {canonicalRestrictedOriginal :
        ∀ index,
        canonicalRestricted.get index = CellPrograms.restrictions (canonicalRadial.get index)}
      {canonicalMinimumOriginal :
        ∀ index, canonicalMinimum.get index = CellPrograms.minima (canonicalRadial.get
        index)}
      {canonicalPhysicalRows :
        DependentVector fun index : Fin leaves.length =>
        DependentVector fun cell : Fin (canonicalPartitions.get index).count =>
        Prepared (canonicalChords.curves index) (Line.Radial.cellAt (canonicalPartitions.get index) cell).lower
        (Line.Radial.cellAt (canonicalPartitions.get index) cell).upper}
      {canonicalPhysicalOriginal :
        ∀ index,
        canonicalPhysicalRows.get index = CellPrograms.physicals (canonicalRadial.get index)}
      {canonicalProjectedRows :
        DependentVector fun index : Fin leaves.length =>
        DependentVector fun cell : Fin (canonicalPartitions.get index).count =>
        Prepared (Line.Radial.project (canonicalChords.curves index) ((canonicalMatrices.get index) cell))
        (Line.Radial.cellAt (canonicalPartitions.get index) cell).lower (Line.Radial.cellAt
        (canonicalPartitions.get
        index) cell).upper}
      {canonicalPrograms :
        DependentVector fun index : Fin leaves.length =>
        VectorData RefinementProgram (canonicalPartitions.get index).count}
      {canonicalProgramsOriginal :
        ∀ index, canonicalPrograms.get index = CellPrograms.programs
        (canonicalRadial.get index)}
      {canonicalWord :
        List (Fin leaves.length)}
      {canonicalWordOriginal :
        canonicalWord = canonicalChords.positions}
      {canonicalSource :
        Source 1}
      {canonicalPeriod :
        CertifiedProgram.Program periodOperations}
      {canonicalPeriodOriginal :
        canonicalPeriod = canonicalSource.periodProgram}
      {canonicalOccurrences :
        List (Primitive.CellOccurrence (point := fun point : Canonical => point)
        (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions)}
      {canonicalOccurrencesOriginal :
        canonicalOccurrences = Primitive.wordCells (point := fun point : Canonical =>
        point)
        (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions canonicalWord}
      {canonicalGeometricOriginal :
        stageRadialGeometric = RefinementProgram.geometricSum
        (canonicalOccurrences.map (fun occurrence => (canonicalPrograms.get occurrence.1) occurrence.2))}
      {canonicalInitial :
        Endpoint.Prefix canonicalSource canonicalWhole.traversal.initial.direction}
      {canonicalTerminal :
        Endpoint.Prefix canonicalSource canonicalWhole.traversal.terminal.direction}
      {canonicalFirstRaw :
        CoherentNamed
        × GeometricApproximation}
      {canonicalLastRaw :
        CoherentNamed
        × GeometricApproximation}
      {canonicalPeriodFold :
        CoherentNamed
        × GeometricApproximation}
      {canonicalFirstFold :
        CoherentNamed
        × GeometricApproximation}
      {canonicalLastFold :
        CoherentNamed
        × GeometricApproximation}
      {canonicalFirstRawOriginal :
        canonicalFirstRaw.2 = RefinementProgram.geometricSum
        ((Endpoint.occurrences canonicalInitial.quadrant).map (Endpoint.program canonicalSource
        canonicalInitial.program))}
      {canonicalLastRawOriginal :
        canonicalLastRaw.2 = RefinementProgram.geometricSum
        ((Endpoint.occurrences canonicalTerminal.quadrant).map (Endpoint.program canonicalSource
        canonicalTerminal.program))}
      {canonicalPeriodGeometricOriginal :
        canonicalPeriodFold.2 = RefinementProgram.geometricSum
        canonicalSource.word}
      {canonicalFirstFoldOriginal :
        canonicalFirstFold = Endpoint.ofFolds canonicalInitial.quadrant
        canonicalInitial.time canonicalFirstRaw canonicalPeriodFold}
      {canonicalLastFoldOriginal :
        canonicalLastFold = Endpoint.ofFolds canonicalTerminal.quadrant
        canonicalTerminal.time canonicalLastRaw canonicalPeriodFold}
      {canonicalHeads :
        Primitive.CellOccurrence (point := fun point : Canonical => point)
        (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions → CoherentNamed}
      {canonicalHeadsOriginal :
        ∀ occurrence, canonicalHeads occurrence = ((canonicalPrograms.get occurrence.1)
        occurrence.2).output}
      {canonicalQuarters :
        VectorData CoherentNamed 4}
      {canonicalQuartersOriginal :
        ∀ index, canonicalQuarters index = (canonicalSource.programs index).output}
      {canonicalInitialOutput :
        CoherentNamed}
      {canonicalTerminalOutput :
        CoherentNamed}
      {canonicalInitialOutputOriginal :
        canonicalInitialOutput = canonicalInitial.program.output}
      {canonicalTerminalOutputOriginal :
        canonicalTerminalOutput = canonicalTerminal.program.output}
      {canonicalSourceOutputOriginal :
        stageRadialOutput = RefinementProgram.outputSum
        (canonicalOccurrences.map (fun occurrence => (canonicalPrograms.get occurrence.1) occurrence.2))}
      {canonicalFirstRawOutput :
        canonicalFirstRaw.1 = RefinementProgram.outputSum
        ((Endpoint.occurrences canonicalInitial.quadrant).map (Endpoint.program canonicalSource
        canonicalInitial.program))}
      {canonicalLastRawOutput :
        canonicalLastRaw.1 = RefinementProgram.outputSum
        ((Endpoint.occurrences canonicalTerminal.quadrant).map (Endpoint.program canonicalSource
        canonicalTerminal.program))}
      {canonicalPeriodOutputOriginal :
        canonicalPeriodFold.1 = RefinementProgram.outputSum canonicalSource.word}
      {canonicalController :
        NamedEquivalent stageRadialOutput.name
        (CoherentNamed.add (Additive.subtractName canonicalLastFold.1 canonicalFirstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (Primitive.wordCrossings canonicalChords.comparisons canonicalWord : Canonical))
        canonicalPeriodFold.1)).name}
      {canonicalControllerOriginal :
        canonicalController = Primitive.word_output_equivalent_of_prefixes
        canonicalSource canonicalPeriod canonicalPeriodOriginal
        (fun point : Canonical => point) canonicalChords.first canonicalChords.last canonicalChords.curves
        canonicalChords.curves_original
        canonicalChords.preparations canonicalChords.comparisons canonicalPartitions canonicalMatrices
        canonicalRestricted canonicalMinimum
        (Chords.saved_matrices canonicalChords canonicalPartitions canonicalRadial canonicalMatrices
        canonicalMatrixOriginal)
        (Chords.saved_restricted canonicalChords canonicalPartitions canonicalRadial canonicalMatrices
        canonicalRestricted canonicalMatrixOriginal canonicalRestrictedOriginal)
        (Chords.saved_minimum canonicalChords canonicalPartitions canonicalRadial canonicalMinimum
        canonicalMinimumOriginal)
        canonicalPhysicalRows canonicalProjectedRows canonicalPrograms
        (Chords.saved_admitted canonicalChords canonicalPartitions canonicalRadial canonicalPhysicalRows
        canonicalPhysicalOriginal canonicalPrograms canonicalProgramsOriginal)
        (Chords.saved_path canonicalChords canonicalFirstPoint canonicalLastPoint canonicalFirstPointOriginal
        canonicalLastPointOriginal canonicalWord canonicalWordOriginal)
        canonicalOccurrences canonicalOccurrencesOriginal stageRadialGeometric canonicalGeometricOriginal
        canonicalWhole.traversal.initial.direction canonicalWhole.traversal.terminal.direction canonicalInitial
        canonicalTerminal
        (Chords.first_nonzero canonicalChords canonicalWhole canonicalIntervalOriginal canonicalFirstPoint
        canonicalFirstPointOriginal canonicalFirstDefined)
        (Chords.last_nonzero canonicalChords canonicalWhole canonicalIntervalOriginal canonicalLastPoint
        canonicalLastPointOriginal canonicalLastDefined)
        (Chords.first_phase canonicalChords canonicalWhole canonicalIntervalOriginal canonicalFirstPoint
        canonicalFirstPointOriginal canonicalFirstDefined)
        (Chords.last_phase canonicalChords canonicalWhole canonicalIntervalOriginal canonicalLastPoint
        canonicalLastPointOriginal canonicalLastDefined)
        canonicalFirstRaw canonicalLastRaw canonicalPeriodFold canonicalFirstFold canonicalLastFold
        canonicalFirstRawOriginal canonicalLastRawOriginal canonicalPeriodGeometricOriginal
        canonicalFirstFoldOriginal canonicalLastFoldOriginal canonicalHeads canonicalHeadsOriginal
        canonicalQuarters
        canonicalQuartersOriginal canonicalInitialOutput canonicalTerminalOutput
        canonicalInitialOutputOriginal canonicalTerminalOutputOriginal stageRadialOutput
        canonicalSourceOutputOriginal
        canonicalFirstRawOutput canonicalLastRawOutput
        canonicalPeriodOutputOriginal}
      {canonicalReading :
        CoherentNamed}
      {canonicalReadingOriginal :
        canonicalReading =
        (CoherentNamed.add (Additive.subtractName canonicalLastFold.1 canonicalFirstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (canonicalWhole.traversal.crossings : Canonical)) canonicalPeriodFold.1))}
      {canonicalScanner :
        Equivalence.NamedEquivalent stageRadialOutput.name canonicalReading.name}
      {canonicalScannerOriginal :
        canonicalScanner = Eq.mp
        (congrArg (fun target : CoherentNamed => Equivalence.NamedEquivalent stageRadialOutput.name target.name)
        canonicalReadingOriginal.symm)
        (Chords.output_equivalent_ofPrefixComparison
        canonicalChords canonicalWhole canonicalIntervalOriginal canonicalCoverOriginal canonicalDomain
        canonicalFirstPoint canonicalLastPoint canonicalFirstPointOriginal canonicalLastPointOriginal
        canonicalFirstDefined canonicalLastDefined canonicalPartitions canonicalRadial canonicalMatrices
        canonicalRestricted canonicalMinimum canonicalMatrixOriginal canonicalRestrictedOriginal
        canonicalMinimumOriginal canonicalPhysicalRows canonicalPhysicalOriginal canonicalProjectedRows
        canonicalPrograms
        canonicalProgramsOriginal canonicalWord canonicalWordOriginal
        canonicalSource canonicalPeriod canonicalPeriodOriginal canonicalOccurrences
        canonicalOccurrencesOriginal
        stageRadialGeometric canonicalGeometricOriginal canonicalInitial canonicalTerminal
        canonicalFirstRaw canonicalLastRaw canonicalPeriodFold canonicalFirstFold canonicalLastFold
        canonicalFirstRawOriginal canonicalLastRawOriginal canonicalPeriodGeometricOriginal
        canonicalFirstFoldOriginal canonicalLastFoldOriginal canonicalHeads canonicalHeadsOriginal
        canonicalQuarters
        canonicalQuartersOriginal canonicalInitialOutput canonicalTerminalOutput
        stageRadialOutput canonicalInitialOutputOriginal canonicalTerminalOutputOriginal
        canonicalSourceOutputOriginal
        canonicalFirstRawOutput canonicalLastRawOutput
        canonicalPeriodOutputOriginal canonicalController canonicalControllerOriginal)}
      {coveredPair :
        Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
        Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name leafOutput.name}
      {coveredPairOriginal :
        coveredPair =
        imaginary_cover_outputs_ofObservations sourceMeaningOriginal coverComparisonOriginal}
      {wholeProjected :
        Equivalence.NamedEquivalent
        (PeriodMatrix.geometricNamed projected).name stageRadialOutput.name}
      {wholeProjectedOriginal :
        wholeProjected =
        (coveredPair.2.trans stageSourceController).trans stageRadialController}
      {radiusConjugated :
        Differential curve.conjugate}
      {radiusRadius :
        Differential curve.normSq}
      {radiusNumerator :
        DensePolynomial Rational}
      {radiusDenominator :
        DensePolynomial Rational}
      {radiusNumeratorDerivative :
        DensePolynomial Rational}
      {radiusDenominatorDerivative :
        DensePolynomial Rational}
      {radiusNumeratorOriginal :
        radiusNumerator = Components.realPart curve.normSq.numerator}
      {radiusDenominatorOriginal :
        radiusDenominator = Components.realPart curve.normSq.denominator}
      {radiusNumeratorDerivativeOriginal :
        radiusNumeratorDerivative = Dense.Derivative.derivative radiusNumerator}
      {radiusDenominatorDerivativeOriginal :
        radiusDenominatorDerivative = Dense.Derivative.derivative
        radiusDenominator}
      {radiusLowerValue :
        Rational}
      {radiusUpperValue :
        Rational}
      {radiusFactor :
        Rational}
      {radiusOrdered :
        radiusLowerValue < radiusUpperValue}
      {radiusFactorOriginal :
        radiusFactor = 1 / (radiusUpperValue - radiusLowerValue)}
      {radiusExpression :
        RationalPolynomial}
      {radiusReferenceLower :
        Rational}
      {radiusReferenceUpper :
        Rational}
      {radiusReferenceBound :
        Rational}
      {radiusReferenceBounds :
        RefinementProgram.RationalBounds radiusExpression radiusReferenceLower
        radiusReferenceUpper radiusReferenceBound}
      {radiusReference :
        RefinementProgram}
      {radiusReferenceOriginal :
        radiusReference = RefinementProgram.ofRational radiusExpression
        radiusReferenceLower radiusReferenceUpper radiusReferenceBound radiusReferenceBounds}
      {radiusKernel :
        ∀ time, 0 ≤ time → time ≤ 1 → radiusExpression.eval (Gaussian.Cast.Path.ofCoordinate time) =
        (⟨(radiusUpperValue - radiusLowerValue) / (radiusLowerValue + (radiusUpperValue - radiusLowerValue) *
        time), 0⟩ : Canonical)}
      {radiusSingletons :
        ∀ index : Fin targets.length, ∀ stage, ∃ model,
        ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model]}
      {radiusInside :
        ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
        0 ≤ Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
        index) time ∧
        Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
        index) time ≤ 1}
      {radiusTangentBound :
        Fin targets.length → Rational}
      {radiusDisplacementBound :
        Fin targets.length → Rational}
      {radiusRemainderBound :
        Fin targets.length → Rational}
      {radiusTangent_le :
        ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
        Cell.Oriented.radiusTangent radiusNumerator radiusDenominator radiusNumeratorDerivative
        radiusDenominatorDerivative radiusFactor
        (word.step index) time ^ 2 ≤ radiusTangentBound index}
      {radiusDisplacement :
        ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        (Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
        index) x -
        Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
        index) y) ^ 2 ≤
        radiusDisplacementBound index * (x - y) ^ 2}
      {radiusRemainder :
        ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        (Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
        index) x -
        Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
        index) y -
        Cell.Oriented.radiusTangent radiusNumerator radiusDenominator radiusNumeratorDerivative
        radiusDenominatorDerivative radiusFactor
        (word.step index) y * (x - y)) ^ 2 ≤ radiusRemainderBound index * (x - y) ^ 4}
      {radiusEndpointInterval :
        Partition.Interval}
      {radiusEndpointFirst :
        radiusEndpointInterval.start =
        Quotient.normalize radiusNumerator radiusDenominator Primitive.unitInterval (-radiusLowerValue)
        radiusFactor first.1}
      {radiusEndpointLast :
        radiusEndpointInterval.finish =
        Quotient.normalize radiusNumerator radiusDenominator Primitive.unitInterval (-radiusLowerValue)
        radiusFactor (Word.Oriented.terminal word).1}
      {radiusEndpointInside :
        ∀ time, 0 ≤ time → time ≤ 1 →
        0 ≤ Partition.Affine.sourceParameter radiusEndpointInterval time ∧
        Partition.Affine.sourceParameter radiusEndpointInterval time ≤ 1}
      {radiusEndpointLower :
        Rational}
      {radiusEndpointUpper :
        Rational}
      {radiusEndpointBound :
        Rational}
      {radiusEndpointSource :
        RefinementProgram.AffineSource radiusExpression radiusEndpointInterval
        radiusEndpointLower radiusEndpointUpper radiusEndpointBound}
      {radiusReferenceCell :
        Nat → CellModel}
      {radiusReferenceCellOriginal :
        ∀ stage, (radiusReference.model stage).cells = [radiusReferenceCell stage]}
      {radiusActual :
        ∀ stage, DensePrimitive (Primitive.displacedPolynomial (radiusReferenceCell stage))
        Primitive.unitBox}
      {radiusActualOriginal :
        ∀ stage, radiusActual stage =
        DensePrimitive.ofPolynomial (Primitive.displacedPolynomial (radiusReferenceCell stage))
        Primitive.unitBox}
      {radiusEndpointGeometric :
        GeometricApproximation}
      {radiusTrace :
        GeometricApproximation}
      {radiusEndpointOutput :
        CoherentNamed}
      {radiusEndpointOriginal :
        radiusEndpointGeometric = radiusEndpointSource.program.geometric}
      {radiusEndpointOutputOriginal :
        radiusEndpointOutput = radiusEndpointSource.program.output}
      {radiusEndpointComparison :
        Equivalence.NamedEquivalent radiusEndpointOutput.name
        (PeriodMatrix.geometricNamed radiusEndpointGeometric).name}
      {radiusEndpointComparisonOriginal :
        radiusEndpointComparison =
        Comparison.output_equivalent_geometric_ofObservations
        radiusEndpointSource.program radiusEndpointOutput radiusEndpointGeometric radiusEndpointOutputOriginal
        radiusEndpointOriginal}
      {radiusTraceOriginal :
        radiusTrace = sourceGeometric.add sourceGeometric.conj}
      {radiusPayment :
        Rational}
      {radiusPaymentOriginal :
        radiusPayment = (word.positions.length : Rational) * Squares.coordinateSum
        (word.positions.map (fun index => 4 * (radiusTangentBound index * radiusReference.errorScale +
        4 * (Cell.Oriented.primitive (word.step index)).program.errorScale)))}
      {radiusRadiusCompared :
        Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
        Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed radiusTrace).name radiusEndpointOutput.name}
      {radiusRadiusComparedOriginal :
        radiusRadiusCompared =
        radius_interval_outputs_ofObservations word radiusConjugated radiusRadius radiusNumerator
        radiusDenominator
        radiusNumeratorDerivative radiusDenominatorDerivative radiusNumeratorOriginal radiusDenominatorOriginal
        radiusNumeratorDerivativeOriginal radiusDenominatorDerivativeOriginal radiusLowerValue radiusUpperValue
        radiusFactor radiusOrdered radiusFactorOriginal
        radiusExpression radiusReferenceLower radiusReferenceUpper radiusReferenceBound radiusReferenceBounds
        radiusReference radiusReferenceOriginal radiusKernel
        radiusSingletons radiusInside radiusTangentBound radiusDisplacementBound radiusRemainderBound
        radiusTangent_le radiusDisplacement radiusRemainder
        radiusEndpointInterval radiusEndpointFirst radiusEndpointLast radiusEndpointInside radiusEndpointLower
        radiusEndpointUpper radiusEndpointBound
        radiusEndpointSource
        radiusReferenceCell radiusReferenceCellOriginal radiusActual radiusActualOriginal path pathOriginal
        integral
        sourceGeometric radiusEndpointGeometric radiusTrace radiusEndpointOutput sourceOriginal sourceComparison
        comparisonOriginal
        radiusEndpointOriginal radiusEndpointOutputOriginal radiusEndpointComparison
        radiusEndpointComparisonOriginal radiusTraceOriginal
        radiusPayment radiusPaymentOriginal}
      {radiusReferenceCoefficient :
        radiusExpression = intervalCoefficient radiusLowerValue radiusUpperValue}
      {radiusFirstNorm :
        Rational}
      {radiusLastNorm :
        Rational}
      {radiusFirstNormOriginal :
        radiusFirstNorm = Gaussian.Norm.Basic.normSq (curve.point first.1)}
      {radiusLastNormOriginal :
        radiusLastNorm = Gaussian.Norm.Basic.normSq (curve.point
        (Word.Oriented.terminal word).1)}
      {radiusFirstDefined :
        curve.denominatorAt first.1 ≠ 0}
      {radiusLastDefined :
        curve.denominatorAt (Word.Oriented.terminal word).1 ≠ 0}
      {radiusFirstPositive :
        0 < radiusFirstNorm}
      {radiusLastPositive :
        0 < radiusLastNorm}
      {radiusPhysical :
        IntervalSource.Observed radiusFirstNorm radiusLastNorm radiusFirstPositive
        radiusLastPositive}
      {radiusTraceOutput :
        CoherentNamed}
      {radiusDifference :
        CoherentNamed}
      {radiusTraceOutputOriginal :
        radiusTraceOutput = PeriodMatrix.geometricNamed radiusTrace}
      {radiusDifferenceOriginal :
        radiusDifference = CoherentNamed.add
        (Positive.Coherent.positiveLog (Named.exact (coordinate radiusLastNorm)) (PositiveReal.exact
        radiusLastNorm
        radiusLastPositive))
        (CoherentNamed.neg (Positive.Coherent.positiveLog
        (Named.exact (coordinate radiusFirstNorm)) (PositiveReal.exact radiusFirstNorm radiusFirstPositive)))}
      {radiusPhysicalCompared :
        NamedEquivalent (IntervalSource.Observed.output radiusPhysical).name
        radiusDifference.name}
      {radiusPhysicalComparedOriginal :
        HEq radiusPhysicalCompared
        (IntervalSource.Observed.positive_interval_output_equivalent
        unitCalibration unitPeriodName unitPeriodOriginal unitRow unitRowOriginal
        radiusFirstNorm radiusLastNorm radiusFirstPositive radiusLastPositive radiusPhysical)}
      {radiusEndpointCompared :
        NamedEquivalent radiusEndpointOutput.name radiusDifference.name}
      {radiusEndpointComparedOriginal :
        HEq radiusEndpointCompared
        (radius_positive_endpoint_ofObservations
        (unitCalibration := unitCalibration) (unitPeriodName := unitPeriodName)
        (unitPeriodOriginal := unitPeriodOriginal) (unitRow := unitRow) (unitRowOriginal := unitRowOriginal)
        word radiusNumerator radiusDenominator radiusNumeratorOriginal radiusDenominatorOriginal
        radiusLowerValue
        radiusUpperValue radiusFactor radiusOrdered
        radiusFactorOriginal radiusExpression radiusReferenceLower radiusReferenceUpper radiusReferenceBound
        radiusReferenceBounds radiusReferenceCoefficient
        radiusEndpointInterval radiusEndpointFirst radiusEndpointLast radiusEndpointInside radiusEndpointLower
        radiusEndpointUpper radiusEndpointBound
        radiusEndpointSource
        radiusEndpointGeometric radiusEndpointOutput radiusEndpointOriginal radiusEndpointOutputOriginal
        radiusEndpointComparison
        radiusEndpointComparisonOriginal
        radiusFirstNorm radiusLastNorm radiusFirstNormOriginal radiusLastNormOriginal radiusFirstDefined
        radiusLastDefined radiusFirstPositive radiusLastPositive
        radiusPhysical radiusDifference radiusDifferenceOriginal radiusPhysicalCompared
        radiusPhysicalComparedOriginal)}
      {radiusPair :
        Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
        Equivalence.NamedEquivalent radiusTraceOutput.name radiusDifference.name}
      {radiusPairOriginal :
        radiusPair = radius_trace_outputs_ofObservations
        (unit := unit)
        (unitUnitHead := unitUnitHead)
        (unitUnitView := unitUnitView)
        (unitUnitOriginal := unitUnitOriginal)
        (unitUnitViewOriginal := unitUnitViewOriginal)
        (unitUnitCompared := unitUnitCompared)
        (unitUnitComparedOriginal := unitUnitComparedOriginal)
        (unitReference := unitReference)
        (unitLocalProgram := unitLocalProgram)
        (unitFirst := unitFirst)
        (unitSecond := unitSecond)
        (unitThird := unitThird)
        (unitReferenceAdmitted := unitReferenceAdmitted)
        (unitUnitAdmitted := unitUnitAdmitted)
        (unitReduced := unitReduced)
        (unitReducedOriginal := unitReducedOriginal)
        (unitBound := unitBound)
        (unitSourceCoordinate := unitSourceCoordinate)
        (unitLocalStages := unitLocalStages)
        (unitLocalProgramOriginal := unitLocalProgramOriginal)
        (unitThirdOriginal := unitThirdOriginal)
        (unitReferenceStages := unitReferenceStages)
        (unitMap := unitMap)
        (unitTangent := unitTangent)
        (unitInitial := unitInitial)
        (unitTerminal := unitTerminal)
        (unitInitial_eq := unitInitial_eq)
        (unitTerminal_eq := unitTerminal_eq)
        (unitInside := unitInside)
        (unitTangentBound := unitTangentBound)
        (unitDisplacementBound := unitDisplacementBound)
        (unitRemainderBound := unitRemainderBound)
        (unitTangentNonnegative := unitTangentNonnegative)
        (unitRemainderNonnegative := unitRemainderNonnegative)
        (unitTangent_le := unitTangent_le)
        (unitDisplacement := unitDisplacement)
        (unitRemainder := unitRemainder)
        (unitIntervalChain := unitIntervalChain)
        (unitMappedChain := unitMappedChain)
        (unitPayment := unitPayment)
        (unitPaymentOriginal := unitPaymentOriginal)
        (unitLocalHead := unitLocalHead)
        (unitLocalGeometric := unitLocalGeometric)
        (unitLocalHeadOriginal := unitLocalHeadOriginal)
        (unitLocalGeometricOriginal := unitLocalGeometricOriginal)
        (unitLocalCompared := unitLocalCompared)
        (unitLocalComparedOriginal := unitLocalComparedOriginal)
        (unitLocalSource := unitLocalSource)
        (unitLocalSourceOriginal := unitLocalSourceOriginal)
        (unitPrimitiveMeaning := unitPrimitiveMeaning)
        (unitPrimitiveMeaningOriginal := unitPrimitiveMeaningOriginal)
        (unitSourceMeaning := unitSourceMeaning)
        (unitSourceMeaningOriginal := unitSourceMeaningOriginal)
        (unitUnitMeaning := unitUnitMeaning)
        (unitUnitMeaningOriginal := unitUnitMeaningOriginal)
        (unitLocalMeaning := unitLocalMeaning)
        (unitLocalMeaningOriginal := unitLocalMeaningOriginal)
        (unitCalibration := unitCalibration)
        (unitPeriodName := unitPeriodName)
        (unitPeriodOriginal := unitPeriodOriginal)
        (unitRow := unitRow)
        (unitRowOriginal := unitRowOriginal) word radiusConjugated radiusRadius radiusNumerator
        radiusDenominator
        radiusNumeratorDerivative radiusDenominatorDerivative radiusNumeratorOriginal radiusDenominatorOriginal
        radiusNumeratorDerivativeOriginal radiusDenominatorDerivativeOriginal radiusLowerValue radiusUpperValue
        radiusFactor radiusOrdered radiusFactorOriginal radiusExpression radiusReferenceLower
        radiusReferenceUpper
        radiusReferenceBound radiusReferenceBounds radiusReference radiusReferenceOriginal radiusKernel
        radiusSingletons radiusInside radiusTangentBound radiusDisplacementBound radiusRemainderBound
        radiusTangent_le radiusDisplacement radiusRemainder radiusEndpointInterval radiusEndpointFirst
        radiusEndpointLast radiusEndpointInside radiusEndpointLower radiusEndpointUpper radiusEndpointBound
        radiusEndpointSource radiusReferenceCell radiusReferenceCellOriginal radiusActual radiusActualOriginal
        path
        pathOriginal integral sourceGeometric radiusEndpointGeometric radiusTrace radiusEndpointOutput
        sourceOriginal sourceComparison comparisonOriginal radiusEndpointOriginal radiusEndpointOutputOriginal
        radiusEndpointComparison radiusEndpointComparisonOriginal radiusTraceOriginal radiusPayment
        radiusPaymentOriginal radiusRadiusCompared radiusRadiusComparedOriginal radiusReferenceCoefficient
        radiusFirstNorm radiusLastNorm radiusFirstNormOriginal radiusLastNormOriginal radiusFirstDefined
        radiusLastDefined radiusFirstPositive radiusLastPositive radiusPhysical radiusTraceOutput
        radiusDifference
        radiusTraceOutputOriginal radiusDifferenceOriginal radiusPhysicalCompared radiusPhysicalComparedOriginal
        radiusEndpointCompared radiusEndpointComparedOriginal}
      {angularCompared :
        Equivalence.NamedEquivalent
        (PeriodMatrix.geometricNamed projected).name canonicalReading.name}
      {angularComparedOriginal :
        angularCompared = imaginary_canonical_output_ofObservations
        (sourceMeaning := sourceMeaning) (coverComparison := coverComparison) (coveredPair := coveredPair)
        (stageSourceComparison := stageSourceComparison) (stageRadialComparison := stageRadialComparison)
        (stageSourceController := stageSourceController) (stageRadialController := stageRadialController)
        (wholeProjected := wholeProjected) (canonicalScanner := canonicalScanner)
        (canonicalReading := canonicalReading) (canonicalReadingOriginal := canonicalReadingOriginal)
        (stageRadialFields := stageRadialFields)
        (stageSourceFields := stageSourceFields)
        (stageRadialInventory := stageRadialInventory)
        (stageChordProgramsOriginal := stageChordProgramsOriginal)
        (stageRadialProgramsOriginal := stageRadialProgramsOriginal)
        (stageRadialPhysicalOriginal := stageRadialPhysicalOriginal)
        (stageRadialBanks := stageRadialBanks)
        (stageRadialCurvesOriginal := stageRadialCurvesOriginal)
        (stagePointLastOriginal := stagePointLastOriginal)
        (stagePointFirstOriginal := stagePointFirstOriginal)
        (sourceMeaningOriginal := sourceMeaningOriginal) (coverComparisonOriginal := coverComparisonOriginal)
        (stageSourceComparisonOriginal := stageSourceComparisonOriginal)
        (stageRadialComparisonOriginal := stageRadialComparisonOriginal)
        (stageSourceControllerOriginal := stageSourceControllerOriginal)
        (stageRadialControllerOriginal := stageRadialControllerOriginal)
        (canonicalScannerOriginal := canonicalScannerOriginal)
        (coveredPairOriginal := coveredPairOriginal) (wholeProjectedOriginal := wholeProjectedOriginal)}
      {firstName :
        CoherentNamed}
      {lastName :
        CoherentNamed}
      {period :
        CoherentNamed}
      {firstPotential :
        CoherentNamed}
      {lastPotential :
        CoherentNamed}
      {reading :
        CoherentNamed}
      {firstNameOriginal :
        firstName = Positive.Coherent.positiveLog
        (Named.exact (coordinate radiusFirstNorm)) (PositiveReal.exact radiusFirstNorm radiusFirstPositive)}
      {lastNameOriginal :
        lastName = Positive.Coherent.positiveLog
        (Named.exact (coordinate radiusLastNorm)) (PositiveReal.exact radiusLastNorm radiusLastPositive)}
      {periodOriginal :
        period = CoherentNamed.mul
        (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalPeriodFold.1}
      {firstPotentialOriginal :
        firstPotential = CoherentNamed.add
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) firstName)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
        canonicalFirstFold.1)}
      {lastPotentialOriginal :
        lastPotential = CoherentNamed.add
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) lastName)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalLastFold.1)}
      {readingOriginal :
        reading = CoherentNamed.add
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) radiusDifference)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalReading)}
      {traceCompared :
        Equivalence.NamedEquivalent
        (PeriodMatrix.geometricNamed radiusTrace).name radiusDifference.name}
      {traceComparedOriginal :
        traceCompared = Eq.ndrec
        (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent value.name radiusDifference.name)
        radiusPair.2 radiusTraceOutputOriginal}
      {reconstruction :
        Equivalence.NamedEquivalent integral.output.name reading.name}
      {reconstructionOriginal :
        reconstruction = Geometric.Coherent.Comparison.coherentFromParts_ofObservations
        integral.output radiusDifference canonicalReading reading sourceGeometric radiusTrace projected
        radiusTraceOriginal projectionOriginal sourceComparison traceCompared angularCompared readingOriginal}
      {grouping :
        Equivalence.NamedEquivalent reading.name
        (CoherentNamed.add (Coherent.Additive.subtractName lastPotential firstPotential)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (canonicalWhole.traversal.crossings : Canonical))
        period)).name}
      {groupingOriginal :
        grouping = canonicalGrouping firstName lastName radiusDifference
        canonicalFirstFold.1 canonicalLastFold.1 canonicalReading canonicalPeriodFold.1 period firstPotential
        lastPotential reading
        canonicalWhole.traversal.crossings
        (canonicalRadiusDifference (radiusDifferenceOriginal := radiusDifferenceOriginal)
        firstNameOriginal lastNameOriginal) canonicalReadingOriginal periodOriginal
        firstPotentialOriginal lastPotentialOriginal readingOriginal}
      (actual : Endpoint.Reading integral.output firstPotential lastPotential period
        canonicalWhole.traversal.crossings)
      (actualOriginal :
        HEq actual (@Word.Oriented.radius_canonical_reading_ofObservations unit unitUnitHead unitUnitView
          unitUnitOriginal unitUnitViewOriginal unitUnitCompared unitUnitComparedOriginal unitReference
          unitLocalProgram unitFirst unitSecond unitThird unitReferenceAdmitted unitUnitAdmitted unitReduced
          unitReducedOriginal unitBound unitSourceCoordinate unitLocalStages unitLocalProgramOriginal
          unitThirdOriginal unitReferenceStages unitMap unitTangent unitInitial unitTerminal unitInitial_eq
          unitTerminal_eq unitInside unitTangentBound unitDisplacementBound unitRemainderBound
          unitTangentNonnegative unitRemainderNonnegative unitTangent_le unitDisplacement unitRemainder
          unitIntervalChain unitMappedChain unitPayment unitPaymentOriginal unitLocalHead unitLocalGeometric
          unitLocalHeadOriginal unitLocalGeometricOriginal unitLocalCompared unitLocalComparedOriginal
          unitLocalSource unitLocalSourceOriginal unitPrimitiveMeaning unitPrimitiveMeaningOriginal
          unitSourceMeaning unitSourceMeaningOriginal unitUnitMeaning unitUnitMeaningOriginal unitLocalMeaning
          unitLocalMeaningOriginal unitCalibration unitPeriodName unitPeriodOriginal unitRow unitRowOriginal curve
          start stop first targets prepared word positions positionsOriginal partials partialsOriginal raw
          rawOriginal defined singletons firstOriginal lastOriginal factor factorOriginal spanNonzero parameter
          tangent parameterOriginal tangentOriginal inside tangentBound displacementBound remainderBound tangent_le
          displacement remainder path pathOriginal integral sourceGeometric referenceGeometric projected
          sourceOriginal sourceComparison comparisonOriginal projectionOriginal interval cover leaves physical floor
          upper numeratorFactor bank referenceGeometricOriginal sourceMeaning sourceMeaningOriginal initial terminal
          proper reciprocal reciprocalOriginal normalized countOriginal normalizedOriginal coverWord
          coverWordOriginal leafOutput leafOutputOriginal leafGeometric leafGeometricOriginal coverComparison
          coverComparisonOriginal stageCount stageCurves stageIntervals stagePreparations stageImaginary
          stagePartials stagePartials_original stagePivots stageTransverses stagePivotDerivatives
          stageTransverseDerivatives stagePivots_original stageTransverses_original stagePivotDerivatives_original
          stageTransverseDerivatives_original stageRadii stageFactors stageFactors_original stageCells
          stageSourcePivots_original stageSourceTransverses_original stageFirstPoints stageLastPoints
          stageFirstPoints_original stageLastPoints_original stageDefined stageChords_original
          stageChordIntervals_original stageValues stageFloors stageSourceFloors_original stageChordFloors_original
          stageRadiusBounds stagePrograms stageCommon stageSourceHeads stageTargetHeads stageSourceHeads_original
          stageTargetHeads_original stageRaw stageRawOriginal stageLower stageUpper stageNumeratorBound stageSources
          stageSourceProgramsOriginal stageChords stageChordPivots stageChordPivotsOriginal stageChordMinimum
          stageChordCeiling stageChordMinimumOriginal stageChordCeilingOriginal stageChordExpressions
          stageChordExpressionsOriginal stageChordNumeratorBound stageChordNumeratorBoundOriginal
          stageChordReciprocal stageChordReciprocalOriginal stageChordScaled stageChordResidual
          stageChordScaledOriginal stageChordResidualOriginal stageChordBlock stageChordBlockOriginal
          stageChordConstructorOriginal stageCommonLower stageCommonUpper stageCommonBound stageCommonSources
          stageCommonOriginal stageVertex stagePoint stageStarts stageFinishes stagePointFirstOriginal
          stagePointLastOriginal stageRadialCurves stageRadialCurvesOriginal stageRadialWhole stageRadialPartitions
          stageRadialBanks stageRadialPhysical stageRadialPhysicalOriginal stageRadialPrograms
          stageRadialProgramsOriginal stageChordPrograms stageChordProgramsOriginal stageWord stageChordOutput
          stageRadialOutput stageSourceOutputOriginal stageChordOutputOriginal stageRadialOccurrences
          stageRadialInventory stageRadialOutputOriginal stageChordHeads stageChordHeadsOriginal stageRadialHeads
          stageRadialHeadsOriginal stageRadialRows stageRadialRowsOriginal stageChordGeometric stageRadialGeometric
          stageChordGeometricOriginal stageRadialGeometricOriginal stageRadialComparison
          stageRadialComparisonOriginal stageSourceComparison stageSourceGeometric stageSourceGeometricOriginal
          stageSourceChordGeometricOriginal stageSourceComparisonOriginal stageSourceFields stageSourceController
          stageSourceControllerOriginal stageRadialFields stageRadialController stageRadialControllerOriginal
          canonicalChords canonicalWhole canonicalIntervalOriginal canonicalCoverOriginal canonicalDomain
          canonicalFirstPoint canonicalLastPoint canonicalFirstPointOriginal canonicalLastPointOriginal
          canonicalFirstDefined canonicalLastDefined canonicalPartitions canonicalRadial canonicalMatrices
          canonicalRestricted canonicalMinimum canonicalMatrixOriginal canonicalRestrictedOriginal
          canonicalMinimumOriginal canonicalPhysicalRows canonicalPhysicalOriginal canonicalProjectedRows
          canonicalPrograms canonicalProgramsOriginal canonicalWord canonicalWordOriginal canonicalSource
          canonicalPeriod canonicalPeriodOriginal canonicalOccurrences canonicalOccurrencesOriginal
          canonicalGeometricOriginal canonicalInitial canonicalTerminal canonicalFirstRaw canonicalLastRaw
          canonicalPeriodFold canonicalFirstFold canonicalLastFold canonicalFirstRawOriginal
          canonicalLastRawOriginal canonicalPeriodGeometricOriginal canonicalFirstFoldOriginal
          canonicalLastFoldOriginal canonicalHeads canonicalHeadsOriginal canonicalQuarters
          canonicalQuartersOriginal canonicalInitialOutput canonicalTerminalOutput canonicalInitialOutputOriginal
          canonicalTerminalOutputOriginal canonicalSourceOutputOriginal canonicalFirstRawOutput
          canonicalLastRawOutput canonicalPeriodOutputOriginal canonicalController canonicalControllerOriginal
          canonicalReading canonicalReadingOriginal canonicalScanner canonicalScannerOriginal coveredPair
          coveredPairOriginal wholeProjected wholeProjectedOriginal radiusConjugated radiusRadius radiusNumerator
          radiusDenominator radiusNumeratorDerivative radiusDenominatorDerivative radiusNumeratorOriginal
          radiusDenominatorOriginal radiusNumeratorDerivativeOriginal radiusDenominatorDerivativeOriginal
          radiusLowerValue radiusUpperValue radiusFactor radiusOrdered radiusFactorOriginal radiusExpression
          radiusReferenceLower radiusReferenceUpper radiusReferenceBound radiusReferenceBounds radiusReference
          radiusReferenceOriginal radiusKernel radiusSingletons radiusInside radiusTangentBound
          radiusDisplacementBound radiusRemainderBound radiusTangent_le radiusDisplacement radiusRemainder
          radiusEndpointInterval radiusEndpointFirst radiusEndpointLast radiusEndpointInside radiusEndpointLower
          radiusEndpointUpper radiusEndpointBound radiusEndpointSource radiusReferenceCell
          radiusReferenceCellOriginal radiusActual radiusActualOriginal radiusEndpointGeometric radiusTrace
          radiusEndpointOutput radiusEndpointOriginal radiusEndpointOutputOriginal radiusEndpointComparison
          radiusEndpointComparisonOriginal radiusTraceOriginal radiusPayment radiusPaymentOriginal
          radiusRadiusCompared radiusRadiusComparedOriginal radiusReferenceCoefficient radiusFirstNorm
          radiusLastNorm radiusFirstNormOriginal radiusLastNormOriginal radiusFirstDefined radiusLastDefined
          radiusFirstPositive radiusLastPositive radiusPhysical radiusTraceOutput radiusDifference
          radiusTraceOutputOriginal radiusDifferenceOriginal radiusPhysicalCompared radiusPhysicalComparedOriginal
          radiusEndpointCompared radiusEndpointComparedOriginal radiusPair radiusPairOriginal angularCompared
          angularComparedOriginal firstName lastName period firstPotential lastPotential reading firstNameOriginal
          lastNameOriginal periodOriginal firstPotentialOriginal lastPotentialOriginal readingOriginal traceCompared
          traceComparedOriginal reconstruction reconstructionOriginal grouping groupingOriginal)) :
      SourceReading.Witness integral firstPotential lastPotential period canonicalWhole.traversal.crossings actual

  /-- Retain the genuine original Circle period factory and its independent four-quarter scan bank. -/
  | unitLoop
      {diamond :
        Line.Radial.Diamond.Source 1}
      {seed :
        Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)}
      {loop :
        (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) ×
        PrimitivePath seed.output terminal.output}
      {loopOriginal :
        loop = Circle.Logarithm.unitLoop seed}
      {programs :
        List RefinementProgram}
      {programsOriginal :
        programs = loop.2.programs}
      {integral :
        PrimitivePath.Integral loop.2}
      {firstDifferential :
        RationalCurve.Differential (Circle.circle 1)}
      {secondDifferential :
        RationalCurve.Differential (Circle.circle Gaussian.Constants.imaginaryUnit)}
      {thirdDifferential :
        RationalCurve.Differential (Circle.circle (-1))}
      {fourthDifferential :
        RationalCurve.Differential (Circle.circle (-Gaussian.Constants.imaginaryUnit))}
      {kernelProgram :
        RefinementProgram}
      {kernelAdmitted :
        kernelProgram.Admits (fun time => Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time))}
      {kernels :
        List RefinementProgram}
      {scaledPrograms :
        List RefinementProgram}
      {kernelsOriginal :
        kernels = [kernelProgram, kernelProgram, kernelProgram, kernelProgram]}
      {scaledOriginal :
        scaledPrograms = (Circle.Logarithm.unitLoop seed).2.programs.map
        (fun program => program.scale (⟨0, -1⟩ : Canonical))}
      {diamondObservations :
        VectorData CoherentNamed 4}
      {kernelObservations :
        VectorData CoherentNamed kernels.length}
      {observations :
        VectorData CoherentNamed scaledPrograms.length}
      {diamondObservationsOriginal :
        ∀ index : Quadrant,
        diamondObservations index = (diamond.programs index).output}
      {kernelObservationsOriginal :
        ∀ index : Fin kernels.length,
        kernelObservations index = (kernels[index.val]'index.isLt).output}
      {observationsOriginal :
        ∀ index : Fin scaledPrograms.length,
        observations index = (scaledPrograms[index.val]'index.isLt).output}
      {diamondOutput :
        CoherentNamed}
      {kernelOutput :
        CoherentNamed}
      {scaledOutput :
        CoherentNamed}
      {kernelGeometric :
        GeometricApproximation}
      {scaledGeometric :
        GeometricApproximation}
      {diamondOriginal :
        diamondOutput = RefinementProgram.outputSum diamond.word}
      {kernelOriginal :
        kernelOutput = RefinementProgram.outputSum kernels}
      {outputOriginal :
        scaledOutput = RefinementProgram.outputSum scaledPrograms}
      {kernelGeometricOriginal :
        kernelGeometric = RefinementProgram.geometricSum kernels}
      {scaledGeometricOriginal :
        scaledGeometric = RefinementProgram.geometricSum scaledPrograms}
      {unscaledGeometric :
        GeometricApproximation}
      {unscaledGeometricOriginal :
        unscaledGeometric = RefinementProgram.geometricSum programs}
      {comparison :
        RefinementProgram.OutputSumComparison scaledPrograms diamond.word}
      {comparisonOriginal :
        comparison = Circle.Logarithm.unitLoop_diamond_compare diamond seed firstDifferential secondDifferential
        thirdDifferential fourthDifferential kernelProgram kernelAdmitted kernels scaledPrograms kernelsOriginal
        scaledOriginal diamondObservations kernelObservations observations diamondObservationsOriginal
        kernelObservationsOriginal observationsOriginal diamondOutput kernelOutput scaledOutput kernelGeometric
        scaledGeometric diamondOriginal kernelOriginal outputOriginal kernelGeometricOriginal
        scaledGeometricOriginal}
      {scaling :
        Equivalence.NamedEquivalent scaledOutput.name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical))
        (primitiveDifference seed.output loop.1.output)).name}
      {scalingOriginal :
        scaling = integral.scaledComparison programs programsOriginal (⟨0, -1⟩ : Canonical)
        scaledPrograms (scaledOriginal.trans (congrArg (fun word : List RefinementProgram =>
        word.map (fun program => program.scale (⟨0, -1⟩ : Canonical)))
        (programsOriginal.trans (congrArg (fun actual => actual.2.programs) loopOriginal)).symm))
        observations observationsOriginal scaledOutput unscaledGeometric scaledGeometric
        outputOriginal unscaledGeometricOriginal scaledGeometricOriginal}
      {increment :
        CoherentNamed}
      {incrementOriginal :
        increment = primitiveDifference seed.output loop.1.output}
      {result :
        CoherentNamed}
      {resultOriginal :
        result = CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
        diamondOutput}
      {firstPrepared :
        Turning.Prepared (Circle.circle 1) 0 1}
      {secondPrepared :
        Turning.Prepared (Circle.circle Gaussian.Constants.imaginaryUnit) 0 1}
      {thirdPrepared :
        Turning.Prepared (Circle.circle (-1)) 0 1}
      {fourthPrepared :
        Turning.Prepared (Circle.circle (-Gaussian.Constants.imaginaryUnit)) 0 1}
      {firstReduction :
        Turning.Reduction firstPrepared Circle.kernel 1}
      {secondReduction :
        Turning.Reduction secondPrepared Circle.kernel 1}
      {thirdReduction :
        Turning.Reduction thirdPrepared Circle.kernel 1}
      {fourthReduction :
        Turning.Reduction fourthPrepared Circle.kernel 1}
      (sourceCompared : NamedEquivalent integral.output.name result.name)
      (sourceComparedOriginal : sourceCompared =
        Circle.Logarithm.unitLoop_period_ofComparisons diamond seed loop loopOriginal programs programsOriginal
          integral firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram
          kernelAdmitted kernels scaledPrograms kernelsOriginal scaledOriginal diamondObservations
          kernelObservations observations diamondObservationsOriginal kernelObservationsOriginal
          observationsOriginal diamondOutput kernelOutput scaledOutput kernelGeometric scaledGeometric
          diamondOriginal kernelOriginal outputOriginal kernelGeometricOriginal scaledGeometricOriginal
          unscaledGeometric unscaledGeometricOriginal comparison comparisonOriginal scaling scalingOriginal
          increment incrementOriginal result resultOriginal)
      (anchor : CoherentNamed)
      (actual : Endpoint.Reading integral.output anchor anchor result
        ((firstReduction.1.traversal.crossings + secondReduction.1.traversal.crossings) +
        (thirdReduction.1.traversal.crossings + fourthReduction.1.traversal.crossings)))
      (actualOriginal : actual =
        @SourceReading.unitLoop_ofComparisons diamond seed loop loopOriginal programs programsOriginal integral
          firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram kernelAdmitted
          kernels scaledPrograms kernelsOriginal scaledOriginal diamondObservations kernelObservations observations
          diamondObservationsOriginal kernelObservationsOriginal observationsOriginal diamondOutput kernelOutput
          scaledOutput kernelGeometric scaledGeometric diamondOriginal kernelOriginal outputOriginal
          kernelGeometricOriginal scaledGeometricOriginal unscaledGeometric unscaledGeometricOriginal comparison
          comparisonOriginal scaling scalingOriginal increment incrementOriginal result resultOriginal firstPrepared
          secondPrepared thirdPrepared fourthPrepared firstReduction secondReduction thirdReduction fourthReduction
          sourceCompared sourceComparedOriginal anchor) :
      SourceReading.Witness integral anchor anchor result
        ((firstReduction.1.traversal.crossings + secondReduction.1.traversal.crossings) +
        (thirdReduction.1.traversal.crossings + fourthReduction.1.traversal.crossings)) actual
  /-- Adopt the same original source programme word and saved whole output under its own retained Integral. -/
  | onIntegral
      {start finish : CoherentNamed} {path : PrimitivePath start finish} {integral : PrimitivePath.Integral path}
      {firstPotential lastPotential period : CoherentNamed} {count : Int}
      {source : Endpoint.Reading integral.output firstPotential lastPotential period count}
      (original : SourceReading.Witness integral firstPotential lastPotential period count source)
      {targetStart targetFinish : CoherentNamed} {targetPath : PrimitivePath targetStart targetFinish}
      (target : PrimitivePath.Integral targetPath) (programsOriginal : targetPath.programs = path.programs)
      (outputOriginal : target.output = integral.output)
      (targetCount : Int) (countOriginal : targetCount = count)
      (actual : Endpoint.Reading target.output firstPotential lastPotential period targetCount)
      (actualOriginal : HEq actual source) :
      SourceReading.Witness target firstPotential lastPotential period targetCount actual
  /-- Retain the genuine positive-axis local primitive, norm, Prefix and independent-scan factory. -/
  | positive
      {unit : DyadicSource 1}
      {unitHead : CoherentNamed}
      {unitView : GeometricApproximation}
      {unitOriginal : unitHead = unit.program.output}
      {unitViewOriginal : unitView = unit.program.geometric}
      {unitCompared : NamedEquivalent unitHead.name unitView.toApproximation.toNamed}
      {unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
        unit.program unitHead unitView unitOriginal unitViewOriginal}
      {reference : RefinementProgram}
      {localProgram : RefinementProgram}
      {first : Rational → Canonical}
      {second : Rational → Canonical}
      {third : Rational → Canonical}
      {referenceAdmitted : reference.Admits first}
      {unitAdmitted : unit.program.Admits second}
      {reduced : Canonical}
      {reducedOriginal : reduced = coordinate (Reduction.reducedArgument 2)}
      {bound : Gaussian.Norm.Basic.normSq reduced ≤ 1 / 9}
      {sourceCoordinate : Cell.Spatial.Coordinate 0 reduced}
      {localStages : ∀ depth, Primitive.Stage sourceCoordinate depth}
      {localProgramOriginal : localProgram = Primitive.program localStages (of_decide_eq_true rfl) bound}
      {thirdOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
          (reduced - 0) * (2 / (1 - (Geometry.Rational.Affine.line 0 (reduced - 0) time) ^ 2)) = third time}
      {referenceStages : ∀ depth, RefinementProgram.PrimitiveStage reference depth}
      {map : Rational → Rational}
      {tangent : Rational → Rational}
      {initial : Rational}
      {terminal : Rational}
      {initial_eq : map 0 = initial}
      {terminal_eq : map 1 = terminal}
      {inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1}
      {tangentBound : Rational}
      {displacementBound : Rational}
      {remainderBound : Rational}
      {tangentNonnegative : 0 ≤ tangentBound}
      {remainderNonnegative : 0 ≤ remainderBound}
      {tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound}
      {displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
          (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2}
      {remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
          (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4}
      {intervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
          second time = first (initial + (terminal - initial) * time) * (⟨terminal - initial, 0⟩ : Canonical)}
      {mappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
          third time = first (map time) * (⟨tangent time, 0⟩ : Canonical)}
      {payment : Rational}
      {paymentOriginal : payment = 8 * ((tangentBound + (terminal - initial) ^ 2) *
          reference.errorScale + unit.program.errorScale + localProgram.errorScale)}
      {localHead : CoherentNamed}
      {localGeometric : GeometricApproximation}
      {localHeadOriginal : localHead = localProgram.output}
      {localGeometricOriginal : localGeometric = localProgram.geometric}
      {localCompared : NamedEquivalent localHead.name localGeometric.toApproximation.toNamed}
      {localComparedOriginal : localCompared = Comparison.output_equivalent_geometric_ofObservations
          localProgram localHead localGeometric localHeadOriginal localGeometricOriginal}
      {localSource : GeometricApproximation}
      {localSourceOriginal : localSource = Primitive.source reduced bound}
      {primitiveMeaning : NamedEquivalent localHead.name (PeriodMatrix.geometricNamed localSource).name}
      {primitiveMeaningOriginal : primitiveMeaning = Primitive.output_equivalent_source_ofObservations
          localStages bound localProgram localProgramOriginal localSource localSourceOriginal localHead localGeometric
          localHeadOriginal localGeometricOriginal localCompared localComparedOriginal}
      {sourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed localSource).name Dyadic.Name.logTwo}
      {sourceMeaningOriginal : sourceMeaning = Local.Name.source_equivalent_ofExact
          (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl)) 2
          (fun _candidate possible => possible) reduced reducedOriginal bound localSource localSourceOriginal}
      {unitMeaning : NamedEquivalent unitHead.name localHead.name}
      {unitMeaningOriginal : Dyadic.Name.Calibration.UnitOriginal
          (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
          (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
          (reduced := reduced) (bound := bound) (sourceCoordinate := sourceCoordinate) (localStages := localStages)
          (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
          (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
          (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
          (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
          (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
          (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
          (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
          (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
          (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
          (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
          (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
          (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
          (localComparedOriginal := localComparedOriginal)
          unitMeaning}
      {localMeaning : NamedEquivalent localHead.name Dyadic.Name.logTwo}
      {localMeaningOriginal : Dyadic.Name.Calibration.LocalOriginal
          (localProgram := localProgram) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
          (sourceCoordinate := sourceCoordinate) (localStages := localStages)
          (localProgramOriginal := localProgramOriginal) (localHead := localHead) (localGeometric := localGeometric)
          (localHeadOriginal := localHeadOriginal) (localGeometricOriginal := localGeometricOriginal)
          (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
          (localSource := localSource) (localSourceOriginal := localSourceOriginal)
          (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
          (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
          localMeaning}
      {calibration : Dyadic.Name.Calibration
          (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
          (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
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
          (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
          (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
          (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
          (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
          (localComparedOriginal := localComparedOriginal) (localSource := localSource)
          (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
          (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
          (sourceMeaningOriginal := sourceMeaningOriginal)
          unitMeaning unitMeaningOriginal localMeaning localMeaningOriginal}
      {periodName : CoherentNamed}
      {periodOriginal : periodName.name = Dyadic.Name.logTwo}
      {row : NamedEquivalent unitHead.name
            (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) periodName).name}
      {rowOriginal : row = Dyadic.Name.Calibration.unitReading
            (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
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
            (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
            (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
            (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
            (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
            (localComparedOriginal := localComparedOriginal) (localSource := localSource)
            (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
            (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
            (sourceMeaningOriginal := sourceMeaningOriginal)
            (unitMeaning := unitMeaning) (unitOriginal := unitMeaningOriginal)
            (localMeaning := localMeaning) (localOriginal := localMeaningOriginal) calibration periodName
              periodOriginal}
      {value : Rational}
      {positive : 0 < value}
      {input : IntervalSource.Observed 1 value (of_decide_eq_true rfl) positive}
      {squared : IntervalSource.Observed 1 (value * value) (of_decide_eq_true rfl)
            (Arithmetic.mul_pos_direct positive positive)}
      {scaled : IntervalSource.Observed value (value * value) positive
            (Arithmetic.mul_pos_direct positive positive)}
      {outerFirst outerLast : Rational}
      {outerPositive : 0 < outerFirst}
      {outerOrdered : outerFirst < outerLast}
      {outer : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered)}
      {oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast}
      {valueInside : outerFirst ≤ value ∧ value ≤ outerLast}
      {squareInside : outerFirst ≤ value * value ∧ value * value ≤ outerLast}
      {stages : ∀ depth, RefinementProgram.RationalSource.PrimitiveStage outer depth}
      {sourceCompared : NamedEquivalent (IntervalSource.Observed.output squared).name
            (CoherentNamed.add (IntervalSource.Observed.output input) (IntervalSource.Observed.output input)).name}
      {sourceComparedOriginal : sourceCompared = IntervalSource.Observed.mul_output_equivalent_ofObservations
            value value positive positive input input squared scaled outerFirst outerLast outerPositive outerOrdered
              outer
            oneInside valueInside squareInside stages}
      {name squaredName oneName : CoherentNamed}
      {nameOriginal : name = Positive.Coherent.positiveLog (Named.exact (coordinate value))
            (PositiveReal.exact value positive)}
      {squaredNameOriginal : squaredName = Positive.Coherent.positiveLog (Named.exact (coordinate (value * value)))
            (PositiveReal.exact (value * value) (Arithmetic.mul_pos_direct positive positive))}
      {oneNameOriginal : oneName = Positive.Coherent.positiveLog (Named.exact (coordinate 1))
            (PositiveReal.exact 1 (of_decide_eq_true rfl))}
      {oneZero : NamedEquivalent oneName.name (CoherentNamed.Coherence.exact 0).name}
      {oneZeroOriginal : oneZero = Positive.Coherent.one_ofOutput (of_decide_eq_true rfl) oneName oneNameOriginal}
      {inputInterval : NamedEquivalent (IntervalSource.Observed.output input).name
            (CoherentNamed.add name (CoherentNamed.neg oneName)).name}
      {squaredInterval : NamedEquivalent (IntervalSource.Observed.output squared).name
            (CoherentNamed.add squaredName (CoherentNamed.neg oneName)).name}
      {inputIntervalOriginal : IntervalSource.Observed.IntervalOriginal calibration periodName periodOriginal row
            rowOriginal value positive input name oneName nameOriginal oneNameOriginal inputInterval}
      {squaredIntervalOriginal : IntervalSource.Observed.IntervalOriginal calibration periodName periodOriginal row
            rowOriginal (value * value) (Arithmetic.mul_pos_direct positive positive) squared squaredName oneName
            squaredNameOriginal oneNameOriginal squaredInterval}
      {normCompared : NamedEquivalent squaredName.name (CoherentNamed.add name name).name}
      {normComparedOriginal : normCompared =
            IntervalSource.Observed.positive_mul_interval_output_equivalent_ofObservations
              calibration periodName periodOriginal row rowOriginal value value positive positive input input
                squared scaled
              outerFirst outerLast outerPositive outerOrdered outer oneInside valueInside squareInside stages
              sourceCompared sourceComparedOriginal name name squaredName nameOriginal nameOriginal squaredNameOriginal
              oneName oneNameOriginal oneZero oneZeroOriginal inputInterval inputInterval squaredInterval
              inputIntervalOriginal inputIntervalOriginal squaredIntervalOriginal}
      {argument : Canonical}
      {argumentOriginal : argument = coordinate (Reduction.reducedArgument (1 * value))}
      {argumentBound : Gaussian.Norm.Basic.normSq argument ≤ 1 / 9}
      {argumentCoordinate : Spatial.Coordinate 0 argument}
      {argumentStages : ∀ depth, Local.Primitive.Stage argumentCoordinate depth}
      {sourceProgram : RefinementProgram}
      {sourceProgramOriginal : sourceProgram = Local.Primitive.program argumentStages
            (of_decide_eq_true rfl) argumentBound}
      {sourceHead : CoherentNamed}
      {sourceGeometric argumentSource : GeometricApproximation}
      {sourceHeadOriginal : sourceHead = sourceProgram.output}
      {sourceGeometricOriginal : sourceGeometric = sourceProgram.geometric}
      {argumentSourceOriginal : argumentSource = Local.Primitive.source argument argumentBound}
      {sourceComparison : NamedEquivalent sourceHead.name sourceGeometric.toApproximation.toNamed}
      {sourceComparisonOriginal : sourceComparison = Comparison.output_equivalent_geometric_ofObservations
            sourceProgram sourceHead sourceGeometric sourceHeadOriginal sourceGeometricOriginal}
      {primitiveCompared : NamedEquivalent sourceHead.name (PeriodMatrix.geometricNamed argumentSource).name}
      {primitiveComparedOriginal : primitiveCompared = Local.Primitive.output_equivalent_source_ofObservations
            argumentStages argumentBound sourceProgram sourceProgramOriginal argumentSource argumentSourceOriginal
            sourceHead sourceGeometric sourceHeadOriginal sourceGeometricOriginal sourceComparison
              sourceComparisonOriginal}
      {chart : Dyadic.Domain.DyadicChart (PositiveReal.Preparation.refinedInput (PositiveReal.exact value positive))}
      {chartOriginal : chart = Positive.Name.automaticChart (PositiveReal.exact value positive)}
      {chartExponent : chart.exponent = 0}
      {scaledInput : Named}
      {scaledInputOriginal : scaledInput = Name.DyadicScaling.scaledInput
            (PositiveReal.Preparation.refinedInput (PositiveReal.exact value positive)) chart.direction chart.exponent}
      {factorOriginal : (1 : Rational) = Data.Rat.Dyadic.Basic.factor chart.direction chart.exponent}
      {correction : CoherentNamed}
      {correctionOriginal : correction.name = Dyadic.Name.correction chart.direction chart.exponent}
      {positiveCompared : NamedEquivalent (CoherentNamed.add (PeriodMatrix.geometricNamed argumentSource)
        correction).name
            name.name}
      {positiveComparedOriginal : positiveCompared = Eq.ndrec
            (motive := fun target => NamedEquivalent
              (CoherentNamed.add (PeriodMatrix.geometricNamed argumentSource) correction).name target)
            (Positive.Coherent.source_equivalent_ofExact (Named.exact (coordinate value)) (PositiveReal.exact value
              positive)
              chart chartOriginal scaledInput scaledInputOriginal value (fun _ possible => possible) 1 factorOriginal
              argument argumentOriginal argumentBound argumentSource argumentSourceOriginal correction
                correctionOriginal)
            (congrArg CoherentNamed.name nameOriginal.symm)}
      {differential : RationalCurve.Differential (Line.imaginaryLine 0)}
      {firstBranch lastBranch : BranchAt (Line.imaginaryLine 0)}
      {word : Word.Oriented differential firstBranch [lastBranch]}
      {path : PrimitivePath (BranchAt.output firstBranch) (BranchAt.output (Word.Oriented.terminal word))}
      {pathOriginal : path = Word.Oriented.primitive word}
      {firstPoint : firstBranch.1 = 1}
      {lastPoint : (Word.Oriented.terminal word).1 = value}
      {integral : PrimitivePath.Integral path}
      {programsOriginal : path.programs = [sourceProgram]}
      {wholeOutputOriginal : integral.output = CoherentNamed.add sourceHead (CoherentNamed.Coherence.exact 0)}
      {prepared : Prepared (Line.imaginaryLine 0) 1 value}
      {scan : Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison prepared.edge (1 : Rational)}
      {canonical : Source 1}
      {period : CertifiedProgram.Program periodOperations}
      {periodOriginalProgram : period = canonical.periodProgram}
      {periodFold : CoherentNamed × GeometricApproximation}
      {periodOutput : periodFold.1 = RefinementProgram.outputSum canonical.word}
      {periodGeometric : periodFold.2 = RefinementProgram.geometricSum canonical.word}
      {phase : Purelib.Geometry.Rational.Plane.Turn.Direction 1}
      {unitPhase : phase.value = ⟨1, 0⟩}
      {initialPrefix : Endpoint.Prefix canonical phase}
      {head : CoherentNamed}
      {headOriginal : head = initialPrefix.program.output}
      {raw : CoherentNamed × GeometricApproximation}
      {rawOutput : raw.1 = RefinementProgram.outputSum
            ((Endpoint.occurrences initialPrefix.quadrant).map (Endpoint.program canonical initialPrefix.program))}
      {rawGeometric : raw.2 = RefinementProgram.geometricSum
            ((Endpoint.occurrences initialPrefix.quadrant).map (Endpoint.program canonical initialPrefix.program))}
      {fold : CoherentNamed × GeometricApproximation}
      {foldOriginal : fold = Endpoint.ofFolds initialPrefix.quadrant initialPrefix.time raw periodFold}
      {endpoint : Endpoint.Observation canonical periodFold phase}
      {endpointOriginal : endpoint = Endpoint.Observation.ofCaches
            initialPrefix head headOriginal raw rawOutput rawGeometric fold foldOriginal}
      {endpointFoldOriginal : endpoint.fold = fold}
      {quarterHeads : VectorData CoherentNamed 4}
      {quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output}
      {rawCompared : NamedEquivalent raw.1.name (PeriodMatrix.geometricNamed raw.2).name}
      {rawComparedOriginal : rawCompared = Endpoint.folds_equivalent canonical initialPrefix.quadrant
            initialPrefix.program quarterHeads head quartersOriginal headOriginal
            raw rawOutput rawGeometric}
      {periodCompared : NamedEquivalent periodFold.1.name (PeriodMatrix.geometricNamed periodFold.2).name}
      {periodComparedOriginal : periodCompared = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
            (fun entry : Fin 4 => canonical.programs entry) quarterHeads quartersOriginal [0, 1, 2, 3]
            periodFold.1 periodFold.2 periodOutput periodGeometric}
      {prefixCompared : NamedEquivalent fold.1.name (PeriodMatrix.geometricNamed fold.2).name}
      {prefixComparedOriginal : prefixCompared = Endpoint.equivalent initialPrefix.quadrant initialPrefix.time
            raw periodFold fold foldOriginal rawCompared periodCompared}
      {prefixZero : NamedEquivalent fold.1.name (CoherentNamed.Coherence.exact 0).name}
      {prefixZeroOriginal : prefixZero = Eq.ndrec
            (motive := fun saved : CoherentNamed × GeometricApproximation =>
              NamedEquivalent saved.1.name (CoherentNamed.Coherence.exact 0).name)
            (Endpoint.Observation.zero_ofComparison canonical period periodOriginalProgram periodFold
              periodGeometric phase
              unitPhase endpoint (Eq.ndrec
                (motive := fun saved : CoherentNamed × GeometricApproximation => NamedEquivalent saved.1.name
                  (PeriodMatrix.geometricNamed saved.2).name) prefixCompared endpointFoldOriginal.symm))
            endpointFoldOriginal}
      {firstPotential lastPotential complexPeriod : CoherentNamed}
      {firstPotentialOriginal : firstPotential = CoherentNamed.add
            (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) oneName)
            (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) fold.1)}
      {lastPotentialOriginal : lastPotential = CoherentNamed.add
            (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) squaredName)
            (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) fold.1)}
      {complexPeriodOriginal : complexPeriod = CoherentNamed.mul
            (CoherentNamed.Coherence.exact Constants.imaginaryUnit) periodFold.1}
      {firstZero : NamedEquivalent firstPotential.name (CoherentNamed.Coherence.exact 0).name}
      {firstZeroOriginal : firstZero = Word.Oriented.unitPotentialZero oneName fold.1 firstPotential
            firstPotentialOriginal oneZero prefixZero}
      (actual : Endpoint.Reading integral.output firstPotential lastPotential complexPeriod scan.traversal.crossings)
      (actualOriginal : HEq actual (@SourceReading.positive_interval_ofObservations unit unitHead unitView
        unitOriginal unitViewOriginal unitCompared unitComparedOriginal reference localProgram first second third
        referenceAdmitted unitAdmitted reduced reducedOriginal bound sourceCoordinate localStages
        localProgramOriginal thirdOriginal referenceStages map tangent initial terminal initial_eq terminal_eq
        inside tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative tangent_le
        displacement remainder intervalChain mappedChain payment paymentOriginal localHead localGeometric
        localHeadOriginal localGeometricOriginal localCompared localComparedOriginal localSource localSourceOriginal
        primitiveMeaning primitiveMeaningOriginal sourceMeaning sourceMeaningOriginal unitMeaning
        unitMeaningOriginal localMeaning localMeaningOriginal calibration periodName periodOriginal row rowOriginal
        value positive input squared scaled outerFirst outerLast outerPositive outerOrdered outer oneInside
        valueInside squareInside stages sourceCompared sourceComparedOriginal name squaredName oneName nameOriginal
        squaredNameOriginal oneNameOriginal oneZero oneZeroOriginal inputInterval squaredInterval
        inputIntervalOriginal squaredIntervalOriginal normCompared normComparedOriginal argument argumentOriginal
        argumentBound argumentCoordinate argumentStages sourceProgram sourceProgramOriginal sourceHead
        sourceGeometric argumentSource sourceHeadOriginal sourceGeometricOriginal argumentSourceOriginal
        sourceComparison sourceComparisonOriginal primitiveCompared primitiveComparedOriginal chart chartOriginal
        chartExponent scaledInput scaledInputOriginal factorOriginal correction correctionOriginal positiveCompared
        positiveComparedOriginal differential firstBranch lastBranch word path pathOriginal firstPoint lastPoint
        integral programsOriginal wholeOutputOriginal prepared scan canonical period periodOriginalProgram
        periodFold periodOutput periodGeometric phase unitPhase initialPrefix head headOriginal raw rawOutput
        rawGeometric fold foldOriginal endpoint endpointOriginal endpointFoldOriginal quarterHeads quartersOriginal
        rawCompared rawComparedOriginal periodCompared periodComparedOriginal prefixCompared prefixComparedOriginal
        prefixZero prefixZeroOriginal firstPotential lastPotential complexPeriod firstPotentialOriginal
        lastPotentialOriginal complexPeriodOriginal firstZero firstZeroOriginal)) :
      SourceReading.Witness integral firstPotential lastPotential complexPeriod scan.traversal.crossings actual

/-- Exact original source-factory provenance at the retained path, Integral and geometric endpoint reading. -/
def SourceReading.Original {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (integral : PrimitivePath.Integral path) (firstPotential lastPotential period : CoherentNamed) (count : Int)
    (actual : Endpoint.Reading integral.output firstPotential lastPotential period count) : Prop :=
  SourceReading.Witness integral firstPotential lastPotential period count actual

/-- A one-runtime view retains the same Integral source reading and its erased genuine factory certificate.

The original path, Integral, endpoint potentials, period and computed
scan coefficient remain indices. The subtype copies no chart, programme,
head, observation, geometric fold or comparison controller.
-/
@[expose] def SourceReading {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (integral : PrimitivePath.Integral path) (firstPotential lastPotential period : CoherentNamed) (count : Int) :=
  {actual : Endpoint.Reading integral.output firstPotential lastPotential period count //
    SourceReading.Original integral firstPotential lastPotential period count actual}

namespace SourceReading

variable {start finish : CoherentNamed} {path : PrimitivePath start finish}
  {integral : PrimitivePath.Integral path} {firstPotential lastPotential period : CoherentNamed} {count : Int}

/-- Certify the actual empty-word Integral against its independently retained zero-span scan.

The caller supplies the same original preparation, differential and scan.
The retained potential is used at both ends; the actual crossing count
is derived from the scan rather than selected by the caller.
-/
def ofEmptyWord {curve : RationalCurve} {differential : Differential curve}
    (source : BranchAt curve) (included : curve.point source.1 ≠ 0)
    (integral : PrimitivePath.Integral (Word.primitive (.nil source included : Word differential source [])))
    (potential period : CoherentNamed) {start stop : Rational} (prepared : Prepared curve start stop)
    (scan : Turn.Path.Winding.Comparison prepared.edge (1 : Rational))
    (source_eq : source.1 = start) (terminal_eq : source.1 = stop)
    (differential_eq : prepared.differential = differential) :
    SourceReading integral potential potential period scan.traversal.crossings :=
  ⟨emptyWordComparison source included integral potential period prepared scan source_eq terminal_eq,
    Witness.emptyWord source included integral potential period prepared scan source_eq terminal_eq differential_eq⟩

/-- Adopt the same completed source comparison with its genuine original factory equation. -/
def ofCaches (actual : Endpoint.Reading integral.output firstPotential lastPotential period count)
    (original : SourceReading.Original integral firstPotential lastPotential period count actual) :
    SourceReading integral firstPotential lastPotential period count := ⟨actual, original⟩

/-- Read the same supplied source controller without replaying its factory or extracting erased witnesses. -/
def comparison (actual : SourceReading integral firstPotential lastPotential period count) :
    Endpoint.Reading integral.output firstPotential lastPotential period count := actual.val

/-- The empty-word source view retains its actual constructed comparison. -/
theorem ofEmptyWord_comparison {curve : RationalCurve} {differential : Differential curve}
    (source : BranchAt curve) (included : curve.point source.1 ≠ 0)
    (integral : PrimitivePath.Integral (Word.primitive (.nil source included : Word differential source [])))
    (potential period : CoherentNamed) {start stop : Rational} (prepared : Prepared curve start stop)
    (scan : Turn.Path.Winding.Comparison prepared.edge (1 : Rational))
    (source_eq : source.1 = start) (terminal_eq : source.1 = stop)
    (differential_eq : prepared.differential = differential) :
    (ofEmptyWord source included integral potential period prepared scan source_eq terminal_eq
      differential_eq).comparison =
      emptyWordComparison source included integral potential period prepared scan source_eq terminal_eq := (rfl)

/-- Adoption preserves the complete original source comparison. -/
theorem ofCaches_comparison (actual : Endpoint.Reading integral.output firstPotential lastPotential period count)
    (original : SourceReading.Original integral firstPotential lastPotential period count actual) :
    (ofCaches actual original).comparison = actual := by
  rfl

/-- The retained source comparison has the same genuine original path and factory witnesses. -/
theorem original (actual : SourceReading integral firstPotential lastPotential period count) :
    SourceReading.Original integral firstPotential lastPotential period count actual.comparison := actual.property

/-- Changing only proven output and integer indices preserves the complete supplied source controller. -/
theorem transport_heq (head first last period : CoherentNamed) (count : Int)
    (actual : Endpoint.Reading head first last period count)
    {otherHead : CoherentNamed} (outputOriginal : head = otherHead)
    {otherCount : Int} (countOriginal : count = otherCount) :
    HEq (Eq.ndrec (motive := fun value : CoherentNamed => Endpoint.Reading value first last period otherCount)
      (Eq.ndrec (motive := fun value : Int => Endpoint.Reading head first last period value) actual countOriginal)
      outputOriginal) actual := by
  cases outputOriginal
  cases countOriginal
  rfl

/-- Adopt the same source programme word and complete output in another retained original Integral.

Both Integral owners remain in the certificate. Their actual programme
order and saved whole-output identity justify the source transport; the
target's original FTC independently retains its chart endpoints. Only
propositional indices change, and the supplied completed controller is
returned literally without rebuilding either source or whole observation.
-/
def onIntegral (source : SourceReading integral firstPotential lastPotential period count)
    {targetStart targetFinish : CoherentNamed} {targetPath : PrimitivePath targetStart targetFinish}
    (target : PrimitivePath.Integral targetPath) (programsOriginal : targetPath.programs = path.programs)
    (outputOriginal : target.output = integral.output)
    (targetCount : Int) (countOriginal : targetCount = count)
    (actual : Endpoint.Reading target.output firstPotential lastPotential period targetCount)
    (actualOriginal : HEq actual source.comparison) :
    SourceReading target firstPotential lastPotential period targetCount :=
  ⟨actual, SourceReading.Witness.onIntegral source.property target programsOriginal outputOriginal
    targetCount countOriginal actual actualOriginal⟩

/-- Same-programme Integral adoption preserves the complete supplied source comparison. -/
theorem onIntegral_comparison (source : SourceReading integral firstPotential lastPotential period count)
    {targetStart targetFinish : CoherentNamed} {targetPath : PrimitivePath targetStart targetFinish}
    (target : PrimitivePath.Integral targetPath) (programsOriginal : targetPath.programs = path.programs)
    (outputOriginal : target.output = integral.output)
    (targetCount : Int) (countOriginal : targetCount = count)
    (actual : Endpoint.Reading target.output firstPotential lastPotential period targetCount)
    (actualOriginal : HEq actual source.comparison) :
    (onIntegral source target programsOriginal outputOriginal targetCount countOriginal
      actual actualOriginal).comparison = actual := by
  rfl

end SourceReading

section PositiveFactory

open Purelib.Geometry.Rational.Plane.Turn

variable {unit : DyadicSource 1} {unitHead : CoherentNamed} {unitView : GeometricApproximation}
variable {unitOriginal : unitHead = unit.program.output} {unitViewOriginal : unitView = unit.program.geometric}
variable {unitCompared : NamedEquivalent unitHead.name unitView.toApproximation.toNamed}
variable {unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
  unit.program unitHead unitView unitOriginal unitViewOriginal} {count : Nat}

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rat.Logarithm
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)

variable {reference : RefinementProgram}
variable {localProgram : RefinementProgram}
variable {first : Rational → Canonical}
variable {second : Rational → Canonical}
variable {third : Rational → Canonical}
variable {referenceAdmitted : reference.Admits first}
variable {unitAdmitted : unit.program.Admits second}
variable {reduced : Canonical}
variable {reducedOriginal : reduced = coordinate (Reduction.reducedArgument 2)}
variable {bound : Gaussian.Norm.Basic.normSq reduced ≤ 1 / 9}
variable {sourceCoordinate : Cell.Spatial.Coordinate 0 reduced}
variable {localStages : ∀ depth, Primitive.Stage sourceCoordinate depth}
variable {localProgramOriginal : localProgram = Primitive.program localStages (of_decide_eq_true rfl) bound}
variable {thirdOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
    (reduced - 0) * (2 / (1 - (Geometry.Rational.Affine.line 0 (reduced - 0) time) ^ 2)) = third time}
variable {referenceStages : ∀ depth, RefinementProgram.PrimitiveStage reference depth}
variable {map : Rational → Rational}
variable {tangent : Rational → Rational}
variable {initial : Rational}
variable {terminal : Rational}
variable {initial_eq : map 0 = initial}
variable {terminal_eq : map 1 = terminal}
variable {inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1}
variable {tangentBound : Rational}
variable {displacementBound : Rational}
variable {remainderBound : Rational}
variable {tangentNonnegative : 0 ≤ tangentBound}
variable {remainderNonnegative : 0 ≤ remainderBound}
variable {tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound}
variable {displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2}
variable {remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4}
variable {intervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
    second time = first (initial + (terminal - initial) * time) * (⟨terminal - initial, 0⟩ : Canonical)}
variable {mappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
    third time = first (map time) * (⟨tangent time, 0⟩ : Canonical)}
variable {payment : Rational}
variable {paymentOriginal : payment = 8 * ((tangentBound + (terminal - initial) ^ 2) *
    reference.errorScale + unit.program.errorScale + localProgram.errorScale)}
variable {localHead : CoherentNamed}
variable {localGeometric : GeometricApproximation}
variable {localHeadOriginal : localHead = localProgram.output}
variable {localGeometricOriginal : localGeometric = localProgram.geometric}
variable {localCompared : NamedEquivalent localHead.name localGeometric.toApproximation.toNamed}
variable {localComparedOriginal : localCompared = Comparison.output_equivalent_geometric_ofObservations
    localProgram localHead localGeometric localHeadOriginal localGeometricOriginal}
variable {localSource : GeometricApproximation}
variable {localSourceOriginal : localSource = Primitive.source reduced bound}
variable {primitiveMeaning : NamedEquivalent localHead.name (PeriodMatrix.geometricNamed localSource).name}
variable {primitiveMeaningOriginal : primitiveMeaning = Primitive.output_equivalent_source_ofObservations
    localStages bound localProgram localProgramOriginal localSource localSourceOriginal localHead localGeometric
    localHeadOriginal localGeometricOriginal localCompared localComparedOriginal}
variable {sourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed localSource).name Dyadic.Name.logTwo}
variable {sourceMeaningOriginal : sourceMeaning = Local.Name.source_equivalent_ofExact
    (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl)) 2
    (fun _candidate possible => possible) reduced reducedOriginal bound localSource localSourceOriginal}
variable {unitMeaning : NamedEquivalent unitHead.name localHead.name}
variable {unitMeaningOriginal : Dyadic.Name.Calibration.UnitOriginal
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (bound := bound) (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal)
    unitMeaning}
variable {localMeaning : NamedEquivalent localHead.name Dyadic.Name.logTwo}
variable {localMeaningOriginal : Dyadic.Name.Calibration.LocalOriginal
    (localProgram := localProgram) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (localHead := localHead) (localGeometric := localGeometric)
    (localHeadOriginal := localHeadOriginal) (localGeometricOriginal := localGeometricOriginal)
    (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
    (localSource := localSource) (localSourceOriginal := localSourceOriginal)
    (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
    (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
    localMeaning}

open Purelib.Approximation.Gaussian.Coherent.Additive (equivalent_neg_of_add_zero coherentNeg_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

variable (calibration : Dyadic.Name.Calibration
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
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
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitMeaningOriginal localMeaning localMeaningOriginal)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = Dyadic.Name.logTwo)
    (row : NamedEquivalent unitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) periodName).name)
    (rowOriginal : row = Dyadic.Name.Calibration.unitReading
      (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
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
      (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
      (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
      (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
      (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localOriginal := localMeaningOriginal) calibration periodName periodOriginal)

/-- The genuine positive primitive/norm/Prefix factory certifies the same original source Reading.

All original source and chart owners, paid controllers and independent
scan remain indices. The supplied completed Reading is adopted through
its exact original factory value, with no assumed count or desired meaning.
-/
theorem SourceReading.Original.ofPositiveInterval
    (value : Rational) (positive : 0 < value)
    (input : IntervalSource.Observed 1 value (of_decide_eq_true rfl) positive)
    (squared : IntervalSource.Observed 1 (value * value) (of_decide_eq_true rfl)
      (Arithmetic.mul_pos_direct positive positive))
    (scaled : IntervalSource.Observed value (value * value) positive
      (Arithmetic.mul_pos_direct positive positive))
    (outerFirst outerLast : Rational) (outerPositive : 0 < outerFirst) (outerOrdered : outerFirst < outerLast)
    (outer : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered))
    (oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast)
    (valueInside : outerFirst ≤ value ∧ value ≤ outerLast)
    (squareInside : outerFirst ≤ value * value ∧ value * value ≤ outerLast)
    (stages : ∀ depth, RefinementProgram.RationalSource.PrimitiveStage outer depth)
    (sourceCompared : NamedEquivalent (IntervalSource.Observed.output squared).name
      (CoherentNamed.add (IntervalSource.Observed.output input) (IntervalSource.Observed.output input)).name)
    (sourceComparedOriginal : sourceCompared = IntervalSource.Observed.mul_output_equivalent_ofObservations
      value value positive positive input input squared scaled outerFirst outerLast outerPositive outerOrdered outer
      oneInside valueInside squareInside stages)
    (name squaredName oneName : CoherentNamed)
    (nameOriginal : name = Positive.Coherent.positiveLog (Named.exact (coordinate value))
      (PositiveReal.exact value positive))
    (squaredNameOriginal : squaredName = Positive.Coherent.positiveLog (Named.exact (coordinate (value * value)))
      (PositiveReal.exact (value * value) (Arithmetic.mul_pos_direct positive positive)))
    (oneNameOriginal : oneName = Positive.Coherent.positiveLog (Named.exact (coordinate 1))
      (PositiveReal.exact 1 (of_decide_eq_true rfl)))
    (oneZero : NamedEquivalent oneName.name (CoherentNamed.Coherence.exact 0).name)
    (oneZeroOriginal : oneZero = Positive.Coherent.one_ofOutput (of_decide_eq_true rfl) oneName oneNameOriginal)
    (inputInterval : NamedEquivalent (IntervalSource.Observed.output input).name
      (CoherentNamed.add name (CoherentNamed.neg oneName)).name)
    (squaredInterval : NamedEquivalent (IntervalSource.Observed.output squared).name
      (CoherentNamed.add squaredName (CoherentNamed.neg oneName)).name)
    (inputIntervalOriginal : IntervalSource.Observed.IntervalOriginal calibration periodName periodOriginal row
      rowOriginal value positive input name oneName nameOriginal oneNameOriginal inputInterval)
    (squaredIntervalOriginal : IntervalSource.Observed.IntervalOriginal calibration periodName periodOriginal row
      rowOriginal (value * value) (Arithmetic.mul_pos_direct positive positive) squared squaredName oneName
      squaredNameOriginal oneNameOriginal squaredInterval)
    (normCompared : NamedEquivalent squaredName.name (CoherentNamed.add name name).name)
    (normComparedOriginal : normCompared =
      IntervalSource.Observed.positive_mul_interval_output_equivalent_ofObservations
        calibration periodName periodOriginal row rowOriginal value value positive positive input input squared scaled
        outerFirst outerLast outerPositive outerOrdered outer oneInside valueInside squareInside stages
        sourceCompared sourceComparedOriginal name name squaredName nameOriginal nameOriginal squaredNameOriginal
        oneName oneNameOriginal oneZero oneZeroOriginal inputInterval inputInterval squaredInterval
        inputIntervalOriginal inputIntervalOriginal squaredIntervalOriginal)
    (argument : Canonical) (argumentOriginal : argument = coordinate (Reduction.reducedArgument (1 * value)))
    (argumentBound : Gaussian.Norm.Basic.normSq argument ≤ 1 / 9)
    (argumentCoordinate : Spatial.Coordinate 0 argument)
    (argumentStages : ∀ depth, Local.Primitive.Stage argumentCoordinate depth)
    (sourceProgram : RefinementProgram)
    (sourceProgramOriginal : sourceProgram = Local.Primitive.program argumentStages
      (of_decide_eq_true rfl) argumentBound)
    (sourceHead : CoherentNamed) (sourceGeometric argumentSource : GeometricApproximation)
    (sourceHeadOriginal : sourceHead = sourceProgram.output)
    (sourceGeometricOriginal : sourceGeometric = sourceProgram.geometric)
    (argumentSourceOriginal : argumentSource = Local.Primitive.source argument argumentBound)
    (sourceComparison : NamedEquivalent sourceHead.name sourceGeometric.toApproximation.toNamed)
    (sourceComparisonOriginal : sourceComparison = Comparison.output_equivalent_geometric_ofObservations
      sourceProgram sourceHead sourceGeometric sourceHeadOriginal sourceGeometricOriginal)
    (primitiveCompared : NamedEquivalent sourceHead.name (PeriodMatrix.geometricNamed argumentSource).name)
    (primitiveComparedOriginal : primitiveCompared = Local.Primitive.output_equivalent_source_ofObservations
      argumentStages argumentBound sourceProgram sourceProgramOriginal argumentSource argumentSourceOriginal
      sourceHead sourceGeometric sourceHeadOriginal sourceGeometricOriginal sourceComparison sourceComparisonOriginal)
    (chart : Dyadic.Domain.DyadicChart (PositiveReal.Preparation.refinedInput (PositiveReal.exact value positive)))
    (chartOriginal : chart = Positive.Name.automaticChart (PositiveReal.exact value positive))
    (chartExponent : chart.exponent = 0)
    (scaledInput : Named)
    (scaledInputOriginal : scaledInput = Name.DyadicScaling.scaledInput
      (PositiveReal.Preparation.refinedInput (PositiveReal.exact value positive)) chart.direction chart.exponent)
    (factorOriginal : (1 : Rational) = Data.Rat.Dyadic.Basic.factor chart.direction chart.exponent)
    (correction : CoherentNamed)
    (correctionOriginal : correction.name = Dyadic.Name.correction chart.direction chart.exponent)
    (positiveCompared : NamedEquivalent (CoherentNamed.add (PeriodMatrix.geometricNamed argumentSource) correction).name
      name.name)
    (positiveComparedOriginal : positiveCompared = Eq.ndrec
      (motive := fun target => NamedEquivalent
        (CoherentNamed.add (PeriodMatrix.geometricNamed argumentSource) correction).name target)
      (Positive.Coherent.source_equivalent_ofExact (Named.exact (coordinate value)) (PositiveReal.exact value positive)
        chart chartOriginal scaledInput scaledInputOriginal value (fun _ possible => possible) 1 factorOriginal
        argument argumentOriginal argumentBound argumentSource argumentSourceOriginal correction correctionOriginal)
      (congrArg CoherentNamed.name nameOriginal.symm))
    (differential : RationalCurve.Differential (Line.imaginaryLine 0))
    (firstBranch lastBranch : BranchAt (Line.imaginaryLine 0))
    (word : Word.Oriented differential firstBranch [lastBranch])
    (path : PrimitivePath (BranchAt.output firstBranch) (BranchAt.output (Word.Oriented.terminal word)))
    (pathOriginal : path = Word.Oriented.primitive word)
    (firstPoint : firstBranch.1 = 1) (lastPoint : (Word.Oriented.terminal word).1 = value)
    (integral : PrimitivePath.Integral path)
    (programsOriginal : path.programs = [sourceProgram])
    (wholeOutputOriginal : integral.output = CoherentNamed.add sourceHead (CoherentNamed.Coherence.exact 0))
    (prepared : Prepared (Line.imaginaryLine 0) 1 value)
    (scan : Path.Winding.Comparison prepared.edge (1 : Rational))
    (canonical : Source 1) (period : CertifiedProgram.Program periodOperations)
    (periodOriginalProgram : period = canonical.periodProgram)
    (periodFold : CoherentNamed × GeometricApproximation)
    (periodOutput : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (phase : Direction 1) (unitPhase : phase.value = ⟨1, 0⟩)
    (initialPrefix : Endpoint.Prefix canonical phase) (head : CoherentNamed)
    (headOriginal : head = initialPrefix.program.output)
    (raw : CoherentNamed × GeometricApproximation)
    (rawOutput : raw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences initialPrefix.quadrant).map (Endpoint.program canonical initialPrefix.program)))
    (rawGeometric : raw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences initialPrefix.quadrant).map (Endpoint.program canonical initialPrefix.program)))
    (fold : CoherentNamed × GeometricApproximation)
    (foldOriginal : fold = Endpoint.ofFolds initialPrefix.quadrant initialPrefix.time raw periodFold)
    (endpoint : Endpoint.Observation canonical periodFold phase)
    (endpointOriginal : endpoint = Endpoint.Observation.ofCaches
      initialPrefix head headOriginal raw rawOutput rawGeometric fold foldOriginal)
    (endpointFoldOriginal : endpoint.fold = fold)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (rawCompared : NamedEquivalent raw.1.name (PeriodMatrix.geometricNamed raw.2).name)
    (rawComparedOriginal : rawCompared = Endpoint.folds_equivalent canonical initialPrefix.quadrant
      initialPrefix.program quarterHeads head quartersOriginal headOriginal
      raw rawOutput rawGeometric)
    (periodCompared : NamedEquivalent periodFold.1.name (PeriodMatrix.geometricNamed periodFold.2).name)
    (periodComparedOriginal : periodCompared = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
      (fun entry : Fin 4 => canonical.programs entry) quarterHeads quartersOriginal [0, 1, 2, 3]
      periodFold.1 periodFold.2 periodOutput periodGeometric)
    (prefixCompared : NamedEquivalent fold.1.name (PeriodMatrix.geometricNamed fold.2).name)
    (prefixComparedOriginal : prefixCompared = Endpoint.equivalent initialPrefix.quadrant initialPrefix.time
      raw periodFold fold foldOriginal rawCompared periodCompared)
    (prefixZero : NamedEquivalent fold.1.name (CoherentNamed.Coherence.exact 0).name)
    (prefixZeroOriginal : prefixZero = Eq.ndrec
      (motive := fun saved : CoherentNamed × GeometricApproximation =>
        NamedEquivalent saved.1.name (CoherentNamed.Coherence.exact 0).name)
      (Endpoint.Observation.zero_ofComparison canonical period periodOriginalProgram periodFold periodGeometric phase
        unitPhase endpoint (Eq.ndrec
          (motive := fun saved : CoherentNamed × GeometricApproximation => NamedEquivalent saved.1.name
            (PeriodMatrix.geometricNamed saved.2).name) prefixCompared endpointFoldOriginal.symm))
      endpointFoldOriginal)
    (firstPotential lastPotential complexPeriod : CoherentNamed)
    (firstPotentialOriginal : firstPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) oneName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) fold.1))
    (lastPotentialOriginal : lastPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) squaredName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) fold.1))
    (complexPeriodOriginal : complexPeriod = CoherentNamed.mul
      (CoherentNamed.Coherence.exact Constants.imaginaryUnit) periodFold.1)
    (firstZero : NamedEquivalent firstPotential.name (CoherentNamed.Coherence.exact 0).name)
    (firstZeroOriginal : firstZero = Word.Oriented.unitPotentialZero oneName fold.1 firstPotential
      firstPotentialOriginal oneZero prefixZero)
    (actual : Endpoint.Reading integral.output firstPotential lastPotential complexPeriod scan.traversal.crossings)
    (actualOriginal : HEq actual (@SourceReading.positive_interval_ofObservations unit unitHead unitView
      unitOriginal unitViewOriginal unitCompared unitComparedOriginal reference localProgram first second third
      referenceAdmitted unitAdmitted reduced reducedOriginal bound sourceCoordinate localStages localProgramOriginal
      thirdOriginal referenceStages map tangent initial terminal initial_eq terminal_eq inside tangentBound
      displacementBound remainderBound tangentNonnegative remainderNonnegative tangent_le displacement remainder
      intervalChain mappedChain payment paymentOriginal localHead localGeometric localHeadOriginal
      localGeometricOriginal localCompared localComparedOriginal localSource localSourceOriginal primitiveMeaning
      primitiveMeaningOriginal sourceMeaning sourceMeaningOriginal unitMeaning unitMeaningOriginal localMeaning
      localMeaningOriginal calibration periodName periodOriginal row rowOriginal value positive input squared scaled
      outerFirst outerLast outerPositive outerOrdered outer oneInside valueInside squareInside stages sourceCompared
      sourceComparedOriginal name squaredName oneName nameOriginal squaredNameOriginal oneNameOriginal oneZero
      oneZeroOriginal inputInterval squaredInterval inputIntervalOriginal squaredIntervalOriginal normCompared
      normComparedOriginal argument argumentOriginal argumentBound argumentCoordinate argumentStages sourceProgram
      sourceProgramOriginal sourceHead sourceGeometric argumentSource sourceHeadOriginal sourceGeometricOriginal
      argumentSourceOriginal sourceComparison sourceComparisonOriginal primitiveCompared primitiveComparedOriginal
      chart chartOriginal chartExponent scaledInput scaledInputOriginal factorOriginal correction correctionOriginal
      positiveCompared positiveComparedOriginal differential firstBranch lastBranch word path pathOriginal
      firstPoint lastPoint integral programsOriginal wholeOutputOriginal prepared scan canonical period
      periodOriginalProgram periodFold periodOutput periodGeometric phase unitPhase initialPrefix head headOriginal
      raw rawOutput rawGeometric fold foldOriginal endpoint endpointOriginal endpointFoldOriginal quarterHeads
      quartersOriginal rawCompared rawComparedOriginal periodCompared periodComparedOriginal prefixCompared
      prefixComparedOriginal prefixZero prefixZeroOriginal firstPotential lastPotential complexPeriod
      firstPotentialOriginal lastPotentialOriginal complexPeriodOriginal firstZero firstZeroOriginal)) :
    SourceReading.Original integral firstPotential lastPotential complexPeriod scan.traversal.crossings actual :=
  @SourceReading.Witness.positive unit unitHead unitView unitOriginal unitViewOriginal unitCompared
    unitComparedOriginal reference localProgram first second third referenceAdmitted unitAdmitted reduced
    reducedOriginal bound sourceCoordinate localStages localProgramOriginal thirdOriginal referenceStages map
    tangent initial terminal initial_eq terminal_eq inside tangentBound displacementBound remainderBound
    tangentNonnegative remainderNonnegative tangent_le displacement remainder intervalChain mappedChain payment
    paymentOriginal localHead localGeometric localHeadOriginal localGeometricOriginal localCompared
    localComparedOriginal localSource localSourceOriginal primitiveMeaning primitiveMeaningOriginal sourceMeaning
    sourceMeaningOriginal unitMeaning unitMeaningOriginal localMeaning localMeaningOriginal calibration periodName
    periodOriginal row rowOriginal value positive input squared scaled outerFirst outerLast outerPositive
    outerOrdered outer oneInside valueInside squareInside stages sourceCompared sourceComparedOriginal name
    squaredName oneName nameOriginal squaredNameOriginal oneNameOriginal oneZero oneZeroOriginal inputInterval
    squaredInterval inputIntervalOriginal squaredIntervalOriginal normCompared normComparedOriginal argument
    argumentOriginal argumentBound argumentCoordinate argumentStages sourceProgram sourceProgramOriginal sourceHead
    sourceGeometric argumentSource sourceHeadOriginal sourceGeometricOriginal argumentSourceOriginal
    sourceComparison sourceComparisonOriginal primitiveCompared primitiveComparedOriginal chart chartOriginal
    chartExponent scaledInput scaledInputOriginal factorOriginal correction correctionOriginal positiveCompared
    positiveComparedOriginal differential firstBranch lastBranch word path pathOriginal firstPoint lastPoint
    integral programsOriginal wholeOutputOriginal prepared scan canonical period periodOriginalProgram periodFold
    periodOutput periodGeometric phase unitPhase initialPrefix head headOriginal raw rawOutput rawGeometric fold
    foldOriginal endpoint endpointOriginal endpointFoldOriginal quarterHeads quartersOriginal rawCompared
    rawComparedOriginal periodCompared periodComparedOriginal prefixCompared prefixComparedOriginal prefixZero
    prefixZeroOriginal firstPotential lastPotential complexPeriod firstPotentialOriginal lastPotentialOriginal
    complexPeriodOriginal firstZero firstZeroOriginal actual actualOriginal

end PositiveFactory

section WordSource

/-- Certify the actual stationary word reading with its original scan and observation caches.

The physical preparation retains the word's differential; the factory derives
the endpoint comparison and traversal count from the supplied stationary word.
-/
theorem SourceReading.Original.ofStationary {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets)
    (same : ∀ index, (word.sourceIndex index).1 = (word.targetIndex index).1)
    {start stop : Rational} (prepared : Prepared curve start stop)
    (scan : Turn.Path.Winding.Comparison prepared.edge 1)
    (source_eq : source.1 = start) (terminal_eq : (terminal word).1 = stop)
    (differential_eq : prepared.differential = differential)
    (canonical : Source 1) (period : Program Source.periodOperations)
    (periodOriginal : period = canonical.periodProgram)
    (periodFold : CoherentNamed × Geometric.GeometricApproximation)
    (periodGeometricOriginal : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (first : Source.Endpoint.Observation canonical periodFold scan.traversal.initial.direction)
    (last : Source.Endpoint.Observation canonical periodFold scan.traversal.terminal.direction)
    (firstCompared : NamedEquivalent first.fold.1.name (PeriodMatrix.geometricNamed first.fold.2).name)
    (lastCompared : NamedEquivalent last.fold.1.name (PeriodMatrix.geometricNamed last.fold.2).name)
    (firstPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point source.1))
    (lastPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point (terminal word).1))
    (firstPotential lastPotential : CoherentNamed)
    (firstOriginal : firstPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
        (Positive.Coherent.positiveLog (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point source.1))))
          (PositiveReal.exact _ firstPositive)))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) first.fold.1))
    (lastOriginal : lastPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
        (Positive.Coherent.positiveLog
          (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point (terminal word).1))))
          (PositiveReal.exact _ lastPositive)))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) last.fold.1))
    (integral : PrimitivePath.Integral word.primitive)
    (geometric : Fin targets.length → Geometric.GeometricApproximation)
    (geometricOriginal : ∀ index, geometric index = (Cell.Oriented.primitive (word.step index)).program.geometric)
    (periodOutputOriginal : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (complexPeriod : CoherentNamed)
    (periodNameOriginal : complexPeriod = CoherentNamed.mul
      (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) periodFold.1) :
    SourceReading.Original integral firstPotential lastPotential complexPeriod scan.traversal.crossings
      (Word.Oriented.stationary_reading word same prepared scan source_eq terminal_eq canonical period
          periodOriginal periodFold periodGeometricOriginal first last firstCompared lastCompared firstPositive
          lastPositive firstPotential lastPotential firstOriginal lastOriginal integral geometric geometricOriginal
          periodOutputOriginal complexPeriod periodNameOriginal) :=
  SourceReading.Witness.stationary word same prepared scan source_eq terminal_eq differential_eq canonical period
    periodOriginal periodFold periodGeometricOriginal first last firstCompared lastCompared firstPositive lastPositive
    firstPotential lastPotential firstOriginal lastOriginal integral geometric geometricOriginal periodOutputOriginal
    complexPeriod periodNameOriginal

/-- Certify the supplied complete word-source comparison by its exact original geometry factory equation.

The original independently scanned cover, chord/radial banks, actual
norm-radius source and all saved component controllers are witnesses.
Only a proof is constructed; the supplied Integral and comparison are
neither rebuilt nor replaced.
-/
theorem SourceReading.Original.ofWord
  {unit :
    DyadicSource 1}
  {unitUnitHead :
    CoherentNamed}
  {unitUnitView :
    GeometricApproximation}
  {unitUnitOriginal :
    unitUnitHead = unit.program.output}
  {unitUnitViewOriginal :
    unitUnitView =
    unit.program.geometric}
  {unitUnitCompared :
    NamedEquivalent unitUnitHead.name unitUnitView.toApproximation.toNamed}
  {unitUnitComparedOriginal :
    unitUnitCompared = Comparison.output_equivalent_geometric_ofObservations
    unit.program unitUnitHead unitUnitView unitUnitOriginal unitUnitViewOriginal}
  {unitReference :
    RefinementProgram}
  {unitLocalProgram :
    RefinementProgram}
  {unitFirst :
    Rational → Canonical}
  {unitSecond :
    Rational → Canonical}
  {unitThird :
    Rational → Canonical}
  {unitReferenceAdmitted :
    unitReference.Admits unitFirst}
  {unitUnitAdmitted :
    unit.program.Admits unitSecond}
  {unitReduced :
    Canonical}
  {unitReducedOriginal :
    unitReduced = coordinate (Reduction.reducedArgument 2)}
  {unitBound :
    Gaussian.Norm.Basic.normSq unitReduced ≤ 1 / 9}
  {unitSourceCoordinate :
    Spatial.Coordinate 0 unitReduced}
  {unitLocalStages :
    ∀ depth, Local.Primitive.Stage
    unitSourceCoordinate depth}
  {unitLocalProgramOriginal :
    unitLocalProgram =
    Local.Primitive.program unitLocalStages (of_decide_eq_true
    rfl) unitBound}
  {unitThirdOriginal :
    ∀ time, 0 ≤ time → time ≤ 1 →
    (unitReduced - 0) * (2 / (1 - (Geometry.Rational.Affine.line 0 (unitReduced - 0) time) ^ 2)) = unitThird
    time}
  {unitReferenceStages :
    ∀ depth, RefinementProgram.PrimitiveStage unitReference depth}
  {unitMap :
    Rational → Rational}
  {unitTangent :
    Rational → Rational}
  {unitInitial :
    Rational}
  {unitTerminal :
    Rational}
  {unitInitial_eq :
    unitMap 0 = unitInitial}
  {unitTerminal_eq :
    unitMap 1 = unitTerminal}
  {unitInside :
    ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ unitMap time ∧ unitMap time ≤ 1}
  {unitTangentBound :
    Rational}
  {unitDisplacementBound :
    Rational}
  {unitRemainderBound :
    Rational}
  {unitTangentNonnegative :
    0 ≤ unitTangentBound}
  {unitRemainderNonnegative :
    0 ≤ unitRemainderBound}
  {unitTangent_le :
    ∀ time, 0 ≤ time → time ≤ 1 → unitTangent time ^ 2 ≤ unitTangentBound}
  {unitDisplacement :
    ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (unitMap x - unitMap y) ^ 2 ≤ unitDisplacementBound * (x - y) ^ 2}
  {unitRemainder :
    ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (unitMap x - unitMap y - unitTangent y * (x - y)) ^ 2 ≤ unitRemainderBound * (x - y) ^ 4}
  {unitIntervalChain :
    ∀ time, 0 ≤ time → time ≤ 1 →
    unitSecond time = unitFirst (unitInitial + (unitTerminal - unitInitial) * time) * (⟨unitTerminal -
    unitInitial, 0⟩ : Canonical)}
  {unitMappedChain :
    ∀ time, 0 ≤ time → time ≤ 1 →
    unitThird time = unitFirst (unitMap time) * (⟨unitTangent time, 0⟩ : Canonical)}
  {unitPayment :
    Rational}
  {unitPaymentOriginal :
    unitPayment = 8 * ((unitTangentBound + (unitTerminal - unitInitial) ^ 2) *
    unitReference.errorScale + unit.program.errorScale + unitLocalProgram.errorScale)}
  {unitLocalHead :
    CoherentNamed}
  {unitLocalGeometric :
    GeometricApproximation}
  {unitLocalHeadOriginal :
    unitLocalHead = unitLocalProgram.output}
  {unitLocalGeometricOriginal :
    unitLocalGeometric = unitLocalProgram.geometric}
  {unitLocalCompared :
    NamedEquivalent unitLocalHead.name unitLocalGeometric.toApproximation.toNamed}
  {unitLocalComparedOriginal :
    unitLocalCompared = Comparison.output_equivalent_geometric_ofObservations
    unitLocalProgram unitLocalHead unitLocalGeometric unitLocalHeadOriginal unitLocalGeometricOriginal}
  {unitLocalSource :
    GeometricApproximation}
  {unitLocalSourceOriginal :
    unitLocalSource =
    Local.Primitive.source unitReduced unitBound}
  {unitPrimitiveMeaning :
    NamedEquivalent unitLocalHead.name (PeriodMatrix.geometricNamed
    unitLocalSource).name}
  {unitPrimitiveMeaningOriginal :
    unitPrimitiveMeaning =
    Local.Primitive.output_equivalent_source_ofObservations
    unitLocalStages unitBound unitLocalProgram unitLocalProgramOriginal unitLocalSource unitLocalSourceOriginal
    unitLocalHead unitLocalGeometric
    unitLocalHeadOriginal unitLocalGeometricOriginal unitLocalCompared unitLocalComparedOriginal}
  {unitSourceMeaning :
    NamedEquivalent (PeriodMatrix.geometricNamed unitLocalSource).name Dyadic.Name.logTwo}
  {unitSourceMeaningOriginal :
    unitSourceMeaning = Local.Name.source_equivalent_ofExact
    (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl)) 2
    (fun _candidate possible => possible) unitReduced unitReducedOriginal unitBound unitLocalSource
    unitLocalSourceOriginal}
  {unitUnitMeaning :
    NamedEquivalent unitUnitHead.name unitLocalHead.name}
  {unitUnitMeaningOriginal :
    Dyadic.Name.Calibration.UnitOriginal
    (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first := unitFirst)
    (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted) (unitAdmitted :=
    unitUnitAdmitted)
    (reduced := unitReduced) (bound := unitBound) (sourceCoordinate := unitSourceCoordinate) (localStages :=
    unitLocalStages)
    (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
    (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial := unitInitial)
    (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside :=
    unitInside)
    (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound) (remainderBound :=
    unitRemainderBound)
    (tangentNonnegative := unitTangentNonnegative) (remainderNonnegative := unitRemainderNonnegative)
    (tangent_le := unitTangent_le) (displacement := unitDisplacement) (remainder := unitRemainder)
    (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain) (payment := unitPayment)
    (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead := unitLocalHead)
    (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal :=
    unitUnitOriginal)
    (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
    (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
    (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
    (localComparedOriginal := unitLocalComparedOriginal)
    unitUnitMeaning}
  {unitLocalMeaning :
    NamedEquivalent unitLocalHead.name Dyadic.Name.logTwo}
  {unitLocalMeaningOriginal :
    Dyadic.Name.Calibration.LocalOriginal
    (localProgram := unitLocalProgram) (reduced := unitReduced) (reducedOriginal := unitReducedOriginal) (bound
    := unitBound)
    (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
    (localProgramOriginal := unitLocalProgramOriginal) (localHead := unitLocalHead) (localGeometric :=
    unitLocalGeometric)
    (localHeadOriginal := unitLocalHeadOriginal) (localGeometricOriginal := unitLocalGeometricOriginal)
    (localCompared := unitLocalCompared) (localComparedOriginal := unitLocalComparedOriginal)
    (localSource := unitLocalSource) (localSourceOriginal := unitLocalSourceOriginal)
    (primitiveMeaning := unitPrimitiveMeaning) (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal)
    (sourceMeaning := unitSourceMeaning) (sourceMeaningOriginal := unitSourceMeaningOriginal)
    unitLocalMeaning}
  {unitCalibration :
    Dyadic.Name.Calibration
    (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first := unitFirst)
    (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted) (unitAdmitted :=
    unitUnitAdmitted)
    (reduced := unitReduced) (reducedOriginal := unitReducedOriginal) (bound := unitBound)
    (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
    (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
    (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial := unitInitial)
    (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside :=
    unitInside)
    (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound) (remainderBound :=
    unitRemainderBound)
    (tangentNonnegative := unitTangentNonnegative) (remainderNonnegative := unitRemainderNonnegative)
    (tangent_le := unitTangent_le) (displacement := unitDisplacement) (remainder := unitRemainder)
    (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain) (payment := unitPayment)
    (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead := unitLocalHead)
    (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal :=
    unitUnitOriginal)
    (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
    (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
    (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
    (localComparedOriginal := unitLocalComparedOriginal) (localSource := unitLocalSource)
    (localSourceOriginal := unitLocalSourceOriginal) (primitiveMeaning := unitPrimitiveMeaning)
    (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal) (sourceMeaning := unitSourceMeaning)
    (sourceMeaningOriginal := unitSourceMeaningOriginal)
    unitUnitMeaning unitUnitMeaningOriginal unitLocalMeaning unitLocalMeaningOriginal}
  {unitPeriodName :
    CoherentNamed}
  {unitPeriodOriginal :
    unitPeriodName.name = Dyadic.Name.logTwo}
  {unitRow :
    NamedEquivalent unitUnitHead.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) unitPeriodName).name}
  {unitRowOriginal :
    unitRow = Dyadic.Name.Calibration.unitReading
    (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first := unitFirst)
    (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted)
    (unitAdmitted := unitUnitAdmitted) (reduced := unitReduced) (reducedOriginal := unitReducedOriginal)
    (bound := unitBound)
    (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
    (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
    (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial := unitInitial)
    (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside :=
    unitInside)
    (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound)
    (remainderBound := unitRemainderBound) (tangentNonnegative := unitTangentNonnegative)
    (remainderNonnegative := unitRemainderNonnegative) (tangent_le := unitTangent_le) (displacement :=
    unitDisplacement)
    (remainder := unitRemainder) (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain)
    (payment := unitPayment) (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead
    := unitLocalHead)
    (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal :=
    unitUnitOriginal)
    (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
    (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
    (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
    (localComparedOriginal := unitLocalComparedOriginal) (localSource := unitLocalSource)
    (localSourceOriginal := unitLocalSourceOriginal) (primitiveMeaning := unitPrimitiveMeaning)
    (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal) (sourceMeaning := unitSourceMeaning)
    (sourceMeaningOriginal := unitSourceMeaningOriginal)
    (unitMeaning := unitUnitMeaning) (unitOriginal := unitUnitMeaningOriginal)
    (localMeaning := unitLocalMeaning) (localOriginal := unitLocalMeaningOriginal) unitCalibration
    unitPeriodName unitPeriodOriginal}
  {curve :
    RationalCurve}
  {start :
    Rational}
  {stop :
    Rational}
  {first :
    BranchAt curve}
  {targets :
    List (BranchAt curve)}
  {prepared :
    Turning.Prepared curve start stop}
  {word :
    Oriented prepared.differential first targets}
  {positions :
    List (Fin targets.length)}
  {positionsOriginal :
    positions = word.positions}
  {partials :
    Data.Vector (DensePolynomial Rational) 2}
  {partialsOriginal :
    partials = prepared.edge.derivatives}
  {raw :
    RationalPolynomial}
  {rawOriginal :
    raw = prepared.turningExpression partials 1}
  {defined :
    ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (start + (stop - start) * time) ≠ 0}
  {singletons :
    ∀ index : Fin targets.length, ∀ stage, ∃ model,
    ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model]}
  {firstOriginal :
    first.1 = start}
  {lastOriginal :
    (Word.Oriented.terminal word).1 = stop}
  {factor :
    Rational}
  {factorOriginal :
    factor = (stop - start)⁻¹}
  {spanNonzero :
    stop - start ≠ 0}
  {parameter :
    Fin targets.length → Rational → Rational}
  {tangent :
    Fin targets.length → Rational → Rational}
  {parameterOriginal :
    ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time =
    factor * (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start)}
  {tangentOriginal :
    ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time =
    factor * ((Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re}
  {inside :
    ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1}
  {tangentBound :
    Fin targets.length → Rational}
  {displacementBound :
    Fin targets.length → Rational}
  {remainderBound :
    Fin targets.length → Rational}
  {tangent_le :
    ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index}
  {displacement :
    ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (parameter index x - parameter index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2}
  {remainder :
    ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (parameter index x - parameter index y - tangent index y * (x - y)) ^ 2 ≤
    remainderBound index * (x - y) ^ 4}
  {path :
    PrimitivePath (BranchAt.output first) (BranchAt.output (Word.Oriented.terminal word))}
  {pathOriginal :
    path = primitiveTo word (Word.Oriented.terminal word) rfl}
  {integral :
    PrimitivePath.Integral path}
  {sourceGeometric :
    GeometricApproximation}
  {referenceGeometric :
    GeometricApproximation}
  {projected :
    GeometricApproximation}
  {sourceOriginal :
    sourceGeometric = RefinementProgram.geometricSum path.programs}
  {sourceComparison :
    Equivalence.NamedEquivalent integral.output.name
    (PeriodMatrix.geometricNamed sourceGeometric).name}
  {comparisonOriginal :
    sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal}
  {projectionOriginal :
    projected = (GeometricApproximation.exact Gaussian.Constants.inverseTwoI).mul
    (sourceGeometric.sub sourceGeometric.conj)}
  {interval :
    Interval.Bounds}
  {cover :
    Turn.Path.Cover prepared.edge interval}
  {leaves :
    List (Turn.Path.Cover.Leaf prepared.edge)}
  {physical :
    Fin leaves.length → Partition.Interval}
  {floor :
    Rational}
  {upper :
    Rational}
  {numeratorFactor :
    Rational}
  {bank :
    Turning.Prepared.CoverSources prepared interval cover leaves physical raw floor upper
    numeratorFactor}
  {referenceGeometricOriginal :
    referenceGeometric = bank.whole.program.geometric}
  {sourceMeaning :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name bank.output.name}
  {sourceMeaningOriginal :
    sourceMeaning = imaginary_whole_outputs_ofObservations prepared word
    positions positionsOriginal partials partialsOriginal raw rawOriginal
    floor upper ((stop - start) ^ 2 * numeratorFactor) bank.whole defined singletons
    firstOriginal lastOriginal factor factorOriginal spanNonzero parameter tangent parameterOriginal
    tangentOriginal
    inside tangentBound displacementBound remainderBound tangent_le displacement remainder
    path pathOriginal integral sourceGeometric referenceGeometric projected sourceOriginal sourceComparison
    comparisonOriginal projectionOriginal bank.output bank.output_original referenceGeometricOriginal}
  {initial :
    interval.lower = start}
  {terminal :
    interval.upper = stop}
  {proper :
    start < stop}
  {reciprocal :
    Rational}
  {reciprocalOriginal :
    reciprocal = (stop - start)⁻¹}
  {normalized :
    List Partition.Interval}
  {countOriginal :
    normalized.length = leaves.length}
  {normalizedOriginal :
    ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
    Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal (physical (Fin.cast countOriginal
    index))}
  {coverWord :
    List RefinementProgram}
  {coverWordOriginal :
    coverWord = bank.word}
  {leafOutput :
    CoherentNamed}
  {leafOutputOriginal :
    leafOutput = RefinementProgram.outputSum coverWord}
  {leafGeometric :
    GeometricApproximation}
  {leafGeometricOriginal :
    leafGeometric = RefinementProgram.geometricSum coverWord}
  {coverComparison :
    Equivalence.NamedEquivalent bank.output.name leafOutput.name}
  {coverComparisonOriginal :
    coverComparison = bank.output_equivalent_ofObservations
    (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    partials partialsOriginal rawOriginal initial terminal proper defined reciprocal reciprocalOriginal
    normalized countOriginal normalizedOriginal coverWord coverWordOriginal leafOutput leafOutputOriginal
    referenceGeometric leafGeometric referenceGeometricOriginal leafGeometricOriginal}
  {stageCount :
    Nat}
  {stageCurves :
    Fin stageCount → Fin 2 → RationalCurve}
  {stageIntervals :
    Fin stageCount → Fin 2 → Interval.Bounds}
  {stagePreparations :
    ∀ occurrence side,
    Prepared (stageCurves occurrence side) (stageIntervals occurrence side).lower (stageIntervals occurrence
    side).upper}
  {stageImaginary :
    Fin stageCount → Bool}
  {stagePartials :
    Fin stageCount → Fin 2 → VectorData CoordinatePolynomial 2}
  {stagePartials_original :
    ∀ occurrence side,
    stagePartials occurrence side = (stagePreparations occurrence side).edge.derivatives}
  {stagePivots :
    Fin stageCount → Fin 2 →
    CoordinatePolynomial}
  {stageTransverses :
    Fin stageCount → Fin 2 →
    CoordinatePolynomial}
  {stagePivotDerivatives :
    Fin stageCount → Fin 2 →
    CoordinatePolynomial}
  {stageTransverseDerivatives :
    Fin stageCount → Fin 2 →
    CoordinatePolynomial}
  {stagePivots_original :
    ∀ occurrence side, stagePivots occurrence side =
    if stageImaginary occurrence then (stagePreparations occurrence side).edge.imagPart else
    (stagePreparations occurrence side).edge.realPart}
  {stageTransverses_original :
    ∀ occurrence side, stageTransverses occurrence side =
    if stageImaginary occurrence then -(stagePreparations occurrence side).edge.realPart else
    (stagePreparations occurrence side).edge.imagPart}
  {stagePivotDerivatives_original :
    ∀ occurrence side,
    stagePivotDerivatives occurrence side = Dense.Derivative.derivative (stagePivots occurrence side)}
  {stageTransverseDerivatives_original :
    ∀ occurrence side,
    stageTransverseDerivatives occurrence side = Dense.Derivative.derivative (stageTransverses occurrence side)}
  {stageRadii :
    Fin stageCount → Rational}
  {stageFactors :
    Fin stageCount → Rational}
  {stageFactors_original :
    ∀ occurrence, stageFactors occurrence = 1 / (2 * stageRadii occurrence)}
  {stageCells :
    ∀ occurrence,
    Turn.Path.HalfPlane (stagePreparations occurrence 0).edge (stageIntervals occurrence 0)}
  {stageSourcePivots_original :
    ∀ occurrence, stagePivots occurrence 0 = (stageCells occurrence).pivot}
  {stageSourceTransverses_original :
    ∀ occurrence, stageTransverses occurrence 0 = (stageCells
    occurrence).transverse}
  {stageFirstPoints :
    Fin stageCount → Canonical}
  {stageLastPoints :
    Fin stageCount → Canonical}
  {stageFirstPoints_original :
    ∀ occurrence,
    stageFirstPoints occurrence = (stageCurves occurrence 0).point (stageIntervals occurrence 0).lower}
  {stageLastPoints_original :
    ∀ occurrence,
    stageLastPoints occurrence = (stageCurves occurrence 0).point (stageIntervals occurrence 0).upper}
  {stageDefined :
    ∀ occurrence time,
    (stageIntervals occurrence 0).Contains time → (stageCurves occurrence 0).denominatorAt time ≠ 0}
  {stageChords_original :
    ∀ occurrence, stageCurves occurrence 1 =
    Line.segment (stageFirstPoints occurrence) (stageLastPoints occurrence)}
  {stageChordIntervals_original :
    ∀ occurrence,
    stageIntervals occurrence 1 = (⟨0, 1, Data.Rat.Fraction.Order.Arithmetic.instZeroLEOneClass.zero_le_one⟩ :
    Interval.Bounds)}
  {stageValues :
    ∀ occurrence side, Quotient.Values (stageTransverses occurrence side) (stagePivots occurrence
    side)
    (stageTransverseDerivatives occurrence side) (stagePivotDerivatives occurrence side) (stageIntervals
    occurrence
    side)}
  {stageFloors :
    Fin stageCount → Fin 2 → Rational}
  {stageSourceFloors_original :
    ∀ occurrence, stageFloors occurrence 0 =
    (stageCells occurrence).pivotCertificate.squaredFloor}
  {stageChordFloors_original :
    ∀ occurrence, stageFloors occurrence 1 =
    min ((if stageImaginary occurrence then (stageFirstPoints occurrence).im else (stageFirstPoints
    occurrence).re) ^ 2)
    ((if stageImaginary occurrence then (stageLastPoints occurrence).im else (stageLastPoints occurrence).re) ^
    2)}
  {stageRadiusBounds :
    ∀ occurrence,
    Turn.Path.HalfPlane.ratioRadius (stageValues occurrence 0).numeratorBounds (stageFloors occurrence 0) ≤
    stageRadii
    occurrence}
  {stagePrograms :
    Fin stageCount → Fin 2 → RefinementProgram}
  {stageCommon :
    Fin stageCount → RefinementProgram}
  {stageSourceHeads :
    Fin stageCount → CoherentNamed}
  {stageTargetHeads :
    Fin stageCount → CoherentNamed}
  {stageSourceHeads_original :
    ∀ occurrence, stageSourceHeads occurrence = (stagePrograms occurrence 0).output}
  {stageTargetHeads_original :
    ∀ occurrence, stageTargetHeads occurrence = (stagePrograms occurrence 1).output}
  {stageRaw :
    Fin stageCount → RationalPolynomial}
  {stageRawOriginal :
    ∀ index, stageRaw index = (stagePreparations index 0).turningExpression (stagePartials
    index 0) 1}
  {stageLower :
    Fin stageCount → Rational}
  {stageUpper :
    Fin stageCount → Rational}
  {stageNumeratorBound :
    Fin stageCount → Rational}
  {stageSources :
    ∀ index, RefinementProgram.AffineSource (stageRaw index)
    ⟨(stageIntervals index 0).lower, (stageIntervals index 0).upper⟩ (stageLower index) (stageUpper index)
    (stageNumeratorBound index)}
  {stageSourceProgramsOriginal :
    ∀ index, stagePrograms index 0 = (stageSources index).program}
  {stageChords :
    ∀ index, Prepared (stageCurves index 1) 0 1}
  {stageChordPivots :
    Fin stageCount → CoordinatePolynomial}
  {stageChordPivotsOriginal :
    ∀ index, stageChordPivots index =
    if (stageCells index).axis then (stageChords index).edge.imagPart else (stageChords index).edge.realPart}
  {stageChordMinimum :
    Fin stageCount → Rational}
  {stageChordCeiling :
    Fin stageCount → Rational}
  {stageChordMinimumOriginal :
    ∀ index, stageChordMinimum index =
    min ((if (stageCells index).axis then (stageFirstPoints index).im else (stageFirstPoints index).re) ^ 2)
    ((if (stageCells index).axis then (stageLastPoints index).im else (stageLastPoints index).re) ^ 2)}
  {stageChordCeilingOriginal :
    ∀ index,
    stageChordCeiling index = (stageFirstPoints index).normSq + (stageLastPoints index).normSq}
  {stageChordExpressions :
    Fin stageCount → RationalPolynomial}
  {stageChordExpressionsOriginal :
    ∀ index,
    stageChordExpressions index = Line.turningExpression (stageFirstPoints index) (stageLastPoints index) 1 0 1}
  {stageChordNumeratorBound :
    Fin stageCount → Rational}
  {stageChordNumeratorBoundOriginal :
    ∀ index, stageChordNumeratorBound index =
    ((1 - 0) * ((stageFirstPoints index).re * (stageLastPoints index).im -
    (stageFirstPoints index).im * (stageLastPoints index).re)) ^ 2}
  {stageChordReciprocal :
    Fin stageCount → Rational}
  {stageChordReciprocalOriginal :
    ∀ index, stageChordReciprocal index = (stageChordCeiling index)⁻¹}
  {stageChordScaled :
    Fin stageCount → ScalarPolynomial}
  {stageChordResidual :
    Fin stageCount → ScalarPolynomial}
  {stageChordScaledOriginal :
    ∀ index,
    stageChordScaled index = Purelib.Polynomial.Ascending.Rational.Basic.scale (stageChordReciprocal index)
    (stageChordExpressions index).numerator}
  {stageChordResidualOriginal :
    ∀ index, stageChordResidual index =
    Reciprocal.residual (stageChordExpressions index).denominator (stageChordReciprocal index)}
  {stageChordBlock :
    Fin stageCount → Nat}
  {stageChordBlockOriginal :
    ∀ index, stageChordBlock index = Contraction.block (stageChordMinimum index)
    (stageChordCeiling index)}
  {stageChordConstructorOriginal :
    ∀ index,
    segmentProgramOriginal (stagePreparations index 0) (stageCells index) (stageFirstPoints index)
    (stageLastPoints
    index)
    (stageFirstPoints_original index) (stageLastPoints_original index) (stageDefined index)
    (stageCurves index 1) (stageChords_original index) (stageChords index) (stageChordPivots index)
    (stageChordPivotsOriginal index)
    (stageChordMinimum index) (stageChordCeiling index) (stageChordMinimumOriginal index)
    (stageChordCeilingOriginal
    index)
    (stageChordExpressions index) (stageChordExpressionsOriginal index) (stageChordNumeratorBound index)
    (stageChordNumeratorBoundOriginal index) (stageChordReciprocal index) (stageChordReciprocalOriginal index)
    (stageChordScaled index) (stageChordResidual index) (stageChordScaledOriginal index)
    (stageChordResidualOriginal
    index)
    (stageChordBlock index) (stageChordBlockOriginal index) (stagePrograms index 1)}
  {stageCommonLower :
    Fin stageCount → Rational}
  {stageCommonUpper :
    Fin stageCount → Rational}
  {stageCommonBound :
    Fin stageCount → Rational}
  {stageCommonSources :
    ∀ index, RefinementProgram.AffineSource Circle.kernel
    ⟨-stageRadii index, stageRadii index⟩ (stageCommonLower index) (stageCommonUpper index) (stageCommonBound
    index)}
  {stageCommonOriginal :
    ∀ index, stageCommon index = (stageCommonSources index).program.scale (⟨1 / 2, 0⟩ :
    Canonical)}
  {stageVertex :
    Type}
  {stagePoint :
    stageVertex → Canonical}
  {stageStarts :
    Fin stageCount → stageVertex}
  {stageFinishes :
    Fin stageCount → stageVertex}
  {stagePointFirstOriginal :
    ∀ index, stageFirstPoints index = stagePoint (stageStarts index)}
  {stagePointLastOriginal :
    ∀ index, stageLastPoints index = stagePoint (stageFinishes index)}
  {stageRadialCurves :
    VectorData RationalCurve stageCount}
  {stageRadialCurvesOriginal :
    ∀ index,
    stageRadialCurves index = Line.segment (stagePoint (stageStarts index)) (stagePoint (stageFinishes index))}
  {stageRadialWhole :
    DependentVector fun index : Fin stageCount => Prepared (stageRadialCurves index) 0 1}
  {stageRadialPartitions :
    DependentVector fun index : Fin stageCount =>
    AxisPartition 0 1 (Line.Radial.cuts (stagePoint (stageStarts index)) (stagePoint (stageFinishes index)))}
  {stageRadialBanks :
    DependentVector fun index : Fin stageCount =>
    Line.Radial.CellPrograms (stageRadialCurves index) (stagePoint (stageStarts index)) (stagePoint
    (stageFinishes
    index)) 1
    (stageRadialPartitions.get index)}
  {stageRadialPhysical :
    DependentVector fun index : Fin stageCount =>
    DependentVector fun cell : Fin (stageRadialPartitions.get index).count =>
    Prepared (stageRadialCurves index) (Line.Radial.cellAt (stageRadialPartitions.get index) cell).lower
    (Line.Radial.cellAt (stageRadialPartitions.get index) cell).upper}
  {stageRadialPhysicalOriginal :
    ∀ index cell, (stageRadialPhysical.get index).get cell =
    Line.Radial.CellPrograms.physical (stageRadialBanks.get index) cell}
  {stageRadialPrograms :
    DependentVector fun index : Fin stageCount =>
    VectorData RefinementProgram (stageRadialPartitions.get index).count}
  {stageRadialProgramsOriginal :
    ∀ index cell, (stageRadialPrograms.get index) cell =
    Line.Radial.CellPrograms.program (stageRadialBanks.get index) cell}
  {stageChordPrograms :
    VectorData RefinementProgram stageCount}
  {stageChordProgramsOriginal :
    ∀ index, stageChordPrograms index = stagePrograms index 1}
  {stageWord :
    List (Fin stageCount)}
  {stageChordOutput :
    CoherentNamed}
  {stageRadialOutput :
    CoherentNamed}
  {stageSourceOutputOriginal :
    leafOutput = RefinementProgram.outputSum
    (stageWord.map (fun index => stagePrograms index 0))}
  {stageChordOutputOriginal :
    stageChordOutput = RefinementProgram.outputSum
    (stageWord.map (fun index => stagePrograms index 1))}
  {stageRadialOccurrences :
    List (Source.Primitive.CellOccurrence stageRadialPartitions)}
  {stageRadialInventory :
    stageRadialOccurrences =
    Source.Primitive.wordCells stageRadialPartitions stageWord}
  {stageRadialOutputOriginal :
    stageRadialOutput = RefinementProgram.outputSum
    (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
  {stageChordHeads :
    VectorData CoherentNamed stageCount}
  {stageChordHeadsOriginal :
    ∀ index, stageChordHeads index = (stageChordPrograms index).output}
  {stageRadialHeads :
    DependentVector fun index : Fin stageCount =>
    VectorData CoherentNamed (stageRadialPartitions.get index).count}
  {stageRadialHeadsOriginal :
    ∀ index cell,
    (stageRadialHeads.get index) cell = ((stageRadialPrograms.get index) cell).output}
  {stageRadialRows :
    VectorData (List RefinementProgram) stageCount}
  {stageRadialRowsOriginal :
    ∀ index, stageRadialRows index =
    List.ofFn (fun cell => (stageRadialPrograms.get index) cell)}
  {stageChordGeometric :
    GeometricApproximation}
  {stageRadialGeometric :
    GeometricApproximation}
  {stageChordGeometricOriginal :
    stageChordGeometric =
    RefinementProgram.geometricSum (stageWord.map stageChordPrograms)}
  {stageRadialGeometricOriginal :
    stageRadialGeometric = RefinementProgram.geometricSum
    (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
  {stageRadialComparison :
    RefinementProgram.OutputSumComparison (stageWord.map stageChordPrograms)
    (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
  {stageRadialComparisonOriginal :
    stageRadialComparison = partition_word_compare stageRadialCurves
    (fun index => Line.Radial.cuts (stagePoint (stageStarts index)) (stagePoint (stageFinishes index)))
    stageRadialPartitions (fun index => Line.Radial.cellAt (stageRadialPartitions.get index)) (fun _ _ => rfl)
    stageRadialWhole stageRadialPhysical stageChordPrograms stageRadialPrograms 1
    (canonicalChordAdmissions (curves := stageCurves) (preparations := stagePreparations) (cells := stageCells)
    (firstPoints :=
    stageFirstPoints) (lastPoints := stageLastPoints) (firstPoints_original := stageFirstPoints_original)
    (lastPoints_original :=
    stageLastPoints_original) (defined := stageDefined) (chords_original := stageChords_original) (programs :=
    stagePrograms) (chords
    := stageChords) (chordPivots := stageChordPivots) (chordPivotsOriginal := stageChordPivotsOriginal)
    (chordMinimum :=
    stageChordMinimum) (chordCeiling := stageChordCeiling) (chordMinimumOriginal := stageChordMinimumOriginal)
    (chordCeilingOriginal := stageChordCeilingOriginal) (chordExpressions := stageChordExpressions)
    (chordExpressionsOriginal
    := stageChordExpressionsOriginal) (chordNumeratorBound := stageChordNumeratorBound)
    (chordNumeratorBoundOriginal
    :=
    stageChordNumeratorBoundOriginal) (chordReciprocal := stageChordReciprocal) (chordReciprocalOriginal :=
    stageChordReciprocalOriginal) (chordScaled := stageChordScaled) (chordResidual := stageChordResidual)
    (chordScaledOriginal :=
    stageChordScaledOriginal) (chordResidualOriginal := stageChordResidualOriginal) (chordBlock :=
    stageChordBlock)
    (chordBlockOriginal := stageChordBlockOriginal) (chordConstructorOriginal := stageChordConstructorOriginal)
    (pointFirstOriginal := stagePointFirstOriginal) (pointLastOriginal := stagePointLastOriginal) (radialCurves
    :=
    stageRadialCurves) (radialCurvesOriginal := stageRadialCurvesOriginal) (radialWhole := stageRadialWhole)
    (chordPrograms :=
    stageChordPrograms) (chordProgramsOriginal := stageChordProgramsOriginal))
    (canonicalCellAdmissions (radialPartitions := stageRadialPartitions) (radialBanks := stageRadialBanks)
    (radialPhysical :=
    stageRadialPhysical) (radialPhysicalOriginal := stageRadialPhysicalOriginal) (radialPrograms :=
    stageRadialPrograms)
    (radialProgramsOriginal := stageRadialProgramsOriginal)) stageRadialRows stageRadialRowsOriginal stageWord
    stageRadialOccurrences
    (stageRadialInventory.trans (Source.Primitive.wordCells_eq _ _))
    stageChordHeads stageChordHeadsOriginal stageRadialHeads stageRadialHeadsOriginal stageChordOutput
    stageRadialOutput
    stageChordGeometric stageRadialGeometric (canonicalChordOutputOriginal (chordPrograms := stageChordPrograms)
    (chordProgramsOriginal := stageChordProgramsOriginal) (word := stageWord) (chordOutput := stageChordOutput)
    (chordOutputOriginal := stageChordOutputOriginal)) stageRadialOutputOriginal
    stageChordGeometricOriginal stageRadialGeometricOriginal}
  {stageSourceComparison :
    RefinementProgram.OutputSumComparison
    (stageWord.map (fun index => stagePrograms index 0)) (stageWord.map (fun index => stagePrograms index 1))}
  {stageSourceGeometric :
    GeometricApproximation}
  {stageSourceGeometricOriginal :
    stageSourceGeometric = RefinementProgram.geometricSum
    (stageWord.map (fun index => stagePrograms index 0))}
  {stageSourceChordGeometricOriginal :
    stageChordGeometric = RefinementProgram.geometricSum
    (stageWord.map (fun index => stagePrograms index 1))}
  {stageSourceComparisonOriginal :
    stageSourceComparison =
    segment_word_compare_ofSourcesAndWholeObservations stageCurves stageIntervals stagePreparations
    stageImaginary stagePartials stagePartials_original
    stagePivots stageTransverses stagePivotDerivatives stageTransverseDerivatives stagePivots_original
    stageTransverses_original
    stagePivotDerivatives_original stageTransverseDerivatives_original stageRadii stageFactors
    stageFactors_original
    stageCells stageSourcePivots_original stageSourceTransverses_original stageFirstPoints stageLastPoints
    stageFirstPoints_original stageLastPoints_original stageDefined stageChords_original
    stageChordIntervals_original
    stageValues stageFloors stageSourceFloors_original stageChordFloors_original stageRadiusBounds stagePrograms
    stageCommon
    stageSourceHeads stageTargetHeads stageSourceHeads_original stageTargetHeads_original
    stageRaw stageRawOriginal stageLower stageUpper stageNumeratorBound stageSources stageSourceProgramsOriginal
    stageChords stageChordPivots
    stageChordPivotsOriginal stageChordMinimum stageChordCeiling stageChordMinimumOriginal
    stageChordCeilingOriginal
    stageChordExpressions
    stageChordExpressionsOriginal stageChordNumeratorBound stageChordNumeratorBoundOriginal stageChordReciprocal
    stageChordReciprocalOriginal
    stageChordScaled stageChordResidual stageChordScaledOriginal stageChordResidualOriginal stageChordBlock
    stageChordBlockOriginal
    stageChordConstructorOriginal
    stageCommonLower stageCommonUpper stageCommonBound stageCommonSources stageCommonOriginal stageWord
    leafOutput
    stageChordOutput
    stageSourceOutputOriginal stageChordOutputOriginal
    stageSourceGeometric stageChordGeometric
    stageSourceGeometricOriginal
    stageSourceChordGeometricOriginal}
  {stageSourceFields :
    stageSourceComparison.first = leafOutput ∧
    stageSourceComparison.last = stageChordOutput}
  {stageSourceController :
    Equivalence.NamedEquivalent leafOutput.name stageChordOutput.name}
  {stageSourceControllerOriginal :
    stageSourceController = stageSourceComparison.onOutputs
    leafOutput stageChordOutput stageSourceFields.1 stageSourceFields.2}
  {stageRadialFields :
    stageRadialComparison.first = stageChordOutput ∧
    stageRadialComparison.last = stageRadialOutput}
  {stageRadialController :
    Equivalence.NamedEquivalent stageChordOutput.name stageRadialOutput.name}
  {stageRadialControllerOriginal :
    stageRadialController = stageRadialComparison.onOutputs
    stageChordOutput stageRadialOutput stageRadialFields.1 stageRadialFields.2}
  {canonicalChords :
    Turning.Prepared.CoverSources.Chords bank}
  {canonicalWhole :
    Turn.Path.Winding.Comparison prepared.edge 1}
  {canonicalIntervalOriginal :
    canonicalWhole.interval = interval}
  {canonicalCoverOriginal :
    cover = Eq.ndrec (motive := fun span => Turn.Path.Cover prepared.edge span)
    canonicalWhole.traversal.cover canonicalIntervalOriginal}
  {canonicalDomain :
    ∀ index : Fin leaves.length, ∀ time,
    (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0}
  {canonicalFirstPoint :
    Canonical}
  {canonicalLastPoint :
    Canonical}
  {canonicalFirstPointOriginal :
    canonicalFirstPoint = canonicalChords.points 0}
  {canonicalLastPointOriginal :
    canonicalLastPoint = canonicalChords.points (Fin.last
    canonicalChords.word.length)}
  {canonicalFirstDefined :
    curve.denominatorAt canonicalWhole.interval.lower ≠ 0}
  {canonicalLastDefined :
    curve.denominatorAt canonicalWhole.interval.upper ≠ 0}
  {canonicalPartitions :
    DependentVector fun index : Fin leaves.length =>
    AxisPartition 0 1 (Line.Radial.cuts (canonicalChords.first index) (canonicalChords.last index))}
  {canonicalRadial :
    DependentVector fun index : Fin leaves.length =>
    CellPrograms (canonicalChords.curves index) (canonicalChords.first index) (canonicalChords.last index) 1
    (canonicalPartitions.get index)}
  {canonicalMatrices :
    DependentVector fun index : Fin leaves.length =>
    VectorData (Matrix2 Rational) (canonicalPartitions.get index).count}
  {canonicalRestricted :
    DependentVector fun index : Fin leaves.length =>
    VectorData (Matrix2 Rational) (canonicalPartitions.get index).count}
  {canonicalMinimum :
    DependentVector fun index : Fin leaves.length => VectorData Rational
    (canonicalPartitions.get index).count}
  {canonicalMatrixOriginal :
    ∀ index, canonicalMatrices.get index = CellPrograms.matrices (canonicalRadial.get
    index)}
  {canonicalRestrictedOriginal :
    ∀ index,
    canonicalRestricted.get index = CellPrograms.restrictions (canonicalRadial.get index)}
  {canonicalMinimumOriginal :
    ∀ index, canonicalMinimum.get index = CellPrograms.minima (canonicalRadial.get
    index)}
  {canonicalPhysicalRows :
    DependentVector fun index : Fin leaves.length =>
    DependentVector fun cell : Fin (canonicalPartitions.get index).count =>
    Prepared (canonicalChords.curves index) (Line.Radial.cellAt (canonicalPartitions.get index) cell).lower
    (Line.Radial.cellAt (canonicalPartitions.get index) cell).upper}
  {canonicalPhysicalOriginal :
    ∀ index,
    canonicalPhysicalRows.get index = CellPrograms.physicals (canonicalRadial.get index)}
  {canonicalProjectedRows :
    DependentVector fun index : Fin leaves.length =>
    DependentVector fun cell : Fin (canonicalPartitions.get index).count =>
    Prepared (Line.Radial.project (canonicalChords.curves index) ((canonicalMatrices.get index) cell))
    (Line.Radial.cellAt (canonicalPartitions.get index) cell).lower (Line.Radial.cellAt (canonicalPartitions.get
    index) cell).upper}
  {canonicalPrograms :
    DependentVector fun index : Fin leaves.length =>
    VectorData RefinementProgram (canonicalPartitions.get index).count}
  {canonicalProgramsOriginal :
    ∀ index, canonicalPrograms.get index = CellPrograms.programs
    (canonicalRadial.get index)}
  {canonicalWord :
    List (Fin leaves.length)}
  {canonicalWordOriginal :
    canonicalWord = canonicalChords.positions}
  {canonicalSource :
    Source 1}
  {canonicalPeriod :
    CertifiedProgram.Program periodOperations}
  {canonicalPeriodOriginal :
    canonicalPeriod = canonicalSource.periodProgram}
  {canonicalOccurrences :
    List (Primitive.CellOccurrence (point := fun point : Canonical => point)
    (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions)}
  {canonicalOccurrencesOriginal :
    canonicalOccurrences = Primitive.wordCells (point := fun point : Canonical =>
    point)
    (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions canonicalWord}
  {canonicalGeometricOriginal :
    stageRadialGeometric = RefinementProgram.geometricSum
    (canonicalOccurrences.map (fun occurrence => (canonicalPrograms.get occurrence.1) occurrence.2))}
  {canonicalInitial :
    Endpoint.Prefix canonicalSource canonicalWhole.traversal.initial.direction}
  {canonicalTerminal :
    Endpoint.Prefix canonicalSource canonicalWhole.traversal.terminal.direction}
  {canonicalFirstRaw :
    CoherentNamed
    × GeometricApproximation}
  {canonicalLastRaw :
    CoherentNamed
    × GeometricApproximation}
  {canonicalPeriodFold :
    CoherentNamed
    × GeometricApproximation}
  {canonicalFirstFold :
    CoherentNamed
    × GeometricApproximation}
  {canonicalLastFold :
    CoherentNamed
    × GeometricApproximation}
  {canonicalFirstRawOriginal :
    canonicalFirstRaw.2 = RefinementProgram.geometricSum
    ((Endpoint.occurrences canonicalInitial.quadrant).map (Endpoint.program canonicalSource
    canonicalInitial.program))}
  {canonicalLastRawOriginal :
    canonicalLastRaw.2 = RefinementProgram.geometricSum
    ((Endpoint.occurrences canonicalTerminal.quadrant).map (Endpoint.program canonicalSource
    canonicalTerminal.program))}
  {canonicalPeriodGeometricOriginal :
    canonicalPeriodFold.2 = RefinementProgram.geometricSum
    canonicalSource.word}
  {canonicalFirstFoldOriginal :
    canonicalFirstFold = Endpoint.ofFolds canonicalInitial.quadrant
    canonicalInitial.time canonicalFirstRaw canonicalPeriodFold}
  {canonicalLastFoldOriginal :
    canonicalLastFold = Endpoint.ofFolds canonicalTerminal.quadrant
    canonicalTerminal.time canonicalLastRaw canonicalPeriodFold}
  {canonicalHeads :
    Primitive.CellOccurrence (point := fun point : Canonical => point)
    (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions → CoherentNamed}
  {canonicalHeadsOriginal :
    ∀ occurrence, canonicalHeads occurrence = ((canonicalPrograms.get occurrence.1)
    occurrence.2).output}
  {canonicalQuarters :
    VectorData CoherentNamed 4}
  {canonicalQuartersOriginal :
    ∀ index, canonicalQuarters index = (canonicalSource.programs index).output}
  {canonicalInitialOutput :
    CoherentNamed}
  {canonicalTerminalOutput :
    CoherentNamed}
  {canonicalInitialOutputOriginal :
    canonicalInitialOutput = canonicalInitial.program.output}
  {canonicalTerminalOutputOriginal :
    canonicalTerminalOutput = canonicalTerminal.program.output}
  {canonicalSourceOutputOriginal :
    stageRadialOutput = RefinementProgram.outputSum
    (canonicalOccurrences.map (fun occurrence => (canonicalPrograms.get occurrence.1) occurrence.2))}
  {canonicalFirstRawOutput :
    canonicalFirstRaw.1 = RefinementProgram.outputSum
    ((Endpoint.occurrences canonicalInitial.quadrant).map (Endpoint.program canonicalSource
    canonicalInitial.program))}
  {canonicalLastRawOutput :
    canonicalLastRaw.1 = RefinementProgram.outputSum
    ((Endpoint.occurrences canonicalTerminal.quadrant).map (Endpoint.program canonicalSource
    canonicalTerminal.program))}
  {canonicalPeriodOutputOriginal :
    canonicalPeriodFold.1 = RefinementProgram.outputSum canonicalSource.word}
  {canonicalController :
    NamedEquivalent stageRadialOutput.name
    (CoherentNamed.add (Additive.subtractName canonicalLastFold.1 canonicalFirstFold.1)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
    (Primitive.wordCrossings canonicalChords.comparisons canonicalWord : Canonical))
    canonicalPeriodFold.1)).name}
  {canonicalControllerOriginal :
    canonicalController = Primitive.word_output_equivalent_of_prefixes
    canonicalSource canonicalPeriod canonicalPeriodOriginal
    (fun point : Canonical => point) canonicalChords.first canonicalChords.last canonicalChords.curves
    canonicalChords.curves_original
    canonicalChords.preparations canonicalChords.comparisons canonicalPartitions canonicalMatrices
    canonicalRestricted canonicalMinimum
    (Chords.saved_matrices canonicalChords canonicalPartitions canonicalRadial canonicalMatrices
    canonicalMatrixOriginal)
    (Chords.saved_restricted canonicalChords canonicalPartitions canonicalRadial canonicalMatrices
    canonicalRestricted canonicalMatrixOriginal canonicalRestrictedOriginal)
    (Chords.saved_minimum canonicalChords canonicalPartitions canonicalRadial canonicalMinimum
    canonicalMinimumOriginal)
    canonicalPhysicalRows canonicalProjectedRows canonicalPrograms
    (Chords.saved_admitted canonicalChords canonicalPartitions canonicalRadial canonicalPhysicalRows
    canonicalPhysicalOriginal canonicalPrograms canonicalProgramsOriginal)
    (Chords.saved_path canonicalChords canonicalFirstPoint canonicalLastPoint canonicalFirstPointOriginal
    canonicalLastPointOriginal canonicalWord canonicalWordOriginal)
    canonicalOccurrences canonicalOccurrencesOriginal stageRadialGeometric canonicalGeometricOriginal
    canonicalWhole.traversal.initial.direction canonicalWhole.traversal.terminal.direction canonicalInitial
    canonicalTerminal
    (Chords.first_nonzero canonicalChords canonicalWhole canonicalIntervalOriginal canonicalFirstPoint
    canonicalFirstPointOriginal canonicalFirstDefined)
    (Chords.last_nonzero canonicalChords canonicalWhole canonicalIntervalOriginal canonicalLastPoint
    canonicalLastPointOriginal canonicalLastDefined)
    (Chords.first_phase canonicalChords canonicalWhole canonicalIntervalOriginal canonicalFirstPoint
    canonicalFirstPointOriginal canonicalFirstDefined)
    (Chords.last_phase canonicalChords canonicalWhole canonicalIntervalOriginal canonicalLastPoint
    canonicalLastPointOriginal canonicalLastDefined)
    canonicalFirstRaw canonicalLastRaw canonicalPeriodFold canonicalFirstFold canonicalLastFold
    canonicalFirstRawOriginal canonicalLastRawOriginal canonicalPeriodGeometricOriginal
    canonicalFirstFoldOriginal canonicalLastFoldOriginal canonicalHeads canonicalHeadsOriginal canonicalQuarters
    canonicalQuartersOriginal canonicalInitialOutput canonicalTerminalOutput
    canonicalInitialOutputOriginal canonicalTerminalOutputOriginal stageRadialOutput
    canonicalSourceOutputOriginal
    canonicalFirstRawOutput canonicalLastRawOutput
    canonicalPeriodOutputOriginal}
  {canonicalReading :
    CoherentNamed}
  {canonicalReadingOriginal :
    canonicalReading =
    (CoherentNamed.add (Additive.subtractName canonicalLastFold.1 canonicalFirstFold.1)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
    (canonicalWhole.traversal.crossings : Canonical)) canonicalPeriodFold.1))}
  {canonicalScanner :
    Equivalence.NamedEquivalent stageRadialOutput.name canonicalReading.name}
  {canonicalScannerOriginal :
    canonicalScanner = Eq.mp
    (congrArg (fun target : CoherentNamed => Equivalence.NamedEquivalent stageRadialOutput.name target.name)
    canonicalReadingOriginal.symm)
    (Chords.output_equivalent_ofPrefixComparison
    canonicalChords canonicalWhole canonicalIntervalOriginal canonicalCoverOriginal canonicalDomain
    canonicalFirstPoint canonicalLastPoint canonicalFirstPointOriginal canonicalLastPointOriginal
    canonicalFirstDefined canonicalLastDefined canonicalPartitions canonicalRadial canonicalMatrices
    canonicalRestricted canonicalMinimum canonicalMatrixOriginal canonicalRestrictedOriginal
    canonicalMinimumOriginal canonicalPhysicalRows canonicalPhysicalOriginal canonicalProjectedRows
    canonicalPrograms
    canonicalProgramsOriginal canonicalWord canonicalWordOriginal
    canonicalSource canonicalPeriod canonicalPeriodOriginal canonicalOccurrences canonicalOccurrencesOriginal
    stageRadialGeometric canonicalGeometricOriginal canonicalInitial canonicalTerminal
    canonicalFirstRaw canonicalLastRaw canonicalPeriodFold canonicalFirstFold canonicalLastFold
    canonicalFirstRawOriginal canonicalLastRawOriginal canonicalPeriodGeometricOriginal
    canonicalFirstFoldOriginal canonicalLastFoldOriginal canonicalHeads canonicalHeadsOriginal canonicalQuarters
    canonicalQuartersOriginal canonicalInitialOutput canonicalTerminalOutput
    stageRadialOutput canonicalInitialOutputOriginal canonicalTerminalOutputOriginal
    canonicalSourceOutputOriginal
    canonicalFirstRawOutput canonicalLastRawOutput
    canonicalPeriodOutputOriginal canonicalController canonicalControllerOriginal)}
  {coveredPair :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name leafOutput.name}
  {coveredPairOriginal :
    coveredPair =
    imaginary_cover_outputs_ofObservations sourceMeaningOriginal coverComparisonOriginal}
  {wholeProjected :
    Equivalence.NamedEquivalent
    (PeriodMatrix.geometricNamed projected).name stageRadialOutput.name}
  {wholeProjectedOriginal :
    wholeProjected =
    (coveredPair.2.trans stageSourceController).trans stageRadialController}
  {radiusConjugated :
    Differential curve.conjugate}
  {radiusRadius :
    Differential curve.normSq}
  {radiusNumerator :
    DensePolynomial Rational}
  {radiusDenominator :
    DensePolynomial Rational}
  {radiusNumeratorDerivative :
    DensePolynomial Rational}
  {radiusDenominatorDerivative :
    DensePolynomial Rational}
  {radiusNumeratorOriginal :
    radiusNumerator = Components.realPart curve.normSq.numerator}
  {radiusDenominatorOriginal :
    radiusDenominator = Components.realPart curve.normSq.denominator}
  {radiusNumeratorDerivativeOriginal :
    radiusNumeratorDerivative = Dense.Derivative.derivative radiusNumerator}
  {radiusDenominatorDerivativeOriginal :
    radiusDenominatorDerivative = Dense.Derivative.derivative
    radiusDenominator}
  {radiusLowerValue :
    Rational}
  {radiusUpperValue :
    Rational}
  {radiusFactor :
    Rational}
  {radiusOrdered :
    radiusLowerValue < radiusUpperValue}
  {radiusFactorOriginal :
    radiusFactor = 1 / (radiusUpperValue - radiusLowerValue)}
  {radiusExpression :
    RationalPolynomial}
  {radiusReferenceLower :
    Rational}
  {radiusReferenceUpper :
    Rational}
  {radiusReferenceBound :
    Rational}
  {radiusReferenceBounds :
    RefinementProgram.RationalBounds radiusExpression radiusReferenceLower
    radiusReferenceUpper radiusReferenceBound}
  {radiusReference :
    RefinementProgram}
  {radiusReferenceOriginal :
    radiusReference = RefinementProgram.ofRational radiusExpression
    radiusReferenceLower radiusReferenceUpper radiusReferenceBound radiusReferenceBounds}
  {radiusKernel :
    ∀ time, 0 ≤ time → time ≤ 1 → radiusExpression.eval (Gaussian.Cast.Path.ofCoordinate time) =
    (⟨(radiusUpperValue - radiusLowerValue) / (radiusLowerValue + (radiusUpperValue - radiusLowerValue) *
    time), 0⟩ : Canonical)}
  {radiusSingletons :
    ∀ index : Fin targets.length, ∀ stage, ∃ model,
    ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model]}
  {radiusInside :
    ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
    0 ≤ Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
    index) time ∧
    Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
    index) time ≤ 1}
  {radiusTangentBound :
    Fin targets.length → Rational}
  {radiusDisplacementBound :
    Fin targets.length → Rational}
  {radiusRemainderBound :
    Fin targets.length → Rational}
  {radiusTangent_le :
    ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
    Cell.Oriented.radiusTangent radiusNumerator radiusDenominator radiusNumeratorDerivative
    radiusDenominatorDerivative radiusFactor
    (word.step index) time ^ 2 ≤ radiusTangentBound index}
  {radiusDisplacement :
    ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step index)
    x -
    Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
    index) y) ^ 2 ≤
    radiusDisplacementBound index * (x - y) ^ 2}
  {radiusRemainder :
    ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step index)
    x -
    Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
    index) y -
    Cell.Oriented.radiusTangent radiusNumerator radiusDenominator radiusNumeratorDerivative
    radiusDenominatorDerivative radiusFactor
    (word.step index) y * (x - y)) ^ 2 ≤ radiusRemainderBound index * (x - y) ^ 4}
  {radiusEndpointInterval :
    Partition.Interval}
  {radiusEndpointFirst :
    radiusEndpointInterval.start =
    Quotient.normalize radiusNumerator radiusDenominator Primitive.unitInterval (-radiusLowerValue)
    radiusFactor first.1}
  {radiusEndpointLast :
    radiusEndpointInterval.finish =
    Quotient.normalize radiusNumerator radiusDenominator Primitive.unitInterval (-radiusLowerValue)
    radiusFactor (Word.Oriented.terminal word).1}
  {radiusEndpointInside :
    ∀ time, 0 ≤ time → time ≤ 1 →
    0 ≤ Partition.Affine.sourceParameter radiusEndpointInterval time ∧
    Partition.Affine.sourceParameter radiusEndpointInterval time ≤ 1}
  {radiusEndpointLower :
    Rational}
  {radiusEndpointUpper :
    Rational}
  {radiusEndpointBound :
    Rational}
  {radiusEndpointSource :
    RefinementProgram.AffineSource radiusExpression radiusEndpointInterval
    radiusEndpointLower radiusEndpointUpper radiusEndpointBound}
  {radiusReferenceCell :
    Nat → CellModel}
  {radiusReferenceCellOriginal :
    ∀ stage, (radiusReference.model stage).cells = [radiusReferenceCell stage]}
  {radiusActual :
    ∀ stage, DensePrimitive (Primitive.displacedPolynomial (radiusReferenceCell stage))
    Primitive.unitBox}
  {radiusActualOriginal :
    ∀ stage, radiusActual stage =
    DensePrimitive.ofPolynomial (Primitive.displacedPolynomial (radiusReferenceCell stage)) Primitive.unitBox}
  {radiusEndpointGeometric :
    GeometricApproximation}
  {radiusTrace :
    GeometricApproximation}
  {radiusEndpointOutput :
    CoherentNamed}
  {radiusEndpointOriginal :
    radiusEndpointGeometric = radiusEndpointSource.program.geometric}
  {radiusEndpointOutputOriginal :
    radiusEndpointOutput = radiusEndpointSource.program.output}
  {radiusEndpointComparison :
    Equivalence.NamedEquivalent radiusEndpointOutput.name
    (PeriodMatrix.geometricNamed radiusEndpointGeometric).name}
  {radiusEndpointComparisonOriginal :
    radiusEndpointComparison =
    Comparison.output_equivalent_geometric_ofObservations
    radiusEndpointSource.program radiusEndpointOutput radiusEndpointGeometric radiusEndpointOutputOriginal
    radiusEndpointOriginal}
  {radiusTraceOriginal :
    radiusTrace = sourceGeometric.add sourceGeometric.conj}
  {radiusPayment :
    Rational}
  {radiusPaymentOriginal :
    radiusPayment = (word.positions.length : Rational) * Squares.coordinateSum
    (word.positions.map (fun index => 4 * (radiusTangentBound index * radiusReference.errorScale +
    4 * (Cell.Oriented.primitive (word.step index)).program.errorScale)))}
  {radiusRadiusCompared :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed radiusTrace).name radiusEndpointOutput.name}
  {radiusRadiusComparedOriginal :
    radiusRadiusCompared =
    radius_interval_outputs_ofObservations word radiusConjugated radiusRadius radiusNumerator radiusDenominator
    radiusNumeratorDerivative radiusDenominatorDerivative radiusNumeratorOriginal radiusDenominatorOriginal
    radiusNumeratorDerivativeOriginal radiusDenominatorDerivativeOriginal radiusLowerValue radiusUpperValue
    radiusFactor radiusOrdered radiusFactorOriginal
    radiusExpression radiusReferenceLower radiusReferenceUpper radiusReferenceBound radiusReferenceBounds
    radiusReference radiusReferenceOriginal radiusKernel
    radiusSingletons radiusInside radiusTangentBound radiusDisplacementBound radiusRemainderBound
    radiusTangent_le radiusDisplacement radiusRemainder
    radiusEndpointInterval radiusEndpointFirst radiusEndpointLast radiusEndpointInside radiusEndpointLower
    radiusEndpointUpper radiusEndpointBound
    radiusEndpointSource
    radiusReferenceCell radiusReferenceCellOriginal radiusActual radiusActualOriginal path pathOriginal integral
    sourceGeometric radiusEndpointGeometric radiusTrace radiusEndpointOutput sourceOriginal sourceComparison
    comparisonOriginal
    radiusEndpointOriginal radiusEndpointOutputOriginal radiusEndpointComparison
    radiusEndpointComparisonOriginal radiusTraceOriginal
    radiusPayment radiusPaymentOriginal}
  {radiusReferenceCoefficient :
    radiusExpression = intervalCoefficient radiusLowerValue radiusUpperValue}
  {radiusFirstNorm :
    Rational}
  {radiusLastNorm :
    Rational}
  {radiusFirstNormOriginal :
    radiusFirstNorm = Gaussian.Norm.Basic.normSq (curve.point first.1)}
  {radiusLastNormOriginal :
    radiusLastNorm = Gaussian.Norm.Basic.normSq (curve.point
    (Word.Oriented.terminal word).1)}
  {radiusFirstDefined :
    curve.denominatorAt first.1 ≠ 0}
  {radiusLastDefined :
    curve.denominatorAt (Word.Oriented.terminal word).1 ≠ 0}
  {radiusFirstPositive :
    0 < radiusFirstNorm}
  {radiusLastPositive :
    0 < radiusLastNorm}
  {radiusPhysical :
    IntervalSource.Observed radiusFirstNorm radiusLastNorm radiusFirstPositive
    radiusLastPositive}
  {radiusTraceOutput :
    CoherentNamed}
  {radiusDifference :
    CoherentNamed}
  {radiusTraceOutputOriginal :
    radiusTraceOutput = PeriodMatrix.geometricNamed radiusTrace}
  {radiusDifferenceOriginal :
    radiusDifference = CoherentNamed.add
    (Positive.Coherent.positiveLog (Named.exact (coordinate radiusLastNorm)) (PositiveReal.exact radiusLastNorm
    radiusLastPositive))
    (CoherentNamed.neg (Positive.Coherent.positiveLog
    (Named.exact (coordinate radiusFirstNorm)) (PositiveReal.exact radiusFirstNorm radiusFirstPositive)))}
  {radiusPhysicalCompared :
    NamedEquivalent (IntervalSource.Observed.output radiusPhysical).name
    radiusDifference.name}
  {radiusPhysicalComparedOriginal :
    HEq radiusPhysicalCompared
    (IntervalSource.Observed.positive_interval_output_equivalent
    unitCalibration unitPeriodName unitPeriodOriginal unitRow unitRowOriginal
    radiusFirstNorm radiusLastNorm radiusFirstPositive radiusLastPositive radiusPhysical)}
  {radiusEndpointCompared :
    NamedEquivalent radiusEndpointOutput.name radiusDifference.name}
  {radiusEndpointComparedOriginal :
    HEq radiusEndpointCompared
    (radius_positive_endpoint_ofObservations
    (unitCalibration := unitCalibration) (unitPeriodName := unitPeriodName)
    (unitPeriodOriginal := unitPeriodOriginal) (unitRow := unitRow) (unitRowOriginal := unitRowOriginal)
    word radiusNumerator radiusDenominator radiusNumeratorOriginal radiusDenominatorOriginal radiusLowerValue
    radiusUpperValue radiusFactor radiusOrdered
    radiusFactorOriginal radiusExpression radiusReferenceLower radiusReferenceUpper radiusReferenceBound
    radiusReferenceBounds radiusReferenceCoefficient
    radiusEndpointInterval radiusEndpointFirst radiusEndpointLast radiusEndpointInside radiusEndpointLower
    radiusEndpointUpper radiusEndpointBound
    radiusEndpointSource
    radiusEndpointGeometric radiusEndpointOutput radiusEndpointOriginal radiusEndpointOutputOriginal
    radiusEndpointComparison
    radiusEndpointComparisonOriginal
    radiusFirstNorm radiusLastNorm radiusFirstNormOriginal radiusLastNormOriginal radiusFirstDefined
    radiusLastDefined radiusFirstPositive radiusLastPositive
    radiusPhysical radiusDifference radiusDifferenceOriginal radiusPhysicalCompared
    radiusPhysicalComparedOriginal)}
  {radiusPair :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
    Equivalence.NamedEquivalent radiusTraceOutput.name radiusDifference.name}
  {radiusPairOriginal :
    radiusPair = radius_trace_outputs_ofObservations
    (unit := unit)
    (unitUnitHead := unitUnitHead)
    (unitUnitView := unitUnitView)
    (unitUnitOriginal := unitUnitOriginal)
    (unitUnitViewOriginal := unitUnitViewOriginal)
    (unitUnitCompared := unitUnitCompared)
    (unitUnitComparedOriginal := unitUnitComparedOriginal)
    (unitReference := unitReference)
    (unitLocalProgram := unitLocalProgram)
    (unitFirst := unitFirst)
    (unitSecond := unitSecond)
    (unitThird := unitThird)
    (unitReferenceAdmitted := unitReferenceAdmitted)
    (unitUnitAdmitted := unitUnitAdmitted)
    (unitReduced := unitReduced)
    (unitReducedOriginal := unitReducedOriginal)
    (unitBound := unitBound)
    (unitSourceCoordinate := unitSourceCoordinate)
    (unitLocalStages := unitLocalStages)
    (unitLocalProgramOriginal := unitLocalProgramOriginal)
    (unitThirdOriginal := unitThirdOriginal)
    (unitReferenceStages := unitReferenceStages)
    (unitMap := unitMap)
    (unitTangent := unitTangent)
    (unitInitial := unitInitial)
    (unitTerminal := unitTerminal)
    (unitInitial_eq := unitInitial_eq)
    (unitTerminal_eq := unitTerminal_eq)
    (unitInside := unitInside)
    (unitTangentBound := unitTangentBound)
    (unitDisplacementBound := unitDisplacementBound)
    (unitRemainderBound := unitRemainderBound)
    (unitTangentNonnegative := unitTangentNonnegative)
    (unitRemainderNonnegative := unitRemainderNonnegative)
    (unitTangent_le := unitTangent_le)
    (unitDisplacement := unitDisplacement)
    (unitRemainder := unitRemainder)
    (unitIntervalChain := unitIntervalChain)
    (unitMappedChain := unitMappedChain)
    (unitPayment := unitPayment)
    (unitPaymentOriginal := unitPaymentOriginal)
    (unitLocalHead := unitLocalHead)
    (unitLocalGeometric := unitLocalGeometric)
    (unitLocalHeadOriginal := unitLocalHeadOriginal)
    (unitLocalGeometricOriginal := unitLocalGeometricOriginal)
    (unitLocalCompared := unitLocalCompared)
    (unitLocalComparedOriginal := unitLocalComparedOriginal)
    (unitLocalSource := unitLocalSource)
    (unitLocalSourceOriginal := unitLocalSourceOriginal)
    (unitPrimitiveMeaning := unitPrimitiveMeaning)
    (unitPrimitiveMeaningOriginal := unitPrimitiveMeaningOriginal)
    (unitSourceMeaning := unitSourceMeaning)
    (unitSourceMeaningOriginal := unitSourceMeaningOriginal)
    (unitUnitMeaning := unitUnitMeaning)
    (unitUnitMeaningOriginal := unitUnitMeaningOriginal)
    (unitLocalMeaning := unitLocalMeaning)
    (unitLocalMeaningOriginal := unitLocalMeaningOriginal)
    (unitCalibration := unitCalibration)
    (unitPeriodName := unitPeriodName)
    (unitPeriodOriginal := unitPeriodOriginal)
    (unitRow := unitRow)
    (unitRowOriginal := unitRowOriginal) word radiusConjugated radiusRadius radiusNumerator radiusDenominator
    radiusNumeratorDerivative radiusDenominatorDerivative radiusNumeratorOriginal radiusDenominatorOriginal
    radiusNumeratorDerivativeOriginal radiusDenominatorDerivativeOriginal radiusLowerValue radiusUpperValue
    radiusFactor radiusOrdered radiusFactorOriginal radiusExpression radiusReferenceLower radiusReferenceUpper
    radiusReferenceBound radiusReferenceBounds radiusReference radiusReferenceOriginal radiusKernel
    radiusSingletons radiusInside radiusTangentBound radiusDisplacementBound radiusRemainderBound
    radiusTangent_le radiusDisplacement radiusRemainder radiusEndpointInterval radiusEndpointFirst
    radiusEndpointLast radiusEndpointInside radiusEndpointLower radiusEndpointUpper radiusEndpointBound
    radiusEndpointSource radiusReferenceCell radiusReferenceCellOriginal radiusActual radiusActualOriginal path
    pathOriginal integral sourceGeometric radiusEndpointGeometric radiusTrace radiusEndpointOutput
    sourceOriginal sourceComparison comparisonOriginal radiusEndpointOriginal radiusEndpointOutputOriginal
    radiusEndpointComparison radiusEndpointComparisonOriginal radiusTraceOriginal radiusPayment
    radiusPaymentOriginal radiusRadiusCompared radiusRadiusComparedOriginal radiusReferenceCoefficient
    radiusFirstNorm radiusLastNorm radiusFirstNormOriginal radiusLastNormOriginal radiusFirstDefined
    radiusLastDefined radiusFirstPositive radiusLastPositive radiusPhysical radiusTraceOutput radiusDifference
    radiusTraceOutputOriginal radiusDifferenceOriginal radiusPhysicalCompared radiusPhysicalComparedOriginal
    radiusEndpointCompared radiusEndpointComparedOriginal}
  {angularCompared :
    Equivalence.NamedEquivalent
    (PeriodMatrix.geometricNamed projected).name canonicalReading.name}
  {angularComparedOriginal :
    angularCompared = imaginary_canonical_output_ofObservations
    (sourceMeaning := sourceMeaning) (coverComparison := coverComparison) (coveredPair := coveredPair)
    (stageSourceComparison := stageSourceComparison) (stageRadialComparison := stageRadialComparison)
    (stageSourceController := stageSourceController) (stageRadialController := stageRadialController)
    (wholeProjected := wholeProjected) (canonicalScanner := canonicalScanner)
    (canonicalReading := canonicalReading) (canonicalReadingOriginal := canonicalReadingOriginal)
    (stageRadialFields := stageRadialFields)
    (stageSourceFields := stageSourceFields)
    (stageRadialInventory := stageRadialInventory)
    (stageChordProgramsOriginal := stageChordProgramsOriginal)
    (stageRadialProgramsOriginal := stageRadialProgramsOriginal)
    (stageRadialPhysicalOriginal := stageRadialPhysicalOriginal)
    (stageRadialBanks := stageRadialBanks)
    (stageRadialCurvesOriginal := stageRadialCurvesOriginal)
    (stagePointLastOriginal := stagePointLastOriginal)
    (stagePointFirstOriginal := stagePointFirstOriginal)
    (sourceMeaningOriginal := sourceMeaningOriginal) (coverComparisonOriginal := coverComparisonOriginal)
    (stageSourceComparisonOriginal := stageSourceComparisonOriginal)
    (stageRadialComparisonOriginal := stageRadialComparisonOriginal)
    (stageSourceControllerOriginal := stageSourceControllerOriginal)
    (stageRadialControllerOriginal := stageRadialControllerOriginal)
    (canonicalScannerOriginal := canonicalScannerOriginal)
    (coveredPairOriginal := coveredPairOriginal) (wholeProjectedOriginal := wholeProjectedOriginal)}
  {firstName :
    CoherentNamed}
  {lastName :
    CoherentNamed}
  {period :
    CoherentNamed}
  {firstPotential :
    CoherentNamed}
  {lastPotential :
    CoherentNamed}
  {reading :
    CoherentNamed}
  {firstNameOriginal :
    firstName = Positive.Coherent.positiveLog
    (Named.exact (coordinate radiusFirstNorm)) (PositiveReal.exact radiusFirstNorm radiusFirstPositive)}
  {lastNameOriginal :
    lastName = Positive.Coherent.positiveLog
    (Named.exact (coordinate radiusLastNorm)) (PositiveReal.exact radiusLastNorm radiusLastPositive)}
  {periodOriginal :
    period = CoherentNamed.mul
    (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalPeriodFold.1}
  {firstPotentialOriginal :
    firstPotential = CoherentNamed.add
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) firstName)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalFirstFold.1)}
  {lastPotentialOriginal :
    lastPotential = CoherentNamed.add
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) lastName)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalLastFold.1)}
  {readingOriginal :
    reading = CoherentNamed.add
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) radiusDifference)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalReading)}
  {traceCompared :
    Equivalence.NamedEquivalent
    (PeriodMatrix.geometricNamed radiusTrace).name radiusDifference.name}
  {traceComparedOriginal :
    traceCompared = Eq.ndrec
    (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent value.name radiusDifference.name)
    radiusPair.2 radiusTraceOutputOriginal}
  {reconstruction :
    Equivalence.NamedEquivalent integral.output.name reading.name}
  {reconstructionOriginal :
    reconstruction = Geometric.Coherent.Comparison.coherentFromParts_ofObservations
    integral.output radiusDifference canonicalReading reading sourceGeometric radiusTrace projected
    radiusTraceOriginal projectionOriginal sourceComparison traceCompared angularCompared readingOriginal}
  {grouping :
    Equivalence.NamedEquivalent reading.name
    (CoherentNamed.add (Coherent.Additive.subtractName lastPotential firstPotential)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (canonicalWhole.traversal.crossings : Canonical))
    period)).name}
  {groupingOriginal :
    grouping = canonicalGrouping firstName lastName radiusDifference
    canonicalFirstFold.1 canonicalLastFold.1 canonicalReading canonicalPeriodFold.1 period firstPotential
    lastPotential reading
    canonicalWhole.traversal.crossings
    (canonicalRadiusDifference (radiusDifferenceOriginal := radiusDifferenceOriginal)
    firstNameOriginal lastNameOriginal) canonicalReadingOriginal periodOriginal
    firstPotentialOriginal lastPotentialOriginal readingOriginal}
    (actual : Endpoint.Reading integral.output firstPotential lastPotential period
      canonicalWhole.traversal.crossings)
    (actualOriginal :
      HEq actual (@Word.Oriented.radius_canonical_reading_ofObservations unit unitUnitHead unitUnitView
        unitUnitOriginal unitUnitViewOriginal unitUnitCompared unitUnitComparedOriginal unitReference
        unitLocalProgram unitFirst unitSecond unitThird unitReferenceAdmitted unitUnitAdmitted unitReduced
        unitReducedOriginal unitBound unitSourceCoordinate unitLocalStages unitLocalProgramOriginal
        unitThirdOriginal unitReferenceStages unitMap unitTangent unitInitial unitTerminal unitInitial_eq
        unitTerminal_eq unitInside unitTangentBound unitDisplacementBound unitRemainderBound unitTangentNonnegative
        unitRemainderNonnegative unitTangent_le unitDisplacement unitRemainder unitIntervalChain unitMappedChain
        unitPayment unitPaymentOriginal unitLocalHead unitLocalGeometric unitLocalHeadOriginal
        unitLocalGeometricOriginal unitLocalCompared unitLocalComparedOriginal unitLocalSource
        unitLocalSourceOriginal unitPrimitiveMeaning unitPrimitiveMeaningOriginal unitSourceMeaning
        unitSourceMeaningOriginal unitUnitMeaning unitUnitMeaningOriginal unitLocalMeaning unitLocalMeaningOriginal
        unitCalibration unitPeriodName unitPeriodOriginal unitRow unitRowOriginal curve start stop first targets
        prepared word positions positionsOriginal partials partialsOriginal raw rawOriginal defined singletons
        firstOriginal lastOriginal factor factorOriginal spanNonzero parameter tangent parameterOriginal
        tangentOriginal inside tangentBound displacementBound remainderBound tangent_le displacement remainder path
        pathOriginal integral sourceGeometric referenceGeometric projected sourceOriginal sourceComparison
        comparisonOriginal projectionOriginal interval cover leaves physical floor upper numeratorFactor bank
        referenceGeometricOriginal sourceMeaning sourceMeaningOriginal initial terminal proper reciprocal
        reciprocalOriginal normalized countOriginal normalizedOriginal coverWord coverWordOriginal leafOutput
        leafOutputOriginal leafGeometric leafGeometricOriginal coverComparison coverComparisonOriginal stageCount
        stageCurves stageIntervals stagePreparations stageImaginary stagePartials stagePartials_original stagePivots
        stageTransverses stagePivotDerivatives stageTransverseDerivatives stagePivots_original
        stageTransverses_original stagePivotDerivatives_original stageTransverseDerivatives_original stageRadii
        stageFactors stageFactors_original stageCells stageSourcePivots_original stageSourceTransverses_original
        stageFirstPoints stageLastPoints stageFirstPoints_original stageLastPoints_original stageDefined
        stageChords_original stageChordIntervals_original stageValues stageFloors stageSourceFloors_original
        stageChordFloors_original stageRadiusBounds stagePrograms stageCommon stageSourceHeads stageTargetHeads
        stageSourceHeads_original stageTargetHeads_original stageRaw stageRawOriginal stageLower stageUpper
        stageNumeratorBound stageSources stageSourceProgramsOriginal stageChords stageChordPivots
        stageChordPivotsOriginal stageChordMinimum stageChordCeiling stageChordMinimumOriginal
        stageChordCeilingOriginal stageChordExpressions stageChordExpressionsOriginal stageChordNumeratorBound
        stageChordNumeratorBoundOriginal stageChordReciprocal stageChordReciprocalOriginal stageChordScaled
        stageChordResidual stageChordScaledOriginal stageChordResidualOriginal stageChordBlock
        stageChordBlockOriginal stageChordConstructorOriginal stageCommonLower stageCommonUpper stageCommonBound
        stageCommonSources stageCommonOriginal stageVertex stagePoint stageStarts stageFinishes
        stagePointFirstOriginal stagePointLastOriginal stageRadialCurves stageRadialCurvesOriginal stageRadialWhole
        stageRadialPartitions stageRadialBanks stageRadialPhysical stageRadialPhysicalOriginal stageRadialPrograms
        stageRadialProgramsOriginal stageChordPrograms stageChordProgramsOriginal stageWord stageChordOutput
        stageRadialOutput stageSourceOutputOriginal stageChordOutputOriginal stageRadialOccurrences
        stageRadialInventory stageRadialOutputOriginal stageChordHeads stageChordHeadsOriginal stageRadialHeads
        stageRadialHeadsOriginal stageRadialRows stageRadialRowsOriginal stageChordGeometric stageRadialGeometric
        stageChordGeometricOriginal stageRadialGeometricOriginal stageRadialComparison stageRadialComparisonOriginal
        stageSourceComparison stageSourceGeometric stageSourceGeometricOriginal stageSourceChordGeometricOriginal
        stageSourceComparisonOriginal stageSourceFields stageSourceController stageSourceControllerOriginal
        stageRadialFields stageRadialController stageRadialControllerOriginal canonicalChords canonicalWhole
        canonicalIntervalOriginal canonicalCoverOriginal canonicalDomain canonicalFirstPoint canonicalLastPoint
        canonicalFirstPointOriginal canonicalLastPointOriginal canonicalFirstDefined canonicalLastDefined
        canonicalPartitions canonicalRadial canonicalMatrices canonicalRestricted canonicalMinimum
        canonicalMatrixOriginal canonicalRestrictedOriginal canonicalMinimumOriginal canonicalPhysicalRows
        canonicalPhysicalOriginal canonicalProjectedRows canonicalPrograms canonicalProgramsOriginal canonicalWord
        canonicalWordOriginal canonicalSource canonicalPeriod canonicalPeriodOriginal canonicalOccurrences
        canonicalOccurrencesOriginal canonicalGeometricOriginal canonicalInitial canonicalTerminal canonicalFirstRaw
        canonicalLastRaw canonicalPeriodFold canonicalFirstFold canonicalLastFold canonicalFirstRawOriginal
        canonicalLastRawOriginal canonicalPeriodGeometricOriginal canonicalFirstFoldOriginal
        canonicalLastFoldOriginal canonicalHeads canonicalHeadsOriginal canonicalQuarters canonicalQuartersOriginal
        canonicalInitialOutput canonicalTerminalOutput canonicalInitialOutputOriginal
        canonicalTerminalOutputOriginal canonicalSourceOutputOriginal canonicalFirstRawOutput canonicalLastRawOutput
        canonicalPeriodOutputOriginal canonicalController canonicalControllerOriginal canonicalReading
        canonicalReadingOriginal canonicalScanner canonicalScannerOriginal coveredPair coveredPairOriginal
        wholeProjected wholeProjectedOriginal radiusConjugated radiusRadius radiusNumerator radiusDenominator
        radiusNumeratorDerivative radiusDenominatorDerivative radiusNumeratorOriginal radiusDenominatorOriginal
        radiusNumeratorDerivativeOriginal radiusDenominatorDerivativeOriginal radiusLowerValue radiusUpperValue
        radiusFactor radiusOrdered radiusFactorOriginal radiusExpression radiusReferenceLower radiusReferenceUpper
        radiusReferenceBound radiusReferenceBounds radiusReference radiusReferenceOriginal radiusKernel
        radiusSingletons radiusInside radiusTangentBound radiusDisplacementBound radiusRemainderBound
        radiusTangent_le radiusDisplacement radiusRemainder radiusEndpointInterval radiusEndpointFirst
        radiusEndpointLast radiusEndpointInside radiusEndpointLower radiusEndpointUpper radiusEndpointBound
        radiusEndpointSource radiusReferenceCell radiusReferenceCellOriginal radiusActual radiusActualOriginal
        radiusEndpointGeometric radiusTrace radiusEndpointOutput radiusEndpointOriginal radiusEndpointOutputOriginal
        radiusEndpointComparison radiusEndpointComparisonOriginal radiusTraceOriginal radiusPayment
        radiusPaymentOriginal radiusRadiusCompared radiusRadiusComparedOriginal radiusReferenceCoefficient
        radiusFirstNorm radiusLastNorm radiusFirstNormOriginal radiusLastNormOriginal radiusFirstDefined
        radiusLastDefined radiusFirstPositive radiusLastPositive radiusPhysical radiusTraceOutput radiusDifference
        radiusTraceOutputOriginal radiusDifferenceOriginal radiusPhysicalCompared radiusPhysicalComparedOriginal
        radiusEndpointCompared radiusEndpointComparedOriginal radiusPair radiusPairOriginal angularCompared
        angularComparedOriginal firstName lastName period firstPotential lastPotential reading firstNameOriginal
        lastNameOriginal periodOriginal firstPotentialOriginal lastPotentialOriginal readingOriginal traceCompared
        traceComparedOriginal reconstruction reconstructionOriginal grouping groupingOriginal)) :
    SourceReading.Original integral firstPotential lastPotential period canonicalWhole.traversal.crossings actual :=
    @SourceReading.Witness.word unit unitUnitHead unitUnitView unitUnitOriginal unitUnitViewOriginal unitUnitCompared
      unitUnitComparedOriginal unitReference unitLocalProgram unitFirst unitSecond unitThird unitReferenceAdmitted
      unitUnitAdmitted unitReduced unitReducedOriginal unitBound unitSourceCoordinate unitLocalStages
      unitLocalProgramOriginal unitThirdOriginal unitReferenceStages unitMap unitTangent unitInitial unitTerminal
      unitInitial_eq unitTerminal_eq unitInside unitTangentBound unitDisplacementBound unitRemainderBound
      unitTangentNonnegative unitRemainderNonnegative unitTangent_le unitDisplacement unitRemainder
      unitIntervalChain unitMappedChain unitPayment unitPaymentOriginal unitLocalHead unitLocalGeometric
      unitLocalHeadOriginal unitLocalGeometricOriginal unitLocalCompared unitLocalComparedOriginal unitLocalSource
      unitLocalSourceOriginal unitPrimitiveMeaning unitPrimitiveMeaningOriginal unitSourceMeaning
      unitSourceMeaningOriginal unitUnitMeaning unitUnitMeaningOriginal unitLocalMeaning unitLocalMeaningOriginal
      unitCalibration unitPeriodName unitPeriodOriginal unitRow unitRowOriginal curve start stop first targets
      prepared word positions positionsOriginal partials partialsOriginal raw rawOriginal defined singletons
      firstOriginal lastOriginal factor factorOriginal spanNonzero parameter tangent parameterOriginal
      tangentOriginal inside tangentBound displacementBound remainderBound tangent_le displacement remainder path
      pathOriginal integral sourceGeometric referenceGeometric projected sourceOriginal sourceComparison
      comparisonOriginal projectionOriginal interval cover leaves physical floor upper numeratorFactor bank
      referenceGeometricOriginal sourceMeaning sourceMeaningOriginal initial terminal proper reciprocal
      reciprocalOriginal normalized countOriginal normalizedOriginal coverWord coverWordOriginal leafOutput
      leafOutputOriginal leafGeometric leafGeometricOriginal coverComparison coverComparisonOriginal stageCount
      stageCurves stageIntervals stagePreparations stageImaginary stagePartials stagePartials_original stagePivots
      stageTransverses stagePivotDerivatives stageTransverseDerivatives stagePivots_original
      stageTransverses_original stagePivotDerivatives_original stageTransverseDerivatives_original stageRadii
      stageFactors stageFactors_original stageCells stageSourcePivots_original stageSourceTransverses_original
      stageFirstPoints stageLastPoints stageFirstPoints_original stageLastPoints_original stageDefined
      stageChords_original stageChordIntervals_original stageValues stageFloors stageSourceFloors_original
      stageChordFloors_original stageRadiusBounds stagePrograms stageCommon stageSourceHeads stageTargetHeads
      stageSourceHeads_original stageTargetHeads_original stageRaw stageRawOriginal stageLower stageUpper
      stageNumeratorBound stageSources stageSourceProgramsOriginal stageChords stageChordPivots
      stageChordPivotsOriginal stageChordMinimum stageChordCeiling stageChordMinimumOriginal
      stageChordCeilingOriginal stageChordExpressions stageChordExpressionsOriginal stageChordNumeratorBound
      stageChordNumeratorBoundOriginal stageChordReciprocal stageChordReciprocalOriginal stageChordScaled
      stageChordResidual stageChordScaledOriginal stageChordResidualOriginal stageChordBlock stageChordBlockOriginal
      stageChordConstructorOriginal stageCommonLower stageCommonUpper stageCommonBound stageCommonSources
      stageCommonOriginal stageVertex stagePoint stageStarts stageFinishes stagePointFirstOriginal
      stagePointLastOriginal stageRadialCurves stageRadialCurvesOriginal stageRadialWhole stageRadialPartitions
      stageRadialBanks stageRadialPhysical stageRadialPhysicalOriginal stageRadialPrograms
      stageRadialProgramsOriginal stageChordPrograms stageChordProgramsOriginal stageWord stageChordOutput
      stageRadialOutput stageSourceOutputOriginal stageChordOutputOriginal stageRadialOccurrences
      stageRadialInventory stageRadialOutputOriginal stageChordHeads stageChordHeadsOriginal stageRadialHeads
      stageRadialHeadsOriginal stageRadialRows stageRadialRowsOriginal stageChordGeometric stageRadialGeometric
      stageChordGeometricOriginal stageRadialGeometricOriginal stageRadialComparison stageRadialComparisonOriginal
      stageSourceComparison stageSourceGeometric stageSourceGeometricOriginal stageSourceChordGeometricOriginal
      stageSourceComparisonOriginal stageSourceFields stageSourceController stageSourceControllerOriginal
      stageRadialFields stageRadialController stageRadialControllerOriginal canonicalChords canonicalWhole
      canonicalIntervalOriginal canonicalCoverOriginal canonicalDomain canonicalFirstPoint canonicalLastPoint
      canonicalFirstPointOriginal canonicalLastPointOriginal canonicalFirstDefined canonicalLastDefined
      canonicalPartitions canonicalRadial canonicalMatrices canonicalRestricted canonicalMinimum
      canonicalMatrixOriginal canonicalRestrictedOriginal canonicalMinimumOriginal canonicalPhysicalRows
      canonicalPhysicalOriginal canonicalProjectedRows canonicalPrograms canonicalProgramsOriginal canonicalWord
      canonicalWordOriginal canonicalSource canonicalPeriod canonicalPeriodOriginal canonicalOccurrences
      canonicalOccurrencesOriginal canonicalGeometricOriginal canonicalInitial canonicalTerminal canonicalFirstRaw
      canonicalLastRaw canonicalPeriodFold canonicalFirstFold canonicalLastFold canonicalFirstRawOriginal
      canonicalLastRawOriginal canonicalPeriodGeometricOriginal canonicalFirstFoldOriginal canonicalLastFoldOriginal
      canonicalHeads canonicalHeadsOriginal canonicalQuarters canonicalQuartersOriginal canonicalInitialOutput
      canonicalTerminalOutput canonicalInitialOutputOriginal canonicalTerminalOutputOriginal
      canonicalSourceOutputOriginal canonicalFirstRawOutput canonicalLastRawOutput canonicalPeriodOutputOriginal
      canonicalController canonicalControllerOriginal canonicalReading canonicalReadingOriginal canonicalScanner
      canonicalScannerOriginal coveredPair coveredPairOriginal wholeProjected wholeProjectedOriginal
      radiusConjugated radiusRadius radiusNumerator radiusDenominator radiusNumeratorDerivative
      radiusDenominatorDerivative radiusNumeratorOriginal radiusDenominatorOriginal
      radiusNumeratorDerivativeOriginal radiusDenominatorDerivativeOriginal radiusLowerValue radiusUpperValue
      radiusFactor radiusOrdered radiusFactorOriginal radiusExpression radiusReferenceLower radiusReferenceUpper
      radiusReferenceBound radiusReferenceBounds radiusReference radiusReferenceOriginal radiusKernel
      radiusSingletons radiusInside radiusTangentBound radiusDisplacementBound radiusRemainderBound radiusTangent_le
      radiusDisplacement radiusRemainder radiusEndpointInterval radiusEndpointFirst radiusEndpointLast
      radiusEndpointInside radiusEndpointLower radiusEndpointUpper radiusEndpointBound radiusEndpointSource
      radiusReferenceCell radiusReferenceCellOriginal radiusActual radiusActualOriginal radiusEndpointGeometric
      radiusTrace radiusEndpointOutput radiusEndpointOriginal radiusEndpointOutputOriginal radiusEndpointComparison
      radiusEndpointComparisonOriginal radiusTraceOriginal radiusPayment radiusPaymentOriginal radiusRadiusCompared
      radiusRadiusComparedOriginal radiusReferenceCoefficient radiusFirstNorm radiusLastNorm radiusFirstNormOriginal
      radiusLastNormOriginal radiusFirstDefined radiusLastDefined radiusFirstPositive radiusLastPositive
      radiusPhysical radiusTraceOutput radiusDifference radiusTraceOutputOriginal radiusDifferenceOriginal
      radiusPhysicalCompared radiusPhysicalComparedOriginal radiusEndpointCompared radiusEndpointComparedOriginal
      radiusPair radiusPairOriginal angularCompared angularComparedOriginal firstName lastName period firstPotential
      lastPotential reading firstNameOriginal lastNameOriginal periodOriginal firstPotentialOriginal
      lastPotentialOriginal readingOriginal traceCompared traceComparedOriginal reconstruction
      reconstructionOriginal grouping groupingOriginal actual actualOriginal

end WordSource

section LoopFactory

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Data.Gaussian

variable
  {diamond :
    Line.Radial.Diamond.Source 1}
  {seed :
    Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)}
  {loop :
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) ×
    PrimitivePath seed.output terminal.output}
  {loopOriginal :
    loop = Circle.Logarithm.unitLoop seed}
  {programs :
    List RefinementProgram}
  {programsOriginal :
    programs = loop.2.programs}
  {integral :
    PrimitivePath.Integral loop.2}
  {firstDifferential :
    RationalCurve.Differential (Circle.circle 1)}
  {secondDifferential :
    RationalCurve.Differential (Circle.circle Gaussian.Constants.imaginaryUnit)}
  {thirdDifferential :
    RationalCurve.Differential (Circle.circle (-1))}
  {fourthDifferential :
    RationalCurve.Differential (Circle.circle (-Gaussian.Constants.imaginaryUnit))}
  {kernelProgram :
    RefinementProgram}
  {kernelAdmitted :
    kernelProgram.Admits (fun time => Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time))}
  {kernels :
    List RefinementProgram}
  {scaledPrograms :
    List RefinementProgram}
  {kernelsOriginal :
    kernels = [kernelProgram, kernelProgram, kernelProgram, kernelProgram]}
  {scaledOriginal :
    scaledPrograms = (Circle.Logarithm.unitLoop seed).2.programs.map
    (fun program => program.scale (⟨0, -1⟩ : Canonical))}
  {diamondObservations :
    VectorData CoherentNamed 4}
  {kernelObservations :
    VectorData CoherentNamed kernels.length}
  {observations :
    VectorData CoherentNamed scaledPrograms.length}
  {diamondObservationsOriginal :
    ∀ index : Quadrant,
    diamondObservations index = (diamond.programs index).output}
  {kernelObservationsOriginal :
    ∀ index : Fin kernels.length,
    kernelObservations index = (kernels[index.val]'index.isLt).output}
  {observationsOriginal :
    ∀ index : Fin scaledPrograms.length,
    observations index = (scaledPrograms[index.val]'index.isLt).output}
  {diamondOutput :
    CoherentNamed}
  {kernelOutput :
    CoherentNamed}
  {scaledOutput :
    CoherentNamed}
  {kernelGeometric :
    GeometricApproximation}
  {scaledGeometric :
    GeometricApproximation}
  {diamondOriginal :
    diamondOutput = RefinementProgram.outputSum diamond.word}
  {kernelOriginal :
    kernelOutput = RefinementProgram.outputSum kernels}
  {outputOriginal :
    scaledOutput = RefinementProgram.outputSum scaledPrograms}
  {kernelGeometricOriginal :
    kernelGeometric = RefinementProgram.geometricSum kernels}
  {scaledGeometricOriginal :
    scaledGeometric = RefinementProgram.geometricSum scaledPrograms}
  {unscaledGeometric :
    GeometricApproximation}
  {unscaledGeometricOriginal :
    unscaledGeometric = RefinementProgram.geometricSum programs}
  {comparison :
    RefinementProgram.OutputSumComparison scaledPrograms diamond.word}
  {comparisonOriginal :
    comparison = Circle.Logarithm.unitLoop_diamond_compare diamond seed firstDifferential secondDifferential
    thirdDifferential fourthDifferential kernelProgram kernelAdmitted kernels scaledPrograms kernelsOriginal
    scaledOriginal diamondObservations kernelObservations observations diamondObservationsOriginal
    kernelObservationsOriginal observationsOriginal diamondOutput kernelOutput scaledOutput kernelGeometric
    scaledGeometric diamondOriginal kernelOriginal outputOriginal kernelGeometricOriginal
    scaledGeometricOriginal}
  {scaling :
    Equivalence.NamedEquivalent scaledOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical))
    (primitiveDifference seed.output loop.1.output)).name}
  {scalingOriginal :
    scaling = integral.scaledComparison programs programsOriginal (⟨0, -1⟩ : Canonical)
    scaledPrograms (scaledOriginal.trans (congrArg (fun word : List RefinementProgram =>
    word.map (fun program => program.scale (⟨0, -1⟩ : Canonical)))
    (programsOriginal.trans (congrArg (fun actual => actual.2.programs) loopOriginal)).symm))
    observations observationsOriginal scaledOutput unscaledGeometric scaledGeometric
    outputOriginal unscaledGeometricOriginal scaledGeometricOriginal}
  {increment :
    CoherentNamed}
  {incrementOriginal :
    increment = primitiveDifference seed.output loop.1.output}
  {result :
    CoherentNamed}
  {resultOriginal :
    result = CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
    diamondOutput}
  {firstPrepared :
    Turning.Prepared (Circle.circle 1) 0 1}
  {secondPrepared :
    Turning.Prepared (Circle.circle Gaussian.Constants.imaginaryUnit) 0 1}
  {thirdPrepared :
    Turning.Prepared (Circle.circle (-1)) 0 1}
  {fourthPrepared :
    Turning.Prepared (Circle.circle (-Gaussian.Constants.imaginaryUnit)) 0 1}
  {firstReduction :
    Turning.Reduction firstPrepared Circle.kernel 1}
  {secondReduction :
    Turning.Reduction secondPrepared Circle.kernel 1}
  {thirdReduction :
    Turning.Reduction thirdPrepared Circle.kernel 1}
  {fourthReduction :
    Turning.Reduction fourthPrepared Circle.kernel 1}

/-- Certify the supplied loop reading by its genuine original period and independent four-quarter factories. -/
theorem SourceReading.Original.ofUnitLoop
    (sourceCompared : NamedEquivalent integral.output.name result.name)
    (sourceComparedOriginal : sourceCompared =
      Circle.Logarithm.unitLoop_period_ofComparisons diamond seed loop loopOriginal programs programsOriginal
        integral firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram
        kernelAdmitted kernels scaledPrograms kernelsOriginal scaledOriginal diamondObservations kernelObservations
        observations diamondObservationsOriginal kernelObservationsOriginal observationsOriginal diamondOutput
        kernelOutput scaledOutput kernelGeometric scaledGeometric diamondOriginal kernelOriginal outputOriginal
        kernelGeometricOriginal scaledGeometricOriginal unscaledGeometric unscaledGeometricOriginal comparison
        comparisonOriginal scaling scalingOriginal increment incrementOriginal result resultOriginal)
    (anchor : CoherentNamed)
    (actual : Endpoint.Reading integral.output anchor anchor result
      ((firstReduction.1.traversal.crossings + secondReduction.1.traversal.crossings) +
        (thirdReduction.1.traversal.crossings + fourthReduction.1.traversal.crossings)))
    (actualOriginal : actual =
      @SourceReading.unitLoop_ofComparisons diamond seed loop loopOriginal programs programsOriginal integral
        firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram kernelAdmitted
        kernels scaledPrograms kernelsOriginal scaledOriginal diamondObservations kernelObservations observations
        diamondObservationsOriginal kernelObservationsOriginal observationsOriginal diamondOutput kernelOutput
        scaledOutput kernelGeometric scaledGeometric diamondOriginal kernelOriginal outputOriginal
        kernelGeometricOriginal scaledGeometricOriginal unscaledGeometric unscaledGeometricOriginal comparison
        comparisonOriginal scaling scalingOriginal increment incrementOriginal result resultOriginal firstPrepared
        secondPrepared thirdPrepared fourthPrepared firstReduction secondReduction thirdReduction fourthReduction
        sourceCompared sourceComparedOriginal anchor) :
    SourceReading.Original integral anchor anchor result
      ((firstReduction.1.traversal.crossings + secondReduction.1.traversal.crossings) +
        (thirdReduction.1.traversal.crossings + fourthReduction.1.traversal.crossings)) actual :=
    @SourceReading.Witness.unitLoop diamond seed loop loopOriginal programs programsOriginal integral firstDifferential
      secondDifferential thirdDifferential fourthDifferential kernelProgram kernelAdmitted kernels scaledPrograms
      kernelsOriginal scaledOriginal diamondObservations kernelObservations observations diamondObservationsOriginal
      kernelObservationsOriginal observationsOriginal diamondOutput kernelOutput scaledOutput kernelGeometric
      scaledGeometric diamondOriginal kernelOriginal outputOriginal kernelGeometricOriginal scaledGeometricOriginal
      unscaledGeometric unscaledGeometricOriginal comparison comparisonOriginal scaling scalingOriginal increment
      incrementOriginal result resultOriginal firstPrepared secondPrepared thirdPrepared fourthPrepared
      firstReduction secondReduction thirdReduction fourthReduction sourceCompared sourceComparedOriginal anchor
      actual actualOriginal

end LoopFactory

end SourceReadings

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

end
