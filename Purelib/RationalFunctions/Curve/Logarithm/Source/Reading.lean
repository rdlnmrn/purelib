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
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.Name (Calibration)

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
  unit.program unitHead unitView unitOriginal unitViewOriginal}

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.Name
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rat.Logarithm
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Gaussian.Coherent.Additive (equivalent_neg_of_add_zero coherentNeg_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

variable {calibrationContext : Calibration.Context unit.program unitHead unitView unitOriginal
  unitViewOriginal unitCompared unitComparedOriginal}
variable (calibration : Calibration calibrationContext)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = Dyadic.Name.logTwo)
    (row : NamedEquivalent unitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) periodName).name)
    (rowOriginal : row = Calibration.unitReading calibration periodName periodOriginal)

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
    (firstPoint : firstBranch.time = 1) (lastPoint : (Word.Oriented.terminal word).time = value)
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
    (source_eq : source.time = start) (terminal_eq : (terminal word).time = stop)
    (stationary : source.time = (terminal word).time) : comparison.traversal.crossings = 0 := by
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
    (source : BranchAt curve) (included : curve.point source.time ≠ 0)
    {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational))
    (source_eq : source.time = start) (terminal_eq : source.time = stop) :
    comparison.traversal.crossings = 0 :=
  stationary_crossings (.nil source included : Word differential source []) prepared comparison
    source_eq terminal_eq rfl

end Word

/-- The empty original primitive path compares its saved output with a zero increment.

The supplied Integral keeps its actual empty programme and output cache.
The same potential appears at both ends, and the period term is zero.
-/
def SourceReading.emptyComparison {curve : RationalCurve} {differential : Differential curve}
    (source : BranchAt curve) (included : curve.point source.time ≠ 0)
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
    (source : BranchAt curve) (included : curve.point source.time ≠ 0)
    (integral : PrimitivePath.Integral (Word.primitive (.nil source included : Word differential source [])))
    (potential period : CoherentNamed) {start stop : Rational} (prepared : Prepared curve start stop)
    (scan : Turn.Path.Winding.Comparison prepared.edge (1 : Rational))
    (source_eq : source.time = start) (terminal_eq : source.time = stop) :
    Endpoint.Reading integral.output potential potential period scan.traversal.crossings :=
  Eq.ndrec (motive := fun count : Int => Endpoint.Reading integral.output potential potential period count)
    (SourceReading.emptyComparison source included integral potential period)
    (Word.nil_crossings (differential := differential) source included prepared scan source_eq terminal_eq).symm

set_option genInjectivity false in
/-- Retained witness bundle `StationaryWordWitness`. -/
private structure StationaryWordWitness where
  /-- Retained witness component `curve`. -/
  curve : RationalCurve
  /-- Retained witness component `differential`. -/
  differential : Differential curve
  /-- Retained witness component `source`. -/
  source : BranchAt curve
  /-- Retained witness component `targets`. -/
  targets : List (BranchAt curve)
  /-- Retained witness component `word`. -/
  word : Oriented differential source targets
  /-- Retained witness component `same`. -/
  same : ∀ index, (word.sourceIndex index).time = (word.targetIndex index).time
  /-- Retained witness component `start`. -/
  start : Rational
  /-- Retained witness component `stop`. -/
  stop : Rational
  /-- Retained witness component `prepared`. -/
  prepared : Prepared curve start stop

set_option genInjectivity false in
/-- Retained witness bundle `StationaryScanWitness`. -/
private structure StationaryScanWitness (wordData : StationaryWordWitness) where
  /-- Retained witness component `scan`. -/
  scan : Turn.Path.Winding.Comparison wordData.prepared.edge 1
  /-- Retained witness component `source_eq`. -/
  source_eq : wordData.source.time = wordData.start
  /-- Retained witness component `terminal_eq`. -/
  terminal_eq : (terminal wordData.word).time = wordData.stop
  /-- Retained witness component `differential_eq`. -/
  differential_eq : wordData.prepared.differential = wordData.differential
  /-- Retained witness component `canonical`. -/
  canonical : Source 1
  /-- Retained witness component `period`. -/
  period : Program Source.periodOperations
  /-- Retained witness component `periodOriginal`. -/
  period_eq : period = canonical.periodProgram
  /-- Retained witness component `periodFold`. -/
  periodFold : CoherentNamed × Geometric.GeometricApproximation
  /-- Retained witness component `periodGeometricOriginal`. -/
  periodGeometric_eq : periodFold.2 = RefinementProgram.geometricSum canonical.word

set_option genInjectivity false in
/-- Retained witness bundle `StationaryEntryWitness`. -/
private structure StationaryEntryWitness (wordData : StationaryWordWitness) (scanData : StationaryScanWitness
    wordData) where
  /-- Retained witness component `first`. -/
  obs : Source.Endpoint.Observation scanData.canonical scanData.periodFold scanData.scan.traversal.initial.direction
  /-- Retained witness component `firstCompared`. -/
  compared : NamedEquivalent obs.fold.1.name (PeriodMatrix.geometricNamed obs.fold.2).name
  /-- Retained witness component `firstPositive`. -/
  positive : 0 < Gaussian.Norm.Basic.normSq (wordData.curve.point wordData.source.time)
  /-- Retained witness component `firstPotential`. -/
  potential : CoherentNamed
  /-- Retained witness component `firstOriginal`. -/
  potential_eq : potential = CoherentNamed.add (CoherentNamed.mul (CoherentNamed.Coherence.exact
    Gaussian.Constants.half) (Positive.Coherent.positiveLog (Named.exact (coordinate (Gaussian.Norm.Basic.normSq
    (wordData.curve.point wordData.source.time)))) (PositiveReal.exact _ positive))) (CoherentNamed.mul
    (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) obs.fold.1)

set_option genInjectivity false in
/-- Retained witness bundle `StationaryExitWitness`. -/
private structure StationaryExitWitness (wordData : StationaryWordWitness) (scanData : StationaryScanWitness
    wordData) where
  /-- Retained witness component `last`. -/
  obs : Source.Endpoint.Observation scanData.canonical scanData.periodFold
    scanData.scan.traversal.terminal.direction
  /-- Retained witness component `lastCompared`. -/
  compared : NamedEquivalent obs.fold.1.name (PeriodMatrix.geometricNamed obs.fold.2).name
  /-- Retained witness component `lastPositive`. -/
  positive : 0 < Gaussian.Norm.Basic.normSq (wordData.curve.point (terminal wordData.word).time)
  /-- Retained witness component `lastPotential`. -/
  potential : CoherentNamed
  /-- Retained witness component `lastOriginal`. -/
  potential_eq : potential = CoherentNamed.add (CoherentNamed.mul (CoherentNamed.Coherence.exact
    Gaussian.Constants.half) (Positive.Coherent.positiveLog (Named.exact (coordinate (Gaussian.Norm.Basic.normSq
    (wordData.curve.point (terminal wordData.word).time)))) (PositiveReal.exact _ positive))) (CoherentNamed.mul
    (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) obs.fold.1)

set_option genInjectivity false in
/-- Retained witness bundle `StationaryPeriodWitness`. -/
private structure StationaryPeriodWitness (wordData : StationaryWordWitness) (scanData : StationaryScanWitness
    wordData) where
  /-- Retained witness component `integral`. -/
  integral : PrimitivePath.Integral wordData.word.primitive
  /-- Retained witness component `geometric`. -/
  geometric : Fin wordData.targets.length → Geometric.GeometricApproximation
  /-- Retained witness component `geometricOriginal`. -/
  geometric_eq : ∀ index, geometric index = (Cell.Oriented.primitive (wordData.word.step index)).program.geometric
  /-- Retained witness component `periodOutputOriginal`. -/
  periodOutput_eq : scanData.periodFold.1 = RefinementProgram.outputSum scanData.canonical.word
  /-- Retained witness component `complexPeriod`. -/
  complexPeriod : CoherentNamed
  /-- Retained witness component `periodNameOriginal`. -/
  periodName_eq : complexPeriod = CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
    scanData.periodFold.1

set_option genInjectivity false in
/-- Retained witness bundle `LoopSeedWitness`. -/
private structure LoopSeedWitness where
  /-- Retained witness component `diamond`. -/
  diamond : Line.Radial.Diamond.Source 1
  /-- Retained witness component `seed`. -/
  seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)

section

attribute [local irreducible] Purelib.Approximation.Gaussian.Logarithm.Chart.Reduction.reduced

set_option genInjectivity false in
/-- Retained witness bundle `LoopSourceWitness`. -/
private structure LoopSourceWitness (seedData : LoopSeedWitness) where
  /-- Retained witness component `loop`. -/
  loop : (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) ×
    PrimitivePath seedData.seed.output terminal.output
  /-- Retained witness component `loopOriginal`. -/
  loop_eq : loop = Circle.Logarithm.unitLoop seedData.seed
  /-- Retained witness component `programs`. -/
  programs : List RefinementProgram
  /-- Retained witness component `programsOriginal`. -/
  programs_eq : programs = loop.2.programs
  /-- Retained witness component `integral`. -/
  integral : PrimitivePath.Integral loop.2

end

set_option genInjectivity false in
/-- Retained witness bundle `LoopKernelWitness`. -/
private structure LoopKernelWitness where
  /-- Retained witness component `firstDifferential`. -/
  eastDiff : RationalCurve.Differential (Circle.circle 1)
  /-- Retained witness component `secondDifferential`. -/
  northDiff : RationalCurve.Differential (Circle.circle Gaussian.Constants.imaginaryUnit)
  /-- Retained witness component `thirdDifferential`. -/
  westDiff : RationalCurve.Differential (Circle.circle (-1))
  /-- Retained witness component `fourthDifferential`. -/
  southDiff : RationalCurve.Differential (Circle.circle (-Gaussian.Constants.imaginaryUnit))
  /-- Retained witness component `kernelProgram`. -/
  kernelProgram : RefinementProgram
  /-- Retained witness component `kernelAdmitted`. -/
  kernelAdmitted : kernelProgram.Admits (fun time => Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time))
  /-- Retained witness component `kernels`. -/
  kernels : List RefinementProgram
  /-- Retained witness component `scaledPrograms`. -/
  scaledPrograms : List RefinementProgram
  /-- Retained witness component `kernelsOriginal`. -/
  kernels_eq : kernels = [kernelProgram, kernelProgram, kernelProgram, kernelProgram]

set_option genInjectivity false in
/-- Retained witness bundle `LoopObservationWitness`. -/
private structure LoopObservationWitness (seedData : LoopSeedWitness) (sourceData : LoopSourceWitness seedData)
    (kernelData : LoopKernelWitness) where
  /-- Retained witness component `scaledOriginal`. -/
  scaled_eq : kernelData.scaledPrograms = (Circle.Logarithm.unitLoop seedData.seed).2.programs.map (fun program =>
    program.scale (⟨0, -1⟩ : Canonical))
  /-- Retained witness component `diamondObservations`. -/
  diamondObservations : VectorData CoherentNamed 4
  /-- Retained witness component `kernelObservations`. -/
  kernelObservations : VectorData CoherentNamed kernelData.kernels.length
  /-- Retained witness component `observations`. -/
  observations : VectorData CoherentNamed kernelData.scaledPrograms.length
  /-- Retained witness component `diamondObservationsOriginal`. -/
  diamondObservations_eq : ∀ index : Quadrant, diamondObservations index = (seedData.diamond.programs
    index).output
  /-- Retained witness component `kernelObservationsOriginal`. -/
  kernelObservations_eq : ∀ index : Fin kernelData.kernels.length, kernelObservations index =
    (kernelData.kernels[index.val]'index.isLt).output
  /-- Retained witness component `observationsOriginal`. -/
  observations_eq : ∀ index : Fin kernelData.scaledPrograms.length, observations index =
    (kernelData.scaledPrograms[index.val]'index.isLt).output
  /-- Retained witness component `diamondOutput`. -/
  diamondOutput : CoherentNamed
  /-- Retained witness component `kernelOutput`. -/
  kernelOutput : CoherentNamed

set_option genInjectivity false in
/-- Retained witness bundle `LoopSumWitness`. -/
private structure LoopSumWitness (seedData : LoopSeedWitness) (sourceData : LoopSourceWitness seedData)
    (kernelData : LoopKernelWitness) (obsData : LoopObservationWitness seedData sourceData kernelData) where
  /-- Retained witness component `scaledOutput`. -/
  scaledOutput : CoherentNamed
  /-- Retained witness component `kernelGeometric`. -/
  kernelGeometric : GeometricApproximation
  /-- Retained witness component `scaledGeometric`. -/
  scaledGeometric : GeometricApproximation
  /-- Retained witness component `diamondOriginal`. -/
  diamond_eq : obsData.diamondOutput = RefinementProgram.outputSum seedData.diamond.word
  /-- Retained witness component `kernelOriginal`. -/
  kernel_eq : obsData.kernelOutput = RefinementProgram.outputSum kernelData.kernels
  /-- Retained witness component `outputOriginal`. -/
  output_eq : scaledOutput = RefinementProgram.outputSum kernelData.scaledPrograms
  /-- Retained witness component `kernelGeometricOriginal`. -/
  kernelGeometric_eq : kernelGeometric = RefinementProgram.geometricSum kernelData.kernels
  /-- Retained witness component `scaledGeometricOriginal`. -/
  scaledGeometric_eq : scaledGeometric = RefinementProgram.geometricSum kernelData.scaledPrograms
  /-- Retained witness component `unscaledGeometric`. -/
  unscaledGeometric : GeometricApproximation
  /-- Retained witness component `unscaledGeometricOriginal`. -/
  unscaledGeometric_eq : unscaledGeometric = RefinementProgram.geometricSum sourceData.programs

set_option genInjectivity false in
/-- Exact provenance equalities for `LoopComparisonWitness`. -/
private structure LoopComparisonWitnessLaws (seedData : LoopSeedWitness) (sourceData : LoopSourceWitness seedData)
    (kernelData : LoopKernelWitness) (obsData : LoopObservationWitness seedData sourceData kernelData)
    (sumData : LoopSumWitness seedData sourceData kernelData obsData)
    (comparison : RefinementProgram.OutputSumComparison kernelData.scaledPrograms seedData.diamond.word)
    (scaling : Equivalence.NamedEquivalent sumData.scaledOutput.name (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (⟨0, -1⟩ : Canonical)) (primitiveDifference seedData.seed.output sourceData.loop.1.output)).name)
    (increment result : CoherentNamed) : Prop where
  /-- Retained witness component `comparisonOriginal`. -/
  comparison_eq : comparison = Circle.Logarithm.unitLoop_diamond_compare seedData.diamond seedData.seed
    kernelData.eastDiff kernelData.northDiff kernelData.westDiff kernelData.southDiff kernelData.kernelProgram
    kernelData.kernelAdmitted kernelData.kernels kernelData.scaledPrograms kernelData.kernels_eq obsData.scaled_eq
    obsData.diamondObservations obsData.kernelObservations obsData.observations obsData.diamondObservations_eq
    obsData.kernelObservations_eq obsData.observations_eq obsData.diamondOutput obsData.kernelOutput
    sumData.scaledOutput sumData.kernelGeometric sumData.scaledGeometric sumData.diamond_eq sumData.kernel_eq
    sumData.output_eq sumData.kernelGeometric_eq sumData.scaledGeometric_eq
  /-- Retained witness component `scalingOriginal`. -/
  scaling_eq : scaling = sourceData.integral.scaledComparison sourceData.programs sourceData.programs_eq (⟨0, -1⟩ :
    Canonical) kernelData.scaledPrograms (obsData.scaled_eq.trans (congrArg (fun word : List RefinementProgram =>
    word.map (fun program => program.scale (⟨0, -1⟩ : Canonical))) (sourceData.programs_eq.trans (congrArg (fun
    actual => actual.2.programs) sourceData.loop_eq)).symm)) obsData.observations obsData.observations_eq
    sumData.scaledOutput sumData.unscaledGeometric sumData.scaledGeometric sumData.output_eq
    sumData.unscaledGeometric_eq sumData.scaledGeometric_eq
  /-- Retained witness component `incrementOriginal`. -/
  increment_eq : increment = primitiveDifference seedData.seed.output sourceData.loop.1.output
  /-- Retained witness component `resultOriginal`. -/
  result_eq : result = CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
    obsData.diamondOutput

set_option genInjectivity false in
/-- Retained witness bundle `LoopComparisonWitness`. -/
private structure LoopComparisonWitness (seedData : LoopSeedWitness) (sourceData : LoopSourceWitness seedData)
    (kernelData : LoopKernelWitness) (obsData : LoopObservationWitness seedData sourceData kernelData)
    (sumData : LoopSumWitness seedData sourceData kernelData obsData) where
  /-- Retained witness component `comparison`. -/
  comparison : RefinementProgram.OutputSumComparison kernelData.scaledPrograms seedData.diamond.word
  /-- Retained witness component `scaling`. -/
  scaling : Equivalence.NamedEquivalent sumData.scaledOutput.name (CoherentNamed.mul (CoherentNamed.Coherence.exact
    (⟨0, -1⟩ : Canonical)) (primitiveDifference seedData.seed.output sourceData.loop.1.output)).name
  /-- Retained witness component `increment`. -/
  increment : CoherentNamed
  /-- Retained witness component `result`. -/
  result : CoherentNamed
  /-- Exact provenance equalities for the retained loop comparison components. -/
  laws : LoopComparisonWitnessLaws seedData sourceData kernelData obsData sumData
    comparison scaling increment result

namespace LoopComparisonWitness

/-- Retained witness component `comparisonOriginal`. -/
private theorem comparison_eq {seedData : LoopSeedWitness} {sourceData : LoopSourceWitness seedData}
    {kernelData : LoopKernelWitness} {obsData : LoopObservationWitness seedData sourceData kernelData}
    {sumData : LoopSumWitness seedData sourceData kernelData obsData}
    (data : LoopComparisonWitness seedData sourceData kernelData obsData sumData) :
    data.comparison = Circle.Logarithm.unitLoop_diamond_compare seedData.diamond seedData.seed
      kernelData.eastDiff kernelData.northDiff kernelData.westDiff kernelData.southDiff kernelData.kernelProgram
      kernelData.kernelAdmitted kernelData.kernels kernelData.scaledPrograms kernelData.kernels_eq obsData.scaled_eq
      obsData.diamondObservations obsData.kernelObservations obsData.observations obsData.diamondObservations_eq
      obsData.kernelObservations_eq obsData.observations_eq obsData.diamondOutput obsData.kernelOutput
      sumData.scaledOutput sumData.kernelGeometric sumData.scaledGeometric sumData.diamond_eq sumData.kernel_eq
      sumData.output_eq sumData.kernelGeometric_eq sumData.scaledGeometric_eq :=
  data.laws.comparison_eq

/-- Retained witness component `scalingOriginal`. -/
private theorem scaling_eq {seedData : LoopSeedWitness} {sourceData : LoopSourceWitness seedData}
    {kernelData : LoopKernelWitness} {obsData : LoopObservationWitness seedData sourceData kernelData}
    {sumData : LoopSumWitness seedData sourceData kernelData obsData}
    (data : LoopComparisonWitness seedData sourceData kernelData obsData sumData) :
    data.scaling = sourceData.integral.scaledComparison sourceData.programs sourceData.programs_eq (⟨0, -1⟩ :
      Canonical) kernelData.scaledPrograms (obsData.scaled_eq.trans (congrArg (fun word : List RefinementProgram =>
      word.map (fun program => program.scale (⟨0, -1⟩ : Canonical))) (sourceData.programs_eq.trans (congrArg (fun
      actual => actual.2.programs) sourceData.loop_eq)).symm)) obsData.observations obsData.observations_eq
      sumData.scaledOutput sumData.unscaledGeometric sumData.scaledGeometric sumData.output_eq
      sumData.unscaledGeometric_eq sumData.scaledGeometric_eq :=
  data.laws.scaling_eq

/-- Retained witness component `incrementOriginal`. -/
private theorem increment_eq {seedData : LoopSeedWitness} {sourceData : LoopSourceWitness seedData}
    {kernelData : LoopKernelWitness} {obsData : LoopObservationWitness seedData sourceData kernelData}
    {sumData : LoopSumWitness seedData sourceData kernelData obsData}
    (data : LoopComparisonWitness seedData sourceData kernelData obsData sumData) :
    data.increment = primitiveDifference seedData.seed.output sourceData.loop.1.output :=
  data.laws.increment_eq

/-- Retained witness component `resultOriginal`. -/
private theorem result_eq {seedData : LoopSeedWitness} {sourceData : LoopSourceWitness seedData}
    {kernelData : LoopKernelWitness} {obsData : LoopObservationWitness seedData sourceData kernelData}
    {sumData : LoopSumWitness seedData sourceData kernelData obsData}
    (data : LoopComparisonWitness seedData sourceData kernelData obsData sumData) :
    data.result = CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
      obsData.diamondOutput :=
  data.laws.result_eq

end LoopComparisonWitness

set_option genInjectivity false in
/-- Retained witness bundle `LoopReductionWitness`. -/
private structure LoopReductionWitness where
  /-- Retained witness component `firstPrepared`. -/
  eastPrepared : Turning.Prepared (Circle.circle 1) 0 1
  /-- Retained witness component `secondPrepared`. -/
  northPrepared : Turning.Prepared (Circle.circle Gaussian.Constants.imaginaryUnit) 0 1
  /-- Retained witness component `thirdPrepared`. -/
  westPrepared : Turning.Prepared (Circle.circle (-1)) 0 1
  /-- Retained witness component `fourthPrepared`. -/
  southPrepared : Turning.Prepared (Circle.circle (-Gaussian.Constants.imaginaryUnit)) 0 1
  /-- Retained witness component `firstReduction`. -/
  eastReduction : Turning.Reduction eastPrepared Circle.kernel 1
  /-- Retained witness component `secondReduction`. -/
  northReduction : Turning.Reduction northPrepared Circle.kernel 1
  /-- Retained witness component `thirdReduction`. -/
  westReduction : Turning.Reduction westPrepared Circle.kernel 1
  /-- Retained witness component `fourthReduction`. -/
  southReduction : Turning.Reduction southPrepared Circle.kernel 1

set_option genInjectivity false in
/-- Retained target integral, programme equality and heterogeneous reading transfer witness. -/
private structure IntegralTransferWitness {start finish : CoherentNamed} {path : PrimitivePath start finish}
    (integral : PrimitivePath.Integral path) (firstPotential lastPotential period : CoherentNamed)
    (count : Int) (source : Endpoint.Reading integral.output firstPotential lastPotential period count) where
  /-- The target primitive-path start endpoint. -/
  targetStart : CoherentNamed
  /-- The target primitive-path finish endpoint. -/
  targetFinish : CoherentNamed
  /-- The target primitive path sharing the same programme list. -/
  targetPath : PrimitivePath targetStart targetFinish
  /-- The retained integral on the target primitive path. -/
  target : PrimitivePath.Integral targetPath
  /-- The target path retains the exact source programme list. -/
  programs_eq : targetPath.programs = path.programs
  /-- The target integral retains the exact source output cache. -/
  output_eq : target.output = integral.output
  /-- The transported crossing count. -/
  targetCount : Int
  /-- The transported count equals the source count. -/
  count_eq : targetCount = count
  /-- The transported endpoint reading on the target integral. -/
  actual : Endpoint.Reading target.output firstPotential lastPotential period targetCount
  /-- Heterogeneous equality identifying the transported reading with the source reading. -/
  actual_eq : HEq actual source

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositiveUnitData`. -/
private structure PositiveUnitData where
  /-- Retained witness component `unit`. -/
  unit : DyadicSource 1
  /-- Retained witness component `unitHead`. -/
  head : CoherentNamed
  /-- Retained witness component `unitView`. -/
  view : GeometricApproximation
  /-- Retained witness component `unitOriginal`. -/
  head_eq : head = unit.program.output
  /-- Retained witness component `unitViewOriginal`. -/
  view_eq : view = unit.program.geometric
  /-- Retained witness component `unitCompared`. -/
  compared : NamedEquivalent head.name view.toApproximation.toNamed
  /-- Retained witness component `unitComparedOriginal`. -/
  compared_eq : compared = Comparison.output_equivalent_geometric_ofObservations unit.program head view head_eq
    view_eq

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositiveCalibData`. -/
private structure PositiveCalibData (unitData : PositiveUnitData) where
  /-- Retained witness component `calibrationContext`. -/
  calibrationContext : Calibration.Context unitData.unit.program unitData.head unitData.view unitData.head_eq
    unitData.view_eq unitData.compared unitData.compared_eq
  /-- Retained witness component `calibration`. -/
  calibration : Calibration calibrationContext
  /-- Retained witness component `periodName`. -/
  periodName : CoherentNamed
  /-- Retained witness component `periodOriginal`. -/
  period_eq : periodName.name = Dyadic.Name.logTwo
  /-- Retained witness component `row`. -/
  row : NamedEquivalent unitData.head.name (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) :
    Canonical)) periodName).name
  /-- Retained witness component `rowOriginal`. -/
  row_eq : row = Calibration.unitReading calibration periodName period_eq

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositiveIntervalData`. -/
private structure PositiveIntervalData where
  /-- Retained witness component `value`. -/
  value : Rational
  /-- Retained witness component `positive`. -/
  positive : 0 < value
  /-- Retained witness component `input`. -/
  input : IntervalSource.Observed 1 value (of_decide_eq_true rfl) positive
  /-- Retained witness component `squared`. -/
  squared : IntervalSource.Observed 1 (value * value) (of_decide_eq_true rfl) (Arithmetic.mul_pos_direct positive
    positive)
  /-- Retained witness component `scaled`. -/
  scaled : IntervalSource.Observed value (value * value) positive (Arithmetic.mul_pos_direct positive positive)
  /-- Retained witness component `outerFirst`. -/
  outerMin : Rational
  /-- Retained witness component `outerLast`. -/
  outerMax : Rational
  /-- Retained witness component `outerPositive`. -/
  outerPositive : 0 < outerMin
  /-- Retained witness component `outerOrdered`. -/
  outerOrdered : outerMin < outerMax

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositiveOuterData`. -/
private structure PositiveOuterData (intervalData : PositiveIntervalData) where
  /-- Retained witness component `outer`. -/
  outer : IntervalSource intervalData.outerMin intervalData.outerMax intervalData.outerPositive
    (intervalData.outerPositive.trans intervalData.outerOrdered)
  /-- Retained witness component `oneInside`. -/
  oneInside : intervalData.outerMin ≤ 1 ∧ 1 ≤ intervalData.outerMax
  /-- Retained witness component `valueInside`. -/
  valueInside : intervalData.outerMin ≤ intervalData.value ∧ intervalData.value ≤ intervalData.outerMax
  /-- Retained witness component `squareInside`. -/
  squareInside : intervalData.outerMin ≤ intervalData.value * intervalData.value ∧ intervalData.value *
    intervalData.value ≤ intervalData.outerMax
  /-- Retained witness component `stages`. -/
  stages : ∀ depth, RefinementProgram.RationalSource.PrimitiveStage outer depth
  /-- Retained witness component `sourceCompared`. -/
  sourceCompared : NamedEquivalent (IntervalSource.Observed.output intervalData.squared).name (CoherentNamed.add
    (IntervalSource.Observed.output intervalData.input) (IntervalSource.Observed.output intervalData.input)).name
  /-- Retained witness component `sourceComparedOriginal`. -/
  sourceCompared_eq : sourceCompared = IntervalSource.Observed.mul_output_equivalent_ofObservations
    intervalData.value intervalData.value intervalData.positive intervalData.positive intervalData.input
    intervalData.input intervalData.squared intervalData.scaled intervalData.outerMin intervalData.outerMax
    intervalData.outerPositive intervalData.outerOrdered outer oneInside valueInside squareInside stages
  /-- Retained witness component `name`. -/
  name : CoherentNamed

set_option genInjectivity false in
/-- Grouped positive-source witness bundle `PositiveIntervalGroup`. -/
private structure PositiveIntervalGroup where
  /-- Retained `PositiveUnitData` sub-bundle. -/
  unitData : PositiveUnitData
  /-- Retained `PositiveCalibData` sub-bundle. -/
  calibData : PositiveCalibData unitData
  /-- Retained `PositiveIntervalData` sub-bundle. -/
  intervalData : PositiveIntervalData
  /-- Retained `PositiveOuterData` sub-bundle. -/
  outerData : PositiveOuterData intervalData

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositiveLogNameData`. -/
private structure PositiveLogNameData (intervalGroup : PositiveIntervalGroup) where
  /-- Retained witness component `squaredName`. -/
  squaredName : CoherentNamed
  /-- Retained witness component `oneName`. -/
  oneName : CoherentNamed
  /-- Retained witness component `nameOriginal`. -/
  name_eq : intervalGroup.outerData.name = Positive.Coherent.positiveLog (Named.exact (coordinate
    intervalGroup.intervalData.value)) (PositiveReal.exact intervalGroup.intervalData.value
    intervalGroup.intervalData.positive)
  /-- Retained witness component `squaredNameOriginal`. -/
  squaredName_eq : squaredName = Positive.Coherent.positiveLog (Named.exact (coordinate
    (intervalGroup.intervalData.value * intervalGroup.intervalData.value))) (PositiveReal.exact
    (intervalGroup.intervalData.value * intervalGroup.intervalData.value) (Arithmetic.mul_pos_direct
    intervalGroup.intervalData.positive intervalGroup.intervalData.positive))
  /-- Retained witness component `oneNameOriginal`. -/
  oneName_eq : oneName = Positive.Coherent.positiveLog (Named.exact (coordinate 1)) (PositiveReal.exact 1
    (of_decide_eq_true rfl))
  /-- Retained witness component `oneZero`. -/
  oneZero : NamedEquivalent oneName.name (CoherentNamed.Coherence.exact 0).name
  /-- Retained witness component `oneZeroOriginal`. -/
  oneZero_eq : oneZero = Positive.Coherent.one_ofOutput (of_decide_eq_true rfl) oneName oneName_eq
  /-- Retained witness component `inputInterval`. -/
  inputInterval : NamedEquivalent (IntervalSource.Observed.output intervalGroup.intervalData.input).name
    (CoherentNamed.add intervalGroup.outerData.name (CoherentNamed.neg oneName)).name
  /-- Retained witness component `squaredInterval`. -/
  squaredInterval : NamedEquivalent (IntervalSource.Observed.output intervalGroup.intervalData.squared).name
    (CoherentNamed.add squaredName (CoherentNamed.neg oneName)).name

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositiveNormData`. -/
private structure PositiveNormData (intervalGroup : PositiveIntervalGroup) (logNameData : PositiveLogNameData
    intervalGroup) where
  /-- Retained witness component `inputIntervalOriginal`. -/
  inputInterval_eq : IntervalSource.Observed.IntervalOriginal intervalGroup.calibData.calibration
    intervalGroup.calibData.periodName intervalGroup.calibData.period_eq intervalGroup.calibData.row
    intervalGroup.calibData.row_eq intervalGroup.intervalData.value intervalGroup.intervalData.positive
    intervalGroup.intervalData.input intervalGroup.outerData.name logNameData.oneName logNameData.name_eq
    logNameData.oneName_eq logNameData.inputInterval
  /-- Retained witness component `squaredIntervalOriginal`. -/
  squaredInterval_eq : IntervalSource.Observed.IntervalOriginal intervalGroup.calibData.calibration
    intervalGroup.calibData.periodName intervalGroup.calibData.period_eq intervalGroup.calibData.row
    intervalGroup.calibData.row_eq (intervalGroup.intervalData.value * intervalGroup.intervalData.value)
    (Arithmetic.mul_pos_direct intervalGroup.intervalData.positive intervalGroup.intervalData.positive)
    intervalGroup.intervalData.squared logNameData.squaredName logNameData.oneName logNameData.squaredName_eq
    logNameData.oneName_eq logNameData.squaredInterval
  /-- Retained witness component `normCompared`. -/
  normCompared : NamedEquivalent logNameData.squaredName.name (CoherentNamed.add intervalGroup.outerData.name
    intervalGroup.outerData.name).name
  /-- Retained witness component `normComparedOriginal`. -/
  normCompared_eq : normCompared = IntervalSource.Observed.positive_mul_interval_output_equivalent_ofObservations
    intervalGroup.calibData.calibration intervalGroup.calibData.periodName intervalGroup.calibData.period_eq
    intervalGroup.calibData.row intervalGroup.calibData.row_eq intervalGroup.intervalData.value
    intervalGroup.intervalData.value intervalGroup.intervalData.positive intervalGroup.intervalData.positive
    intervalGroup.intervalData.input intervalGroup.intervalData.input intervalGroup.intervalData.squared
    intervalGroup.intervalData.scaled intervalGroup.intervalData.outerMin intervalGroup.intervalData.outerMax
    intervalGroup.intervalData.outerPositive intervalGroup.intervalData.outerOrdered intervalGroup.outerData.outer
    intervalGroup.outerData.oneInside intervalGroup.outerData.valueInside intervalGroup.outerData.squareInside
    intervalGroup.outerData.stages intervalGroup.outerData.sourceCompared intervalGroup.outerData.sourceCompared_eq
    intervalGroup.outerData.name intervalGroup.outerData.name logNameData.squaredName logNameData.name_eq
    logNameData.name_eq logNameData.squaredName_eq logNameData.oneName logNameData.oneName_eq logNameData.oneZero
    logNameData.oneZero_eq logNameData.inputInterval logNameData.inputInterval logNameData.squaredInterval
    inputInterval_eq inputInterval_eq squaredInterval_eq
  /-- Retained witness component `argument`. -/
  argument : Canonical
  /-- Retained witness component `argumentOriginal`. -/
  argument_eq : argument = coordinate (Reduction.reducedArgument (1 * intervalGroup.intervalData.value))
  /-- Retained witness component `argumentBound`. -/
  argumentBound : Gaussian.Norm.Basic.normSq argument ≤ 1 / 9

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositiveLocalData`. -/
private structure PositiveLocalData (intervalGroup : PositiveIntervalGroup) (logNameData : PositiveLogNameData
    intervalGroup) (normData : PositiveNormData intervalGroup logNameData) where
  /-- Retained witness component `argumentCoordinate`. -/
  argumentCoordinate : Spatial.Coordinate 0 normData.argument
  /-- Retained witness component `argumentStages`. -/
  argumentStages : ∀ depth, Local.Primitive.Stage argumentCoordinate depth
  /-- Retained witness component `sourceProgram`. -/
  sourceProgram : RefinementProgram
  /-- Retained witness component `sourceProgramOriginal`. -/
  sourceProgram_eq : sourceProgram = Local.Primitive.program argumentStages (of_decide_eq_true rfl)
    normData.argumentBound
  /-- Retained witness component `sourceHead`. -/
  sourceHead : CoherentNamed
  /-- Retained witness component `sourceGeometric`. -/
  sourceGeometric : GeometricApproximation
  /-- Retained witness component `argumentSource`. -/
  argumentSource : GeometricApproximation
  /-- Retained witness component `sourceHeadOriginal`. -/
  sourceHead_eq : sourceHead = sourceProgram.output
  /-- Retained witness component `sourceGeometricOriginal`. -/
  sourceGeometric_eq : sourceGeometric = sourceProgram.geometric

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositivePrimitiveData`. -/
private structure PositivePrimitiveData (intervalGroup : PositiveIntervalGroup) (logNameData : PositiveLogNameData
    intervalGroup) (normData : PositiveNormData intervalGroup logNameData) (localData : PositiveLocalData
    intervalGroup logNameData normData) where
  /-- Retained witness component `argumentSourceOriginal`. -/
  argumentSource_eq : localData.argumentSource = Local.Primitive.source normData.argument normData.argumentBound
  /-- Retained witness component `sourceComparison`. -/
  sourceComparison : NamedEquivalent localData.sourceHead.name localData.sourceGeometric.toApproximation.toNamed
  /-- Retained witness component `sourceComparisonOriginal`. -/
  sourceComparison_eq : sourceComparison = Comparison.output_equivalent_geometric_ofObservations
    localData.sourceProgram localData.sourceHead localData.sourceGeometric localData.sourceHead_eq
    localData.sourceGeometric_eq
  /-- Retained witness component `primitiveCompared`. -/
  primitiveCompared : NamedEquivalent localData.sourceHead.name (PeriodMatrix.geometricNamed
    localData.argumentSource).name
  /-- Retained witness component `primitiveComparedOriginal`. -/
  primitiveCompared_eq : primitiveCompared = Local.Primitive.output_equivalent_source_ofObservations
    localData.argumentStages normData.argumentBound localData.sourceProgram localData.sourceProgram_eq
    localData.argumentSource argumentSource_eq localData.sourceHead localData.sourceGeometric
    localData.sourceHead_eq localData.sourceGeometric_eq sourceComparison sourceComparison_eq
  /-- Retained witness component `chart`. -/
  chart : Dyadic.Domain.DyadicChart (PositiveReal.Preparation.refinedInput (PositiveReal.exact
    intervalGroup.intervalData.value intervalGroup.intervalData.positive))
  /-- Retained witness component `chartOriginal`. -/
  chart_eq : chart = Positive.Name.automaticChart (PositiveReal.exact intervalGroup.intervalData.value
    intervalGroup.intervalData.positive)

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositiveChartData`. -/
private structure PositiveChartData (intervalGroup : PositiveIntervalGroup) (logNameData : PositiveLogNameData
    intervalGroup) (normData : PositiveNormData intervalGroup logNameData) (localData : PositiveLocalData
    intervalGroup logNameData normData) (primitiveData : PositivePrimitiveData intervalGroup logNameData normData
    localData) where
  /-- Retained witness component `chartExponent`. -/
  chartExponent : primitiveData.chart.exponent = 0
  /-- Retained witness component `scaledInput`. -/
  scaledInput : Named
  /-- Retained witness component `scaledInputOriginal`. -/
  scaledInput_eq : scaledInput = Name.DyadicScaling.scaledInput (PositiveReal.Preparation.refinedInput
    (PositiveReal.exact intervalGroup.intervalData.value intervalGroup.intervalData.positive))
    primitiveData.chart.direction primitiveData.chart.exponent
  /-- Retained witness component `factorOriginal`. -/
  factor_eq : (1 : Rational) = Data.Rat.Dyadic.Basic.factor primitiveData.chart.direction
    primitiveData.chart.exponent
  /-- Retained witness component `correction`. -/
  correction : CoherentNamed
  /-- Retained witness component `correctionOriginal`. -/
  correction_eq : correction.name = Dyadic.Name.correction primitiveData.chart.direction
    primitiveData.chart.exponent
  /-- Retained witness component `positiveCompared`. -/
  positiveCompared : NamedEquivalent (CoherentNamed.add (PeriodMatrix.geometricNamed localData.argumentSource)
    correction).name intervalGroup.outerData.name.name
  /-- Retained witness component `positiveComparedOriginal`. -/
  positiveCompared_eq : positiveCompared = Eq.ndrec (motive := fun target => NamedEquivalent (CoherentNamed.add
    (PeriodMatrix.geometricNamed localData.argumentSource) correction).name target)
    (Positive.Coherent.source_equivalent_ofExact (Named.exact (coordinate intervalGroup.intervalData.value))
    (PositiveReal.exact intervalGroup.intervalData.value intervalGroup.intervalData.positive) primitiveData.chart
    primitiveData.chart_eq scaledInput scaledInput_eq intervalGroup.intervalData.value (fun _ possible => possible)
    1 factor_eq normData.argument normData.argument_eq normData.argumentBound localData.argumentSource
    primitiveData.argumentSource_eq correction correction_eq) (congrArg CoherentNamed.name logNameData.name_eq.symm)

set_option genInjectivity false in
/-- Grouped positive-source witness bundle `PositiveNormGroup`. -/
private structure PositiveNormGroup (intervalGroup : PositiveIntervalGroup) where
  /-- Retained `PositiveLogNameData` sub-bundle. -/
  logNameData : PositiveLogNameData intervalGroup
  /-- Retained `PositiveNormData` sub-bundle. -/
  normData : PositiveNormData intervalGroup logNameData
  /-- Retained `PositiveLocalData` sub-bundle. -/
  localData : PositiveLocalData intervalGroup logNameData normData
  /-- Retained `PositivePrimitiveData` sub-bundle. -/
  primitiveData : PositivePrimitiveData intervalGroup logNameData normData localData
  /-- Retained `PositiveChartData` sub-bundle. -/
  chartData : PositiveChartData intervalGroup logNameData normData localData primitiveData

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositiveWordBase`. -/
private structure PositiveWordBase (curve : RationalCurve) where
  /-- Retained witness component `differential`. -/
  differential : RationalCurve.Differential curve
  /-- Retained witness component `firstBranch`. -/
  entryBranch : BranchAt curve
  /-- Retained witness component `lastBranch`. -/
  exitBranch : BranchAt curve
  /-- Retained witness component `word`. -/
  word : Word.Oriented differential entryBranch [exitBranch]

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositiveWordData`. -/
private structure PositiveWordData (intervalGroup : PositiveIntervalGroup)
    (wordBase : PositiveWordBase (Line.imaginaryLine 0)) where
  /-- Retained witness component `path`. -/
  path : PrimitivePath (BranchAt.output wordBase.entryBranch)
    (BranchAt.output (Word.Oriented.terminal wordBase.word))
  /-- Retained witness component `pathOriginal`. -/
  path_eq : path = Word.Oriented.primitive wordBase.word
  /-- Retained witness component `firstPoint`. -/
  entryPoint : wordBase.entryBranch.time = 1
  /-- Retained witness component `lastPoint`. -/
  exitPoint : (Word.Oriented.terminal wordBase.word).time = intervalGroup.intervalData.value

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositiveScanData`. -/
private structure PositiveScanData (intervalGroup : PositiveIntervalGroup) (normGroup : PositiveNormGroup
    intervalGroup) (wordBase : PositiveWordBase (Line.imaginaryLine 0))
    (wordData : PositiveWordData intervalGroup wordBase) where
  /-- Retained witness component `integral`. -/
  integral : PrimitivePath.Integral wordData.path
  /-- Retained witness component `programsOriginal`. -/
  programs_eq : wordData.path.programs = [normGroup.localData.sourceProgram]
  /-- Retained witness component `wholeOutputOriginal`. -/
  wholeOutput_eq : integral.output = CoherentNamed.add normGroup.localData.sourceHead (CoherentNamed.Coherence.exact
    0)
  /-- Retained witness component `prepared`. -/
  prepared : Prepared (Line.imaginaryLine 0) 1 intervalGroup.intervalData.value
  /-- Retained witness component `scan`. -/
  scan : Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison prepared.edge (1 : Rational)
  /-- Retained witness component `canonical`. -/
  canonical : Source 1
  /-- Retained witness component `period`. -/
  period : CertifiedProgram.Program periodOperations
  /-- Retained witness component `periodOriginalProgram`. -/
  periodProgram_eq : period = canonical.periodProgram

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositiveCanonData`. -/
private structure PositiveCanonData (intervalGroup : PositiveIntervalGroup) (normGroup : PositiveNormGroup
    intervalGroup) (wordBase : PositiveWordBase (Line.imaginaryLine 0))
    (wordData : PositiveWordData intervalGroup wordBase)
    (scanData : PositiveScanData intervalGroup normGroup wordBase wordData) where
  /-- Retained witness component `periodFold`. -/
  periodFold : CoherentNamed × GeometricApproximation
  /-- Retained witness component `periodOutput`. -/
  periodOutput : periodFold.1 = RefinementProgram.outputSum scanData.canonical.word
  /-- Retained witness component `periodGeometric`. -/
  periodGeometric : periodFold.2 = RefinementProgram.geometricSum scanData.canonical.word
  /-- Retained witness component `phase`. -/
  phase : Purelib.Geometry.Rational.Plane.Turn.Direction 1
  /-- Retained witness component `unitPhase`. -/
  unitPhase : phase.value = ⟨1, 0⟩
  /-- Retained witness component `initialPrefix`. -/
  initialPrefix : Endpoint.Prefix scanData.canonical phase
  /-- Retained witness component `head`. -/
  head : CoherentNamed
  /-- Retained witness component `headOriginal`. -/
  head_eq : head = initialPrefix.program.output

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositivePrefixData`. -/
private structure PositivePrefixData (intervalGroup : PositiveIntervalGroup) (normGroup : PositiveNormGroup
    intervalGroup) (wordBase : PositiveWordBase (Line.imaginaryLine 0))
    (wordData : PositiveWordData intervalGroup wordBase)
    (scanData : PositiveScanData intervalGroup normGroup wordBase wordData)
    (canonData : PositiveCanonData intervalGroup normGroup wordBase wordData scanData) where
  /-- Retained witness component `raw`. -/
  raw : CoherentNamed × GeometricApproximation
  /-- Retained witness component `rawOutput`. -/
  rawOutput : raw.1 = RefinementProgram.outputSum ((Endpoint.occurrences canonData.initialPrefix.quadrant).map
    (Endpoint.program scanData.canonical canonData.initialPrefix.program))
  /-- Retained witness component `rawGeometric`. -/
  rawGeometric : raw.2 = RefinementProgram.geometricSum ((Endpoint.occurrences canonData.initialPrefix.quadrant).map
    (Endpoint.program scanData.canonical canonData.initialPrefix.program))
  /-- Retained witness component `fold`. -/
  fold : CoherentNamed × GeometricApproximation
  /-- Retained witness component `foldOriginal`. -/
  fold_eq : fold = Endpoint.ofFolds canonData.initialPrefix.quadrant canonData.initialPrefix.time raw
    canonData.periodFold
  /-- Retained witness component `endpoint`. -/
  endpoint : Endpoint.Observation scanData.canonical canonData.periodFold canonData.phase
  /-- Retained witness component `endpointOriginal`. -/
  endpoint_eq : endpoint = Endpoint.Observation.ofCaches canonData.initialPrefix canonData.head canonData.head_eq
    raw rawOutput rawGeometric fold fold_eq
  /-- Retained witness component `endpointFoldOriginal`. -/
  endpointFold_eq : endpoint.fold = fold

set_option genInjectivity false in
/-- Grouped positive-source witness bundle `PositiveLineGroup`. -/
private structure PositiveLineGroup (intervalGroup : PositiveIntervalGroup) (normGroup : PositiveNormGroup
    intervalGroup) where
  /-- Retained `PositiveWordBase` sub-bundle. -/
  wordBase : PositiveWordBase (Line.imaginaryLine 0)
  /-- Retained `PositiveWordData` sub-bundle. -/
  wordData : PositiveWordData intervalGroup wordBase
  /-- Retained `PositiveScanData` sub-bundle. -/
  scanData : PositiveScanData intervalGroup normGroup wordBase wordData
  /-- Retained `PositiveCanonData` sub-bundle. -/
  canonData : PositiveCanonData intervalGroup normGroup wordBase wordData scanData
  /-- Retained `PositivePrefixData` sub-bundle. -/
  prefixData : PositivePrefixData intervalGroup normGroup wordBase wordData scanData canonData

set_option genInjectivity false in
/-- Exact provenance equalities for `PositivePrefixComparedData`. -/
private structure PositivePrefixComparedDataLaws (intervalGroup : PositiveIntervalGroup)
    (normGroup : PositiveNormGroup intervalGroup)
    (lineGroup : PositiveLineGroup intervalGroup normGroup)
    (quarterHeads : VectorData CoherentNamed 4)
    (rawCompared : NamedEquivalent lineGroup.prefixData.raw.1.name
      (PeriodMatrix.geometricNamed lineGroup.prefixData.raw.2).name)
    (periodCompared : NamedEquivalent lineGroup.canonData.periodFold.1.name
      (PeriodMatrix.geometricNamed lineGroup.canonData.periodFold.2).name)
    (prefixCompared : NamedEquivalent lineGroup.prefixData.fold.1.name
      (PeriodMatrix.geometricNamed lineGroup.prefixData.fold.2).name)
    (prefixZero : NamedEquivalent lineGroup.prefixData.fold.1.name
      (CoherentNamed.Coherence.exact 0).name) : Prop where
  /-- Retained witness component `quartersOriginal`. -/
  quarters_eq : ∀ entry, quarterHeads entry = (lineGroup.scanData.canonical.programs entry).output
  /-- Retained witness component `rawComparedOriginal`. -/
  rawCompared_eq : rawCompared = Endpoint.folds_equivalent lineGroup.scanData.canonical
    lineGroup.canonData.initialPrefix.quadrant lineGroup.canonData.initialPrefix.program quarterHeads
    lineGroup.canonData.head quarters_eq lineGroup.canonData.head_eq lineGroup.prefixData.raw
    lineGroup.prefixData.rawOutput lineGroup.prefixData.rawGeometric
  /-- Retained witness component `periodComparedOriginal`. -/
  periodCompared_eq : periodCompared = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations (fun entry
    : Fin 4 => lineGroup.scanData.canonical.programs entry) quarterHeads quarters_eq [0, 1, 2, 3]
    lineGroup.canonData.periodFold.1 lineGroup.canonData.periodFold.2 lineGroup.canonData.periodOutput
    lineGroup.canonData.periodGeometric
  /-- Retained witness component `prefixComparedOriginal`. -/
  prefixCompared_eq : prefixCompared = Endpoint.equivalent lineGroup.canonData.initialPrefix.quadrant
    lineGroup.canonData.initialPrefix.time lineGroup.prefixData.raw lineGroup.canonData.periodFold
    lineGroup.prefixData.fold lineGroup.prefixData.fold_eq rawCompared periodCompared
  /-- Retained witness component `prefixZeroOriginal`. -/
  prefixZero_eq : prefixZero = Eq.ndrec (motive := fun saved : CoherentNamed × GeometricApproximation =>
    NamedEquivalent saved.1.name (CoherentNamed.Coherence.exact 0).name) (Endpoint.Observation.zero_ofComparison
    lineGroup.scanData.canonical lineGroup.scanData.period lineGroup.scanData.periodProgram_eq
    lineGroup.canonData.periodFold lineGroup.canonData.periodGeometric lineGroup.canonData.phase
    lineGroup.canonData.unitPhase lineGroup.prefixData.endpoint (Eq.ndrec (motive := fun saved : CoherentNamed ×
    GeometricApproximation => NamedEquivalent saved.1.name (PeriodMatrix.geometricNamed saved.2).name)
    prefixCompared lineGroup.prefixData.endpointFold_eq.symm)) lineGroup.prefixData.endpointFold_eq

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositivePrefixComparedData`. -/
private structure PositivePrefixComparedData (intervalGroup : PositiveIntervalGroup) (normGroup : PositiveNormGroup
    intervalGroup) (lineGroup : PositiveLineGroup intervalGroup normGroup) where
  /-- Retained witness component `quarterHeads`. -/
  quarterHeads : VectorData CoherentNamed 4
  /-- Retained witness component `rawCompared`. -/
  rawCompared : NamedEquivalent lineGroup.prefixData.raw.1.name (PeriodMatrix.geometricNamed
    lineGroup.prefixData.raw.2).name
  /-- Retained witness component `periodCompared`. -/
  periodCompared : NamedEquivalent lineGroup.canonData.periodFold.1.name (PeriodMatrix.geometricNamed
    lineGroup.canonData.periodFold.2).name
  /-- Retained witness component `prefixCompared`. -/
  prefixCompared : NamedEquivalent lineGroup.prefixData.fold.1.name (PeriodMatrix.geometricNamed
    lineGroup.prefixData.fold.2).name
  /-- Retained witness component `prefixZero`. -/
  prefixZero : NamedEquivalent lineGroup.prefixData.fold.1.name (CoherentNamed.Coherence.exact 0).name
  /-- Exact provenance equalities for the retained positive prefix comparisons. -/
  laws : PositivePrefixComparedDataLaws intervalGroup normGroup lineGroup
    quarterHeads rawCompared periodCompared prefixCompared prefixZero

namespace PositivePrefixComparedData

/-- Retained witness component `quartersOriginal`. -/
private theorem quarters_eq {intervalGroup : PositiveIntervalGroup} {normGroup : PositiveNormGroup intervalGroup}
    {lineGroup : PositiveLineGroup intervalGroup normGroup}
    (data : PositivePrefixComparedData intervalGroup normGroup lineGroup) :
    ∀ entry, data.quarterHeads entry = (lineGroup.scanData.canonical.programs entry).output :=
  data.laws.quarters_eq

/-- Retained witness component `rawComparedOriginal`. -/
private theorem rawCompared_eq {intervalGroup : PositiveIntervalGroup} {normGroup : PositiveNormGroup intervalGroup}
    {lineGroup : PositiveLineGroup intervalGroup normGroup}
    (data : PositivePrefixComparedData intervalGroup normGroup lineGroup) :
    data.rawCompared = Endpoint.folds_equivalent lineGroup.scanData.canonical
      lineGroup.canonData.initialPrefix.quadrant lineGroup.canonData.initialPrefix.program data.quarterHeads
      lineGroup.canonData.head data.quarters_eq lineGroup.canonData.head_eq lineGroup.prefixData.raw
      lineGroup.prefixData.rawOutput lineGroup.prefixData.rawGeometric :=
  data.laws.rawCompared_eq

/-- Retained witness component `periodComparedOriginal`. -/
private theorem periodCompared_eq {intervalGroup : PositiveIntervalGroup}
    {normGroup : PositiveNormGroup intervalGroup} {lineGroup : PositiveLineGroup intervalGroup normGroup}
    (data : PositivePrefixComparedData intervalGroup normGroup lineGroup) :
    data.periodCompared = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations (fun entry
      : Fin 4 => lineGroup.scanData.canonical.programs entry) data.quarterHeads data.quarters_eq [0, 1, 2, 3]
      lineGroup.canonData.periodFold.1 lineGroup.canonData.periodFold.2 lineGroup.canonData.periodOutput
      lineGroup.canonData.periodGeometric :=
  data.laws.periodCompared_eq

/-- Retained witness component `prefixComparedOriginal`. -/
private theorem prefixCompared_eq {intervalGroup : PositiveIntervalGroup}
    {normGroup : PositiveNormGroup intervalGroup} {lineGroup : PositiveLineGroup intervalGroup normGroup}
    (data : PositivePrefixComparedData intervalGroup normGroup lineGroup) :
    data.prefixCompared = Endpoint.equivalent lineGroup.canonData.initialPrefix.quadrant
      lineGroup.canonData.initialPrefix.time lineGroup.prefixData.raw lineGroup.canonData.periodFold
      lineGroup.prefixData.fold lineGroup.prefixData.fold_eq data.rawCompared data.periodCompared :=
  data.laws.prefixCompared_eq

/-- Retained witness component `prefixZeroOriginal`. -/
private theorem prefixZero_eq {intervalGroup : PositiveIntervalGroup} {normGroup : PositiveNormGroup intervalGroup}
    {lineGroup : PositiveLineGroup intervalGroup normGroup}
    (data : PositivePrefixComparedData intervalGroup normGroup lineGroup) :
    data.prefixZero = Eq.ndrec (motive := fun saved : CoherentNamed × GeometricApproximation =>
      NamedEquivalent saved.1.name (CoherentNamed.Coherence.exact 0).name) (Endpoint.Observation.zero_ofComparison
      lineGroup.scanData.canonical lineGroup.scanData.period lineGroup.scanData.periodProgram_eq
      lineGroup.canonData.periodFold lineGroup.canonData.periodGeometric lineGroup.canonData.phase
      lineGroup.canonData.unitPhase lineGroup.prefixData.endpoint (Eq.ndrec (motive := fun saved : CoherentNamed ×
      GeometricApproximation => NamedEquivalent saved.1.name (PeriodMatrix.geometricNamed saved.2).name)
      data.prefixCompared lineGroup.prefixData.endpointFold_eq.symm)) lineGroup.prefixData.endpointFold_eq :=
  data.laws.prefixZero_eq

end PositivePrefixComparedData

set_option genInjectivity false in
/-- Exact provenance equalities for `PositivePotentialData`. -/
private structure PositivePotentialDataLaws (intervalGroup : PositiveIntervalGroup)
    (normGroup : PositiveNormGroup intervalGroup)
    (lineGroup : PositiveLineGroup intervalGroup normGroup)
    (prefixComparedData : PositivePrefixComparedData intervalGroup normGroup lineGroup)
    (entryPotential exitPotential complexPeriod : CoherentNamed)
    (firstZero : NamedEquivalent entryPotential.name (CoherentNamed.Coherence.exact 0).name) : Prop where
  /-- Retained witness component `firstPotentialOriginal`. -/
  entryPotential_eq : entryPotential = CoherentNamed.add (CoherentNamed.mul (CoherentNamed.Coherence.exact
    Constants.half) normGroup.logNameData.oneName) (CoherentNamed.mul (CoherentNamed.Coherence.exact
    Constants.imaginaryUnit) lineGroup.prefixData.fold.1)
  /-- Retained witness component `lastPotentialOriginal`. -/
  exitPotential_eq : exitPotential = CoherentNamed.add (CoherentNamed.mul (CoherentNamed.Coherence.exact
    Constants.half) normGroup.logNameData.squaredName) (CoherentNamed.mul (CoherentNamed.Coherence.exact
    Constants.imaginaryUnit) lineGroup.prefixData.fold.1)
  /-- Retained witness component `complexPeriodOriginal`. -/
  complexPeriod_eq : complexPeriod = CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit)
    lineGroup.canonData.periodFold.1
  /-- Retained witness component `firstZeroOriginal`. -/
  firstZero_eq : firstZero = Word.Oriented.unitPotentialZero normGroup.logNameData.oneName
    lineGroup.prefixData.fold.1 entryPotential entryPotential_eq normGroup.logNameData.oneZero
    prefixComparedData.prefixZero

set_option genInjectivity false in
/-- Retained positive-source witness bundle `PositivePotentialData`. -/
private structure PositivePotentialData (intervalGroup : PositiveIntervalGroup) (normGroup : PositiveNormGroup
    intervalGroup) (lineGroup : PositiveLineGroup intervalGroup normGroup) (prefixComparedData :
    PositivePrefixComparedData intervalGroup normGroup lineGroup) where
  /-- Retained witness component `firstPotential`. -/
  entryPotential : CoherentNamed
  /-- Retained witness component `lastPotential`. -/
  exitPotential : CoherentNamed
  /-- Retained witness component `complexPeriod`. -/
  complexPeriod : CoherentNamed
  /-- Retained witness component `firstZero`. -/
  firstZero : NamedEquivalent entryPotential.name (CoherentNamed.Coherence.exact 0).name
  /-- Exact provenance equalities for the retained positive potentials and initial zero comparison. -/
  laws : PositivePotentialDataLaws intervalGroup normGroup lineGroup prefixComparedData
    entryPotential exitPotential complexPeriod firstZero

namespace PositivePotentialData

/-- Retained witness component `firstPotentialOriginal`. -/
private theorem entryPotential_eq {intervalGroup : PositiveIntervalGroup}
    {normGroup : PositiveNormGroup intervalGroup} {lineGroup : PositiveLineGroup intervalGroup normGroup}
    {prefixComparedData : PositivePrefixComparedData intervalGroup normGroup lineGroup}
    (data : PositivePotentialData intervalGroup normGroup lineGroup prefixComparedData) :
    data.entryPotential = CoherentNamed.add (CoherentNamed.mul (CoherentNamed.Coherence.exact
      Constants.half) normGroup.logNameData.oneName) (CoherentNamed.mul (CoherentNamed.Coherence.exact
      Constants.imaginaryUnit) lineGroup.prefixData.fold.1) :=
  data.laws.entryPotential_eq

/-- Retained witness component `lastPotentialOriginal`. -/
private theorem exitPotential_eq {intervalGroup : PositiveIntervalGroup}
    {normGroup : PositiveNormGroup intervalGroup} {lineGroup : PositiveLineGroup intervalGroup normGroup}
    {prefixComparedData : PositivePrefixComparedData intervalGroup normGroup lineGroup}
    (data : PositivePotentialData intervalGroup normGroup lineGroup prefixComparedData) :
    data.exitPotential = CoherentNamed.add (CoherentNamed.mul (CoherentNamed.Coherence.exact
      Constants.half) normGroup.logNameData.squaredName) (CoherentNamed.mul (CoherentNamed.Coherence.exact
      Constants.imaginaryUnit) lineGroup.prefixData.fold.1) :=
  data.laws.exitPotential_eq

/-- Retained witness component `complexPeriodOriginal`. -/
private theorem complexPeriod_eq {intervalGroup : PositiveIntervalGroup}
    {normGroup : PositiveNormGroup intervalGroup} {lineGroup : PositiveLineGroup intervalGroup normGroup}
    {prefixComparedData : PositivePrefixComparedData intervalGroup normGroup lineGroup}
    (data : PositivePotentialData intervalGroup normGroup lineGroup prefixComparedData) :
    data.complexPeriod = CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit)
      lineGroup.canonData.periodFold.1 :=
  data.laws.complexPeriod_eq

/-- Retained witness component `firstZeroOriginal`. -/
private theorem firstZero_eq {intervalGroup : PositiveIntervalGroup}
    {normGroup : PositiveNormGroup intervalGroup} {lineGroup : PositiveLineGroup intervalGroup normGroup}
    {prefixComparedData : PositivePrefixComparedData intervalGroup normGroup lineGroup}
    (data : PositivePotentialData intervalGroup normGroup lineGroup prefixComparedData) :
    data.firstZero = Word.Oriented.unitPotentialZero normGroup.logNameData.oneName
      lineGroup.prefixData.fold.1 data.entryPotential data.entryPotential_eq normGroup.logNameData.oneZero
      prefixComparedData.prefixZero :=
  data.laws.firstZero_eq

end PositivePotentialData

set_option genInjectivity false in
/-- Grouped positive-source witness bundle `PositivePotentialGroup`. -/
private structure PositivePotentialGroup (intervalGroup : PositiveIntervalGroup) (normGroup : PositiveNormGroup
    intervalGroup) (lineGroup : PositiveLineGroup intervalGroup normGroup) where
  /-- Retained `PositivePrefixComparedData` sub-bundle. -/
  prefixComparedData : PositivePrefixComparedData intervalGroup normGroup lineGroup
  /-- Retained `PositivePotentialData` sub-bundle. -/
  potentialData : PositivePotentialData intervalGroup normGroup lineGroup prefixComparedData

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
      (source : BranchAt curve) (included : curve.point source.time ≠ 0)
      (integral : PrimitivePath.Integral (Word.primitive (.nil source included : Word differential source [])))
      (potential period : CoherentNamed) {start stop : Rational} (prepared : Prepared curve start stop)
      (scan : Turn.Path.Winding.Comparison prepared.edge (1 : Rational))
      (source_eq : source.time = start) (terminal_eq : source.time = stop)
      (differential_eq : prepared.differential = differential) :
      SourceReading.Witness integral potential potential period scan.traversal.crossings
        (SourceReading.emptyWordComparison source included integral potential period prepared scan
          source_eq terminal_eq)
  /-- Retain the original stationary word and its independently prepared physical scan. -/
  | stationary
      (wordData : StationaryWordWitness)
      (scanData : StationaryScanWitness wordData)
      (entryData : StationaryEntryWitness wordData scanData)
      (exitData : StationaryExitWitness wordData scanData)
      (periodData : StationaryPeriodWitness wordData scanData) :
      SourceReading.Witness periodData.integral entryData.potential exitData.potential
        periodData.complexPeriod scanData.scan.traversal.crossings
        (Word.Oriented.stationary_reading wordData.word wordData.same wordData.prepared scanData.scan
          scanData.source_eq scanData.terminal_eq scanData.canonical scanData.period scanData.period_eq
          scanData.periodFold scanData.periodGeometric_eq entryData.obs exitData.obs entryData.compared
          exitData.compared entryData.positive exitData.positive entryData.potential exitData.potential
          entryData.potential_eq exitData.potential_eq periodData.integral periodData.geometric
          periodData.geometric_eq periodData.periodOutput_eq periodData.complexPeriod periodData.periodName_eq)
  /-- Retain the actual oriented-word radius/canonical source factory. -/
  | word
      {wordCover : RadiusWitness.WordCoverBundle}
      {stageGeom : RadiusWitness.StageGeometryBundle}
      {stageRadial : RadiusWitness.StageRadialBundle wordCover stageGeom}
      {canonical : RadiusWitness.CanonicalBundle wordCover stageGeom stageRadial}
      {radius : RadiusWitness.RadiusBundle wordCover stageGeom stageRadial canonical}
      {assembly : RadiusWitness.ReadingAssemblyBundle wordCover stageGeom stageRadial canonical radius}
      (actual : Endpoint.Reading wordCover.wordIntegral.integral.output assembly.potentials.entryPotential
        assembly.potentials.exitPotential assembly.potentials.period canonical.scan.whole.traversal.crossings)
      (actual_eq : HEq actual (@Word.Oriented.radius_canonical_reading_ofObservations wordCover.unitProgram.unit
        wordCover.unitProgram.head wordCover.unitProgram.view wordCover.unitProgram.head_eq
        wordCover.unitProgram.view_eq wordCover.unitProgram.compared wordCover.unitProgram.compared_eq
        wordCover.unitCalibration.calibrationContext wordCover.unitCalibration.calibration
        wordCover.unitCalibration.periodName wordCover.unitCalibration.period_eq wordCover.unitCalibration.row
        wordCover.unitCalibration.row_eq wordCover.wordBase.curve wordCover.wordBase.start wordCover.wordBase.stop
        wordCover.wordBase.first wordCover.wordBase.targets wordCover.wordBase.prepared wordCover.wordBase.word
        wordCover.wordBase.positions wordCover.wordBase.positions_eq wordCover.wordDeriv.partials
        wordCover.wordDeriv.partials_eq wordCover.wordDeriv.raw wordCover.wordDeriv.raw_eq
        wordCover.wordDeriv.defined wordCover.wordDeriv.singletons wordCover.wordDeriv.initialTime_eq
        wordCover.wordDeriv.terminalTime_eq wordCover.wordParam.factor wordCover.wordParam.factor_eq
        wordCover.wordParam.spanNonzero wordCover.wordParam.parameter wordCover.wordParam.tangent
        wordCover.wordParam.parameter_eq wordCover.wordParam.tangent_eq wordCover.wordParam.inside
        wordCover.wordBounds.tangentBound wordCover.wordBounds.displacementBound wordCover.wordBounds.remainderBound
        wordCover.wordBounds.tangent_le wordCover.wordBounds.displacement wordCover.wordBounds.remainder
        wordCover.wordIntegral.path wordCover.wordIntegral.path_eq wordCover.wordIntegral.integral
        wordCover.wordIntegral.sourceGeometric wordCover.wordIntegral.referenceGeometric
        wordCover.wordIntegral.projected wordCover.wordIntegral.source_eq wordCover.wordIntegral.sourceComparison
        wordCover.wordIntegral.comparison_eq wordCover.wordIntegral.projection_eq wordCover.coverBank.interval
        wordCover.coverBank.cover wordCover.coverBank.leaves wordCover.coverBank.physical wordCover.coverBank.floor
        wordCover.coverBank.upper wordCover.coverBank.numeratorFactor wordCover.coverBank.bank
        wordCover.coverBank.referenceGeometric_eq wordCover.coverNorm.sourceMeaning
        wordCover.coverNorm.sourceMeaning_eq wordCover.coverNorm.initial_eq wordCover.coverNorm.terminal_eq
        wordCover.coverNorm.proper wordCover.coverNorm.reciprocal wordCover.coverNorm.reciprocal_eq
        wordCover.coverNorm.normalized wordCover.coverNorm.count_eq wordCover.coverNorm.normalized_eq
        wordCover.coverOutput.coverWord wordCover.coverOutput.coverWord_eq wordCover.coverOutput.leafOutput
        wordCover.coverOutput.leafOutput_eq wordCover.coverOutput.leafGeometric
        wordCover.coverOutput.leafGeometric_eq wordCover.coverOutput.coverComparison
        wordCover.coverOutput.coverComparison_eq stageGeom.charts.count stageGeom.charts.curves
        stageGeom.charts.intervals stageGeom.charts.preparations stageGeom.charts.imaginary
        stageGeom.charts.partials stageGeom.charts.partials_eq stageGeom.frame.pivots stageGeom.frame.transverses
        stageGeom.frame.pivotDerivatives stageGeom.frame.transverseDerivatives stageGeom.frame.pivots_eq
        stageGeom.frame.transverses_eq stageGeom.frame.pivotDerivatives_eq stageGeom.frame.transverseDerivatives_eq
        stageGeom.cells.radii stageGeom.cells.factors stageGeom.cells.factors_eq stageGeom.cells.cells
        stageGeom.cells.cellPivots_eq stageGeom.cells.cellTransverses_eq stageGeom.cells.entryPoints
        stageGeom.cells.exitPoints stageGeom.cells.entryPoints_eq stageGeom.cells.exitPoints_eq
        stageGeom.quotients.defined stageGeom.quotients.chords_eq stageGeom.quotients.chordIntervals_eq
        stageGeom.quotients.values stageGeom.quotients.floors stageGeom.quotients.cellFloors_eq
        stageGeom.quotients.chordFloors_eq stageGeom.quotients.radiusBounds stageGeom.programs.programs
        stageGeom.programs.common stageGeom.programs.inputHeads stageGeom.programs.chordHeads
        stageGeom.programs.inputHeads_eq stageGeom.programs.chordHeads_eq stageGeom.affine.raw
        stageGeom.affine.raw_eq stageGeom.affine.boundMin stageGeom.affine.boundMax stageGeom.affine.numeratorBound
        stageGeom.affine.sources stageGeom.affine.sourcePrograms_eq stageGeom.chordMetric.chords
        stageGeom.chordMetric.pivots stageGeom.chordMetric.pivots_eq stageGeom.chordMetric.minimum
        stageGeom.chordMetric.ceiling stageGeom.chordMetric.minimum_eq stageGeom.chordMetric.ceiling_eq
        stageGeom.chordMetric.expressions stageGeom.chordSeries.expressions_eq stageGeom.chordSeries.numeratorBound
        stageGeom.chordSeries.numeratorBound_eq stageGeom.chordSeries.reciprocal stageGeom.chordSeries.reciprocal_eq
        stageGeom.chordSeries.scaled stageGeom.chordSeries.residual stageGeom.chordSeries.scaled_eq
        stageGeom.chordSeries.residual_eq stageGeom.common.chordBlock stageGeom.common.chordBlock_eq
        stageGeom.common.chordConstructor_eq stageGeom.common.commonMin stageGeom.common.commonMax
        stageGeom.common.commonBound stageGeom.common.commonSources stageGeom.common.common_eq
        stageRadial.vertices.vertex stageRadial.vertices.point stageRadial.vertices.starts
        stageRadial.vertices.finishes stageRadial.vertices.pointEntry_eq stageRadial.vertices.pointExit_eq
        stageRadial.vertices.radialCurves stageRadial.vertices.radialCurves_eq stageRadial.radialBank.whole
        stageRadial.radialBank.partitions stageRadial.radialBank.banks stageRadial.radialBank.physical
        stageRadial.radialBank.physical_eq stageRadial.radialBank.programs stageRadial.radialBank.programs_eq
        stageRadial.radialBank.chordPrograms stageRadial.radialBank.chordPrograms_eq stageRadial.wordOutput.word
        stageRadial.wordOutput.chordOutput stageRadial.wordOutput.radialOutput
        stageRadial.wordOutput.sourceOutput_eq stageRadial.wordOutput.chordOutput_eq
        stageRadial.wordOutput.radialOccurrences stageRadial.wordOutput.radialInventory
        stageRadial.wordOutput.radialOutput_eq stageRadial.radialHeads.chordHeads
        stageRadial.radialHeads.chordHeads_eq stageRadial.radialHeads.radialHeads
        stageRadial.radialHeads.radialHeads_eq stageRadial.radialHeads.radialRows
        stageRadial.radialHeads.radialRows_eq stageRadial.radialHeads.chordGeometric
        stageRadial.radialHeads.radialGeometric stageRadial.radialHeads.chordGeometric_eq
        stageRadial.radialHeads.radialGeometric_eq stageRadial.comparison.radialComparison
        stageRadial.comparison.radialComparison_eq stageRadial.comparison.sourceComparison
        stageRadial.comparison.sourceGeometric stageRadial.comparison.sourceGeometric_eq
        stageRadial.comparison.sourceChordGeometric_eq stageRadial.comparison.sourceComparison_eq
        stageRadial.controllers.sourceFields stageRadial.controllers.sourceController
        stageRadial.controllers.sourceController_eq stageRadial.controllers.radialFields
        stageRadial.controllers.radialController stageRadial.controllers.radialController_eq canonical.scan.chords
        canonical.scan.whole canonical.scan.interval_eq canonical.scan.cover_eq canonical.scan.domain
        canonical.scan.entryPoint canonical.scan.exitPoint canonical.scan.entryPoint_eq canonical.scan.exitPoint_eq
        canonical.matrices.entryDefined canonical.matrices.exitDefined canonical.matrices.partitions
        canonical.matrices.radial canonical.matrices.matrices canonical.matrices.restricted
        canonical.matrices.minimum canonical.matrices.matrix_eq canonical.matrices.restricted_eq
        canonical.matrices.minimum_eq canonical.programs.physicalRows canonical.programs.physical_eq
        canonical.programs.projectedRows canonical.programs.programs canonical.programs.programs_eq
        canonical.programs.word canonical.programs.word_eq canonical.programs.source canonical.programs.period
        canonical.programs.period_eq canonical.endpoints.occurrences canonical.endpoints.occurrences_eq
        canonical.endpoints.geometric_eq canonical.endpoints.entryPrefix canonical.endpoints.exitPrefix
        canonical.endpoints.entryRaw canonical.endpoints.exitRaw canonical.endpoints.periodFold
        canonical.endpoints.entryFold canonical.endpoints.exitFold canonical.foldLaws.entryRaw_eq
        canonical.foldLaws.exitRaw_eq canonical.foldLaws.periodGeometric_eq canonical.foldLaws.entryFold_eq
        canonical.foldLaws.exitFold_eq canonical.foldLaws.heads canonical.foldLaws.heads_eq
        canonical.foldLaws.quarters canonical.foldLaws.quarters_eq canonical.outputs.entryOutput
        canonical.outputs.exitOutput canonical.outputs.entryOutput_eq canonical.outputs.exitOutput_eq
        canonical.outputs.sourceOutput_eq canonical.outputs.entryRawOutput canonical.outputs.exitRawOutput
        canonical.outputs.periodOutput_eq canonical.reading.controller canonical.reading.controller_eq
        canonical.reading.reading canonical.reading.reading_eq canonical.reading.scanner
        canonical.reading.scanner_eq canonical.reading.coveredPair canonical.reading.coveredPair_eq
        canonical.reading.wholeProjected canonical.reading.wholeProjected_eq radius.expr.conjugated
        radius.expr.radius radius.expr.numerator radius.expr.denominator radius.expr.numeratorDeriv
        radius.expr.denominatorDeriv radius.expr.numerator_eq radius.expr.denominator_eq
        radius.expr.numeratorDeriv_eq radius.expr.denominatorDeriv_eq radius.range.lowBound radius.range.highBound
        radius.range.factor radius.range.ordered radius.range.factor_eq radius.range.expression radius.range.refMin
        radius.range.refMax radius.range.referenceBound radius.range.referenceBounds radius.kernel.reference
        radius.kernel.reference_eq radius.kernel.kernel radius.kernel.singletons radius.kernel.inside
        radius.kernel.tangentBound radius.kernel.displacementBound radius.kernel.remainderBound
        radius.kernel.tangent_le radius.endpoint.displacement radius.endpoint.remainder
        radius.endpoint.endpointInterval radius.endpoint.endpointEntry radius.endpoint.endpointExit
        radius.endpoint.endpointInside radius.endpoint.endpointMin radius.endpoint.endpointMax
        radius.endpoint.endpointBound radius.endpoint.endpointSource radius.trace.referenceCell
        radius.trace.referenceCell_eq radius.trace.actual radius.trace.actual_eq radius.trace.endpointGeometric
        radius.trace.trace radius.trace.endpointOutput radius.trace.endpoint_eq radius.trace.endpointOutput_eq
        radius.trace.endpointComparison radius.payment.endpointComparison_eq radius.payment.trace_eq
        radius.payment.payment radius.payment.payment_eq radius.payment.radiusCompared
        radius.payment.radiusCompared_eq radius.payment.referenceCoefficient radius.payment.entryNorm
        radius.payment.exitNorm radius.norms.entryNorm_eq radius.norms.exitNorm_eq radius.norms.entryDefined
        radius.norms.exitDefined radius.norms.entryPositive radius.norms.exitPositive radius.norms.physical
        radius.norms.traceOutput radius.norms.difference radius.pairs.traceOutput_eq radius.pairs.difference_eq
        radius.pairs.physicalCompared radius.pairs.physicalCompared_eq radius.pairs.endpointCompared
        radius.pairs.endpointCompared_eq radius.pairs.pair radius.pairs.pair_eq radius.pairs.angularCompared
        radius.pairs.angularCompared_eq assembly.potentials.entryName assembly.potentials.exitName
        assembly.potentials.period assembly.potentials.entryPotential assembly.potentials.exitPotential
        assembly.potentials.reading assembly.potentials.entryName_eq assembly.potentials.exitName_eq
        assembly.potentials.period_eq assembly.potentials.entryPotential_eq assembly.grouping.exitPotential_eq
        assembly.grouping.reading_eq assembly.grouping.traceCompared assembly.grouping.traceCompared_eq
        assembly.grouping.reconstruction assembly.grouping.reconstruction_eq assembly.grouping.grouping
        assembly.grouping.grouping_eq)) :
      SourceReading.Witness wordCover.wordIntegral.integral assembly.potentials.entryPotential
        assembly.potentials.exitPotential assembly.potentials.period canonical.scan.whole.traversal.crossings
        actual
  /-- Retain the genuine original Circle period factory and its independent four-quarter scan bank. -/
  | unitLoop
      {seedData : LoopSeedWitness}
      {sourceData : LoopSourceWitness seedData}
      {kernelData : LoopKernelWitness}
      {obsData : LoopObservationWitness seedData sourceData kernelData}
      {sumData : LoopSumWitness seedData sourceData kernelData obsData}
      {compData : LoopComparisonWitness seedData sourceData kernelData obsData sumData}
      {redData : LoopReductionWitness}
      (sourceCompared : NamedEquivalent sourceData.integral.output.name compData.result.name)
      (sourceComparedOriginal : sourceCompared = Circle.Logarithm.unitLoop_period_ofComparisons seedData.diamond
        seedData.seed sourceData.loop sourceData.loop_eq sourceData.programs sourceData.programs_eq
        sourceData.integral kernelData.eastDiff kernelData.northDiff kernelData.westDiff kernelData.southDiff
        kernelData.kernelProgram kernelData.kernelAdmitted kernelData.kernels kernelData.scaledPrograms
        kernelData.kernels_eq obsData.scaled_eq obsData.diamondObservations obsData.kernelObservations
        obsData.observations obsData.diamondObservations_eq obsData.kernelObservations_eq obsData.observations_eq
        obsData.diamondOutput obsData.kernelOutput sumData.scaledOutput sumData.kernelGeometric
        sumData.scaledGeometric sumData.diamond_eq sumData.kernel_eq sumData.output_eq sumData.kernelGeometric_eq
        sumData.scaledGeometric_eq sumData.unscaledGeometric sumData.unscaledGeometric_eq compData.comparison
        compData.comparison_eq compData.scaling compData.scaling_eq compData.increment compData.increment_eq
        compData.result compData.result_eq)
      (anchor : CoherentNamed)
      (actual : Endpoint.Reading sourceData.integral.output anchor anchor compData.result
        ((redData.eastReduction.1.traversal.crossings + redData.northReduction.1.traversal.crossings) +
        (redData.westReduction.1.traversal.crossings + redData.southReduction.1.traversal.crossings)))
      (actualOriginal : actual = @SourceReading.unitLoop_ofComparisons seedData.diamond seedData.seed
        sourceData.loop sourceData.loop_eq sourceData.programs sourceData.programs_eq sourceData.integral
        kernelData.eastDiff kernelData.northDiff kernelData.westDiff kernelData.southDiff kernelData.kernelProgram
        kernelData.kernelAdmitted kernelData.kernels kernelData.scaledPrograms kernelData.kernels_eq
        obsData.scaled_eq obsData.diamondObservations obsData.kernelObservations obsData.observations
        obsData.diamondObservations_eq obsData.kernelObservations_eq obsData.observations_eq obsData.diamondOutput
        obsData.kernelOutput sumData.scaledOutput sumData.kernelGeometric sumData.scaledGeometric sumData.diamond_eq
        sumData.kernel_eq sumData.output_eq sumData.kernelGeometric_eq sumData.scaledGeometric_eq
        sumData.unscaledGeometric sumData.unscaledGeometric_eq compData.comparison compData.comparison_eq
        compData.scaling compData.scaling_eq compData.increment compData.increment_eq compData.result
        compData.result_eq redData.eastPrepared redData.northPrepared redData.westPrepared redData.southPrepared
        redData.eastReduction redData.northReduction redData.westReduction redData.southReduction sourceCompared
        sourceComparedOriginal anchor) :
      SourceReading.Witness sourceData.integral anchor anchor compData.result
        ((redData.eastReduction.1.traversal.crossings + redData.northReduction.1.traversal.crossings) +
        (redData.westReduction.1.traversal.crossings + redData.southReduction.1.traversal.crossings)) actual
  /-- Adopt the same original source programme word and saved whole output under its own retained Integral. -/
  | onIntegral
      {start finish : CoherentNamed} {path : PrimitivePath start finish} {integral : PrimitivePath.Integral path}
      {firstPotential lastPotential period : CoherentNamed} {count : Int}
      {source : Endpoint.Reading integral.output firstPotential lastPotential period count}
      (original : SourceReading.Witness integral firstPotential lastPotential period count source)
      (transfer : IntegralTransferWitness integral firstPotential lastPotential period count source) :
      SourceReading.Witness transfer.target firstPotential lastPotential period transfer.targetCount transfer.actual
  /-- Retain the genuine positive-axis local primitive, norm, Prefix and independent-scan factory. -/
  | positive
      {intervalGroup : PositiveIntervalGroup}
      {normGroup : PositiveNormGroup intervalGroup}
      {lineGroup : PositiveLineGroup intervalGroup normGroup}
      {potGroup : PositivePotentialGroup intervalGroup normGroup lineGroup}
      (actual : Endpoint.Reading lineGroup.scanData.integral.output potGroup.potentialData.entryPotential
        potGroup.potentialData.exitPotential potGroup.potentialData.complexPeriod
        lineGroup.scanData.scan.traversal.crossings)
      (actual_eq : HEq actual (@SourceReading.positive_interval_ofObservations intervalGroup.unitData.unit
        intervalGroup.unitData.head intervalGroup.unitData.view intervalGroup.unitData.head_eq
        intervalGroup.unitData.view_eq intervalGroup.unitData.compared intervalGroup.unitData.compared_eq
        intervalGroup.calibData.calibrationContext intervalGroup.calibData.calibration
        intervalGroup.calibData.periodName intervalGroup.calibData.period_eq intervalGroup.calibData.row
        intervalGroup.calibData.row_eq intervalGroup.intervalData.value intervalGroup.intervalData.positive
        intervalGroup.intervalData.input intervalGroup.intervalData.squared intervalGroup.intervalData.scaled
        intervalGroup.intervalData.outerMin intervalGroup.intervalData.outerMax
        intervalGroup.intervalData.outerPositive intervalGroup.intervalData.outerOrdered
        intervalGroup.outerData.outer intervalGroup.outerData.oneInside intervalGroup.outerData.valueInside
        intervalGroup.outerData.squareInside intervalGroup.outerData.stages intervalGroup.outerData.sourceCompared
        intervalGroup.outerData.sourceCompared_eq intervalGroup.outerData.name normGroup.logNameData.squaredName
        normGroup.logNameData.oneName normGroup.logNameData.name_eq normGroup.logNameData.squaredName_eq
        normGroup.logNameData.oneName_eq normGroup.logNameData.oneZero normGroup.logNameData.oneZero_eq
        normGroup.logNameData.inputInterval normGroup.logNameData.squaredInterval
        normGroup.normData.inputInterval_eq normGroup.normData.squaredInterval_eq normGroup.normData.normCompared
        normGroup.normData.normCompared_eq normGroup.normData.argument normGroup.normData.argument_eq
        normGroup.normData.argumentBound normGroup.localData.argumentCoordinate normGroup.localData.argumentStages
        normGroup.localData.sourceProgram normGroup.localData.sourceProgram_eq normGroup.localData.sourceHead
        normGroup.localData.sourceGeometric normGroup.localData.argumentSource normGroup.localData.sourceHead_eq
        normGroup.localData.sourceGeometric_eq normGroup.primitiveData.argumentSource_eq
        normGroup.primitiveData.sourceComparison normGroup.primitiveData.sourceComparison_eq
        normGroup.primitiveData.primitiveCompared normGroup.primitiveData.primitiveCompared_eq
        normGroup.primitiveData.chart normGroup.primitiveData.chart_eq normGroup.chartData.chartExponent
        normGroup.chartData.scaledInput normGroup.chartData.scaledInput_eq normGroup.chartData.factor_eq
        normGroup.chartData.correction normGroup.chartData.correction_eq normGroup.chartData.positiveCompared
        normGroup.chartData.positiveCompared_eq lineGroup.wordBase.differential lineGroup.wordBase.entryBranch
        lineGroup.wordBase.exitBranch lineGroup.wordBase.word lineGroup.wordData.path lineGroup.wordData.path_eq
        lineGroup.wordData.entryPoint lineGroup.wordData.exitPoint lineGroup.scanData.integral
        lineGroup.scanData.programs_eq lineGroup.scanData.wholeOutput_eq lineGroup.scanData.prepared
        lineGroup.scanData.scan lineGroup.scanData.canonical lineGroup.scanData.period
        lineGroup.scanData.periodProgram_eq lineGroup.canonData.periodFold lineGroup.canonData.periodOutput
        lineGroup.canonData.periodGeometric lineGroup.canonData.phase lineGroup.canonData.unitPhase
        lineGroup.canonData.initialPrefix lineGroup.canonData.head lineGroup.canonData.head_eq
        lineGroup.prefixData.raw lineGroup.prefixData.rawOutput lineGroup.prefixData.rawGeometric
        lineGroup.prefixData.fold lineGroup.prefixData.fold_eq lineGroup.prefixData.endpoint
        lineGroup.prefixData.endpoint_eq lineGroup.prefixData.endpointFold_eq
        potGroup.prefixComparedData.quarterHeads potGroup.prefixComparedData.quarters_eq
        potGroup.prefixComparedData.rawCompared potGroup.prefixComparedData.rawCompared_eq
        potGroup.prefixComparedData.periodCompared potGroup.prefixComparedData.periodCompared_eq
        potGroup.prefixComparedData.prefixCompared potGroup.prefixComparedData.prefixCompared_eq
        potGroup.prefixComparedData.prefixZero potGroup.prefixComparedData.prefixZero_eq
        potGroup.potentialData.entryPotential potGroup.potentialData.exitPotential
        potGroup.potentialData.complexPeriod potGroup.potentialData.entryPotential_eq
        potGroup.potentialData.exitPotential_eq potGroup.potentialData.complexPeriod_eq
        potGroup.potentialData.firstZero potGroup.potentialData.firstZero_eq)) :
      SourceReading.Witness lineGroup.scanData.integral potGroup.potentialData.entryPotential
        potGroup.potentialData.exitPotential potGroup.potentialData.complexPeriod
        lineGroup.scanData.scan.traversal.crossings actual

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
    (source : BranchAt curve) (included : curve.point source.time ≠ 0)
    (integral : PrimitivePath.Integral (Word.primitive (.nil source included : Word differential source [])))
    (potential period : CoherentNamed) {start stop : Rational} (prepared : Prepared curve start stop)
    (scan : Turn.Path.Winding.Comparison prepared.edge (1 : Rational))
    (source_eq : source.time = start) (terminal_eq : source.time = stop)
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
    (source : BranchAt curve) (included : curve.point source.time ≠ 0)
    (integral : PrimitivePath.Integral (Word.primitive (.nil source included : Word differential source [])))
    (potential period : CoherentNamed) {start stop : Rational} (prepared : Prepared curve start stop)
    (scan : Turn.Path.Winding.Comparison prepared.edge (1 : Rational))
    (source_eq : source.time = start) (terminal_eq : source.time = stop)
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
  ⟨actual,
    SourceReading.Witness.onIntegral source.property
      ⟨targetStart, targetFinish, targetPath, target, programsOriginal, outputOriginal,
        targetCount, countOriginal, actual, actualOriginal⟩⟩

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
  unit.program unitHead unitView unitOriginal unitViewOriginal}

variable {calibrationContext : Calibration.Context unit.program unitHead unitView unitOriginal
  unitViewOriginal unitCompared unitComparedOriginal}
variable (calibration : Calibration calibrationContext)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = Dyadic.Name.logTwo)
    (row : NamedEquivalent unitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) periodName).name)
    (rowOriginal : row = Calibration.unitReading calibration periodName periodOriginal)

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
    (firstPoint : firstBranch.time = 1) (lastPoint : (Word.Oriented.terminal word).time = value)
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
      unitOriginal unitViewOriginal unitCompared unitComparedOriginal calibrationContext calibration periodName
      periodOriginal row rowOriginal value positive input squared scaled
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
  let intervalGroup_unitData : PositiveUnitData :=
    ⟨unit, unitHead, unitView, unitOriginal, unitViewOriginal, unitCompared, unitComparedOriginal⟩
  let intervalGroup_calibData : PositiveCalibData intervalGroup_unitData :=
    ⟨calibrationContext, calibration, periodName, periodOriginal, row, rowOriginal⟩
  let intervalGroup_intervalData : PositiveIntervalData :=
    ⟨value, positive, input, squared, scaled, outerFirst, outerLast, outerPositive, outerOrdered⟩
  let intervalGroup_outerData : PositiveOuterData intervalGroup_intervalData :=
    ⟨outer, oneInside, valueInside, squareInside, stages, sourceCompared, sourceComparedOriginal, name⟩
  let intervalGroup : PositiveIntervalGroup :=
    ⟨intervalGroup_unitData, intervalGroup_calibData, intervalGroup_intervalData, intervalGroup_outerData⟩
  let normGroup_logNameData : PositiveLogNameData intervalGroup :=
    ⟨squaredName, oneName, nameOriginal, squaredNameOriginal, oneNameOriginal, oneZero, oneZeroOriginal,
      inputInterval, squaredInterval⟩
  let normGroup_normData : PositiveNormData intervalGroup normGroup_logNameData :=
    ⟨inputIntervalOriginal, squaredIntervalOriginal, normCompared, normComparedOriginal, argument, argumentOriginal,
      argumentBound⟩
  let normGroup_localData : PositiveLocalData intervalGroup normGroup_logNameData normGroup_normData :=
    ⟨argumentCoordinate, argumentStages, sourceProgram, sourceProgramOriginal, sourceHead, sourceGeometric,
      argumentSource, sourceHeadOriginal, sourceGeometricOriginal⟩
  let normGroup_primitiveData : PositivePrimitiveData intervalGroup normGroup_logNameData normGroup_normData
    normGroup_localData :=
    ⟨argumentSourceOriginal, sourceComparison, sourceComparisonOriginal, primitiveCompared,
      primitiveComparedOriginal, chart, chartOriginal⟩
  let normGroup_chartData : PositiveChartData intervalGroup normGroup_logNameData normGroup_normData
    normGroup_localData normGroup_primitiveData :=
    ⟨chartExponent, scaledInput, scaledInputOriginal, factorOriginal, correction, correctionOriginal,
      positiveCompared, positiveComparedOriginal⟩
  let normGroup : PositiveNormGroup intervalGroup :=
    ⟨normGroup_logNameData, normGroup_normData, normGroup_localData, normGroup_primitiveData, normGroup_chartData⟩
  let lineGroup_wordBase : PositiveWordBase (Line.imaginaryLine 0) :=
    ⟨differential, firstBranch, lastBranch, word⟩
  let lineGroup_wordData : PositiveWordData intervalGroup lineGroup_wordBase :=
    ⟨path, pathOriginal, firstPoint, lastPoint⟩
  let lineGroup_scanData : PositiveScanData intervalGroup normGroup lineGroup_wordBase lineGroup_wordData :=
    ⟨integral, programsOriginal, wholeOutputOriginal, prepared, scan, canonical, period, periodOriginalProgram⟩
  let lineGroup_canonData : PositiveCanonData intervalGroup normGroup lineGroup_wordBase lineGroup_wordData
      lineGroup_scanData :=
    ⟨periodFold, periodOutput, periodGeometric, phase, unitPhase, initialPrefix, head, headOriginal⟩
  let lineGroup_prefixData : PositivePrefixData intervalGroup normGroup lineGroup_wordBase lineGroup_wordData
      lineGroup_scanData lineGroup_canonData :=
    ⟨raw, rawOutput, rawGeometric, fold, foldOriginal, endpoint, endpointOriginal, endpointFoldOriginal⟩
  let lineGroup : PositiveLineGroup intervalGroup normGroup :=
    ⟨lineGroup_wordBase, lineGroup_wordData, lineGroup_scanData, lineGroup_canonData, lineGroup_prefixData⟩
  let potGroup_prefixComparedData : PositivePrefixComparedData intervalGroup normGroup lineGroup :=
    ⟨quarterHeads, rawCompared, periodCompared, prefixCompared, prefixZero,
      ⟨quartersOriginal, rawComparedOriginal, periodComparedOriginal, prefixComparedOriginal, prefixZeroOriginal⟩⟩
  let potGroup_potentialData : PositivePotentialData intervalGroup normGroup lineGroup potGroup_prefixComparedData
    :=
    ⟨firstPotential, lastPotential, complexPeriod, firstZero,
      ⟨firstPotentialOriginal, lastPotentialOriginal, complexPeriodOriginal, firstZeroOriginal⟩⟩
  let potGroup : PositivePotentialGroup intervalGroup normGroup lineGroup :=
    ⟨potGroup_prefixComparedData, potGroup_potentialData⟩
  @SourceReading.Witness.positive intervalGroup normGroup lineGroup potGroup actual actualOriginal

end PositiveFactory

section WordSource

/-- Certify the actual stationary word reading with its original scan and observation caches.

The physical preparation retains the word's differential; the factory derives
the endpoint comparison and traversal count from the supplied stationary word.
-/
theorem SourceReading.Original.ofStationary {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets)
    (same : ∀ index, (word.sourceIndex index).time = (word.targetIndex index).time)
    {start stop : Rational} (prepared : Prepared curve start stop)
    (scan : Turn.Path.Winding.Comparison prepared.edge 1)
    (source_eq : source.time = start) (terminal_eq : (terminal word).time = stop)
    (differential_eq : prepared.differential = differential)
    (canonical : Source 1) (period : Program Source.periodOperations)
    (periodOriginal : period = canonical.periodProgram)
    (periodFold : CoherentNamed × Geometric.GeometricApproximation)
    (periodGeometricOriginal : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (first : Source.Endpoint.Observation canonical periodFold scan.traversal.initial.direction)
    (last : Source.Endpoint.Observation canonical periodFold scan.traversal.terminal.direction)
    (firstCompared : NamedEquivalent first.fold.1.name (PeriodMatrix.geometricNamed first.fold.2).name)
    (lastCompared : NamedEquivalent last.fold.1.name (PeriodMatrix.geometricNamed last.fold.2).name)
    (firstPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point source.time))
    (lastPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point (terminal word).time))
    (firstPotential lastPotential : CoherentNamed)
    (firstOriginal : firstPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
        (Positive.Coherent.positiveLog (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point source.time))))
          (PositiveReal.exact _ firstPositive)))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) first.fold.1))
    (lastOriginal : lastPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
        (Positive.Coherent.positiveLog
          (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point (terminal word).time))))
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
  let wordData : StationaryWordWitness :=
    ⟨curve, differential, source, targets, word, same, start, stop, prepared⟩
  let scanData : StationaryScanWitness wordData :=
    ⟨scan, source_eq, terminal_eq, differential_eq, canonical, period, periodOriginal, periodFold,
      periodGeometricOriginal⟩
  let entryData : StationaryEntryWitness wordData scanData :=
    ⟨first, firstCompared, firstPositive, firstPotential, firstOriginal⟩
  let exitData : StationaryExitWitness wordData scanData :=
    ⟨last, lastCompared, lastPositive, lastPotential, lastOriginal⟩
  let periodData : StationaryPeriodWitness wordData scanData :=
    ⟨integral, geometric, geometricOriginal, periodOutputOriginal, complexPeriod, periodNameOriginal⟩
  SourceReading.Witness.stationary wordData scanData entryData exitData periodData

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
  {unitCalibrationContext :
    Calibration.Context unit.program unitUnitHead unitUnitView unitUnitOriginal
    unitUnitViewOriginal unitUnitCompared unitUnitComparedOriginal}
  {unitCalibration : Calibration unitCalibrationContext}
  {unitPeriodName :
    CoherentNamed}
  {unitPeriodOriginal :
    unitPeriodName.name = Dyadic.Name.logTwo}
  {unitRow :
    NamedEquivalent unitUnitHead.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) unitPeriodName).name}
  {unitRowOriginal :
    unitRow = Calibration.unitReading unitCalibration unitPeriodName unitPeriodOriginal}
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
    first.time = start}
  {lastOriginal :
    (Word.Oriented.terminal word).time = stop}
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
  {stageChordConstructorOriginal : ∀ index,
    segmentProgramOriginal (stagePreparations index 0) (stageCells index)
      ⟨⟨stageFirstPoints index, stageLastPoints index, stageCurves index 1, stageChords index,
          stageChordPivots index, stageChordMinimum index⟩,
        ⟨stageFirstPoints_original index, stageLastPoints_original index, stageDefined index,
          stageChords_original index, stageChordPivotsOriginal index, stageChordMinimumOriginal index⟩⟩
      ⟨stageChordCeiling index, stageChordCeilingOriginal index, stageChordExpressions index,
        stageChordExpressionsOriginal index, stageChordNumeratorBound index, stageChordNumeratorBoundOriginal index⟩
      ⟨⟨stageChordReciprocal index, stageChordScaled index, stageChordResidual index, stageChordBlock index⟩,
        ⟨stageChordReciprocalOriginal index, stageChordScaledOriginal index, stageChordResidualOriginal index,
          stageChordBlockOriginal index⟩⟩
      (stagePrograms index 1)}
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
  {stageRadialComparisonOriginal : stageRadialComparison =
    let stageSegments : Fin stageCount → SegmentOccurrence := fun index =>
      ⟨⟨stageCurves index, stageIntervals index, stagePreparations index, stageImaginary index,
          stagePartials index, stagePartials_original index, stagePivots index, stageTransverses index,
          stagePivotDerivatives index, stageTransverseDerivatives index⟩,
        ⟨⟨stageRadii index, stageFactors index, stageValues index, stageFloors index⟩,
          ⟨stagePivots_original index, stageTransverses_original index, stagePivotDerivatives_original index,
            stageTransverseDerivatives_original index, stageFactors_original index, stageRadiusBounds index⟩⟩,
        ⟨⟨stageCells index, stageFirstPoints index, stageLastPoints index⟩,
          ⟨stageFirstPoints_original index, stageLastPoints_original index, stageDefined index,
            stageChords_original index, stageChordIntervals_original index, stageChordFloors_original index⟩⟩,
        ⟨stagePrograms index, stageCommon index, stageSourceHeads index, stageTargetHeads index,
          stageSourceHeads_original index, stageTargetHeads_original index⟩⟩
    let stageSourceBundles : ∀ index, SegmentOccurrenceSourceBundle (stageSegments index).charts
        (stageSegments index).laws (stageSegments index).endpoints (stageSegments index).programs := fun index =>
      ⟨⟨stageRaw index, stageRawOriginal index, stageLower index, stageUpper index, stageNumeratorBound index,
          stageSources index, stageSourceProgramsOriginal index⟩,
        ⟨stageChords index, stageChordPivots index, stageChordPivotsOriginal index, stageChordMinimum index,
          stageChordMinimumOriginal index,
          ⟨stageChordCeiling index, stageChordCeilingOriginal index, stageChordExpressions index,
            stageChordExpressionsOriginal index, stageChordNumeratorBound index,
            stageChordNumeratorBoundOriginal index⟩,
          ⟨⟨stageChordReciprocal index, stageChordScaled index, stageChordResidual index, stageChordBlock index⟩,
            ⟨stageChordReciprocalOriginal index, stageChordScaledOriginal index, stageChordResidualOriginal index,
              stageChordBlockOriginal index⟩⟩,
          stageChordConstructorOriginal index⟩,
        ⟨stageCommonLower index, stageCommonUpper index, stageCommonBound index, stageCommonSources index,
          stageCommonOriginal index⟩⟩
    let stageVertices : RadialWordVertices (Vertex := stageVertex) stageSegments :=
      ⟨⟨stagePoint, stageStarts, stageFinishes, stageRadialCurves, stageRadialWhole, stageChordPrograms⟩,
        ⟨stagePointFirstOriginal, stagePointLastOriginal, stageRadialCurvesOriginal, stageChordProgramsOriginal⟩⟩
    let stageRadialBank : RadialCellBank stagePoint stageStarts stageFinishes stageRadialCurves :=
      ⟨stageRadialPartitions, stageRadialBanks, stageRadialPhysical, stageRadialPhysicalOriginal,
        stageRadialPrograms, stageRadialProgramsOriginal⟩
    partition_word_compare stageRadialCurves
      (fun index => Line.Radial.cuts (stagePoint (stageStarts index)) (stagePoint (stageFinishes index)))
      stageRadialPartitions (fun index => Line.Radial.cellAt (stageRadialPartitions.get index)) (fun _ _ => rfl)
      stageRadialWhole stageRadialPhysical stageChordPrograms stageRadialPrograms 1
      (canonicalChordAdmissions stageSegments stageSourceBundles stageVertices)
      (canonicalCellAdmissions stageRadialBank) stageRadialRows stageRadialRowsOriginal stageWord
      stageRadialOccurrences (stageRadialInventory.trans (Source.Primitive.wordCells_eq _ _))
      stageChordHeads stageChordHeadsOriginal stageRadialHeads stageRadialHeadsOriginal
      stageChordOutput stageRadialOutput stageChordGeometric stageRadialGeometric
      (canonicalChordOutputOriginal stageSegments stageVertices stageRadialBank
        ⟨stageWord, leafOutput, stageChordOutput, stageRadialOutput, stageSourceOutputOriginal,
          stageChordOutputOriginal, stageRadialOccurrences, stageRadialInventory, stageRadialOutputOriginal⟩)
      stageRadialOutputOriginal stageChordGeometricOriginal stageRadialGeometricOriginal}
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
  {stageSourceComparisonOriginal : stageSourceComparison =
    segment_word_compare_ofSourcesAndWholeObservations
      (fun index =>
        ⟨⟨stageCurves index, stageIntervals index, stagePreparations index, stageImaginary index,
            stagePartials index, stagePartials_original index, stagePivots index, stageTransverses index,
            stagePivotDerivatives index, stageTransverseDerivatives index⟩,
          ⟨⟨stageRadii index, stageFactors index, stageValues index, stageFloors index⟩,
            ⟨stagePivots_original index, stageTransverses_original index, stagePivotDerivatives_original index,
              stageTransverseDerivatives_original index, stageFactors_original index, stageRadiusBounds index⟩⟩,
          ⟨⟨stageCells index, stageFirstPoints index, stageLastPoints index⟩,
            ⟨stageFirstPoints_original index, stageLastPoints_original index, stageDefined index,
              stageChords_original index, stageChordIntervals_original index, stageChordFloors_original index⟩⟩,
          ⟨stagePrograms index, stageCommon index, stageSourceHeads index, stageTargetHeads index,
            stageSourceHeads_original index, stageTargetHeads_original index⟩⟩)
      (fun index => ⟨stageSourcePivots_original index, stageSourceTransverses_original index,
        stageSourceFloors_original index⟩)
      (fun index =>
        ⟨⟨stageRaw index, stageRawOriginal index, stageLower index, stageUpper index, stageNumeratorBound index,
            stageSources index, stageSourceProgramsOriginal index⟩,
          ⟨stageChords index, stageChordPivots index, stageChordPivotsOriginal index, stageChordMinimum index,
            stageChordMinimumOriginal index,
            ⟨stageChordCeiling index, stageChordCeilingOriginal index, stageChordExpressions index,
              stageChordExpressionsOriginal index, stageChordNumeratorBound index,
              stageChordNumeratorBoundOriginal index⟩,
            ⟨⟨stageChordReciprocal index, stageChordScaled index, stageChordResidual index, stageChordBlock index⟩,
              ⟨stageChordReciprocalOriginal index, stageChordScaledOriginal index, stageChordResidualOriginal index,
                stageChordBlockOriginal index⟩⟩,
            stageChordConstructorOriginal index⟩,
          ⟨stageCommonLower index, stageCommonUpper index, stageCommonBound index, stageCommonSources index,
            stageCommonOriginal index⟩⟩)
      stageWord leafOutput stageChordOutput stageSourceOutputOriginal stageChordOutputOriginal
      stageSourceGeometric stageChordGeometric stageSourceGeometricOriginal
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
  {canonicalControllerOriginal : canonicalController =
    let canonicalRadialBank : Chords.ChordsRadialBank canonicalChords :=
      ⟨⟨canonicalPartitions, canonicalRadial, canonicalMatrices, canonicalRestricted, canonicalMinimum,
          canonicalMatrixOriginal, canonicalRestrictedOriginal, canonicalMinimumOriginal⟩,
        ⟨canonicalPhysicalRows, canonicalPhysicalOriginal, canonicalProjectedRows, canonicalPrograms,
          canonicalProgramsOriginal⟩⟩
    Primitive.word_output_equivalent_of_prefixes
      canonicalSource canonicalPeriod canonicalPeriodOriginal
      (fun point : Canonical => point) canonicalChords.first canonicalChords.last canonicalChords.curves
      canonicalChords.curves_original canonicalChords.preparations canonicalChords.comparisons
      canonicalPartitions canonicalMatrices canonicalRestricted canonicalMinimum
      (Chords.saved_matrices canonicalChords canonicalRadialBank)
      (Chords.saved_restricted canonicalChords canonicalRadialBank)
      (Chords.saved_minimum canonicalChords canonicalRadialBank)
      canonicalPhysicalRows canonicalProjectedRows canonicalPrograms
      (Chords.saved_admitted canonicalChords canonicalRadialBank)
      (Chords.saved_path canonicalChords canonicalFirstPoint canonicalLastPoint canonicalFirstPointOriginal
        canonicalLastPointOriginal canonicalWord canonicalWordOriginal)
      canonicalOccurrences canonicalOccurrencesOriginal stageRadialGeometric canonicalGeometricOriginal
      canonicalWhole.traversal.initial.direction canonicalWhole.traversal.terminal.direction
      canonicalInitial canonicalTerminal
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
      canonicalQuarters canonicalQuartersOriginal canonicalInitialOutput canonicalTerminalOutput
      canonicalInitialOutputOriginal canonicalTerminalOutputOriginal stageRadialOutput
      canonicalSourceOutputOriginal canonicalFirstRawOutput canonicalLastRawOutput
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
  {canonicalScannerOriginal : canonicalScanner = Eq.mp
    (congrArg (fun target : CoherentNamed => Equivalence.NamedEquivalent stageRadialOutput.name target.name)
      canonicalReadingOriginal.symm)
    (Chords.output_equivalent_ofPrefixComparison canonicalChords
      ⟨canonicalWhole, canonicalIntervalOriginal, canonicalCoverOriginal, canonicalDomain⟩
      ⟨canonicalFirstPoint, canonicalLastPoint, canonicalFirstPointOriginal, canonicalLastPointOriginal,
        canonicalFirstDefined, canonicalLastDefined⟩
      ⟨⟨canonicalPartitions, canonicalRadial, canonicalMatrices, canonicalRestricted, canonicalMinimum,
          canonicalMatrixOriginal, canonicalRestrictedOriginal, canonicalMinimumOriginal⟩,
        ⟨canonicalPhysicalRows, canonicalPhysicalOriginal, canonicalProjectedRows, canonicalPrograms,
          canonicalProgramsOriginal⟩⟩
      ⟨⟨⟨canonicalWord, canonicalSource, canonicalPeriod, canonicalOccurrences, stageRadialGeometric,
            canonicalInitial, canonicalTerminal⟩,
          ⟨canonicalWordOriginal, canonicalPeriodOriginal, canonicalOccurrencesOriginal,
            canonicalGeometricOriginal⟩⟩,
        ⟨⟨canonicalFirstRaw, canonicalLastRaw, canonicalPeriodFold, canonicalFirstFold, canonicalLastFold⟩,
          ⟨canonicalFirstRawOriginal, canonicalLastRawOriginal, canonicalPeriodGeometricOriginal,
            canonicalFirstFoldOriginal, canonicalLastFoldOriginal⟩⟩,
        ⟨⟨canonicalHeads, canonicalQuarters, canonicalInitialOutput, canonicalTerminalOutput⟩,
          ⟨canonicalHeadsOriginal, canonicalQuartersOriginal, canonicalInitialOutputOriginal,
            canonicalTerminalOutputOriginal⟩⟩,
        ⟨stageRadialOutput, canonicalSourceOutputOriginal, canonicalFirstRawOutput, canonicalLastRawOutput,
          canonicalPeriodOutputOriginal⟩,
        canonicalController, canonicalControllerOriginal⟩)}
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
    radiusFactor first.time}
  {radiusEndpointLast :
    radiusEndpointInterval.finish =
    Quotient.normalize radiusNumerator radiusDenominator Primitive.unitInterval (-radiusLowerValue)
    radiusFactor (Word.Oriented.terminal word).time}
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
    radiusFirstNorm = Gaussian.Norm.Basic.normSq (curve.point first.time)}
  {radiusLastNormOriginal :
    radiusLastNorm = Gaussian.Norm.Basic.normSq (curve.point
    (Word.Oriented.terminal word).time)}
  {radiusFirstDefined :
    curve.denominatorAt first.time ≠ 0}
  {radiusLastDefined :
    curve.denominatorAt (Word.Oriented.terminal word).time ≠ 0}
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
    (unitCalibrationContext := unitCalibrationContext)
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
    (stageSourcePivots_original := stageSourcePivots_original)
    (stageSourceTransverses_original := stageSourceTransverses_original)
    (stageSourceFloors_original := stageSourceFloors_original)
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
        unitUnitOriginal unitUnitViewOriginal unitUnitCompared unitUnitComparedOriginal unitCalibrationContext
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
  let wordCover_unitProgram : RadiusWitness.UnitProgramData :=
    ⟨unit, unitUnitHead, unitUnitView, unitUnitOriginal, unitUnitViewOriginal, unitUnitCompared,
      unitUnitComparedOriginal⟩
  let wordCover_unitCalibration : RadiusWitness.UnitCalibrationData wordCover_unitProgram :=
    ⟨unitCalibrationContext, unitCalibration, unitPeriodName, unitPeriodOriginal, unitRow, unitRowOriginal⟩
  let wordCover_wordBase : RadiusWitness.WordBaseData :=
    ⟨curve, start, stop, first, targets, prepared, word, positions, positionsOriginal⟩
  let wordCover_wordDeriv : RadiusWitness.WordDerivativeData wordCover_wordBase :=
    ⟨partials, partialsOriginal, raw, rawOriginal, defined, singletons, firstOriginal, lastOriginal⟩
  let wordCover_wordParam : RadiusWitness.WordParamData wordCover_wordBase :=
    ⟨factor, factorOriginal, spanNonzero, parameter, tangent, parameterOriginal, tangentOriginal, inside⟩
  let wordCover_wordBounds : RadiusWitness.WordBoundsData wordCover_wordBase wordCover_wordParam :=
    ⟨tangentBound, displacementBound, remainderBound, tangent_le, displacement, remainder⟩
  let wordCover_wordIntegral : RadiusWitness.WordIntegralData wordCover_wordBase :=
    ⟨path, pathOriginal, integral, sourceGeometric, referenceGeometric, projected, sourceOriginal, sourceComparison,
      comparisonOriginal, projectionOriginal⟩
  let wordCover_coverBank : RadiusWitness.CoverBankData wordCover_wordBase wordCover_wordDeriv
      wordCover_wordIntegral :=
    ⟨interval, cover, leaves, physical, floor, upper, numeratorFactor, bank, referenceGeometricOriginal⟩
  let wordCover_coverNorm : RadiusWitness.CoverNormData wordCover_wordBase wordCover_wordDeriv wordCover_wordParam
      wordCover_wordBounds wordCover_wordIntegral wordCover_coverBank :=
    ⟨sourceMeaning, sourceMeaningOriginal, initial, terminal, proper, reciprocal, reciprocalOriginal, normalized,
      countOriginal, normalizedOriginal⟩
  let wordCover_coverOutput : RadiusWitness.CoverOutputData wordCover_wordBase wordCover_wordDeriv
      wordCover_wordParam wordCover_wordBounds wordCover_wordIntegral wordCover_coverBank wordCover_coverNorm :=
    ⟨coverWord, leafOutput, leafGeometric, coverComparison,
      ⟨coverWordOriginal, leafOutputOriginal, leafGeometricOriginal, coverComparisonOriginal⟩⟩
  let wordCover : RadiusWitness.WordCoverBundle :=
    ⟨wordCover_unitProgram, wordCover_unitCalibration, wordCover_wordBase, wordCover_wordDeriv, wordCover_wordParam,
      wordCover_wordBounds, wordCover_wordIntegral, wordCover_coverBank, wordCover_coverNorm, wordCover_coverOutput⟩
  let stageGeom_charts : RadiusWitness.StageChartData :=
    ⟨stageCount, stageCurves, stageIntervals, stagePreparations, stageImaginary, stagePartials,
      stagePartials_original⟩
  let stageGeom_frame : RadiusWitness.StageFrameData stageGeom_charts :=
    ⟨stagePivots, stageTransverses, stagePivotDerivatives, stageTransverseDerivatives,
      ⟨stagePivots_original, stageTransverses_original, stagePivotDerivatives_original,
        stageTransverseDerivatives_original⟩⟩
  let stageGeom_cells : RadiusWitness.StageCellData stageGeom_charts stageGeom_frame :=
    ⟨stageRadii, stageFactors, stageFactors_original, stageCells, stageSourcePivots_original,
      stageSourceTransverses_original, stageFirstPoints, stageLastPoints, stageFirstPoints_original,
      stageLastPoints_original⟩
  let stageGeom_quotients : RadiusWitness.StageQuotientData stageGeom_charts stageGeom_frame stageGeom_cells :=
    ⟨stageDefined, stageChords_original, stageChordIntervals_original, stageValues, stageFloors,
      stageSourceFloors_original, stageChordFloors_original, stageRadiusBounds⟩
  let stageGeom_programs : RadiusWitness.StageProgramData stageGeom_charts :=
    ⟨stagePrograms, stageCommon, stageSourceHeads, stageTargetHeads, stageSourceHeads_original,
      stageTargetHeads_original⟩
  let stageGeom_affine : RadiusWitness.StageAffineData stageGeom_charts stageGeom_programs :=
    ⟨stageRaw, stageRawOriginal, stageLower, stageUpper, stageNumeratorBound, stageSources,
      stageSourceProgramsOriginal⟩
  let stageGeom_chordMetric : RadiusWitness.StageChordMetricData stageGeom_charts stageGeom_frame stageGeom_cells :=
    ⟨stageChords, stageChordPivots, stageChordPivotsOriginal, stageChordMinimum, stageChordCeiling,
      stageChordMinimumOriginal, stageChordCeilingOriginal, stageChordExpressions⟩
  let stageGeom_chordSeries : RadiusWitness.StageChordSeriesData stageGeom_charts stageGeom_frame stageGeom_cells
      stageGeom_chordMetric :=
    ⟨stageChordNumeratorBound, stageChordReciprocal, stageChordScaled, stageChordResidual,
      ⟨stageChordExpressionsOriginal, stageChordNumeratorBoundOriginal, stageChordReciprocalOriginal,
        stageChordScaledOriginal, stageChordResidualOriginal⟩⟩
  let stageGeom_common : RadiusWitness.StageCommonData stageGeom_charts stageGeom_frame stageGeom_cells
      stageGeom_quotients stageGeom_programs stageGeom_chordMetric stageGeom_chordSeries :=
    ⟨stageChordBlock, stageChordBlockOriginal, stageChordConstructorOriginal, stageCommonLower, stageCommonUpper,
      stageCommonBound, stageCommonSources, stageCommonOriginal⟩
  let stageGeom : RadiusWitness.StageGeometryBundle :=
    ⟨stageGeom_charts, stageGeom_frame, stageGeom_cells, stageGeom_quotients, stageGeom_programs, stageGeom_affine,
      stageGeom_chordMetric, stageGeom_chordSeries, stageGeom_common⟩
  let stageRadial_vertices : RadiusWitness.StageVertexData stageGeom :=
    ⟨stageVertex, stagePoint, stageStarts, stageFinishes, stagePointFirstOriginal, stagePointLastOriginal,
      stageRadialCurves, stageRadialCurvesOriginal⟩
  let stageRadial_radialBank : RadiusWitness.StageRadialBankData stageGeom stageRadial_vertices :=
    ⟨stageRadialWhole, stageRadialPartitions, stageRadialBanks, stageRadialPhysical, stageRadialPhysicalOriginal,
      stageRadialPrograms, stageRadialProgramsOriginal, stageChordPrograms, stageChordProgramsOriginal⟩
  let stageRadial_wordOutput : RadiusWitness.StageWordOutputData wordCover stageGeom stageRadial_vertices
      stageRadial_radialBank :=
    ⟨stageWord, stageChordOutput, stageRadialOutput, stageSourceOutputOriginal, stageChordOutputOriginal,
      stageRadialOccurrences, stageRadialInventory, stageRadialOutputOriginal⟩
  let stageRadial_radialHeads : RadiusWitness.StageRadialHeadData wordCover stageGeom stageRadial_vertices
      stageRadial_radialBank stageRadial_wordOutput :=
    ⟨stageChordHeads, stageRadialHeads, stageRadialRows, stageChordGeometric, stageRadialGeometric,
      ⟨stageChordHeadsOriginal, stageRadialHeadsOriginal, stageRadialRowsOriginal,
        stageChordGeometricOriginal, stageRadialGeometricOriginal⟩⟩
  let stageRadial_comparison : RadiusWitness.StageComparisonData wordCover stageGeom stageRadial_vertices
      stageRadial_radialBank stageRadial_wordOutput stageRadial_radialHeads :=
    ⟨stageRadialComparison, stageRadialComparisonOriginal, stageSourceComparison, stageSourceGeometric,
      stageSourceGeometricOriginal, stageSourceChordGeometricOriginal, stageSourceComparisonOriginal⟩
  let stageRadial_controllers : RadiusWitness.StageControllerData wordCover stageGeom stageRadial_vertices
      stageRadial_radialBank stageRadial_wordOutput stageRadial_radialHeads stageRadial_comparison :=
    ⟨stageSourceFields, stageSourceController, stageSourceControllerOriginal, stageRadialFields,
      stageRadialController, stageRadialControllerOriginal⟩
  let stageRadial : RadiusWitness.StageRadialBundle wordCover stageGeom :=
    ⟨stageRadial_vertices, stageRadial_radialBank, stageRadial_wordOutput, stageRadial_radialHeads,
      stageRadial_comparison, stageRadial_controllers⟩
  let canonical_scan : RadiusWitness.CanonicalScanData wordCover :=
    ⟨canonicalChords, canonicalWhole, canonicalIntervalOriginal, canonicalCoverOriginal, canonicalDomain,
      canonicalFirstPoint, canonicalLastPoint, canonicalFirstPointOriginal, canonicalLastPointOriginal⟩
  let canonical_matrices : RadiusWitness.CanonicalMatrixData wordCover canonical_scan :=
    ⟨canonicalFirstDefined, canonicalLastDefined, canonicalPartitions, canonicalRadial, canonicalMatrices,
      canonicalRestricted, canonicalMinimum, canonicalMatrixOriginal, canonicalRestrictedOriginal,
      canonicalMinimumOriginal⟩
  let canonical_programs : RadiusWitness.CanonicalProgramData wordCover canonical_scan canonical_matrices :=
    ⟨canonicalPhysicalRows, canonicalPhysicalOriginal, canonicalProjectedRows, canonicalPrograms,
      canonicalProgramsOriginal, canonicalWord, canonicalWordOriginal, canonicalSource, canonicalPeriod,
      canonicalPeriodOriginal⟩
  let canonical_endpoints : RadiusWitness.CanonicalEndpointData wordCover stageGeom stageRadial canonical_scan
      canonical_matrices canonical_programs :=
    ⟨canonicalOccurrences, canonicalOccurrencesOriginal, canonicalGeometricOriginal, canonicalInitial,
      canonicalTerminal, canonicalFirstRaw, canonicalLastRaw, canonicalPeriodFold, canonicalFirstFold,
      canonicalLastFold⟩
  let canonical_foldLaws : RadiusWitness.CanonicalFoldLawData wordCover stageGeom stageRadial canonical_scan
      canonical_matrices canonical_programs canonical_endpoints :=
    ⟨canonicalFirstRawOriginal, canonicalLastRawOriginal, canonicalPeriodGeometricOriginal,
      canonicalFirstFoldOriginal, canonicalLastFoldOriginal, canonicalHeads, canonicalHeadsOriginal,
      canonicalQuarters, canonicalQuartersOriginal⟩
  let canonical_outputs : RadiusWitness.CanonicalOutputData wordCover stageGeom stageRadial canonical_scan
      canonical_matrices canonical_programs canonical_endpoints :=
    ⟨canonicalInitialOutput, canonicalTerminalOutput, canonicalInitialOutputOriginal,
      canonicalTerminalOutputOriginal, canonicalSourceOutputOriginal, canonicalFirstRawOutput,
      canonicalLastRawOutput, canonicalPeriodOutputOriginal⟩
  let canonical_reading : RadiusWitness.CanonicalReadingData wordCover stageGeom stageRadial canonical_scan
      canonical_matrices canonical_programs canonical_endpoints canonical_foldLaws canonical_outputs :=
    ⟨canonicalController, canonicalReading, canonicalScanner, coveredPair, wholeProjected,
      ⟨canonicalControllerOriginal, canonicalReadingOriginal, canonicalScannerOriginal, coveredPairOriginal,
        wholeProjectedOriginal⟩⟩
  let canonical : RadiusWitness.CanonicalBundle wordCover stageGeom stageRadial :=
    ⟨canonical_scan, canonical_matrices, canonical_programs, canonical_endpoints, canonical_foldLaws,
      canonical_outputs, canonical_reading⟩
  let radius_expr : RadiusWitness.RadiusExprData wordCover :=
    ⟨radiusConjugated, radiusRadius, radiusNumerator, radiusDenominator, radiusNumeratorDerivative,
      radiusDenominatorDerivative, ⟨radiusNumeratorOriginal, radiusDenominatorOriginal,
        radiusNumeratorDerivativeOriginal, radiusDenominatorDerivativeOriginal⟩⟩
  let radius_range : RadiusWitness.RadiusRangeData :=
    ⟨radiusLowerValue, radiusUpperValue, radiusFactor, radiusOrdered, radiusFactorOriginal, radiusExpression,
      radiusReferenceLower, radiusReferenceUpper, radiusReferenceBound, radiusReferenceBounds⟩
  let radius_kernel : RadiusWitness.RadiusKernelData wordCover radius_expr radius_range :=
    ⟨radiusReference, radiusReferenceOriginal, radiusKernel, radiusSingletons, radiusInside, radiusTangentBound,
      radiusDisplacementBound, radiusRemainderBound, radiusTangent_le⟩
  let radius_endpoint : RadiusWitness.RadiusEndpointData wordCover radius_expr radius_range radius_kernel :=
    ⟨radiusDisplacement, radiusRemainder, radiusEndpointInterval, radiusEndpointFirst, radiusEndpointLast,
      radiusEndpointInside, radiusEndpointLower, radiusEndpointUpper, radiusEndpointBound, radiusEndpointSource⟩
  let radius_trace : RadiusWitness.RadiusTraceData wordCover radius_expr radius_range radius_kernel radius_endpoint
      :=
    ⟨radiusReferenceCell, radiusReferenceCellOriginal, radiusActual, radiusActualOriginal, radiusEndpointGeometric,
      radiusTrace, radiusEndpointOutput, radiusEndpointOriginal, radiusEndpointOutputOriginal,
      radiusEndpointComparison⟩
  let radius_payment : RadiusWitness.RadiusPaymentData wordCover radius_expr radius_range radius_kernel
      radius_endpoint radius_trace :=
    ⟨radiusEndpointComparisonOriginal, radiusTraceOriginal, radiusPayment, radiusPaymentOriginal,
      radiusRadiusCompared, radiusRadiusComparedOriginal, radiusReferenceCoefficient, radiusFirstNorm,
      radiusLastNorm⟩
  let radius_norms : RadiusWitness.RadiusNormData wordCover radius_expr radius_range radius_kernel radius_endpoint
      radius_trace radius_payment :=
    ⟨radiusFirstNormOriginal, radiusLastNormOriginal, radiusFirstDefined, radiusLastDefined, radiusFirstPositive,
      radiusLastPositive, radiusPhysical, radiusTraceOutput, radiusDifference⟩
  let radius_pairs : RadiusWitness.RadiusPairData wordCover stageGeom stageRadial canonical radius_expr radius_range
      radius_kernel radius_endpoint radius_trace radius_payment radius_norms :=
    ⟨radiusPhysicalCompared, radiusEndpointCompared, radiusPair, angularCompared,
      ⟨radiusTraceOutputOriginal, radiusDifferenceOriginal, radiusPhysicalComparedOriginal,
        radiusEndpointComparedOriginal, radiusPairOriginal, angularComparedOriginal⟩⟩
  let radius : RadiusWitness.RadiusBundle wordCover stageGeom stageRadial canonical :=
    ⟨radius_expr, radius_range, radius_kernel, radius_endpoint, radius_trace, radius_payment, radius_norms,
      radius_pairs⟩
  let assembly_potentials : RadiusWitness.ReadingPotentialData wordCover stageGeom stageRadial canonical radius :=
    ⟨firstName, lastName, period, firstPotential, lastPotential, reading,
      ⟨firstNameOriginal, lastNameOriginal, periodOriginal, firstPotentialOriginal⟩⟩
  let assembly_grouping : RadiusWitness.ReadingGroupingData wordCover stageGeom stageRadial canonical radius
      assembly_potentials :=
    ⟨lastPotentialOriginal, readingOriginal, traceCompared, traceComparedOriginal, reconstruction,
      reconstructionOriginal, grouping, groupingOriginal⟩
  let assembly : RadiusWitness.ReadingAssemblyBundle wordCover stageGeom stageRadial canonical radius :=
    ⟨assembly_potentials, assembly_grouping⟩
  @SourceReading.Witness.word wordCover stageGeom stageRadial canonical radius assembly actual actualOriginal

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
    let seedData : LoopSeedWitness :=
      ⟨diamond, seed⟩
    let sourceData : LoopSourceWitness seedData :=
      ⟨loop, loopOriginal, programs, programsOriginal, integral⟩
    let kernelData : LoopKernelWitness :=
      ⟨firstDifferential, secondDifferential, thirdDifferential, fourthDifferential, kernelProgram, kernelAdmitted,
        kernels, scaledPrograms, kernelsOriginal⟩
    let obsData : LoopObservationWitness seedData sourceData kernelData :=
      ⟨scaledOriginal, diamondObservations, kernelObservations, observations, diamondObservationsOriginal,
        kernelObservationsOriginal, observationsOriginal, diamondOutput, kernelOutput⟩
    let sumData : LoopSumWitness seedData sourceData kernelData obsData :=
      ⟨scaledOutput, kernelGeometric, scaledGeometric, diamondOriginal, kernelOriginal, outputOriginal,
        kernelGeometricOriginal, scaledGeometricOriginal, unscaledGeometric, unscaledGeometricOriginal⟩
    let compData : LoopComparisonWitness seedData sourceData kernelData obsData sumData :=
      ⟨comparison, scaling, increment, result,
        ⟨comparisonOriginal, scalingOriginal, incrementOriginal, resultOriginal⟩⟩
    let redData : LoopReductionWitness :=
      ⟨firstPrepared, secondPrepared, thirdPrepared, fourthPrepared, firstReduction, secondReduction,
        thirdReduction, fourthReduction⟩
    @SourceReading.Witness.unitLoop seedData sourceData kernelData obsData sumData compData redData
      sourceCompared sourceComparedOriginal anchor actual actualOriginal

end LoopFactory

end SourceReadings

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

end
