module

public import Purelib.RationalFunctions.Curve.Logarithm.Source.Reading
import Purelib.Geometry.Rational.Plane.Turn.Path.Branch
import Purelib.Approximation.Gaussian.Logarithm.Chart.Transition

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

section InitialPotential

open Purelib.Geometry.Rational.Plane.Turn (Direction)

set_option genInjectivity false in
/-- Erased original positive-log and included-cut Prefix factories retain the actual unit-seed calibration. -/
private inductive SourceReading.UnitWitness : (potential : CoherentNamed) →
    NamedEquivalent potential.name Chart.Anchor.Unit.exactOneAnchor.output.name → Prop where
  /-- Retain the genuine unit-potential programme, Prefix, observation and completed controller equations. -/
  | ofObservations
      {canonical :
        Source 1}
      {period :
        CertifiedProgram.Program periodOperations}
      {periodOriginal :
        period = canonical.periodProgram}
      {periodFold :
        CoherentNamed × GeometricApproximation}
      {periodOutput :
        periodFold.1 = RefinementProgram.outputSum canonical.word}
      {periodGeometric :
        periodFold.2 = RefinementProgram.geometricSum canonical.word}
      {phase :
        Direction 1}
      {unitPhase :
        phase.value = ⟨1, 0⟩}
      {initial :
        Endpoint.Prefix canonical phase}
      {head :
        CoherentNamed}
      {headOriginal :
        head = initial.program.output}
      {raw :
        CoherentNamed × GeometricApproximation}
      {rawOutput :
        raw.1 = RefinementProgram.outputSum
        ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program))}
      {rawGeometric :
        raw.2 = RefinementProgram.geometricSum
        ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program))}
      {firstFold :
        CoherentNamed × GeometricApproximation}
      {foldOriginal :
        firstFold = Endpoint.ofFolds initial.quadrant initial.time raw periodFold}
      {actual :
        Endpoint.Observation canonical periodFold phase}
      {actualOriginal :
        actual = Endpoint.Observation.ofCaches initial head headOriginal raw rawOutput rawGeometric
        firstFold foldOriginal}
      {actualFoldOriginal :
        actual.fold = firstFold}
      {quarterHeads :
        Purelib.Data.Vector CoherentNamed 4}
      {quartersOriginal :
        ∀ entry, quarterHeads entry = (canonical.programs entry).output}
      {rawCompared :
        NamedEquivalent raw.1.name (PeriodMatrix.geometricNamed raw.2).name}
      {rawComparedOriginal :
        rawCompared = Endpoint.folds_equivalent canonical initial.quadrant
        initial.program quarterHeads head quartersOriginal headOriginal raw rawOutput rawGeometric}
      {periodCompared :
        NamedEquivalent periodFold.1.name (PeriodMatrix.geometricNamed periodFold.2).name}
      {periodComparedOriginal :
        periodCompared = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
        (fun entry : Fin 4 => canonical.programs entry) quarterHeads quartersOriginal [0, 1, 2, 3]
        periodFold.1 periodFold.2 periodOutput periodGeometric}
      {firstCompared :
        NamedEquivalent firstFold.1.name (PeriodMatrix.geometricNamed firstFold.2).name}
      {firstComparedOriginal :
        firstCompared = Endpoint.equivalent initial.quadrant initial.time
        raw periodFold firstFold foldOriginal rawCompared periodCompared}
      {normPositive :
        0 < (1 : Rational)}
      {normName :
        CoherentNamed}
      {normOriginal :
        normName = Positive.Coherent.positiveLog (Named.exact 1) (PositiveReal.exact 1 normPositive)}
      {normZero :
        NamedEquivalent normName.name (CoherentNamed.Coherence.exact 0).name}
      {normZeroOriginal :
        normZero = Positive.Coherent.one_ofOutput normPositive normName normOriginal}
      {prefixZero :
        NamedEquivalent firstFold.1.name (CoherentNamed.Coherence.exact 0).name}
      {prefixZeroOriginal :
        prefixZero = Eq.ndrec
        (motive := fun fold : CoherentNamed × GeometricApproximation =>
        NamedEquivalent fold.1.name (CoherentNamed.Coherence.exact 0).name)
        (Endpoint.Observation.zero_ofComparison canonical period periodOriginal periodFold periodGeometric phase
        unitPhase actual (Eq.ndrec
        (motive := fun fold : CoherentNamed × GeometricApproximation =>
        NamedEquivalent fold.1.name (PeriodMatrix.geometricNamed fold.2).name)
        firstCompared actualFoldOriginal.symm)) actualFoldOriginal}
      {seedZero :
        NamedEquivalent Chart.Anchor.Unit.exactOneAnchor.output.name
        (CoherentNamed.Coherence.exact 0).name}
      {seedZeroOriginal :
        seedZero = (Arithmetic.Add.coherentAdd_zero_right _).trans
        (Chart.Primitive.localOutput_zero 1 Chart.Anchor.Unit.exactOneAnchor.chart (of_decide_eq_true rfl))}
      {potential :
        CoherentNamed}
      {potentialOriginal :
        potential = CoherentNamed.add
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) normName)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) firstFold.1)}
      {potentialZero :
        NamedEquivalent potential.name (CoherentNamed.Coherence.exact 0).name}
      {potentialZeroOriginal :
        potentialZero =
        Word.Oriented.unitPotentialZero normName firstFold.1 potential potentialOriginal normZero prefixZero}
      (completed : NamedEquivalent potential.name Chart.Anchor.Unit.exactOneAnchor.output.name)
      (completedOriginal : completed =
        Word.Oriented.unit_potential_ofObservations canonical period periodOriginal periodFold periodOutput
          periodGeometric phase unitPhase initial head headOriginal raw rawOutput rawGeometric firstFold
          foldOriginal actual actualOriginal actualFoldOriginal quarterHeads quartersOriginal rawCompared
          rawComparedOriginal periodCompared periodComparedOriginal firstCompared firstComparedOriginal normPositive
          normName normOriginal normZero normZeroOriginal prefixZero prefixZeroOriginal seedZero seedZeroOriginal
          potential potentialOriginal potentialZero potentialZeroOriginal) :
      SourceReading.UnitWitness potential completed

/-- The supplied first-potential calibration has the actual original norm-one, Prefix and unit-seed factories. -/
def SourceReading.UnitOriginal (potential : CoherentNamed)
    (completed : NamedEquivalent potential.name Chart.Anchor.Unit.exactOneAnchor.output.name) : Prop :=
  SourceReading.UnitWitness potential completed

section UnitFactory

variable
  {canonical :
    Source 1}
  {period :
    CertifiedProgram.Program periodOperations}
  {periodOriginal :
    period = canonical.periodProgram}
  {periodFold :
    CoherentNamed × GeometricApproximation}
  {periodOutput :
    periodFold.1 = RefinementProgram.outputSum canonical.word}
  {periodGeometric :
    periodFold.2 = RefinementProgram.geometricSum canonical.word}
  {phase :
    Direction 1}
  {unitPhase :
    phase.value = ⟨1, 0⟩}
  {initial :
    Endpoint.Prefix canonical phase}
  {head :
    CoherentNamed}
  {headOriginal :
    head = initial.program.output}
  {raw :
    CoherentNamed × GeometricApproximation}
  {rawOutput :
    raw.1 = RefinementProgram.outputSum
    ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program))}
  {rawGeometric :
    raw.2 = RefinementProgram.geometricSum
    ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program))}
  {firstFold :
    CoherentNamed × GeometricApproximation}
  {foldOriginal :
    firstFold = Endpoint.ofFolds initial.quadrant initial.time raw periodFold}
  {actual :
    Endpoint.Observation canonical periodFold phase}
  {actualOriginal :
    actual = Endpoint.Observation.ofCaches initial head headOriginal raw rawOutput rawGeometric
    firstFold foldOriginal}
  {actualFoldOriginal :
    actual.fold = firstFold}
  {quarterHeads :
    Purelib.Data.Vector CoherentNamed 4}
  {quartersOriginal :
    ∀ entry, quarterHeads entry = (canonical.programs entry).output}
  {rawCompared :
    NamedEquivalent raw.1.name (PeriodMatrix.geometricNamed raw.2).name}
  {rawComparedOriginal :
    rawCompared = Endpoint.folds_equivalent canonical initial.quadrant
    initial.program quarterHeads head quartersOriginal headOriginal raw rawOutput rawGeometric}
  {periodCompared :
    NamedEquivalent periodFold.1.name (PeriodMatrix.geometricNamed periodFold.2).name}
  {periodComparedOriginal :
    periodCompared = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    (fun entry : Fin 4 => canonical.programs entry) quarterHeads quartersOriginal [0, 1, 2, 3]
    periodFold.1 periodFold.2 periodOutput periodGeometric}
  {firstCompared :
    NamedEquivalent firstFold.1.name (PeriodMatrix.geometricNamed firstFold.2).name}
  {firstComparedOriginal :
    firstCompared = Endpoint.equivalent initial.quadrant initial.time
    raw periodFold firstFold foldOriginal rawCompared periodCompared}
  {normPositive :
    0 < (1 : Rational)}
  {normName :
    CoherentNamed}
  {normOriginal :
    normName = Positive.Coherent.positiveLog (Named.exact 1) (PositiveReal.exact 1 normPositive)}
  {normZero :
    NamedEquivalent normName.name (CoherentNamed.Coherence.exact 0).name}
  {normZeroOriginal :
    normZero = Positive.Coherent.one_ofOutput normPositive normName normOriginal}
  {prefixZero :
    NamedEquivalent firstFold.1.name (CoherentNamed.Coherence.exact 0).name}
  {prefixZeroOriginal :
    prefixZero = Eq.ndrec
    (motive := fun fold : CoherentNamed × GeometricApproximation =>
    NamedEquivalent fold.1.name (CoherentNamed.Coherence.exact 0).name)
    (Endpoint.Observation.zero_ofComparison canonical period periodOriginal periodFold periodGeometric phase
    unitPhase actual (Eq.ndrec
    (motive := fun fold : CoherentNamed × GeometricApproximation =>
    NamedEquivalent fold.1.name (PeriodMatrix.geometricNamed fold.2).name)
    firstCompared actualFoldOriginal.symm)) actualFoldOriginal}
  {seedZero :
    NamedEquivalent Chart.Anchor.Unit.exactOneAnchor.output.name
    (CoherentNamed.Coherence.exact 0).name}
  {seedZeroOriginal :
    seedZero = (Arithmetic.Add.coherentAdd_zero_right _).trans
    (Chart.Primitive.localOutput_zero 1 Chart.Anchor.Unit.exactOneAnchor.chart (of_decide_eq_true rfl))}
  {potential :
    CoherentNamed}
  {potentialOriginal :
    potential = CoherentNamed.add
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) normName)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) firstFold.1)}
  {potentialZero :
    NamedEquivalent potential.name (CoherentNamed.Coherence.exact 0).name}
  {potentialZeroOriginal :
    potentialZero =
    Word.Oriented.unitPotentialZero normName firstFold.1 potential potentialOriginal normZero prefixZero}

/-- Certify the same completed initial calibration from its original positive-log, Prefix and unit-seed programmes. -/
theorem SourceReading.UnitOriginal.ofObservations
    (completed : NamedEquivalent potential.name Chart.Anchor.Unit.exactOneAnchor.output.name)
    (completedOriginal : completed =
      Word.Oriented.unit_potential_ofObservations canonical period periodOriginal periodFold periodOutput
        periodGeometric phase unitPhase initial head headOriginal raw rawOutput rawGeometric firstFold foldOriginal
        actual actualOriginal actualFoldOriginal quarterHeads quartersOriginal rawCompared rawComparedOriginal
        periodCompared periodComparedOriginal firstCompared firstComparedOriginal normPositive normName normOriginal
        normZero normZeroOriginal prefixZero prefixZeroOriginal seedZero seedZeroOriginal potential
        potentialOriginal potentialZero potentialZeroOriginal) : SourceReading.UnitOriginal potential completed :=
    @SourceReading.UnitWitness.ofObservations canonical period periodOriginal periodFold periodOutput
      periodGeometric phase unitPhase initial head headOriginal raw rawOutput rawGeometric firstFold foldOriginal
      actual actualOriginal actualFoldOriginal quarterHeads quartersOriginal rawCompared rawComparedOriginal
      periodCompared periodComparedOriginal firstCompared firstComparedOriginal normPositive normName normOriginal
      normZero normZeroOriginal prefixZero prefixZeroOriginal seedZero seedZeroOriginal potential potentialOriginal
      potentialZero potentialZeroOriginal completed completedOriginal

end UnitFactory

end InitialPotential

namespace SourceReading

open Purelib.Integration.Path.Primitive (primitiveDifference)
open Purelib.Approximation.Gaussian.Coherent.Additive

/-- The exact existing indexed endpoint-fold tuple retains the original terminal, ordered count and supplied output. -/
abbrev PathReading {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
    {first : Vertex} {vertices : List Vertex} (path : Data.List.Path Step Included first vertices)
    (anchors : Fin (vertices.length + 1) → CoherentNamed) (counts : Fin vertices.length → Int)
    (period output : CoherentNamed) :=
  {value : Vertex // value = path.terminal} ×
    (count : {value : Int // value = (List.ofFn counts).foldr Int.add 0 ∧
      value = (path.positions.map counts).foldr Int.add 0}) ×
    Endpoint.Reading output (anchors ⟨0, Nat.succ_pos vertices.length⟩) (anchors (Fin.last vertices.length))
      period count.val

section Paths

variable {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
  (endpoint : Vertex → CoherentNamed)
  (source : ∀ {first last}, Step first last → PrimitivePath (endpoint first) (endpoint last))
  (observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (source step))
  {first : Vertex} {vertices : List Vertex} (path : Data.List.Path Step Included first vertices)
  (anchors : Fin (vertices.length + 1) → CoherentNamed) (counts : Fin vertices.length → Int)
  (period : CoherentNamed)
  (readings : ∀ index, Endpoint.Reading (observed (path.step index)).output
    (anchors index.castSucc) (anchors index.succ) period (counts index))
  (originals : ∀ index, Original (observed (path.step index))
    (anchors index.castSucc) (anchors index.succ) period (counts index) (readings index))
  (output : CoherentNamed)
  (outputOriginal : output = Sum.sumList (path.readSteps (fun step => (observed step).output)))
  (completed : PathReading path anchors counts period output)
  (completedOriginal : completed = Endpoint.Reading.path_ofIndexedObservations period
    (fun step => (observed step).output) path anchors counts readings output outputOriginal)

/-- Adopt the same indexed heterogeneous path fold from genuine original per-occurrence source factories.

The original path, unequal inner programme inventories, Integral owners,
occurrence anchors, independently scanned counts and supplied output stay
unchanged. Existing readings remain literal callbacks; their erased
certificates identify genuine Word or Circle factories. The completed
whole controller is returned without rebuilding tails or observations.
-/
def path_ofObservations
    (originals : ∀ index, Original (observed (path.step index))
      (anchors index.castSucc) (anchors index.succ) period (counts index) (readings index)) :
    PathReading path anchors counts period output :=
  let _ := originals
  Eq.ndrec (motive := fun _ : PathReading path anchors counts period output =>
    PathReading path anchors counts period output) completed completedOriginal

include originals in
/-- Genuine path adoption preserves the complete original terminal/count/comparison tuple. -/
theorem path_ofObservations_previous :
    path_ofObservations (originals := originals) endpoint source observed path anchors counts period readings
      output outputOriginal completed completedOriginal = completed := by
  dsimp only [path_ofObservations]
  cases completedOriginal
  rfl

variable
  (whole : NamedEquivalent output.name (primitiveDifference (endpoint first) (endpoint path.terminal)).name)
  (wholeOriginal : whole = PrimitivePath.Integral.pathComparison_ofObservations endpoint source observed
    path output outputOriginal)
  (calibration : NamedEquivalent (anchors ⟨0, Nat.succ_pos vertices.length⟩).name
    Chart.Anchor.Unit.exactOneAnchor.output.name)
  (calibrationOriginal : UnitOriginal (anchors ⟨0, Nat.succ_pos vertices.length⟩) calibration)
  (seedOriginal : endpoint first = Chart.Anchor.Unit.exactOneAnchor.output)
  (finished : Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0)
    (anchors (Fin.last vertices.length)) period completed.2.1.val)
  (finishedOriginal : finished = Endpoint.Reading.finish_ofComparisons output
    (anchors ⟨0, Nat.succ_pos vertices.length⟩) (anchors (Fin.last vertices.length)) period
    (endpoint first) (endpoint path.terminal) completed.2.1.val completed.2.2
    (whole.trans (Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg (endpoint first)) (endpoint path.terminal)))
    (Word.Oriented.unitSeedCalibration (endpoint first) (anchors ⟨0, Nat.succ_pos vertices.length⟩)
      seedOriginal calibration))

/-- Finish the original heterogeneous unit-to-endpoint path using its genuine source, whole FTC and initial calibration.

The actual unit-to-initial joining chunks remain in this same supplied
path; each coefficient comes from its retained factory and independent
scan. The original chart endpoint is reconstructed by the saved whole
FTC and the genuine unit-seed programme calibration. The completed
finish is adopted literally, retaining both chronological request starts.
No proposed initial integer, terminal balance or exponential identity is
supplied as evidence.
-/
def finishPath_ofObservations
    (originals : ∀ index, Original (observed (path.step index))
      (anchors index.castSucc) (anchors index.succ) period (counts index) (readings index))
    (calibrationOriginal : UnitOriginal (anchors ⟨0, Nat.succ_pos vertices.length⟩) calibration) :
    Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0)
    (anchors (Fin.last vertices.length)) period completed.2.1.val :=
  let _ := originals
  let _ := calibrationOriginal
  let retained := Eq.ndrec (motive := fun _ : Endpoint.Reading (endpoint path.terminal)
    (CoherentNamed.Coherence.exact 0) (anchors (Fin.last vertices.length)) period completed.2.1.val =>
      Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0)
        (anchors (Fin.last vertices.length)) period completed.2.1.val) finished finishedOriginal
  let retained := Eq.ndrec (motive := fun _ : PathReading path anchors counts period output =>
    Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0)
      (anchors (Fin.last vertices.length)) period completed.2.1.val) retained completedOriginal
  Eq.ndrec (motive := fun _ : NamedEquivalent output.name
    (primitiveDifference (endpoint first) (endpoint path.terminal)).name =>
      Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0)
        (anchors (Fin.last vertices.length)) period completed.2.1.val) retained wholeOriginal

include originals calibrationOriginal in
/-- Heterogeneous finishing returns the same complete saved original anchored comparison. -/
theorem finishPath_ofObservations_previous :
    finishPath_ofObservations (originals := originals) (calibrationOriginal := calibrationOriginal)
      endpoint source observed path anchors counts period readings
      output outputOriginal completed completedOriginal whole wholeOriginal calibration
        seedOriginal finished finishedOriginal = finished := by
  dsimp only [finishPath_ofObservations]
  cases wholeOriginal
  cases completedOriginal
  cases finishedOriginal
  rfl

end Paths

end SourceReading

namespace SourceReading

section FinishViews

open Purelib.Approximation.Gaussian.Coherent.Additive

/-- Continue the same completed initial controller through a retained tail without rereading either terminal.

The explicit start and finish are supplied original output caches. Their
equations transport only the proof indices; the original path spines and
endpoint callback are not evaluated by this arithmetic constructor.
-/
private def continuedPathReading {Vertex : Type u} {Step : Vertex → Vertex → Type v}
    {Included : Vertex → Prop} (endpoint : Vertex → CoherentNamed)
    {first : Vertex} {left right : List Vertex}
    (leftPath : Data.List.Path Step Included first left)
    (tail : Data.List.Path Step Included leftPath.terminal right)
    (firstPotential lastPotential period : CoherentNamed) (initialCount count : Int)
    (initial : Endpoint.Reading (endpoint leftPath.terminal) (CoherentNamed.Coherence.exact 0)
      firstPotential period initialCount)
    (output : CoherentNamed) (reading : Endpoint.Reading output firstPotential lastPotential period count)
    (start finish : CoherentNamed)
    (startOriginal : start = endpoint leftPath.terminal) (finishOriginal : finish = endpoint tail.terminal)
    (whole : NamedEquivalent output.name
      (primitiveDifference (endpoint leftPath.terminal) (endpoint tail.terminal)).name) :
    Endpoint.Reading (endpoint (leftPath.append tail).terminal) (CoherentNamed.Coherence.exact 0)
      lastPotential period (initialCount + count) := by
  let retainedInitial := Eq.ndrec (motive := fun head : CoherentNamed =>
    Endpoint.Reading head (CoherentNamed.Coherence.exact 0) firstPotential period initialCount)
    initial startOriginal.symm
  let retainedWhole := Eq.ndrec (motive := fun head : CoherentNamed =>
    NamedEquivalent output.name head.name) whole
    (congrArg₂ primitiveDifference startOriginal.symm finishOriginal.symm)
  let continued := Endpoint.Reading.continue_ofComparisons output firstPotential lastPotential period
    start finish initialCount count retainedInitial reading
    (retainedWhole.trans (Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg start) finish))
  exact Eq.ndrec (motive := fun head : CoherentNamed =>
    Endpoint.Reading head (CoherentNamed.Coherence.exact 0) lastPotential period
      (initialCount + count)) continued
    (finishOriginal.trans (congrArg endpoint (leftPath.append_terminal tail)).symm)

set_option genInjectivity false in
/-- Erased provenance records the actual heterogeneous path finish and all original chunk and calibration owners. -/
private inductive FinishWitness {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
    (endpoint : Vertex → CoherentNamed)
    (source : ∀ {first last}, Step first last → PrimitivePath (endpoint first) (endpoint last))
    (observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (source step)) :
    {first : Vertex} → {vertices : List Vertex} → (path : Data.List.Path Step Included first vertices) →
    (potential period : CoherentNamed) → (count : Int) →
    Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0) potential period count → Prop where
  /-- The retained value is the exact genuine source, whole FTC and unit-calibrated original path finish. -/
  | ofPath
      {first : Vertex} {vertices : List Vertex} {path : Data.List.Path Step Included first vertices}
      {potential period : CoherentNamed} {count : Int}
      (anchors : Fin (vertices.length + 1) → CoherentNamed) (counts : Fin vertices.length → Int)
      (readings : ∀ index, Endpoint.Reading (observed (path.step index)).output
        (anchors index.castSucc) (anchors index.succ) period (counts index))
      (originals : ∀ index, Original (observed (path.step index))
        (anchors index.castSucc) (anchors index.succ) period (counts index) (readings index))
      (output : CoherentNamed)
      (outputOriginal : output = Sum.sumList (path.readSteps (fun step => (observed step).output)))
      (completed : PathReading path anchors counts period output)
      (completedOriginal : completed = Endpoint.Reading.path_ofIndexedObservations period
        (fun step => (observed step).output) path anchors counts readings output outputOriginal)
      (whole : NamedEquivalent output.name (primitiveDifference (endpoint first) (endpoint path.terminal)).name)
      (wholeOriginal : whole = PrimitivePath.Integral.pathComparison_ofObservations endpoint source observed
        path output outputOriginal)
      (calibration : NamedEquivalent (anchors ⟨0, Nat.succ_pos vertices.length⟩).name
        Chart.Anchor.Unit.exactOneAnchor.output.name)
      (calibrationOriginal : UnitOriginal (anchors ⟨0, Nat.succ_pos vertices.length⟩) calibration)
      (seedOriginal : endpoint first = Chart.Anchor.Unit.exactOneAnchor.output)
      (finished : Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0)
        (anchors (Fin.last vertices.length)) period completed.2.1.val)
      (finishedOriginal : finished = Endpoint.Reading.finish_ofComparisons output
        (anchors ⟨0, Nat.succ_pos vertices.length⟩) (anchors (Fin.last vertices.length)) period
        (endpoint first) (endpoint path.terminal) completed.2.1.val completed.2.2
        (whole.trans (Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg (endpoint first)) (endpoint path.terminal)))
        (Word.Oriented.unitSeedCalibration (endpoint first) (anchors ⟨0, Nat.succ_pos vertices.length⟩)
          seedOriginal calibration))
      (potentialOriginal : potential = anchors (Fin.last vertices.length))
      (countOriginal : count = completed.2.1.val)
      (actual : Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0) potential period count)
      (actualOriginal : HEq actual (finishPath_ofObservations (originals := originals)
        (calibrationOriginal := calibrationOriginal) endpoint source observed path anchors counts period readings
        output outputOriginal completed completedOriginal whole wholeOriginal calibration
        seedOriginal finished finishedOriginal)) :
      FinishWitness endpoint source observed path potential period count actual
  /-- Retain the same singleton original source Integral, whole FTC, unit calibration and completed finish. -/
  | ofIntegral
      {first : Vertex} {vertices : List Vertex} {path : Data.List.Path Step Included first vertices}
      {potential period : CoherentNamed} {count : Int}
      (step : Step first path.terminal) (included : Included path.terminal)
      (pathOriginal : HEq path (Data.List.Path.cons step (Data.List.Path.nil path.terminal included)))
      (initialPotential : CoherentNamed)
      (reading : Endpoint.Reading (observed step).output initialPotential potential period count)
      (sourceOriginal : Original (observed step) initialPotential potential period count reading)
      (whole : NamedEquivalent (observed step).output.name
        (primitiveDifference (endpoint first) (endpoint path.terminal)).name)
      (wholeOriginal : whole = (observed step).comparison)
      (calibration : NamedEquivalent initialPotential.name Chart.Anchor.Unit.exactOneAnchor.output.name)
      (calibrationOriginal : UnitOriginal initialPotential calibration)
      (seedOriginal : endpoint first = Chart.Anchor.Unit.exactOneAnchor.output)
      (actual : Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0) potential period count)
      (actualOriginal : actual = Endpoint.Reading.finish_ofComparisons (observed step).output initialPotential potential
        period (endpoint first) (endpoint path.terminal) count reading
        (whole.trans (Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg (endpoint first)) (endpoint path.terminal)))
        (Word.Oriented.unitSeedCalibration (endpoint first) initialPotential seedOriginal calibration)) :
      FinishWitness endpoint source observed path potential period count actual
  /-- A genuine completed prefix continues through the same supplied tail observations and original FTC. -/
  | ofAppend
      {first : Vertex} {left right : List Vertex}
      (leftPath : Data.List.Path Step Included first left)
      (tail : Data.List.Path Step Included leftPath.terminal right)
      (anchors : Fin (right.length + 1) → CoherentNamed) (counts : Fin right.length → Int)
      (period : CoherentNamed) (initialCount : Int)
      (initial : Endpoint.Reading (endpoint leftPath.terminal) (CoherentNamed.Coherence.exact 0)
        (anchors ⟨0, Nat.succ_pos right.length⟩) period initialCount)
      (initialOriginal : @FinishWitness Vertex Step Included endpoint (@source) (@observed)
        first left leftPath (anchors ⟨0, Nat.succ_pos right.length⟩) period initialCount initial)
      (readings : ∀ index, Endpoint.Reading (observed (tail.step index)).output
        (anchors index.castSucc) (anchors index.succ) period (counts index))
      (originals : ∀ index, Original (observed (tail.step index))
        (anchors index.castSucc) (anchors index.succ) period (counts index) (readings index))
      (output : CoherentNamed)
      (outputOriginal : output = Sum.sumList (tail.readSteps (fun step => (observed step).output)))
      (completed : PathReading tail anchors counts period output)
      (completedOriginal : completed = Endpoint.Reading.path_ofIndexedObservations period
        (fun step => (observed step).output) tail anchors counts readings output outputOriginal)
      (whole : NamedEquivalent output.name
        (primitiveDifference (endpoint leftPath.terminal) (endpoint tail.terminal)).name)
      (wholeOriginal : whole = PrimitivePath.Integral.pathComparison_ofObservations endpoint source observed
        tail output outputOriginal)
      (start finish : CoherentNamed)
      (startOriginal : start = endpoint leftPath.terminal) (finishOriginal : finish = endpoint tail.terminal) :
      FinishWitness endpoint source observed (leftPath.append tail) (anchors (Fin.last right.length)) period
        (initialCount + completed.2.1.val)
        (continuedPathReading endpoint leftPath tail (anchors ⟨0, Nat.succ_pos right.length⟩)
          (anchors (Fin.last right.length)) period initialCount completed.2.1.val initial output completed.2.2
          start finish startOriginal finishOriginal whole)

  /-- Continue an original certified finish by the same single retained source Integral and its whole FTC. -/
  | ofAppendIntegral
      {first next : Vertex} {left : List Vertex}
      (leftPath : Data.List.Path Step Included first left)
      (step : Step leftPath.terminal next) (included : Included next)
      (firstPotential lastPotential period : CoherentNamed) (initialCount count : Int)
      (initial : Endpoint.Reading (endpoint leftPath.terminal) (CoherentNamed.Coherence.exact 0)
        firstPotential period initialCount)
      (initialOriginal : @FinishWitness Vertex Step Included endpoint (@source) (@observed)
        first left leftPath firstPotential period initialCount initial)
      (integral : PrimitivePath.Integral (source step)) (integralOriginal : integral = observed step)
      (reading : Endpoint.Reading integral.output firstPotential lastPotential period count)
      (sourceOriginal : Original integral firstPotential lastPotential period count reading)
      (start finish : CoherentNamed)
      (startOriginal : start = endpoint leftPath.terminal) (finishOriginal : finish = endpoint next) :
      FinishWitness endpoint source observed (leftPath.append (.cons step (.nil next included)))
        lastPotential period (initialCount + count)
        (continuedPathReading endpoint leftPath (.cons step (.nil next included)) firstPotential
          lastPotential period initialCount count initial integral.output reading
          start finish startOriginal finishOriginal integral.comparison)

/-- The exact completed original heterogeneous path finish keeps its actual source, Integral and unit-seed provenance.

The proposition retains the same ordered path and occurrence callbacks.
Its private erased constructor records original per-chunk source factories,
completed whole FTC, actual initial programme calibration and the same
finished controller. It supplies no runtime fields or proposed integer.
-/
def FinishOriginal {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
    (endpoint : Vertex → CoherentNamed)
    (source : ∀ {first last}, Step first last → PrimitivePath (endpoint first) (endpoint last))
    (observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (source step))
    {first : Vertex} {vertices : List Vertex} (path : Data.List.Path Step Included first vertices)
    (potential period : CoherentNamed) (count : Int)
    (actual : Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0) potential period count) :
    Prop :=
  FinishWitness endpoint source observed path potential period count actual

/-- A certified heterogeneous finish stores only the same completed original anchored comparison.

The original endpoint, primitive-path and Integral callbacks and the same
ordered path remain type indices. Erased provenance ties the coefficient
to genuine retained source factories and the initial unit-joining geometry.
-/
@[expose] def Finished {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
    (endpoint : Vertex → CoherentNamed)
    (source : ∀ {first last}, Step first last → PrimitivePath (endpoint first) (endpoint last))
    (observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (source step))
    {first : Vertex} {vertices : List Vertex} (path : Data.List.Path Step Included first vertices)
    (potential period : CoherentNamed) (count : Int) :=
  {actual : Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0) potential period count //
    FinishOriginal endpoint source observed path potential period count actual}

namespace Finished

variable {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
  {endpoint : Vertex → CoherentNamed}
  {source : ∀ {first last}, Step first last → PrimitivePath (endpoint first) (endpoint last)}
  {observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (source step)}
  {first : Vertex} {vertices : List Vertex} {path : Data.List.Path Step Included first vertices}
  {potential period : CoherentNamed} {count : Int}

/-- Adopt a supplied finished controller with its exact genuine original path-factory certificate. -/
def ofCaches
    (actual : Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0) potential period count)
    (original : FinishOriginal endpoint source observed path potential period count actual) :
    Finished endpoint source observed path potential period count :=
  ⟨actual, original⟩

/-- Read the same original finished comparison, preserving its paid request starts and complete operands. -/
def comparison (actual : Finished endpoint source observed path potential period count) :
    Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0) potential period count :=
  actual.val

/-- Cache adoption preserves the complete original finished comparison. -/
theorem ofCaches_comparison
    (actual : Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0) potential period count)
    (original : FinishOriginal endpoint source observed path potential period count actual) :
    (ofCaches actual original).comparison = actual := by
  rfl

/-- The retained finished value carries the same original heterogeneous source and initial-calibration provenance. -/
theorem original (actual : Finished endpoint source observed path potential period count) :
    FinishOriginal endpoint source observed path potential period count actual.comparison := actual.property

end Finished

section ContinuedPath

variable {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}

/-- Continue a certified original initial branch through a genuine retained heterogeneous source path.

The prefix finish supplies its already computed signed integer and original
unit-joining provenance. Genuine tail source factories, the completed
indexed reading and the original whole FTC supply the new crossing sum.
The appended original path keeps both occurrence words; only the missing
terminal comparison is constructed. Explicit output caches avoid rereading
the prefix or tail terminals, and no source or observation is prepared again.
-/
def Finished.append (endpoint : Vertex → CoherentNamed)
    (source : ∀ {first last}, Step first last → PrimitivePath (endpoint first) (endpoint last))
    (observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (source step))
    {first : Vertex} {left right : List Vertex}
    (leftPath : Data.List.Path Step Included first left)
    (tail : Data.List.Path Step Included leftPath.terminal right)
    (anchors : Fin (right.length + 1) → CoherentNamed) (counts : Fin right.length → Int)
    (period : CoherentNamed) (initialCount : Int)
    (initial : Finished endpoint source observed leftPath (anchors ⟨0, Nat.succ_pos right.length⟩)
      period initialCount)
    (readings : ∀ index, Endpoint.Reading (observed (tail.step index)).output
      (anchors index.castSucc) (anchors index.succ) period (counts index))
    (originals : ∀ index, Original (observed (tail.step index))
      (anchors index.castSucc) (anchors index.succ) period (counts index) (readings index))
    (output : CoherentNamed)
    (outputOriginal : output = Sum.sumList (tail.readSteps (fun step => (observed step).output)))
    (completed : PathReading tail anchors counts period output)
    (completedOriginal : completed = Endpoint.Reading.path_ofIndexedObservations period
      (fun step => (observed step).output) tail anchors counts readings output outputOriginal)
    (whole : NamedEquivalent output.name
      (primitiveDifference (endpoint leftPath.terminal) (endpoint tail.terminal)).name)
    (wholeOriginal : whole = PrimitivePath.Integral.pathComparison_ofObservations endpoint source observed
      tail output outputOriginal)
    (start finish : CoherentNamed)
    (startOriginal : start = endpoint leftPath.terminal) (finishOriginal : finish = endpoint tail.terminal) :
    Finished endpoint source observed (leftPath.append tail) (anchors (Fin.last right.length)) period
      (initialCount + completed.2.1.val) :=
  ⟨continuedPathReading endpoint leftPath tail (anchors ⟨0, Nat.succ_pos right.length⟩)
      (anchors (Fin.last right.length)) period initialCount completed.2.1.val initial.comparison output
      completed.2.2 start finish startOriginal finishOriginal whole,
    FinishWitness.ofAppend leftPath tail anchors counts period initialCount initial.comparison initial.original
      readings originals output outputOriginal completed completedOriginal whole wholeOriginal
      start finish startOriginal finishOriginal⟩

/-- Continue a certified initial branch through the same retained single source Integral.

The initial finish keeps its already computed signed integer and original
unit-joining evidence. The supplied source view contributes its geometric
crossing count, saved comparison and original whole FTC. The constructor
uses that Integral directly, retaining its output without an outer zero fold.
Its exact callback equation is erased; neither that callback nor the initial
path is evaluated. The endpoint and Integral operands are retained caches.
-/
def Finished.appendIntegral (endpoint : Vertex → CoherentNamed)
    (source : ∀ {first last}, Step first last → PrimitivePath (endpoint first) (endpoint last))
    (observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (source step))
    {first next : Vertex} {left : List Vertex}
    (leftPath : Data.List.Path Step Included first left)
    (step : Step leftPath.terminal next) (included : Included next)
    (firstPotential lastPotential period : CoherentNamed) (initialCount count : Int)
    (initial : Finished endpoint source observed leftPath firstPotential period initialCount)
    (integral : PrimitivePath.Integral (source step)) (integralOriginal : integral = observed step)
    (tailSource : SourceReading integral firstPotential lastPotential period count)
    (start finish : CoherentNamed)
    (startOriginal : start = endpoint leftPath.terminal) (finishOriginal : finish = endpoint next) :
    Finished endpoint source observed (leftPath.append (.cons step (.nil next included)))
      lastPotential period (initialCount + count) :=
  ⟨continuedPathReading endpoint leftPath (.cons step (.nil next included)) firstPotential lastPotential
      period initialCount count initial.comparison integral.output tailSource.comparison
      start finish startOriginal finishOriginal integral.comparison,
    FinishWitness.ofAppendIntegral leftPath step included firstPotential lastPotential period initialCount count
      initial.comparison initial.original integral integralOriginal tailSource.comparison tailSource.original
      start finish startOriginal finishOriginal⟩

end ContinuedPath

section PathFactory

variable {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
  (endpoint : Vertex → CoherentNamed)
  (source : ∀ {first last}, Step first last → PrimitivePath (endpoint first) (endpoint last))
  (observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (source step))
  {first : Vertex} {vertices : List Vertex} (path : Data.List.Path Step Included first vertices)
  (anchors : Fin (vertices.length + 1) → CoherentNamed) (counts : Fin vertices.length → Int)
  (period : CoherentNamed)
  (readings : ∀ index, Endpoint.Reading (observed (path.step index)).output
    (anchors index.castSucc) (anchors index.succ) period (counts index))
  (originals : ∀ index, Original (observed (path.step index))
    (anchors index.castSucc) (anchors index.succ) period (counts index) (readings index))
  (output : CoherentNamed)
  (outputOriginal : output = Sum.sumList (path.readSteps (fun step => (observed step).output)))
  (completed : PathReading path anchors counts period output)
  (completedOriginal : completed = Endpoint.Reading.path_ofIndexedObservations period
    (fun step => (observed step).output) path anchors counts readings output outputOriginal)
  (whole : NamedEquivalent output.name (primitiveDifference (endpoint first) (endpoint path.terminal)).name)
  (wholeOriginal : whole = PrimitivePath.Integral.pathComparison_ofObservations endpoint source observed
    path output outputOriginal)
  (calibration : NamedEquivalent (anchors ⟨0, Nat.succ_pos vertices.length⟩).name
    Chart.Anchor.Unit.exactOneAnchor.output.name)
  (calibrationOriginal : UnitOriginal (anchors ⟨0, Nat.succ_pos vertices.length⟩) calibration)
  (seedOriginal : endpoint first = Chart.Anchor.Unit.exactOneAnchor.output)
  (finished : Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0)
    (anchors (Fin.last vertices.length)) period completed.2.1.val)
  (finishedOriginal : finished = Endpoint.Reading.finish_ofComparisons output
    (anchors ⟨0, Nat.succ_pos vertices.length⟩) (anchors (Fin.last vertices.length)) period
    (endpoint first) (endpoint path.terminal) completed.2.1.val completed.2.2
    (whole.trans (Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg (endpoint first)) (endpoint path.terminal)))
    (Word.Oriented.unitSeedCalibration (endpoint first) (anchors ⟨0, Nat.succ_pos vertices.length⟩)
      seedOriginal calibration))

/-- Certify the same completed genuine heterogeneous finish without rebuilding any source or observation.

Every source certificate and the initial programme calibration is explicit.
The supplied whole FTC and completed controller retain exact original
factory equations; their value is adopted, including distinct request starts.
-/
def Finished.ofObservations
    (originals : ∀ index, Original (observed (path.step index))
      (anchors index.castSucc) (anchors index.succ) period (counts index) (readings index))
    (calibrationOriginal : UnitOriginal (anchors ⟨0, Nat.succ_pos vertices.length⟩) calibration) :
    Finished endpoint source observed path (anchors (Fin.last vertices.length)) period completed.2.1.val :=
  ⟨finished, FinishWitness.ofPath anchors counts readings originals output outputOriginal
    completed completedOriginal whole wholeOriginal calibration calibrationOriginal seedOriginal
    finished finishedOriginal rfl rfl finished (by
      exact (HEq.rfl : HEq finished finished).trans (heq_of_eq
        (finishPath_ofObservations_previous (originals := originals) (calibrationOriginal := calibrationOriginal)
          endpoint source observed path anchors counts period readings output outputOriginal completed
          completedOriginal whole wholeOriginal calibration seedOriginal finished finishedOriginal).symm))⟩

include originals calibrationOriginal in
/-- Genuine heterogeneous finish certification preserves the complete supplied controller value. -/
theorem Finished.ofObservations_comparison :
    (Finished.ofObservations (originals := originals) (calibrationOriginal := calibrationOriginal)
      endpoint source observed path anchors counts period readings output outputOriginal completed
      completedOriginal whole wholeOriginal calibration seedOriginal finished finishedOriginal).comparison =
      finished := by
  rfl

end PathFactory

section IntegralFinish

variable {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
  (endpoint : Vertex → CoherentNamed)
  (source : ∀ {first last}, Step first last → PrimitivePath (endpoint first) (endpoint last))
  (observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (source step))
  {first : Vertex} {vertices : List Vertex} (path : Data.List.Path Step Included first vertices)
  (potential period : CoherentNamed) (count : Int)
  (step : Step first path.terminal) (included : Included path.terminal)
      (pathOriginal : HEq path (Data.List.Path.cons step (Data.List.Path.nil path.terminal included)))
      (initialPotential : CoherentNamed)
      (reading : Endpoint.Reading (observed step).output initialPotential potential period count)
      (sourceOriginal : Original (observed step) initialPotential potential period count reading)
      (whole : NamedEquivalent (observed step).output.name
        (primitiveDifference (endpoint first) (endpoint path.terminal)).name)
      (wholeOriginal : whole = (observed step).comparison)
      (calibration : NamedEquivalent initialPotential.name Chart.Anchor.Unit.exactOneAnchor.output.name)
      (calibrationOriginal : UnitOriginal initialPotential calibration)
      (seedOriginal : endpoint first = Chart.Anchor.Unit.exactOneAnchor.output)
      (actual : Endpoint.Reading (endpoint path.terminal) (CoherentNamed.Coherence.exact 0) potential period count)
      (actualOriginal : actual = Endpoint.Reading.finish_ofComparisons (observed step).output initialPotential potential
        period (endpoint first) (endpoint path.terminal) count reading
        (whole.trans (Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg (endpoint first)) (endpoint path.terminal)))
        (Word.Oriented.unitSeedCalibration (endpoint first) initialPotential seedOriginal calibration))

/-- Adopt the same original singleton Integral finish with genuine source, whole FTC and unit calibration.

The original path, step and callbacks retain the actual source Integral.
Its completed FTC, source comparison, unit calibration and supplied
finish remain unchanged. No outer zero fold, replacement programme or
alternative completed controller is constructed.
-/
def Finished.ofIntegral : Finished endpoint source observed path potential period count :=
  ⟨actual, FinishWitness.ofIntegral step included pathOriginal initialPotential reading sourceOriginal
    whole wholeOriginal calibration calibrationOriginal seedOriginal actual actualOriginal⟩

/-- Direct original-Integral adoption preserves the complete same finished comparison. -/
theorem Finished.ofIntegral_comparison :
    (Finished.ofIntegral endpoint source observed path potential period count step included pathOriginal
      initialPotential reading sourceOriginal whole wholeOriginal calibration calibrationOriginal seedOriginal
      actual actualOriginal).comparison = actual := by
  rfl

end IntegralFinish

end FinishViews

section Transitions

open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence

universe uSource vSource uTarget vTarget

/-- Subtract two finished endpoint readings with the same genuine potential and signed period.

This arithmetic branch keeps both supplied completed comparisons. The
common endpoint residual cancels, while the owned integer-cast equations
preserve the exact target-minus-source coefficient.
-/
private def finishedDifference (source target potential period : CoherentNamed) (sourceCount targetCount : Int)
    (sourceReading : Endpoint.Reading source (CoherentNamed.Coherence.exact 0) potential period sourceCount)
    (targetReading : Endpoint.Reading target (CoherentNamed.Coherence.exact 0) potential period targetCount) :
    NamedEquivalent (subtractName target source).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((targetCount - sourceCount : Int) : Canonical))
        period).name := by
  have operands := Congruence.coherentAdd_respects _ _ _ _ targetReading
    (coherentNeg_respects _ _ sourceReading)
  have difference := operands.trans (Endpoint.differenceAnchored (CoherentNamed.Coherence.exact 0)
    potential period (targetCount : Canonical) (sourceCount : Canonical))
  have coefficient : ((targetCount - sourceCount : Int) : Canonical) =
      (targetCount : Canonical) + -(sourceCount : Canonical) :=
    (Algebra.Ring.IntCast.add targetCount (-sourceCount)).trans
      (congrArg (fun value : Canonical => (targetCount : Canonical) + value)
        (Algebra.Ring.IntCast.neg sourceCount))
  exact Eq.ndrec (motive := fun value : Canonical => NamedEquivalent (subtractName target source).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact value) period).name) difference coefficient.symm

/-- Genuine independently finished paths classify the original anchored transition by their scanned count difference.

Each supplied finish retains its own original heterogeneous path, source
Integrals, whole FTC, unit-to-initial joining geometry and seed calibration.
The same endpoint potential and period retain the norm and included-cut
Prefix caches. Actual terminal-output equations identify the two original
charts; no desired transition reading or exponential identity is an input.
The completed comparison consumes both saved output names and finish
controllers without rereading path terminals or chart programmes. Both
independent chronological request starts remain retained.
-/
def Finished.transition
    {SourceVertex : Type uSource} {SourceStep : SourceVertex → SourceVertex → Type vSource}
    {SourceIncluded : SourceVertex → Prop}
    {sourceEndpoint : SourceVertex → CoherentNamed}
    {sourcePrimitive : ∀ {first last}, SourceStep first last →
      PrimitivePath (sourceEndpoint first) (sourceEndpoint last)}
    {sourceObserved : ∀ {first last} (step : SourceStep first last), PrimitivePath.Integral (sourcePrimitive step)}
    {sourceFirst : SourceVertex} {sourceVertices : List SourceVertex}
    {sourcePath : Data.List.Path SourceStep SourceIncluded sourceFirst sourceVertices}
    {TargetVertex : Type uTarget} {TargetStep : TargetVertex → TargetVertex → Type vTarget}
    {TargetIncluded : TargetVertex → Prop}
    {targetEndpoint : TargetVertex → CoherentNamed}
    {targetPrimitive : ∀ {first last}, TargetStep first last →
      PrimitivePath (targetEndpoint first) (targetEndpoint last)}
    {targetObserved : ∀ {first last} (step : TargetStep first last), PrimitivePath.Integral (targetPrimitive step)}
    {targetFirst : TargetVertex} {targetVertices : List TargetVertex}
    {targetPath : Data.List.Path TargetStep TargetIncluded targetFirst targetVertices}
    {potential period : CoherentNamed} {sourceCount targetCount : Int}
    (sourceFinished : Finished sourceEndpoint sourcePrimitive sourceObserved sourcePath potential period sourceCount)
    (targetFinished : Finished targetEndpoint targetPrimitive targetObserved targetPath potential period targetCount)
    (sourceOutput targetOutput : CoherentNamed)
    {input : CoherentNamed} (sourceChart targetChart : Chart.Anchored.AnchoredChart input)
    (sourceTerminalOriginal : sourceOutput = sourceEndpoint sourcePath.terminal)
    (targetTerminalOriginal : targetOutput = targetEndpoint targetPath.terminal)
    (sourceChartOriginal : sourceOutput = sourceChart.output)
    (targetChartOriginal : targetOutput = targetChart.output) :
    NamedEquivalent (Chart.Transition.transition sourceChart targetChart).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((targetCount - sourceCount : Int) : Canonical))
        period).name := by
  let retainedSource := Eq.ndrec (motive := fun output : CoherentNamed =>
    Endpoint.Reading output (CoherentNamed.Coherence.exact 0) potential period sourceCount)
    sourceFinished.comparison sourceTerminalOriginal.symm
  let retainedTarget := Eq.ndrec (motive := fun output : CoherentNamed =>
    Endpoint.Reading output (CoherentNamed.Coherence.exact 0) potential period targetCount)
    targetFinished.comparison targetTerminalOriginal.symm
  have actual := finishedDifference sourceOutput targetOutput potential period sourceCount targetCount
    retainedSource retainedTarget
  have same : subtractName targetOutput sourceOutput = Chart.Transition.transition sourceChart targetChart :=
    congrArg₂ subtractName targetChartOriginal sourceChartOriginal
  exact Eq.ndrec (motive := fun output : CoherentNamed => NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact ((targetCount - sourceCount : Int) : Canonical))
      period).name) actual same

open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- Connect two genuine finished logarithm paths to their same original geometric branch correction.

The finishes are indexed by each retained initial winding plus its own
independent traversal crossing count. Both actual final-lift readbacks
identify the supplied original Correction. Its value law and the original
branch winding laws derive the analytic coefficient internally, including
all initial complete turns. No desired count or transition reading is an
input. The supplied completed transition is adopted through its exact
original factory equation, preserving that same executable controller.
-/
def Finished.transition_ofBranches
    {SourceVertex : Type uSource} {SourceStep : SourceVertex → SourceVertex → Type vSource}
    {SourceIncluded : SourceVertex → Prop}
    {sourceEndpoint : SourceVertex → CoherentNamed}
    {sourcePrimitive : ∀ {first last}, SourceStep first last →
      PrimitivePath (sourceEndpoint first) (sourceEndpoint last)}
    {sourceObserved : ∀ {first last} (step : SourceStep first last), PrimitivePath.Integral (sourcePrimitive step)}
    {sourceFirst : SourceVertex} {sourceVertices : List SourceVertex}
    {sourcePath : Data.List.Path SourceStep SourceIncluded sourceFirst sourceVertices}
    {TargetVertex : Type uTarget} {TargetStep : TargetVertex → TargetVertex → Type vTarget}
    {TargetIncluded : TargetVertex → Prop}
    {targetEndpoint : TargetVertex → CoherentNamed}
    {targetPrimitive : ∀ {first last}, TargetStep first last →
      PrimitivePath (targetEndpoint first) (targetEndpoint last)}
    {targetObserved : ∀ {first last} (step : TargetStep first last), PrimitivePath.Integral (targetPrimitive step)}
    {targetFirst : TargetVertex} {targetVertices : List TargetVertex}
    {targetPath : Data.List.Path TargetStep TargetIncluded targetFirst targetVertices}
    {potential period : CoherentNamed}
    {sourceEdge targetEdge : PolynomialEdge}
    (sourceScan : Turn.Path.Winding.Comparison sourceEdge 1)
    (targetScan : Turn.Path.Winding.Comparison targetEdge 1)
    {sourceInitial targetInitial : Turn.Lifted 1}
    (sourceBranch : Turn.Path.Branch sourceScan.traversal sourceInitial)
    (targetBranch : Turn.Path.Branch targetScan.traversal targetInitial)
    (sourceFinal targetFinal : Turn.Lifted 1)
    (sourceFinalOriginal : sourceFinal = sourceBranch.final)
    (targetFinalOriginal : targetFinal = targetBranch.final)
    (correction : Turn.Lifted.Correction sourceFinal targetFinal)
    (sourceFinished : Finished sourceEndpoint sourcePrimitive sourceObserved sourcePath potential period
      (sourceInitial.winding + sourceScan.traversal.crossings))
    (targetFinished : Finished targetEndpoint targetPrimitive targetObserved targetPath potential period
      (targetInitial.winding + targetScan.traversal.crossings))
    (sourceOutput targetOutput : CoherentNamed)
    {input : CoherentNamed} (sourceChart targetChart : Chart.Anchored.AnchoredChart input)
    (sourceTerminalOriginal : sourceOutput = sourceEndpoint sourcePath.terminal)
    (targetTerminalOriginal : targetOutput = targetEndpoint targetPath.terminal)
    (sourceChartOriginal : sourceOutput = sourceChart.output)
    (targetChartOriginal : targetOutput = targetChart.output)
    (completed : NamedEquivalent (Chart.Transition.transition sourceChart targetChart).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (((targetInitial.winding + targetScan.traversal.crossings) -
          (sourceInitial.winding + sourceScan.traversal.crossings) : Int) : Canonical)) period).name)
    (_completedOriginal : completed = Finished.transition sourceFinished targetFinished
      sourceOutput targetOutput sourceChart targetChart
      sourceTerminalOriginal targetTerminalOriginal sourceChartOriginal targetChartOriginal) :
    NamedEquivalent (Chart.Transition.transition sourceChart targetChart).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (correction.value : Canonical))
        period).name := by
  have sourceWinding := (congrArg Turn.Lifted.winding sourceFinalOriginal).trans sourceBranch.winding_eq
  have targetWinding := (congrArg Turn.Lifted.winding targetFinalOriginal).trans targetBranch.winding_eq
  have coefficient := correction.value_eq.trans (congrArg₂ Int.sub targetWinding sourceWinding)
  exact Eq.ndrec (motive := fun count : Int => NamedEquivalent
    (Chart.Transition.transition sourceChart targetChart).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period).name) completed coefficient.symm

/-- The geometric connection retains the original two-finish transition construction exactly. -/
private theorem transition_ofBranches_original_proof
    {SourceVertex : Type uSource} {SourceStep : SourceVertex → SourceVertex → Type vSource}
    {SourceIncluded : SourceVertex → Prop}
    {sourceEndpoint : SourceVertex → CoherentNamed}
    {sourcePrimitive : ∀ {first last}, SourceStep first last →
      PrimitivePath (sourceEndpoint first) (sourceEndpoint last)}
    {sourceObserved : ∀ {first last} (step : SourceStep first last), PrimitivePath.Integral (sourcePrimitive step)}
    {sourceFirst : SourceVertex} {sourceVertices : List SourceVertex}
    {sourcePath : Data.List.Path SourceStep SourceIncluded sourceFirst sourceVertices}
    {TargetVertex : Type uTarget} {TargetStep : TargetVertex → TargetVertex → Type vTarget}
    {TargetIncluded : TargetVertex → Prop}
    {targetEndpoint : TargetVertex → CoherentNamed}
    {targetPrimitive : ∀ {first last}, TargetStep first last →
      PrimitivePath (targetEndpoint first) (targetEndpoint last)}
    {targetObserved : ∀ {first last} (step : TargetStep first last), PrimitivePath.Integral (targetPrimitive step)}
    {targetFirst : TargetVertex} {targetVertices : List TargetVertex}
    {targetPath : Data.List.Path TargetStep TargetIncluded targetFirst targetVertices}
    {potential period : CoherentNamed}
    {sourceEdge targetEdge : PolynomialEdge}
    (sourceScan : Turn.Path.Winding.Comparison sourceEdge 1)
    (targetScan : Turn.Path.Winding.Comparison targetEdge 1)
    {sourceInitial targetInitial : Turn.Lifted 1}
    (sourceBranch : Turn.Path.Branch sourceScan.traversal sourceInitial)
    (targetBranch : Turn.Path.Branch targetScan.traversal targetInitial)
    (sourceFinal targetFinal : Turn.Lifted 1)
    (sourceFinalOriginal : sourceFinal = sourceBranch.final)
    (targetFinalOriginal : targetFinal = targetBranch.final)
    (correction : Turn.Lifted.Correction sourceFinal targetFinal)
    (sourceFinished : Finished sourceEndpoint sourcePrimitive sourceObserved sourcePath potential period
      (sourceInitial.winding + sourceScan.traversal.crossings))
    (targetFinished : Finished targetEndpoint targetPrimitive targetObserved targetPath potential period
      (targetInitial.winding + targetScan.traversal.crossings))
    (sourceOutput targetOutput : CoherentNamed)
    {input : CoherentNamed} (sourceChart targetChart : Chart.Anchored.AnchoredChart input)
    (sourceTerminalOriginal : sourceOutput = sourceEndpoint sourcePath.terminal)
    (targetTerminalOriginal : targetOutput = targetEndpoint targetPath.terminal)
    (sourceChartOriginal : sourceOutput = sourceChart.output)
    (targetChartOriginal : targetOutput = targetChart.output)
    (completed : NamedEquivalent (Chart.Transition.transition sourceChart targetChart).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (((targetInitial.winding + targetScan.traversal.crossings) -
          (sourceInitial.winding + sourceScan.traversal.crossings) : Int) : Canonical)) period).name)
    (_completedOriginal : completed = Finished.transition sourceFinished targetFinished
      sourceOutput targetOutput sourceChart targetChart
      sourceTerminalOriginal targetTerminalOriginal sourceChartOriginal targetChartOriginal) :
    Finished.transition_ofBranches sourceScan targetScan sourceBranch targetBranch sourceFinal targetFinal
      sourceFinalOriginal targetFinalOriginal correction sourceFinished targetFinished sourceOutput targetOutput
      sourceChart targetChart sourceTerminalOriginal targetTerminalOriginal sourceChartOriginal targetChartOriginal
      completed _completedOriginal =
      let sourceWinding := (congrArg Turn.Lifted.winding sourceFinalOriginal).trans sourceBranch.winding_eq
      let targetWinding := (congrArg Turn.Lifted.winding targetFinalOriginal).trans targetBranch.winding_eq
      let coefficient := correction.value_eq.trans (congrArg₂ Int.sub targetWinding sourceWinding)
      Eq.ndrec (motive := fun count : Int => NamedEquivalent
        (Chart.Transition.transition sourceChart targetChart).name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period).name)
        completed coefficient.symm := rfl

/-- The original branch-correction connection has the same complete transition controller. -/
theorem Finished.transition_ofBranches_original
    {SourceVertex : Type uSource} {SourceStep : SourceVertex → SourceVertex → Type vSource}
    {SourceIncluded : SourceVertex → Prop}
    {sourceEndpoint : SourceVertex → CoherentNamed}
    {sourcePrimitive : ∀ {first last}, SourceStep first last →
      PrimitivePath (sourceEndpoint first) (sourceEndpoint last)}
    {sourceObserved : ∀ {first last} (step : SourceStep first last), PrimitivePath.Integral (sourcePrimitive step)}
    {sourceFirst : SourceVertex} {sourceVertices : List SourceVertex}
    {sourcePath : Data.List.Path SourceStep SourceIncluded sourceFirst sourceVertices}
    {TargetVertex : Type uTarget} {TargetStep : TargetVertex → TargetVertex → Type vTarget}
    {TargetIncluded : TargetVertex → Prop}
    {targetEndpoint : TargetVertex → CoherentNamed}
    {targetPrimitive : ∀ {first last}, TargetStep first last →
      PrimitivePath (targetEndpoint first) (targetEndpoint last)}
    {targetObserved : ∀ {first last} (step : TargetStep first last), PrimitivePath.Integral (targetPrimitive step)}
    {targetFirst : TargetVertex} {targetVertices : List TargetVertex}
    {targetPath : Data.List.Path TargetStep TargetIncluded targetFirst targetVertices}
    {potential period : CoherentNamed}
    {sourceEdge targetEdge : PolynomialEdge}
    (sourceScan : Turn.Path.Winding.Comparison sourceEdge 1)
    (targetScan : Turn.Path.Winding.Comparison targetEdge 1)
    {sourceInitial targetInitial : Turn.Lifted 1}
    (sourceBranch : Turn.Path.Branch sourceScan.traversal sourceInitial)
    (targetBranch : Turn.Path.Branch targetScan.traversal targetInitial)
    (sourceFinal targetFinal : Turn.Lifted 1)
    (sourceFinalOriginal : sourceFinal = sourceBranch.final)
    (targetFinalOriginal : targetFinal = targetBranch.final)
    (correction : Turn.Lifted.Correction sourceFinal targetFinal)
    (sourceFinished : Finished sourceEndpoint sourcePrimitive sourceObserved sourcePath potential period
      (sourceInitial.winding + sourceScan.traversal.crossings))
    (targetFinished : Finished targetEndpoint targetPrimitive targetObserved targetPath potential period
      (targetInitial.winding + targetScan.traversal.crossings))
    (sourceOutput targetOutput : CoherentNamed)
    {input : CoherentNamed} (sourceChart targetChart : Chart.Anchored.AnchoredChart input)
    (sourceTerminalOriginal : sourceOutput = sourceEndpoint sourcePath.terminal)
    (targetTerminalOriginal : targetOutput = targetEndpoint targetPath.terminal)
    (sourceChartOriginal : sourceOutput = sourceChart.output)
    (targetChartOriginal : targetOutput = targetChart.output)
    (completed : NamedEquivalent (Chart.Transition.transition sourceChart targetChart).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (((targetInitial.winding + targetScan.traversal.crossings) -
          (sourceInitial.winding + sourceScan.traversal.crossings) : Int) : Canonical)) period).name)
    (_completedOriginal : completed = Finished.transition sourceFinished targetFinished
      sourceOutput targetOutput sourceChart targetChart
      sourceTerminalOriginal targetTerminalOriginal sourceChartOriginal targetChartOriginal) :
    Finished.transition_ofBranches sourceScan targetScan sourceBranch targetBranch sourceFinal targetFinal
      sourceFinalOriginal targetFinalOriginal correction sourceFinished targetFinished sourceOutput targetOutput
      sourceChart targetChart sourceTerminalOriginal targetTerminalOriginal sourceChartOriginal targetChartOriginal
      completed _completedOriginal =
      let sourceWinding := (congrArg Turn.Lifted.winding sourceFinalOriginal).trans sourceBranch.winding_eq
      let targetWinding := (congrArg Turn.Lifted.winding targetFinalOriginal).trans targetBranch.winding_eq
      let coefficient := correction.value_eq.trans (congrArg₂ Int.sub targetWinding sourceWinding)
      Eq.ndrec (motive := fun count : Int => NamedEquivalent
        (Chart.Transition.transition sourceChart targetChart).name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period).name)
        completed coefficient.symm :=
  transition_ofBranches_original_proof sourceScan targetScan sourceBranch targetBranch sourceFinal targetFinal
    sourceFinalOriginal targetFinalOriginal correction sourceFinished targetFinished sourceOutput targetOutput
    sourceChart targetChart sourceTerminalOriginal targetTerminalOriginal sourceChartOriginal targetChartOriginal
      completed _completedOriginal

end Transitions

end SourceReading

end SourceReadings

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

end
