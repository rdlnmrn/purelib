module

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Chart
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product.Output
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Units
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Path
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Request
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Parameter
import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Triangles.Metric.Sector
import Purelib.Geometry.Triangles.Metric.Refinement
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Geometry.Plane.Metric.Pullback
import Purelib.Geometry.Plane.Metric.Positive
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Geometry.Triangles.Metric.Sector.Observation
import Purelib.Geometry.Triangles.Metric.Sector.Observation.Parameter

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Geometry.Rational.Plane.Turn.Direction.Parameter
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Approximation.Gaussian.Division.Prepared.Quotient.Scale
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Interval
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Parameter
import Purelib.Integration.Program.Gaussian.Scale
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Partition
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Pairing
import Purelib.Geometry.Projective.Homography.Parameter.Normalization
import Purelib.Geometry.Plane.Quadrant
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Observation
import Purelib.Integration.Program.Gaussian.Cached.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Cases

/-!
# Original positive-parameter diamond source programs

The actual four original curve/differential/preparation banks are shared
by parameter-one and parameter-five source constructions. The floor
belongs to these actual finite-prefix samples, separately from any
logarithm-period or scanner interpretation.
-/

namespace TestPurelib.Geometry.Rational.DiamondSource

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Cases (quarticCycleFinFourCases)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical.Line
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- Materialize the actual original canonical curves once in quadrant order. -/
private def curves := vectorOfFn diamondSide

/-- Retain the genuine derivative of each same original curve. -/
private def differentials := DependentVector.ofFn fun index : Fin 4 =>
  RationalCurve.Differential.ofCurve (curves index)

/-- Prepare those same original curves using their already retained derivative banks. -/
private def preparations := DependentVector.ofFn fun index : Fin 4 =>
  Prepared.ofDifferential (differentials.get index) 0 1

/-- Construct the parameter-one source while adopting the original geometry banks. -/
private def unitSource := Diamond.Source.ofPrepared 1 (by decide) curves (vectorOfFn_apply _) preparations

/-- Construct the non-unit source from those same original geometry banks. -/
private def fiveSource := Diamond.Source.ofPrepared 5 (by decide) curves (vectorOfFn_apply _) preparations

/-- Both actual constructions retain the supplied original curve owner. -/
example : unitSource.curves = curves ∧ fiveSource.curves = curves := ⟨rfl, rfl⟩

/-- Both parameter constructions adopt the same original preparation/differential bank. -/
example : HEq unitSource.preparations preparations ∧ HEq fiveSource.preparations preparations :=
  ⟨HEq.rfl, HEq.rfl⟩

/-- Each actual parameter-one program genuinely admits its original side coefficient. -/
example (index : Fin 4) : (unitSource.programs index).Admits
    ((preparations.get index).turningCoefficient 1) := unitSource.admitted index

/-- The same actual four parameter-one stage samples have the derived floor two. -/
example (stage : Nat) : (2 : Rational) ≤
    ((RefinementProgram.geometricSum unitSource.word).sample stage).re := by
  exact ((show (2 : Rational) = 4 / (1 + 1) by decide).trans unitSource.period_floor.symm).trans_le
    (unitSource.period_sample_lower stage)

/-- The non-unit original parameter retains its distinct rational two-thirds sample floor. -/
example (stage : Nat) : (2 / 3 : Rational) ≤
    ((RefinementProgram.geometricSum fiveSource.word).sample stage).re := by
  exact ((show (2 / 3 : Rational) = 4 / (1 + 5) by decide).trans fiveSource.period_floor.symm).trans_le
    (fiveSource.period_sample_lower stage)

/-- Both constructed source banks have actual real samples at every original finite stage. -/
example (stage : Nat) : ((RefinementProgram.geometricSum unitSource.word).sample stage).im = 0 ∧
    ((RefinementProgram.geometricSum fiveSource.word).sample stage).im = 0 :=
  ⟨unitSource.period_sample_im stage, fiveSource.period_sample_im stage⟩

open Purelib.Integration
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Observation.Source (Recording)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Fraction.Order

/-- Retain the original admitted first-side source as the actual numerator producer. -/
private def numeratorView := (unitSource.programs 0).certifiedView

/-- Construct the original four-side period model once, sharing its retained side views. -/
private def unitPeriod := unitSource.periodProgram

/-- A supplied original unit-period preparation retains its actual admitted singleton side cell. -/
example {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared unitPeriod request)
    (entry : Fin 4) : (prepared.cache.model entry).model.cells =
      [unitSource.preparedCell unitPeriod rfl prepared entry] :=
  unitSource.preparedCell_original unitPeriod rfl prepared entry

/-- Its same retained unit-parameter cell pays the original prepared side's whole-cell coefficient residual. -/
example {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared unitPeriod request)
    (entry : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Norm.Basic.normSq
      ((unitSource.preparedCell unitPeriod rfl prepared entry).displacement *
        Evaluation.eval
          (unitSource.preparedCell unitPeriod rfl prepared entry).polynomial ⟨time, 0⟩ -
        (preparations.get entry).turningCoefficient 1 time) ≤
      (unitSource.preparedCell unitPeriod rfl prepared entry).weightedAllowance :=
  unitSource.preparedCell_paid unitPeriod rfl prepared entry time lower upper

/-- Materialize the original ordered period output once for both sides of its reflexive adoption. -/
private def unitPeriodOutput := RefinementProgram.outputSum unitSource.word

/-- Adopt the same original period output twice without folding or replacing its program bank. -/
private def unitPeriodComparison := RefinementProgram.OutputSumComparison.ofOutputs unitPeriodOutput unitPeriodOutput
  rfl rfl (Equivalence.NamedEquivalent.refl unitPeriodOutput.name)

/-- Prepare the actual first-side numerator and whole-loop denominator once for the original quotient. -/
private def normalized (first last : CertifiedProgram.Request) :=
  let numerator := numeratorView.program.prepare first
  let period := unitPeriod.prepare last
  unitSource.normalizeOfPrepared unitPeriodComparison numeratorView.program numerator unitPeriod rfl period

/-- The retained numerator program still admits the original prepared side coefficient. -/
example : (unitSource.programs 0).Admits ((preparations.get 0).turningCoefficient 1) := unitSource.admitted 0

/-- Cache-process observations concern that same original admitted numerator output. -/
example (request : CertifiedProgram.Request) : Equivalence.NamedEquivalent
    (numeratorView.program.channel (numeratorView.program.prepare request).toState).name
    (unitSource.programs 0).output.name := numeratorView.program.channel_equivalent _

/-- Retain the two actual positive squared-error targets in their original order. -/
private def coarse : Observation.Request := Observation.Request.ofPositive 1 (by decide)

/-- The second request asks for a genuinely smaller squared-error target. -/
private def fine : Observation.Request := Observation.Request.ofPositive (1 / 4) (by decide)

/-- The original recording type retains both dependent request results and their actual chronological histories. -/
private def Requests (first last : CertifiedProgram.Request) :=
  let quotient := normalized first last
  let initial := Recording.initial quotient.output.name.process quotient.output.name.state
  (before : Recording.RequestResult initial coarse) ×
    Recording.RequestResult before.next fine

/-- Execute each of the two original requests once and retain both full original results. -/
private def requests (first last : CertifiedProgram.Request) : Requests first last :=
  let quotient := normalized first last
  let initial := Recording.initial quotient.output.name.process quotient.output.name.state
  let before := initial.prepareRequest coarse
  let after := before.next.prepareRequest fine
  ⟨before, after⟩

/-- Both actual replies pay their own original requested squared-error scale. -/
example (first last : CertifiedProgram.Request) :
    (requests first last).1.occurrence.reply.radiusSq < 1 ∧
      (requests first last).2.occurrence.reply.radiusSq < 1 / 4 := by
  constructor
  · have actual := (requests first last).1.occurrence.accurate
    rewrite [(requests first last).1.questionEq] at actual
    exact actual
  · have actual := (requests first last).2.occurrence.accurate
    rewrite [(requests first last).2.questionEq] at actual
    exact actual

/-- The exact retained next result contains both actual ordered numerical occurrences. -/
example (first last : CertifiedProgram.Request) :
    (requests first last).2.next.occurrences =
      [(requests first last).1.occurrence, (requests first last).2.occurrence] := by
  rewrite [(requests first last).2.occurrencesEq, (requests first last).1.occurrencesEq]
  rfl

/-- The retained final witness still satisfies the original quotient observation's finite predicate. -/
example (first last : CertifiedProgram.Request) :
    let quotient := normalized first last
    let final := (requests first last).2.next.current
    quotient.output.name.process.Possible quotient.output.name.state
      (quotient.output.name.process.witness final.state).val :=
  (requests first last).2.next.current.history.latest_witness_possible_initial

namespace QuarterRotation

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Retain a genuine counterclockwise quarter rotation, with both off-diagonal entries nonzero. -/
private def map : Matrix2.Invertible Rational := ⟨⟨0, -1, 1, 0⟩, by decide⟩

/-- The same actual original matrix has strictly positive determinant. -/
private theorem positive : 0 < map.matrix.determinant := by decide

/-- Compute its same original inverse once for the entire geometry bank. -/
private def inverse := map.inverse

/-- Retain the actual original physical image vertices. -/
private def vertices := Diamond.imageVertices map.matrix

/-- Retain the actual inverse-axis table for the original canonical grouping. -/
private def preimages := Diamond.imageVertices inverse.matrix

/-- Compute the same original physical source axis partitions once. -/
private def sources := Diamond.partitions vertices

/-- Compute the same original inverse-image grouping partitions once. -/
private def targets := Diamond.partitions preimages

/-- Retain the actual midpoint quadrants of all original source cells. -/
private def selected := Diamond.quadrants vertices sources

/-- Retain the original forward homographies from those same quadrant entries. -/
private def maps := Diamond.parameters vertices sources selected

/-- Retain the actual original inverse-side midpoint selections. -/
private def backSelected := Diamond.quadrants preimages targets

/-- Retain the actual inverse homographies from their same original selections. -/
private def backMaps := Diamond.parameters preimages targets backSelected

/-- The exhaustive original bijection consumes the same retained forward and inverse geometry tables. -/
private def pairing := Diamond.pairingOfTables map inverse rfl positive vertices preimages (fun _ => rfl)
  (fun _ => rfl) sources targets selected maps backSelected backMaps
  (Diamond.quadrants_at vertices sources) (Diamond.parameters_at vertices sources selected)
  (Diamond.quadrants_at preimages targets) (Diamond.parameters_at preimages targets backSelected)

/-- All actual source cells are the original full unit interval, including their original bounded parents. -/
private theorem source_bounds : ∀ side : Quadrant, ∀ position : Fin (sources.get side).count,
    (cellAt (sources.get side) position).lower = 0 ∧ (cellAt (sources.get side) position).upper = 1 := by decide

/-- All actual inverse-side cells are the original full unit interval in their own retained order. -/
private theorem target_bounds : ∀ side : Quadrant, ∀ position : Fin (targets.get side).count,
    (cellAt (targets.get side) position).lower = 0 ∧ (cellAt (targets.get side) position).upper = 1 := by decide

/-- Each rotated side is the actual original affine segment between its same matrix-image vertices. -/
private theorem source_curve : ∀ side : Quadrant,
    diamondSide (Quadrant.next side) =
      segment (vertices side) (vertices (Quadrant.next side)) := by
  have indices : ∀ side : Quadrant, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide
  intro side
  rcases indices side with rfl | rfl | rfl | rfl <;> rfl

/-- Cache every original endpoint-normalized homography once. -/
private def normalized := DependentVector.ofFn fun side : Quadrant =>
  vectorOfFn fun position : Fin (sources.get side).count => Parameter.normalize ((maps.get side) position)
    (cellAt (sources.get side) position).lower (cellAt (sources.get side) position).upper

/-- Each normalized entry retains its exact actual homography and original source cell. -/
private theorem normalized_at (source : Diamond.Occurrence vertices sources) :
    (normalized.get source.1) source.2 = Parameter.normalize ((maps.get source.1) source.2)
      (cellAt (sources.get source.1) source.2).lower (cellAt (sources.get source.1) source.2).upper := by
  dsimp only [normalized]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Retain each actual positive radial endpoint floor once. -/
private def minima := DependentVector.ofFn fun side : Quadrant =>
  vectorOfFn fun position : Fin (sources.get side).count => floor ((selected.get side) position)
    (vertices side) (vertices (Quadrant.next side)) (cellAt (sources.get side) position)

/-- Each floor entry belongs to its exact original selected quadrant, vertices and cell. -/
private theorem minima_at (source : Diamond.Occurrence vertices sources) :
    (minima.get source.1) source.2 = floor ((selected.get source.1) source.2)
      (vertices source.1) (vertices (Quadrant.next source.1)) (cellAt (sources.get source.1) source.2) := by
  dsimp only [minima]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Read the four same original source programs in the actual physical quarter-rotated order. -/
private def physicalWord {parameter : Rational} (source : Diamond.Source parameter) : List RefinementProgram :=
  [source.programs 1, source.programs 2, source.programs 3, source.programs 0]

/-- Reassemble the rotated source through genuine admissions and the generic matrix-period construction.

The original positive-parameter bank supplies all four actual programs
and preparation caches. Rotation selects those same physical curves and
programs in cyclic order, constructing no replacement expression,
program or source observer. The parameter-one and parameter-five clients
retain their original bank owners throughout this construction.
-/
private def comparison {parameter : Rational} (source : Diamond.Source parameter) :
    RefinementProgram.OutputSumComparison (physicalWord source) source.word :=
  let physicalCurves := vectorOfFn fun side : Quadrant => source.curves (Quadrant.next side)
  have physicalCurves_eq (side : Quadrant) : physicalCurves side =
      segment (vertices side) (vertices (Quadrant.next side)) :=
    (vectorOfFn_apply _ side).trans ((source.curves_eq (Quadrant.next side)).trans (source_curve side))
  let wholePreparations : DependentVector (fun side : Quadrant => Prepared (physicalCurves side) 0 1) :=
    DependentVector.ofFn fun side => by
      rewrite [show physicalCurves side = source.curves (Quadrant.next side) from vectorOfFn_apply _ side]
      exact source.preparations.get (Quadrant.next side)
  let originalPreparations : Diamond.PreparationBank vertices sources physicalCurves :=
    DependentVector.ofFn fun side => DependentVector.ofFn fun position => by
      rewrite [(source_bounds side position).1, (source_bounds side position).2]
      exact wholePreparations.get side
  let projectedPreparations : Diamond.ProjectedPreparationBank vertices sources physicalCurves maps :=
    DependentVector.ofFn fun side => DependentVector.ofFn fun position =>
      let curve := project (physicalCurves side) ((maps.get side) position)
      let differential := RationalCurve.Differential.ofCurve curve
      Prepared.ofDifferential differential
        (cellAt (sources.get side) position).lower (cellAt (sources.get side) position).upper
  let canonicalPreparations : Diamond.PreparationBank preimages targets source.curves :=
    DependentVector.ofFn fun side => DependentVector.ofFn fun position => by
      rewrite [(target_bounds side position).1, (target_bounds side position).2]
      exact source.preparations.get side
  let physicalPrograms := vectorOfFn fun side : Quadrant => source.programs (Quadrant.next side)
  have physicalAdmitted (side : Quadrant) : (physicalPrograms side).Admits
      ((wholePreparations.get side).turningCoefficient parameter) := by
    have curveEq : source.curves (Quadrant.next side) = physicalCurves side :=
      (vectorOfFn_apply (fun side : Quadrant => source.curves (Quadrant.next side)) side).symm
    have admitted := (source.admitted (Quadrant.next side)).congr (fun time _ _ =>
      (source.preparations.get (Quadrant.next side)).turningCoefficient_congr
        (wholePreparations.get side) curveEq rfl rfl parameter time)
    rewrite [show physicalPrograms side = source.programs (Quadrant.next side) from vectorOfFn_apply _ side]
    exact admitted
  let originalPrograms := DependentVector.ofFn fun side : Quadrant =>
    vectorOfFn fun _ : Fin (sources.get side).count => physicalPrograms side
  let canonicalPrograms := DependentVector.ofFn fun side : Quadrant =>
    vectorOfFn fun _ : Fin (targets.get side).count => source.programs side
  have originalAdmitted (original : Diamond.Occurrence vertices sources) :
      ((originalPrograms.get original.1) original.2).Admits
        (((originalPreparations.get original.1).get original.2).turningCoefficient parameter) := by
    have admitted := (physicalAdmitted original.1).congr (fun time _ _ =>
      (wholePreparations.get original.1).turningCoefficient_congr
        ((originalPreparations.get original.1).get original.2) rfl
        (source_bounds original.1 original.2).1.symm (source_bounds original.1 original.2).2.symm parameter time)
    dsimp only [originalPrograms]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
    exact admitted
  have canonicalAdmitted (target : Diamond.Occurrence preimages targets) :
      ((canonicalPrograms.get target.1) target.2).Admits
        (((canonicalPreparations.get target.1).get target.2).turningCoefficient parameter) := by
    have admitted := (source.admitted target.1).congr (fun time _ _ =>
      (source.preparations.get target.1).turningCoefficient_congr
        ((canonicalPreparations.get target.1).get target.2) rfl
        (target_bounds target.1 target.2).1.symm (target_bounds target.1 target.2).2.symm parameter time)
    dsimp only [canonicalPrograms]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
    exact admitted
  let wholeWords := vectorOfFn fun side : Quadrant => [physicalPrograms side]
  let wholeCanonicalWords := vectorOfFn fun side : Quadrant => [source.programs side]
  let sourceWords := vectorOfFn fun side : Quadrant => List.ofFn fun position => (originalPrograms.get side) position
  let pairedWords := vectorOfFn fun side : Quadrant => List.ofFn fun position : Fin (sources.get side).count =>
    let target := pairing.forward ⟨side, position⟩
    (canonicalPrograms.get target.1) target.2
  let canonicalWords := vectorOfFn fun side : Quadrant =>
    List.ofFn fun position => (canonicalPrograms.get side) position
  let wholeFolds := vectorOfFn fun side : Quadrant => RefinementProgram.outputSum (wholeWords side)
  let wholeCanonicalFolds := vectorOfFn fun side : Quadrant => RefinementProgram.outputSum (wholeCanonicalWords side)
  let canonicalPieceFolds := vectorOfFn fun side : Quadrant => RefinementProgram.outputSum (canonicalWords side)
  let sides := List.ofFn fun side : Quadrant => side
  let pairedGeometric := RefinementProgram.geometricSum (sides.flatMap fun side => pairedWords side)
  let canonicalGeometric := RefinementProgram.geometricSum (sides.flatMap fun side => canonicalWords side)
  Diamond.full_period_compare map inverse rfl positive vertices preimages (fun _ => rfl) (fun _ => rfl)
    sources targets selected maps backSelected backMaps (Diamond.quadrants_at vertices sources)
    (Diamond.parameters_at vertices sources selected) (Diamond.quadrants_at preimages targets)
    (Diamond.parameters_at preimages targets backSelected) pairing rfl physicalCurves source.curves
    physicalCurves_eq source.curves_eq wholePreparations source.preparations originalPreparations projectedPreparations
    canonicalPreparations normalized minima normalized_at minima_at physicalPrograms source.programs
    originalPrograms canonicalPrograms parameter source.positive physicalAdmitted source.admitted
    originalAdmitted canonicalAdmitted wholeWords wholeCanonicalWords sourceWords pairedWords canonicalWords
    (vectorOfFn_apply _) (vectorOfFn_apply _) (vectorOfFn_apply _) (vectorOfFn_apply _) (vectorOfFn_apply _)
    wholeFolds wholeCanonicalFolds canonicalPieceFolds (vectorOfFn_apply _) (vectorOfFn_apply _) (vectorOfFn_apply _)
    pairedGeometric canonicalGeometric rfl rfl

/-- The parameter-one source comparison executes the general construction on the same retained original program bank. -/
private def unitComparison := comparison unitSource

/-- The non-unit comparison uses the same geometric pipeline with the actual original parameter-five source bank. -/
private def fiveComparison := comparison fiveSource

/-- Both actual comparisons retain the same original canonical four-side source word as their target bank. -/
example : unitComparison.last = RefinementProgram.outputSum unitSource.word ∧
    fiveComparison.last = RefinementProgram.outputSum fiveSource.word :=
  ⟨unitComparison.target_eq, fiveComparison.target_eq⟩

end QuarterRotation

namespace ParameterPeriod

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Retain the actual original parameter-twenty source bank on the same existing four curve/preparation caches. -/
private def twentySource := Diamond.Source.ofPrepared 20 (by decide) curves (vectorOfFn_apply _) preparations

/-- Retain the actual factor two from the original parameter twenty to parameter five. -/
private def change : Pair.ParameterMap Rational 20 5 := Pair.ParameterMap.ofFactor 2 (by decide) (by decide)

/-- Retain the actual positively oriented diagonal image matrix once. -/
private def map : Matrix2.Invertible Rational := ⟨⟨1, 0, 0, change.factor⟩, by decide⟩

/-- The same actual original matrix has strictly positive determinant. -/
private theorem positive : 0 < map.matrix.determinant := by decide

/-- Compute its same original inverse once for the entire geometry bank. -/
private def inverse := map.inverse

/-- Retain the actual original physical image vertices. -/
private def vertices := Diamond.imageVertices map.matrix

/-- Retain the actual inverse-axis table for the original canonical grouping. -/
private def preimages := Diamond.imageVertices inverse.matrix

/-- Compute the same original physical source axis partitions once. -/
private def sources := Diamond.partitions vertices

/-- Compute the same original inverse-image grouping partitions once. -/
private def targets := Diamond.partitions preimages

/-- Retain the actual midpoint quadrants of all original source cells. -/
private def selected := Diamond.quadrants vertices sources

/-- Retain the original forward homographies from those same quadrant entries. -/
private def maps := Diamond.parameters vertices sources selected

/-- Retain the actual original inverse-side midpoint selections. -/
private def backSelected := Diamond.quadrants preimages targets

/-- Retain the actual inverse homographies from their same original selections. -/
private def backMaps := Diamond.parameters preimages targets backSelected

/-- The exhaustive original bijection consumes the same retained forward and inverse geometry tables. -/
private def pairing := Diamond.pairingOfTables map inverse rfl positive vertices preimages (fun _ => rfl)
  (fun _ => rfl) sources targets selected maps backSelected backMaps
  (Diamond.quadrants_at vertices sources) (Diamond.parameters_at vertices sources selected)
  (Diamond.quadrants_at preimages targets) (Diamond.parameters_at preimages targets backSelected)

/-- All actual source cells are the original full unit interval, including their original bounded parents. -/
private theorem source_bounds : ∀ side : Quadrant, ∀ position : Fin (sources.get side).count,
    (cellAt (sources.get side) position).lower = 0 ∧ (cellAt (sources.get side) position).upper = 1 := by decide

/-- All actual inverse-side cells are the original full unit interval in their own retained order. -/
private theorem target_bounds : ∀ side : Quadrant, ∀ position : Fin (targets.get side).count,
    (cellAt (targets.get side) position).lower = 0 ∧ (cellAt (targets.get side) position).upper = 1 := by decide

/-- Cache every original endpoint-normalized homography once. -/
private def normalized := DependentVector.ofFn fun side : Quadrant =>
  vectorOfFn fun position : Fin (sources.get side).count => Parameter.normalize ((maps.get side) position)
    (cellAt (sources.get side) position).lower (cellAt (sources.get side) position).upper

/-- Each normalized entry retains its exact actual homography and original source cell. -/
private theorem normalized_at (source : Diamond.Occurrence vertices sources) :
    (normalized.get source.1) source.2 = Parameter.normalize ((maps.get source.1) source.2)
      (cellAt (sources.get source.1) source.2).lower (cellAt (sources.get source.1) source.2).upper := by
  dsimp only [normalized]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Retain each actual positive radial endpoint floor once. -/
private def minima := DependentVector.ofFn fun side : Quadrant =>
  vectorOfFn fun position : Fin (sources.get side).count => floor ((selected.get side) position)
    (vertices side) (vertices (Quadrant.next side)) (cellAt (sources.get side) position)

/-- Each floor entry belongs to its exact original selected quadrant, vertices and cell. -/
private theorem minima_at (source : Diamond.Occurrence vertices sources) :
    (minima.get source.1) source.2 = floor ((selected.get source.1) source.2)
      (vertices source.1) (vertices (Quadrant.next source.1)) (cellAt (sources.get source.1) source.2) := by
  dsimp only [minima]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Materialize the four actual original parameter-image curves once from the same retained matrix-image vertices. -/
private def imageCurves := vectorOfFn fun side : Quadrant => segment (vertices side) (vertices (Quadrant.next side))

/-- Each same retained image curve is its actual original adjacent-vertex segment. -/
private theorem imageCurves_eq (side : Quadrant) :
    imageCurves side = segment (vertices side) (vertices (Quadrant.next side)) := vectorOfFn_apply _ side

/-- Materialize each actual image quotient derivative once. -/
private def imageDifferentials := DependentVector.ofFn fun side : Quadrant =>
  RationalCurve.Differential.ofCurve (imageCurves side)

/-- Prepare the same actual image curves while adopting their original derivative-bank entries. -/
private def imagePrepared := DependentVector.ofFn fun side : Quadrant =>
  Prepared.ofDifferential (imageDifferentials.get side) 0 1

/-- Scale each same original parameter-twenty program once to obtain its actual image-source program. -/
private def imagePrograms := vectorOfFn fun side : Quadrant => (twentySource.programs side).scale ⟨change.factor, 0⟩

/-- Retain all four image-source occurrences in their original physical order. -/
private def word : List RefinementProgram := [imagePrograms 0, imagePrograms 1, imagePrograms 2, imagePrograms 3]

/-- The actual retained image word is the same original source word with its genuine parameter factor. -/
private theorem word_eq : word = twentySource.word.map (fun program => program.scale ⟨change.factor, 0⟩) := by
  change [imagePrograms 0, imagePrograms 1, imagePrograms 2, imagePrograms 3] = _
  dsimp only [Diamond.Source.word, List.map]
  rewrite [show imagePrograms 0 = (twentySource.programs 0).scale ⟨change.factor, 0⟩ from vectorOfFn_apply _ 0,
    show imagePrograms 1 = (twentySource.programs 1).scale ⟨change.factor, 0⟩ from vectorOfFn_apply _ 1,
    show imagePrograms 2 = (twentySource.programs 2).scale ⟨change.factor, 0⟩ from vectorOfFn_apply _ 2,
    show imagePrograms 3 = (twentySource.programs 3).scale ⟨change.factor, 0⟩ from vectorOfFn_apply _ 3]
  rfl

/-- True source admissions and exhaustive actual matrix-cell reassemblies derive the cross-parameter full period.

Both original parameter-twenty and parameter-five Source banks remain
unchanged. Actual whole and one-cell views adopt their original programs
and preparations. The actual image program bank is scaled once and reused
for both whole and piece occurrences; no program is regenerated for a row.
-/
private def comparison : RefinementProgram.OutputSumComparison word fiveSource.word :=
  let unitPreparations : Diamond.PreparationBank vertices sources twentySource.curves :=
    DependentVector.ofFn fun side => DependentVector.ofFn fun position => by
      rewrite [(source_bounds side position).1, (source_bounds side position).2]
      exact twentySource.preparations.get side
  let originalPreparations : Diamond.PreparationBank vertices sources imageCurves :=
    DependentVector.ofFn fun side => DependentVector.ofFn fun position => by
      rewrite [(source_bounds side position).1, (source_bounds side position).2]
      exact imagePrepared.get side
  let projectedPreparations : Diamond.ProjectedPreparationBank vertices sources imageCurves maps :=
    DependentVector.ofFn fun side => DependentVector.ofFn fun position =>
      let curve := project (imageCurves side) ((maps.get side) position)
      let differential := RationalCurve.Differential.ofCurve curve
      Prepared.ofDifferential differential
        (cellAt (sources.get side) position).lower (cellAt (sources.get side) position).upper
  let canonicalPreparations : Diamond.PreparationBank preimages targets fiveSource.curves :=
    DependentVector.ofFn fun side => DependentVector.ofFn fun position => by
      rewrite [(target_bounds side position).1, (target_bounds side position).2]
      exact fiveSource.preparations.get side
  let unitPrograms := DependentVector.ofFn fun side : Quadrant =>
    vectorOfFn fun _ : Fin (sources.get side).count => twentySource.programs side
  let originalPrograms := DependentVector.ofFn fun side : Quadrant =>
    vectorOfFn fun _ : Fin (sources.get side).count => imagePrograms side
  let canonicalPrograms := DependentVector.ofFn fun side : Quadrant =>
    vectorOfFn fun _ : Fin (targets.get side).count => fiveSource.programs side
  have unitAdmitted (occurrence : Diamond.Occurrence vertices sources) :
      ((unitPrograms.get occurrence.1) occurrence.2).Admits
        (((unitPreparations.get occurrence.1).get occurrence.2).turningCoefficient 20) := by
    have admitted := (twentySource.admitted occurrence.1).congr (fun time _ _ =>
      (twentySource.preparations.get occurrence.1).turningCoefficient_congr
        ((unitPreparations.get occurrence.1).get occurrence.2) rfl
        (source_bounds occurrence.1 occurrence.2).1.symm (source_bounds occurrence.1 occurrence.2).2.symm 20 time)
    dsimp only [unitPrograms]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
    exact admitted
  have canonicalAdmitted (occurrence : Diamond.Occurrence preimages targets) :
      ((canonicalPrograms.get occurrence.1) occurrence.2).Admits
        (((canonicalPreparations.get occurrence.1).get occurrence.2).turningCoefficient 5) := by
    have admitted := (fiveSource.admitted occurrence.1).congr (fun time _ _ =>
      (fiveSource.preparations.get occurrence.1).turningCoefficient_congr
        ((canonicalPreparations.get occurrence.1).get occurrence.2) rfl
        (target_bounds occurrence.1 occurrence.2).1.symm (target_bounds occurrence.1 occurrence.2).2.symm 5 time)
    dsimp only [canonicalPrograms]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
    exact admitted
  have originalPrograms_eq (occurrence : Diamond.Occurrence vertices sources) :
      (originalPrograms.get occurrence.1) occurrence.2 =
        ((unitPrograms.get occurrence.1) occurrence.2).scale ⟨change.factor, 0⟩ := by
    dsimp only [originalPrograms, unitPrograms]
    rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply]
    exact vectorOfFn_apply _ _
  let wholeWords := vectorOfFn fun side : Quadrant => [imagePrograms side]
  let wholeCanonicalWords := vectorOfFn fun side : Quadrant => [fiveSource.programs side]
  let sourceWords := vectorOfFn fun side : Quadrant => List.ofFn fun position => (originalPrograms.get side) position
  let pairedWords := vectorOfFn fun side : Quadrant => List.ofFn fun position : Fin (sources.get side).count =>
    let target := pairing.forward ⟨side, position⟩
    (canonicalPrograms.get target.1) target.2
  let canonicalWords := vectorOfFn fun side : Quadrant =>
    List.ofFn fun position => (canonicalPrograms.get side) position
  let wholeFolds := vectorOfFn fun side : Quadrant => RefinementProgram.outputSum (wholeWords side)
  let wholeCanonicalFolds := vectorOfFn fun side : Quadrant => RefinementProgram.outputSum (wholeCanonicalWords side)
  let canonicalPieceFolds := vectorOfFn fun side : Quadrant => RefinementProgram.outputSum (canonicalWords side)
  let sides := List.ofFn fun side : Quadrant => side
  let pairedGeometric := RefinementProgram.geometricSum (sides.flatMap fun side => pairedWords side)
  let canonicalGeometric := RefinementProgram.geometricSum (sides.flatMap fun side => canonicalWords side)
  Diamond.parameter_period_compare change twentySource fiveSource map inverse rfl positive rfl vertices preimages
    (fun _ => rfl) (fun _ => rfl) sources targets selected maps backSelected backMaps
    (Diamond.quadrants_at vertices sources) (Diamond.parameters_at vertices sources selected)
    (Diamond.quadrants_at preimages targets) (Diamond.parameters_at preimages targets backSelected)
    pairing rfl imageCurves imageCurves_eq imagePrepared unitPreparations originalPreparations projectedPreparations
    canonicalPreparations normalized minima normalized_at minima_at imagePrograms (vectorOfFn_apply _)
    unitPrograms originalPrograms canonicalPrograms originalPrograms_eq unitAdmitted canonicalAdmitted
    wholeWords wholeCanonicalWords sourceWords pairedWords canonicalWords
    (vectorOfFn_apply _) (vectorOfFn_apply _) (vectorOfFn_apply _) (vectorOfFn_apply _) (vectorOfFn_apply _)
    wholeFolds wholeCanonicalFolds canonicalPieceFolds (vectorOfFn_apply _) (vectorOfFn_apply _) (vectorOfFn_apply _)
    pairedGeometric canonicalGeometric rfl rfl

/-- The original image period samples have exactly their original parameter-map scale, without changing units to one. -/
example (stage : Nat) : (RefinementProgram.geometricSum word).sample stage =
    (⟨change.factor, 0⟩ : Canonical) * (RefinementProgram.geometricSum twentySource.word).sample stage := by
  rewrite [word_eq]
  exact RefinementProgram.geometricSum_scale_sample _ _ stage

/-- The actual source-period comparison retains the same original parameter-five bank output. -/
example : comparison.last = RefinementProgram.outputSum fiveSource.word := comparison.target_eq

/-- Retain an actual signed image-arc numerator rather than replacing its source with a scalar reading. -/
private def signedNumerator := (imagePrograms 0).scale (-1)

/-- Retain the same signed original source program in its existing certified view. -/
private def signedView := signedNumerator.certifiedView

/-- Materialize the same original parameter-five positive denominator bank once. -/
private def period := fiveSource.periodProgram

/-- The non-unit period adopts the supplied original request's actual singleton side cell. -/
example {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared period request)
    (entry : Fin 4) : (prepared.cache.model entry).model.cells =
      [fiveSource.preparedCell period rfl prepared entry] :=
  fiveSource.preparedCell_original period rfl prepared entry

/-- The same parameter-five cell pays its genuine coefficient residual in the original non-unit source units. -/
example {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared period request)
    (entry : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Norm.Basic.normSq
      ((fiveSource.preparedCell period rfl prepared entry).displacement *
        Evaluation.eval
          (fiveSource.preparedCell period rfl prepared entry).polynomial ⟨time, 0⟩ -
        (preparations.get entry).turningCoefficient 5 time) ≤
      (fiveSource.preparedCell period rfl prepared entry).weightedAllowance :=
  fiveSource.preparedCell_paid period rfl prepared entry time lower upper

/-- Adopt both actual prepared operand caches and the genuine cross-parameter source-period comparison. -/
private def normalizedQuotient (first last : CertifiedProgram.Request) :=
  let numerator := signedView.program.prepare first
  let denominator := period.prepare last
  fiveSource.normalizeOfPrepared comparison signedView.program numerator period rfl denominator

/-- The first actual signed normalized-source observation requests its own positive squared tolerance. -/
private def coarse : Observation.Request := Observation.Request.ofPositive 1 (by decide)

/-- The next actual request asks for a strictly smaller squared tolerance. -/
private def fine : Observation.Request := Observation.Request.ofPositive (1 / 4) (by decide)

/-- Retain both original requested replies and their chronological recording owners. -/
private def Requests (first last : CertifiedProgram.Request) :=
  let quotient := normalizedQuotient first last
  let initial := Recording.initial quotient.output.name.process quotient.output.name.state
  (before : Recording.RequestResult initial coarse) ×
    Recording.RequestResult before.next fine

/-- Compute each actual signed-source request once on the same retained quotient and recording chain. -/
private def requests (first last : CertifiedProgram.Request) : Requests first last :=
  let quotient := normalizedQuotient first last
  let initial := Recording.initial quotient.output.name.process quotient.output.name.state
  let before := initial.prepareRequest coarse
  let after := before.next.prepareRequest fine
  ⟨before, after⟩

/-- The actual two signed replies pay both original positive error requests. -/
example (first last : CertifiedProgram.Request) :
    (requests first last).1.occurrence.reply.radiusSq < 1 ∧
      (requests first last).2.occurrence.reply.radiusSq < 1 / 4 := by
  constructor
  · have accurate := (requests first last).1.occurrence.accurate
    rewrite [(requests first last).1.questionEq] at accurate
    exact accurate
  · have accurate := (requests first last).2.occurrence.accurate
    rewrite [(requests first last).2.questionEq] at accurate
    exact accurate

/-- The final retained recording contains both actual signed-source occurrences in their original request order. -/
example (first last : CertifiedProgram.Request) : (requests first last).2.next.occurrences =
    [(requests first last).1.occurrence, (requests first last).2.occurrence] := by
  rewrite [(requests first last).2.occurrencesEq, (requests first last).1.occurrencesEq]
  rfl

namespace Normalized

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Arithmetic.Mul (scaleName)
open Purelib.Riemann.Periods

/-- Retain the actual original signed parameter-twenty numerator once. -/
private def sourceSigned := (twentySource.programs 0).scale (-1)

/-- Retain that original signed program's own certified cache view. -/
private def sourceView := sourceSigned.certifiedView

/-- The two actual signed source programs derive their genuine parameter-unit scaling from original same-stage samples.

Both original programs remain supplied inputs to their geometric views.
The nested integrand-scaling readbacks commute the two exact factors;
no auxiliary scaled program is constructed by this comparison.
-/
private def signedScaling : Equivalence.NamedEquivalent signedNumerator.output.name
    (scaleName ⟨change.factor, 0⟩ sourceSigned.output).name := by
  let source := sourceSigned.geometric
  let image := signedNumerator.geometric
  let exact := Geometric.GeometricApproximation.exact (⟨change.factor, 0⟩ : Canonical)
  let product := exact.mul source
  let sourceAgreement := Program.Comparison.output_equivalent_geometric sourceSigned
  let imageAgreement := Program.Comparison.output_equivalent_geometric signedNumerator
  let multiplication := PeriodMatrix.ScaledInverseCertificate.coherentMul_equivalent_geometricMul
    (CoherentNamed.Coherence.exact (⟨change.factor, 0⟩ : Canonical)) sourceSigned.output exact source
    (Geometric.Coherent.Comparison.geometricExact_equivalent_exact ⟨change.factor, 0⟩).symm sourceAgreement
  have samples : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed image).name
      (PeriodMatrix.geometricNamed product).name := by
    apply PeriodMatrix.ScaledInverseCertificate.geometricNamed_equivalent_of_samples
    intro stage
    change (signedNumerator.model stage).integralSample =
      (⟨change.factor, 0⟩ : Canonical) * (sourceSigned.model stage).integralSample
    dsimp only [signedNumerator, sourceSigned]
    rewrite [RefinementProgram.scale_integralSample,
      show imagePrograms 0 = (twentySource.programs 0).scale ⟨change.factor, 0⟩ from vectorOfFn_apply _ 0,
      RefinementProgram.scale_integralSample, RefinementProgram.scale_integralSample]
    exact (Canonical.mul_assoc _ _ _).symm.trans
      ((congrArg (fun factor : Canonical => factor * ((twentySource.programs 0).model stage).integralSample)
        (Canonical.mul_comm _ _)).trans (Canonical.mul_assoc _ _ _))
  exact imageAgreement.trans (samples.trans multiplication.symm)

/-- Retain the actual unscaled original parameter-twenty whole-bank output once. -/
private def sourceOutput := RefinementProgram.outputSum twentySource.word

/-- Retain that same original source's geometric sample fold once. -/
private def sourceGeometric := RefinementProgram.geometricSum twentySource.word

/-- Retain the actual scaled original word's geometric fold once. -/
private def imageGeometric := RefinementProgram.geometricSum word

/-- Adopt the same original unscaled whole-bank output on both sides of its reflexive period comparison. -/
private def sourceComparison := RefinementProgram.OutputSumComparison.ofOutputs sourceOutput sourceOutput
  rfl rfl (Equivalence.NamedEquivalent.refl sourceOutput.name)

/-- Literal ordered scaling and the same four supplied folds derive the original period-unit scaling operationally. -/
private def periodScaling : Equivalence.NamedEquivalent comparison.first.name
    (scaleName ⟨change.factor, 0⟩ sourceComparison.first).name :=
  RefinementProgram.outputSum_scale_ofOutputs twentySource.word word ⟨change.factor, 0⟩ word_eq
    sourceOutput comparison.first sourceGeometric imageGeometric rfl comparison.source_eq rfl rfl

/-- Retain the actual original parameter-twenty period program once. -/
private def sourcePeriod := twentySource.periodProgram

/-- Construct both retained normalized quotients, their genuine finite comparison and two actual requests on each.

Each original operand preparation is materialized once. The true signed
numerator and full-period scaling relations compare the two actual cached
quotient outputs. Both original quotient processes, paid denominators and
chronological request results remain in the returned tuple.
-/
private def pairedRequests (first last : CertifiedProgram.Request) :=
  let sourceNumerator := sourceView.program.prepare first
  let imageNumerator := signedView.program.prepare first
  let sourceDenominator := sourcePeriod.prepare last
  let imageDenominator := period.prepare last
  let left := twentySource.normalizeOfPrepared sourceComparison sourceView.program sourceNumerator
    sourcePeriod rfl sourceDenominator
  let right := fiveSource.normalizeOfPrepared comparison signedView.program imageNumerator period rfl imageDenominator
  let sourceInput := sourceView.program.channel sourceNumerator.toState
  let imageInput := signedView.program.channel imageNumerator.toState
  let scalar := CoherentNamed.Coherence.exact (⟨change.factor, 0⟩ : Canonical)
  have sourceAgreement : Equivalence.NamedEquivalent sourceInput.name sourceSigned.output.name :=
    sourceView.program.channel_equivalent sourceNumerator.toState
  have imageAgreement : Equivalence.NamedEquivalent imageInput.name signedNumerator.output.name :=
    signedView.program.channel_equivalent imageNumerator.toState
  let numerators := imageAgreement.trans (signedScaling.trans
    (Congruence.coherentMul_respects scalar scalar sourceSigned.output sourceInput
      (Equivalence.NamedEquivalent.refl scalar.name) sourceAgreement.symm))
  let equivalent := Division.Prepared.Quotient.common_scale left right ⟨change.factor, 0⟩ (by decide)
    numerators periodScaling
  let sourceInitial := Recording.initial left.output.name.process left.output.name.state
  let sourceBefore := sourceInitial.prepareRequest coarse
  let sourceAfter := sourceBefore.next.prepareRequest fine
  let imageInitial := Recording.initial right.output.name.process right.output.name.state
  let imageBefore := imageInitial.prepareRequest coarse
  let imageAfter := imageBefore.next.prepareRequest fine
  (left, right, equivalent, (sourceBefore, sourceAfter), (imageBefore, imageAfter))

/-- The two actual normalized output channels have a paid finite operational comparison. -/
example (first last : CertifiedProgram.Request) : Equivalence.NamedEquivalent
    (pairedRequests first last).1.output.name (pairedRequests first last).2.1.output.name :=
  (pairedRequests first last).2.2.1

/-- The source quotient's two retained requests pay their actual original positive tolerances. -/
example (first last : CertifiedProgram.Request) :
    (pairedRequests first last).2.2.2.1.1.occurrence.reply.radiusSq < 1 ∧
      (pairedRequests first last).2.2.2.1.2.occurrence.reply.radiusSq < 1 / 4 := by
  constructor
  · have accurate := (pairedRequests first last).2.2.2.1.1.occurrence.accurate
    rewrite [(pairedRequests first last).2.2.2.1.1.questionEq] at accurate
    exact accurate
  · have accurate := (pairedRequests first last).2.2.2.1.2.occurrence.accurate
    rewrite [(pairedRequests first last).2.2.2.1.2.questionEq] at accurate
    exact accurate

/-- The image quotient's two retained requests pay the same actual positive tolerances independently. -/
example (first last : CertifiedProgram.Request) :
    (pairedRequests first last).2.2.2.2.1.occurrence.reply.radiusSq < 1 ∧
      (pairedRequests first last).2.2.2.2.2.occurrence.reply.radiusSq < 1 / 4 := by
  constructor
  · have accurate := (pairedRequests first last).2.2.2.2.1.occurrence.accurate
    rewrite [(pairedRequests first last).2.2.2.2.1.questionEq] at accurate
    exact accurate
  · have accurate := (pairedRequests first last).2.2.2.2.2.occurrence.accurate
    rewrite [(pairedRequests first last).2.2.2.2.2.questionEq] at accurate
    exact accurate

/-- A requested cross-parameter comparison computes actual later indices for both same retained normalized outputs. -/
private def paidComparison (first last : CertifiedProgram.Request) (sourceStart imageStart : Nat)
    (target : Rational) (positive : 0 < target) :=
  let retained := pairedRequests first last
  retained.2.2.1.compare sourceStart imageStart target positive

/-- The requested finite comparison preserves both original lower index bounds. -/
example (first last : CertifiedProgram.Request) (sourceStart imageStart : Nat)
    (target : Rational) (positive : 0 < target) :
    sourceStart ≤ (paidComparison first last sourceStart imageStart target positive).leftIndex ∧
      imageStart ≤ (paidComparison first last sourceStart imageStart target positive).rightIndex :=
  ⟨(paidComparison first last sourceStart imageStart target positive).left_ge,
    (paidComparison first last sourceStart imageStart target positive).right_ge⟩

/-- Both original quotient histories retain their two actual occurrences in chronological order. -/
example (first last : CertifiedProgram.Request) :
    (pairedRequests first last).2.2.2.1.2.next.occurrences =
      [(pairedRequests first last).2.2.2.1.1.occurrence, (pairedRequests first last).2.2.2.1.2.occurrence] ∧
    (pairedRequests first last).2.2.2.2.2.next.occurrences =
      [(pairedRequests first last).2.2.2.2.1.occurrence, (pairedRequests first last).2.2.2.2.2.occurrence] := by
  constructor
  · exact (pairedRequests first last).2.2.2.1.2.occurrencesEq.trans
      (congrArg (fun entries => entries ++ [(pairedRequests first last).2.2.2.1.2.occurrence])
        (pairedRequests first last).2.2.2.1.1.occurrencesEq)
  · exact (pairedRequests first last).2.2.2.2.2.occurrencesEq.trans
      (congrArg (fun entries => entries ++ [(pairedRequests first last).2.2.2.2.2.occurrence])
        (pairedRequests first last).2.2.2.2.1.occurrencesEq)

end Normalized

namespace Weighted

open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint (Prefix)

/-- Retain the four genuine endpoint-weight homographies for the same actual non-unit parameter map. -/
private def matrices := vectorOfFn (Diamond.parameterWeights change)

/-- Retain every actual closed-cell denominator floor before comparison callbacks. -/
private def floors := vectorOfFn fun side : Quadrant =>
  min (Diamond.parameterWeight change side) (Diamond.parameterWeight change (Quadrant.next side))

/-- Retain each actual homography's derivative/displacement bound once. -/
private def tangents := vectorOfFn fun side : Quadrant => (matrices side).determinant ^ 2 / (floors side) ^ 4

/-- Retain the true quotient-parameter remainder bound on the same actual denominator floor. -/
private def remainders := vectorOfFn fun side : Quadrant =>
  ((matrices side).determinant * (matrices side).c) ^ 2 / (floors side) ^ 6

/-- Cache the same original parameter-twenty programs' output heads once. -/
private def sourceHeads := vectorOfFn fun side : Quadrant => (twentySource.programs side).output

/-- Cache the same independently constructed parameter-five programs' output heads once. -/
private def targetHeads := vectorOfFn fun side : Quadrant => (fiveSource.programs side).output

/-- Cache the same original scaled image programs' output heads once. -/
private def scaledHeads := vectorOfFn fun side : Quadrant => (imagePrograms side).output

/-- The four actual retained image curves are their original diagonal parameter-map images. -/
private theorem curves_original (side : Quadrant) : imageCurves side =
    parameterSegment change ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
      ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩ := by
  rcases quarticCycleFinFourCases side with rfl | rfl | rfl | rfl <;> rfl

/-- Genuine all-quarter source transport adopts the complete old source, image and target banks and folds.

Both original positive-parameter Source values, all actual image curves and
preparations, original programs, retained source/scaled/target heads and
existing whole output/geometric folds are shared. Actual positive weights
and genuine admissions derive the factor-two period relation without a
period, winding or desired normalized reading premise.
-/
private def periodMeaning : Equivalence.NamedEquivalent comparison.last.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (⟨change.factor, 0⟩ : Canonical)) Normalized.sourceOutput).name :=
  Diamond.parameter_weighted_period change twentySource fiveSource (by decide)
    imageCurves curves_original imagePrepared matrices (vectorOfFn_apply _)
    floors tangents remainders (vectorOfFn_apply _) (vectorOfFn_apply _) (vectorOfFn_apply _)
    imagePrograms (vectorOfFn_apply _) sourceHeads targetHeads scaledHeads
    (vectorOfFn_apply _) (vectorOfFn_apply _) (vectorOfFn_apply _)
    Normalized.sourceOutput comparison.last comparison.first rfl comparison.target_eq comparison.source_eq
    Normalized.sourceGeometric Normalized.imageGeometric rfl rfl

/-- The all-factor constructor derives the original target-period/source-period units on this same actual bank. -/
example : Equivalence.NamedEquivalent comparison.last.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (⟨2, 0⟩ : Canonical)) Normalized.sourceOutput).name :=
  periodMeaning

/-- The same original period matrix is borrowed for every actual interval comparison. -/
private def intervalMatrix := matrices 0

/-- The actual borrowed matrix retains its original constructor and axis-weight provenance. -/
private theorem intervalMatrix_original : intervalMatrix = Parameter.endpointWeights
    (Diamond.parameterWeight change 0) (Diamond.parameterWeight change (Quadrant.next 0)) :=
  (vectorOfFn_apply _ 0).trans (Diamond.parameterWeights_eq change 0)

/-- The same retained positive endpoint weights give every actual source interval its true image range. -/
private theorem interval_inside (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ Parameter.value intervalMatrix time ∧ Parameter.value intervalMatrix time ≤ 1 := by
  have range := Parameter.endpointWeights_inside _ _ time
    (Diamond.parameterWeight_positive change (by decide) 0)
    (Diamond.parameterWeight_positive change (by decide) (Quadrant.next 0)) inside
  have same := congrArg (fun matrix : Matrix2 Rational => Parameter.value matrix time) intervalMatrix_original
  exact ⟨range.1.trans_eq same.symm, same.trans_le range.2⟩

/-- Both signed interval clients retain the same original scalar parameter factor once. -/
private def intervalFactor : Canonical := ⟨change.factor, 0⟩

/-- Retain the same original scalar factor as one exact coherent operand for every quarter and prefix fold. -/
private def coefficient := CoherentNamed.Coherence.exact intervalFactor

/-- Retain each original source program's finite geometric sampling view once. -/
private def sourceViews := vectorOfFn fun side : Quadrant => (twentySource.programs side).geometric

/-- Retain each same original scaled program's finite geometric sampling view once. -/
private def scaledViews := vectorOfFn fun side : Quadrant => (imagePrograms side).geometric

/-- The actual old weighted caches retain their literal original Source/map construction provenance. -/
private theorem parameterImageConditions : ParameterImages.Conditions change twentySource imageCurves matrices floors
    tangents remainders intervalFactor coefficient imagePrograms scaledHeads sourceViews scaledViews :=
  ⟨curves_original, vectorOfFn_apply _, vectorOfFn_apply _, vectorOfFn_apply _, vectorOfFn_apply _, rfl, rfl,
    vectorOfFn_apply _, vectorOfFn_apply _, vectorOfFn_apply _, vectorOfFn_apply _⟩

/-- Adopt the actual old image/preparation/table/program/head/view globals without constructing replacements. -/
private def parameterImages : ParameterImages change twentySource :=
  ParameterImages.ofCaches imageCurves imagePrepared matrices floors tangents remainders intervalFactor coefficient
    imagePrograms scaledHeads sourceViews scaledViews parameterImageConditions

/-- All adopted image values and the complete original preparation bank retain their same cache identities. -/
private theorem parameterImages_original : parameterImages.curves = imageCurves ∧
    HEq parameterImages.preparations imagePrepared ∧ parameterImages.matrices = matrices ∧
    parameterImages.floors = floors ∧ parameterImages.tangents = tangents ∧ parameterImages.remainders = remainders ∧
    parameterImages.factor = intervalFactor ∧ parameterImages.coefficient = coefficient ∧
    parameterImages.programs = imagePrograms ∧ parameterImages.heads = scaledHeads ∧
    parameterImages.sourceViews = sourceViews ∧ parameterImages.scaledViews = scaledViews :=
  ParameterImages.ofCaches_original imageCurves imagePrepared matrices floors tangents remainders
    intervalFactor coefficient imagePrograms scaledHeads sourceViews scaledViews parameterImageConditions

/-- Materialize genuine per-quarter source comparisons from the same retained geometry, admissions and output heads. -/
private def quarterMeanings : DependentVector (fun side : Quadrant =>
    Equivalence.NamedEquivalent (targetHeads side).name (CoherentNamed.mul coefficient (sourceHeads side)).name) :=
  DependentVector.ofFn fun side : Quadrant =>
    Diamond.parameter_quarter_output change twentySource fiveSource (by decide) side (curves_original side)
      (imagePrepared.get side) (matrices side) (vectorOfFn_apply _ _) (floors side) (tangents side)
      (remainders side) (vectorOfFn_apply _ _) (vectorOfFn_apply _ _) (vectorOfFn_apply _ _)
      intervalFactor rfl (imagePrograms side) (vectorOfFn_apply _ _)
      (sourceHeads side) (targetHeads side) (scaledHeads side) (vectorOfFn_apply _ _)
      (vectorOfFn_apply _ _) (vectorOfFn_apply _ _) (sourceViews side) (scaledViews side)
      (vectorOfFn_apply _ _) (vectorOfFn_apply _ _)

namespace Descending

/-- Retain the actual original initial source parameter. -/
private def first : Rational := 1

/-- Retain the actual original terminal source parameter. -/
private def last : Rational := 0

/-- The actual initial endpoint is inside its same original canonical side. -/
private theorem first_inside : 0 ≤ first ∧ first ≤ 1 := by decide

/-- The actual terminal endpoint is inside that same original canonical side. -/
private theorem last_inside : 0 ≤ last ∧ last ≤ 1 := by decide

/-- Materialize the actual mapped initial endpoint once from the borrowed original matrix. -/
private def imageFirst := Parameter.value intervalMatrix first

/-- Materialize the actual mapped terminal endpoint once from the same borrowed original matrix. -/
private def imageLast := Parameter.value intervalMatrix last

/-- Retain the actual original source interval and its same supplied derivative bank. -/
private def sourcePrepared := (twentySource.preparations.get 0).restrict first last

/-- Retain the independent target interval on the original target curve and mapped endpoints. -/
private def targetPrepared := (fiveSource.preparations.get 0).restrict imageFirst imageLast

/-- Retain the actual original image interval with its same supplied image derivative bank. -/
private def weightedPrepared := (imagePrepared.get 0).restrict first last

/-- Retain the original source interval's actual rational coefficient table once. -/
private def sourceExpression := twentySource.intervalExpression 0 first last

/-- Retain the original target interval's actual rational coefficient table once. -/
private def targetExpression := fiveSource.intervalExpression 0 imageFirst imageLast

/-- Construct the genuinely bounded original source program from the same retained interval/table. -/
private def sourceProgram := twentySource.intervalProgram 0 first last first_inside last_inside
  sourcePrepared sourceExpression rfl

/-- Construct the independent target source program from its actual mapped endpoints and original caches. -/
private def targetProgram := fiveSource.intervalProgram 0 imageFirst imageLast
  (interval_inside first first_inside) (interval_inside last last_inside) targetPrepared targetExpression rfl

/-- Retain the actual original scaled source program, rather than rebuilding a target presentation. -/
private def scaled := sourceProgram.scale intervalFactor

/-- The same original source program genuinely admits the same actual interval coefficient. -/
private theorem source_admitted : sourceProgram.Admits (sourcePrepared.turningCoefficient 20) :=
  twentySource.interval_admitted 0 first last first_inside last_inside sourcePrepared sourceExpression rfl

/-- The independent actual target program has its genuine original interval admission. -/
private theorem target_admitted : targetProgram.Admits (targetPrepared.turningCoefficient 5) :=
  fiveSource.interval_admitted 0 imageFirst imageLast (interval_inside first first_inside)
    (interval_inside last last_inside) targetPrepared targetExpression rfl

/-- Cache the same original restricted matrix, preserving the signed source width. -/
private def restricted := Parameter.restrict intervalMatrix first last

/-- Cache the true restricted quotient tangent bound on the same inherited floor. -/
private def tangent := restricted.determinant ^ 2 / (floors 0) ^ 4

/-- Cache the true restricted quotient remainder bound on that same inherited floor. -/
private def remainder := (restricted.determinant * restricted.c) ^ 2 / (floors 0) ^ 6

/-- Retain the actual source program output once. -/
private def sourceOutput := sourceProgram.output

/-- Retain the actual target program output once. -/
private def targetOutput := targetProgram.output

/-- Retain the actual scaled source program output once. -/
private def scaledOutput := scaled.output

/-- Retain the same original source program's geometric view once. -/
private def sourceGeometric := sourceProgram.geometric

/-- Retain the same scaled program's actual geometric view once. -/
private def scaledGeometric := scaled.geometric

/-- Genuine source admissions and signed parameter geometry derive the actual retained interval source comparison. -/
private def intervalComparison : Equivalence.NamedEquivalent targetOutput.name scaledOutput.name :=
  Diamond.parameter_weighted_interval change twentySource fiveSource 0 (imagePrepared.get 0)
    intervalMatrix (floors 0) first last imageFirst imageLast sourcePrepared targetPrepared weightedPrepared
    restricted tangent remainder sourceProgram targetProgram scaled targetOutput scaledOutput
    (by decide) (curves_original 0) (vectorOfFn_apply _ 0) (vectorOfFn_apply _ 0)
    first_inside last_inside rfl rfl rfl rfl rfl rfl source_admitted target_admitted rfl rfl

/-- Original scalar-program laws compare the same four supplied observation caches without replay. -/
private def scaledMeaning : Equivalence.NamedEquivalent
    (Arithmetic.Mul.scaleName intervalFactor sourceOutput).name scaledOutput.name :=
  Program.Comparison.scaleProgram_output_equivalent_ofObservations intervalFactor sourceProgram scaled rfl
    sourceOutput scaledOutput sourceGeometric scaledGeometric rfl rfl rfl rfl

/-- The actual target interval source has its derived original non-unit source reading. -/
private def sourceMeaning : Equivalence.NamedEquivalent targetOutput.name
    (Arithmetic.Mul.scaleName intervalFactor sourceOutput).name := intervalComparison.trans scaledMeaning.symm

/-- The signed interval comparison retains both original source heads and the same scalar factor. -/
example : Equivalence.NamedEquivalent targetOutput.name
    (Arithmetic.Mul.scaleName intervalFactor sourceOutput).name := sourceMeaning

/-- The supplied original source interval still adopts its original derivative cache. -/
example : sourcePrepared.differential = (twentySource.preparations.get 0).differential := rfl

/-- The supplied original image interval still adopts its independent original image derivative cache. -/
example : weightedPrepared.differential = (imagePrepared.get 0).differential := rfl

end Descending

namespace Stationary

/-- Retain the actual original initial source parameter. -/
private def first : Rational := 1 / 3

/-- Retain the actual original terminal source parameter. -/
private def last : Rational := 1 / 3

/-- The actual initial endpoint is inside its same original canonical side. -/
private theorem first_inside : 0 ≤ first ∧ first ≤ 1 := by decide

/-- The actual terminal endpoint is inside that same original canonical side. -/
private theorem last_inside : 0 ≤ last ∧ last ≤ 1 := by decide

/-- Materialize the actual mapped initial endpoint once from the borrowed original matrix. -/
private def imageFirst := Parameter.value intervalMatrix first

/-- Materialize the actual mapped terminal endpoint once from the same borrowed original matrix. -/
private def imageLast := Parameter.value intervalMatrix last

/-- Retain the actual original source interval and its same supplied derivative bank. -/
private def sourcePrepared := (twentySource.preparations.get 0).restrict first last

/-- Retain the independent target interval on the original target curve and mapped endpoints. -/
private def targetPrepared := (fiveSource.preparations.get 0).restrict imageFirst imageLast

/-- Retain the actual original image interval with its same supplied image derivative bank. -/
private def weightedPrepared := (imagePrepared.get 0).restrict first last

/-- Retain the original source interval's actual rational coefficient table once. -/
private def sourceExpression := twentySource.intervalExpression 0 first last

/-- Retain the original target interval's actual rational coefficient table once. -/
private def targetExpression := fiveSource.intervalExpression 0 imageFirst imageLast

/-- Construct the genuinely bounded original source program from the same retained interval/table. -/
private def sourceProgram := twentySource.intervalProgram 0 first last first_inside last_inside
  sourcePrepared sourceExpression rfl

/-- Construct the independent target source program from its actual mapped endpoints and original caches. -/
private def targetProgram := fiveSource.intervalProgram 0 imageFirst imageLast
  (interval_inside first first_inside) (interval_inside last last_inside) targetPrepared targetExpression rfl

/-- Retain the actual original scaled source program, rather than rebuilding a target presentation. -/
private def scaled := sourceProgram.scale intervalFactor

/-- The same original source program genuinely admits the same actual interval coefficient. -/
private theorem source_admitted : sourceProgram.Admits (sourcePrepared.turningCoefficient 20) :=
  twentySource.interval_admitted 0 first last first_inside last_inside sourcePrepared sourceExpression rfl

/-- The independent actual target program has its genuine original interval admission. -/
private theorem target_admitted : targetProgram.Admits (targetPrepared.turningCoefficient 5) :=
  fiveSource.interval_admitted 0 imageFirst imageLast (interval_inside first first_inside)
    (interval_inside last last_inside) targetPrepared targetExpression rfl

/-- Cache the same original restricted matrix, preserving the signed source width. -/
private def restricted := Parameter.restrict intervalMatrix first last

/-- Cache the true restricted quotient tangent bound on the same inherited floor. -/
private def tangent := restricted.determinant ^ 2 / (floors 0) ^ 4

/-- Cache the true restricted quotient remainder bound on that same inherited floor. -/
private def remainder := (restricted.determinant * restricted.c) ^ 2 / (floors 0) ^ 6

/-- Retain the actual source program output once. -/
private def sourceOutput := sourceProgram.output

/-- Retain the actual target program output once. -/
private def targetOutput := targetProgram.output

/-- Retain the actual scaled source program output once. -/
private def scaledOutput := scaled.output

/-- Retain the same original source program's geometric view once. -/
private def sourceGeometric := sourceProgram.geometric

/-- Retain the same scaled program's actual geometric view once. -/
private def scaledGeometric := scaled.geometric

/-- Genuine source admissions and signed parameter geometry derive the actual retained interval source comparison. -/
private def intervalComparison : Equivalence.NamedEquivalent targetOutput.name scaledOutput.name :=
  Diamond.parameter_weighted_interval change twentySource fiveSource 0 (imagePrepared.get 0)
    intervalMatrix (floors 0) first last imageFirst imageLast sourcePrepared targetPrepared weightedPrepared
    restricted tangent remainder sourceProgram targetProgram scaled targetOutput scaledOutput
    (by decide) (curves_original 0) (vectorOfFn_apply _ 0) (vectorOfFn_apply _ 0)
    first_inside last_inside rfl rfl rfl rfl rfl rfl source_admitted target_admitted rfl rfl

/-- Original scalar-program laws compare the same four supplied observation caches without replay. -/
private def scaledMeaning : Equivalence.NamedEquivalent
    (Arithmetic.Mul.scaleName intervalFactor sourceOutput).name scaledOutput.name :=
  Program.Comparison.scaleProgram_output_equivalent_ofObservations intervalFactor sourceProgram scaled rfl
    sourceOutput scaledOutput sourceGeometric scaledGeometric rfl rfl rfl rfl

/-- The actual target interval source has its derived original non-unit source reading. -/
private def sourceMeaning : Equivalence.NamedEquivalent targetOutput.name
    (Arithmetic.Mul.scaleName intervalFactor sourceOutput).name := intervalComparison.trans scaledMeaning.symm

/-- The signed interval comparison retains both original source heads and the same scalar factor. -/
example : Equivalence.NamedEquivalent targetOutput.name
    (Arithmetic.Mul.scaleName intervalFactor sourceOutput).name := sourceMeaning

/-- The supplied original source interval still adopts its original derivative cache. -/
example : sourcePrepared.differential = (twentySource.preparations.get 0).differential := rfl

/-- The supplied original image interval still adopts its independent original image derivative cache. -/
example : weightedPrepared.differential = (imagePrepared.get 0).differential := rfl

end Stationary

namespace InteriorPrefixes

/-- The same positive retained parameter map reads an independently constructed actual prefix pair. -/
private def sourcePhase : Direction 20 := Direction.ofPair ⟨1, 1⟩ (by decide)

/-- Retain the actual source prefix preparation, expression and admitted program once. -/
private def sourcePrefix := Prefix.ofDirection twentySource sourcePhase

/-- Retain the independent actual transported prefix on the same original target Source bank. -/
private def targetPrefix := Prefix.ofDirection fiveSource
  (Direction.transport change sourcePhase)

/-- Borrow the same original weighted quarter matrix at the source prefix's actual selected occurrence. -/
private def matrix := matrices sourcePrefix.quadrant

/-- Borrow the corresponding original positive whole-side denominator floor. -/
private def minimum := floors sourcePrefix.quadrant

/-- Retain the actual original image preparation at that same source occurrence. -/
private def wholeImage := imagePrepared.get sourcePrefix.quadrant

/-- Restrict that same image preparation once at the actual source prefix endpoint. -/
private def imageInterval := wholeImage.restrict 0 sourcePrefix.time

/-- Retain the actual original restricted parameter matrix once. -/
private def restricted := Parameter.restrict matrix 0 sourcePrefix.time

/-- Cache the true restricted parameter tangent bound on the same inherited floor. -/
private def tangent := restricted.determinant ^ 2 / minimum ^ 4

/-- Cache the true restricted parameter remainder bound on that same inherited floor. -/
private def remainder := (restricted.determinant * restricted.c) ^ 2 / minimum ^ 6

/-- Retain the actual source prefix's scalar-program image once. -/
private def scaled := sourcePrefix.program.scale intervalFactor

/-- Retain the actual original source prefix head once. -/
private def sourceOutput := sourcePrefix.program.output

/-- Retain the independent actual target prefix head once. -/
private def targetOutput := targetPrefix.program.output

/-- Retain the same scaled original prefix's output head once. -/
private def scaledOutput := scaled.output

/-- Retain the same source prefix's genuine geometric sample cache once. -/
private def sourceGeometric := sourcePrefix.program.geometric

/-- Retain the same scaled prefix's genuine geometric sample cache once. -/
private def scaledGeometric := scaled.geometric

/-- The actual prefix programs have the derived positive-factor source relation from genuine retained geometry. -/
private def sourceMeaning : Equivalence.NamedEquivalent targetOutput.name
    (Arithmetic.Mul.scaleName intervalFactor sourceOutput).name :=
  Prefix.transport_output change sourcePrefix targetPrefix wholeImage imageInterval matrix minimum
    restricted tangent remainder intervalFactor scaled sourceOutput targetOutput scaledOutput
    sourceGeometric scaledGeometric (by decide) (curves_original sourcePrefix.quadrant)
    (vectorOfFn_apply _ _) (vectorOfFn_apply _ _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The same original prefixes derive their actual selected-side equality, including the original included cut. -/
example : targetPrefix.quadrant = sourcePrefix.quadrant :=
  Prefix.transport_quadrant change (by decide) sourcePrefix targetPrefix

/-- The actual independently selected target endpoint is its original weighted rational image. -/
example : targetPrefix.time = Parameter.value (Diamond.parameterWeights change sourcePrefix.quadrant)
    sourcePrefix.time := Prefix.transport_time change (by decide) sourcePrefix targetPrefix

/-- Both independent actual original output heads retain the genuine non-unit source meaning. -/
example : Equivalence.NamedEquivalent targetOutput.name
    (Arithmetic.Mul.scaleName intervalFactor sourceOutput).name := sourceMeaning

/-- Retain the exhaustive actual preceding-quarter word and final supplied prefix occurrence once. -/
private def rawWord := Endpoint.occurrences sourcePrefix.quadrant

/-- Materialize the original source head fold once, without constructing a second source or observer bank. -/
private def sourceRaw := Sum.sumList (rawWord.map (Endpoint.observation sourceHeads sourceOutput))

/-- Materialize the independently retained target head fold once in the same derived occurrence order. -/
private def targetRaw := Sum.sumList (rawWord.map (Endpoint.observation targetHeads targetOutput))

/-- The same actual source head fold retains its literal original Endpoint projection provenance. -/
private theorem sourceRaw_original : sourceRaw =
    (Endpoint.folds twentySource sourcePrefix.quadrant sourcePrefix.program sourceHeads sourceOutput).1 :=
  (Endpoint.folds_observations twentySource sourcePrefix.quadrant sourcePrefix.program sourceHeads sourceOutput).symm

/-- Actual transported prefix geometry derives the target fold's same original Endpoint projection provenance. -/
private theorem targetRaw_original : targetRaw =
    (Endpoint.folds fiveSource targetPrefix.quadrant targetPrefix.program targetHeads targetOutput).1 := by
  have same := Prefix.transport_quadrant change (by decide) sourcePrefix targetPrefix
  exact (congrArg (fun side => Sum.sumList ((Endpoint.occurrences side).map
    (Endpoint.observation targetHeads targetOutput))) same).symm.trans
      (Endpoint.folds_observations fiveSource targetPrefix.quadrant targetPrefix.program targetHeads targetOutput).symm

/-- The actual preceding-quarter and prefix sources derive the positive-factor relation of both supplied whole folds. -/
private def rawMeaning : Equivalence.NamedEquivalent targetRaw.name (CoherentNamed.mul coefficient sourceRaw).name :=
  Prefix.transport_raw_output change (by decide) sourcePrefix targetPrefix coefficient sourceHeads targetHeads
    sourceOutput targetOutput quarterMeanings sourceMeaning rawWord rfl sourceRaw targetRaw
    sourceRaw_original targetRaw_original

/-- Both actual original whole head folds retain their genuinely derived non-unit source meaning. -/
example : Equivalence.NamedEquivalent targetRaw.name (CoherentNamed.mul coefficient sourceRaw).name := rawMeaning

end InteriorPrefixes

namespace CutPrefixes

/-- The same positive retained parameter map reads an independently constructed actual prefix pair. -/
private def sourcePhase : Direction 20 := Direction.one

/-- Retain the actual source prefix preparation, expression and admitted program once. -/
private def sourcePrefix := Prefix.ofDirection twentySource sourcePhase

/-- Retain the independent actual transported prefix on the same original target Source bank. -/
private def targetPrefix := Prefix.ofDirection fiveSource
  (Direction.transport change sourcePhase)

/-- Borrow the same original weighted quarter matrix at the source prefix's actual selected occurrence. -/
private def matrix := matrices sourcePrefix.quadrant

/-- Borrow the corresponding original positive whole-side denominator floor. -/
private def minimum := floors sourcePrefix.quadrant

/-- Retain the actual original image preparation at that same source occurrence. -/
private def wholeImage := imagePrepared.get sourcePrefix.quadrant

/-- Restrict that same image preparation once at the actual source prefix endpoint. -/
private def imageInterval := wholeImage.restrict 0 sourcePrefix.time

/-- Retain the actual original restricted parameter matrix once. -/
private def restricted := Parameter.restrict matrix 0 sourcePrefix.time

/-- Cache the true restricted parameter tangent bound on the same inherited floor. -/
private def tangent := restricted.determinant ^ 2 / minimum ^ 4

/-- Cache the true restricted parameter remainder bound on that same inherited floor. -/
private def remainder := (restricted.determinant * restricted.c) ^ 2 / minimum ^ 6

/-- Retain the actual source prefix's scalar-program image once. -/
private def scaled := sourcePrefix.program.scale intervalFactor

/-- Retain the actual original source prefix head once. -/
private def sourceOutput := sourcePrefix.program.output

/-- Retain the independent actual target prefix head once. -/
private def targetOutput := targetPrefix.program.output

/-- Retain the same scaled original prefix's output head once. -/
private def scaledOutput := scaled.output

/-- Retain the same source prefix's genuine geometric sample cache once. -/
private def sourceGeometric := sourcePrefix.program.geometric

/-- Retain the same scaled prefix's genuine geometric sample cache once. -/
private def scaledGeometric := scaled.geometric

/-- The actual prefix programs have the derived positive-factor source relation from genuine retained geometry. -/
private def sourceMeaning : Equivalence.NamedEquivalent targetOutput.name
    (Arithmetic.Mul.scaleName intervalFactor sourceOutput).name :=
  Prefix.transport_output change sourcePrefix targetPrefix wholeImage imageInterval matrix minimum
    restricted tangent remainder intervalFactor scaled sourceOutput targetOutput scaledOutput
    sourceGeometric scaledGeometric (by decide) (curves_original sourcePrefix.quadrant)
    (vectorOfFn_apply _ _) (vectorOfFn_apply _ _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The same original prefixes derive their actual selected-side equality, including the original included cut. -/
example : targetPrefix.quadrant = sourcePrefix.quadrant :=
  Prefix.transport_quadrant change (by decide) sourcePrefix targetPrefix

/-- The actual independently selected target endpoint is its original weighted rational image. -/
example : targetPrefix.time = Parameter.value (Diamond.parameterWeights change sourcePrefix.quadrant)
    sourcePrefix.time := Prefix.transport_time change (by decide) sourcePrefix targetPrefix

/-- Both independent actual original output heads retain the genuine non-unit source meaning. -/
example : Equivalence.NamedEquivalent targetOutput.name
    (Arithmetic.Mul.scaleName intervalFactor sourceOutput).name := sourceMeaning

/-- Retain the exhaustive actual preceding-quarter word and final supplied prefix occurrence once. -/
private def rawWord := Endpoint.occurrences sourcePrefix.quadrant

/-- Materialize the original source head fold once, without constructing a second source or observer bank. -/
private def sourceRaw := Sum.sumList (rawWord.map (Endpoint.observation sourceHeads sourceOutput))

/-- Materialize the independently retained target head fold once in the same derived occurrence order. -/
private def targetRaw := Sum.sumList (rawWord.map (Endpoint.observation targetHeads targetOutput))

/-- The same actual source head fold retains its literal original Endpoint projection provenance. -/
private theorem sourceRaw_original : sourceRaw =
    (Endpoint.folds twentySource sourcePrefix.quadrant sourcePrefix.program sourceHeads sourceOutput).1 :=
  (Endpoint.folds_observations twentySource sourcePrefix.quadrant sourcePrefix.program sourceHeads sourceOutput).symm

/-- Actual transported prefix geometry derives the target fold's same original Endpoint projection provenance. -/
private theorem targetRaw_original : targetRaw =
    (Endpoint.folds fiveSource targetPrefix.quadrant targetPrefix.program targetHeads targetOutput).1 := by
  have same := Prefix.transport_quadrant change (by decide) sourcePrefix targetPrefix
  exact (congrArg (fun side => Sum.sumList ((Endpoint.occurrences side).map
    (Endpoint.observation targetHeads targetOutput))) same).symm.trans
      (Endpoint.folds_observations fiveSource targetPrefix.quadrant targetPrefix.program targetHeads targetOutput).symm

/-- The actual preceding-quarter and prefix sources derive the positive-factor relation of both supplied whole folds. -/
private def rawMeaning : Equivalence.NamedEquivalent targetRaw.name (CoherentNamed.mul coefficient sourceRaw).name :=
  Prefix.transport_raw_output change (by decide) sourcePrefix targetPrefix coefficient sourceHeads targetHeads
    sourceOutput targetOutput quarterMeanings sourceMeaning rawWord rfl sourceRaw targetRaw
    sourceRaw_original targetRaw_original

/-- Both actual original whole head folds retain their genuinely derived non-unit source meaning. -/
example : Equivalence.NamedEquivalent targetRaw.name (CoherentNamed.mul coefficient sourceRaw).name := rawMeaning

end CutPrefixes

namespace LowerPrefixes

/-- The same positive retained parameter map reads an independently constructed actual prefix pair. -/
private def sourcePhase : Direction 20 := Direction.ofPair ⟨1, -1⟩ (by decide)

/-- Retain the actual source prefix preparation, expression and admitted program once. -/
private def sourcePrefix := Prefix.ofDirection twentySource sourcePhase

/-- Retain the independent actual transported prefix on the same original target Source bank. -/
private def targetPrefix := Prefix.ofDirection fiveSource
  (Direction.transport change sourcePhase)

/-- Borrow the same original weighted quarter matrix at the source prefix's actual selected occurrence. -/
private def matrix := matrices sourcePrefix.quadrant

/-- Borrow the corresponding original positive whole-side denominator floor. -/
private def minimum := floors sourcePrefix.quadrant

/-- Retain the actual original image preparation at that same source occurrence. -/
private def wholeImage := imagePrepared.get sourcePrefix.quadrant

/-- Restrict that same image preparation once at the actual source prefix endpoint. -/
private def imageInterval := wholeImage.restrict 0 sourcePrefix.time

/-- Retain the actual original restricted parameter matrix once. -/
private def restricted := Parameter.restrict matrix 0 sourcePrefix.time

/-- Cache the true restricted parameter tangent bound on the same inherited floor. -/
private def tangent := restricted.determinant ^ 2 / minimum ^ 4

/-- Cache the true restricted parameter remainder bound on that same inherited floor. -/
private def remainder := (restricted.determinant * restricted.c) ^ 2 / minimum ^ 6

/-- Retain the actual source prefix's scalar-program image once. -/
private def scaled := sourcePrefix.program.scale intervalFactor

/-- Retain the actual original source prefix head once. -/
private def sourceOutput := sourcePrefix.program.output

/-- Retain the independent actual target prefix head once. -/
private def targetOutput := targetPrefix.program.output

/-- Retain the same scaled original prefix's output head once. -/
private def scaledOutput := scaled.output

/-- Retain the same source prefix's genuine geometric sample cache once. -/
private def sourceGeometric := sourcePrefix.program.geometric

/-- Retain the same scaled prefix's genuine geometric sample cache once. -/
private def scaledGeometric := scaled.geometric

/-- The actual prefix programs have the derived positive-factor source relation from genuine retained geometry. -/
private def sourceMeaning : Equivalence.NamedEquivalent targetOutput.name
    (Arithmetic.Mul.scaleName intervalFactor sourceOutput).name :=
  Prefix.transport_output change sourcePrefix targetPrefix wholeImage imageInterval matrix minimum
    restricted tangent remainder intervalFactor scaled sourceOutput targetOutput scaledOutput
    sourceGeometric scaledGeometric (by decide) (curves_original sourcePrefix.quadrant)
    (vectorOfFn_apply _ _) (vectorOfFn_apply _ _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The same original prefixes derive their actual selected-side equality, including the original included cut. -/
example : targetPrefix.quadrant = sourcePrefix.quadrant :=
  Prefix.transport_quadrant change (by decide) sourcePrefix targetPrefix

/-- The actual independently selected target endpoint is its original weighted rational image. -/
example : targetPrefix.time = Parameter.value (Diamond.parameterWeights change sourcePrefix.quadrant)
    sourcePrefix.time := Prefix.transport_time change (by decide) sourcePrefix targetPrefix

/-- Both independent actual original output heads retain the genuine non-unit source meaning. -/
example : Equivalence.NamedEquivalent targetOutput.name
    (Arithmetic.Mul.scaleName intervalFactor sourceOutput).name := sourceMeaning

/-- The actual lower-right original source phase selects the third bounded quadrant. -/
private theorem quadrant_original : sourcePrefix.quadrant = 3 :=
  sourcePrefix.quadrant_eq.trans (by decide)

/-- Retain the exhaustive actual preceding-quarter word and final supplied prefix occurrence once. -/
private def rawWord := Endpoint.occurrences sourcePrefix.quadrant

/-- Materialize the original source head fold once, without constructing a second source or observer bank. -/
private def sourceRaw := Sum.sumList (rawWord.map (Endpoint.observation sourceHeads sourceOutput))

/-- Materialize the independently retained target head fold once in the same derived occurrence order. -/
private def targetRaw := Sum.sumList (rawWord.map (Endpoint.observation targetHeads targetOutput))

/-- The same actual source head fold retains its literal original Endpoint projection provenance. -/
private theorem sourceRaw_original : sourceRaw =
    (Endpoint.folds twentySource sourcePrefix.quadrant sourcePrefix.program sourceHeads sourceOutput).1 :=
  (Endpoint.folds_observations twentySource sourcePrefix.quadrant sourcePrefix.program sourceHeads sourceOutput).symm

/-- Actual transported prefix geometry derives the target fold's same original Endpoint projection provenance. -/
private theorem targetRaw_original : targetRaw =
    (Endpoint.folds fiveSource targetPrefix.quadrant targetPrefix.program targetHeads targetOutput).1 := by
  have same := Prefix.transport_quadrant change (by decide) sourcePrefix targetPrefix
  exact (congrArg (fun side => Sum.sumList ((Endpoint.occurrences side).map
    (Endpoint.observation targetHeads targetOutput))) same).symm.trans
      (Endpoint.folds_observations fiveSource targetPrefix.quadrant targetPrefix.program targetHeads targetOutput).symm

/-- The actual preceding-quarter and prefix sources derive the positive-factor relation of both supplied whole folds. -/
private def rawMeaning : Equivalence.NamedEquivalent targetRaw.name (CoherentNamed.mul coefficient sourceRaw).name :=
  Prefix.transport_raw_output change (by decide) sourcePrefix targetPrefix coefficient sourceHeads targetHeads
    sourceOutput targetOutput quarterMeanings sourceMeaning rawWord rfl sourceRaw targetRaw
    sourceRaw_original targetRaw_original

/-- Both actual original whole head folds retain their genuinely derived non-unit source meaning. -/
example : Equivalence.NamedEquivalent targetRaw.name (CoherentNamed.mul coefficient sourceRaw).name := rawMeaning

/-- This actual source bank exhausts three original full-quarter occurrences before its retained prefix. -/
example : rawWord = [some 0, some 1, some 2, none] := by
  change Endpoint.occurrences sourcePrefix.quadrant = _
  rewrite [quadrant_original]
  rfl

end LowerPrefixes

namespace SignedPrefixes

open Purelib.Geometry.Rational.Plane.Turn (Lifted)

/-- Retain the same actual lower-right phase with its original negative signed winding. -/
private def sourceTurn : Lifted 20 := ⟨by decide, LowerPrefixes.sourcePhase, -2⟩

/-- Transport that same actual direction and keep its original integer before any source normalization. -/
private def targetTurn : Lifted 5 :=
  ⟨fiveSource.positive, Direction.transport change LowerPrefixes.sourcePhase, sourceTurn.winding⟩

/-- The retained target turn has the original positive transport's complete fields and signed winding. -/
private theorem targetTurn_original :
    targetTurn = Lifted.transport change (by decide) fiveSource.positive sourceTurn := rfl

/-- Retain the same original canonical source period heads and geometric fold as one actual pair. -/
private def sourcePeriodPair := (Normalized.sourceOutput, Normalized.sourceGeometric)

/-- Materialize the missing original target-period geometric view once beside its already retained output fold. -/
private def targetPeriodPair := (comparison.last, RefinementProgram.geometricSum fiveSource.word)

/-- Materialize only the missing actual geometric fold of the retained source quarter/prefix program word. -/
private def sourceRawGeometric := RefinementProgram.geometricSum
  (LowerPrefixes.rawWord.map (Endpoint.program twentySource LowerPrefixes.sourcePrefix.program))

/-- Materialize only the missing actual geometric fold of the retained target quarter/prefix program word. -/
private def targetRawGeometric := RefinementProgram.geometricSum
  (LowerPrefixes.rawWord.map (Endpoint.program fiveSource LowerPrefixes.targetPrefix.program))

/-- Retain the same previously completed original named source fold beside its one actual geometric view. -/
private def sourceRawPair := (LowerPrefixes.sourceRaw, sourceRawGeometric)

/-- Retain the independent previously completed target named fold beside its own actual geometric view. -/
private def targetRawPair := (LowerPrefixes.targetRaw, targetRawGeometric)

/-- The complete source raw pair retains its exact original head/fold constructor provenance. -/
private theorem sourceRaw_original : sourceRawPair = Endpoint.folds twentySource
    LowerPrefixes.sourcePrefix.quadrant LowerPrefixes.sourcePrefix.program sourceHeads LowerPrefixes.sourceOutput := by
  apply Prod.ext
  · exact LowerPrefixes.sourceRaw_original
  · exact (Endpoint.folds_geometric twentySource LowerPrefixes.sourcePrefix.quadrant
      LowerPrefixes.sourcePrefix.program sourceHeads LowerPrefixes.sourceOutput).symm

/-- Actual positive diagonal geometry derives the complete target pair's exact original fold provenance. -/
private theorem targetRaw_original : targetRawPair = Endpoint.folds fiveSource
    LowerPrefixes.targetPrefix.quadrant LowerPrefixes.targetPrefix.program targetHeads LowerPrefixes.targetOutput := by
  apply Prod.ext
  · exact LowerPrefixes.targetRaw_original
  · have same := Prefix.transport_quadrant change (by decide) LowerPrefixes.sourcePrefix LowerPrefixes.targetPrefix
    exact (congrArg (fun side => RefinementProgram.geometricSum ((Endpoint.occurrences side).map
      (Endpoint.program fiveSource LowerPrefixes.targetPrefix.program))) same).symm.trans
        (Endpoint.folds_geometric fiveSource LowerPrefixes.targetPrefix.quadrant
          LowerPrefixes.targetPrefix.program targetHeads LowerPrefixes.targetOutput).symm

/-- The source observation retains its original signed turn, same exact raw/period pairs and supplied
paid denominator. -/
private def SourceObserved (denominator : Division.Prepared Normalized.sourceComparison.first) :=
  Diamond.Source.TurnObservation twentySource sourceTurn Normalized.sourceComparison sourceHeads
    sourcePeriodPair denominator

/-- The target observation retains the transported signed turn, independent source caches and its supplied payment. -/
private def TargetObserved (denominator : Division.Prepared comparison.first) :=
  Diamond.Source.TurnObservation fiveSource targetTurn comparison targetHeads targetPeriodPair denominator

/-- Complete the missing actual source quotient once while adopting the original prefix, heads, folds
and paid denominator. -/
private def sourceObservation (denominator : Division.Prepared Normalized.sourceComparison.first) :
    SourceObserved denominator :=
  let quotient := Division.Prepared.Quotient.quotient sourceRawPair.1 denominator
  let reading := CoherentNamed.add quotient.output (CoherentNamed.Coherence.exact (sourceTurn.winding : Canonical))
  Diamond.Source.TurnObservation.ofCaches LowerPrefixes.sourcePrefix LowerPrefixes.sourceOutput
    sourceRawPair sourceRawPair quotient reading (vectorOfFn_apply _) rfl sourceRaw_original
    (Endpoint.ofFolds_prefix twentySource sourceTurn.direction LowerPrefixes.sourcePrefix
      sourceRawPair sourcePeriodPair).symm rfl rfl rfl rfl

/-- Complete the independent target quotient once with the original target caches and its same supplied
paid denominator. -/
private def targetObservation (denominator : Division.Prepared comparison.first) : TargetObserved denominator :=
  let quotient := Division.Prepared.Quotient.quotient targetRawPair.1 denominator
  let reading := CoherentNamed.add quotient.output (CoherentNamed.Coherence.exact (targetTurn.winding : Canonical))
  Diamond.Source.TurnObservation.ofCaches LowerPrefixes.targetPrefix LowerPrefixes.targetOutput
    targetRawPair targetRawPair quotient reading (vectorOfFn_apply _) rfl targetRaw_original
    (Endpoint.ofFolds_prefix fiveSource targetTurn.direction LowerPrefixes.targetPrefix
      targetRawPair targetPeriodPair).symm rfl rfl rfl rfl

/-- Preserve both completed original signed observations and the derived operational comparison of their
actual readings. -/
private def Observed (firstDenominator : Division.Prepared Normalized.sourceComparison.first)
    (lastDenominator : Division.Prepared comparison.first) :=
  (first : SourceObserved firstDenominator) × (last : TargetObserved lastDenominator) ×
  Equivalence.NamedEquivalent first.reading.name last.reading.name

/-- Actual image geometry and admissions derive normalized reading transport on both same completed paid quotients. -/
private def observed (firstDenominator : Division.Prepared Normalized.sourceComparison.first)
    (lastDenominator : Division.Prepared comparison.first) : Observed firstDenominator lastDenominator :=
  let first := sourceObservation firstDenominator
  let last := targetObservation lastDenominator
  let relation := Diamond.Source.TurnObservation.parameter_equivalent change (by decide) sourceTurn first last
    imageCurves curves_original imagePrepared matrices (vectorOfFn_apply _) floors tangents remainders
    (vectorOfFn_apply _) (vectorOfFn_apply _) (vectorOfFn_apply _) intervalFactor rfl coefficient rfl
    imagePrograms (vectorOfFn_apply _) scaledHeads (vectorOfFn_apply _)
    sourceViews scaledViews (vectorOfFn_apply _) (vectorOfFn_apply _)
    LowerPrefixes.imageInterval LowerPrefixes.restricted rfl LowerPrefixes.tangent LowerPrefixes.remainder rfl rfl
    LowerPrefixes.scaled rfl LowerPrefixes.scaledOutput rfl
    LowerPrefixes.sourceGeometric LowerPrefixes.scaledGeometric rfl rfl [0, 1, 2, 3] rfl LowerPrefixes.rawWord rfl
  ⟨first, last, relation⟩

/-- Adopt both already paid original denominators and retain their original two-request histories beside
the new reading comparison. -/
private def requested (first last : CertifiedProgram.Request) :=
  let paid := Normalized.pairedRequests first last
  let actual := observed paid.1.prepared paid.2.1.prepared
  (paid, actual)

/-- The actual non-unit positive factor preserves both completed signed normalized readings without
selecting their integer. -/
example (first last : CertifiedProgram.Request) :
    Equivalence.NamedEquivalent (requested first last).2.1.reading.name (requested first last).2.2.1.reading.name :=
  (requested first last).2.2.2

/-- The same two actual quotients retain both original independently paid denominator values. -/
example (first last : CertifiedProgram.Request) :
    (requested first last).2.1.quotient.prepared = (requested first last).1.1.prepared ∧
      (requested first last).2.2.1.quotient.prepared = (requested first last).1.2.1.prepared :=
  ⟨(requested first last).2.1.preparation_eq, (requested first last).2.2.1.preparation_eq⟩

end SignedPrefixes

namespace ChartProducts

open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Approximation.Gaussian
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.RationalFunctions.Curve.Canonical.Line (segment_edge_real segment_edge_imaginary)

/-- Retain the same observed period of the determinant-twenty metric. -/
private def sourcePeriod := SignedPrefixes.sourcePeriodPair

/-- Retain the independently observed period of the determinant-five metric. -/
private def targetPeriod := SignedPrefixes.targetPeriodPair

/-- Adopt one original prefix and its two complete canonical endpoint folds. -/
private def anchor {parameter : Rational} {bank : Diamond.Source parameter} {phase : Direction parameter}
    (arc : Prefix bank phase) (period : CoherentNamed × Geometric.GeometricApproximation)
    (heads : VectorData CoherentNamed 4) (original : ∀ side, heads side = (bank.programs side).output) :
    Endpoint.Observation bank period phase :=
  let head := arc.program.output
  let raw := Endpoint.folds bank arc.quadrant arc.program heads head
  ⟨arc, head, rfl, raw, Endpoint.folds_output bank arc.quadrant arc.program heads head original rfl,
    Endpoint.folds_geometric bank arc.quadrant arc.program heads head,
    raw, (Endpoint.ofFolds_prefix bank phase arc raw period).symm⟩

/-- Apply the real positive diagonal comparison to both actual endpoint observations in their own periods. -/
private def anchorScale {phase : Direction 20} (first : Prefix twentySource phase)
    (last : Prefix fiveSource (Direction.transport change phase))
    (scaled : Equivalence.NamedEquivalent last.program.output.name
      (CoherentNamed.mul coefficient first.program.output).name) :
    Equivalence.NamedEquivalent (anchor last targetPeriod targetHeads (vectorOfFn_apply _)).fold.1.name
      (CoherentNamed.mul coefficient (anchor first sourcePeriod sourceHeads (vectorOfFn_apply _)).fold.1).name :=
  Endpoint.Observation.parameter_scale change (by decide)
    (anchor first sourcePeriod sourceHeads (vectorOfFn_apply _))
    (anchor last targetPeriod targetHeads (vectorOfFn_apply _))
    coefficient sourceHeads targetHeads (vectorOfFn_apply _) (vectorOfFn_apply _) quarterMeanings scaled
    (Endpoint.occurrences first.quadrant) rfl

/-- Scan the four original metric reference sides before paying their actual products. -/
private def paidQuarters {parameter : Rational} (bank : Diamond.Source parameter) :
    DependentVector (fun entry : Quadrant => Comparison (bank.preparations.get entry).edge parameter) :=
  .ofFn fun entry =>
    let prepared := bank.preparations.get entry
    let first : Canonical := ⟨(Quadrant.axis entry).x, (Quadrant.axis entry).y⟩
    let last : Canonical := ⟨(Quadrant.axis (Quadrant.next entry)).x, (Quadrant.axis (Quadrant.next entry)).y⟩
    let affine := prepared.cast (bank.curves_eq entry)
    have edge : affine.edge = prepared.edge := prepared.cast_edge _
    Comparison.ofAffine prepared.edge bank.positive first last
      (fun time => (congrArg (fun edge => edge.realPart.eval time) edge.symm).trans
        (segment_edge_real first last affine time))
      (fun time => (congrArg (fun edge => edge.imagPart.eval time) edge.symm).trans
        (segment_edge_imaginary first last affine time))
      prepared.edge_start prepared.edge_stop ((Quadrant.axis_determinant entry).trans_ne (by decide))

/-- The original lower-right phase starts with winding minus two. -/
private def sourcePhase := SignedPrefixes.sourceTurn

/-- The same original source motion ray is on the upper-right side of the positive cut. -/
private def sourceNative : Lifted 20 := ⟨twentySource.positive, InteriorPrefixes.sourcePhase, 0⟩

/-- The genuine source product touches the included positive cut. -/
private theorem sourceProduct :
    (Lifted.compose sourcePhase sourceNative).direction = CutPrefixes.sourcePhase := by
  rewrite [Lifted.compose_direction]
  exact of_decide_eq_true rfl

/-- The original carry at the cut is one, so the unwrapped endpoint payment has count minus one. -/
private theorem sourceCount : Endpoint.Chart.productCount sourcePhase sourceNative = -1 := by
  have product := sourceProduct.symm.trans (Lifted.compose_direction sourcePhase sourceNative)
  have carry := Direction.carry_of_product sourcePhase.positive sourcePhase.direction
    sourceNative.direction CutPrefixes.sourcePhase product
  have crossing := Direction.branchCarry_of_before sourcePhase.direction CutPrefixes.sourcePhase
    (of_decide_eq_true rfl)
  change sourcePhase.winding + Direction.carry sourcePhase.positive sourcePhase.direction sourceNative.direction = -1
  rewrite [carry, crossing]
  rfl

/-- The independent target phase uses the same exact signed lift after the non-unit coordinate change. -/
private def targetPhase := Lifted.transport change (by decide) fiveSource.positive sourcePhase

/-- The independent target native ray keeps its actual original winding. -/
private def targetNative := Lifted.transport change (by decide) fiveSource.positive sourceNative

/-- The target carried product has its own same included-cut phase. -/
private theorem targetProduct :
    (Lifted.compose targetPhase targetNative).direction = Direction.transport change CutPrefixes.sourcePhase := by
  have product := congrArg Lifted.direction
    (Lifted.transport_compose change (by decide) fiveSource.positive sourcePhase sourceNative)
  exact product.symm.trans (congrArg (Direction.transport change) sourceProduct)

/-- Positive parameter transport preserves this same nonzero carried integer. -/
private theorem targetCount : Endpoint.Chart.productCount targetPhase targetNative = -1 := by
  change sourcePhase.winding + Direction.carry fiveSource.positive (Direction.transport change sourcePhase.direction)
    (Direction.transport change sourceNative.direction) = -1
  rewrite [Direction.carry_transport change (by decide) sourcePhase.positive fiveSource.positive]
  exact sourceCount

/-- Pay the exact lifted product from separately supplied original endpoint observations and metric period. -/
private def pay {parameter : Rational} (bank : Diamond.Source parameter) (phase native : Lifted parameter)
    (period : CoherentNamed × Geometric.GeometricApproximation)
    (phaseAnchor : Endpoint.Observation bank period phase.direction)
    (first : Endpoint.Observation bank period native.direction)
    (last : Endpoint.Observation bank period (Lifted.compose phase native).direction)
    (heads : VectorData CoherentNamed 4) (headOriginal : ∀ side, heads side = (bank.programs side).output)
    (periodOutput : period.1 = RefinementProgram.outputSum bank.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum bank.word) :
    Endpoint.Reading (Endpoint.Chart.phaseHead phaseAnchor.fold.1 period.1 phase) first.fold.1 last.fold.1 period.1
      (Endpoint.Chart.productCount phase native) :=
  let form := Gram.ofMatrix ⟨1, 0, 0, parameter⟩ rfl
  let projected := Endpoint.Product.prepareCompositionFromQuarters bank phase.direction native.direction
    (Lifted.compose phase native).direction period phaseAnchor first last form rfl
    ((Lifted.compose_direction phase native).trans (Direction.multiply_comm _ _ _))
    (paidQuarters bank) heads headOriginal bank.periodProgram rfl periodOutput periodGeometric
  Endpoint.Chart.product_reading phase native (Lifted.compose phase native) rfl
    phaseAnchor.fold.1 first.fold.1 last.fold.1 period.1 projected
    (Endpoint.Chart.phaseHead phaseAnchor.fold.1 period.1 phase) rfl

/-- Compare the two genuinely paid original metric products, preserving their nonzero signed carry. -/
example :
    let oldPhase := anchor LowerPrefixes.sourcePrefix sourcePeriod sourceHeads (vectorOfFn_apply _)
    let newPhase := anchor LowerPrefixes.targetPrefix targetPeriod targetHeads (vectorOfFn_apply _)
    Equivalence.NamedEquivalent
      (CoherentNamed.mul coefficient (Endpoint.Chart.phaseHead oldPhase.fold.1 sourcePeriod.1 sourcePhase)).name
      (Endpoint.Chart.phaseHead newPhase.fold.1 targetPeriod.1 targetPhase).name := by
  intro oldPhase newPhase
  let oldFirst := anchor InteriorPrefixes.sourcePrefix sourcePeriod sourceHeads (vectorOfFn_apply _)
  let newFirst := anchor InteriorPrefixes.targetPrefix targetPeriod targetHeads (vectorOfFn_apply _)
  let oldCut := anchor CutPrefixes.sourcePrefix sourcePeriod sourceHeads (vectorOfFn_apply _)
  let newCut := anchor CutPrefixes.targetPrefix targetPeriod targetHeads (vectorOfFn_apply _)
  let oldLast := oldCut.cast sourceProduct.symm
  let newLast := newCut.cast targetProduct.symm
  let oldPaid := pay twentySource sourcePhase sourceNative sourcePeriod oldPhase oldFirst oldLast sourceHeads
    (vectorOfFn_apply _) rfl rfl
  let newPaid := pay fiveSource targetPhase targetNative targetPeriod newPhase newFirst newLast targetHeads
    (vectorOfFn_apply _) comparison.target_eq rfl
  have lastScale : Equivalence.NamedEquivalent newLast.fold.1.name
      (CoherentNamed.mul coefficient oldLast.fold.1).name := by
    dsimp only [oldLast, newLast]
    rewrite [Endpoint.Observation.cast_fold, Endpoint.Observation.cast_fold]
    exact anchorScale CutPrefixes.sourcePrefix CutPrefixes.targetPrefix CutPrefixes.sourceMeaning
  let outgoing := Endpoint.Chart.phaseHead oldPhase.fold.1 sourcePeriod.1 sourcePhase
  let scaled := CoherentNamed.mul coefficient outgoing
  let moved := Endpoint.Reading.scale outgoing oldFirst.fold.1 oldLast.fold.1 sourcePeriod.1
    scaled newFirst.fold.1 newLast.fold.1 targetPeriod.1 coefficient
    (Endpoint.Chart.productCount sourcePhase sourceNative) oldPaid (Equivalence.NamedEquivalent.refl _)
    (anchorScale InteriorPrefixes.sourcePrefix InteriorPrefixes.targetPrefix InteriorPrefixes.sourceMeaning)
    lastScale periodMeaning
  have same : Endpoint.Chart.productCount sourcePhase sourceNative =
      Endpoint.Chart.productCount targetPhase targetNative := sourceCount.trans targetCount.symm
  exact (Eq.ndrec (motive := fun count =>
    Endpoint.Reading scaled newFirst.fold.1 newLast.fold.1 targetPeriod.1 count) moved same).trans newPaid.symm

end ChartProducts

namespace IsometricSectors

open Purelib.Geometry.Rational.Plane.Turn (Lifted)

open Purelib.Geometry.Triangles
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)

/-- Retain the actual source Gram form used by the original parameter-twenty corner. -/
private def sourceForm : Gram Rational := Gram.ofCoefficients 1 0 20

/-- Retain the actual target Gram form used by the original parameter-five corner. -/
private def targetForm : Gram Rational := Gram.ofCoefficients 1 0 5

/-- Both retained source principal minors are strictly positive. -/
private theorem sourcePositive : sourceForm.Positive := ⟨by decide, by decide⟩

/-- Both retained target principal minors are strictly positive. -/
private theorem targetPositive : targetForm.Positive := ⟨by decide, by decide⟩

/-- Retain the original source corner at its actual three physical vertices. -/
private def sourceCorner := Metric.Corner.ofVertices sourceForm (⟨0, 0⟩ : Point Rational)
  ⟨1, 0⟩ ⟨1, 1⟩ (by decide)

/-- Retain its actual image corner under the nonidentity vertical coordinate scaling. -/
private def targetCorner := Metric.Corner.ofVertices targetForm (⟨0, 0⟩ : Point Rational)
  ⟨1, 0⟩ ⟨1, 2⟩ (by decide)

/-- Retain the actual invertible coordinate matrix with determinant two. -/
private def map : Matrix2.Invertible Rational := ⟨⟨1, 0, 0, 2⟩, by decide⟩

/-- The original target pullback is exactly the same source Gram form. -/
private def gramChange : Gram.Isometry sourceForm targetForm map :=
  Gram.Isometry.ofPullback 2 (by decide) (by decide) (targetForm.pullback map.matrix) rfl (by decide)

/-- Both actual original corner rays satisfy the same retained oriented Gram isometry. -/
private def chart : Metric.Sector.Isometry (Metric.Sector.ofCorner sourceCorner)
    (Metric.Sector.ofCorner targetCorner) :=
  Metric.Sector.Isometry.ofRays map gramChange 1 1 (by decide) (by decide) (by decide) (by decide)

/-- Retain the same actual upper-right phase with its original zero signed winding. -/
private def sourceTurn : Lifted 20 := ⟨by decide, InteriorPrefixes.sourcePhase, 0⟩

/-- Transport that same actual direction and keep its original integer before any source normalization. -/
private def targetTurn : Lifted 5 :=
  ⟨fiveSource.positive, Direction.transport change InteriorPrefixes.sourcePhase, sourceTurn.winding⟩

/-- The retained target turn has the original positive transport's complete fields and signed winding. -/
private theorem targetTurn_original :
    targetTurn = Lifted.transport change (by decide) fiveSource.positive sourceTurn := rfl

/-- Retain the same original canonical source period heads and geometric fold as one actual pair. -/
private def sourcePeriodPair := SignedPrefixes.sourcePeriodPair

/-- Borrow the same already retained target-period pair without rebuilding its geometric view. -/
private def targetPeriodPair := SignedPrefixes.targetPeriodPair

/-- Materialize only the missing actual geometric fold of the retained source quarter/prefix program word. -/
private def sourceRawGeometric := RefinementProgram.geometricSum
  (InteriorPrefixes.rawWord.map (Endpoint.program twentySource InteriorPrefixes.sourcePrefix.program))

/-- Materialize only the missing actual geometric fold of the retained target quarter/prefix program word. -/
private def targetRawGeometric := RefinementProgram.geometricSum
  (InteriorPrefixes.rawWord.map (Endpoint.program fiveSource InteriorPrefixes.targetPrefix.program))

/-- Retain the same previously completed original named source fold beside its one actual geometric view. -/
private def sourceRawPair := (InteriorPrefixes.sourceRaw, sourceRawGeometric)

/-- Retain the independent previously completed target named fold beside its own actual geometric view. -/
private def targetRawPair := (InteriorPrefixes.targetRaw, targetRawGeometric)

/-- The complete source raw pair retains its exact original head/fold constructor provenance. -/
private theorem sourceRaw_original : sourceRawPair = Endpoint.folds twentySource
    InteriorPrefixes.sourcePrefix.quadrant InteriorPrefixes.sourcePrefix.program sourceHeads
    InteriorPrefixes.sourceOutput := by
  apply Prod.ext
  · exact InteriorPrefixes.sourceRaw_original
  · exact (Endpoint.folds_geometric twentySource InteriorPrefixes.sourcePrefix.quadrant
      InteriorPrefixes.sourcePrefix.program sourceHeads InteriorPrefixes.sourceOutput).symm

/-- Actual positive diagonal geometry derives the complete target pair's exact original fold provenance. -/
private theorem targetRaw_original : targetRawPair = Endpoint.folds fiveSource
    InteriorPrefixes.targetPrefix.quadrant InteriorPrefixes.targetPrefix.program targetHeads
    InteriorPrefixes.targetOutput := by
  apply Prod.ext
  · exact InteriorPrefixes.targetRaw_original
  · have same := Prefix.transport_quadrant change (by decide)
      InteriorPrefixes.sourcePrefix InteriorPrefixes.targetPrefix
    exact (congrArg (fun side => RefinementProgram.geometricSum ((Endpoint.occurrences side).map
      (Endpoint.program fiveSource InteriorPrefixes.targetPrefix.program))) same).symm.trans
        (Endpoint.folds_geometric fiveSource InteriorPrefixes.targetPrefix.quadrant
          InteriorPrefixes.targetPrefix.program targetHeads InteriorPrefixes.targetOutput).symm

/-- The source observation retains its original signed turn, same exact raw/period pairs and supplied
paid denominator. -/
private def SourceObserved (denominator : Division.Prepared Normalized.sourceComparison.first) :=
  TurnObservation twentySource sourceTurn Normalized.sourceComparison sourceHeads
    sourcePeriodPair denominator

/-- The target observation retains the transported signed turn, independent source caches and its supplied payment. -/
private def TargetObserved (denominator : Division.Prepared comparison.first) :=
  TurnObservation fiveSource targetTurn comparison targetHeads targetPeriodPair denominator

/-- Complete the missing actual source quotient once while adopting the original prefix, heads, folds
and paid denominator. -/
private def sourceObservation (denominator : Division.Prepared Normalized.sourceComparison.first) :
    SourceObserved denominator :=
  let quotient := Division.Prepared.Quotient.quotient sourceRawPair.1 denominator
  let reading := CoherentNamed.add quotient.output (CoherentNamed.Coherence.exact (sourceTurn.winding : Canonical))
  TurnObservation.ofCaches InteriorPrefixes.sourcePrefix InteriorPrefixes.sourceOutput
    sourceRawPair sourceRawPair quotient reading (vectorOfFn_apply _) rfl sourceRaw_original
    (Endpoint.ofFolds_prefix twentySource sourceTurn.direction InteriorPrefixes.sourcePrefix
      sourceRawPair sourcePeriodPair).symm rfl rfl rfl rfl

/-- Complete the independent target quotient once with the original target caches and its same supplied
paid denominator. -/
private def targetObservation (denominator : Division.Prepared comparison.first) : TargetObserved denominator :=
  let quotient := Division.Prepared.Quotient.quotient targetRawPair.1 denominator
  let reading := CoherentNamed.add quotient.output (CoherentNamed.Coherence.exact (targetTurn.winding : Canonical))
  TurnObservation.ofCaches InteriorPrefixes.targetPrefix InteriorPrefixes.targetOutput
    targetRawPair targetRawPair quotient reading (vectorOfFn_apply _) rfl targetRaw_original
    (Endpoint.ofFolds_prefix fiveSource targetTurn.direction InteriorPrefixes.targetPrefix
      targetRawPair targetPeriodPair).symm rfl rfl rfl rfl

/-- Preserve both completed original signed observations and the derived operational comparison of their
actual readings. -/
private def Observed (firstDenominator : Division.Prepared Normalized.sourceComparison.first)
    (lastDenominator : Division.Prepared comparison.first) :=
  (first : Metric.Sector.Observation sourcePositive (Metric.Sector.ofCorner sourceCorner)
    twentySource Normalized.sourceComparison sourceHeads sourcePeriodPair firstDenominator) ×
  (last : Metric.Sector.Observation targetPositive (Metric.Sector.ofCorner targetCorner)
    fiveSource comparison targetHeads targetPeriodPair lastDenominator) ×
  Equivalence.NamedEquivalent first.source.reading.name last.source.reading.name

/-- Actual image geometry and admissions derive normalized reading transport on both same completed paid quotients. -/
private def observed (firstDenominator : Division.Prepared Normalized.sourceComparison.first)
    (lastDenominator : Division.Prepared comparison.first) : Observed firstDenominator lastDenominator :=
  let first : Metric.Sector.Observation sourcePositive (Metric.Sector.ofCorner sourceCorner) twentySource
      Normalized.sourceComparison sourceHeads sourcePeriodPair firstDenominator :=
    Metric.Sector.Observation.ofTurn sourceTurn (sourceObservation firstDenominator) rfl
  have targetOriginal : targetTurn = (Metric.Sector.ofCorner targetCorner).lifted targetPositive :=
    targetTurn_original.trans ((congrArg (Lifted.transport change (by decide) fiveSource.positive)
      (show sourceTurn = (Metric.Sector.ofCorner sourceCorner).lifted sourcePositive from rfl)).trans
        (chart.lifted sourcePositive targetPositive).symm)
  let last : Metric.Sector.Observation targetPositive (Metric.Sector.ofCorner targetCorner) fiveSource
      comparison targetHeads targetPeriodPair lastDenominator :=
    Metric.Sector.Observation.ofTurn targetTurn (targetObservation lastDenominator) targetOriginal
  let imageInterval := InteriorPrefixes.imageInterval.cast
    (congrArg (fun curves : VectorData RationalCurve 4 => curves first.source.arc.quadrant)
      parameterImages_original.1.symm)
  have restrictedOriginal : InteriorPrefixes.restricted =
      Parameter.restrict (parameterImages.matrices first.source.arc.quadrant) 0 first.source.arc.time := by
    rewrite [parameterImages_original.2.2.1]
    rfl
  have tangentOriginal : InteriorPrefixes.tangent =
      InteriorPrefixes.restricted.determinant ^ 2 / (parameterImages.floors first.source.arc.quadrant) ^ 4 := by
    rewrite [parameterImages_original.2.2.2.1]
    rfl
  have remainderOriginal : InteriorPrefixes.remainder =
      (InteriorPrefixes.restricted.determinant * InteriorPrefixes.restricted.c) ^ 2 /
        (parameterImages.floors first.source.arc.quadrant) ^ 6 := by
    rewrite [parameterImages_original.2.2.2.1]
    rfl
  have scaledOriginal : InteriorPrefixes.scaled = first.source.arc.program.scale parameterImages.factor := by
    rewrite [parameterImages_original.2.2.2.2.2.2.1]
    rfl
  let arcImages : ParameterImages.Prefix parameterImages first.source.arc :=
    ParameterImages.Prefix.ofCaches imageInterval InteriorPrefixes.restricted
      InteriorPrefixes.tangent InteriorPrefixes.remainder InteriorPrefixes.scaled InteriorPrefixes.scaledOutput
      InteriorPrefixes.sourceGeometric InteriorPrefixes.scaledGeometric
      ⟨restrictedOriginal, tangentOriginal, remainderOriginal, scaledOriginal, rfl, rfl, rfl⟩
  let relation := Metric.Sector.Observation.isometry_parameter_reading_ofPrefix chart first last parameterImages
    arcImages [0, 1, 2, 3] rfl InteriorPrefixes.rawWord rfl
  ⟨first, last, relation⟩

/-- Adopt both already paid original denominators and retain their original two-request histories beside
the new reading comparison. -/
private def requested (first last : CertifiedProgram.Request) :=
  let paid := Normalized.pairedRequests first last
  let actual := observed paid.1.prepared paid.2.1.prepared
  (paid, actual)

/-- The actual nonidentity sector chart preserves both completed normalized readings in their own Gram parameters. -/
example (first last : CertifiedProgram.Request) :
    Equivalence.NamedEquivalent (requested first last).2.1.source.reading.name
      (requested first last).2.2.1.source.reading.name :=
  (requested first last).2.2.2

/-- The same two actual quotients retain both original independently paid denominator values. -/
example (first last : CertifiedProgram.Request) :
    (requested first last).2.1.source.quotient.prepared = (requested first last).1.1.prepared ∧
      (requested first last).2.2.1.source.quotient.prepared = (requested first last).1.2.1.prepared :=
  ⟨(requested first last).2.1.source.preparation_eq, (requested first last).2.2.1.source.preparation_eq⟩

/-- The same actual source and target geometry retain distinct determinant parameters and factor two. -/
example : sourceForm.determinant = 20 ∧ targetForm.determinant = 5 ∧ chart.change.factor = 2 :=
  ⟨by decide, by decide, by decide⟩

/-- Adopting the target at its transported turn retains its complete original paid source observation. -/
example (first last : CertifiedProgram.Request) :
    HEq (Metric.Sector.Observation.parameterSource chart
      (requested first last).2.1 (requested first last).2.2.1) (requested first last).2.2.1.source :=
  Metric.Sector.Observation.parameterSource_original chart
    (requested first last).2.1 (requested first last).2.2.1

/-- Execute both later requests on each same completed source reading, retaining the original paid bank once. -/
private def readingRequests (first last : CertifiedProgram.Request) (before after : Observation.Request) :=
  let actual := requested first last
  let source := actual.2.1.source.requests before after
  let target := actual.2.2.1.source.requests before after
  (actual, source, target)

/-- Both retained signed-reading histories contain the actual two positive requests in their original order. -/
example (first last : CertifiedProgram.Request) (before after : Observation.Request) :
    (readingRequests first last before after).2.1.after.next.current.path = [before, after] ∧
      (readingRequests first last before after).2.2.after.next.current.path = [before, after] :=
  ⟨TurnObservation.Requests.path (readingRequests first last before after).2.1,
    TurnObservation.Requests.path (readingRequests first last before after).2.2⟩

/-- Each same retained source reading pays both original squared-error targets independently. -/
example (first last : CertifiedProgram.Request) (before after : Observation.Request) :
    ((readingRequests first last before after).2.1.before.occurrence.reply.radiusSq < before.targetSq ∧
      (readingRequests first last before after).2.1.after.occurrence.reply.radiusSq < after.targetSq) ∧
    ((readingRequests first last before after).2.2.before.occurrence.reply.radiusSq < before.targetSq ∧
      (readingRequests first last before after).2.2.after.occurrence.reply.radiusSq < after.targetSq) :=
  ⟨TurnObservation.Requests.accurate (readingRequests first last before after).2.1,
    TurnObservation.Requests.accurate (readingRequests first last before after).2.2⟩

/-- The source's later request consumes its exact first cached snapshot instead of replaying that request. -/
example (first last : CertifiedProgram.Request) (before after : Observation.Request) :
    (readingRequests first last before after).2.1.after.snapshot.state =
      (readingRequests first last before after).1.2.1.source.reading.name.process.refine
        (readingRequests first last before after).2.1.before.snapshot.state after.targetSq after.positive :=
  TurnObservation.Requests.second_state (readingRequests first last before after).2.1

/-- The independent target's later request consumes its own same first cached snapshot. -/
example (first last : CertifiedProgram.Request) (before after : Observation.Request) :
    (readingRequests first last before after).2.2.after.snapshot.state =
      (readingRequests first last before after).1.2.2.1.source.reading.name.process.refine
        (readingRequests first last before after).2.2.before.snapshot.state after.targetSq after.positive :=
  TurnObservation.Requests.second_state (readingRequests first last before after).2.2

end IsometricSectors

end Weighted

end ParameterPeriod

namespace Primitives

open Diamond.Source
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Projective.Homography

/-- Retain all four original unit-source cells and their actual primitive records once. -/
private def unit {request : CertifiedProgram.Request} (prepared : unitPeriod.Prepared request) :=
  Primitive.ofPrepared unitSource unitPeriod rfl prepared

/-- Retain all four actual non-unit source cells and primitive records from the supplied same period cache. -/
private def five {request : CertifiedProgram.Request} (prepared : ParameterPeriod.period.Prepared request) :=
  Primitive.ofPrepared fiveSource ParameterPeriod.period rfl prepared

/-- Every retained unit primitive still belongs to its same original admitted quarter cell. -/
example {request : CertifiedProgram.Request} (prepared : unitPeriod.Prepared request) (entry : Fin 4) :
    (unit prepared).1 entry = unitSource.preparedCell unitPeriod rfl prepared entry :=
  Primitive.ofPrepared_cells unitSource unitPeriod rfl prepared entry

/-- The original unit-source positive-cut jump reads the same actual retained whole-period sample. -/
example {request : CertifiedProgram.Request} (prepared : unitPeriod.Prepared request) :
    Primitive.value (unit prepared).2 prepared.cache.model 3 1 -
      Primitive.value (unit prepared).2 prepared.cache.model 0 0 = prepared.cache.sample :=
  Primitive.value_next unitSource unitPeriod rfl prepared _
    (Primitive.ofPrepared_cells unitSource unitPeriod rfl prepared) _
    (Primitive.ofPrepared_bank unitSource unitPeriod rfl prepared) 3

/-- Reversing the non-unit positive-cut incidence negates that same retained period sample in its original units. -/
example {request : CertifiedProgram.Request} (prepared : ParameterPeriod.period.Prepared request) :
    Primitive.value (five prepared).2 prepared.cache.model 0 0 -
      Primitive.value (five prepared).2 prepared.cache.model 3 1 = -prepared.cache.sample :=
  Primitive.value_previous fiveSource ParameterPeriod.period rfl prepared _
    (Primitive.ofPrepared_cells fiveSource ParameterPeriod.period rfl prepared) _
    (Primitive.ofPrepared_bank fiveSource ParameterPeriod.period rfl prepared) 3

/-- Actual affine quadrant-three and quadrant-zero endpoints derive the retained source-period jump geometrically. -/
example {request : CertifiedProgram.Request} (prepared : unitPeriod.Prepared request) :
    Primitive.value (unit prepared).2 prepared.cache.model 3
      (Parameter.value (parameterMatrix 3 (⟨0, -1⟩ : Canonical) 1) 1) -
      Primitive.value (unit prepared).2 prepared.cache.model 0
        (Parameter.value (parameterMatrix 0 1 (⟨0, 1⟩ : Canonical)) 0) = prepared.cache.sample := by
  have joined := Primitive.value_join unitSource unitPeriod rfl prepared _
    (Primitive.ofPrepared_cells unitSource unitPeriod rfl prepared) _
    (Primitive.ofPrepared_bank unitSource unitPeriod rfl prepared) 3 0
    (⟨0, -1⟩ : Canonical) 1 1 (⟨0, 1⟩ : Canonical) 1 0
    (by decide) (by decide) (by decide) (by decide)
  exact joined.trans (Primitive.axisJump_next prepared.cache.sample 3)

/-- The original unit source has zero branch reading at its included positive-axis initial endpoint. -/
example {request : CertifiedProgram.Request} (prepared : unitPeriod.Prepared request) :
    Primitive.branchValue (unit prepared).2 prepared 0 0 = 0 :=
  Primitive.branchValue_zero (unit prepared).2 prepared

/-- The non-unit terminal positive-cut view has zero branch reading in its original period units. -/
example {request : CertifiedProgram.Request} (prepared : ParameterPeriod.period.Prepared request) :
    Primitive.branchValue (five prepared).2 prepared 3 1 = 0 :=
  (Primitive.branchValue_next fiveSource ParameterPeriod.period rfl prepared _
    (Primitive.ofPrepared_cells fiveSource ParameterPeriod.period rfl prepared) _
    (Primitive.ofPrepared_bank fiveSource ParameterPeriod.period rfl prepared) 3).trans
      (Primitive.branchValue_zero (five prepared).2 prepared)

end Primitives

namespace SourceComparison

open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

set_option genInjectivity false in
/-- A completed signed observation retains the original period, requested preparation and head/fold caches. -/
private structure Observed {parameter : Rational} (source : Diamond.Source parameter)
    (turn : Lifted parameter) (request : CertifiedProgram.Request) where
  /-- The retained period program together with its canonical source identity. -/
  program : {program : CertifiedProgram.Program Diamond.Source.periodOperations // program = source.periodProgram}
  /-- The prepared state of the period program for the requested budget. -/
  prepared : program.val.Prepared request
  /-- The four retained quadrant program output heads. -/
  outputs : VectorData CoherentNamed 4
  /-- The output-sum comparison on the source word. -/
  comparison : RefinementProgram.OutputSumComparison source.word source.word
  /-- The retained period output head and geometric approximation stream. -/
  period : CoherentNamed × GeometricApproximation
  /-- The prepared apartness denominator for the period output. -/
  denominator : Division.Prepared comparison.first
  /-- The signed turn observation assembled from the retained caches. -/
  observation : source.TurnObservation turn comparison outputs period denominator

/-- Read the retained actual signed source result from its same completed observation cache. -/
private def reading {parameter : Rational} {source : Diamond.Source parameter}
    {turn : Lifted parameter} {request : CertifiedProgram.Request} (actual : Observed source turn request) :=
  actual.observation.reading

/-- Construct each actual source head, period preparation, apart denominator and signed observation once. -/
private def observed {parameter : Rational} (source : Diamond.Source parameter)
    (turn : Lifted parameter) (request : CertifiedProgram.Request) : Observed source turn request :=
  let program := source.periodProgram
  let prepared := program.prepare request
  let outputs := vectorOfFn fun entry : Fin 4 => (source.programs entry).output
  have outputs_original (entry : Fin 4) : outputs entry = (source.programs entry).output := vectorOfFn_apply _ _
  let output := Coherent.Additive.Sum.sumList [outputs 0, outputs 1, outputs 2, outputs 3]
  have output_original : output = RefinementProgram.outputSum source.word := by
    rewrite [RefinementProgram.outputSum_eq_sumList]
    change Coherent.Additive.Sum.sumList [outputs 0, outputs 1, outputs 2, outputs 3] =
      Coherent.Additive.Sum.sumList [(source.programs 0).output, (source.programs 1).output,
        (source.programs 2).output, (source.programs 3).output]
    rewrite [outputs_original 0, outputs_original 1, outputs_original 2, outputs_original 3]
    rfl
  let comparison := RefinementProgram.OutputSumComparison.ofOutputs output output output_original output_original
    (NamedEquivalent.refl output.name)
  let period := (output, RefinementProgram.geometricSum source.word)
  let denominator := source.preparePeriod comparison program rfl prepared.toState
  let actual := source.observeTurn turn comparison outputs outputs_original period rfl rfl denominator
  { program := ⟨program, rfl⟩
    prepared := prepared
    outputs := outputs
    comparison := comparison
    period := period
    denominator := denominator
    observation := actual }

/-- Two independently supplied banks retain both completed requests and their genuinely derived source comparison. -/
private abbrev Paired {parameter : Rational} (source target : Diamond.Source parameter)
    (turn : Lifted parameter) (first last : CertifiedProgram.Request) :=
  (initial : Observed source turn first) × (terminal : Observed target turn last) ×
  NamedEquivalent (reading initial).name (reading terminal).name

/-- Compare the same signed turn while preserving both original source banks and each actual completed paid cache. -/
private def paired {parameter : Rational} (source target : Diamond.Source parameter)
    (turn : Lifted parameter) (first last : CertifiedProgram.Request) : Paired source target turn first last :=
  let initial := observed source turn first
  let terminal := observed target turn last
  let relation := Diamond.Source.TurnObservation.source_equivalent initial.observation terminal.observation
  ⟨initial, terminal, relation⟩

/-- The parameter-one positive prefix retains its independently supplied nonzero signed winding. -/
private def unitTurn : Lifted 1 := ⟨by decide, Direction.ofPair ⟨1, 1⟩ (by decide), 1⟩

/-- The actual non-unit parameter-five prefix lies beyond two axes and retains its negative signed winding. -/
private def fiveTurn : Lifted 5 := ⟨by decide, Direction.ofPair ⟨-1, -2⟩ (by decide), -2⟩

/-- The same original unit source compares to any genuinely retained unit-parameter bank at its own paid request. -/
private def unit (target : Diamond.Source 1) (first last : CertifiedProgram.Request) :
    Paired unitSource target unitTurn first last := paired unitSource target unitTurn first last

/-- The actual non-unit source compares to a separately supplied bank, preserving both programs and caches. -/
private def five (target : Diamond.Source 5) (first last : CertifiedProgram.Request) :
    Paired fiveSource target fiveTurn first last := paired fiveSource target fiveTurn first last

/-- A completed actual unit pair exposes the already derived comparison without replaying either observation. -/
example {target : Diamond.Source 1} {first last : CertifiedProgram.Request}
    (actual : Paired unitSource target unitTurn first last) :
    NamedEquivalent (reading actual.1).name (reading actual.2.1).name := actual.2.2

/-- The non-unit completed pair retains both actual requested-stage caches and its signed source comparison. -/
example {target : Diamond.Source 5} {first last : CertifiedProgram.Request}
    (actual : Paired fiveSource target fiveTurn first last) :
    NamedEquivalent (reading actual.1).name (reading actual.2.1).name := actual.2.2

namespace HalfPeriod

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint (Prefix)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Polynomial.Ascending.Rational

/-- The genuine negative-real endpoint keeps the original complete second-side preparation and programme. -/
private def initial : Prefix fiveSource (Direction.one.opposite : Direction 5) :=
  Prefix.ofCaches fiveSource (Direction.one.opposite : Direction 5) 1 (by decide) 1 (by decide)
    (fiveSource.preparations.get 1) rfl (fiveSource.expressions 1)
    ((fiveSource.expressions_eq 1).trans (fiveSource.intervalExpression_eq 1 0 1).symm)
    (fiveSource.programs 1) (fiveSource.admitted 1)

/-- The typed endpoint view retains its old complete preparation, coefficient and programme. -/
private theorem initial_original :
    initial.quadrant = 1 ∧ initial.time = 1 ∧ HEq initial.prepared (fiveSource.preparations.get 1) ∧
      initial.expression = fiveSource.expressions 1 ∧ initial.program = fiveSource.programs 1 :=
  Prefix.ofCaches_readback fiveSource (Direction.one.opposite : Direction 5) 1 (by decide) 1 (by decide)
    (fiveSource.preparations.get 1) rfl (fiveSource.expressions 1)
    ((fiveSource.expressions_eq 1).trans (fiveSource.intervalExpression_eq 1 0 1).symm)
    (fiveSource.programs 1) (fiveSource.admitted 1)

/-- Cache only the missing geometric views of the same four original parameter-five programmes. -/
private def views := vectorOfFn fun entry : Quadrant => (fiveSource.programs entry).geometric

/-- Each geometric cache belongs to its same retained original programme. -/
private theorem views_original (entry : Quadrant) : views entry = (fiveSource.programs entry).geometric :=
  vectorOfFn_apply _ entry

/-- Read the half period from a supplied completed parameter-five observation without rebuilding any original head.

The negative-real Prefix adopts the old second programme and its saved
head. Only the missing endpoint folds are constructed from those supplied
heads and the four retained geometric views; the original paid period,
request, denominator and complete source observation remain unchanged.
-/
private def half {request : CertifiedProgram.Request} (saved : Observed fiveSource fiveTurn request) :
    (endpoint : Endpoint.Observation fiveSource saved.period
      (Direction.one.opposite : Direction 5)) ×
    NamedEquivalent endpoint.fold.1.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (1 / 2)) saved.period.1).name := by
  let heads := saved.outputs
  let compared := saved.comparison
  let period := saved.period
  let observed := saved.observation
  have headsOriginal (entry : Quadrant) : heads entry = (fiveSource.programs entry).output :=
    observed.outputs_eq entry
  have headOriginal : heads 1 = initial.program.output :=
    (headsOriginal 1).trans (congrArg RefinementProgram.output initial_original.2.2.2.2).symm
  have viewOriginal : views 1 = initial.program.geometric :=
    (views_original 1).trans (congrArg RefinementProgram.geometric initial_original.2.2.2.2).symm
  let raw := Endpoint.foldsOfObservations initial.quadrant heads (heads 1) views (views 1)
  have rawOriginal : raw = Endpoint.folds fiveSource initial.quadrant initial.program heads (heads 1) :=
    Endpoint.foldsOfObservations_eq fiveSource initial.quadrant initial.program heads (heads 1)
      views (views 1) views_original viewOriginal
  have rawOutput := (congrArg Prod.fst rawOriginal).trans
    (Endpoint.folds_output fiveSource initial.quadrant initial.program heads (heads 1) headsOriginal headOriginal)
  have rawGeometric := (congrArg Prod.snd rawOriginal).trans
    (Endpoint.folds_geometric fiveSource initial.quadrant initial.program heads (heads 1))
  let fold := Endpoint.ofFolds initial.quadrant initial.time raw period
  let endpoint := Endpoint.Observation.ofCaches initial (heads 1) headOriginal raw rawOutput rawGeometric fold rfl
  have initialOriginal : endpoint.initial = initial :=
    (Endpoint.Observation.ofCaches_readback initial (heads 1) headOriginal raw rawOutput rawGeometric fold rfl).1
  have prefixOriginal : views 1 = endpoint.initial.program.geometric :=
    viewOriginal.trans (congrArg (fun initialView => initialView.program.geometric) initialOriginal).symm
  have periodOriginal : period = (RefinementProgram.outputSum fiveSource.word,
      RefinementProgram.geometricSum fiveSource.word) :=
    Prod.ext (observed.period_output_eq.trans compared.target_eq) observed.period_geometric_eq
  exact ⟨endpoint, Endpoint.Observation.half_output_ofObservations fiveSource period endpoint
    heads headsOriginal views views_original (views 1) prefixOriginal periodOriginal⟩

/-- Actual parameter-five adjacent coefficients differ at their original initial endpoints. -/
private theorem adjacent_coefficients :
    (fiveSource.preparations.get 0).turningCoefficient 5 0 ≠
      (fiveSource.preparations.get 1).turningCoefficient 5 0 := by
  have denominator (entry : Quadrant) :
      Evaluation.scalarEval 0 (fiveSource.expressions entry).denominator =
        (⟨((diamondSide entry).point 0).re, ((diamondSide entry).point 0).im⟩ :
          Purelib.Algebra.Quadratic.Pair Rational 5).norm := by
    rewrite [fiveSource.expressions_eq entry]
    exact Diamond.expression_norm 5 entry
      ((fiveSource.preparations.get entry).cast (fiveSource.curves_eq entry)) 0
  have firstDenominator : Evaluation.scalarEval 0 (fiveSource.expressions 0).denominator = 1 := by
    rewrite [denominator, diamondSide, segment_point]
    change (1 ^ 2 + 5 * 0 ^ 2 : Rational) = 1
    decide
  have lastDenominator : Evaluation.scalarEval 0 (fiveSource.expressions 1).denominator = 5 := by
    rewrite [denominator, diamondSide, segment_point]
    change (0 ^ 2 + 5 * 1 ^ 2 : Rational) = 5
    decide
  have first : (fiveSource.preparations.get 0).turningCoefficient 5 0 = 1 := by
    rewrite [← fiveSource.coefficient 0 0 (by decide) (by decide),
      RationalPolynomial.eval_scalar _ 0 (firstDenominator.symm ▸ (by decide : (1 : Rational) ≠ 0)),
      fiveSource.numerator, Evaluation.scalarEval_constant, firstDenominator]
    decide
  have last : (fiveSource.preparations.get 1).turningCoefficient 5 0 = 1 / 5 := by
    rewrite [← fiveSource.coefficient 1 0 (by decide) (by decide),
      RationalPolynomial.eval_scalar _ 0 (lastDenominator.symm ▸ (by decide : (5 : Rational) ≠ 0)),
      fiveSource.numerator, Evaluation.scalarEval_constant, lastDenominator]
    rfl
  intro same
  exact (show (1 : Canonical) ≠ 1 / 5 by decide) (first.symm.trans (same.trans last))

/-- Opposite actual parameter-five sides retain equal coefficients at the same original endpoint. -/
example :
    (fiveSource.preparations.get 2).turningCoefficient 5 0 =
      (fiveSource.preparations.get 0).turningCoefficient 5 0 ∧
    (fiveSource.preparations.get 3).turningCoefficient 5 0 =
      (fiveSource.preparations.get 1).turningCoefficient 5 0 :=
  ⟨fiveSource.opposite_coefficient 0 0 (by decide) (by decide),
    fiveSource.opposite_coefficient 1 0 (by decide) (by decide)⟩

end HalfPeriod

namespace SectorSources

open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Metric
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve.Canonical.Line (segment_edge_real segment_edge_imaginary)

/-- The actual retained non-unit Gram form has determinant five. -/
private def form : Gram Rational := Gram.ofCoefficients 1 0 5

/-- Both actual principal minors are strictly positive in the same original form. -/
private theorem positive : form.Positive := ⟨by decide, by decide⟩

/-- The whole actual positive corner has its two original axis vectors cached once. -/
private def corner := Metric.Corner.ofVertices form (⟨0, 0⟩ : Point Rational) ⟨1, 0⟩ ⟨0, 1⟩ (by decide)

/-- The first original child retains the actual internal ray at the diagonal point. -/
private def initial := Metric.Corner.ofVertices form (⟨0, 0⟩ : Point Rational) ⟨1, 0⟩ ⟨1, 1⟩ (by decide)

/-- The second original child adopts that same actual diagonal ray. -/
private def terminal := Metric.Corner.ofVertices form (⟨0, 0⟩ : Point Rational) ⟨1, 1⟩ ⟨0, 1⟩ (by decide)

/-- Scan each same original prepared canonical side in its actual non-unit parameter. -/
private def quarters : DependentVector fun entry : Fin 4 => Comparison (preparations.get entry).edge 5 :=
  .cons (Comparison.ofAffine (preparations.get 0).edge (by decide) ⟨1, 0⟩ ⟨0, 1⟩
    (segment_edge_real _ _ _) (segment_edge_imaginary _ _ _) (Prepared.edge_start _) (Prepared.edge_stop _)
    (by decide))
    (.cons (Comparison.ofAffine (preparations.get 1).edge (by decide) ⟨0, 1⟩ ⟨-1, 0⟩
      (segment_edge_real _ _ _) (segment_edge_imaginary _ _ _) (Prepared.edge_start _) (Prepared.edge_stop _)
      (by decide))
      (.cons (Comparison.ofAffine (preparations.get 2).edge (by decide) ⟨-1, 0⟩ ⟨0, -1⟩
        (segment_edge_real _ _ _) (segment_edge_imaginary _ _ _) (Prepared.edge_start _) (Prepared.edge_stop _)
        (by decide))
        (.cons (Comparison.ofAffine (preparations.get 3).edge (by decide) ⟨0, -1⟩ ⟨1, 0⟩
          (segment_edge_real _ _ _) (segment_edge_imaginary _ _ _) (Prepared.edge_start _) (Prepared.edge_stop _)
          (by decide)) .nil)))

/-- A sector node reuses the same actual completed period, heads, folds and paid denominator. -/
private abbrev Node {request : CertifiedProgram.Request}
    (shared : Observed fiveSource (corner.lifted positive) request) (sector : Metric.Sector form) :=
  Sector.Observation positive sector fiveSource shared.comparison shared.outputs
    shared.period shared.denominator

set_option genInjectivity false in
/-- The actual original cut retains all three completed observations and its genuinely derived reading addition. -/
private structure Split (request : CertifiedProgram.Request) where
  /-- The shared completed source observation for the whole positive corner. -/
  shared : Observed fiveSource (corner.lifted positive) request
  /-- The sector observation for the whole corner. -/
  whole : Node shared (Sector.ofCorner corner)
  /-- The sector observation for the first child sector. -/
  before : Node shared (Sector.ofCorner initial)
  /-- The sector observation for the second child sector. -/
  after : Node shared (Sector.ofCorner terminal)
  /-- Derived additive equivalence relating the two child sector readings to the whole sector reading. -/
  relation : NamedEquivalent (CoherentNamed.add before.source.reading after.source.reading).name
    whole.source.reading.name

/-- Materialize the three actual sector turns once and consume their same supplied source and period caches.

Only the two missing child observations are constructed. The whole source
observation, request, head and whole folds, paid denominator and prepared
quarter geometry are retained. The source reading equation is derived from
the actual internal-ray split and four independently scanned quarters.
-/
private def split (request : CertifiedProgram.Request) : Split request :=
  let turn := corner.lifted positive
  let shared := observed fiveSource turn request
  let whole : Node shared (Sector.ofCorner corner) :=
    Sector.Observation.ofTurn turn shared.observation rfl
  let beforeTurn := initial.lifted positive
  let beforeSource := fiveSource.observeTurn beforeTurn shared.comparison shared.outputs
    shared.observation.outputs_eq shared.period shared.observation.period_output_eq
    shared.observation.period_geometric_eq shared.denominator
  let before : Node shared (Sector.ofCorner initial) :=
    Sector.Observation.ofTurn beforeTurn beforeSource rfl
  let afterTurn := terminal.lifted positive
  let afterSource := fiveSource.observeTurn afterTurn shared.comparison shared.outputs
    shared.observation.outputs_eq shared.period shared.observation.period_output_eq
    shared.observation.period_geometric_eq shared.denominator
  let after : Node shared (Sector.ofCorner terminal) :=
    Sector.Observation.ofTurn afterTurn afterSource rfl
  let relation := Sector.Observation.cut_reading corner initial terminal before after whole
    form rfl quarters shared.program.val shared.program.property
  { shared := shared
    whole := whole
    before := before
    after := after
    relation := relation }

/-- The completed actual non-unit split exposes its derived relation without preparing any observation again. -/
example {request : CertifiedProgram.Request} (actual : Split request) :
    NamedEquivalent (CoherentNamed.add actual.before.source.reading actual.after.source.reading).name
      actual.whole.source.reading.name := actual.relation

/-- The actual target corner retains independent positive scales on the same original outgoing and incoming rays. -/
private def scaledCorner :=
  Metric.Corner.ofVertices form (⟨0, 0⟩ : Point Rational) ⟨2, 0⟩ ⟨0, 3⟩ (by decide)

/-- The same-form original sector isometry is certified by both actual cached vector equations. -/
private def rayChart : Sector.Isometry (Sector.ofCorner corner)
    (Sector.ofCorner scaledCorner) :=
  Sector.Isometry.ofScaled rfl 2 3 (by decide) (by decide) (by decide) (by decide)

set_option genInjectivity false in
/-- A distinct target bank retains its own complete request, paid period and scaled-sector observation. -/
private structure Scaled (target : Diamond.Source 5) (first last : CertifiedProgram.Request) where
  /-- The retained split observation on the unscaled corner. -/
  original : Split first
  /-- The retained completed source observation on the scaled corner. -/
  next : Observed target (scaledCorner.lifted positive) last
  /-- The sector observation on the scaled corner reusing the retained target caches. -/
  actual : Sector.Observation positive (Sector.ofCorner scaledCorner) target
    next.comparison next.outputs next.period next.denominator
  /-- Derived equivalence relating the unscaled and scaled sector readings. -/
  relation : NamedEquivalent original.whole.source.reading.name actual.source.reading.name

/-- Adopt both completed original banks at their actual positively scaled rays and derive their source comparison.

The target Source is separately supplied. Both completed source requests,
period units, prepared denominators, heads and folds remain stored. Only
the actual geometric ray isometry and genuine source admissions derive
the normalized reading comparison; neither bank is replaced.
-/
private def scaled (target : Diamond.Source 5) (first last : CertifiedProgram.Request) : Scaled target first last :=
  let original := split first
  let turn := scaledCorner.lifted positive
  let next := observed target turn last
  let actual : Sector.Observation positive (Sector.ofCorner scaledCorner) target
      next.comparison next.outputs next.period next.denominator :=
    Sector.Observation.ofTurn turn next.observation rfl
  let relation := Sector.Observation.isometry_reading rayChart rfl original.whole actual
  { original := original
    next := next
    actual := actual
    relation := relation }

/-- The actual same-form leaf comparison reads both retained original completed observations. -/
example {target : Diamond.Source 5} {first last : CertifiedProgram.Request} (actual : Scaled target first last) :
    NamedEquivalent actual.original.whole.source.reading.name actual.actual.source.reading.name := actual.relation

end SectorSources

end SourceComparison

end TestPurelib.Geometry.Rational.DiamondSource
