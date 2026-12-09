module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Observation
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Path
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Period
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.CertifiedProgram
import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Division.Prepared.Quotient
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Riemann.Periods.PeriodMatrix

/-!
# Observations of the same original signed turning value

A genuine canonical phase arc inherits the original source geometry and
admits its actual rational coefficient. Original quarter observations and
period folds are retained, and the same supplied paid denominator is adopted.
The resulting reading adds the original signed winding to the actual phase
quotient. This operation does not infer source additivity from a symbolic
total or select a winding by numerical normalization.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Riemann.Periods

variable {parameter : Rational}

namespace TurnObservation

set_option genInjectivity false in
/-- Exact provenance equations linking a retained signed-turn observation to its original source and period caches. -/
structure Laws (source : Source parameter) (turn : Lifted parameter)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord source.word)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation)
    (denominator : Division.Prepared comparison.first)
    (arc : Endpoint.Prefix source turn.direction) (prefixOutput : CoherentNamed)
    (raw endpoint : CoherentNamed × GeometricApproximation)
    (quotient : Division.Prepared.Quotient endpoint.1 comparison.first) (reading : CoherentNamed) : Prop where
  /-- Original quarter head observations are retained without any output factory replacement. -/
  outputs_eq : ∀ entry : Quadrant, outputs entry = (source.programs entry).output
  /-- The actual retained arc head is that same original admitted program's output. -/
  prefixOutput_eq : prefixOutput = arc.program.output
  /-- The retained actual raw folds come from the same exhaustive original preceding quarters and arc. -/
  raw_eq : raw = Endpoint.folds source arc.quadrant arc.program outputs prefixOutput
  /-- The included-cut source correction reads the same actual endpoint and period folds. -/
  endpoint_eq : endpoint = Endpoint.ofFolds arc.quadrant arc.time raw period
  /-- The phase quotient adopts the same supplied actual paid denominator literally. -/
  preparation_eq : quotient.prepared = denominator
  /-- The original winding is added as an exact scalar after actual phase normalization. -/
  reading_eq : reading = CoherentNamed.add quotient.output
    (CoherentNamed.Coherence.exact (turn.winding : Canonical))
  /-- The actual period output is the same retained canonical target of the original full-loop comparison. -/
  period_output_eq : period.1 = comparison.last
  /-- The actual geometric period fold reads the same original four admitted source occurrences. -/
  period_geometric_eq : period.2 = RefinementProgram.geometricSum source.word

end TurnObservation

set_option genInjectivity false in
/-- Existing original phase/source/quotient owners retain the actual signed-turn reading and its construction equations.

The source, original lifted turn, full-period comparison and already paid
denominator remain indices. Actual arc geometry, head observation,
ordered folds, quotient and output remain data, with their literal
construction equations bundled in `laws`. No desired source, turn or
normalized-output equality is a condition of this view.
-/
structure TurnObservation (source : Source parameter) (turn : Lifted parameter)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord source.word)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation)
    (denominator : Division.Prepared comparison.first) where
  /-- The retained actual canonical arc of the same original signed turn's direction. -/
  arc : Endpoint.Prefix source turn.direction
  /-- The same original arc program's retained actual output. -/
  prefixOutput : CoherentNamed
  /-- The same actual ordered preceding-quarter and arc folds. -/
  raw : CoherentNamed × GeometricApproximation
  /-- The retained actual included-cut endpoint source folds. -/
  endpoint : CoherentNamed × GeometricApproximation
  /-- The original quotient consuming the supplied actual paid denominator. -/
  quotient : Division.Prepared.Quotient endpoint.1 comparison.first
  /-- The same actual phase quotient plus the original exact signed winding. -/
  reading : CoherentNamed
  /-- Exact provenance equations linking the retained observation data to its original source and period caches. -/
  laws : TurnObservation.Laws source turn comparison outputs period denominator
    arc prefixOutput raw endpoint quotient reading

namespace TurnObservation

variable {source : Source parameter} {turn : Lifted parameter} {originalWord : List RefinementProgram}
  {comparison : RefinementProgram.OutputSumComparison originalWord source.word}
  {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
  {denominator : Division.Prepared comparison.first}

/-- Original quarter head observations are retained without any output factory replacement. -/
theorem outputs_eq (actual : TurnObservation source turn comparison outputs period denominator)
    (entry : Quadrant) : outputs entry = (source.programs entry).output :=
  actual.laws.outputs_eq entry

/-- The actual retained arc head is that same original admitted program's output. -/
theorem prefixOutput_eq (actual : TurnObservation source turn comparison outputs period denominator) :
    actual.prefixOutput = actual.arc.program.output :=
  actual.laws.prefixOutput_eq

/-- The retained actual raw folds come from the same exhaustive original preceding quarters and arc. -/
theorem raw_eq (actual : TurnObservation source turn comparison outputs period denominator) :
    actual.raw = Endpoint.folds source actual.arc.quadrant actual.arc.program outputs actual.prefixOutput :=
  actual.laws.raw_eq

/-- The included-cut source correction reads the same actual endpoint and period folds. -/
theorem endpoint_eq (actual : TurnObservation source turn comparison outputs period denominator) :
    actual.endpoint = Endpoint.ofFolds actual.arc.quadrant actual.arc.time actual.raw period :=
  actual.laws.endpoint_eq

/-- The phase quotient adopts the same supplied actual paid denominator literally. -/
theorem preparation_eq (actual : TurnObservation source turn comparison outputs period denominator) :
    actual.quotient.prepared = denominator :=
  actual.laws.preparation_eq

/-- The original winding is added as an exact scalar after actual phase normalization. -/
theorem reading_eq (actual : TurnObservation source turn comparison outputs period denominator) :
    actual.reading = CoherentNamed.add actual.quotient.output
      (CoherentNamed.Coherence.exact (turn.winding : Canonical)) :=
  actual.laws.reading_eq

/-- The actual period output is the same retained canonical target of the original full-loop comparison. -/
theorem period_output_eq (actual : TurnObservation source turn comparison outputs period denominator) :
    period.1 = comparison.last :=
  actual.laws.period_output_eq

/-- The actual geometric period fold reads the same original four admitted source occurrences. -/
theorem period_geometric_eq (actual : TurnObservation source turn comparison outputs period denominator) :
    period.2 = RefinementProgram.geometricSum source.word :=
  actual.laws.period_geometric_eq

/-- The same actual selected phase observation retains its raw endpoint pair literally.

Its original Prefix selection excludes the sole terminal positive-cut
presentation. This equality reads the stored raw and endpoint caches;
it does not change the general endpoint subtraction or construct either
fold or quotient again.
-/
theorem endpoint_eq_raw (actual : TurnObservation source turn comparison outputs period denominator) :
    actual.endpoint = actual.raw :=
  actual.endpoint_eq.trans (Endpoint.ofFolds_prefix source turn.direction actual.arc actual.raw period)

/-- The actual original prefix head and original quarter heads identify the same exhaustive raw output fold. -/
theorem raw_output_eq (actual : TurnObservation source turn comparison outputs period denominator) :
    actual.raw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences actual.arc.quadrant).map (Endpoint.program source actual.arc.program)) :=
  (congrArg (fun pair : CoherentNamed × GeometricApproximation => pair.1) actual.raw_eq).trans
    (Endpoint.folds_output source actual.arc.quadrant actual.arc.program outputs actual.prefixOutput
      actual.outputs_eq actual.prefixOutput_eq)

/-- The actual raw geometric fold retains the same exhaustive original program occurrences. -/
theorem raw_geometric_eq (actual : TurnObservation source turn comparison outputs period denominator) :
    actual.raw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences actual.arc.quadrant).map (Endpoint.program source actual.arc.program)) :=
  (congrArg (fun pair : CoherentNamed × GeometricApproximation => pair.2) actual.raw_eq).trans
    (Endpoint.folds_geometric source actual.arc.quadrant actual.arc.program outputs actual.prefixOutput)

/-- The actual endpoint output realizes its same original admitted source fold operationally.

Both whole folds and all actual head observations are adopted by the original
cache-aware comparison. The four original period occurrences and the true
prefix occurrence remain distinct; no desired angular integral comparison
is supplied as a premise.
-/
def endpoint_equivalent (actual : TurnObservation source turn comparison outputs period denominator) :
    NamedEquivalent actual.endpoint.1.name (PeriodMatrix.geometricNamed actual.endpoint.2).name := by
  let quarters : List Quadrant := [0, 1, 2, 3]
  let periodEquivalent := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    source.programs outputs actual.outputs_eq quarters period.1 period.2
    (actual.period_output_eq.trans comparison.target_eq) actual.period_geometric_eq
  let rawEquivalent := Endpoint.folds_equivalent source actual.arc.quadrant actual.arc.program outputs
    actual.prefixOutput actual.outputs_eq actual.prefixOutput_eq actual.raw
    actual.raw_output_eq actual.raw_geometric_eq
  exact Endpoint.equivalent actual.arc.quadrant actual.arc.time actual.raw period actual.endpoint actual.endpoint_eq
    rawEquivalent periodEquivalent

/-- The actual endpoint source has the genuine original same-period primitive estimate at every supplied retained stage.

Original source-cell and primitive caches pay the canonical arc's true
admission. The same independently retained signed turn supplies the nonzero
point and its original direction coordinates; no endpoint source equation
or winding/integral comparison is a premise.
-/
theorem endpoint_sample_le (actual : TurnObservation source turn comparison outputs period denominator)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : program.Prepared request)
    (cells : Primitive.Cells)
    (cells_original : ∀ entry, cells entry = source.preparedCell program original prepared entry)
    (bank : Primitive.Bank cells) (bank_original : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    :
    Norm.Basic.normSq (Primitive.pointValue bank prepared ⟨turn.direction.value.re, turn.direction.value.im⟩ -
      actual.endpoint.2.sample prepared.index) ≤
        quarterRadius (4 * ((actual.arc.time - 0) ^ 2 *
          (source.programs actual.arc.quadrant).errorScale + actual.arc.program.errorScale)) prepared.index := by
  have raw_original : actual.raw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences actual.arc.quadrant).map (Endpoint.program source actual.arc.program)) :=
    (congrArg (fun pair : CoherentNamed × GeometricApproximation => pair.2) actual.raw_eq).trans
      (Endpoint.folds_geometric source actual.arc.quadrant actual.arc.program outputs actual.prefixOutput)
  have period_sample : period.2.sample prepared.index = prepared.cache.sample := by
    rewrite [actual.period_geometric_eq]
    exact ((congrArg (fun value : CertifiedProgram.Program periodOperations => (value.stage prepared.index).sample)
      original).trans (source.periodProgram_sample prepared.index)).symm.trans
        (congrArg (fun cache : CertifiedProgram.CachedModel periodOperations => cache.sample) prepared.cache_eq).symm
  exact Endpoint.point_sample_le source program original prepared cells cells_original bank bank_original
    ⟨turn.direction.value.re, turn.direction.value.im⟩ actual.arc.quadrant actual.arc.contains
    actual.arc.point_nonzero actual.arc.time actual.arc.parameter_eq actual.arc.prepared
    actual.arc.program actual.arc.admitted actual.raw period actual.endpoint raw_original period_sample
    actual.endpoint_eq

end TurnObservation

/-- Adopt the genuine original phase arc and paid denominator, constructing each actual output/fold operation once.

Both original period bank outputs remain in the supplied comparison. The
retained actual period pair uses its same canonical target output and true
geometric fold. A desired angular source comparison is not an input.
-/
def observeTurnOfPrefix (source : Source parameter) (turn : Lifted parameter)
    (arc : Endpoint.Prefix source turn.direction)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord source.word)
    (outputs : VectorData CoherentNamed 4) (outputs_original : ∀ entry, outputs entry = (source.programs entry).output)
    (prefixOutput : CoherentNamed) (prefix_original : prefixOutput = arc.program.output)
    (period : CoherentNamed × GeometricApproximation)
    (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum source.word)
    (denominator : Division.Prepared comparison.first) :
    TurnObservation source turn comparison outputs period denominator :=
  let raw := Endpoint.folds source arc.quadrant arc.program outputs prefixOutput
  let endpoint := Endpoint.ofFolds arc.quadrant arc.time raw period
  let quotient := Division.Prepared.Quotient.quotient endpoint.1 denominator
  let reading := CoherentNamed.add quotient.output (CoherentNamed.Coherence.exact (turn.winding : Canonical))
  ⟨arc, prefixOutput, raw, endpoint, quotient, reading,
    ⟨outputs_original, prefix_original, rfl, rfl, rfl, rfl, period_output, period_geometric⟩⟩

/-- Projection proof for the same supplied phase-prefix, head observation and paid denominator. -/
private theorem observeTurnOfPrefix_readback_proof (source : Source parameter) (turn : Lifted parameter)
    (arc : Endpoint.Prefix source turn.direction)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord source.word)
    (outputs : VectorData CoherentNamed 4) (outputs_original : ∀ entry, outputs entry = (source.programs entry).output)
    (prefixOutput : CoherentNamed) (prefix_original : prefixOutput = arc.program.output)
    (period : CoherentNamed × GeometricApproximation)
    (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum source.word)
    (denominator : Division.Prepared comparison.first) :
    let actual := observeTurnOfPrefix source turn arc comparison outputs outputs_original prefixOutput prefix_original
      period period_output period_geometric denominator
    actual.arc = arc ∧ actual.prefixOutput = prefixOutput ∧ actual.quotient.prepared = denominator := ⟨rfl, rfl, rfl⟩

/-- Retain the complete supplied phase-prefix, original head output and actual paid preparation. -/
theorem observeTurnOfPrefix_readback (source : Source parameter) (turn : Lifted parameter)
    (arc : Endpoint.Prefix source turn.direction)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord source.word)
    (outputs : VectorData CoherentNamed 4) (outputs_original : ∀ entry, outputs entry = (source.programs entry).output)
    (prefixOutput : CoherentNamed) (prefix_original : prefixOutput = arc.program.output)
    (period : CoherentNamed × GeometricApproximation)
    (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum source.word)
    (denominator : Division.Prepared comparison.first) :
    let actual := observeTurnOfPrefix source turn arc comparison outputs outputs_original prefixOutput prefix_original
      period period_output period_geometric denominator
    actual.arc = arc ∧ actual.prefixOutput = prefixOutput ∧ actual.quotient.prepared = denominator :=
  observeTurnOfPrefix_readback_proof source turn arc comparison outputs outputs_original prefixOutput prefix_original
    period period_output period_geometric denominator

/-- Compute one genuine original phase arc and its output while adopting all supplied period and quarter caches. -/
def observeTurn (source : Source parameter) (turn : Lifted parameter)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord source.word)
    (outputs : VectorData CoherentNamed 4) (outputs_original : ∀ entry, outputs entry = (source.programs entry).output)
    (period : CoherentNamed × GeometricApproximation)
    (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum source.word)
    (denominator : Division.Prepared comparison.first) :
    TurnObservation source turn comparison outputs period denominator :=
  let arc := Endpoint.Prefix.ofDirection source turn.direction
  let output := arc.program.output
  source.observeTurnOfPrefix turn arc comparison outputs outputs_original output rfl
    period period_output period_geometric denominator

namespace TurnObservation

variable {source : Source parameter} {turn : Lifted parameter} {originalWord : List RefinementProgram}
  {comparison : RefinementProgram.OutputSumComparison originalWord source.word}
  {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
  {denominator : Division.Prepared comparison.first}

/-- Adopt the complete original individual observation caches with their literal operation and preparation provenance.

The actual phase prefix, head, both folds, quotient and reading are all
supplied data of the same signed turn. The evidence identifies their
original constructors and retained paid denominator. It assumes no new
composition, source, turn or normalized-output relation, and executes no
program, fold, quotient or observation factory.
-/
@[expose] def ofCaches (arc : Endpoint.Prefix source turn.direction) (prefixOutput : CoherentNamed)
    (raw endpoint : CoherentNamed × GeometricApproximation)
    (quotient : Division.Prepared.Quotient endpoint.1 comparison.first) (reading : CoherentNamed)
    (outputs_original : ∀ entry, outputs entry = (source.programs entry).output)
    (prefix_original : prefixOutput = arc.program.output)
    (raw_original : raw = Endpoint.folds source arc.quadrant arc.program outputs prefixOutput)
    (endpoint_original : endpoint = Endpoint.ofFolds arc.quadrant arc.time raw period)
    (preparation_original : quotient.prepared = denominator)
    (reading_original : reading = CoherentNamed.add quotient.output
      (CoherentNamed.Coherence.exact (turn.winding : Canonical)))
    (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum source.word) :
    TurnObservation source turn comparison outputs period denominator :=
  ⟨arc, prefixOutput, raw, endpoint, quotient, reading,
    ⟨outputs_original, prefix_original, raw_original, endpoint_original,
      preparation_original, reading_original, period_output, period_geometric⟩⟩

/-- The individual cache adopter retains every supplied owner and the indexed quotient's complete original data.

Heterogeneous equality preserves the quotient's actual endpoint index.
The additional ordinary output equality supplies an exact named readback
without requiring a client to reconstruct or transport a quotient.
-/
theorem ofCaches_readback (arc : Endpoint.Prefix source turn.direction) (prefixOutput : CoherentNamed)
    (raw endpoint : CoherentNamed × GeometricApproximation)
    (quotient : Division.Prepared.Quotient endpoint.1 comparison.first) (reading : CoherentNamed)
    (outputs_original : ∀ entry, outputs entry = (source.programs entry).output)
    (prefix_original : prefixOutput = arc.program.output)
    (raw_original : raw = Endpoint.folds source arc.quadrant arc.program outputs prefixOutput)
    (endpoint_original : endpoint = Endpoint.ofFolds arc.quadrant arc.time raw period)
    (preparation_original : quotient.prepared = denominator)
    (reading_original : reading = CoherentNamed.add quotient.output
      (CoherentNamed.Coherence.exact (turn.winding : Canonical)))
    (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum source.word) :
    let actual := ofCaches arc prefixOutput raw endpoint quotient reading outputs_original prefix_original
      raw_original endpoint_original preparation_original reading_original period_output period_geometric
    actual.arc = arc ∧ actual.prefixOutput = prefixOutput ∧ actual.raw = raw ∧ actual.endpoint = endpoint ∧
      HEq actual.quotient quotient ∧ actual.quotient.output = quotient.output ∧ actual.reading = reading :=
  ⟨rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl⟩

/-- The saved endpoint raw pair is the original canonical fold of its retained heads. -/
private theorem endpoint_raw_original (actual : Endpoint.Observation source period turn.direction)
    (outputs_original : ∀ entry, outputs entry = (source.programs entry).output) :
    actual.raw = Endpoint.folds source actual.initial.quadrant actual.initial.program outputs actual.head :=
  Prod.ext (actual.raw_output.trans
      (Endpoint.folds_output source actual.initial.quadrant actual.initial.program outputs actual.head
        outputs_original actual.head_eq).symm)
    (actual.raw_geometric.trans
      (Endpoint.folds_geometric source actual.initial.quadrant actual.initial.program outputs actual.head).symm)

/-- Adopt a saved endpoint observation and its already completed paid phase quotient as a signed-turn observation.

The canonical Prefix, head and both folds come directly from the supplied
endpoint owner. The quotient, payment and reading are supplied completed
caches. Constructor provenance is derived from the original fold laws;
no observation, programme, fold or quotient factory is repeated.
-/
def ofEndpoint (actual : Endpoint.Observation source period turn.direction)
    (quotient : Division.Prepared.Quotient actual.fold.1 comparison.first) (reading : CoherentNamed)
    (outputs_original : ∀ entry, outputs entry = (source.programs entry).output)
    (preparation_original : quotient.prepared = denominator)
    (reading_original : reading = CoherentNamed.add quotient.output
      (CoherentNamed.Coherence.exact (turn.winding : Canonical)))
    (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum source.word) :
    TurnObservation source turn comparison outputs period denominator :=
  ofCaches actual.initial actual.head actual.raw actual.fold quotient reading outputs_original actual.head_eq
    (endpoint_raw_original actual outputs_original) actual.fold_eq preparation_original reading_original
    period_output period_geometric

/-- The endpoint adopter retains the complete supplied Prefix and paid quotient along with every scalar cache. -/
theorem ofEndpoint_readback (actual : Endpoint.Observation source period turn.direction)
    (quotient : Division.Prepared.Quotient actual.fold.1 comparison.first) (reading : CoherentNamed)
    (outputs_original : ∀ entry, outputs entry = (source.programs entry).output)
    (preparation_original : quotient.prepared = denominator)
    (reading_original : reading = CoherentNamed.add quotient.output
      (CoherentNamed.Coherence.exact (turn.winding : Canonical)))
    (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum source.word) :
    let adopted := ofEndpoint actual quotient reading outputs_original preparation_original reading_original
      period_output period_geometric
    adopted.arc = actual.initial ∧ adopted.prefixOutput = actual.head ∧ adopted.raw = actual.raw ∧
      adopted.endpoint = actual.fold ∧ HEq adopted.quotient quotient ∧
      adopted.quotient.output = quotient.output ∧ adopted.reading = reading :=
  ⟨rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl⟩

/-- Transport the same completed observation along an equality of its original signed lifted-turn indices.

Every actual prefix, program, source fold, quotient, reading and paid
preparation is retained by exact equality transport. No observation or
source constructor runs in this operation.
-/
def cast (actual : TurnObservation source turn comparison outputs period denominator)
    {target : Lifted parameter} (same : turn = target) :
    TurnObservation source target comparison outputs period denominator :=
  Eq.ndrec (motive := fun selected : Lifted parameter =>
    TurnObservation source selected comparison outputs period denominator) actual same

/-- Exact turn-index transport retains the complete original observation and its indexed paid quotient. -/
theorem cast_original (actual : TurnObservation source turn comparison outputs period denominator)
    {target : Lifted parameter} (same : turn = target) : HEq (actual.cast same) actual := by
  cases same
  exact HEq.rfl

/-- Exact turn-index transport retains the same supplied original source and quotient observation caches. -/
theorem cast_caches (actual : TurnObservation source turn comparison outputs period denominator)
    {target : Lifted parameter} (same : turn = target) :
    (actual.cast same).prefixOutput = actual.prefixOutput ∧
      (actual.cast same).raw = actual.raw ∧ (actual.cast same).endpoint = actual.endpoint ∧
      (actual.cast same).quotient.output = actual.quotient.output ∧ (actual.cast same).reading = actual.reading := by
  cases same
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The signed reading is the original completed reading under exact turn-index transport. -/
theorem cast_reading (actual : TurnObservation source turn comparison outputs period denominator)
    {target : Lifted parameter} (same : turn = target) : (actual.cast same).reading = actual.reading :=
  (actual.cast_caches same).2.2.2.2

end TurnObservation

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
