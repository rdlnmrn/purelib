module
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate

import Purelib.Tactic.QuotientFreeOmega
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source.Path
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Algebra.Ring.IntCast
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Boundary
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Contraction
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source.Star

/-!
# Original filling coordinates and their complete signed source difference

Both coordinate paths retain the same original transport and actual endpoint
rays. The saved filling builder and independent canonical scanner run once.
Genuine source observations on those paths share complete endpoint anchors;
their signed period difference uses the original computed scanner correction.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Realizer

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → RefinementSources

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}
  {base : Fin faceCount} {word : Word common base base} {filling : Filling bank word}

/-- The original filled and independently scanned coordinate paths retain their same computed integer correction. -/
abbrev Readings (value : Realizer filling) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :=
  value.transport.Coordinates vector nonzero × (value.transport.Coordinates vector nonzero × Int)

/-- Run the saved filled builder and original canonical scanner once, then retain their actual signed correction. -/
def readings (value : Realizer filling) (arcs : bank.Arcs)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) : Readings value vector nonzero :=
  let actual := value.build vector nonzero
  let canonical := value.transport.coordinates arcs vector nonzero
  let correction := value.canonicalCorrection vector nonzero actual canonical
  (actual, canonical, correction)

/-- The retained pair is exactly the original two coordinate factories and their computed correction. -/
private theorem readings_eq_proof (value : Realizer filling) (arcs : bank.Arcs)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    value.readings arcs vector nonzero =
      (let actual := value.build vector nonzero
       let canonical := value.transport.coordinates arcs vector nonzero
       (actual, canonical, value.canonicalCorrection vector nonzero actual canonical)) := rfl

/-- Read the original defining equation of the opaque filled/canonical coordinate producer. -/
theorem readings_eq (value : Realizer filling) (arcs : bank.Arcs)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    value.readings arcs vector nonzero =
      (let actual := value.build vector nonzero
       let canonical := value.transport.coordinates arcs vector nonzero
       (actual, canonical, value.canonicalCorrection vector nonzero actual canonical)) :=
  readings_eq_proof value arcs vector nonzero

/-- The retained integer reads the same original pair's independently scanned canonical-minus-filled count. -/
private theorem readings_correction_proof (value : Realizer filling) (arcs : bank.Arcs)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (value.readings arcs vector nonzero).2.2 =
      value.canonicalCorrection vector nonzero
        (value.readings arcs vector nonzero).1 (value.readings arcs vector nonzero).2.1 := rfl

/-- Read the computed correction from the same retained original coordinate pair. -/
theorem readings_correction (value : Realizer filling) (arcs : bank.Arcs)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (value.readings arcs vector nonzero).2.2 =
      value.canonicalCorrection vector nonzero
        (value.readings arcs vector nonzero).1 (value.readings arcs vector nonzero).2.1 :=
  readings_correction_proof value arcs vector nonzero

/-- Complete source observations retain the same original coordinate pair and its genuine producer identity.

This exact dependent tuple shares complete endpoint anchors between the two
source trees. Both original paths remain independent indices, and the
integer comes from the original scanner correction rather than an admission.
-/
abbrev SourceObservation (value : Realizer filling) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :=
  (actual : {data : Readings value vector nonzero // data = value.readings arcs vector nonzero}) ×
  RefinementSources.Pair canonical period actual.val.2.1.2 actual.val.1.2

/-- Adopt the supplied original coordinate tuple once and materialize its missing shared-anchor source observations. -/
def sourceObservationOfReadings (value : Realizer filling) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : {data : Readings value vector nonzero // data = value.readings arcs vector nonzero}) :
    SourceObservation value arcs canonical period vector nonzero :=
  let observed := RefinementSources.Pair.prepare canonical period periodOutput periodGeometric
    quarterHeads quartersOriginal actual.val.2.1.2 actual.val.1.2
  ⟨actual, observed⟩

/-- Produce complete source observations from one run of the saved original filled/canonical coordinate builders. -/
def sourceObservation (value : Realizer filling) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    SourceObservation value arcs canonical period vector nonzero :=
  let actual := value.readings arcs vector nonzero
  value.sourceObservationOfReadings arcs canonical period periodOutput periodGeometric quarterHeads
    quartersOriginal vector nonzero ⟨actual, rfl⟩

/-- The paired source integer is the same original independently scanned canonical-minus-filled correction. -/
theorem sourceObservation_crossings (value : Realizer filling) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : SourceObservation value arcs canonical period vector nonzero) :
    actual.2.crossings = actual.1.val.2.2 := by
  have original := (value.readings_correction arcs vector nonzero).trans
    (value.canonicalCorrection_eq vector nonzero
      (value.readings arcs vector nonzero).1 (value.readings arcs vector nonzero).2.1)
  have scans := congrArg (fun data : Readings value vector nonzero =>
    data.2.1.2.crossings - data.1.2.crossings) actual.1.property
  have count := congrArg (fun data : Readings value vector nonzero => data.2.2) actual.1.property.symm
  exact actual.2.crossings_original.trans (scans.trans (original.symm.trans count))

/-- The retained source correction is the genuine original canonical-word winding minus the same filling winding.

The supplied complete observation retains both independently scanned paths.
Their existing producer identities and geometric displacement laws derive
the scalar reading; no source-period comparison, count or balance is supplied.
-/
theorem sourceObservation_correction (value : Realizer filling) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : SourceObservation value arcs canonical period vector nonzero) :
    actual.1.val.2.2 = (word.displacement arcs).winding - filling.turn.winding := by
  let retained := value.readings arcs vector nonzero
  have filledOriginal : retained.1 = value.build vector nonzero :=
    congrArg (fun data : Readings value vector nonzero => data.1) (value.readings_eq arcs vector nonzero)
  have canonicalOriginal : retained.2.1 = value.transport.coordinates arcs vector nonzero :=
    congrArg (fun data : Readings value vector nonzero => data.2.1) (value.readings_eq arcs vector nonzero)
  have displacement := value.canonical_displacement arcs vector nonzero
    retained.1 filledOriginal retained.2.1 canonicalOriginal
  have correction : actual.1.val.2.2 =
      value.canonicalCorrection vector nonzero retained.1 retained.2.1 :=
    (congrArg (fun data : Readings value vector nonzero => data.2.2) actual.1.property).trans
      (value.readings_correction arcs vector nonzero)
  have scalar := congrArg Lifted.winding displacement
  rewrite [Lifted.compose_winding] at scalar
  change (word.displacement arcs).winding = filling.turn.winding +
    value.canonicalCorrection vector nonzero retained.1 retained.2.1 +
      Direction.carry common.positive filling.turn.direction Direction.one at scalar
  rewrite [Direction.carry_one_right, ← correction] at scalar
  have arithmetic (first last whole : Int) (same : whole = first + last + 0) : last = whole - first := by
    omega0
  exact arithmetic filling.turn.winding actual.1.val.2.2 (word.displacement arcs).winding scalar

/-- Genuine shared-anchor source observations derive the original filling's full signed canonical period correction. -/
def sourceObservation_reading (value : Realizer filling) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : SourceObservation value arcs canonical period vector nonzero) :
    NamedEquivalent actual.2.output.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (actual.1.val.2.2 : Canonical)) period.1).name :=
  actual.2.reading_ofCount actual.1.val.2.2
    (value.sourceObservation_crossings arcs canonical period vector nonzero actual)

/-- Adopt the completed original filled coordinates and construct only their missing independent canonical comparison.

The supplied coordinate result and its actual builder equation remain
retained. The original canonical coordinate scanner and correction each run
once; the same tuple is proved to be the original full readings result,
without invoking the filled builder again.
-/
def readingsOfFilled (value : Realizer filling) (arcs : bank.Arcs)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : value.transport.Coordinates vector nonzero)
    (actualOriginal : actual = value.build vector nonzero) :
    {data : Readings value vector nonzero // data = value.readings arcs vector nonzero} :=
  let canonical := value.transport.coordinates arcs vector nonzero
  let correction := value.canonicalCorrection vector nonzero actual canonical
  let data : Readings value vector nonzero := (actual, canonical, correction)
  have retained : data = value.readings arcs vector nonzero :=
    (congrArg (fun filled : value.transport.Coordinates vector nonzero =>
      (filled, canonical, value.canonicalCorrection vector nonzero filled canonical)) actualOriginal).trans
        (value.readings_eq arcs vector nonzero).symm
  ⟨data, retained⟩

/-- The actual filled coordinate pointer is unchanged by missing-canonical production. -/
private theorem readingsOfFilled_actual_proof (value : Realizer filling) (arcs : bank.Arcs)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : value.transport.Coordinates vector nonzero)
    (actualOriginal : actual = value.build vector nonzero) :
    (value.readingsOfFilled arcs vector nonzero actual actualOriginal).val.1 = actual := rfl

/-- Read the same supplied completed filled coordinate result from the original adopting factory. -/
theorem readingsOfFilled_actual (value : Realizer filling) (arcs : bank.Arcs)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : value.transport.Coordinates vector nonzero)
    (actualOriginal : actual = value.build vector nonzero) :
    (value.readingsOfFilled arcs vector nonzero actual actualOriginal).val.1 = actual :=
  readingsOfFilled_actual_proof value arcs vector nonzero actual actualOriginal

/-- Materialize only the missing shared-anchor sources beside an already completed original filling realization. -/
def sourceObservationOfFilled (value : Realizer filling) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : value.transport.Coordinates vector nonzero)
    (actualOriginal : actual = value.build vector nonzero) :
    SourceObservation value arcs canonical period vector nonzero :=
  let retained := value.readingsOfFilled arcs vector nonzero actual actualOriginal
  value.sourceObservationOfReadings arcs canonical period periodOutput periodGeometric quarterHeads
    quartersOriginal vector nonzero retained

/-- The adopting source factory preserves the actual filled coordinates stored before any source request. -/
private theorem sourceObservationOfFilled_actual_proof (value : Realizer filling) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : value.transport.Coordinates vector nonzero)
    (actualOriginal : actual = value.build vector nonzero) :
    (value.sourceObservationOfFilled arcs canonical period periodOutput periodGeometric quarterHeads
      quartersOriginal vector nonzero actual actualOriginal).1.val.1 = actual := rfl

/-- Read the same retained filled coordinate cache through complete source-observation adoption. -/
theorem sourceObservationOfFilled_actual (value : Realizer filling) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : value.transport.Coordinates vector nonzero)
    (actualOriginal : actual = value.build vector nonzero) :
    (value.sourceObservationOfFilled arcs canonical period periodOutput periodGeometric quarterHeads
      quartersOriginal vector nonzero actual actualOriginal).1.val.1 = actual :=
  sourceObservationOfFilled_actual_proof value arcs canonical period periodOutput periodGeometric quarterHeads
    quartersOriginal vector nonzero actual actualOriginal

/-- Adopt the actual retained seam word at its exact original word index before producing missing source comparisons.

Equality elimination transports the complete original realizer and supplied
filled coordinates. The retained word supplies the canonical scanner's
runtime data; no erased topology index is reconstructed by this operation.
-/
def sourceObservationOfFilledAtWord (value : Realizer filling)
    (retainedWord : {actual : Word common base base // actual = word}) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : value.transport.Coordinates vector nonzero)
    (actualOriginal : actual = value.build vector nonzero) :
    SourceObservation value arcs canonical period vector nonzero := by
  exact (Eq.ndrec
    (motive := fun selected : Word common base base =>
      (original : Filling bank selected) → (retained : Realizer original) →
        (filled : retained.transport.Coordinates vector nonzero) →
          filled = retained.build vector nonzero →
            SourceObservation retained arcs canonical period vector nonzero)
    (fun (original : Filling bank retainedWord.val) (retained : Realizer original)
        (filled : retained.transport.Coordinates vector nonzero)
        (filledOriginal : filled = retained.build vector nonzero) =>
      retained.sourceObservationOfFilled (word := retainedWord.val) arcs canonical period periodOutput
        periodGeometric quarterHeads quartersOriginal vector nonzero filled filledOriginal)
    retainedWord.property) filling value actual actualOriginal

/-- Retained-word adoption preserves the complete same supplied original filled coordinate result. -/
theorem sourceObservationOfFilledAtWord_actual (value : Realizer filling)
    (retainedWord : {actual : Word common base base // actual = word}) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : value.transport.Coordinates vector nonzero)
    (actualOriginal : actual = value.build vector nonzero) :
    (value.sourceObservationOfFilledAtWord retainedWord arcs canonical period periodOutput periodGeometric
      quarterHeads quartersOriginal vector nonzero actual actualOriginal).1.val.1 = actual := by
  rcases retainedWord with ⟨retainedWord, wordOriginal⟩
  cases wordOriginal.symm
  exact value.sourceObservationOfFilled_actual arcs canonical period periodOutput periodGeometric quarterHeads
    quartersOriginal vector nonzero actual actualOriginal

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Realizer

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → RefinementSources

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common} {vertex : Fin vertexCount}

namespace ClosedLinkCache

/-- A saved closed-link filling indexes its own actual canonical-minus-filled source observation. -/
abbrev SourceObservation (cached : ClosedLinkCache bank vertex) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation) :=
  Realizer.SourceObservation cached.realizer arcs canonical period
    (linkVector (realization := realization) vertex) (linkVector_nonzero vertex)

/-- Adopt the same completed original link coordinates and construct only their missing canonical and source caches. -/
def sourceObservation (cached : ClosedLinkCache bank vertex) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    SourceObservation cached arcs canonical period :=
  cached.realizer.sourceObservationOfFilledAtWord cached.canonicalWord arcs canonical period
    periodOutput periodGeometric quarterHeads
    quartersOriginal (linkVector (realization := realization) vertex) (linkVector_nonzero vertex)
    cached.actual cached.actual_eq

/-- Complete closed-link source production keeps its original already scanned filled coordinate result. -/
theorem sourceObservation_actual (cached : ClosedLinkCache bank vertex) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    (cached.sourceObservation arcs canonical period periodOutput periodGeometric quarterHeads
      quartersOriginal).1.val.1 = cached.actual :=
  cached.realizer.sourceObservationOfFilledAtWord_actual cached.canonicalWord arcs canonical period
    periodOutput periodGeometric quarterHeads
    quartersOriginal (linkVector (realization := realization) vertex) (linkVector_nonzero vertex)
    cached.actual cached.actual_eq

/-- Both genuine original source readings derive the same retained full canonical-minus-filled period correction. -/
def reading (cached : ClosedLinkCache bank vertex) {arcs : bank.Arcs}
    {canonical : Diamond.Source parameter} {period : CoherentNamed × GeometricApproximation}
    (observed : SourceObservation cached arcs canonical period) :
    NamedEquivalent observed.2.output.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (observed.1.val.2.2 : Canonical)) period.1).name :=
  cached.realizer.sourceObservation_reading arcs canonical period
    (linkVector (realization := realization) vertex) (linkVector_nonzero vertex) observed

end ClosedLinkCache

namespace OpenLinkCache

set_option genInjectivity false in
/-- A saved open-link path retains both complete endpoint anchors and its genuine source tree and observation. -/
structure SourceObservation (cached : OpenLinkCache bank vertex)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation) where
  /-- The retained initial endpoint observation at the open link's corner terminal ray. -/
  first : Diamond.Source.Endpoint.Observation canonical period cached.cached.corners.terminal
  /-- The retained final endpoint observation at the open link's half-period terminal ray. -/
  last : Diamond.Source.Endpoint.Observation canonical period cached.cached.half.terminal
  /-- The genuine signed source tree materialized between the two retained endpoint anchors. -/
  sources : RefinementSources canonical period false cached.actual first last
  /-- The complete source observation of the retained open-link refinement and source tree. -/
  observation : RefinementSources.Observation (canonical := canonical) (period := period) (negative := false)
    cached.actual sources

/-- Construct missing endpoint and source observations on the same original already scanned open-link refinement. -/
def sourceObservation (cached : OpenLinkCache bank vertex)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    SourceObservation cached canonical period :=
  let first := Diamond.Source.Endpoint.Observation.prepare canonical period quarterHeads quartersOriginal
    cached.cached.corners.terminal
  let last := Diamond.Source.Endpoint.Observation.prepare canonical period quarterHeads quartersOriginal
    cached.cached.half.terminal
  let sources := RefinementSources.materialize canonical period quarterHeads quartersOriginal
    (negative := false) cached.actual first last
  let observed := RefinementSources.prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
    (negative := false) (firstAnchor := first) (lastAnchor := last) cached.actual sources
  ⟨first, last, sources, observed⟩

/-- The genuine source reading keeps both actual open-link anchors and the same independent scanner coefficient. -/
def reading (cached : OpenLinkCache bank vertex) {canonical : Diamond.Source parameter}
    {period : CoherentNamed × GeometricApproximation} (observed : SourceObservation cached canonical period) :
    Diamond.Source.Endpoint.Reading observed.observation.output observed.first.fold.1 observed.last.fold.1 period.1
      cached.actual.crossings :=
  observed.observation.reading

end OpenLinkCache

namespace LinkCache

/-- The checked original link branch selects its own actual open-source or canonical-minus-filled observation family.

The two branches retain their distinct original meanings and complete cached
parents. An open-link source increment is not a closed-star correction.
-/
abbrev SourceObservation (cached : LinkCache bank vertex) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation) :=
  match cached with
  | .inl original => ClosedLinkCache.SourceObservation original arcs canonical period
  | .inr original => OpenLinkCache.SourceObservation original canonical period

/-- Materialize the missing source observations for the actual saved checked-link branch, without rebuilding it. -/
def sourceObservation (cached : LinkCache bank vertex) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    SourceObservation cached arcs canonical period :=
  match cached with
  | .inl original => original.sourceObservation arcs canonical period periodOutput periodGeometric
      quarterHeads quartersOriginal
  | .inr original => original.sourceObservation canonical period periodOutput periodGeometric
      quarterHeads quartersOriginal

/-- Read the actual closed-link source observation through the same checked interior-cache projection. -/
def interiorSourceObservation (cached : LinkCache bank vertex) (closed : (orders vertex).closed = true)
    {arcs : bank.Arcs} {canonical : Diamond.Source parameter}
    {period : CoherentNamed × GeometricApproximation}
    (observed : SourceObservation cached arcs canonical period) :
    ClosedLinkCache.SourceObservation (cached.interior closed) arcs canonical period := by
  cases cached with
  | inl actual =>
      exact Eq.ndrec (motive := fun original : ClosedLinkCache bank vertex =>
        ClosedLinkCache.SourceObservation original arcs canonical period) observed
          (LinkCache.interior_inl actual closed).symm
  | inr actual => exact False.elim (Bool.noConfusion (actual.openLink.symm.trans closed))

end LinkCache

/-- Materialize one genuine missing source interpretation for every original saved checked-link cache.

The supplied dependent bank and each original vertex index remain unchanged.
Closed links adopt their actual filled coordinates; open links adopt their
actual corner and half-period refinement. No geometry or scanner is rebuilt.
-/
def linkSourceObservations (cached : DependentVector (LinkCache bank)) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    DependentVector (fun vertex => LinkCache.SourceObservation (cached.get vertex) arcs canonical period) :=
  DependentVector.ofFn (fun vertex => (cached.get vertex).sourceObservation arcs canonical period
    periodOutput periodGeometric quarterHeads quartersOriginal)

/-- A bounded read retains exactly the source observation produced for the same original vertex and saved branch. -/
theorem linkSourceObservations_get (cached : DependentVector (LinkCache bank)) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) (vertex : Fin vertexCount) :
    (linkSourceObservations cached arcs canonical period periodOutput periodGeometric quarterHeads
      quartersOriginal).get vertex = (cached.get vertex).sourceObservation arcs canonical period
        periodOutput periodGeometric quarterHeads quartersOriginal :=
  DependentVector.ofFn_get (fun vertex => (cached.get vertex).sourceObservation arcs canonical period
    periodOutput periodGeometric quarterHeads quartersOriginal) vertex

namespace BoundaryCache

open Purelib.Data.Fin.Bijection (Component)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

set_option genInjectivity false in
/-- A supplied complete physical component indexes genuine source observations with one true common endpoint anchor. -/
structure ComponentSourceObservation (positive : 0 < parameter)
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : Surface.Triangulation.BoundaryComponents surface}
    (original : Purelib.Data.Fin.Bijection.Component boundary.traversal) (cut : Fin original.orbit.length)
    (cached : ComponentCache positive rays boundary original cut)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation) where
  /-- The shared endpoint observation anchoring both ends of the closed physical component. -/
  anchor : Diamond.Source.Endpoint.Observation canonical period (rays (original.orbit.node cut))
  /-- The genuine signed source tree materialized on the retained component refinement. -/
  sources : RefinementSources canonical period false cached.2.2 anchor anchor
  /-- The complete source observation of the retained component refinement and source tree. -/
  observation : RefinementSources.Observation (canonical := canonical) (period := period) (negative := false)
    cached.2.2 sources

/-- Materialize missing sources on the same closed component around one supplied complete endpoint anchor.

The original component path and both source endpoints retain that exact
anchor. Only the missing signed source tree and its observation are built;
geometry, scans and the completed endpoint fold are unchanged.
-/
def componentSourceObservationOfAnchor (positive : 0 < parameter)
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : Surface.Triangulation.BoundaryComponents surface}
    (original : Component boundary.traversal) (cut : Fin original.orbit.length)
    (cached : ComponentCache positive rays boundary original cut)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (anchor : Diamond.Source.Endpoint.Observation canonical period (rays (original.orbit.node cut))) :
    ComponentSourceObservation positive original cut cached canonical period :=
  let sources := RefinementSources.materialize canonical period quarterHeads quartersOriginal
    (negative := false) cached.2.2 anchor anchor
  let observed := RefinementSources.prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
    (negative := false) (firstAnchor := anchor) (lastAnchor := anchor) cached.2.2 sources
  ⟨anchor, sources, observed⟩

/-- The supplied-anchor producer is exactly the original missing source and observation tuple. -/
private theorem componentSourceObservationOfAnchor_original_proof (positive : 0 < parameter)
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : Surface.Triangulation.BoundaryComponents surface}
    (original : Component boundary.traversal) (cut : Fin original.orbit.length)
    (cached : ComponentCache positive rays boundary original cut)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (anchor : Diamond.Source.Endpoint.Observation canonical period (rays (original.orbit.node cut))) :
    componentSourceObservationOfAnchor positive original cut cached canonical period periodOutput
      periodGeometric quarterHeads quartersOriginal anchor =
    let sources := RefinementSources.materialize canonical period quarterHeads quartersOriginal
      (negative := false) cached.2.2 anchor anchor
    let observed := RefinementSources.prepare canonical period periodOutput periodGeometric quarterHeads
      quartersOriginal
      (negative := false) (firstAnchor := anchor) (lastAnchor := anchor) cached.2.2 sources
    ⟨anchor, sources, observed⟩ := rfl

/-- The supplied-anchor producer is exactly the original missing source and observation tuple. -/
theorem componentSourceObservationOfAnchor_original (positive : 0 < parameter)
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : Surface.Triangulation.BoundaryComponents surface}
    (original : Component boundary.traversal) (cut : Fin original.orbit.length)
    (cached : ComponentCache positive rays boundary original cut)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (anchor : Diamond.Source.Endpoint.Observation canonical period (rays (original.orbit.node cut))) :
    componentSourceObservationOfAnchor positive original cut cached canonical period periodOutput
      periodGeometric quarterHeads quartersOriginal anchor =
    let sources := RefinementSources.materialize canonical period quarterHeads quartersOriginal
      (negative := false) cached.2.2 anchor anchor
    let observed := RefinementSources.prepare canonical period periodOutput periodGeometric quarterHeads
      quartersOriginal
      (negative := false) (firstAnchor := anchor) (lastAnchor := anchor) cached.2.2 sources
    ⟨anchor, sources, observed⟩ :=
  componentSourceObservationOfAnchor_original_proof positive original cut cached canonical period periodOutput
    periodGeometric quarterHeads quartersOriginal anchor

/-- Read the same complete supplied endpoint anchor from the original component source constructor. -/
theorem componentSourceObservationOfAnchor_anchor (positive : 0 < parameter)
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : Surface.Triangulation.BoundaryComponents surface}
    (original : Component boundary.traversal) (cut : Fin original.orbit.length)
    (cached : ComponentCache positive rays boundary original cut)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (anchor : Diamond.Source.Endpoint.Observation canonical period (rays (original.orbit.node cut))) :
    (componentSourceObservationOfAnchor positive original cut cached canonical period periodOutput
      periodGeometric quarterHeads quartersOriginal anchor).anchor = anchor :=
  congrArg (fun actual : ComponentSourceObservation positive original cut cached canonical period => actual.anchor)
    (componentSourceObservationOfAnchor_original positive original cut cached canonical period periodOutput
    periodGeometric quarterHeads quartersOriginal anchor)

/-- Construct genuine sources on the supplied closed physical component using one complete shared endpoint anchor. -/
def componentSourceObservation (positive : 0 < parameter)
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : Surface.Triangulation.BoundaryComponents surface}
    (original : Purelib.Data.Fin.Bijection.Component boundary.traversal) (cut : Fin original.orbit.length)
    (cached : ComponentCache positive rays boundary original cut)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    ComponentSourceObservation positive original cut cached canonical period :=
  let anchor := Diamond.Source.Endpoint.Observation.prepare canonical period quarterHeads quartersOriginal
    (rays (original.orbit.node cut))
  componentSourceObservationOfAnchor positive original cut cached canonical period periodOutput
    periodGeometric quarterHeads quartersOriginal anchor

/-- The original component producer retains its complete endpoint, source tree and observation factory tuple. -/
private theorem componentSourceObservation_original_proof (positive : 0 < parameter)
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : Surface.Triangulation.BoundaryComponents surface}
    (original : Component boundary.traversal) (cut : Fin original.orbit.length)
    (cached : ComponentCache positive rays boundary original cut)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    componentSourceObservation positive original cut cached canonical period periodOutput
      periodGeometric quarterHeads quartersOriginal =
    let anchor := Endpoint.Observation.prepare canonical period quarterHeads quartersOriginal
      (rays (original.orbit.node cut))
    let sources := RefinementSources.materialize canonical period quarterHeads quartersOriginal
      (negative := false) cached.2.2 anchor anchor
    let observed := RefinementSources.prepare canonical period periodOutput periodGeometric quarterHeads
      quartersOriginal
      (negative := false) (firstAnchor := anchor) (lastAnchor := anchor) cached.2.2 sources
    ⟨anchor, sources, observed⟩ := rfl

/-- The original component producer retains its complete endpoint, source tree and observation factory tuple. -/
theorem componentSourceObservation_original (positive : 0 < parameter)
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : Surface.Triangulation.BoundaryComponents surface}
    (original : Component boundary.traversal) (cut : Fin original.orbit.length)
    (cached : ComponentCache positive rays boundary original cut)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    componentSourceObservation positive original cut cached canonical period periodOutput
      periodGeometric quarterHeads quartersOriginal =
    let anchor := Endpoint.Observation.prepare canonical period quarterHeads quartersOriginal
      (rays (original.orbit.node cut))
    let sources := RefinementSources.materialize canonical period quarterHeads quartersOriginal
      (negative := false) cached.2.2 anchor anchor
    let observed := RefinementSources.prepare canonical period periodOutput periodGeometric quarterHeads
      quartersOriginal
      (negative := false) (firstAnchor := anchor) (lastAnchor := anchor) cached.2.2 sources
    ⟨anchor, sources, observed⟩ :=
  componentSourceObservation_original_proof positive original cut cached canonical period periodOutput
    periodGeometric quarterHeads quartersOriginal

/-- All original physical components retain their same independent path, base ray and complete source observations. -/
def componentSourceObservations (positive : 0 < parameter)
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : Surface.Triangulation.BoundaryComponents surface}
    (cached : Components positive rays boundary)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    DependentVector (fun index => ComponentSourceObservation positive (boundary.component index)
      ⟨0, (boundary.component index).orbit.positive⟩ (cached.get index) canonical period) :=
  DependentVector.ofFn (fun index => componentSourceObservation positive (boundary.component index)
    ⟨0, (boundary.component index).orbit.positive⟩ (cached.get index) canonical period
      periodOutput periodGeometric quarterHeads quartersOriginal)

/-- A source observation on the same closed physical component reads its own actual independent scanner integer. -/
def componentSourceReading (positive : 0 < parameter)
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : Surface.Triangulation.BoundaryComponents surface}
    (original : Purelib.Data.Fin.Bijection.Component boundary.traversal) (cut : Fin original.orbit.length)
    (cached : ComponentCache positive rays boundary original cut)
    {canonical : Diamond.Source parameter} {period : CoherentNamed × GeometricApproximation}
    (observed : ComponentSourceObservation positive original cut cached canonical period) :
    NamedEquivalent observed.observation.output.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (cached.2.2.crossings : Canonical)) period.1).name :=
  Eq.ndrec (motive := fun count : Int => NamedEquivalent observed.observation.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period.1).name)
      observed.observation.closed observed.observation.crossings_original

/-- A bounded source-bank read belongs to the same retained physical component and original cut. -/
theorem componentSourceObservations_get (positive : 0 < parameter)
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : Surface.Triangulation.BoundaryComponents surface}
    (cached : Components positive rays boundary)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (index : Fin boundary.decomposition.components.length) :
    (componentSourceObservations positive cached canonical period periodOutput periodGeometric quarterHeads
      quartersOriginal).get index = componentSourceObservation positive (boundary.component index)
        ⟨0, (boundary.component index).orbit.positive⟩ (cached.get index) canonical period
          periodOutput periodGeometric quarterHeads quartersOriginal :=
  DependentVector.ofFn_get (fun index => componentSourceObservation positive (boundary.component index)
    ⟨0, (boundary.component index).orbit.positive⟩ (cached.get index) canonical period
      periodOutput periodGeometric quarterHeads quartersOriginal) index

end BoundaryCache

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.LinkCache

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common} {vertex : Fin vertexCount}
  {arcs : bank.Arcs} {canonical : Diamond.Source parameter}
  {period : CoherentNamed × GeometricApproximation}

/-- Closed sources retain the independently scanned canonical turn; open sources keep their original filled turn.

The checked branch and the supplied complete source observation determine
this reading. No topologically closed link is assumed coordinate-closed.
-/
def correctedTurn (cached : LinkCache bank vertex) (observed : SourceObservation cached arcs canonical period) :
    Lifted parameter :=
  match cached with
  | .inl _actual => observed.1.val.2.1.2.turn
  | .inr actual => turn (.inr actual)

/-- Read the stored canonical-minus-filled integer; the unchanged open branch has no correction. -/
def sourceCorrection (cached : LinkCache bank vertex) (observed : SourceObservation cached arcs canonical period) :
    Int :=
  match cached with
  | .inl _actual => observed.1.val.2.2
  | .inr _actual => 0

/-- The checked closed-link projection preserves the same stored source correction integer.

Both complete observation owners remain supplied. The original index
transport changes only their displayed closed-cache index and retains the
same actual scalar; no coordinate, source or scanner factory is invoked.
-/
theorem sourceCorrection_interior (cached : LinkCache bank vertex)
    (closed : (orders vertex).closed = true) (observed : SourceObservation cached arcs canonical period) :
    cached.sourceCorrection observed =
      (cached.interiorSourceObservation closed observed).1.val.2.2 := by
  have transported (first last : ClosedLinkCache bank vertex) (same : first = last)
      (actual : ClosedLinkCache.SourceObservation first arcs canonical period) :
      (Eq.ndrec (motive := fun original : ClosedLinkCache bank vertex =>
        ClosedLinkCache.SourceObservation original arcs canonical period) actual same).1.val.2.2 =
          actual.1.val.2.2 := by
    cases same
    rfl
  cases cached with
  | inl actual =>
      exact (transported actual _ (interior_inl actual closed).symm observed).symm
  | inr actual => exact False.elim (Bool.noConfusion (actual.openLink.symm.trans closed))

/-- The same source observation's independent scans derive its complete corrected lifted turn.

Both paths and their actual endpoint phases remain retained. The original
branch comparison yields the complete signed integer correction, including
all circuits; the open branch preserves its original turn exactly.
-/
private theorem correctedTurn_eq_proof (cached : LinkCache bank vertex)
    (observed : SourceObservation cached arcs canonical period) :
    cached.correctedTurn observed = Lifted.compose cached.turn
      (Lifted.integerTurns common.positive (cached.sourceCorrection observed)) := by
  cases cached with
  | inl actual =>
      let vector := linkVector (realization := realization) vertex
      let nonzero := linkVector_nonzero (realization := realization) vertex
      let value := actual.realizer
      have original := observed.1.property.trans (value.readings_eq arcs vector nonzero)
      have filled := congrArg (fun data : Realizer.Readings value vector nonzero => data.1) original
      have count := congrArg (fun data : Realizer.Readings value vector nonzero => data.2.2) original
      have current := actual.actual_eq
      have sameFilled := filled.trans current.symm
      have sameTurn := (congrArg (fun result : value.transport.Coordinates vector nonzero => result.2.turn)
        sameFilled).trans actual.liftedTurn_eq.symm
      have compared := observed.1.val.2.1.2.turn_difference observed.1.val.1.2
      have cachedCount := value.canonicalCorrection_eq vector nonzero (value.build vector nonzero)
        (value.transport.coordinates arcs vector nonzero)
      have cuts := congrArg (fun data : Realizer.Readings value vector nonzero =>
        data.2.1.2.crossings - data.1.2.crossings) original
      have signed := cuts.trans (cachedCount.symm.trans count.symm)
      dsimp only [correctedTurn, sourceCorrection]
      have readback := turn_inl (bank := bank) (vertex := vertex) actual
      exact compared.trans ((congrArg₂ Lifted.compose sameTurn
        (congrArg (Lifted.integerTurns common.positive) signed)).trans
          (congrArg (fun reading : Lifted parameter => Lifted.compose reading
            (Lifted.integerTurns common.positive observed.1.val.2.2)) readback.symm))
  | inr actual =>
      dsimp only [correctedTurn, sourceCorrection]
      exact (Lifted.compose_zero common.positive
        (turn (bank := bank) (vertex := vertex) (.inr actual : LinkCache bank vertex))).symm

/-- Original branch geometry identifies the full canonical correction of the same saved source observation. -/
theorem correctedTurn_eq (cached : LinkCache bank vertex)
    (observed : SourceObservation cached arcs canonical period) :
    cached.correctedTurn observed = Lifted.compose cached.turn
      (Lifted.integerTurns common.positive (cached.sourceCorrection observed)) :=
  correctedTurn_eq_proof cached observed

/-- Read the same saved closed-link difference output; the unchanged open branch contributes exact zero. -/
def correctionOutput (cached : LinkCache bank vertex)
    (observed : SourceObservation cached arcs canonical period) : CoherentNamed :=
  match cached with
  | .inl _actual => observed.2.output
  | .inr _actual => CoherentNamed.Coherence.exact 0

/-- Genuine closed-link source readings interpret the same retained signed correction output.

The open branch is only the zero correction of its unchanged path, not an
assertion that the original open source integral vanishes.
-/
def correctionReading (cached : LinkCache bank vertex)
    (observed : SourceObservation cached arcs canonical period) :
    NamedEquivalent (cached.correctionOutput observed).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (cached.sourceCorrection observed : Canonical))
        period.1).name := by
  cases cached with
  | inl actual => exact ClosedLinkCache.reading actual observed
  | inr actual => exact (Purelib.Approximation.Gaussian.Arithmetic.Mul.coherentMul_zero_left period.1).symm

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.LinkCache

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Algebra.Ring

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (BoundaryComponents CornerEnumeration)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Lifted Direction)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common} {arcs : bank.Arcs}
  {canonical : Diamond.Source parameter} {period : CoherentNamed × GeometricApproximation}

/-- The original saved link bank indexes its actual completed closed/open source observations. -/
abbrev LinkSources (cached : DependentVector (LinkCache bank)) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation) :=
  DependentVector (fun vertex => LinkCache.SourceObservation (cached.get vertex) arcs canonical period)

/-- An ordered bank's genuine source corrections derive the full finite lifted comparison.

Every occurrence reads the same retained link and source cache. The original
finite lifted sum laws combine the actual computed integers, including
repeated vertices and the unchanged open branches.
-/
theorem sourceCorrections_sum (cached : DependentVector (LinkCache bank))
    (observed : LinkSources cached arcs canonical period) (vertices : List (Fin vertexCount)) :
    Lifted.sum common.positive (fun vertex => (cached.get vertex).correctedTurn (observed.get vertex)) vertices =
      Lifted.compose (Lifted.sum common.positive (fun vertex => (cached.get vertex).turn) vertices)
        (Lifted.integerTurns common.positive
          ((vertices.map (fun vertex =>
            (cached.get vertex).sourceCorrection (observed.get vertex))).foldl Int.add 0)) := by
  have each := Lifted.sum_congr common.positive vertices
    (fun vertex => (cached.get vertex).correctedTurn (observed.get vertex))
    (fun vertex => Lifted.compose (cached.get vertex).turn
      (Lifted.integerTurns common.positive ((cached.get vertex).sourceCorrection (observed.get vertex))))
    (fun vertex _member => (cached.get vertex).correctedTurn_eq (observed.get vertex))
  exact each.trans ((Lifted.sum_compose common.positive (fun vertex => (cached.get vertex).turn)
    (fun vertex => Lifted.integerTurns common.positive
      ((cached.get vertex).sourceCorrection (observed.get vertex))) vertices).trans
        (congrArg (Lifted.compose (Lifted.sum common.positive (fun vertex => (cached.get vertex).turn) vertices))
          (Lifted.sum_integerTurns common.positive
            (fun vertex => (cached.get vertex).sourceCorrection (observed.get vertex)) vertices)))

/-- Actual corrected interior paths and boundary links derive Euler plus their computed source correction.

The independently constructed corner enumeration supplies Euler only after
its original geometric theorem. The actual source branch and its independent
scanner correction remain explicit for every interior occurrence.
-/
theorem links_source_euler (cached : DependentVector (LinkCache bank))
    (observed : LinkSources cached arcs canonical period)
    (boundary : BoundaryComponents surface) (enumeration : CornerEnumeration surface) :
    Lifted.compose
      (Lifted.sum common.positive (fun vertex => (cached.get vertex).correctedTurn (observed.get vertex))
        surface.interiorVertices)
      (Lifted.sum common.positive (fun component => Lifted.sum common.positive
        (fun cell => (cached.get (surface.boundaryStart cell).val).turn) component.nodes)
        boundary.decomposition.components) =
      Lifted.compose (Lifted.multiple (Lifted.fullTurn common.positive) owner.eulerCharacteristic)
        (Lifted.integerTurns common.positive
          ((surface.interiorVertices.map
            (fun vertex => (cached.get vertex).sourceCorrection (observed.get vertex))).foldl Int.add 0)) := by
  have corrected := sourceCorrections_sum cached observed surface.interiorVertices
  have geometric := (linksTurn_folds cached boundary).symm.trans
    (linksTurn_euler cached boundary enumeration)
  rewrite [corrected]
  have reorder : ∀ first second third : Lifted parameter,
      Lifted.compose (Lifted.compose first second) third = Lifted.compose (Lifted.compose first third) second := by
    intro first second third
    rewrite [Lifted.compose_assoc, Lifted.compose_comm second third, ← Lifted.compose_assoc]
    rfl
  exact (reorder _ _ _).trans (congrArg (fun value : Lifted parameter => Lifted.compose value
    (Lifted.integerTurns common.positive
      ((surface.interiorVertices.map
        (fun vertex => (cached.get vertex).sourceCorrection (observed.get vertex))).foldl Int.add 0))) geometric)

/-- Actual physical components retain the full developed seam and all interior source corrections in Euler balance.

Original component cycles, actual coordinate rows and the independent corner
enumeration give the geometric balance. The same completed source banks
supply only their genuinely computed canonical-minus-filled integers; no
source, winding or Euler equality is an admission.
-/
theorem physical_source_euler (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    (cached : BoundaryCache.Caches bank) (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = BoundaryCache.boundaryRay common cell)
    (corners : BoundaryCache.BasedCaches cached)
    (seamRows : DependentVector (fun cell => Transport.BoundaryStep bank cell (surface.nextBoundary cell)))
    (seamRows_eq : ∀ cell, seamRows.get cell = Transport.boundaryLink bank cell
      (Word.ofPath (cached cell).path) (cached cell).transport)
    (boundary : BoundaryComponents surface) (enumeration : CornerEnumeration surface) :
    Lifted.compose
      (Lifted.sum common.positive (fun vertex => (links.get vertex).correctedTurn (observed.get vertex))
        surface.interiorVertices)
      (Lifted.sum common.positive (fun index : Fin boundary.decomposition.components.length =>
        ((BoundaryCache.components common.positive rays boundary
          (BoundaryCache.rows cached rays rays_eq corners
            (BoundaryCache.seamCoordinates cached arcs))).get index).2.2.turn)
        (List.ofFn (fun index : Fin boundary.decomposition.components.length => index))) =
      Lifted.compose
        (Lifted.compose (Lifted.multiple (Lifted.fullTurn common.positive) owner.eulerCharacteristic)
          (Lifted.sum common.positive (fun original : Component boundary.traversal =>
            (Transport.boundaryComponent bank boundary original
              ⟨0, original.orbit.positive⟩ seamRows).2.1.displacement arcs) boundary.decomposition.components))
        (Lifted.integerTurns common.positive
          ((surface.interiorVertices.map
            (fun vertex => (links.get vertex).sourceCorrection (observed.get vertex))).foldl Int.add 0)) := by
  have corrected := sourceCorrections_sum links observed surface.interiorVertices
  have geometric := boundary_components_euler links cached arcs rays rays_eq corners seamRows seamRows_eq
    boundary enumeration
  rewrite [corrected]
  have reorder : ∀ first second third : Lifted parameter,
      Lifted.compose (Lifted.compose first second) third = Lifted.compose (Lifted.compose first third) second := by
    intro first second third
    rewrite [Lifted.compose_assoc, Lifted.compose_comm second third, ← Lifted.compose_assoc]
    rfl
  exact (reorder _ _ _).trans (congrArg (fun value : Lifted parameter => Lifted.compose value
    (Lifted.integerTurns common.positive
      ((surface.interiorVertices.map
        (fun vertex => (links.get vertex).sourceCorrection (observed.get vertex))).foldl Int.add 0))) geometric)
namespace BoundaryCache

/-- The same complete physical component bank indexes its retained source observations and original closed bases. -/
abbrev ComponentSources (positive : 0 < parameter)
    {rays : VectorData (Direction parameter) owner.boundary.length} {boundary : BoundaryComponents surface}
    (cached : Components positive rays boundary)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation) :=
  DependentVector (fun index => ComponentSourceObservation positive (boundary.component index)
    ⟨0, (boundary.component index).orbit.positive⟩ (cached.get index) canonical period)

/-- The actual closed physical component's full turn is the signed integer retained by its same source observation. -/
theorem componentSource_displacement (positive : 0 < parameter)
    {rays : VectorData (Direction parameter) owner.boundary.length} {boundary : BoundaryComponents surface}
    (original : Component boundary.traversal) (cut : Fin original.orbit.length)
    (cached : ComponentCache positive rays boundary original cut)
    (observed : ComponentSourceObservation positive original cut cached canonical period) :
    cached.2.2.turn = Lifted.integerTurns positive observed.observation.crossings := by
  have closed : cached.2.2.turn = Lifted.integerTurns positive cached.2.2.crossings :=
    Lifted.compose_left_cancel (Lifted.positiveTurn positive (rays (original.orbit.node cut))) _ _
      cached.2.2.branch_eq
  exact closed.trans (congrArg (Lifted.integerTurns positive) observed.observation.crossings_original.symm)

end BoundaryCache

/-- Compute the residual period coefficient from physical components, Euler and saved interior corrections.

Only the independently retained source scanner integers and the original
Euler integer are read. The full developed seam and canonical interior turn
are identified by geometry afterward, rather than supplied as a result.
-/
def physicalSourceResidual (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    {rays : VectorData (Direction parameter) owner.boundary.length} {boundary : BoundaryComponents surface}
    (physical : BoundaryCache.Components common.positive rays boundary)
    (physicalObserved : BoundaryCache.ComponentSources common.positive physical canonical period) : Int :=
  (((List.ofFn (fun index : Fin boundary.decomposition.components.length => index)).map
    (fun index => (physicalObserved.get index).observation.crossings)).foldl Int.add 0) -
      owner.eulerCharacteristic -
      ((surface.interiorVertices.map
        (fun vertex => (links.get vertex).sourceCorrection (observed.get vertex))).foldl Int.add 0)

/-- The original residual computes its exact three retained scalar counts. -/
private theorem physicalSourceResidual_eq_proof (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    {rays : VectorData (Direction parameter) owner.boundary.length} {boundary : BoundaryComponents surface}
    (physical : BoundaryCache.Components common.positive rays boundary)
    (physicalObserved : BoundaryCache.ComponentSources common.positive physical canonical period) :
    physicalSourceResidual links observed physical physicalObserved =
      (((List.ofFn (fun index : Fin boundary.decomposition.components.length => index)).map
        (fun index => (physicalObserved.get index).observation.crossings)).foldl Int.add 0) -
          owner.eulerCharacteristic -
        ((surface.interiorVertices.map
          (fun vertex => (links.get vertex).sourceCorrection (observed.get vertex))).foldl Int.add 0) := rfl

/-- Read the exact original boundary, Euler and interior scanner counts of the same retained source residual. -/
theorem physicalSourceResidual_eq (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    {rays : VectorData (Direction parameter) owner.boundary.length} {boundary : BoundaryComponents surface}
    (physical : BoundaryCache.Components common.positive rays boundary)
    (physicalObserved : BoundaryCache.ComponentSources common.positive physical canonical period) :
    physicalSourceResidual links observed physical physicalObserved =
      (((List.ofFn (fun index : Fin boundary.decomposition.components.length => index)).map
        (fun index => (physicalObserved.get index).observation.crossings)).foldl Int.add 0) -
          owner.eulerCharacteristic -
        ((surface.interiorVertices.map
          (fun vertex => (links.get vertex).sourceCorrection (observed.get vertex))).foldl Int.add 0) :=
  physicalSourceResidual_eq_proof links observed physical physicalObserved

/-- Actual physical source counts identify the full developed-seam minus canonical-interior residual.

The supplied physical component bank retains its genuine complete factory
identity. True closed bases remove its actual endpoint phases; the original
Euler and filling theorems retain every complete winding and signed source
correction. No seam or canonical term is discarded.
-/
private theorem physicalSourceResidual_turn_proof (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    (cached : BoundaryCache.Caches bank) (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = BoundaryCache.boundaryRay common cell)
    (corners : BoundaryCache.BasedCaches cached)
    (seamRows : DependentVector (fun cell => Transport.BoundaryStep bank cell (surface.nextBoundary cell)))
    (seamRows_eq : ∀ cell, seamRows.get cell = Transport.boundaryLink bank cell
      (Word.ofPath (cached cell).path) (cached cell).transport)
    (boundary : BoundaryComponents surface) (enumeration : CornerEnumeration surface)
    (physical : BoundaryCache.Components common.positive rays boundary)
    (physicalOriginal : physical = BoundaryCache.components common.positive rays boundary
      (BoundaryCache.rows cached rays rays_eq corners (BoundaryCache.seamCoordinates cached arcs)))
    (physicalObserved : BoundaryCache.ComponentSources common.positive physical canonical period) :
    Lifted.compose
      (Lifted.sum common.positive (fun original : Component boundary.traversal =>
        (Transport.boundaryComponent bank boundary original
          ⟨0, original.orbit.positive⟩ seamRows).2.1.displacement arcs)
        boundary.decomposition.components)
      (Lifted.sum common.positive (fun vertex => (links.get vertex).correctedTurn (observed.get vertex))
        surface.interiorVertices).inverse =
      Lifted.integerTurns common.positive (physicalSourceResidual links observed physical physicalObserved) := by
  let vertices := List.ofFn (fun index : Fin boundary.decomposition.components.length => index)
  let interior := Lifted.sum common.positive
    (fun vertex => (links.get vertex).correctedTurn (observed.get vertex)) surface.interiorVertices
  let seams := Lifted.sum common.positive (fun original : Component boundary.traversal =>
    (Transport.boundaryComponent bank boundary original ⟨0, original.orbit.positive⟩ seamRows).2.1.displacement arcs)
      boundary.decomposition.components
  let boundaryCount :=
    ((vertices.map (fun index => (physicalObserved.get index).observation.crossings)).foldl Int.add 0)
  let correction := ((surface.interiorVertices.map
    (fun vertex => (links.get vertex).sourceCorrection (observed.get vertex))).foldl Int.add 0)
  let euler := Lifted.integerTurns common.positive owner.eulerCharacteristic
  let periodCorrection := Lifted.integerTurns common.positive correction
  have each := (Lifted.sum_congr common.positive vertices
    (fun index => (physical.get index).2.2.turn)
    (fun index => Lifted.integerTurns common.positive (physicalObserved.get index).observation.crossings)
    (fun index _member => BoundaryCache.componentSource_displacement common.positive (boundary.component index)
      ⟨0, (boundary.component index).orbit.positive⟩ (physical.get index) (physicalObserved.get index))).trans
        (Lifted.sum_integerTurns common.positive
          (fun index => (physicalObserved.get index).observation.crossings) vertices)
  have stored := congrArg (fun actual : BoundaryCache.Components common.positive rays boundary =>
    Lifted.sum common.positive (fun index => (actual.get index).2.2.turn) vertices) physicalOriginal
  have originalBalance := physical_source_euler links observed cached rays rays_eq corners seamRows seamRows_eq
    boundary enumeration
  have actualBalance := (congrArg (Lifted.compose interior) stored).trans originalBalance
  have counts := congrArg (Lifted.compose interior) each.symm
  have balance : Lifted.compose interior (Lifted.integerTurns common.positive boundaryCount) =
      Lifted.compose (Lifted.compose euler seams) periodCorrection :=
    counts.trans (actualBalance.trans
      (congrArg (fun turn : Lifted parameter => Lifted.compose (Lifted.compose turn seams) periodCorrection)
        (Lifted.multiple_fullTurn common.positive owner.eulerCharacteristic)))
  have invert := congrArg (fun turn : Lifted parameter => Lifted.compose turn interior.inverse) balance
  have first : Lifted.compose (Lifted.compose interior
      (Lifted.integerTurns common.positive boundaryCount)) interior.inverse =
      Lifted.integerTurns common.positive boundaryCount :=
    (Lifted.compose_assoc _ _ _).trans
      ((congrArg (Lifted.compose interior) (Lifted.compose_comm _ _)).trans
        ((Lifted.compose_assoc _ _ _).symm.trans
          ((congrArg (fun turn : Lifted parameter => Lifted.compose turn
            (Lifted.integerTurns common.positive boundaryCount)) (Lifted.compose_inverse interior)).trans
              (Lifted.zero_compose interior.positive _))))
  have last : Lifted.compose (Lifted.compose (Lifted.compose euler seams) periodCorrection) interior.inverse =
      Lifted.compose (Lifted.compose seams interior.inverse) (Lifted.compose euler periodCorrection) :=
    (Lifted.compose_assoc _ _ _).trans ((Lifted.compose_interchange _ _ _ _).trans (Lifted.compose_comm _ _))
  have canceled := last.symm.trans (invert.symm.trans first)
  have combined : Lifted.compose euler periodCorrection =
      Lifted.integerTurns common.positive (owner.eulerCharacteristic + correction) :=
    Lifted.integerTurns_compose common.positive owner.eulerCharacteristic correction
  have residualCount : (boundaryCount - owner.eulerCharacteristic - correction) +
      (owner.eulerCharacteristic + correction) = boundaryCount := by omega0
  have candidate := (Lifted.integerTurns_compose common.positive
    (boundaryCount - owner.eulerCharacteristic - correction) (owner.eulerCharacteristic + correction)).trans
      (congrArg (Lifted.integerTurns common.positive) residualCount)
  apply Lifted.compose_right_cancel _ _ (Lifted.integerTurns common.positive (owner.eulerCharacteristic + correction))
  exact ((congrArg (Lifted.compose (Lifted.compose seams interior.inverse)) combined.symm).trans canceled).trans
    candidate.symm

/-- The computed source coefficient reads the full developed seam minus canonical interior displacement. -/
theorem physicalSourceResidual_turn (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    (cached : BoundaryCache.Caches bank) (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = BoundaryCache.boundaryRay common cell)
    (corners : BoundaryCache.BasedCaches cached)
    (seamRows : DependentVector (fun cell => Transport.BoundaryStep bank cell (surface.nextBoundary cell)))
    (seamRows_eq : ∀ cell, seamRows.get cell = Transport.boundaryLink bank cell
      (Word.ofPath (cached cell).path) (cached cell).transport)
    (boundary : BoundaryComponents surface) (enumeration : CornerEnumeration surface)
    (physical : BoundaryCache.Components common.positive rays boundary)
    (physicalOriginal : physical = BoundaryCache.components common.positive rays boundary
      (BoundaryCache.rows cached rays rays_eq corners (BoundaryCache.seamCoordinates cached arcs)))
    (physicalObserved : BoundaryCache.ComponentSources common.positive physical canonical period) :
    Lifted.compose
      (Lifted.sum common.positive (fun original : Component boundary.traversal =>
        (Transport.boundaryComponent bank boundary original
          ⟨0, original.orbit.positive⟩ seamRows).2.1.displacement arcs)
        boundary.decomposition.components)
      (Lifted.sum common.positive (fun vertex => (links.get vertex).correctedTurn (observed.get vertex))
        surface.interiorVertices).inverse =
      Lifted.integerTurns common.positive (physicalSourceResidual links observed physical physicalObserved) :=
  physicalSourceResidual_turn_proof links observed cached rays rays_eq corners seamRows seamRows_eq boundary
    enumeration physical physicalOriginal physicalObserved

/-- Actual source banks retain both newly missing whole productive folds and their literal ordered provenance. -/
abbrev SourceFolds (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    {rays : VectorData (Direction parameter) owner.boundary.length} {boundary : BoundaryComponents surface}
    (physical : BoundaryCache.Components common.positive rays boundary)
    (physicalObserved : BoundaryCache.ComponentSources common.positive physical canonical period) :=
  (outer : CoherentNamed) × {interior : CoherentNamed //
    (outer = Additive.Sum.sumList
      ((List.ofFn (fun index : Fin boundary.decomposition.components.length => index)).map
        (fun index => (physicalObserved.get index).observation.output))) ∧
    (interior = Additive.Sum.sumList
      (surface.interiorVertices.map (fun vertex =>
        (links.get vertex).correctionOutput (observed.get vertex))))}

/-- Fold supplied original occurrence words once while retaining their exact geometric list provenance. -/
private def sourceFoldsAtWords (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    {rays : VectorData (Direction parameter) owner.boundary.length} {boundary : BoundaryComponents surface}
    (physical : BoundaryCache.Components common.positive rays boundary)
    (physicalObserved : BoundaryCache.ComponentSources common.positive physical canonical period)
    (outerWord : List (Fin boundary.decomposition.components.length))
    (outerOriginal : outerWord = List.ofFn (fun index : Fin boundary.decomposition.components.length => index))
    (interiorWord : List (Fin vertexCount)) (interiorOriginal : interiorWord = surface.interiorVertices) :
    SourceFolds links observed physical physicalObserved :=
  let outer := Additive.Sum.sumList (outerWord.map (fun index => (physicalObserved.get index).observation.output))
  let interior := Additive.Sum.sumList
    (interiorWord.map (fun vertex => (links.get vertex).correctionOutput (observed.get vertex)))
  ⟨outer, interior,
    congrArg (fun word => Additive.Sum.sumList (word.map (fun index =>
      (physicalObserved.get index).observation.output))) outerOriginal,
    congrArg (fun word => Additive.Sum.sumList (word.map (fun vertex =>
      (links.get vertex).correctionOutput (observed.get vertex)))) interiorOriginal⟩

/-- Fold the original physical-component and interior-correction outputs once without replaying any source cache. -/
def sourceFolds (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    {rays : VectorData (Direction parameter) owner.boundary.length} {boundary : BoundaryComponents surface}
    (physical : BoundaryCache.Components common.positive rays boundary)
    (physicalObserved : BoundaryCache.ComponentSources common.positive physical canonical period) :
    SourceFolds links observed physical physicalObserved :=
  sourceFoldsAtWords links observed physical physicalObserved
    (List.ofFn (fun index : Fin boundary.decomposition.components.length => index)) rfl surface.interiorVertices rfl

/-- Per-component closed observations interpret the supplied same physical whole fold by its actual scanner counts. -/
def sourceFolds_outer_reading (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    {rays : VectorData (Direction parameter) owner.boundary.length} {boundary : BoundaryComponents surface}
    (physical : BoundaryCache.Components common.positive rays boundary)
    (physicalObserved : BoundaryCache.ComponentSources common.positive physical canonical period)
    (folds : SourceFolds links observed physical physicalObserved) :
    NamedEquivalent folds.1.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        ((((List.ofFn (fun index : Fin boundary.decomposition.components.length => index)).map
          (fun index => (physicalObserved.get index).observation.crossings)).foldl Int.add 0 : Int) : Canonical))
        period.1).name :=
  Additive.Sum.periods_ofObservations
    (fun index => (physicalObserved.get index).observation.output)
    (fun index => (physicalObserved.get index).observation.crossings) period.1
    (fun index => (physicalObserved.get index).observation.closed)
    (List.ofFn (fun index : Fin boundary.decomposition.components.length => index)) folds.1 folds.2.2.1

/-- The same interior difference-source fold reads exactly its retained canonical-minus-filled integer sum. -/
def sourceFolds_interior_reading (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    {rays : VectorData (Direction parameter) owner.boundary.length} {boundary : BoundaryComponents surface}
    (physical : BoundaryCache.Components common.positive rays boundary)
    (physicalObserved : BoundaryCache.ComponentSources common.positive physical canonical period)
    (folds : SourceFolds links observed physical physicalObserved) :
    NamedEquivalent folds.2.1.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (((surface.interiorVertices.map (fun vertex =>
          (links.get vertex).sourceCorrection (observed.get vertex))).foldl Int.add 0 : Int) : Canonical))
        period.1).name :=
  Additive.Sum.periods_ofObservations
    (fun vertex => (links.get vertex).correctionOutput (observed.get vertex))
    (fun vertex => (links.get vertex).sourceCorrection (observed.get vertex)) period.1
    (fun vertex => (links.get vertex).correctionReading (observed.get vertex))
    surface.interiorVertices folds.2.1 folds.2.2.2

set_option genInjectivity false in
/-- One retained whole source head carries its actual signed coefficient and genuine period comparison. -/
private structure PeriodHead (period : CoherentNamed) where
  /-- The retained whole coherent source output head. -/
  head : CoherentNamed
  /-- The signed integer period coefficient attached to the retained head. -/
  count : Int
  /-- The operational equivalence identifying the head with its signed period multiple. -/
  reading : NamedEquivalent head.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period).name

set_option genInjectivity false in
/-- A productive residual retains both original-bank folds, the independent Euler source and its actual signed output.

The nominal structure stores only newly missing whole folds and their signed
sum. All original program, source-observation, path and scanner owners remain
indices. Its comparison is derived from those observations after production.
-/
structure SourceBalance (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    {rays : VectorData (Direction parameter) owner.boundary.length} {boundary : BoundaryComponents surface}
    (physical : BoundaryCache.Components common.positive rays boundary)
    (physicalObserved : BoundaryCache.ComponentSources common.positive physical canonical period)
    (reference : Expression.Source.Reference common) (enumeration : CornerEnumeration surface)
    (euler : Expression.Source.Reference.Observation reference enumeration canonical period) where
  /-- The retained outer physical-component and interior-correction source folds. -/
  folds : SourceFolds links observed physical physicalObserved
  /-- Read the same productive residual output from its retained finite source balance. -/
  output : CoherentNamed
  /-- Original source observations derive the residual period coefficient of the same retained productive output. -/
  reading : NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (physicalSourceResidual links observed physical physicalObserved : Canonical)) period.1).name
  /-- The retained productive output is the ordered sum of outer, negated Euler and negated interior folds. -/
  output_eq : output = Additive.Sum.sumList
    [folds.1, CoherentNamed.neg euler.output, CoherentNamed.neg folds.2.1]

/-- Construct the missing finite source residual from the same physical, interior and independent Euler observations.

Each original output is read once into its actual whole fold. The two
negative whole heads retain the original Euler and correction outputs;
per-head operational arithmetic and the actual signed integer fold derive
the residual period reading. No source, program, scanner or anchor is built.
-/
def sourceBalance (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    {rays : VectorData (Direction parameter) owner.boundary.length} {boundary : BoundaryComponents surface}
    (physical : BoundaryCache.Components common.positive rays boundary)
    (physicalObserved : BoundaryCache.ComponentSources common.positive physical canonical period)
    (reference : Expression.Source.Reference common) (enumeration : CornerEnumeration surface)
    (euler : Expression.Source.Reference.Observation reference enumeration canonical period) :
    SourceBalance links observed physical physicalObserved reference enumeration euler := by
  let outerWord := List.ofFn (fun index : Fin boundary.decomposition.components.length => index)
  let interiorWord := surface.interiorVertices
  let folds := sourceFoldsAtWords links observed physical physicalObserved outerWord rfl interiorWord rfl
  let boundaryCount :=
    ((outerWord.map (fun index => (physicalObserved.get index).observation.crossings)).foldl Int.add 0)
  let interiorCount := ((interiorWord.map (fun vertex =>
    (links.get vertex).sourceCorrection (observed.get vertex))).foldl Int.add 0)
  let negativeReading := fun (head : CoherentNamed) (count : Int)
      (reading : NamedEquivalent head.name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period.1).name) =>
    let exactNegative := Eq.ndrec (motive := fun scalar : Canonical => NamedEquivalent
      (CoherentNamed.neg (CoherentNamed.Coherence.exact (count : Canonical))).name
      (CoherentNamed.Coherence.exact scalar).name)
      (Neg.exactNeg (count : Canonical)) (IntCast.neg (R := Canonical) count).symm
    (coherentNeg_respects head
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period.1) reading).trans
      ((Mul.coherentNeg_mul (CoherentNamed.Coherence.exact (count : Canonical)) period.1).symm.trans
        (Product.Congruence.coherentMul_respects _ _ period.1 period.1 exactNegative (NamedEquivalent.refl _)))
  let first : PeriodHead period.1 :=
    ⟨folds.1, boundaryCount, Additive.Sum.periods_ofObservations
      (fun index => (physicalObserved.get index).observation.output)
      (fun index => (physicalObserved.get index).observation.crossings) period.1
      (fun index => (physicalObserved.get index).observation.closed) outerWord folds.1 folds.2.2.1⟩
  let second : PeriodHead period.1 :=
    ⟨CoherentNamed.neg euler.output, -owner.eulerCharacteristic,
      negativeReading euler.output owner.eulerCharacteristic euler.reading⟩
  let third : PeriodHead period.1 :=
    ⟨CoherentNamed.neg folds.2.1, -interiorCount,
      negativeReading folds.2.1 interiorCount
        (Additive.Sum.periods_ofObservations
          (fun vertex => (links.get vertex).correctionOutput (observed.get vertex))
          (fun vertex => (links.get vertex).sourceCorrection (observed.get vertex)) period.1
          (fun vertex => (links.get vertex).correctionReading (observed.get vertex))
          interiorWord folds.2.1 folds.2.2.2)⟩
  let rows : Fin 3 → PeriodHead period.1 := fun index =>
    if index.val = 0 then first else if index.val = 1 then second else third
  let word : List (Fin 3) := [0, 1, 2]
  let output := Additive.Sum.sumList
    (word.map (fun index => (rows index).head))
  let reading := Additive.Sum.periods_ofObservations
    (fun index : Fin 3 => (rows index).head) (fun index : Fin 3 => (rows index).count) period.1
    (fun index : Fin 3 => (rows index).reading) word output rfl
  have coefficient : (word.map (fun index => (rows index).count)).foldl Int.add 0 =
      physicalSourceResidual links observed physical physicalObserved := by
    change ((0 + boundaryCount) + -owner.eulerCharacteristic) + -interiorCount =
      boundaryCount - owner.eulerCharacteristic - interiorCount
    omega0
  let interpreted := Eq.ndrec (motive := fun count : Int => NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period.1).name) reading coefficient
  exact ⟨folds, output, interpreted, rfl⟩

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (BoundaryComponents)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common} {arcs : bank.Arcs}
  {canonical : Diamond.Source parameter} {period : CoherentNamed × GeometricApproximation}

namespace LinkCache

/-- Read the same independently observed canonical source output, keeping the original open branch unchanged. -/
def canonicalOutput {vertex : Fin vertexCount} (cached : LinkCache bank vertex)
    (observed : SourceObservation cached arcs canonical period) : CoherentNamed :=
  match cached with
  | .inl _actual => observed.2.left.output
  | .inr _actual => observed.observation.output

/-- Read the same filled source output; an open link retains that same original complete source observation. -/
def filledOutput {vertex : Fin vertexCount} (cached : LinkCache bank vertex)
    (observed : SourceObservation cached arcs canonical period) : CoherentNamed :=
  match cached with
  | .inl _actual => observed.2.right.output
  | .inr _actual => observed.observation.output

/-- A checked closed link retains the same whole filled output through its original source-observation projection. -/
theorem filledOutput_interior {vertex : Fin vertexCount} (cached : LinkCache bank vertex)
    (closed : (orders vertex).closed = true) (observed : SourceObservation cached arcs canonical period) :
    cached.filledOutput observed = (cached.interiorSourceObservation closed observed).2.right.output := by
  have transported (first last : ClosedLinkCache bank vertex) (same : first = last)
      (actual : ClosedLinkCache.SourceObservation first arcs canonical period) :
      (Eq.ndrec (motive := fun original : ClosedLinkCache bank vertex =>
        ClosedLinkCache.SourceObservation original arcs canonical period) actual same).2.right.output =
          actual.2.right.output := by
    cases same
    rfl
  cases cached with
  | inl actual =>
      exact (transported actual _ (interior_inl actual closed).symm observed).symm
  | inr actual => exact False.elim (Bool.noConfusion (actual.openLink.symm.trans closed))

/-- The original correction head is the genuine difference of its two retained complete source outputs.

Closed links use the original paired observation and both independent scans.
An open link subtracts its same unchanged source observation from itself;
only that correction vanishes, not its source increment.
-/
private def correctionDifference {vertex : Fin vertexCount} (cached : LinkCache bank vertex)
    (observed : SourceObservation cached arcs canonical period)
    (canonicalOutput filledOutput output : CoherentNamed)
    (canonicalOriginal : canonicalOutput = cached.canonicalOutput observed)
    (filledOriginal : filledOutput = cached.filledOutput observed)
    (outputOriginal : output = cached.correctionOutput observed) :
    NamedEquivalent output.name (CoherentNamed.add canonicalOutput (CoherentNamed.neg filledOutput)).name := by
  cases cached with
  | inl actual =>
      dsimp only [LinkCache.canonicalOutput, LinkCache.filledOutput, correctionOutput]
        at canonicalOriginal filledOriginal outputOriginal
      have same : output = CoherentNamed.add canonicalOutput (CoherentNamed.neg filledOutput) :=
        outputOriginal.trans (observed.2.output_original.trans
          (congrArg₂ CoherentNamed.add canonicalOriginal.symm
            (congrArg CoherentNamed.neg filledOriginal.symm)))
      exact Eq.ndrec (motive := fun name => NamedEquivalent output.name name)
        (NamedEquivalent.refl output.name) (congrArg (fun value : CoherentNamed => value.name) same)
  | inr actual =>
      dsimp only [LinkCache.canonicalOutput, LinkCache.filledOutput, correctionOutput]
        at canonicalOriginal filledOriginal outputOriginal
      have same : filledOutput = canonicalOutput := filledOriginal.trans canonicalOriginal.symm
      let before := Eq.ndrec (motive := fun name => NamedEquivalent output.name name)
        (NamedEquivalent.refl output.name) (congrArg (fun value : CoherentNamed => value.name) outputOriginal)
      let middle := (Neg.coherentAdd_neg_right canonicalOutput).symm
      let after := congrArg (fun value : CoherentNamed =>
        (CoherentNamed.add canonicalOutput (CoherentNamed.neg value)).name) same.symm
      exact before.trans (Eq.ndrec (motive := fun name =>
        NamedEquivalent (CoherentNamed.Coherence.exact 0).name name) middle after)

end LinkCache

/-- Construct only the missing canonical and filled whole folds from the same saved interior source outputs.

The existing source trees, complete observations and independently scanned
paths remain parents. Both new folds retain their original interior-vertex
order; neither an old correction fold nor a source producer is replayed.
-/
def interiorSourceFolds (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period) :
    (canonicalOutput : CoherentNamed) × {filledOutput : CoherentNamed //
      canonicalOutput = Additive.Sum.sumList (surface.interiorVertices.map
        (fun vertex => (links.get vertex).canonicalOutput (observed.get vertex))) ∧
      filledOutput = Additive.Sum.sumList (surface.interiorVertices.map
        (fun vertex => (links.get vertex).filledOutput (observed.get vertex)))} :=
  let canonicalOutput := Additive.Sum.sumList (surface.interiorVertices.map
    (fun vertex => (links.get vertex).canonicalOutput (observed.get vertex)))
  let filledOutput := Additive.Sum.sumList (surface.interiorVertices.map
    (fun vertex => (links.get vertex).filledOutput (observed.get vertex)))
  ⟨canonicalOutput, filledOutput, rfl, rfl⟩

/-- Three supplied whole folds compare the actual interior correction with canonical minus filled sources.

The per-link comparison comes from the original retained paired sources,
including unchanged open branches. Only proper-tail arithmetic is derived;
all three whole outputs and every source observation remain supplied.
-/
def sourceFolds_interior_difference (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    {rays : VectorData (Direction parameter) owner.boundary.length} {boundary : BoundaryComponents surface}
    (physical : BoundaryCache.Components common.positive rays boundary)
    (physicalObserved : BoundaryCache.ComponentSources common.positive physical canonical period)
    (folds : SourceFolds links observed physical physicalObserved)
    (canonicalOutput filledOutput : CoherentNamed)
    (canonicalOriginal : canonicalOutput = Additive.Sum.sumList (surface.interiorVertices.map
      (fun vertex => (links.get vertex).canonicalOutput (observed.get vertex))))
    (filledOriginal : filledOutput = Additive.Sum.sumList (surface.interiorVertices.map
      (fun vertex => (links.get vertex).filledOutput (observed.get vertex)))) :
    NamedEquivalent folds.2.1.name
      (CoherentNamed.add canonicalOutput (CoherentNamed.neg filledOutput)).name :=
  Additive.Sum.difference_ofObservations
    (fun vertex => (links.get vertex).canonicalOutput (observed.get vertex))
    (fun vertex => (links.get vertex).filledOutput (observed.get vertex))
    (fun vertex => (links.get vertex).correctionOutput (observed.get vertex))
    (fun vertex firstHead lastHead differenceHead firstOriginal lastOriginal differenceOriginal =>
      (links.get vertex).correctionDifference (observed.get vertex) firstHead lastHead differenceHead
        firstOriginal lastOriginal differenceOriginal)
    surface.interiorVertices canonicalOutput filledOutput folds.2.1 canonicalOriginal filledOriginal folds.2.2.2

/-- The actual canonical-minus-filled whole sources read the same independently computed interior correction period.

Both independent path counts remain the original paired observations'
counts. No vanishing, coordinate closure, source balance or target winding
is supplied to the comparison.
-/
def sourceFolds_interior_difference_reading (links : DependentVector (LinkCache bank))
    (observed : LinkSources links arcs canonical period)
    {rays : VectorData (Direction parameter) owner.boundary.length} {boundary : BoundaryComponents surface}
    (physical : BoundaryCache.Components common.positive rays boundary)
    (physicalObserved : BoundaryCache.ComponentSources common.positive physical canonical period)
    (folds : SourceFolds links observed physical physicalObserved)
    (canonicalOutput filledOutput : CoherentNamed)
    (canonicalOriginal : canonicalOutput = Additive.Sum.sumList (surface.interiorVertices.map
      (fun vertex => (links.get vertex).canonicalOutput (observed.get vertex))))
    (filledOriginal : filledOutput = Additive.Sum.sumList (surface.interiorVertices.map
      (fun vertex => (links.get vertex).filledOutput (observed.get vertex)))) :
    NamedEquivalent (CoherentNamed.add canonicalOutput (CoherentNamed.neg filledOutput)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (((surface.interiorVertices.map (fun vertex =>
          (links.get vertex).sourceCorrection (observed.get vertex))).foldl Int.add 0 : Int) : Canonical))
        period.1).name :=
  (sourceFolds_interior_difference links observed physical physicalObserved folds
    canonicalOutput filledOutput canonicalOriginal filledOriginal).symm.trans
      (sourceFolds_interior_reading links observed physical physicalObserved folds)

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Polygon.Turning (point vertexQuarterPhase)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → RefinementSources
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Winding.Polygon
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}
  {first last : Fin faceCount} {word : Word common first last}

section

attribute [local irreducible] Purelib.Geometry.Plane.Metric.Gram.turn
  Purelib.Geometry.Plane.Metric.Gram.pairing Purelib.Data.Rat.Fraction.mul Purelib.Data.Rat.Fraction.add

set_option genInjectivity false in
/-- Genuine source observations retain the supplied transport coordinates and both actual endpoint anchors.

The source tree and observation are indexed by that same independently
scanned refinement. A closed face word need not have a closed coordinate
path; both complete endpoint observations remain distinct operands.
-/
structure SourceObservation (retained : Transport bank word) (vector : Point Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) (coordinates : retained.Coordinates vector nonzero)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation) where
  /-- The retained initial endpoint observation at the word's starting face ray. -/
  firstAnchor : Diamond.Source.Endpoint.Observation canonical period
    (common.ray (referenceCorner (owner := owner) first) vector nonzero)
  /-- The retained final endpoint observation at the transported terminal face ray. -/
  lastAnchor : Diamond.Source.Endpoint.Observation canonical period
    (common.ray (referenceCorner (owner := owner) last) (transform retained.map.matrix vector)
      (transform_nonzero retained.map vector nonzero))
  /-- The genuine signed source tree materialized between the two retained endpoint anchors. -/
  sources : RefinementSources canonical period false coordinates.2 firstAnchor lastAnchor
  /-- The complete source observation of the retained transport coordinates and source tree. -/
  observation : RefinementSources.Observation (canonical := canonical) (period := period) (negative := false)
    coordinates.2 sources

end

/-- Adopt all original endpoint, source-tree and completed observation payloads at their same coordinate path.

The exact tuple view retains every supplied complete cache. No endpoint,
source, path, program, head, fold or observation producer is executed.
-/
def sourceObservationOfCaches (retained : Transport bank word) (vector : Point Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) (coordinates : retained.Coordinates vector nonzero)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (firstAnchor : Diamond.Source.Endpoint.Observation canonical period
      (common.ray (referenceCorner (owner := owner) first) vector nonzero))
    (lastAnchor : Diamond.Source.Endpoint.Observation canonical period
      (common.ray (referenceCorner (owner := owner) last) (transform retained.map.matrix vector)
        (transform_nonzero retained.map vector nonzero)))
    (sources : RefinementSources canonical period false coordinates.2 firstAnchor lastAnchor)
    (observed : RefinementSources.Observation (canonical := canonical) (period := period) (negative := false)
      coordinates.2 sources) : SourceObservation retained vector nonzero coordinates canonical period :=
  ⟨firstAnchor, lastAnchor, sources, observed⟩

/-- The cache adopter returns the exact original complete endpoint/source/observation tuple. -/
private theorem sourceObservationOfCaches_original_proof (retained : Transport bank word) (vector : Point Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) (coordinates : retained.Coordinates vector nonzero)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (firstAnchor : Diamond.Source.Endpoint.Observation canonical period
      (common.ray (referenceCorner (owner := owner) first) vector nonzero))
    (lastAnchor : Diamond.Source.Endpoint.Observation canonical period
      (common.ray (referenceCorner (owner := owner) last) (transform retained.map.matrix vector)
        (transform_nonzero retained.map vector nonzero)))
    (sources : RefinementSources canonical period false coordinates.2 firstAnchor lastAnchor)
    (observed : RefinementSources.Observation (canonical := canonical) (period := period) (negative := false)
      coordinates.2 sources) :
    sourceObservationOfCaches retained vector nonzero coordinates canonical period
      firstAnchor lastAnchor sources observed = ⟨firstAnchor, lastAnchor, sources, observed⟩ := rfl

/-- Read the complete original tuple retained by the opaque source cache adopter without exposing its body. -/
theorem sourceObservationOfCaches_original (retained : Transport bank word) (vector : Point Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) (coordinates : retained.Coordinates vector nonzero)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (firstAnchor : Diamond.Source.Endpoint.Observation canonical period
      (common.ray (referenceCorner (owner := owner) first) vector nonzero))
    (lastAnchor : Diamond.Source.Endpoint.Observation canonical period
      (common.ray (referenceCorner (owner := owner) last) (transform retained.map.matrix vector)
        (transform_nonzero retained.map vector nonzero)))
    (sources : RefinementSources canonical period false coordinates.2 firstAnchor lastAnchor)
    (observed : RefinementSources.Observation (canonical := canonical) (period := period) (negative := false)
      coordinates.2 sources) :
    sourceObservationOfCaches retained vector nonzero coordinates canonical period
      firstAnchor lastAnchor sources observed = ⟨firstAnchor, lastAnchor, sources, observed⟩ :=
  sourceObservationOfCaches_original_proof retained vector nonzero coordinates canonical period
    firstAnchor lastAnchor sources observed

/-- Materialize missing sources on supplied original coordinates using the two supplied complete endpoint anchors.

The original transport, path, scans and anchors are never constructed
again. The original structural materializer builds only the missing source
caches; its saved-head interpreter then runs once on that same tree.
-/
def sourceObservationOfAnchors (retained : Transport bank word) (vector : Point Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) (coordinates : retained.Coordinates vector nonzero)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (firstAnchor : Diamond.Source.Endpoint.Observation canonical period
      (common.ray (referenceCorner (owner := owner) first) vector nonzero))
    (lastAnchor : Diamond.Source.Endpoint.Observation canonical period
      (common.ray (referenceCorner (owner := owner) last) (transform retained.map.matrix vector)
        (transform_nonzero retained.map vector nonzero))) :
    SourceObservation retained vector nonzero coordinates canonical period :=
  let sources := RefinementSources.materialize canonical period quarterHeads quartersOriginal
    (negative := false) coordinates.2 firstAnchor lastAnchor
  let observed := RefinementSources.prepare canonical period periodOutput periodGeometric quarterHeads
    quartersOriginal (negative := false) (firstAnchor := firstAnchor) (lastAnchor := lastAnchor)
    coordinates.2 sources
  sourceObservationOfCaches retained vector nonzero coordinates canonical period
    firstAnchor lastAnchor sources observed

/-- Construct only missing endpoint and source observations on the same supplied original transport coordinates. -/
def sourceObservation (retained : Transport bank word) (vector : Point Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) (coordinates : retained.Coordinates vector nonzero)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    SourceObservation retained vector nonzero coordinates canonical period :=
  let firstAnchor := Diamond.Source.Endpoint.Observation.prepare canonical period quarterHeads quartersOriginal
    (common.ray (referenceCorner (owner := owner) first) vector nonzero)
  let lastAnchor := Diamond.Source.Endpoint.Observation.prepare canonical period quarterHeads quartersOriginal
    (common.ray (referenceCorner (owner := owner) last) (transform retained.map.matrix vector)
      (transform_nonzero retained.map vector nonzero))
  sourceObservationOfAnchors retained vector nonzero coordinates canonical period periodOutput periodGeometric
    quarterHeads quartersOriginal firstAnchor lastAnchor

namespace SourceObservation

variable {retained : Transport bank word} {vector : Point Rational} {nonzero : vector ≠ ⟨0, 0⟩}
  {coordinates : retained.Coordinates vector nonzero} {canonical : Diamond.Source parameter}
  {period : CoherentNamed × GeometricApproximation}

/-- The same independently scanned developed path supplies both endpoint residuals and its full signed period count. -/
def reading (observed : SourceObservation retained vector nonzero coordinates canonical period) :
    Diamond.Source.Endpoint.Reading observed.observation.output observed.firstAnchor.fold.1
      observed.lastAnchor.fold.1 period.1 observed.observation.crossings := by
  let original := observed.observation.reading
  change Diamond.Source.Endpoint.Reading observed.observation.output observed.firstAnchor.fold.1
    observed.lastAnchor.fold.1 period.1 coordinates.2.crossings at original
  exact Eq.ndrec (motive := fun count : Int => Diamond.Source.Endpoint.Reading observed.observation.output
    observed.firstAnchor.fold.1 observed.lastAnchor.fold.1 period.1 count)
    original observed.observation.crossings_original.symm

/-- The developed source count and endpoint branches read the full displacement of the same original seam word.

The only identification supplied is the original coordinate constructor
readback. No winding, closure, source reading or desired lift equation is
an admission; both endpoint phases and every complete circuit remain.
-/
theorem displacement (arcs : bank.Arcs)
    (original : coordinates = retained.coordinates arcs vector nonzero)
    (observed : SourceObservation retained vector nonzero coordinates canonical period) :
    Lifted.compose
      (Lifted.positiveTurn common.positive (common.ray (referenceCorner (owner := owner) first) vector nonzero))
      (word.displacement arcs) =
    Lifted.compose
      (Lifted.positiveTurn common.positive
        (common.ray (referenceCorner (owner := owner) last) (transform retained.map.matrix vector)
          (transform_nonzero retained.map vector nonzero)))
      (Lifted.integerTurns common.positive observed.observation.crossings) := by
  have sameTurn := (congrArg (fun value : retained.Coordinates vector nonzero => value.2.turn) original).trans
    (retained.coordinates_turn arcs vector nonzero)
  exact (congrArg (Lifted.compose (Lifted.positiveTurn common.positive
    (common.ray (referenceCorner (owner := owner) first) vector nonzero))) sameTurn.symm).trans
      (coordinates.2.branch_eq.trans (congrArg (Lifted.compose (Lifted.positiveTurn common.positive
        (common.ray (referenceCorner (owner := owner) last) (transform retained.map.matrix vector)
          (transform_nonzero retained.map vector nonzero))))
        (congrArg (Lifted.integerTurns common.positive) observed.observation.crossings_original.symm)))

/-- Original endpoint quarter phases and the same source count retain the complete developed raw-four cut reading. -/
theorem raw (observed : SourceObservation retained vector nonzero coordinates canonical period) :
    Basic.chainRaw coordinatePolynomial
      (point (common.ray (referenceCorner (owner := owner) first) vector nonzero)) coordinates.2.points =
    vertexQuarterPhase coordinatePolynomial
      (point (common.ray (referenceCorner (owner := owner) last) (transform retained.map.matrix vector)
        (transform_nonzero retained.map vector nonzero))) -
      vertexQuarterPhase coordinatePolynomial
        (point (common.ray (referenceCorner (owner := owner) first) vector nonzero)) +
          4 * observed.observation.crossings :=
  coordinates.2.raw_eq.trans (congrArg (fun count : Int =>
    vertexQuarterPhase coordinatePolynomial
      (point (common.ray (referenceCorner (owner := owner) last) (transform retained.map.matrix vector)
        (transform_nonzero retained.map vector nonzero))) -
      vertexQuarterPhase coordinatePolynomial
        (point (common.ray (referenceCorner (owner := owner) first) vector nonzero)) + 4 * count)
      observed.observation.crossings_original.symm)

end SourceObservation

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Realizer

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}
  {base : Fin faceCount} {word : Word common base base} {filling : Filling bank word}

/-- The saved canonical source path is the same original transport-coordinate factory result.

Only the retained producer equation is projected. The independently saved
coordinates and complete paired source observations are unchanged; no
coordinate builder, scanner or source producer is run.
-/
theorem sourceObservation_canonical_original (value : Realizer filling) (arcs : bank.Arcs)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : SourceObservation value arcs canonical period vector nonzero) :
    actual.1.val.2.1 = value.transport.coordinates arcs vector nonzero :=
  congrArg (fun data : Readings value vector nonzero => data.2.1)
    (actual.1.property.trans (value.readings_eq arcs vector nonzero))

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Realizer

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.BoundaryCache.ComponentSourceObservation

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (BoundaryComponents)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {surface : Surface.Triangulation.Manifold gluing orders} {parameter : Rational}
  {canonical : Diamond.Source parameter} {period : CoherentNamed × GeometricApproximation}

/-- Transport the same complete component source tuple through an exact original component-cache identity. -/
def cast {positive : 0 < parameter}
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : BoundaryComponents surface} {original : Component boundary.traversal}
    {cut : Fin original.orbit.length} {first last : ComponentCache positive rays boundary original cut}
    (same : first = last) (actual : ComponentSourceObservation positive original cut first canonical period) :
    ComponentSourceObservation positive original cut last canonical period := by
  cases same
  exact actual

/-- Component index transport retains the exact original complete source payload. -/
private theorem cast_original_proof {positive : 0 < parameter}
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : BoundaryComponents surface} {original : Component boundary.traversal}
    {cut : Fin original.orbit.length} {first last : ComponentCache positive rays boundary original cut}
    (same : first = last) (actual : ComponentSourceObservation positive original cut first canonical period) :
    HEq (cast same actual) actual := by
  cases same
  rfl

/-- Read the same whole source/anchor/observation tuple across a genuine component-cache identity. -/
theorem cast_original {positive : 0 < parameter}
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : BoundaryComponents surface} {original : Component boundary.traversal}
    {cut : Fin original.orbit.length} {first last : ComponentCache positive rays boundary original cut}
    (same : first = last) (actual : ComponentSourceObservation positive original cut first canonical period) :
    HEq (cast same actual) actual := cast_original_proof same actual

/-- The supplied whole output remains unchanged under exact component-cache transport. -/
private theorem cast_output_proof {positive : 0 < parameter}
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : BoundaryComponents surface} {original : Component boundary.traversal}
    {cut : Fin original.orbit.length} {first last : ComponentCache positive rays boundary original cut}
    (same : first = last) (actual : ComponentSourceObservation positive original cut first canonical period) :
    (cast same actual).observation.output = actual.observation.output := by
  cases same
  rfl

/-- Read the original saved whole output after transporting only its same completed component's index. -/
theorem cast_output {positive : 0 < parameter}
    {rays : VectorData (Direction parameter) owner.boundary.length}
    {boundary : BoundaryComponents surface} {original : Component boundary.traversal}
    {cut : Fin original.orbit.length} {first last : ComponentCache positive rays boundary original cut}
    (same : first = last) (actual : ComponentSourceObservation positive original cut first canonical period) :
    (cast same actual).observation.output = actual.observation.output := cast_output_proof same actual

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.BoundaryCache.ComponentSourceObservation
