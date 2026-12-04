module

public import Purelib.Geometry.Surfaces.Triangulation.Face.Sector
public import Purelib.Geometry.Triangles.Metric.Sector.Observation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Composition
import Purelib.RationalFunctions.Curve.Canonical.Line.Metric
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Geometry.Plane.Metric.Direction
import Purelib.Geometry.Plane.Metric.Bounds
import Purelib.Geometry.Plane.Metric.Turning
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.CertifiedProgram
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic

/-!
# Source units of the same original metric face

Each face keeps its original Gram determinant, cached sectors and three
actual corner observations. Independently scanned metric-image segments
realize those original corners. Genuine product source comparisons make
the three normalized readings one half in their own retained period units;
no common parameter or equality of raw periods is imposed on other faces.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face

open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {index : Fin faceCount} {data : FaceData}

/-- The original selected sector proves the positive determinant of its same retained outgoing and incoming rays. -/
private theorem corner_oriented (face : Face owner index data) (position : Fin 3) :
    0 < positionDeterminant (face.triangle.edgeVectorAt position) (face.triangle.rightVectorAt position) := by
  have oriented := (face.sector position).corner.oriented
  rewrite [(face.sector position).corner.turn_eq, face.sector_left, face.sector_right] at oriented
  exact oriented

/-- Construct the physical affine segment from the same original face's two retained corner rays. -/
@[expose] def cornerSegment (face : Face owner index data) (position : Fin 3) : RationalCurve :=
  let left := face.triangle.edgeVectorAt position
  let right := face.triangle.rightVectorAt position
  Line.segment ⟨left.x, left.y⟩ ⟨right.x, right.y⟩

/-- Construct the actual metric-turn segment from the same original face's two retained corner rays. -/
@[expose] def cornerCurve (face : Face owner index data) (position : Fin 3) : RationalCurve :=
  let left := face.triangle.edgeVectorAt position
  let right := face.triangle.rightVectorAt position
  Line.metricSegment data.form left ⟨left.x, left.y⟩ ⟨right.x, right.y⟩

/-- Independently scan the original corner's actual metric-image segment in its own Gram determinant parameter. -/
def cornerComparison (face : Face owner index data) (position : Fin 3)
    (prepared : Prepared (face.cornerCurve position) 0 1) :
    Path.Winding.Comparison prepared.edge data.form.determinant :=
  Line.metricComparison data.form face.positive (face.triangle.edgeVectorAt position)
    (face.triangle.edgeVectorAt_nonzero position)
    ⟨(face.triangle.edgeVectorAt position).x, (face.triangle.edgeVectorAt position).y⟩
    ⟨(face.triangle.rightVectorAt position).x, (face.triangle.rightVectorAt position).y⟩
    prepared (face.corner_oriented position)

/-- Every independently retained scan of the actual corner image realizes its same original cached face turn. -/
theorem cornerComparison_turn (face : Face owner index data) (position : Fin 3)
    (prepared : Prepared (face.cornerCurve position) 0 1)
    (comparison : Path.Winding.Comparison prepared.edge data.form.determinant) :
    comparison.traversal.turn = face.cornerTurn position := by
  have actual := Line.metric_turn data.form face.positive (face.triangle.edgeVectorAt position)
    (face.triangle.edgeVectorAt_nonzero position)
    ⟨(face.triangle.edgeVectorAt position).x, (face.triangle.edgeVectorAt position).y⟩
    ⟨(face.triangle.rightVectorAt position).x, (face.triangle.rightVectorAt position).y⟩
    prepared comparison (face.triangle.edgeVectorAt_nonzero position)
      (face.triangle.rightVectorAt_nonzero position) (face.corner_oriented position)
  exact actual.trans (congrArg (Lifted.positiveTurn face.positive.2)
    ((face.triangle.directionAt_eq face.positive position).symm.trans (face.direction_eq position).symm))

/-- The same retained corner-image scan starts at its original included positive-real direction. -/
theorem cornerComparison_initial (face : Face owner index data) (position : Fin 3)
    (prepared : Prepared (face.cornerCurve position) 0 1)
    (comparison : Path.Winding.Comparison prepared.edge data.form.determinant) :
    comparison.traversal.initial.direction = Direction.one := by
  have actual := Line.metric_initial_direction data.form face.positive (face.triangle.edgeVectorAt position)
    (face.triangle.edgeVectorAt_nonzero position)
    ⟨(face.triangle.edgeVectorAt position).x, (face.triangle.edgeVectorAt position).y⟩
    ⟨(face.triangle.rightVectorAt position).x, (face.triangle.rightVectorAt position).y⟩
    prepared comparison (face.triangle.edgeVectorAt_nonzero position)
  exact actual.trans (data.form.direction_self face.positive _ (face.triangle.edgeVectorAt_nonzero position))

/-- The original corner-image scan has zero complete positive-cut crossings, derived from its actual included endpoint.

The same independent traversal starts at the positive-real ray and realizes
the original positive corner turn. Its original endpoint/displacement law
therefore derives the scanner count; no count or source relation is supplied.
-/
theorem cornerComparison_crossings (face : Face owner index data) (position : Fin 3)
    (prepared : Prepared (face.cornerCurve position) 0 1)
    (comparison : Path.Winding.Comparison prepared.edge data.form.determinant) :
    comparison.traversal.crossings = 0 := by
  have winding := comparison.traversal.final_winding
  rewrite [face.cornerComparison_initial position prepared comparison] at winding
  change (Lifted.compose (Lifted.zero comparison.traversal.positive) comparison.traversal.turn).winding =
    comparison.traversal.crossings at winding
  rewrite [Lifted.zero_compose, face.cornerComparison_turn position prepared comparison] at winding
  exact winding.symm

/-- The original supplied physical and image derivatives read the same face's metric turning form. -/
theorem corner_eta (face : Face owner index data) (position : Fin 3)
    (prepared : Prepared (face.cornerCurve position) 0 1)
    (original : RationalCurve.Differential (face.cornerSegment position)) (time : Rational) :
    Differential.eta (prepared.position data.form.determinant time)
      (prepared.tangent data.form.determinant time) =
        data.form.turningForm
          ⟨((face.cornerSegment position).point time).re, ((face.cornerSegment position).point time).im⟩
          ⟨(original.tangent time).re, (original.tangent time).im⟩ :=
  Line.metric_eta data.form face.positive (face.triangle.edgeVectorAt position)
    (face.triangle.edgeVectorAt_nonzero position) _ _ prepared original time

/-- The same original face corner gives a strictly positive whole-segment floor in its own Gram-turn image. -/
theorem corner_norm_floor_pos (face : Face owner index data) (position : Fin 3) :
    0 < data.form.quadrance (face.triangle.edgeVectorAt position) *
      data.form.segmentLowerBound (face.triangle.edgeVectorAt position) (face.triangle.rightVectorAt position) :=
  Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_pos_direct
    (data.form.quadrance_pos face.positive _ (face.triangle.edgeVectorAt_nonzero position))
    (data.form.segmentLowerBound_pos face.positive _ _ (face.corner_oriented position).ne')

/-- The actual original corner image has uniform norm bounds from its same retained sector vectors.

The lower bound uses the nonzero oriented corner area and original Gram
identity, so no common-coordinate pivot or successful auxiliary checker is
required. Both bounds concern the supplied image preparation on its actual
closed physical segment and retain the same face, corner and Gram owners.
-/
theorem corner_norm_bounds (face : Face owner index data) (position : Fin 3)
    {initial terminal : Rational} (prepared : Prepared (face.cornerCurve position) initial terminal)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    data.form.quadrance (face.triangle.edgeVectorAt position) *
        data.form.segmentLowerBound (face.triangle.edgeVectorAt position) (face.triangle.rightVectorAt position) ≤
      (prepared.position data.form.determinant time).norm ∧
    (prepared.position data.form.determinant time).norm ≤
      data.form.quadrance (face.triangle.edgeVectorAt position) *
        (data.form.quadrance (face.triangle.edgeVectorAt position) +
          data.form.quadrance (face.triangle.rightVectorAt position)) :=
  Line.metricSegment_norm_bounds data.form face.positive (face.triangle.edgeVectorAt position)
    ⟨(face.triangle.edgeVectorAt position).x, (face.triangle.edgeVectorAt position).y⟩
    ⟨(face.triangle.rightVectorAt position).x, (face.triangle.rightVectorAt position).y⟩ prepared
    (face.corner_oriented position).ne' time inside

variable (face : Face owner index data) {canonical : Diamond.Source data.form.determinant}
  {originalWord : List RefinementProgram}
  {comparison : RefinementProgram.OutputSumComparison originalWord canonical.word}
  {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
  {denominator : Division.Prepared comparison.first}

/-- Three actual source observations retain the same original face's ordered corner parents and its own period units. -/
abbrev CornerSources := DependentVector fun position : Fin 3 =>
  canonical.TurnObservation (face.cornerTurn position) comparison outputs period denominator

/-- Complete the original cached corners once using the supplied heads, period folds and paid denominator. -/
def cornerSources (canonical : Diamond.Source data.form.determinant)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord canonical.word)
    (outputs : VectorData CoherentNamed 4)
    (outputs_original : ∀ entry, outputs entry = (canonical.programs entry).output)
    (period : CoherentNamed × GeometricApproximation) (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (denominator : Division.Prepared comparison.first) :
    face.CornerSources (canonical := canonical) (comparison := comparison) (outputs := outputs)
      (period := period) (denominator := denominator) :=
  DependentVector.ofFn fun position => canonical.observeTurn (face.cornerTurn position)
    comparison outputs outputs_original period period_output period_geometric denominator

/-- The same three original face corners retain their actual signed views beside the completed source observations. -/
abbrev SectorSources := DependentVector fun position : Fin 3 =>
  Metric.Sector.Observation face.positive (face.sector position)
    canonical comparison outputs period denominator

/-- Adopt the completed original corner bank and read each cached face direction once into its signed sector view.

Every source observation, quotient and period remains the supplied value.
The original face sector law certifies provenance; no corner normalizer,
program, preparation or source observer is run again.
-/
def sectorSources (bank : face.CornerSources (canonical := canonical) (comparison := comparison)
    (outputs := outputs) (period := period) (denominator := denominator)) :
    face.SectorSources (canonical := canonical) (comparison := comparison)
      (outputs := outputs) (period := period) (denominator := denominator) :=
  DependentVector.ofFn fun position => Metric.Sector.Observation.ofTurn
    (face.cornerTurn position) (bank.get position) (face.sector_lifted position).symm

/-- Each adopted original sector retains the exact face corner's complete signed turn. -/
theorem sectorSources_turn (bank : face.CornerSources (canonical := canonical) (comparison := comparison)
    (outputs := outputs) (period := period) (denominator := denominator)) (position : Fin 3) :
    ((face.sectorSources bank).get position).turn = face.cornerTurn position := by
  dsimp only [sectorSources]
  rewrite [DependentVector.ofFn_get]
  exact (Metric.Sector.Observation.ofTurn_original (face.cornerTurn position) (bank.get position)
    (face.sector_lifted position).symm).1

/-- Each adopted sector retains the same complete original source observation, including its indexed paid quotient. -/
theorem sectorSources_source (bank : face.CornerSources (canonical := canonical) (comparison := comparison)
    (outputs := outputs) (period := period) (denominator := denominator)) (position : Fin 3) :
    HEq ((face.sectorSources bank).get position).source (bank.get position) := by
  dsimp only [sectorSources]
  rewrite [DependentVector.ofFn_get]
  exact (Metric.Sector.Observation.ofTurn_original (face.cornerTurn position) (bank.get position)
    (face.sector_lifted position).symm).2.1

/-- Each adopted sector reads the same completed original face-corner source value. -/
theorem sectorSources_reading (bank : face.CornerSources (canonical := canonical) (comparison := comparison)
    (outputs := outputs) (period := period) (denominator := denominator)) (position : Fin 3) :
    ((face.sectorSources bank).get position).source.reading = (bank.get position).reading := by
  dsimp only [sectorSources]
  rewrite [DependentVector.ofFn_get]
  exact (Metric.Sector.Observation.ofTurn_original (face.cornerTurn position) (bank.get position)
    (face.sector_lifted position).symm).2.2

namespace CornerSources

/-- Adopt the actual completed sector observations at their same original face-corner turn indices.

Each supplied observation and paid quotient is retained by the original
exact turn-index cast. Only the finite view spine is materialized; no
source program, observer, normalized direction or quotient is rebuilt.
-/
def ofSectors (bank : face.SectorSources (canonical := canonical) (comparison := comparison)
    (outputs := outputs) (period := period) (denominator := denominator)) :
    face.CornerSources (canonical := canonical) (comparison := comparison)
      (outputs := outputs) (period := period) (denominator := denominator) :=
  DependentVector.ofFn fun position =>
    let actual := bank.get position
    actual.source.cast (actual.turn_eq.trans (face.sector_lifted position))

/-- Every adopted original corner retains the same complete sector-source observation and paid quotient. -/
theorem ofSectors_original (bank : face.SectorSources (canonical := canonical) (comparison := comparison)
    (outputs := outputs) (period := period) (denominator := denominator)) (position : Fin 3) :
    HEq ((ofSectors face bank).get position) (bank.get position).source := by
  dsimp only [ofSectors]
  rewrite [DependentVector.ofFn_get]
  exact (bank.get position).source.cast_original _

/-- Each adopted face-corner reading is the same original sector-source reading. -/
theorem ofSectors_reading (bank : face.SectorSources (canonical := canonical) (comparison := comparison)
    (outputs := outputs) (period := period) (denominator := denominator)) (position : Fin 3) :
    ((ofSectors face bank).get position).reading = (bank.get position).source.reading := by
  dsimp only [ofSectors]
  rewrite [DependentVector.ofFn_get]
  exact (bank.get position).source.cast_reading _

end CornerSources

/-- Each canonical prefix endpoint reads the same original cached face direction without new normalization. -/
theorem cornerSources_point (bank : face.CornerSources (canonical := canonical) (comparison := comparison)
    (outputs := outputs) (period := period) (denominator := denominator)) (position : Fin 3) :
    (canonical.curves (bank.get position).arc.quadrant).point (bank.get position).arc.time =
      ⟨(face.directions position).value.re, (face.directions position).value.im⟩ :=
  (bank.get position).arc.point_eq

/-- Two actual intermediate products and their source reading retain the three original face observations.

The reading equation records the original corner order. Its comparison is
derived from actual product paths and the original triangle dissection;
it is not a desired source-balance premise.
-/
abbrev TriangleSources (bank : face.CornerSources (canonical := canonical) (comparison := comparison)
    (outputs := outputs) (period := period) (denominator := denominator)) :=
  (_joined : canonical.TurnObservation (Lifted.compose (face.cornerTurn 0) (face.cornerTurn 1))
    comparison outputs period denominator) ×
  (_total : canonical.TurnObservation
    (Lifted.compose (Lifted.compose (face.cornerTurn 0) (face.cornerTurn 1)) (face.cornerTurn 2))
    comparison outputs period denominator) ×
  (reading : CoherentNamed) ×
  { _meaning : NamedEquivalent reading.name (CoherentNamed.Coherence.exact (1 / 2)).name //
    reading = CoherentNamed.add (CoherentNamed.add (bank.get 0).reading (bank.get 1).reading) (bank.get 2).reading }

/-- Derive one half of the same face's normalized source unit through its actual two geometric corner products. -/
def triangleSources
    (bank : face.CornerSources (canonical := canonical) (comparison := comparison)
      (outputs := outputs) (period := period) (denominator := denominator))
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, data.form.determinant⟩)
    (quarters : DependentVector fun entry : Fin 4 =>
      Path.Winding.Comparison (canonical.preparations.get entry).edge data.form.determinant)
    (periodProgram : CertifiedProgram.Program Diamond.Source.periodOperations)
    (period_original : periodProgram = canonical.periodProgram)
    (full : canonical.TurnObservation (Lifted.integerTurns canonical.positive 1)
      comparison outputs period denominator) : face.TriangleSources bank := by
  let joinedTurn := Lifted.compose (face.cornerTurn 0) (face.cornerTurn 1)
  let joined := canonical.observeTurn joinedTurn comparison outputs (bank.get 0).outputs_eq
    period (bank.get 0).period_output_eq (bank.get 0).period_geometric_eq denominator
  let totalTurn := Lifted.compose joinedTurn (face.cornerTurn 2)
  let total := canonical.observeTurn totalTurn comparison outputs (bank.get 0).outputs_eq
    period (bank.get 0).period_output_eq (bank.get 0).period_geometric_eq denominator
  let leftReading := CoherentNamed.add (bank.get 0).reading (bank.get 1).reading
  let reading := CoherentNamed.add leftReading (bank.get 2).reading
  let first := (Diamond.Source.TurnObservation.composeFromQuarters (bank.get 0) (bank.get 1) joined
    form diagonal quarters periodProgram period_original).2
  let next := (Diamond.Source.TurnObservation.composeFromQuarters joined (bank.get 2) total
    form diagonal quarters periodProgram period_original).2
  let half := total.cast face.cornerTurns_halfTurn
  let halfMeaning := Diamond.Source.TurnObservation.half_reading form diagonal quarters periodProgram
    period_original half full
  have actualHalf : NamedEquivalent total.reading.name (CoherentNamed.Coherence.exact (1 / 2)).name :=
    Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent value.name
      (CoherentNamed.Coherence.exact (1 / 2)).name) halfMeaning (total.cast_reading face.cornerTurns_halfTurn)
  let meaning := (coherentAdd_respects leftReading joined.reading (bank.get 2).reading (bank.get 2).reading first
    (NamedEquivalent.refl (bank.get 2).reading.name)).trans (next.trans actualHalf)
  exact ⟨joined, total, reading, ⟨meaning, rfl⟩⟩

namespace TriangleSources

variable {face : Face owner index data}
  {bank : face.CornerSources (canonical := canonical) (comparison := comparison)
    (outputs := outputs) (period := period) (denominator := denominator)}

/-- Read the same actual first intermediate product observation without reconstructing its source. -/
@[expose] def joined (actual : face.TriangleSources bank) := actual.1

/-- Read the same actual completed three-corner product observation. -/
@[expose] def total (actual : face.TriangleSources bank) := actual.2.1

/-- Read the retained ordered sum of the three original corner source readings. -/
@[expose] def reading (actual : face.TriangleSources bank) := actual.2.2.1

/-- The retained scalar reading adds the three same original source observations in their cyclic face order. -/
theorem reading_eq (actual : face.TriangleSources bank) :
    actual.reading = CoherentNamed.add (CoherentNamed.add (bank.get 0).reading (bank.get 1).reading)
      (bank.get 2).reading := actual.2.2.2.property

/-- The actual ordered three-corner source reading is one half in this original face's own period units. -/
def half_unit (actual : face.TriangleSources bank) :
    NamedEquivalent actual.reading.name (CoherentNamed.Coherence.exact (1 / 2)).name := actual.2.2.2.val

end TriangleSources

end Purelib.Geometry.Surfaces.Triangulation.Face

end
