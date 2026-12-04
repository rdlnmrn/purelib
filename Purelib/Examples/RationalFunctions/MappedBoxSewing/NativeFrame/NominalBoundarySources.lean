module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.PerimeterGeometryTurns
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationStripsRawReadings
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationRawReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.NominalBoundaryPhysicalReadings

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationFilling

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Perimeter
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.NominalBoundary

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.BoundaryWord

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Crossings

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

public import Purelib.Topology.Surface.Triangulation.Boundary.Components
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Contraction
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source.Path
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Topology.Surface.Triangulation.Boundary
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Holonomy
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.Path
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Topology.Surface.Triangulation.Edge
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Perimeter

open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Traces.Sources.Chords

/-- The same native ten-word full lift is the independently constructed original surface Euler path turn.

Actual raw side and corner restrictions derive the reference correspondence.
The original two-face, six-corner enumeration and ordered boundary incidence
supply the independent Euler path; no target integer or source equality is
an input to this geometric comparison.
-/
private theorem independent_euler_turn : whole.2.turn = eulerPath.original.turn :=
  whole_raw_native.trans (Interpolation.raw_reference_turn.trans exterior_reference_turn)

/-- The two independently retained original scanners have the same derived full integer after genuine closure. -/
public theorem independent_euler_crossings : whole.2.crossings = eulerPath.original.crossings :=
  (congrArg Lifted.winding (whole_integer_turn.symm.trans independent_euler_turn)).trans
    ((congrArg Lifted.winding euler_turn).trans euler_crossings.symm)

/-- The same completed native source controller reads the independent Euler scan in the original canonical period.

The integer relation is derived from the actual full-curve restriction,
phase and closed-path geometry. All source programmes, independent scans,
complete anchor tuples, heads and the saved period fold remain their
original owners; this does not identify a separate nominal programme bank.
-/
private def independent_euler_source : NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (eulerPath.original.crossings : Canonical))
      Anchors.canonicalFolds.1).name :=
  Eq.ndrec (motive := fun count : Int => NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) Anchors.canonicalFolds.1).name)
      source_period independent_euler_crossings

end Jacobian.Boundary.SurfaceReference.NativeFrame.Perimeter

namespace Jacobian.Boundary.SurfaceReference.NativeFrame.NominalBoundary

open Jacobian.Boundary.PhysicalSources
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Plane (Point)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling (BoundaryCache)
open Traces.Sources.Chords
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → RefinementSources
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The retained nominal component begins at the same original native first scanner phase. -/
private theorem source_phase : rays (ComponentSources.component.orbit.node ComponentSources.cut) =
    (Scans.scans.get 0).traversal.initial.direction := by
  apply (congrArg (fun cell => rays cell) ComponentSources.cut_node).trans
  apply Direction.ext
  have retained := ray_factor (ComponentSources.cell 2)
  have native := Endpoints.initial_value 0
  rewrite [Endpoints.point_value] at native
  apply retained.trans
  rewrite [phase_value, base_matrix_value]
  exact (by decide :
    (let occurrence := Quadrilateral.surface.incidence.corner (.boundary (ComponentSources.cell 2))
     let outgoing := Point.Vector.transform
       (⟨1, 0, 0, 2⟩ : Matrix2 Rational)
       (Point.Vector.displacement
         (positions occurrence.vertex) (positions occurrence.next.vertex))
     Direction.normalizedPair
       ((if occurrence.face.val = 0 then (⟨1, -2⟩ : Pair Rational 1) else ⟨1, 0⟩) *
         (⟨outgoing.x, outgoing.y⟩ : Pair Rational 1))) =
      Direction.normalizedPair (⟨1, 0⟩ : Pair Rational 1)).trans native.symm

/-- The same genuine seam-loop base keeps the actual nominal component phase without another endpoint preparation. -/
public theorem source_base : BoundaryWord.loopBase =
    rays (ComponentSources.component.orbit.node ComponentSources.cut) :=
  BoundaryWord.terminal.trans (BoundaryWord.initial_phase.trans source_phase.symm)

/-- Reindex the same complete original loop anchor at the genuine component endpoint. -/
@[expose] public def sourceAnchor : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds
    (rays (ComponentSources.component.orbit.node ComponentSources.cut)) :=
  BoundaryWord.loopAnchor.cast source_base

/-- Build the genuinely missing nominal source tree and observation once on the same saved component and anchor. -/
@[expose] public def sourceObserved : BoundaryCache.ComponentSourceObservation common.positive
    ComponentSources.component ComponentSources.cut component Anchors.canonical Anchors.canonicalFolds :=
  BoundaryCache.componentSourceObservationOfAnchor common.positive ComponentSources.component
    ComponentSources.cut component Anchors.canonical Anchors.canonicalFolds Anchors.canonicalOutput_original rfl
    Anchors.canonicalHeads Anchors.canonicalHead_original sourceAnchor

/-- The original producer retains that same complete supplied source anchor. -/
public theorem source_anchor : sourceObserved.1 = sourceAnchor :=
  BoundaryCache.componentSourceObservationOfAnchor_anchor common.positive ComponentSources.component
    ComponentSources.cut component Anchors.canonical Anchors.canonicalFolds Anchors.canonicalOutput_original rfl
    Anchors.canonicalHeads Anchors.canonicalHead_original sourceAnchor

/-- Read the same original component source observation at its independent retained scanner count. -/
private def source_reading := BoundaryCache.componentSourceReading common.positive ComponentSources.component
  ComponentSources.cut component sourceObserved

/-- The same completed developed seam loop is reindexed at the original nominal component base. -/
@[expose] public def developedPath : Refinement common.positive
    (rays (ComponentSources.component.orbit.node ComponentSources.cut))
    (rays (ComponentSources.component.orbit.node ComponentSources.cut)) BoundaryWord.loopPoints :=
  BoundaryWord.loop.cast source_base source_base

/-- Reindex the same developed signed source tree without constructing another programme or endpoint. -/
@[expose]
public def developedSources := RefinementSources.cast source_base source_base BoundaryWord.loop BoundaryWord.sources

/-- Retain the completed developed whole observation through both genuine endpoint transports. -/
@[expose] public def developedObserved : RefinementSources.Observation (canonical := Anchors.canonical)
    (period := Anchors.canonicalFolds) (negative := false) developedPath developedSources :=
  BoundaryWord.observed.cast source_base source_base BoundaryWord.loop

/-- The transported developed source output is the same previously completed signed whole fold. -/
private theorem developed_output : developedObserved.output = BoundaryWord.observed.output :=
  BoundaryWord.observed.cast_output source_base source_base BoundaryWord.loop

/-- The same original developed full lift retains the complete actual signed seam displacement. -/
private theorem developed_path_turn : developedPath.turn = BoundaryWord.component.2.1.displacement BoundaryWord.arcs :=
  (Refinement.turn_cast source_base source_base BoundaryWord.loop).trans BoundaryWord.loop_component_turn

/-- Adopt both genuine completed source interpretations with their exact shared original endpoint cache. -/
@[expose]
public def paired : RefinementSources.Pair Anchors.canonical Anchors.canonicalFolds component.2.2 developedPath := by
  have adopt (actual : BoundaryCache.ComponentSourceObservation common.positive ComponentSources.component
      ComponentSources.cut component Anchors.canonical Anchors.canonicalFolds) (same : actual.1 = sourceAnchor) :
      RefinementSources.Pair Anchors.canonical Anchors.canonicalFolds component.2.2 developedPath := by
    rcases actual with ⟨anchor, sources, observed⟩
    change anchor = sourceAnchor at same
    cases same
    exact ⟨sourceAnchor, sourceAnchor, sources, developedSources, observed, developedObserved⟩
  exact adopt sourceObserved source_anchor

/-- Genuine closed path geometry derives the actual paired scanner difference from the same native ten occurrences. -/
public theorem paired_crossings : paired.crossings = Perimeter.whole.2.crossings := by
  have nominalClosed : component.2.2.turn = Lifted.integerTurns common.positive component.2.2.crossings :=
    Lifted.compose_left_cancel
      (Lifted.positiveTurn common.positive (rays (ComponentSources.component.orbit.node ComponentSources.cut)))
      _ _ component.2.2.branch_eq
  have developedClosed : developedPath.turn = Lifted.integerTurns common.positive developedPath.crossings :=
    Lifted.compose_left_cancel
      (Lifted.positiveTurn common.positive (rays (ComponentSources.component.orbit.node ComponentSources.cut)))
      _ _ developedPath.branch_eq
  have geometric := native_nominal_residual.trans
    (congrArg (Lifted.compose component.2.2.turn) (congrArg Lifted.inverse developed_path_turn.symm))
  rewrite [nominalClosed, developedClosed, Lifted.inverse_integerTurns, Lifted.integerTurns_compose] at geometric
  have counted : Perimeter.whole.2.crossings = component.2.2.crossings - developedPath.crossings :=
    congrArg Lifted.winding (Perimeter.whole_integer_turn.symm.trans geometric)
  exact paired.crossings_original.trans counted.symm

/-- The actual nominal-minus-developed saved source fold reads its derived independent native scanner count. -/
@[expose] public def source_difference : NamedEquivalent paired.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (Perimeter.whole.2.crossings : Canonical))
      Anchors.canonicalFolds.1).name :=
  paired.reading_ofCount Perimeter.whole.2.crossings paired_crossings

/-- The same completed native whole source equals the genuine nominal component source minus its developed seam source.

Both independent original path scanners determine their own signed period
coefficients. The full nominal/developed lift map derives their difference,
and both source controllers retain the same complete transported endpoint
anchor. Neither a desired output relation nor a zero correction is supplied.
-/
@[expose] public def native_source_difference : NamedEquivalent Perimeter.output.name paired.output.name :=
  Perimeter.source_period.trans source_difference.symm

open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam (Filling)
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling (LinkCache)

/-- Each original rectangle vertex has its genuine checked open link. -/
private theorem vertex_open (vertex : Fin 4) : (Quadrilateral.orders vertex).closed = false := by
  refine Fin.cases ?_ (fun vertex => Fin.cases ?_ (fun vertex => Fin.cases ?_
    (fun vertex => Fin.cases ?_ (fun vertex => Fin.elim0 vertex) vertex) vertex) vertex) vertex
  all_goals decide

/-- Read the incoming original boundary cell at the same checked vertex. -/
private def vertexCell (vertex : Fin 4) :=
  Quadrilateral.surface.incomingBoundary ⟨vertex, vertex_open vertex⟩

/-- Reindex the same complete boundary cache only through its actual incoming-cell incidence. -/
private def vertexCache (vertex : Fin 4) :
    BoundaryCache Crossings.bank vertex (vertex_open vertex) :=
  Eq.ndrec (motive := fun actual : Quadrilateral.surface.BoundaryVertex =>
    BoundaryCache Crossings.bank actual.val actual.property) (cached (vertexCell vertex))
      (Quadrilateral.surface.boundaryFinish_incoming ⟨vertex, vertex_open vertex⟩)

/-- Retain the four original link-cache branches while building only their missing joined refinements. -/
public def links : DependentVector (Filling.LinkCache Crossings.bank) :=
  DependentVector.ofFn fun vertex =>
    LinkCache.ofBoundaryCache Crossings.bank vertex (vertex_open vertex) (vertexCache vertex)

/-- Construct only absent source interpretations on those same original unrebased open-link paths. -/
public def linkSources : Filling.LinkSources links BoundaryWord.arcs Anchors.canonical Anchors.canonicalFolds :=
  Filling.linkSourceObservations links BoundaryWord.arcs Anchors.canonical Anchors.canonicalFolds
    Anchors.canonicalOutput_original rfl Anchors.canonicalHeads Anchors.canonicalHead_original

/-- The actual first native scan begins at the original target-one reference ray. -/
private theorem loop_one : BoundaryWord.loopBase = (Direction.one : Direction 1) := by
  apply BoundaryWord.terminal.trans (BoundaryWord.initial_phase.trans ?_)
  apply Direction.ext
  have actual := Endpoints.initial_value 0
  rewrite [Endpoints.point_value] at actual
  exact actual.trans (by decide : Direction.normalizedPair (⟨1, 0⟩ : Purelib.Algebra.Quadratic.Pair Rational 1) =
    (Direction.one : Direction 1).value)

/-- Transport the retained target-one Euler path through its actual original expression equation. -/
public def eulerAtExpression : Refinement.TurnPath common.positive Direction.one
    (reference.expression.evaluate common) :=
  Eq.mp (congrArg (fun value => Refinement.TurnPath common.positive Direction.one
    (value.evaluate common)) reference.expression_eq.symm) eulerPath

/-- The same target-one path preserves its genuine original expression-path constructor equation. -/
public theorem euler_expression_original :
    eulerAtExpression = Expression.path common reference.expression Direction.one := by
  have retained (first last : Expression reference.realization.bank) (same : first = last)
      (path : Refinement.TurnPath common.positive Direction.one (last.evaluate common))
      (original : path = Expression.path common last Direction.one) :
      Eq.mp (congrArg (fun value => Refinement.TurnPath common.positive Direction.one
        (value.evaluate common)) same.symm) path = Expression.path common first Direction.one := by
    cases same
    exact original
  exact retained reference.expression _ reference.expression_eq eulerPath euler_path_original

/-- The original reference tuple adopts the same retained expression and target-one Euler path. -/
@[expose] public def eulerReference : Expression.Source.Reference common :=
  ⟨reference.expression, eulerAtExpression, reference.expression_eq, euler_expression_original⟩

/-- The complete original seam-loop anchor is reused at the actual target-one reference ray. -/
public def eulerAnchor : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds Direction.one :=
  BoundaryWord.loopAnchor.cast loop_one

/-- Produce only missing Euler source data around that same independent path and complete original anchor. -/
@[expose] public def eulerObserved : Expression.Source.Reference.Observation eulerReference reference.enumeration
    Anchors.canonical Anchors.canonicalFolds :=
  eulerReference.observeOfAnchor reference.enumeration Anchors.canonical Anchors.canonicalFolds
    Anchors.canonicalOutput_original rfl Anchors.canonicalHeads Anchors.canonicalHead_original eulerAnchor

/-- Reindex the same nonempty nominal component only at its genuine component position. -/
public def nominalAt (index : Fin ComponentSources.boundary.decomposition.components.length) :
    BoundaryCache.ComponentCache common.positive rays ComponentSources.boundary
      (ComponentSources.boundary.component index)
      ⟨0, (ComponentSources.boundary.component index).orbit.positive⟩ := by
  cases ComponentSources.index_zero index
  exact component

/-- The original component bank stores the same completed nominal component without replaying its fold. -/
@[expose] public def nominalComponents : BoundaryCache.Components common.positive rays ComponentSources.boundary :=
  DependentVector.ofFn nominalAt

/-- Actual checked component indices prove the complete original supplied-row component-bank equation. -/
private theorem nominal_original : nominalComponents = BoundaryCache.components common.positive rays
    ComponentSources.boundary (BoundaryCache.rows cached rays ray_original corners
      (BoundaryCache.seamCoordinates cached BoundaryWord.arcs)) := by
  apply DependentVector.ext
  intro index
  dsimp only [nominalComponents]
  rewrite [DependentVector.ofFn_get, BoundaryCache.components_get]
  cases ComponentSources.index_zero index
  rfl

/-- The same complete nominal source tuple follows only its original bounded component index. -/
public def nominalObservedAt (index : Fin ComponentSources.boundary.decomposition.components.length) :
    BoundaryCache.ComponentSourceObservation common.positive (ComponentSources.boundary.component index)
      ⟨0, (ComponentSources.boundary.component index).orbit.positive⟩ (nominalAt index)
      Anchors.canonical Anchors.canonicalFolds := by
  cases ComponentSources.index_zero index
  exact sourceObserved

/-- Retain the completed nominal source observation through the same stored component-bank lookup. -/
@[expose] public def nominalSources : BoundaryCache.ComponentSources common.positive nominalComponents
    Anchors.canonical Anchors.canonicalFolds :=
  DependentVector.ofFn fun index =>
    BoundaryCache.ComponentSourceObservation.cast (DependentVector.ofFn_get nominalAt index).symm
      (nominalObservedAt index)

/-- The retained nominal component bank reads the identical original complete source-output head. -/
public theorem nominal_head :
    (nominalSources.get ⟨0, by rewrite [ComponentSources.boundary_count]; decide⟩).2.2.output =
      sourceObserved.2.2.output := by
  dsimp only [nominalSources]
  rewrite [DependentVector.ofFn_get]
  apply (BoundaryCache.ComponentSourceObservation.cast_output _ _).trans
  rfl

/-- The existing original source balance consumes the actual nominal, link and independent Euler source banks. -/
@[expose] public def balance := Filling.sourceBalance links linkSources nominalComponents nominalSources
  eulerReference reference.enumeration eulerObserved

/-- Both missing canonical and filled interior whole folds retain their actual original vertex occurrence word. -/
@[expose] public def interiorFolds := Filling.interiorSourceFolds links linkSources

/-- The same actual correction fold compares with the retained canonical-minus-filled interior outputs. -/
@[expose] public def interior_difference := Filling.sourceFolds_interior_difference links linkSources
  nominalComponents nominalSources balance.1 interiorFolds.1 interiorFolds.2.1
    interiorFolds.2.2.1 interiorFolds.2.2.2

/-- The actual source residual retains the full developed seam minus canonical-interior lift. -/
private theorem residual_turn :
    Lifted.compose
      (Lifted.sum common.positive (fun original =>
        (Seam.Transport.boundaryComponent Crossings.bank ComponentSources.boundary original
          ⟨0, original.orbit.positive⟩ BoundaryWord.rows).2.1.displacement BoundaryWord.arcs)
        ComponentSources.boundary.decomposition.components)
      (Lifted.sum common.positive (fun vertex => (links.get vertex).correctedTurn (linkSources.get vertex))
        Quadrilateral.surface.interiorVertices).inverse =
      Lifted.integerTurns common.positive
        (Filling.physicalSourceResidual links linkSources nominalComponents nominalSources) :=
  Filling.physicalSourceResidual_turn links linkSources
    cached rays ray_original corners BoundaryWord.rows row_original ComponentSources.boundary reference.enumeration
      nominalComponents nominal_original nominalSources

/-- The same produced residual output has its actual computed signed period coefficient. -/
private def balance_reading := balance.reading

end Jacobian.Boundary.SurfaceReference.NativeFrame.NominalBoundary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
