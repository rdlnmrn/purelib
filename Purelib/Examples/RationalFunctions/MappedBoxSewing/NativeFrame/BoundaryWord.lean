module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Crossings

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Data.Int.Arithmetic
public import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
public import Purelib.Topology.Surface.Triangulation.Boundary
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Holonomy
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
public import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.List.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Data.List.Path
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence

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
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.BoundaryWord

open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Jacobian.Boundary.PhysicalSources

/-- The exact checked open-link path family retains each actual original boundary-finish vertex. -/
@[expose] public def PathAt (cell : Fin Quadrilateral.disk.boundary.length) : Type :=
  Incidence.Path Quadrilateral.surface.incidence
    (Quadrilateral.surface.links (Quadrilateral.surface.boundaryFinish cell).val).first
    (Quadrilateral.surface.links (Quadrilateral.surface.boundaryFinish cell).val).last

/-- Materialize the missing original checked corner paths once without replacing their retained topology. -/
@[expose] public def paths : DependentVector PathAt := .ofFn fun cell =>
  (Quadrilateral.surface.links (Quadrilateral.surface.boundaryFinish cell).val).path

/-- Every retained path has its exact original checked-link constructor equation. -/
public theorem path_original (cell : Fin Quadrilateral.disk.boundary.length) : paths.get cell =
    (Quadrilateral.surface.links (Quadrilateral.surface.boundaryFinish cell).val).path :=
  DependentVector.ofFn_get _ cell

/-- Read each ordered seam word once from those same original retained corner-path occurrences. -/
@[expose] public def words : DependentVector fun cell : Fin Quadrilateral.disk.boundary.length =>
    Seam.Word common (Quadrilateral.surface.links (Quadrilateral.surface.boundaryFinish cell).val).first.face
      (Quadrilateral.surface.links (Quadrilateral.surface.boundaryFinish cell).val).last.face :=
  .ofFn fun cell => Seam.Word.ofPath (common := common) (paths.get cell)

/-- The retained row word is the original ordered seam interpretation of its actual stored path. -/
public theorem word_original (cell : Fin Quadrilateral.disk.boundary.length) : words.get cell =
    Seam.Word.ofPath (common := common) (paths.get cell) := DependentVector.ofFn_get _ cell

/-- Compute the genuinely missing original per-row matrix transports once on the same cached seam bank. -/
@[expose] public def transports : DependentVector fun cell : Fin Quadrilateral.disk.boundary.length =>
    Seam.Transport Crossings.bank (words.get cell) :=
  .ofFn fun cell => Seam.Transport.ofWord Crossings.bank (words.get cell)

/-- The exact original row type keeps the retained bank, actual bounded cell and checked successor. -/
@[expose] public def Row (cell : Fin Quadrilateral.disk.boundary.length) : Type :=
  Seam.Transport.BoundaryStep Crossings.bank cell (Quadrilateral.surface.nextBoundary cell)

/-- Adopt each actual original word and complete transport at its genuine checked boundary successor. -/
@[expose] public def rows : DependentVector Row :=
  .ofFn fun cell => Seam.Transport.boundaryLink Crossings.bank cell (words.get cell) (transports.get cell)

/-- Each retained original boundary row adopts the same saved complete word and transport. -/
public theorem row_original (cell : Fin Quadrilateral.disk.boundary.length) : rows.get cell =
    Seam.Transport.boundaryLink Crossings.bank cell (words.get cell) (transports.get cell) :=
  DependentVector.ofFn_get _ cell

/-- The original nonempty boundary component adopts the same old traversal, inverse, cut and component cache. -/
@[expose] public def component := Seam.Transport.boundaryComponent Crossings.bank
  ComponentSources.boundary ComponentSources.component ComponentSources.cut rows

/-- The actual bounded diagonal index is retained through the original internal-cell count equation. -/
@[expose] public def seamCell : Fin Quadrilateral.disk.internalEdges.length :=
  ⟨0, Quadrilateral.cell_counts.2.symm ▸ (by decide : 0 < 1)⟩

/-- The original checked link paths retain their signed crossing occurrences in physical side order. -/
private theorem path_crossings (side : Fin 4) :
    (Quadrilateral.surface.links (Quadrilateral.surface.boundaryFinish (boundaryCells.get side)).val).path.crossings =
      (VectorData.cons ([] : List (Fin Quadrilateral.disk.internalEdges.length × Bool))
        (.cons [(seamCell, true)] (.cons [] (.cons [(seamCell, false)] .nil)))).get side := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- Every saved boundary row keeps precisely its original checked path's signed crossing word. -/
private theorem row_path_crossings (cell : Fin Quadrilateral.disk.boundary.length) :
    (rows.get cell).1.crossings =
      (Quadrilateral.surface.links (Quadrilateral.surface.boundaryFinish cell).val).path.crossings := by
  have adopted := (congrArg (fun actual : Row cell => actual.1.crossings) (row_original cell)).trans
    (Seam.Transport.boundaryLink_crossings (common := common) Crossings.bank cell
      (words.get cell) (transports.get cell))
  have word := congrArg (fun actual => actual.crossings) (word_original cell)
  have path := congrArg (fun actual => actual.crossings) (path_original cell)
  exact adopted.trans (word.trans ((Seam.Word.ofPath_crossings (common := common) (paths.get cell)).trans path))

/-- The actual physical-side row inventory reads the original retained signed seam occurrences. -/
private theorem row_crossings (side : Fin 4) :
    (rows.get (boundaryCells.get side)).1.crossings =
      (VectorData.cons ([] : List (Fin Quadrilateral.disk.internalEdges.length × Bool))
        (.cons [(seamCell, true)] (.cons [] (.cons [(seamCell, false)] .nil)))).get side :=
  (row_path_crossings (boundaryCells.get side)).trans (path_crossings side)

/-- Every stored cell remains exactly the physical-side boundary index selected by the original occurrence order. -/
public theorem cell_side (side : Fin 4) :
    ComponentSources.cell (if side.val = 0 then 2 else if side.val = 1 then 3
      else if side.val = 2 then 0 else 1) = boundaryCells.get side := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- The actual component's ordered signed seam word is derived from the same retained traversal and original rows. -/
private theorem component_crossings : component.2.1.crossings = [(seamCell, true), (seamCell, false)] := by
  let read := fun cell : Fin Quadrilateral.disk.boundary.length => (rows.get cell).1.crossings
  have total := Seam.Transport.boundaryComponent_crossings Crossings.bank
    ComponentSources.boundary ComponentSources.component ComponentSources.cut rows
  have path := Seam.Transport.boundaryComponent_path Crossings.bank
    ComponentSources.boundary ComponentSources.component ComponentSources.cut rows
  have readPath := congrArg (fun actual => actual.readSteps (fun row => row.1.crossings)) path
  have ordered := Seam.Transport.boundaryPath_crossings Crossings.bank
    ComponentSources.boundary ComponentSources.component ComponentSources.cut rows
  have arranged := (Purelib.Data.List.Map.map_map read ComponentSources.boundary.traversal.backward
      ComponentSources.after).symm.trans
    (congrArg (List.map read) ComponentSources.source_order)
  apply total.trans
  apply (congrArg List.flatten (readPath.trans ordered)).trans
  apply (congrArg List.flatten arranged).trans
  change (read (ComponentSources.cell 2) ++ (read (ComponentSources.cell 3) ++
    (read (ComponentSources.cell 0) ++ (read (ComponentSources.cell 1) ++ [])))) = _
  have zero := (congrArg read (cell_side 0)).trans (row_crossings 0)
  have one := (congrArg read (cell_side 1)).trans (row_crossings 1)
  have two := (congrArg read (cell_side 2)).trans (row_crossings 2)
  have three := (congrArg read (cell_side 3)).trans (row_crossings 3)
  change read (ComponentSources.cell 2) = [] at zero
  change read (ComponentSources.cell 3) = [(seamCell, true)] at one
  change read (ComponentSources.cell 0) = [] at two
  change read (ComponentSources.cell 1) = [(seamCell, false)] at three
  rewrite [zero, one, two, three]
  rfl

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)

/-- Materialize the missing genuine forward phase arc once on the same original seam bank. -/
@[expose] public def arcs : Crossings.bank.Arcs := Seam.Bank.Arcs.ofBank Crossings.bank

/-- Read the same original physical side-zero source vector without reconstructing an endpoint or curve. -/
@[expose] public def vector : Point Rational := sourceVelocities.get 0

/-- The actual retained source vector has its independently supplied nonzero coordinate evidence. -/
public theorem vector_nonzero : vector ≠ ⟨0, 0⟩ := Crossings.velocity_nonzero 0

/-- Retain the missing actual inverse image under that same original cached seam map once. -/
@[expose] public def before : Point Rational := Point.Vector.transform (Crossings.bank.map seamCell true).matrix vector

/-- Original invertibility proves the actual retained inverse-image vector is nonzero. -/
public theorem before_nonzero : before ≠ ⟨0, 0⟩ :=
  Point.Vector.transform_nonzero (Crossings.bank.map seamCell true) vector vector_nonzero

/-- Read the original starting face ray of the true reverse-then-forward seam occurrence pair. -/
@[expose] public def first : Direction (1 : Rational) := Seam.cellRay common seamCell true vector vector_nonzero

/-- Read its true intermediate original face ray on the same actual inverse-image vector. -/
@[expose] public def middle : Direction (1 : Rational) := Seam.cellRay common seamCell false before before_nonzero

/-- Independently realize the missing shifted forward arc once and retain its full original scanner chain. -/
@[expose] public def forward : CoordinateRealization common.positive id middle (arcs.forward.get seamCell).entries :=
  (arcs.forward.get seamCell).realize middle

/-- Compute the original reversal once from that exact retained forward scanner chain. -/
public def backwards : CoordinateRealization.Reversed forward := forward.chain.reverse

/-- The actual reverse cache retains the complete original forward chain as its parent. -/
private theorem backwards_original : backwards.original = forward.chain := rfl

/-- The original forward phase arc ends at the actual starting ray after the genuine cached inverse pair cancels. -/
public theorem terminal : forward.terminal = first := by
  have moved := arcs.forward_terminal seamCell before before_nonzero forward
  have inverse := Crossings.bank.map_reverse seamCell false
  change Crossings.bank.map seamCell true = (Crossings.bank.map seamCell false).inverse at inverse
  have actual := congrArg (fun map => Point.Vector.transform map.matrix vector) inverse
  have recovered := (congrArg (Point.Vector.transform (Crossings.bank.map seamCell false).matrix) actual).trans
    (Point.Vector.transform_after_inverse (Crossings.bank.map seamCell false) vector)
  exact moved.trans (common.ray_congr rfl recovered
    (Point.Vector.transform_nonzero (Crossings.bank.map seamCell false) before before_nonzero) vector_nonzero)

/-- Retain the actual independently scanned terminal ray once for the signed loop's source indices. -/
@[expose] public def loopBase : Direction (1 : Rational) := forward.terminal

/-- Retain the original forward displayed point list once for the positive leaf and joined word. -/
@[expose] public def forwardPoints : List Canonical := forward.points

/-- The genuine reverse occurrence uses the saved reverse chain of that same shifted original arc. -/
public def reversePath : Refinement common.positive loopBase middle backwards.targets :=
  .backward forward backwards backwards_original

/-- The genuine forward occurrence keeps the same already scanned shifted original arc and displayed points. -/
@[expose] public def forwardPath : Refinement common.positive middle loopBase forwardPoints :=
  .forward forward forwardPoints rfl

/-- Retain the complete joined point word once from the same original reverse and forward payloads. -/
@[expose] public def loopPoints : List Canonical := backwards.targets ++ forwardPoints

/-- Adopt the same original joined refinement with its one retained complete point word. -/
@[expose] public def loop : Refinement common.positive loopBase loopBase loopPoints :=
  .joined reversePath forwardPath loopPoints rfl

/-- The saved geometric reversal and its same original forward traversal have cancelling complete lifted turns. -/
private theorem loop_turn : loop.turn = Lifted.zero common.positive := by
  change Lifted.compose backwards.turn forward.chain.turn = Lifted.zero common.positive
  exact (congrArg (fun turn => Lifted.compose turn forward.chain.turn)
    (backwards.turn_eq.trans (congrArg (fun chain => chain.turn.inverse) backwards_original))).trans
      (Lifted.inverse_compose forward.chain.turn)

open Purelib.Algebra.Quadratic (Pair)

/-- Actual coordinates align the seam-loop starting ray with the retained independent native first sample. -/
public theorem initial_phase : first = (Scans.scans.get 0).traversal.initial.direction := by
  apply Direction.ext
  have actual := Crossings.ray_coordinates
    (Seam.sourceCorner (surface := Quadrilateral.surface) seamCell true).face vector vector_nonzero
  have native := Endpoints.initial_value 0
  rewrite [Endpoints.point_value] at native
  have scalar :
      (let image := Point.Vector.transform baseMatrix vector
       Direction.normalizedPair
        (phaseFactors.get (Seam.sourceCorner (surface := Quadrilateral.surface) seamCell true).face *
          (⟨image.x, image.y⟩ : Pair Rational 1))) =
        Direction.normalizedPair (⟨1, 0⟩ : Pair Rational 1) := by
    rewrite [NativeFrame.phase_value, base_matrix_value]
    decide
  exact actual.trans (scalar.trans native.symm)

open Traces.Sources.Chords
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → RefinementSources
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The same complete native first endpoint tuple is adopted through both actual geometric endpoint equalities. -/
@[expose] public def loopAnchor : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds loopBase :=
  ((Endpoints.initials.get 0).cast initial_phase.symm).cast terminal.symm

/-- Build the missing intermediate complete endpoint on the same original canonical head and period banks. -/
@[expose] public def middleAnchor : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds middle :=
  Endpoint.Observation.prepare Anchors.canonical Anchors.canonicalFolds Anchors.canonicalHeads
    Anchors.canonicalHead_original middle

/-- Materialize the missing actual forward source observation and its genuine backwards programme bank once. -/
public def signedOriginal : RefinementSources.Original true forward :=
  RefinementSources.Original.prepare true forward

/-- The positive leaf adopts that same saved forward source, finite count and complete fourteen-table observation. -/
@[expose] public def forwardOriginal : RefinementSources.Original false forward :=
  RefinementSources.Original.forward signedOriginal.sources signedOriginal.count signedOriginal.observation

/-- The true reversed occurrence retains its original source cache and both complete endpoint owners. -/
public def reverseSources : RefinementSources Anchors.canonical Anchors.canonicalFolds false
    reversePath loopAnchor middleAnchor :=
  RefinementSources.ofBackward forward backwards backwards_original loopAnchor middleAnchor signedOriginal

/-- The true forward occurrence retains the same shared source observation and exact intermediate endpoint. -/
@[expose] public def forwardSources : RefinementSources Anchors.canonical Anchors.canonicalFolds false
    forwardPath middleAnchor loopAnchor :=
  RefinementSources.ofForward forward forwardPoints rfl middleAnchor loopAnchor forwardOriginal

/-- Adopt the actual two signed source children and their one complete shared middle observation. -/
@[expose]
public def sources : RefinementSources Anchors.canonical Anchors.canonicalFolds false loop loopAnchor loopAnchor :=
  RefinementSources.ofJoined reversePath forwardPath _ rfl loopAnchor middleAnchor loopAnchor
    reverseSources forwardSources

/-- Retain the complete reverse child observation on the same supplied source data and middle anchor. -/
public def reverseObserved : RefinementSources.Observation (canonical := Anchors.canonical)
    (period := Anchors.canonicalFolds) (negative := false)
    (firstAnchor := loopAnchor) (lastAnchor := sources.middleAnchor) reversePath sources.left :=
  RefinementSources.prepare Anchors.canonical Anchors.canonicalFolds Anchors.canonicalOutput_original rfl
    Anchors.canonicalHeads Anchors.canonicalHead_original reversePath sources.left

/-- Retain the complete forward child observation on the same original source data and shared anchor. -/
public def forwardObserved : RefinementSources.Observation (canonical := Anchors.canonical)
    (period := Anchors.canonicalFolds) (negative := false)
    (firstAnchor := sources.middleAnchor) (lastAnchor := loopAnchor) forwardPath sources.right :=
  RefinementSources.prepare Anchors.canonical Anchors.canonicalFolds Anchors.canonicalOutput_original rfl
    Anchors.canonicalHeads Anchors.canonicalHead_original forwardPath sources.right

/-- Join the two retained observations without preparing either original child again. -/
@[expose] public def observed : RefinementSources.Observation (canonical := Anchors.canonical)
    (period := Anchors.canonicalFolds) (negative := false) loop sources :=
  RefinementSources.Observation.ofJoined reversePath forwardPath loopPoints rfl loopAnchor loopAnchor sources
    reverseObserved forwardObserved

/-- The supplied-observation branch returns the same complete original whole observation. -/
private theorem observed_original : observed =
    RefinementSources.prepare Anchors.canonical Anchors.canonicalFolds Anchors.canonicalOutput_original rfl
      Anchors.canonicalHeads Anchors.canonicalHead_original loop sources :=
  (RefinementSources.Observation.prepare_joined (canonical := Anchors.canonical) (period := Anchors.canonicalFolds)
    Anchors.canonicalOutput_original rfl Anchors.canonicalHeads Anchors.canonicalHead_original
    reversePath forwardPath loopPoints rfl loopAnchor loopAnchor sources).symm

/-- Actual saved reverse crossings cancel those of their same original forward chain. -/
private theorem loop_crossings : loop.crossings = 0 := by
  change backwards.crossings + forward.chain.crossings = 0
  have reversed := backwards.crossings_eq.trans (congrArg (fun chain => -chain.crossings) backwards_original)
  exact (congrArg (fun value : Int => value + forward.chain.crossings) reversed).trans
    (Purelib.Data.Int.Arithmetic.neg_add_cancel forward.chain.crossings)

/-- The cached source observation retains that same independently derived original scanner count. -/
private theorem observed_crossings : observed.crossings = 0 := observed.crossings_original.trans loop_crossings

/-- The same actual whole signed source fold has its derived zero coefficient of the original retained period.

Both complete endpoint positions reuse the original native observation.
Cancellation uses the genuine saved reverse and forward scanner/source
banks, preserving the complete programme heads, geometries and paid folds.
-/
private def source_period : NamedEquivalent observed.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact ((0 : Int) : Canonical)) Anchors.canonicalFolds.1).name :=
  Eq.ndrec (motive := fun count : Int => NamedEquivalent observed.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) Anchors.canonicalFolds.1).name)
    observed.closed observed_crossings

open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The original component cut has the true source face of its first reversed diagonal occurrence. -/
private theorem component_face : Seam.Transport.boundaryFace
    (surface := Quadrilateral.surface) (ComponentSources.component.orbit.node ComponentSources.cut) =
      (Seam.sourceCorner (surface := Quadrilateral.surface) seamCell true).face :=
  (congrArg (Seam.Transport.boundaryFace (surface := Quadrilateral.surface)) ComponentSources.cut_node).trans
    (by decide)

/-- The actual complete component word retains precisely its two original oppositely oriented diagonal occurrences. -/
private theorem component_word : (component.2.1.cast component_face component_face) =
    Seam.Word.cons seamCell true (Seam.Word.cons seamCell false
      (Seam.Word.nil (Seam.sourceCorner (surface := Quadrilateral.surface) seamCell true).face)) := by
  apply Seam.Word.ext_crossings
  exact (Seam.Word.cast_crossings component_face component_face component.2.1).trans component_crossings

/-- The component's signed displacement retains both full readings of the same original arc with their true signs. -/
public theorem component_displacement : component.2.1.displacement arcs =
    Lifted.compose (arcs.forward.get seamCell).displacement.inverse (arcs.forward.get seamCell).displacement := by
  apply (Seam.Word.cast_displacement arcs component_face component_face component.2.1).symm.trans
  rewrite [component_word]
  change Lifted.compose (arcs.forward.get seamCell).displacement.inverse
    (Lifted.compose (arcs.forward.get seamCell).displacement (Lifted.zero common.positive)) = _
  exact congrArg (Lifted.compose (arcs.forward.get seamCell).displacement.inverse)
    (Lifted.compose_zero common.positive (arcs.forward.get seamCell).displacement)

/-- The independent reverse/forward geometry retains the actual component word's signed displacement. -/
public theorem loop_component_turn : loop.turn = component.2.1.displacement arcs := by
  change Lifted.compose backwards.turn forward.chain.turn = _
  have direct := (arcs.forward.get seamCell).realize_turn middle
  have reversed := backwards.turn_eq.trans (congrArg (fun chain => chain.turn.inverse) backwards_original)
  exact (congrArg₂ Lifted.compose (reversed.trans (congrArg Lifted.inverse direct)) direct).trans
    component_displacement.symm

/-- The actual retained whole component transport reads its genuine two-occurrence inverse matrix product. -/
private theorem component_map : component.2.2.map = Matrix2.Invertible.identity (by decide) := by
  apply component.2.2.map_eq.trans
  apply (Seam.Word.cast_matrix Crossings.bank component_face component_face component.2.1).symm.trans
  rewrite [component_word]
  change Matrix2.Invertible.mul
    (Matrix2.Invertible.mul (Matrix2.Invertible.identity (by decide)) (Crossings.bank.map seamCell false))
      (Crossings.bank.map seamCell true) = _
  rewrite [Matrix2.Invertible.identity_mul, Crossings.selected_identity, Crossings.selected_identity]
  exact Matrix2.Invertible.identity_mul (by decide) _

/-- Transport the actual loop endpoint to the retained component's true reference face and input vector. -/
private theorem loop_base : forward.terminal = common.ray
    (Seam.referenceCorner (owner := Quadrilateral.disk)
      (Seam.Transport.boundaryFace (surface := Quadrilateral.surface)
        (ComponentSources.component.orbit.node ComponentSources.cut))) vector vector_nonzero := by
  have same := common.ray_congr (congrArg (Seam.referenceCorner (owner := Quadrilateral.disk)) component_face)
    rfl vector_nonzero vector_nonzero
  exact terminal.trans same.symm

/-- The true cached whole matrix product identifies the actual final vector without imposing a coordinate closure. -/
private theorem loop_end : forward.terminal = common.ray
    (Seam.referenceCorner (owner := Quadrilateral.disk)
      (Seam.Transport.boundaryFace (surface := Quadrilateral.surface)
        (ComponentSources.component.orbit.node ComponentSources.cut)))
    (Point.Vector.transform component.2.2.map.matrix vector)
    (Point.Vector.transform_nonzero component.2.2.map vector vector_nonzero) := by
  have matrix := congrArg Matrix2.Invertible.matrix component_map
  change component.2.2.map.matrix = Matrix2.identity at matrix
  have actual := (congrArg (fun matrix : Matrix2 Rational => Point.Vector.transform matrix vector) matrix).trans
    (Point.Vector.transform_identity vector)
  have same := common.ray_congr
    (first := Seam.referenceCorner (owner := Quadrilateral.disk)
      (Seam.Transport.boundaryFace (surface := Quadrilateral.surface)
        (ComponentSources.component.orbit.node ComponentSources.cut))) rfl actual
    (Point.Vector.transform_nonzero component.2.2.map vector vector_nonzero) vector_nonzero
  exact loop_base.trans same.symm

/-- Adopt the same complete independent coordinate refinement at both genuine retained component transport endpoints. -/
private def coordinates : component.2.2.Coordinates vector vector_nonzero :=
  ⟨loopPoints, loop.cast loop_base loop_end⟩

/-- The adopted complete component coordinates retain the same actual ordered signed arc displacement. -/
private theorem coordinates_turn : coordinates.2.turn = component.2.1.displacement arcs :=
  (Refinement.turn_cast loop_base loop_end loop).trans loop_component_turn

/-- The exact adopted coordinate scanner still retains the independently derived reverse/forward cut count. -/
private theorem coordinates_crossings : coordinates.2.crossings = 0 :=
  (Refinement.crossings_cast loop_base loop_end loop).trans loop_crossings

/-- Adopt both actual transport endpoint indices of the same complete signed source tree. -/
private def coordinateSources := RefinementSources.cast loop_base loop_end loop sources

/-- Retain the completed signed word, heads, count and whole output through those exact endpoint transports. -/
private def coordinateObserved : RefinementSources.Observation (canonical := Anchors.canonical)
    (period := Anchors.canonicalFolds) (negative := false) coordinates.2 coordinateSources :=
  observed.cast loop_base loop_end loop

/-- The endpoint transports read the same completed original source output without another preparation. -/
private theorem coordinate_output : coordinateObserved.output = observed.output :=
  observed.cast_output loop_base loop_end loop

/-- Adopt the actual component transport, independent coordinates and same complete source-observation payload. -/
private def sourceObserved : Seam.Transport.SourceObservation component.2.2 vector vector_nonzero
    coordinates Anchors.canonical Anchors.canonicalFolds :=
  component.2.2.sourceObservationOfCaches vector vector_nonzero coordinates Anchors.canonical Anchors.canonicalFolds
    (loopAnchor.cast loop_base) (loopAnchor.cast loop_end) coordinateSources coordinateObserved

/-- The original component cache adopter retains the exact supplied endpoint, source and whole-observation tuple. -/
private theorem source_observed_original : sourceObserved =
    ⟨loopAnchor.cast loop_base, loopAnchor.cast loop_end, coordinateSources, coordinateObserved⟩ :=
  component.2.2.sourceObservationOfCaches_original vector vector_nonzero coordinates
    Anchors.canonical Anchors.canonicalFolds (loopAnchor.cast loop_base) (loopAnchor.cast loop_end)
    coordinateSources coordinateObserved

/-- The component's actual whole source observation reads that same retained complete signed output. -/
private theorem component_output : sourceObserved.2.2.2.output = observed.output :=
  (congrArg (fun actual : Seam.Transport.SourceObservation component.2.2 vector vector_nonzero
    coordinates Anchors.canonical Anchors.canonicalFolds => actual.2.2.2.output) source_observed_original).trans
      coordinate_output

/-- Both transported complete anchors retain their common original normalized endpoint fold. -/
private theorem anchor_fold : sourceObserved.1.fold = sourceObserved.2.1.fold := by
  rewrite [source_observed_original]
  exact (loopAnchor.cast_fold loop_base).trans (loopAnchor.cast_fold loop_end).symm

/-- The source observation's count is derived from the same independently reversed and forward scanned coordinates. -/
private theorem component_source_crossings : sourceObserved.2.2.2.crossings = 0 :=
  sourceObserved.2.2.2.crossings_original.trans coordinates_crossings

/-- The true seam occurrence fold retains its own derived period coefficient and both complete endpoint owners.

The source bank belongs to the original component word and its retained
reverse/forward coordinate refinement. Its period coefficient follows
from those same scanner caches and shared complete anchor, with no global
boundary or curvature balance imposed.
-/
private def component_source_period : NamedEquivalent sourceObserved.2.2.2.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact ((0 : Int) : Canonical)) Anchors.canonicalFolds.1).name := by
  rewrite [component_output]
  exact source_period

/-- Read the full original seam source at both transported anchors and its same independent scanner integer. -/
private def component_source_reading := sourceObserved.reading

end Jacobian.Boundary.SurfaceReference.NativeFrame.BoundaryWord

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
