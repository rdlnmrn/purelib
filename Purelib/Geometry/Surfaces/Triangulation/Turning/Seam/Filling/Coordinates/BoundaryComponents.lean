module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Coordinates.BoundaryRows
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Polygon.Turning.Reversal
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.List.Path
import Purelib.Data.List.Map
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Topology.Surface.Triangulation.Boundary.Components

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}

namespace BoundaryCache

variable {vertex : Fin vertexCount} {openLink : (orders vertex).closed = false}

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.List (Path)
open Purelib.Topology.Surface.Triangulation (BoundaryComponents)

/-- Follow one original boundary component through the same retained physical coordinate rows. -/
def componentPath (positive : 0 < parameter) (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length)
    (rows : DependentVector (fun cell => CoordinateRealization.Refinement.Step (positive := positive)
      (fun cell => rays cell) cell (surface.nextBoundary cell))) :
    Path (CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell))
      (fun terminal => terminal = component.orbit.node cut)
      (component.orbit.node cut) (component.orbit.nodesAfter cut) :=
  component.orbit.path cut (fun cell =>
    let original := rows.get cell
    let last := congrArg (fun cell => rays cell) (boundary.traversal_forward cell).symm
    ⟨original.1, original.2.cast rfl last⟩)

/-- Join the genuine cyclic physical coordinate rows using the stored boundary orbit's closing endpoint.

Every original component retains its own initial tangent and actual row
scans. The ordered dependent path and joined point word are built once;
closure comes from the same checked orbit, without a winding or Euler input.
-/
def component (positive : 0 < parameter) (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length)
    (rows : DependentVector (fun cell => CoordinateRealization.Refinement.Step (positive := positive)
      (fun cell => rays cell) cell (surface.nextBoundary cell))) :
    Σ' _path : Path
      (CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell))
      (fun terminal => terminal = component.orbit.node cut)
      (component.orbit.node cut) (component.orbit.nodesAfter cut),
      CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell)
        (component.orbit.node cut) (component.orbit.node cut) :=
  let path := componentPath positive rays boundary component cut rows
  let terminal := rays (component.orbit.node cut)
  let joined := CoordinateRealization.Refinement.chainTo (positive := positive) (fun cell => rays cell) terminal path
    (congrArg (fun cell => rays cell) path.terminal_included)
  ⟨path, joined⟩

/-- The completed physical component reads the exact retained row scans in their original cyclic order. -/
theorem component_turn (positive : 0 < parameter) (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length)
    (rows : DependentVector (fun cell => CoordinateRealization.Refinement.Step (positive := positive)
      (fun cell => rays cell) cell (surface.nextBoundary cell))) :
    (BoundaryCache.component positive rays boundary component cut rows).2.2.turn =
      Lifted.sum positive id
        ((BoundaryCache.component positive rays boundary component cut rows).1.readSteps (fun row => row.2.turn)) := by
  dsimp only [BoundaryCache.component]
  exact CoordinateRealization.Refinement.chainTo_turn (positive := positive) _ _ _ _

/-- A genuinely closed physical component's complete turn is the integer lift of its own computed scanner cuts. -/
theorem component_turn_crossings (positive : 0 < parameter)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length)
    (rows : DependentVector (fun cell => CoordinateRealization.Refinement.Step (positive := positive)
      (fun cell => rays cell) cell (surface.nextBoundary cell))) :
    (BoundaryCache.component positive rays boundary component cut rows).2.2.turn =
      Lifted.integerTurns positive (BoundaryCache.component positive rays boundary component cut rows).2.2.crossings :=
  Lifted.compose_left_cancel (Lifted.positiveTurn positive (rays (component.orbit.node cut))) _ _
    (BoundaryCache.component positive rays boundary component cut rows).2.2.branch_eq

/-- The actual physical component path reads its same supplied row turns in exact cyclic source order. -/
theorem componentPath_turns (positive : 0 < parameter) (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length)
    (rows : DependentVector (fun cell => CoordinateRealization.Refinement.Step (positive := positive)
      (fun cell => rays cell) cell (surface.nextBoundary cell))) :
    (componentPath positive rays boundary component cut rows).readSteps (fun row => row.2.turn) =
      (component.orbit.nodesAfter cut).map (fun target => (rows.get (boundary.traversal.backward target)).2.turn) := by
  let steps : ∀ cell, CoordinateRealization.Refinement.Step (positive := positive)
      (fun cell => rays cell) cell (boundary.traversal.forward cell) := fun cell =>
    let original := rows.get cell
    let last := congrArg (fun cell => rays cell) (boundary.traversal_forward cell).symm
    ⟨original.1, original.2.cast rfl last⟩
  have observed := component.orbit.path_readSteps cut steps (fun row => row.2.turn)
  dsimp only [componentPath]
  exact observed.trans (Purelib.Data.List.Map.map_congr_left (fun target _member => by
    dsimp only [steps]
    exact CoordinateRealization.Refinement.turn_cast _ _ _))

/-- The completed geometric component derives its full turn from the actual supplied rows in cyclic source order. -/
theorem component_turn_rows (positive : 0 < parameter) (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length)
    (rows : DependentVector (fun cell => CoordinateRealization.Refinement.Step (positive := positive)
      (fun cell => rays cell) cell (surface.nextBoundary cell))) :
    (BoundaryCache.component positive rays boundary component cut rows).2.2.turn =
      Lifted.sum positive (fun target => (rows.get (boundary.traversal.backward target)).2.turn)
        (component.orbit.nodesAfter cut) := by
  have actual := component_turn positive rays boundary component cut rows
  have path_eq : (BoundaryCache.component positive rays boundary component cut rows).1 =
      componentPath positive rays boundary component cut rows := by
    dsimp only [BoundaryCache.component]
  rewrite [path_eq, componentPath_turns, Lifted.sum_map] at actual
  exact actual

/-- An exact indexed view of the same retained open-link cache at every original boundary finish. -/
abbrev Caches (bank : Bank common) := (cell : Fin owner.boundary.length) →
  BoundaryCache bank (surface.boundaryFinish cell).val (surface.boundaryFinish cell).property

/-- The same original boundary-link family indexes the missing independently scanned physical corner caches. -/
abbrev BasedCaches (cached : Caches bank) :=
  DependentVector (fun cell => Based (cached cell) (cached cell).outgoingRay.opposite)

/-- The same original boundary-link family indexes its actual independently scanned seam coordinates. -/
abbrev SeamCoordinates (cached : Caches bank) := DependentVector (fun cell =>
  (cached cell).transport.Coordinates (cached cell).incomingVector (cached cell).incoming_nonzero)

/-- Construct only the missing corner, reversal and half-period caches for the original boundary-link family. -/
def physicalCorners (cached : Caches bank) : BasedCaches cached :=
  DependentVector.ofFn (fun cell => (cached cell).physical)

/-- Independently realize the same original seam words at their actual incoming boundary tangents once. -/
def seamCoordinates (cached : Caches bank) (arcs : bank.Arcs) : SeamCoordinates cached :=
  DependentVector.ofFn (fun cell =>
    let original := cached cell
    original.transport.coordinates arcs original.incomingVector original.incoming_nonzero)

/-- Every retained seam-coordinate row reads the complete displacement of its same original angular word. -/
theorem seamCoordinates_turn (cached : Caches bank) (arcs : bank.Arcs) (cell : Fin owner.boundary.length) :
    ((seamCoordinates cached arcs).get cell).2.turn = (Seam.Word.ofPath (cached cell).path).displacement arcs := by
  have stored := DependentVector.ofFn_get (fun cell =>
    let original := cached cell
    original.transport.coordinates arcs original.incomingVector original.incoming_nonzero) cell
  exact (congrArg (fun actual => actual.2.turn) stored).trans
    ((cached cell).transport.coordinates_turn arcs (cached cell).incomingVector (cached cell).incoming_nonzero)

/-- Join a supplied physical boundary cache family once at the same retained original tangent-ray bank. -/
def rows (cached : Caches bank) (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = boundaryRay common cell)
    (corners : BasedCaches cached) (coordinates : SeamCoordinates cached) :
    DependentVector (fun cell => CoordinateRealization.Refinement.Step (positive := common.positive)
      (fun cell => rays cell) cell (surface.nextBoundary cell)) :=
  DependentVector.ofFn (fun cell =>
    boundaryRow rays rays_eq cell (cached cell) (corners.get cell) (coordinates.get cell))

/-- Read the exact supplied boundary row at its original dependent cell and caches. -/
theorem rows_get (cached : Caches bank) (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = boundaryRay common cell)
    (corners : BasedCaches cached) (coordinates : SeamCoordinates cached) (cell : Fin owner.boundary.length) :
    (rows cached rays rays_eq corners coordinates).get cell =
      boundaryRow rays rays_eq cell (cached cell) (corners.get cell) (coordinates.get cell) :=
  DependentVector.ofFn_get _ cell

/-- Every actual joined boundary row retains its complete seam scan and genuine local boundary contribution. -/
theorem rows_turn (cached : Caches bank) (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = boundaryRay common cell)
    (corners : BasedCaches cached) (coordinates : SeamCoordinates cached) (cell : Fin owner.boundary.length) :
    ((rows cached rays rays_eq corners coordinates).get cell).2.turn =
      Lifted.compose (coordinates.get cell).2.turn
        ((Expression.boundaryTurning (orders := orders) (surface.boundaryFinish cell).val).evaluate common) := by
  have stored := DependentVector.ofFn_get (fun cell =>
    boundaryRow rays rays_eq cell (cached cell) (corners.get cell) (coordinates.get cell)) cell
  exact (congrArg (fun actual => actual.2.turn) stored).trans
    (boundaryRow_turn rays rays_eq cell (cached cell) (corners.get cell) (coordinates.get cell))

/-- A complete geometric component derives the sum of its genuine seam and boundary-link contributions.

Both independently scanned cache families and the original cyclic order
remain supplied. The interchange follows from the actual row constructor;
no candidate total winding, Euler value or desired balance is an input.
-/
theorem component_rows_turn (cached : Caches bank) (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = boundaryRay common cell)
    (corners : BasedCaches cached) (coordinates : SeamCoordinates cached)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length) :
    (BoundaryCache.component common.positive rays boundary component cut
      (rows cached rays rays_eq corners coordinates)).2.2.turn =
      Lifted.compose
        (Lifted.sum common.positive (fun target => (coordinates.get (boundary.traversal.backward target)).2.turn)
          (component.orbit.nodesAfter cut))
        (Lifted.sum common.positive (fun target =>
          (Expression.boundaryTurning (orders := orders)
            (surface.boundaryFinish (boundary.traversal.backward target)).val).evaluate common)
          (component.orbit.nodesAfter cut)) :=
  (component_turn_rows common.positive rays boundary component cut _).trans
    ((Lifted.sum_congr common.positive (component.orbit.nodesAfter cut) _ _
      (fun target _member => rows_turn cached rays rays_eq corners coordinates
        (boundary.traversal.backward target))).trans
      (Lifted.sum_compose common.positive _ _ _))

/-- Actual seam-row constructor readback identifies its full displacement with the same cached seam-coordinate scan. -/
theorem seamCoordinates_rows (cached : Caches bank) (arcs : bank.Arcs)
    (seamRows : DependentVector (fun cell => Seam.Transport.BoundaryStep bank cell (surface.nextBoundary cell)))
    (seamRows_eq : ∀ cell, seamRows.get cell = Seam.Transport.boundaryLink bank cell
      (Seam.Word.ofPath (cached cell).path) (cached cell).transport) (cell : Fin owner.boundary.length) :
    ((seamCoordinates cached arcs).get cell).2.turn = (seamRows.get cell).1.displacement arcs := by
  have retained := congrArg (fun row => row.1.crossings) (seamRows_eq cell)
  have crossings := retained.trans
    ((Seam.Transport.boundaryLink_crossings bank cell _ _).trans
      (Seam.Word.ofPath_crossings (cached cell).path))
  exact (seamCoordinates_turn cached arcs cell).trans
    (Seam.Word.displacement_eq_of_crossings arcs (Seam.Word.ofPath (cached cell).path) (seamRows.get cell).1
      ((Seam.Word.ofPath_crossings (cached cell).path).trans crossings.symm))

/-- The complete physical component derives its genuine boundary-corner fold and independently retained seam word.

The seam-row hypothesis is the exact original constructor readback, not a
lift or balance equation. Actual cyclic source order identifies both banks;
the full independently scanned seam displacement remains as its correction.
-/
theorem component_rows_seam (cached : Caches bank) (arcs : bank.Arcs)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = boundaryRay common cell) (corners : BasedCaches cached)
    (seamRows : DependentVector (fun cell => Seam.Transport.BoundaryStep bank cell (surface.nextBoundary cell)))
    (seamRows_eq : ∀ cell, seamRows.get cell = Seam.Transport.boundaryLink bank cell
      (Seam.Word.ofPath (cached cell).path) (cached cell).transport)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length) :
    (BoundaryCache.component common.positive rays boundary component cut
      (rows cached rays rays_eq corners (seamCoordinates cached arcs))).2.2.turn =
      Lifted.compose ((Seam.Transport.boundaryComponent bank boundary component cut seamRows).2.1.displacement arcs)
        (Lifted.sum common.positive (fun target => (Expression.boundaryTurning (orders := orders)
          (surface.boundaryFinish (boundary.traversal.backward target)).val).evaluate common)
          (component.orbit.nodesAfter cut)) := by
  have actual := component_rows_turn cached rays rays_eq corners (seamCoordinates cached arcs) boundary component cut
  have same := Lifted.sum_congr common.positive (component.orbit.nodesAfter cut) _ _
    (fun target _member => seamCoordinates_rows cached arcs seamRows seamRows_eq (boundary.traversal.backward target))
  have developed := Seam.Transport.boundaryComponent_displacement bank arcs boundary component cut seamRows
  exact actual.trans (congrArg (fun reading => Lifted.compose reading
    (Lifted.sum common.positive (fun target => (Expression.boundaryTurning (orders := orders)
      (surface.boundaryFinish (boundary.traversal.backward target)).val).evaluate common)
      (component.orbit.nodesAfter cut))) (same.trans developed.symm))

/-- An exact dependent view of one original closed physical component and its retained cyclic path. -/
abbrev ComponentCache (positive : 0 < parameter)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (original : Component boundary.traversal)
    (cut : Fin original.orbit.length) :=
  Σ' _path : Path
    (CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell))
    (fun terminal => terminal = original.orbit.node cut)
    (original.orbit.node cut) (original.orbit.nodesAfter cut),
    CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell)
      (original.orbit.node cut) (original.orbit.node cut)

/-- The original component inventory indexes its same independently based complete physical coordinate caches. -/
abbrev Components (positive : 0 < parameter)
    (rays : VectorData (Direction parameter) owner.boundary.length) (boundary : BoundaryComponents surface) :=
  DependentVector (fun index : Fin boundary.decomposition.components.length =>
    ComponentCache positive rays boundary (boundary.component index) ⟨0, (boundary.component index).orbit.positive⟩)

/-- Materialize each genuine physical component once from its original checked cyclic inventory and supplied rows.

The original component and its zero cut are retained outside the shared
coordinate-chain fold. Independent supplied row scans and tangent rays are
consumed directly; no corner, frame, seam or reference scanner is replayed.
-/
def components (positive : 0 < parameter) (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface)
    (rows : DependentVector (fun cell => CoordinateRealization.Refinement.Step (positive := positive)
      (fun cell => rays cell) cell (surface.nextBoundary cell))) : Components positive rays boundary :=
  DependentVector.ofFn (fun index : Fin boundary.decomposition.components.length =>
    let original := boundary.component index
    component positive rays boundary original ⟨0, original.orbit.positive⟩ rows)

/-- Every bounded component read retains the same original completed path, point word and full signed scans. -/
theorem components_get (positive : 0 < parameter) (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface)
    (rows : DependentVector (fun cell => CoordinateRealization.Refinement.Step (positive := positive)
      (fun cell => rays cell) cell (surface.nextBoundary cell)))
    (index : Fin boundary.decomposition.components.length) :
    (components positive rays boundary rows).get index = component positive rays boundary
      (boundary.component index) ⟨0, (boundary.component index).orbit.positive⟩ rows :=
  DependentVector.ofFn_get (fun index : Fin boundary.decomposition.components.length =>
    let original := boundary.component index
    component positive rays boundary original ⟨0, original.orbit.positive⟩ rows) index

/-- The true orbit path reads exactly the supplied original point rows in its retained cyclic source order. -/
theorem componentPath_points (positive : 0 < parameter)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length)
    (rows : DependentVector (fun cell => CoordinateRealization.Refinement.Step (positive := positive)
      (fun cell => rays cell) cell (surface.nextBoundary cell))) :
    (componentPath positive rays boundary component cut rows).readSteps (fun row => row.1) =
      (component.orbit.nodesAfter cut).map (fun target => (rows.get (boundary.traversal.backward target)).1) := by
  let steps : ∀ cell, CoordinateRealization.Refinement.Step (positive := positive)
      (fun cell => rays cell) cell (boundary.traversal.forward cell) := fun cell =>
    let original := rows.get cell
    let last := congrArg (fun cell => rays cell) (boundary.traversal_forward cell).symm
    ⟨original.1, original.2.cast rfl last⟩
  have observed := component.orbit.path_readSteps cut steps (fun row => row.1)
  dsimp only [componentPath]
  exact observed.trans (Purelib.Data.List.Map.map_congr_left (fun _target _member => rfl))

/-- Joining a component retains exactly its supplied ordered original row-point word. -/
private theorem component_points_proof (positive : 0 < parameter)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (original : Component boundary.traversal)
    (cut : Fin original.orbit.length)
    (rows : DependentVector (fun cell => CoordinateRealization.Refinement.Step (positive := positive)
      (fun cell => rays cell) cell (surface.nextBoundary cell))) :
    (component positive rays boundary original cut rows).2.1 =
      ((original.orbit.nodesAfter cut).map
        (fun target => (rows.get (boundary.traversal.backward target)).1)).flatten := by
  dsimp only [component]
  exact (CoordinateRealization.Refinement.chainTo_points _ _ _ _).trans
    (congrArg List.flatten (componentPath_points positive rays boundary original cut rows))

/-- Read the exact ordered original point word of an opaque completed boundary component. -/
theorem component_points (positive : 0 < parameter)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (original : Component boundary.traversal)
    (cut : Fin original.orbit.length)
    (rows : DependentVector (fun cell => CoordinateRealization.Refinement.Step (positive := positive)
      (fun cell => rays cell) cell (surface.nextBoundary cell))) :
    (component positive rays boundary original cut rows).2.1 =
      ((original.orbit.nodesAfter cut).map
        (fun target => (rows.get (boundary.traversal.backward target)).1)).flatten :=
  component_points_proof positive rays boundary original cut rows

/-- Adopt an independently retained complete refinement on the same actual boundary orbit point word.

The supplied cyclic path and whole refinement remain the original values.
Their exact ordered point-word equality is required; full raw, crossing
and lift agreement follow from the genuine independent path witnesses.
No desired count, turn, source or Euler equation is an input.
-/
def componentOfRefinement (positive : 0 < parameter)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length)
    (path : Path (CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell))
      (fun terminal => terminal = component.orbit.node cut)
      (component.orbit.node cut) (component.orbit.nodesAfter cut))
    (actual : CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell)
      (component.orbit.node cut) (component.orbit.node cut))
    (_pointsOriginal : actual.1 = (path.readSteps (fun row => row.1)).flatten) :
    ComponentCache positive rays boundary component cut := ⟨path, actual⟩

/-- The whole component adopter retains both complete supplied path and refinement payloads. -/
private theorem componentOfRefinement_original_proof (positive : 0 < parameter)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length)
    (path : Path (CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell))
      (fun terminal => terminal = component.orbit.node cut)
      (component.orbit.node cut) (component.orbit.nodesAfter cut))
    (actual : CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell)
      (component.orbit.node cut) (component.orbit.node cut))
    (pointsOriginal : actual.1 = (path.readSteps (fun row => row.1)).flatten) :
    componentOfRefinement positive rays boundary component cut path actual pointsOriginal = ⟨path, actual⟩ := rfl

/-- Read the complete supplied orbit path and whole refinement without replaying either construction. -/
theorem componentOfRefinement_original (positive : 0 < parameter)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length)
    (path : Path (CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell))
      (fun terminal => terminal = component.orbit.node cut)
      (component.orbit.node cut) (component.orbit.nodesAfter cut))
    (actual : CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell)
      (component.orbit.node cut) (component.orbit.node cut))
    (pointsOriginal : actual.1 = (path.readSteps (fun row => row.1)).flatten) :
    componentOfRefinement positive rays boundary component cut path actual pointsOriginal = ⟨path, actual⟩ :=
  componentOfRefinement_original_proof positive rays boundary component cut path actual pointsOriginal

/-- Exact ordered points and the same cut derive the actual whole component's independent crossing correspondence. -/
theorem componentOfRefinement_crossings (positive : 0 < parameter)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length)
    (path : Path (CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell))
      (fun terminal => terminal = component.orbit.node cut)
      (component.orbit.node cut) (component.orbit.nodesAfter cut))
    (actual : CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell)
      (component.orbit.node cut) (component.orbit.node cut))
    (pointsOriginal : actual.1 = (path.readSteps (fun row => row.1)).flatten) :
    (componentOfRefinement positive rays boundary component cut path actual pointsOriginal).2.2.crossings =
      (CoordinateRealization.Refinement.chainTo (positive := positive) (fun cell => rays cell)
        (rays (component.orbit.node cut)) path
        (congrArg (fun cell => rays cell) path.terminal_included)).2.crossings := by
  let joined := CoordinateRealization.Refinement.chainTo (positive := positive) (fun cell => rays cell)
    (rays (component.orbit.node cut)) path (congrArg (fun cell => rays cell) path.terminal_included)
  have same : actual.2.points = joined.2.points := actual.2.points_eq.trans
    (pointsOriginal.trans ((CoordinateRealization.Refinement.chainTo_points (positive := positive)
      (fun cell => rays cell) (rays (component.orbit.node cut)) path
      (congrArg (fun cell => rays cell) path.terminal_included)).symm.trans joined.2.points_eq.symm))
  have raw := actual.2.raw_eq.symm.trans
    ((congrArg (Basic.chainRaw coordinatePolynomial
      (Polygon.Turning.point (rays (component.orbit.node cut)))) same).trans joined.2.raw_eq)
  have counts : actual.2.crossings = joined.2.crossings := by omega0
  exact counts

/-- The adopted complete component has the actual signed lift of the retained ordered orbit rows. -/
theorem componentOfRefinement_turn (positive : 0 < parameter)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length)
    (path : Path (CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell))
      (fun terminal => terminal = component.orbit.node cut)
      (component.orbit.node cut) (component.orbit.nodesAfter cut))
    (actual : CoordinateRealization.Refinement.Step (positive := positive) (fun cell => rays cell)
      (component.orbit.node cut) (component.orbit.node cut))
    (pointsOriginal : actual.1 = (path.readSteps (fun row => row.1)).flatten) :
    (componentOfRefinement positive rays boundary component cut path actual pointsOriginal).2.2.turn =
      Lifted.sum positive id (path.readSteps (fun row => row.2.turn)) := by
  let joined := CoordinateRealization.Refinement.chainTo (positive := positive) (fun cell => rays cell)
    (rays (component.orbit.node cut)) path (congrArg (fun cell => rays cell) path.terminal_included)
  have counts := componentOfRefinement_crossings positive rays boundary component cut path actual pointsOriginal
  have branch := actual.2.branch_eq.trans
    ((congrArg (fun count => Lifted.compose
      (Lifted.positiveTurn positive (rays (component.orbit.node cut))) (Lifted.integerTurns positive count))
        counts).trans joined.2.branch_eq.symm)
  exact (Lifted.compose_left_cancel (Lifted.positiveTurn positive (rays (component.orbit.node cut))) _ _ branch).trans
    (CoordinateRealization.Refinement.chainTo_turn (positive := positive) (fun cell => rays cell)
      (rays (component.orbit.node cut)) path (congrArg (fun cell => rays cell) path.terminal_included))

end BoundaryCache

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

end
