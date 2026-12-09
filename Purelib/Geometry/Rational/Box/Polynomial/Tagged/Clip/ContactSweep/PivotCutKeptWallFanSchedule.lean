module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCutKeptWallFan
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.BoundaryWord
public import Purelib.Data.Vector.Basic
import Purelib.Data.List.Map

/-! # Replay the ordered retained wall requests on one actual boundary mesh -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.Fan

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Triangulation

set_option genInjectivity false in
/-- Retained parent and child cells, sweep axis and refinement depths for a wall replay request. -/
public structure RequestSpec (model : Sparse Rational 2) (source : Canonical → Rational) where
  /-- The three original same-source cells. -/
  cell : ClipCell model source
  /-- The actual lower-pivot child. -/
  lowCell : ClipCell model source
  /-- The actual upper-pivot child. -/
  highCell : ClipCell model source
  /-- The actual retained sweep axis. -/
  axis : Axis
  /-- The original endpoint refinement depth of the parent sweep. -/
  depth : Nat
  /-- The actual endpoint refinement depth of both original turn children. -/
  childDepth : Nat

set_option genInjectivity false in
/-- One requested original wall retains the full local directed cut and its checked geometry. -/
public structure Request (model : Sparse Rational 2) (source : Canonical → Rational) where
  /-- Retained parent and child cells, sweep axis and refinement depths. -/
  spec : RequestSpec model source
  /-- The admitted original parent sweep. -/
  parent : ContactArc spec.cell spec.axis spec.depth
  /-- The actual admitted lower-pivot turn. -/
  low : ContactTurn.AtDepth spec.lowCell spec.childDepth
  /-- The actual admitted upper-pivot turn. -/
  high : ContactTurn.AtDepth spec.highCell spec.childDepth
  /-- The exact original pivot cut and ordered port proof. -/
  cut : parent.PivotCut low high
  /-- The actual retained kept wall and its checked local subdivision. -/
  geometry : cut.KeptWall

namespace Request

/-- The parent clip cell of the requested wall. -/
public abbrev cell {model : Sparse Rational 2} {source : Canonical → Rational}
    (request : Request model source) : ClipCell model source :=
  request.spec.cell

/-- The actual lower-pivot child clip cell. -/
public abbrev lowCell {model : Sparse Rational 2} {source : Canonical → Rational}
    (request : Request model source) : ClipCell model source :=
  request.spec.lowCell

/-- The actual upper-pivot child clip cell. -/
public abbrev highCell {model : Sparse Rational 2} {source : Canonical → Rational}
    (request : Request model source) : ClipCell model source :=
  request.spec.highCell

/-- The actual retained sweep axis. -/
public abbrev axis {model : Sparse Rational 2} {source : Canonical → Rational}
    (request : Request model source) : Axis :=
  request.spec.axis

/-- The original endpoint refinement depth of the parent sweep. -/
public abbrev depth {model : Sparse Rational 2} {source : Canonical → Rational}
    (request : Request model source) : Nat :=
  request.spec.depth

/-- The actual endpoint refinement depth of both original turn children. -/
public abbrev childDepth {model : Sparse Rational 2} {source : Canonical → Rational}
    (request : Request model source) : Nat :=
  request.spec.childDepth

/-- Wrap the actual original retained owner for replay without rebuilding any geometry. -/
public def ofWall {model : Sparse Rational 2} {source} {cell lowCell highCell : ClipCell model source}
    {axis depth childDepth} {parent : ContactArc cell axis depth}
    {low : ContactTurn.AtDepth lowCell childDepth} {high : ContactTurn.AtDepth highCell childDepth}
    {cut : parent.PivotCut low high} (wall : cut.KeptWall) : Request model source :=
  ⟨⟨cell, lowCell, highCell, axis, depth, childDepth⟩, parent, low, high, cut, wall⟩

end Request

set_option genInjectivity false in
/-- A replay state retains the current exact global mesh, point bank and original component words. -/
public structure State {vertices faces : Nat} (original : Triangulation vertices faces) where
  /-- The exact current vertex count. -/
  vertexCount : Nat
  /-- The current face count minus one. -/
  facePredecessor : Nat
  /-- The actual global mesh after the preceding original steps. -/
  owner : Triangulation vertexCount (facePredecessor + 1)
  /-- The original checked gluing transported through those steps. -/
  gluing : Gluing owner
  /-- Every current slot retains its correct directed corner incidence. -/
  checked : Incidence gluing
  /-- The retained exact current shared vertex coordinates. -/
  points : VectorData Canonical vertexCount
  /-- The original directed boundary component words after the actual local incidence expansions. -/
  loops : List (BoundaryWord.Closed owner)
  /-- The original independent topology owner and current triangulation share this finite subdivision. -/
  subdivision : Subdivision original owner

namespace State

variable {vertices faces : Nat} {original : Triangulation vertices faces}

/-- Begin at the actual prepared mesh and its existing materialized boundary traversal. -/
public def ofManifold {owner : Triangulation vertices (faces + 1)} {gluing : Gluing owner}
    {orders : VectorData (LinkOrder owner) vertices} {surface : Manifold gluing orders}
    (components : BoundaryComponents surface) (read : Fin vertices → Canonical) : State owner :=
  ⟨vertices, faces, owner, gluing, surface.incidence, vectorOfFn read,
    BoundaryWord.ofComponents components, .retain⟩

set_option genInjectivity false in
/-- Start from one actual prepared manifold with an exact empty-mesh outcome. -/
public inductive Start (original : Triangulation vertices faces)
  | empty (zero : faces = 0)
  | ready (state : State original)

/-- Read the prepared manifold's exact point bank and all original closed component words. -/
public def checkStart {original : Triangulation vertices faces} {gluing : Gluing original}
    {orders : VectorData (LinkOrder original) vertices} {surface : Manifold gluing orders}
    (components : BoundaryComponents surface) (read : Fin vertices → Canonical) : Start original := by
  cases faces with
  | zero => exact .empty rfl
  | succ _ => exact .ready (ofManifold components read)

/-- A current successful match retains the actual checked wall crossing and both exact new wall edges. -/
public abbrev Match {model : Sparse Rational 2} {source} (current : State original) (request : Request model source) :=
  {fan : request.geometry.Fan current.checked current.points.get // fan.WallEdges}

/-- Try the original directed adjacency at the displayed current original boundary occurrence. -/
private def matchAt {model : Sparse Rational 2} {source} (current : State original)
    (request : Request model source) (first : Fin current.owner.boundary.length) : Option (current.Match request) :=
  let checked := current.checked
  let corner := checked.corner (.boundary first)
  match checked.slot corner.next with
  | .boundary _ => none
  | .interior radial direction =>
    let mate := checked.corner (.interior radial (!direction))
    match checked.slot mate.next with
    | .interior .. => none
    | .boundary last =>
      match request.geometry.checkFan checked current.points.get first last radial direction with
      | .ready fan =>
        letI := fan.checkWallEdges
        if fit : fan.WallEdges then some ⟨fan, fit⟩ else none
      | _ => none

/-- Enumerate exactly the current original boundary component occurrences and retain each finite attempt. -/
public def attempts {model : Sparse Rational 2} {source} (current : State original) (request : Request model source) :
    List (Option (current.Match request)) :=
  (current.loops.flatMap fun word => word.1).map (current.matchAt request)

/-- Apply the retained match to the current owner and carry every directed loop through the same three splits. -/
public def advance {model : Sparse Rational 2} {source} (current : State original)
    (request : Request model source) (matched : current.Match request) : State original :=
  let fan := matched.1
  let loops := current.loops.map fun word =>
    let radial := BoundaryWord.splitInterior current.checked fan.radial word
    let first := BoundaryWord.splitBoundary fan.radialChecked fan.firstSlot radial
    BoundaryWord.splitBoundary fan.middleChecked fan.finalSlot first
  let path := Subdivision.splitBoundary
    (.splitBoundary (.splitInterior current.subdivision current.checked fan.radial) fan.radialChecked fan.firstSlot)
    fan.middleChecked fan.finalSlot
  ⟨current.vertexCount + 3, current.facePredecessor + 4, fan.triangulation,
    EdgeSplit.gluing fan.middleChecked fan.finalSlot, fan.triangulationChecked,
    vectorOfFn fan.targetPoint, loops, path⟩

/-- Applying a checked step transports each original boundary component exactly once. -/
public theorem advance_loop_count {model : Sparse Rational 2} {source} (current : State original)
    (request : Request model source) (matched : current.Match request) :
    (current.advance request matched).loops.length = current.loops.length := by
  unfold advance
  exact Purelib.Data.List.Map.length_map _ _

/-- The current global independent Euler count follows from its exact recorded subdivision. -/
public theorem euler_eq (current : State original) :
    current.owner.eulerCharacteristic = original.eulerCharacteristic := current.subdivision.euler_eq

end State

set_option genInjectivity false in
/-- An ordered replay retains the actual intermediate steps and the precise first unresolved request. -/
public inductive Run {vertices faces : Nat} {original : Triangulation vertices faces}
    {model : Sparse Rational 2} {source : Canonical → Rational} :
    (current : State original) → List (Request model source) → Type
  | done (current : State original) : Run current []
  | missing (current : State original) (request : Request model source) (remaining : List (Request model source))
      (attempted : List (Option (current.Match request))) (computed : attempted = current.attempts request)
      (none : attempted.filterMap id = []) : Run current (request :: remaining)
  | ambiguous (current : State original) (request : Request model source) (remaining : List (Request model source))
      (attempted : List (Option (current.Match request))) (computed : attempted = current.attempts request)
      (first second : current.Match request) (rest : List (current.Match request))
      (multiple : attempted.filterMap id = first :: second :: rest) : Run current (request :: remaining)
  | step (current : State original) (request : Request model source) (remaining : List (Request model source))
      (attempted : List (Option (current.Match request))) (computed : attempted = current.attempts request)
      (matched : current.Match request) (only : attempted.filterMap id = [matched])
      (next : Run (current.advance request matched) remaining) : Run current (request :: remaining)

namespace Run

variable {vertices faces : Nat} {original : Triangulation vertices faces}
variable {model : Sparse Rational 2} {source : Canonical → Rational}

/-- Replay the supplied finite original order, using only the exact current incidence at each step. -/
public def execute (current : State original) : (requests : List (Request model source)) → Run current requests
  | [] => .done current
  | request :: remaining =>
    let attempted := current.attempts request
    match selected : attempted.filterMap id with
    | [] => .missing current request remaining attempted rfl selected
    | [matched] => .step current request remaining attempted rfl matched selected
      (execute (current.advance request matched) remaining)
    | first :: second :: rest => .ambiguous current request remaining attempted rfl first second rest selected

/-- Read the final mesh, or the exact last admitted mesh of a stopped prefix. -/
public def endpoint {current : State original} {requests : List (Request model source)} :
    Run current requests → State original
  | .done current | .missing current .. | .ambiguous current .. => current
  | .step _ _ _ _ _ _ _ next => next.endpoint

/-- Count the actual accepted original replays. -/
public def count {current : State original} {requests : List (Request model source)} : Run current requests → Nat
  | .done _ | .missing .. | .ambiguous .. => 0
  | .step _ _ _ _ _ _ _ next => next.count + 1

/-- Every completed prefix retains the number of original boundary component words. -/
public theorem loop_count {current : State original} {requests : List (Request model source)}
    (result : Run current requests) : result.endpoint.loops.length = current.loops.length := by
  induction result
  case done => rfl
  case missing => rfl
  case ambiguous => rfl
  case step current request _ _ _ matched _ _ retained =>
    exact retained.trans (current.advance_loop_count request matched)

/-- Any completed prefix preserves the actual original global Euler count. -/
public theorem euler_eq {current : State original} {requests : List (Request model source)}
    (result : Run current requests) : result.endpoint.owner.eulerCharacteristic = original.eulerCharacteristic :=
  result.endpoint.euler_eq

end Run
end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.Fan
