module

public import Purelib.Curves.Superelliptic.Branches.Holes.Continuation
import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Membership
import Purelib.Topology.Chain.PathBoundary.Cyclic

/-! The original cyclic continuation bank lifts every retained inward hole
occurrence in order. One materialized index spine and return bijection
supply the complete labelled paths. Each source retains its original
position, incoming sheet and actual local and common indexed edges.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {boundary : exteriors.HoleBoundary neighbors hole}

set_option genInjectivity false in
/-- An actual indexed hole-edge lift retaining its original bounded position and source-sheet label.

The original inward word and common vertex identification remain parents.
The stored indexed edge is exactly the lift of that same occurrence and
sheet, so downstream curve programs consume the original labels directly.
-/
structure LiftedOccurrence (boundary : exteriors.HoleBoundary neighbors hole)
    (identified : sewing.Vertices vertices) : Type where
  /-- The retained original bounded position in the inward hole word. -/
  position : Fin boundary.keys.length
  /-- The retained incoming sheet computed by the original continuation path. -/
  sheet : Fin degree.value
  /-- The retained local indexed edge with its occurrence lift equality. -/
  localEdgeData : {edge : Stokes.OrientedEdge (refined.mesh (boundary.occurrence position).face).vertices.count //
    edge = (boundary.occurrence position).entry.1.indexedEdge (boundary.occurrence position).entry.2 sheet}
  /-- The retained common-bank indexed edge with its cell-map equality. -/
  edgeData : {edge : Stokes.OrientedEdge vertices.count //
    edge = VertexSewing.OrientedEdge.map (identified.cellMap (boundary.occurrence position).face) localEdgeData.val}

namespace LiftedOccurrence

/-- Read the original cached local indexed edge before its common-bank identification. -/
@[expose] def localEdge (source : boundary.LiftedOccurrence identified) :
    Stokes.OrientedEdge (refined.mesh (boundary.occurrence source.position).face).vertices.count :=
  source.localEdgeData.val

/-- The retained local edge is the same original signed occurrence's lift at its stored incoming sheet. -/
theorem localEdge_eq (source : boundary.LiftedOccurrence identified) :
    source.localEdge = (boundary.occurrence source.position).entry.1.indexedEdge
      (boundary.occurrence source.position).entry.2 source.sheet := source.localEdgeData.property

/-- Read the original cached indexed edge without mapping its occurrence again. -/
@[expose] def edge (source : boundary.LiftedOccurrence identified) : Stokes.OrientedEdge vertices.count :=
  source.edgeData.val

/-- The common indexed edge is exactly the stored identification of its same original cached local edge. -/
theorem mapped_eq (source : boundary.LiftedOccurrence identified) :
    source.edge = VertexSewing.OrientedEdge.map
      (identified.cellMap (boundary.occurrence source.position).face) source.localEdge := source.edgeData.property

/-- The retained edge is the same original occurrence's actual lift at its stored source sheet. -/
theorem edge_eq (source : boundary.LiftedOccurrence identified) :
    source.edge = identified.occurrenceEdge (boundary.occurrence source.position) source.sheet :=
  source.mapped_eq.trans (congrArg
    (VertexSewing.OrientedEdge.map (identified.cellMap (boundary.occurrence source.position).face)) source.localEdge_eq)

/-- The retained common indexed edge has the original signed occurrence's exact directed base coordinates. -/
theorem coordinates (source : boundary.LiftedOccurrence identified) :
    (vertices.coordinate source.edge.start, vertices.coordinate source.edge.finish) =
      (boundary.occurrence source.position).key :=
  (congrArg (fun edge : Stokes.OrientedEdge vertices.count =>
    (vertices.coordinate edge.start, vertices.coordinate edge.finish)) source.edge_eq).trans
      (identified.occurrenceEdge_coordinates (boundary.occurrence source.position) source.sheet)

/-- Cache one original occurrence's actual indexed lift with its unchanged position and incoming sheet. -/
@[expose] def ofPosition (boundary : exteriors.HoleBoundary neighbors hole) (identified : sewing.Vertices vertices)
    (position : Fin boundary.keys.length) (sheet : Fin degree.value) : boundary.LiftedOccurrence identified :=
  let occurrence := boundary.occurrence position
  let localEdge := occurrence.entry.1.indexedEdge occurrence.entry.2 sheet
  let edge := VertexSewing.OrientedEdge.map (identified.cellMap occurrence.face) localEdge
  ⟨position, sheet, ⟨localEdge, rfl⟩, ⟨edge, rfl⟩⟩

end LiftedOccurrence

namespace Continuations

/-- Lift the retained original word while storing every actual incoming label and its same indexed edge.

Structural recursion follows the original positional tail. Each cached
continuation supplies the next incoming sheet once; the resulting row
retains both the original occurrence and its already mapped indexed edge.
-/
@[expose] def sourceWord (continuations : boundary.Continuations identified) :
    List (Fin boundary.keys.length) → Fin degree.value → List (boundary.LiftedOccurrence identified)
  | [], _ => []
  | index :: remaining, sheet =>
      LiftedOccurrence.ofPosition boundary identified index sheet ::
        sourceWord continuations remaining ((continuations.get index).matching.forward sheet)

/-- Read the actual indexed edges of the original labelled lift in their retained order. -/
@[expose] def liftWord (continuations : boundary.Continuations identified)
    (positions : List (Fin boundary.keys.length)) (sheet : Fin degree.value) :
    List (Stokes.OrientedEdge vertices.count) :=
  (continuations.sourceWord positions sheet).map LiftedOccurrence.edge

/-- Every original bounded occurrence contributes exactly one ordered indexed edge. -/
theorem liftWord_length (continuations : boundary.Continuations identified)
    (positions : List (Fin boundary.keys.length)) (sheet : Fin degree.value) :
    (continuations.liftWord positions sheet).length = positions.length := by
  induction positions generalizing sheet with
  | nil => rfl
  | cons index remaining ih => exact congrArg Nat.succ (ih ((continuations.get index).matching.forward sheet))

/-- Lifting a retained positional path gives the exact actual common endpoints of its stored continuation fold. -/
theorem liftWord_endpoints (continuations : boundary.Continuations identified)
    {positions : List (Fin boundary.keys.length)} {first last : Fin boundary.keys.length}
    (path : PathEndpoints (fun index => index) boundary.next positions first last) (sheet : Fin degree.value) :
    PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish (continuations.liftWord positions sheet)
      (identified.occurrenceEdge (boundary.occurrence first) sheet).start
      (identified.occurrenceEdge (boundary.occurrence last)
        ((Fin.Bijection.along (fun index => (continuations.get index).matching) positions).forward sheet)).start := by
  induction path generalizing sheet with
  | nil index => exact .nil _
  | @cons index remaining last tail ih =>
      exact .cons ((ih ((continuations.get index).matching.forward sheet)).castStart
        ((continuations.get index).edge_eq sheet).symm)

/-- Every lifted occurrence word reads back the same original directed coordinate keys in their retained order. -/
theorem liftWord_coordinates (continuations : boundary.Continuations identified)
    (positions : List (Fin boundary.keys.length)) (sheet : Fin degree.value) :
    (continuations.liftWord positions sheet).map
        (fun edge => (vertices.coordinate edge.start, vertices.coordinate edge.finish)) =
      positions.map (fun index => (boundary.occurrence index).key) := by
  induction positions generalizing sheet with
  | nil => rfl
  | cons index remaining ih =>
      exact congrArg₂ List.cons (identified.occurrenceEdge_coordinates (boundary.occurrence index) sheet)
        (ih ((continuations.get index).matching.forward sheet))

/-- Every lifted indexed edge retains an original bounded word position and its actual source-sheet label. -/
theorem liftWord_origin (continuations : boundary.Continuations identified)
    (positions : List (Fin boundary.keys.length)) (sheet : Fin degree.value)
    (edge : Stokes.OrientedEdge vertices.count) (member : edge ∈ continuations.liftWord positions sheet) :
    ∃ index ∈ positions, ∃ source, identified.occurrenceEdge (boundary.occurrence index) source = edge := by
  induction positions generalizing sheet with
  | nil => cases member
  | cons index remaining ih =>
      rcases Membership.mem_cons.mp member with same | member
      · exact ⟨index, List.mem_cons_self, sheet, same.symm⟩
      · obtain ⟨original, included, source, same⟩ := ih _ member
        exact ⟨original, List.mem_cons_of_mem _ included, source, same⟩

/-- Every source-sheet lift of a retained original position occurs in the same complete initial-sheet path family. -/
theorem liftWord_contains (continuations : boundary.Continuations identified)
    (positions : List (Fin boundary.keys.length)) (index : Fin boundary.keys.length) (member : index ∈ positions)
    (sheet : Fin degree.value) :
    ∃ start, identified.occurrenceEdge (boundary.occurrence index) sheet ∈ continuations.liftWord positions start := by
  induction positions with
  | nil => cases member
  | cons head remaining ih =>
      rcases Membership.mem_cons.mp member with same | member
      · cases same
        exact ⟨sheet, List.mem_cons_self⟩
      · obtain ⟨start, retained⟩ := ih member
        refine ⟨(continuations.get head).matching.backward start, List.mem_cons_of_mem _ ?_⟩
        rewrite [(continuations.get head).matching.forward_backward]
        exact retained

set_option genInjectivity false in
/-- The original occurrence spine, actual inward return bijection and materialized complete sheet-path family.

The same continuation bank remains the parent. The folded return map and
labelled paths consume one stored position spine. Each labelled occurrence
retains its original position, incoming sheet and actual local and common
indexed edges. The indexed path vector reads those same cached edges. One
base turn may change the starting sheet, as recorded by the return map.
-/
structure Lift (continuations : boundary.Continuations identified) : Type where
  /-- The retained original bounded position spine. -/
  positions : List (Fin boundary.keys.length)
  /-- The retained complete inward return bijection folded over the position spine. -/
  matching : Fin.Bijection degree.value degree.value
  /-- The materialized labelled occurrence paths for every starting sheet. -/
  sources : Data.Vector (List (boundary.LiftedOccurrence identified)) degree.value
  /-- The materialized indexed sheet paths with defining equations for all retained fields. -/
  pathsData : {paths : Data.Vector (List (Stokes.OrientedEdge vertices.count)) degree.value //
    positions = List.ofFn (fun index : Fin boundary.keys.length => index) ∧
    matching = Fin.Bijection.along (fun index => (continuations.get index).matching) positions ∧
    (∀ sheet, sources sheet = continuations.sourceWord positions sheet) ∧
    ∀ sheet, paths sheet = (sources sheet).map LiftedOccurrence.edge}

namespace Lift

/-- Materialize all original inward sheet paths and the same complete return map from one stored continuation bank. -/
def ofContinuations (continuations : boundary.Continuations identified) : continuations.Lift :=
  let positions := List.ofFn fun index : Fin boundary.keys.length => index
  let matching := Fin.Bijection.along (fun index => (continuations.get index).matching) positions
  let sources := Vector.Basic.vectorOfFn fun sheet => continuations.sourceWord positions sheet
  let paths := Vector.Basic.vectorOfFn fun sheet => (sources sheet).map LiftedOccurrence.edge
  ⟨positions, matching, sources, ⟨paths, rfl, rfl,
    Vector.Basic.vectorOfFn_apply _, Vector.Basic.vectorOfFn_apply _⟩⟩

variable {continuations : boundary.Continuations identified}

/-- Read the same materialized complete indexed sheet-path vector without lifting its original moves again. -/
@[expose] def paths (lifted : continuations.Lift) :
    Data.Vector (List (Stokes.OrientedEdge vertices.count)) degree.value := lifted.pathsData.val

/-- The original stored indexed path reads precisely the edges of its same retained labelled occurrences. -/
theorem paths_sources (lifted : continuations.Lift) (sheet : Fin degree.value) :
    lifted.paths sheet = (lifted.sources sheet).map LiftedOccurrence.edge := lifted.pathsData.property.2.2.2 sheet

/-- The labelled path is the actual continuation of the same stored positional spine and incoming sheet. -/
theorem sources_eq (lifted : continuations.Lift) (sheet : Fin degree.value) :
    lifted.sources sheet = continuations.sourceWord lifted.positions sheet := lifted.pathsData.property.2.2.1 sheet

/-- The retained position spine visits each original bounded inward-word occurrence once in order. -/
theorem positions_eq (lifted : continuations.Lift) :
    lifted.positions = List.ofFn (fun index : Fin boundary.keys.length => index) := lifted.pathsData.property.1

/-- The retained return map folds the same original continuation rows over the same stored position spine. -/
theorem matching_eq (lifted : continuations.Lift) :
    lifted.matching = Fin.Bijection.along (fun index => (continuations.get index).matching) lifted.positions :=
  lifted.pathsData.property.2.1

/-- The retained return map agrees with original signed moves and corner transports in stored order. -/
@[expose] def TransportAgreement (lifted : continuations.Lift) : Prop :=
  ∀ sheet, lifted.matching.forward sheet =
    (Fin.Bijection.along (fun index => boundary.transport index (boundary.next index) (boundary.key_adjacent index))
      lifted.positions).forward sheet

/-- Every retained return map follows its actual computed moves and corner transports. -/
theorem transport_agreement (lifted : continuations.Lift) : lifted.TransportAgreement := by
  unfold TransportAgreement
  intro sheet
  rewrite [lifted.matching_eq]
  exact Fin.Bijection.along_congr _ _ lifted.positions
    (fun index _ label => congrArg (fun matching : Fin.Bijection degree.value degree.value => matching.forward label)
      ((continuations.get index).matching_eq (boundary.key_adjacent index))) sheet

/-- Each retained sheet path is the actual lift of the same stored original occurrence spine. -/
theorem paths_eq (lifted : continuations.Lift) (sheet : Fin degree.value) :
    lifted.paths sheet = continuations.liftWord lifted.positions sheet :=
  (lifted.paths_sources sheet).trans (congrArg (List.map LiftedOccurrence.edge) (lifted.sources_eq sheet))

/-- Each stored sheet path has the original inward-word length without dropping or repeating an occurrence. -/
theorem paths_length (lifted : continuations.Lift) (sheet : Fin degree.value) :
    (lifted.paths sheet).length = boundary.keys.length := by
  rewrite [lifted.paths_eq sheet, continuations.liftWord_length, lifted.positions_eq]
  exact OfFn.Basic.length_ofFn

/-- The exact indexed endpoint law of a stored inward path at its original source and computed return sheet. -/
@[expose] def Endpoints (lifted : continuations.Lift) (sheet : Fin degree.value) : Prop :=
    PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish (lifted.paths sheet)
      (identified.occurrenceEdge (boundary.occurrence ⟨0, boundary.positive⟩) sheet).start
      (identified.occurrenceEdge (boundary.occurrence ⟨0, boundary.positive⟩)
        (lifted.matching.forward sheet)).start

/-- Each actual retained path starts at its original first source sheet and ends at its same computed return sheet. -/
theorem paths_endpoints (lifted : continuations.Lift) (sheet : Fin degree.value) : lifted.Endpoints sheet := by
  unfold Endpoints
  rewrite [lifted.paths_eq sheet, lifted.matching_eq]
  apply continuations.liftWord_endpoints
  exact lifted.positions_eq.symm ▸ PathEndpoints.cyclic_indices boundary.positive

/-- Every retained sheet path reads back exactly the same original complete inward hole coordinate word. -/
theorem paths_coordinates (lifted : continuations.Lift) (sheet : Fin degree.value) :
    (lifted.paths sheet).map (fun edge => (vertices.coordinate edge.start, vertices.coordinate edge.finish)) =
      boundary.keys := by
  rewrite [lifted.paths_eq sheet, continuations.liftWord_coordinates, lifted.positions_eq, OfFn.Basic.map_ofFn]
  exact (OfFn.Basic.ofFn_congr (fun index => boundary.key_eq index)).trans (OfFn.Basic.ofFn_getElem boundary.keys)

/-- Every edge of every retained lifted hole path lies on the same actual remaining incidence boundary. -/
theorem paths_mem {meshes : identified.Meshes} (lifted : continuations.Lift)
    (assembly : Sewing.Vertices.Meshes.Incidence meshes) (sheet : Fin degree.value)
    (edge : Stokes.OrientedEdge vertices.count) (member : edge ∈ lifted.paths sheet) :
    edge ∈ assembly.triangulation.boundary := by
  obtain ⟨index, _, source, same⟩ := continuations.liftWord_origin lifted.positions sheet edge
    (lifted.paths_eq sheet ▸ member)
  exact same ▸ boundary.edge_mem assembly index source

/-- Every retained original inward occurrence at every source sheet belongs to one of the same stored sheet paths. -/
theorem contains (lifted : continuations.Lift) (index : Fin boundary.keys.length) (sheet : Fin degree.value) :
    ∃ start, identified.occurrenceEdge (boundary.occurrence index) sheet ∈ lifted.paths start := by
  have member : index ∈ lifted.positions :=
    lifted.positions_eq.symm ▸ OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
  obtain ⟨start, retained⟩ := continuations.liftWord_contains lifted.positions index member sheet
  refine ⟨start, ?_⟩
  rewrite [lifted.paths_eq start]
  exact retained

end Lift

end Continuations

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
