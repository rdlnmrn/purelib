module

public import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Holes.Lift
import Purelib.Curves.Superelliptic.Branches.Holes.Continuation
import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes

/-!
# The saved inward branch link as an actual ordinary-edge chain

The original return-orbit positions label its same cached sheet paths.
Every such segment keeps its original source occurrences and actual common
vertex endpoints. Ordered cyclic position words map to the same actual
edge words; the stored complete packet and source list are their exact
whole-link images. No hemisphere or affine chart is identified by counts.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Topology.Polygon
open Purelib.Topology.Chain
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data.Fin.Cyclic

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edgeBank : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edgeBank}
  {refined : Refinement cells} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {boundary : exteriors.HoleBoundary neighbors hole} {continuations : boundary.Continuations identified}
  {lifted : continuations.Lift} {base : Fin degree.value}

/-- Read the same stored incoming sheet at one actual first-return position. -/
@[expose] def linkLabel (cycle : lifted.Cycle base) (position : Fin cycle.orbit.labels.length) : Fin degree.value :=
  cycle.orbit.get position

/-- Read the original common vertex anchoring that same incoming sheet's stored path. -/
@[expose] def linkVertex (cycle : lifted.Cycle base) (position : Fin cycle.orbit.labels.length) : Fin vertices.count :=
  (identified.occurrenceEdge (boundary.occurrence ⟨0, boundary.positive⟩) (cycle.linkLabel position)).start

/-- Read the same complete stored sheet path without lifting or following the return map again. -/
@[expose] def linkSegment (cycle : lifted.Cycle base) (position : Fin cycle.orbit.labels.length) :
    List (Stokes.OrientedEdge vertices.count) := lifted.paths (cycle.linkLabel position)

/-- One inward orbit step is the same actual indexed edge path between its two stored common vertices. -/
theorem link_segment_endpoints (cycle : lifted.Cycle base) (position : Fin cycle.orbit.labels.length) :
    PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish (cycle.linkSegment position)
      (cycle.linkVertex position) (cycle.linkVertex (Successor.cyclicSuccessor cycle.orbit.labels_positive position)) :=
  (lifted.paths_endpoints (cycle.linkLabel position)).castFinish
    (congrArg (fun sheet : Fin degree.value =>
      (identified.occurrenceEdge (boundary.occurrence ⟨0, boundary.positive⟩) sheet).start)
        (cycle.orbit.successor position))

/-- The same original labelled source occurrences read back that entire stored link segment in order. -/
theorem link_segment_sources (cycle : lifted.Cycle base) (position : Fin cycle.orbit.labels.length) :
    (lifted.sources (cycle.linkLabel position)).map LiftedOccurrence.edge = cycle.linkSegment position :=
  (lifted.paths_sources (cycle.linkLabel position)).symm

/-- Every retained link-segment edge remains in the same actual ordinary incidence boundary. -/
theorem link_segment_mem {meshes : identified.Meshes} (cycle : lifted.Cycle base)
    (assembly : Sewing.Vertices.Meshes.Incidence meshes) (position : Fin cycle.orbit.labels.length)
    (edge : Stokes.OrientedEdge vertices.count) (member : edge ∈ cycle.linkSegment position) :
    edge ∈ assembly.triangulation.boundary :=
  lifted.paths_mem assembly (cycle.linkLabel position) edge member

/-- Relabel the original cyclic position path by its same stored sheets. -/
private theorem link_labels_path (cycle : lifted.Cycle base) {positions : List (Fin cycle.orbit.labels.length)}
    {first last : Fin cycle.orbit.labels.length}
    (path : PathEndpoints (fun index => index) (Successor.cyclicSuccessor cycle.orbit.labels_positive)
      positions first last) :
    PathEndpoints (fun index => index) lifted.matching.forward (positions.map cycle.linkLabel)
      (cycle.linkLabel first) (cycle.linkLabel last) := by
  induction path with
  | nil position => exact .nil _
  | @cons position remaining last tail previous =>
      exact .cons (previous.castStart (cycle.orbit.successor position).symm)

/-- Any original cyclic position word maps to actual ordinary edges with the exact mapped endpoints.

The original public path composition law consumes the relabelled word
and each original retained sheet path. Their same path cache determines
the output occurrences in order, without another orbit or continuation.
-/
theorem link_word_endpoints (cycle : lifted.Cycle base) {positions : List (Fin cycle.orbit.labels.length)}
    {first last : Fin cycle.orbit.labels.length}
    (path : PathEndpoints (fun index => index) (Successor.cyclicSuccessor cycle.orbit.labels_positive)
      positions first last) :
    PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
      ((positions.map cycle.linkLabel).flatMap lifted.paths) (cycle.linkVertex first) (cycle.linkVertex last) :=
  (cycle.link_labels_path path).flatMap
    (fun sheet : Fin degree.value =>
      (identified.occurrenceEdge (boundary.occurrence ⟨0, boundary.positive⟩) sheet).start)
    lifted.paths (fun sheet => lifted.paths_endpoints sheet)

/-- The same local chain correspondence preserves the pointwise integral vertex boundary.

The actual mapped edge word has the final original common vertex minus
its initial one. This is finite telescoping on that exact retained word,
without a quotient homology or a count-based surface identification.
-/
theorem link_word_boundary (cycle : lifted.Cycle base) {positions : List (Fin cycle.orbit.labels.length)}
    {first last : Fin cycle.orbit.labels.length}
    (path : PathEndpoints (fun index => index) (Successor.cyclicSuccessor cycle.orbit.labels_positive)
      positions first last) (vertex : Fin vertices.count) :
    PathBoundary.wordBoundaryAt Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
      ((positions.map cycle.linkLabel).flatMap lifted.paths) vertex =
        PathBoundary.vertexIndicator (cycle.linkVertex last) vertex -
          PathBoundary.vertexIndicator (cycle.linkVertex first) vertex :=
  PathBoundary.wordBoundaryAt_eq_endpoints (cycle.link_word_endpoints path) vertex

/-- Reading all stored orbit positions preserves the same complete ordered block word. -/
private theorem orbit_word {Entry : Type} (cycle : lifted.Cycle base) (read : Fin degree.value → List Entry) :
    cycle.orbit.labels.flatMap read =
      (List.ofFn (fun position : Fin cycle.orbit.labels.length => read (cycle.linkLabel position))).flatten := by
  have labels : List.ofFn cycle.linkLabel = cycle.orbit.labels := OfFn.Basic.ofFn_getElem cycle.orbit.labels
  have mapped := OfFn.Basic.map_ofFn (function := cycle.linkLabel) (transform := read)
  exact (Flatten.flatMap_eq cycle.orbit.labels read).trans
    ((congrArg (fun word : List (Fin degree.value) => (word.map read).flatten) labels.symm).trans
      (congrArg (fun blocks : List (List Entry) => blocks.flatten) mapped))

/-- The same already stored complete packet is exactly the whole original cyclic link word.

This readback permits use of cycle.edges directly. It is not a second
materialization of its path concatenation or its return-orbit scan.
-/
theorem link_word_eq (cycle : lifted.Cycle base) :
    cycle.edges = (List.ofFn cycle.linkSegment).flatten :=
  cycle.edges_eq.trans (cycle.orbit_word lifted.paths)

/-- The same already stored packet sources retain all link blocks, including their original face and sheet owners. -/
theorem link_sources_eq (cycle : lifted.Cycle base) :
    cycle.sources = (List.ofFn (fun position : Fin cycle.orbit.labels.length =>
      lifted.sources (cycle.linkLabel position))).flatten :=
  cycle.sources_eq.trans (cycle.orbit_word lifted.sources)

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
