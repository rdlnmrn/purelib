module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Vertex
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Schedule.Whole
public import Purelib.Data.Vector.Dependent

/-! # Schedule the exact affine section plane crossings by original paired edge -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior (Schedule)
open AffineFaceCut (EdgeCrossing EdgeInspection checkEdge oldPosition)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}

/-- The materialized inspection of every actual original paired cell under the same cutting plane. -/
public abbrev PlaneEdgeBank (mesh : SectionMesh proposal) (plane : Plane3 Rational) :=
  DependentVector (fun pair : Fin mesh.owner.internalEdges.length => EdgeInspection mesh plane pair)

/-- Read the exact affine endpoints once for each actual original paired cell. -/
public def checkPlaneEdges (mesh : SectionMesh proposal) (plane : Plane3 Rational) : PlaneEdgeBank mesh plane :=
  DependentVector.ofFn (checkEdge mesh plane)

/-- Each checked entry retains the inspection of the same actual original paired edge. -/
public theorem checkPlaneEdges_get (mesh : SectionMesh proposal) (plane : Plane3 Rational)
    (pair : Fin mesh.owner.internalEdges.length) :
    (checkPlaneEdges mesh plane).get pair = checkEdge mesh plane pair :=
  DependentVector.ofFn_get (checkEdge mesh plane) pair

namespace PlaneEdgeBank

variable {mesh : SectionMesh proposal} {plane : Plane3 Rational} {face : Fin prepared.flat.faceCount}

/-- Supply new positions to the paired split schedule using the retained original edge inspections. -/
@[expose] public def sample (bank : PlaneEdgeBank mesh plane) (pair : Fin mesh.owner.internalEdges.length) :
    Option (Vector3 Rational) := (bank.get pair).sample

/-- Every incident strict interior crossing uses the same exact original scheduled sample. -/
public theorem sample_eq (bank : PlaneEdgeBank mesh plane) (saved : EdgeCrossing mesh plane) :
    bank.sample saved.pair = some saved.point := (bank.get saved.pair).sample_eq saved rfl

/-- The actual split schedule of this precise checked bank and original section mesh positions. -/
public abbrev Run (bank : PlaneEdgeBank mesh plane) :=
  Schedule.Whole mesh.manifold.incidence (oldPosition prepared proposal) bank.sample

/-- Execute the exact interior crossings of the same retained original paired edge bank. -/
@[expose] public def run (bank : PlaneEdgeBank mesh plane) : bank.Run :=
  Schedule.runWhole mesh.manifold.incidence (oldPosition prepared proposal) bank.sample

/-- A strictly interior incident crossing gets the same original paired vertex in the final bank. -/
public theorem inserted_crossing (bank : PlaneEdgeBank mesh plane) (saved : bank.Run)
    (crossing : EdgeCrossing mesh plane) :
    ∃ vertex, saved.inserted crossing.pair = some vertex ∧
      proposal.vertexCount ≤ vertex.val ∧ saved.point vertex = crossing.point :=
  saved.inserted_read crossing.pair crossing.point (bank.sample_eq crossing)

/-- Both ends of each retained transverse face chord read their same scheduled physical points. -/
public theorem inserted_transverse (bank : PlaneEdgeBank mesh plane) (saved : bank.Run)
    (cut : AffineFaceCut mesh face plane) (exit : Bool) :
    ∃ vertex, saved.inserted (cut.endpointPair exit) = some vertex ∧
      proposal.vertexCount ≤ vertex.val ∧ saved.point vertex = cut.endpoint exit := by
  rcases bank.inserted_crossing saved (cut.edgeCrossing exit) with ⟨vertex, placed, appended, point⟩
  rw [cut.edgeCrossing_pair exit] at placed
  exact ⟨vertex, placed, appended, point.trans (cut.edgeCrossing_point exit)⟩

/-- The opposite-edge end of each retained vertex chord reads its same scheduled physical point. -/
public theorem inserted_vertexChord (bank : PlaneEdgeBank mesh plane) (saved : bank.Run) {vertex : Fin 3}
    (chord : AffineVertexChord mesh face plane vertex) :
    ∃ appended, saved.inserted chord.split.selected = some appended ∧
      proposal.vertexCount ≤ appended.val ∧ saved.point appended = chord.point 1 := by
  rcases bank.inserted_crossing saved chord.edgeCrossing with ⟨appended, placed, isNew, point⟩
  rw [chord.edgeCrossing_pair] at placed
  exact ⟨appended, placed, isNew, point.trans chord.edgeCrossing_point⟩

/-- The exact paired crossing schedule of the closed section remains closed. -/
public theorem closed (bank : PlaneEdgeBank mesh plane) (saved : bank.Run) :
    saved.triangulation.2.2.boundary.length = 0 := saved.boundary_count.trans mesh.closed

/-- The actual scheduled triangulation preserves the source section's independent Euler count. -/
public theorem euler_eq (bank : PlaneEdgeBank mesh plane) (saved : bank.Run) :
    saved.triangulation.2.2.eulerCharacteristic = mesh.euler := saved.euler_eq.trans mesh.euler_eq_owner.symm

end PlaneEdgeBank

/-- Compute and execute the original-edge plane cut with the exact retained request bank and endpoint. -/
public def schedulePlane (mesh : SectionMesh proposal) (plane : Plane3 Rational) :
    (bank : PlaneEdgeBank mesh plane) × bank.Run :=
  let bank := checkPlaneEdges mesh plane
  ⟨bank, bank.run⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
