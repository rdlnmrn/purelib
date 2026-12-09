module

public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.Partition
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SegmentWord.Vertex

/-! # Ordinary cyclic partitions through retained vertex stars -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Triangulation (SegmentWord)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Contacts

open Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Refinement.Coordinates refined} {retained : Coordinates sewing coordinates} {anchor : Canonical}

/-- Reuse the original partition catalogue and direct joins to resolve vertex-only transitions.

Every original cyclic slot retains its recovered join or its own
obstruction. The extra allowance bounds worklist visits for each
previously unresolved shared vertex.
-/
public def extendWithVertexWalks (contacts : Contacts sewing coordinates retained)
    (internal : coordinates.InternalContacts) (assembly : Incidence meshes)
    (word : SegmentWord vertices.coordinate assembly.triangulation anchor anchor) {budget : Nat}
    (partition : LoopPartition contacts internal assembly word budget) (allowance : Nat) :
    let source := fun entry : NativeEntry contacts internal assembly => entry.2.val
    DependentVector (fun index => PSum (SegmentWord.CompletedJoin source word partition.1.val index)
      (SegmentWord.JoinObstruction source word partition.1.val index allowance)) :=
  SegmentWord.completeJoins (fun entry : NativeEntry contacts internal assembly => entry.2.val)
    word partition.1.val partition.2.1 allowance

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Contacts
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
