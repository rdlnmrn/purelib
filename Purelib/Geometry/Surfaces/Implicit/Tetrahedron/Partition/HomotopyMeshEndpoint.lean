module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyMeshRetained
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Matching.Physical
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Matching.Physical.Axis
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation

/-! # Exact physical attachment to an original endpoint section -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.AtTime.RetainedMesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Polynomial.Multivariate (Sparse)
open SectionInput (Prepared)

variable {box : Box} {first last : box.Partition} {input : SectionInput box} {equation : Sparse Rational 3}
  {source : SectionVolume equation first} {target : SectionVolume equation last}
  {shared : CommonRefinement first last} {saved : Samples source target shared}
  {time : Rational} {sample : AtTime saved time} {proper : box.Proper} {attempt : MeshCheck sample proper}

/-- Attach an original prepared mesh to the retained common physical section by exact indexed geometry.

Both sides keep their own ambient positions and edge-root clocks. The
comparison checks their original vertices, cyclic faces and paired
occurrences. It retains the first mismatch if an actual subdivision
changes these indexed occurrences.
-/
public def checkPhysicalAlignment (common : RetainedMesh attempt) (original : Prepared input equation)
    {proposal : MeshProposal original.flat.source} (mesh : SectionMesh proposal) :
    mesh.PhysicalCheck common.mesh original.ambient.proposal.positions saved.ambient.proposal.positions :=
  mesh.checkPhysicalAlignment common.mesh original.ambient.proposal.positions saved.ambient.proposal.positions

/-- Attach an original mesh across a possible retriangulation of its lower cap.

The nominated coordinate plane is checked against all actual faces.
Both physical selected cuts keep their exact directed seam and
complementary face readings and compare their independent regional
Euler counts.
-/
public def checkAxisReplacement (common : RetainedMesh attempt) (original : Prepared input equation)
    {proposal : MeshProposal original.flat.source} (mesh : SectionMesh proposal)
    (axis : Fin 3) (level : Rational) :
    SectionMesh.AxisReplacement mesh common.mesh
      (fun vertex => (proposal.keys vertex).position original.ambient.proposal.positions)
      (fun vertex => ((MeshProposal.ofSource common.flat.source).keys vertex).position saved.ambient.proposal.positions)
      axis level :=
  mesh.checkAxisReplacement common.mesh
    (fun vertex => (proposal.keys vertex).position original.ambient.proposal.positions)
    (fun vertex => ((MeshProposal.ofSource common.flat.source).keys vertex).position saved.ambient.proposal.positions)
    axis level

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.AtTime.RetainedMesh
