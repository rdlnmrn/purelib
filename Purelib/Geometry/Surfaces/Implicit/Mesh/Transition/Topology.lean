module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
public import Purelib.Topology.Surface.Triangulation.Retriangulation

/-! # Euler comparison through indexed moves of implicit section meshes -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Triangulation (Retriangulation)

variable {box : Box} {leftInput rightInput : SectionInput box} {equation : Sparse Rational 3}
  {left : Prepared leftInput equation} {right : Prepared rightInput equation}
  {leftProposal : MeshProposal left.flat.source} {rightProposal : MeshProposal right.flat.source}

/-- Read the same Euler characteristic from two actual meshes joined by checked indexed moves.

Both independently prepared meshes remain indexed by their actual sources
of the same polynomial. The path can change the number of triangles and
exchange diagonals, and its endpoints are exactly the two retained owners.
-/
public theorem euler_eq_of_retriangulation (leftMesh : SectionMesh leftProposal)
    (rightMesh : SectionMesh rightProposal) (path : Retriangulation leftMesh.owner rightMesh.owner) :
    leftMesh.euler = rightMesh.euler := by
  rw [leftMesh.euler_eq_owner, rightMesh.euler_eq_owner]
  exact path.euler_eq.symm

/-- Two prepared meshes with checked paths to the same triangulation have equal Euler characteristics. -/
public theorem euler_eq_of_common_retriangulation (leftMesh : SectionMesh leftProposal)
    (rightMesh : SectionMesh rightProposal) {vertices faces : Nat} {common : Triangulation vertices faces}
    (first : Retriangulation leftMesh.owner common) (last : Retriangulation rightMesh.owner common) :
    leftMesh.euler = rightMesh.euler := by
  rw [leftMesh.euler_eq_owner, rightMesh.euler_eq_owner]
  exact first.euler_eq.symm.trans last.euler_eq

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
