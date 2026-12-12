module

public import Purelib.Geometry.Rectangle.Partition.Mesh
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridBoundary
public import Purelib.Polynomial.Clearance.Box.Region

/-!
# Coordinate meshes of the original punctured branch grid

The shared rectangular mesh retains the exact original punctured-face owner,
ordinary parents and dyadic leaves. Each leaf inherits its original parent's
polynomial clearance. The actual boundary retains the enclosing perimeter
and the inward-oriented original branch-hole contributions.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridMesh

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Polygon.Stokes
open Purelib.Curves.Hyperelliptic
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches : BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches higher}

/-- A shared refined rectangle retaining its same original ordinary-face owner and box refinement. -/
abbrev RegularLeaf (bank : BranchCellBank curve branches higher) :=
  Mesh.Leaf (fun face : RegularFace bank => face.cell.box)

namespace RegularLeaf

/-- Restrict the retained original parent's polynomial margin to its actual refining leaf. -/
@[expose] def clearance (leaf : RegularLeaf bank) : Clearance.Box.Region.RegionClearance curve.polynomial leaf.box :=
  leaf.parent.clearance.restrict leaf.refines

/-- Leaf clearance retains the same original parent's cached positive bound. -/
theorem clearance_bound (leaf : RegularLeaf bank) : leaf.clearance.bound = leaf.parent.clearance.bound := rfl

end RegularLeaf

/-- The common coordinate mesh indexed by the exact original punctured-face owner and ordinary-face spine. -/
abbrev PuncturedMesh (faces : PuncturedFaces bank) (depth : Nat) :=
  Mesh faces faces.regulars (fun face => face.cell.box) depth

namespace PuncturedMesh

variable {faces : PuncturedFaces bank} {depth : Nat}

/-- Build the shared incidence-certified coordinate mesh on the same original ordinary-face bank. -/
@[expose] def build (faces : PuncturedFaces bank) (depth : Nat) : PuncturedMesh faces depth :=
  Mesh.build faces faces.regulars (fun face => face.cell.box) (fun face => face.cell.box_proper) depth

/-- The shared primitive boundary readings on the original horizontal and vertical grid edges. -/
abbrev primitiveEdges := Mesh.primitiveEdges

/-- The actual coordinate-mesh boundary equals the same original regular-cell boundary sum. -/
theorem boundary_eq_regular (surface : PuncturedMesh faces depth)
    (primitive : Gaussian.Basic.Canonical → PrimitivePoint) :
    edgeListArea (fun vertex => primitive (surface.mesh.coordinate vertex)) surface.mesh.triangulation.boundary =
      Geometry.Grid.CellBoundary.sumValues (fun face => (primitiveEdges primitive depth).cellBoundary face.cell)
        faces.regulars := surface.boundary_eq_parents primitive

/-- The retained coordinate-mesh boundary equals its actual exterior perimeter and inward original branch-hole walks. -/
theorem boundary_eq_exterior_sub_holes (surface : PuncturedMesh faces depth)
    (primitive : Gaussian.Basic.Canonical → PrimitivePoint) :
    edgeListArea (fun vertex => primitive (surface.mesh.coordinate vertex)) surface.mesh.triangulation.boundary =
      (primitiveEdges primitive depth).perimeter bank.grid +
        Geometry.Grid.CellBoundary.sumValues (fun hole => (primitiveEdges primitive depth).walk hole.inwardBoundary)
          faces.holes := by
  rw [boundary_eq_regular surface primitive]
  have regular := Geometry.Grid.CellBoundary.sumValues_congr
    (fun face : RegularFace bank => (primitiveEdges primitive depth).walk face.boundary)
    (fun face => (primitiveEdges primitive depth).cellBoundary face.cell) faces.regulars
    (fun face _ => Geometry.Grid.CellBoundary.Cell.boundaryWalk_value face.cell face.member _)
  rw [← regular]
  exact faces.boundary_eq_exterior_sub_holes _

end PuncturedMesh

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridMesh
