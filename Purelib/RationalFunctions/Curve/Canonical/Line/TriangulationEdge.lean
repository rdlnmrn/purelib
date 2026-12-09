module

public import Purelib.Topology.Mesh.CoordinateTriangulation
public import Purelib.Topology.Surface.Triangulation.Boundary.Components
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Data.Vector.Dependent
import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Nodup

/-! # Directed affine geometry of original indexed coordinate edges -/

public section

namespace Purelib.Topology.Mesh.CoordinateTriangulation

open Purelib.Data.Gaussian.Basic (Canonical gaussian_eq_of_sub_eq_zero)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {triangles : List CoordinateTriangle} {mesh : CoordinateTriangulation triangles}
  {gluing : Gluing mesh.triangulation}
  {orders : Purelib.Data.Vector (LinkOrder mesh.triangulation) mesh.vertices.length}

/-- The actual affine curve of an original directed face edge. -/
def edgeCurve (mesh : CoordinateTriangulation triangles) (corner : Corner mesh.triangulation) : RationalCurve :=
  Line.segment (mesh.coordinate corner.vertex) (mesh.coordinate corner.next.vertex)

/-- The original affine position has a nonzero literal denominator at every parameter. -/
theorem edgeCurve_defined (mesh : CoordinateTriangulation triangles)
    (corner : Corner mesh.triangulation) (time : Rational) : (mesh.edgeCurve corner).denominatorAt time ≠ 0 :=
  Line.segment_defined _ _ time

/-- The actual original affine curve reads both original endpoint labels. -/
theorem edgeCurve_endpoints (mesh : CoordinateTriangulation triangles) (corner : Corner mesh.triangulation) :
    (mesh.edgeCurve corner).point 0 = mesh.coordinate corner.vertex ∧
      (mesh.edgeCurve corner).point 1 = mesh.coordinate corner.next.vertex :=
  Line.segment_endpoints _ _

/-- Both retained formal derivatives of one original directed face edge. -/
abbrev EdgeJets (mesh : CoordinateTriangulation triangles) (corner : Corner mesh.triangulation) :=
  (first : (mesh.edgeCurve corner).Differential) × first.tangentCurve.Differential

/-- Construct the rational affine curve and both of its actual formal jets once. -/
def edgeJets (mesh : CoordinateTriangulation triangles) (corner : Corner mesh.triangulation) :
    mesh.EdgeJets corner :=
  let first := RationalCurve.Differential.ofCurve (mesh.edgeCurve corner)
  ⟨first, .ofCurve first.tangentCurve⟩

/-- Read the first jet as the exact directed displacement of the two original vertex coordinates. -/
theorem edgeJet_tangent (mesh : CoordinateTriangulation triangles) (corner : Corner mesh.triangulation)
    (jets : mesh.EdgeJets corner) (time : Rational) :
    jets.1.tangent time = mesh.coordinate corner.next.vertex - mesh.coordinate corner.vertex :=
  Line.segment_tangent _ _ jets.1 time

/-- A checked directed affine edge in a compact vertex bank has nonzero tangent at every parameter. -/
theorem edgeJet_nonzero (checked : Incidence gluing) (unique : mesh.vertices.Nodup)
    (corner : Corner mesh.triangulation) (jets : mesh.EdgeJets corner) (time : Rational) : jets.1.tangent time ≠ 0 := by
  intro zero
  have equal := gaussian_eq_of_sub_eq_zero ((mesh.edgeJet_tangent corner jets time).symm.trans zero)
  apply Corner.edge_nonloop checked.distinctFaces corner
  apply Fin.ext
  exact Nodup.getElem_index_injective unique corner.vertex.isLt corner.next.vertex.isLt equal.symm

/-- Enumerate every original face edge's cached formal jets in original bounded corner-code order. -/
def edgeBank (mesh : CoordinateTriangulation triangles) :
    DependentVector (fun index : Fin (triangles.length * 3) =>
      mesh.EdgeJets (Corner.ofCode mesh.triangulation index)) :=
  DependentVector.ofFn fun index => mesh.edgeJets (Corner.ofCode mesh.triangulation index)

/-- Read an arbitrary original edge through its exact original bounded bank position. -/
def edgeBankGet (mesh : CoordinateTriangulation triangles)
    (bank : DependentVector (fun index : Fin (triangles.length * 3) =>
      mesh.EdgeJets (Corner.ofCode mesh.triangulation index)))
    (corner : Corner mesh.triangulation) : mesh.EdgeJets corner :=
  corner.ofCode_code ▸ bank.get corner.code

/-- Actual paired seam endpoints force exact reversal of the two original affine clocks. -/
theorem edgeCurve_reverse (checked : Incidence gluing) (first last : Corner mesh.triangulation)
    (paired : checked.mate first = some last) (time : Rational) :
    (mesh.edgeCurve last).point time = (mesh.edgeCurve first).point (1 - time) := by
  have reversed := checked.mate_edge first last paired
  have starts := congrArg Stokes.OrientedEdge.start reversed
  have finishes := congrArg Stokes.OrientedEdge.finish reversed
  change last.vertex = first.next.vertex at starts
  change last.next.vertex = first.vertex at finishes
  unfold edgeCurve
  rewrite [starts, finishes]
  exact Line.segment_reverse _ _ time

/-- The same original edge caches supply both denominator domains and the checked seam reversal. -/
theorem edgeCurve_seam (checked : Incidence gluing) (first last : Corner mesh.triangulation)
    (paired : checked.mate first = some last) :
    ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      (mesh.edgeCurve first).denominatorAt (1 - time) ≠ 0 ∧
      (mesh.edgeCurve last).denominatorAt time ≠ 0 ∧
      (mesh.edgeCurve last).point time = (mesh.edgeCurve first).point (1 - time) :=
  fun time _ _ => ⟨mesh.edgeCurve_defined first _, mesh.edgeCurve_defined last _,
    edgeCurve_reverse checked first last paired time⟩

/-- Read the actual directed exterior occurrence of this original mesh. -/
def exteriorCurve (surface : Manifold gluing orders) (slot : Fin mesh.triangulation.boundary.length) :
    RationalCurve :=
  mesh.edgeCurve (surface.incidence.boundaryCorner slot)

/-- Read the original boundary edge's retained first and second jets out of the same complete face bank. -/
def exteriorJets (surface : Manifold gluing orders)
    (bank : DependentVector (fun index : Fin (triangles.length * 3) =>
      mesh.EdgeJets (Corner.ofCode mesh.triangulation index)))
    (slot : Fin mesh.triangulation.boundary.length) :
    mesh.EdgeJets (surface.incidence.boundaryCorner slot) :=
  mesh.edgeBankGet bank (surface.incidence.boundaryCorner slot)

/-- Actual consecutive exterior endpoint labels give one common original physical vertex. -/
theorem exterior_join {surface : Manifold gluing orders} (boundary : BoundaryComponents surface)
    (slot : Fin mesh.triangulation.boundary.length) :
    (exteriorCurve surface slot).point 1 =
      (exteriorCurve surface (boundary.traversal.forward slot)).point 0 := by
  let next := boundary.traversal.forward slot
  have original := surface.incidence.boundaryCorner_edge slot
  have following := surface.incidence.boundaryCorner_edge next
  have finish := congrArg Stokes.OrientedEdge.finish original
  have start := congrArg Stokes.OrientedEdge.start following
  have meeting := finish.trans ((boundary.traversal_endpoints slot).symm.trans start.symm)
  have firstRead := (mesh.edgeCurve_endpoints (surface.incidence.boundaryCorner slot)).2
  have lastRead := (mesh.edgeCurve_endpoints (surface.incidence.boundaryCorner next)).1
  exact firstRead.trans ((congrArg mesh.coordinate meeting).trans lastRead.symm)

end Purelib.Topology.Mesh.CoordinateTriangulation

end
