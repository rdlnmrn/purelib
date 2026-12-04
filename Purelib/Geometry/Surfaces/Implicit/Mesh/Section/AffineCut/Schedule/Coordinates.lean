module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Schedule
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Stability
public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Triangle
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Coordinates

/-! # Exact original convex coordinates of scheduled child triangles

The whole paired-edge schedule supplies the actual child-position bank
and each child's original parent. The original parent's rational Gram
inverse proposes weights. The readback checks both their convexity and
the full ambient position.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PlaneEdgeBank

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (TriangleFacetConforms trianglePoint)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {plane : Plane3 Rational} {bank : PlaneEdgeBank mesh plane}

/-- Read an original affine section corner without passing through a child vertex label. -/
@[expose] public def originalCorner (prepared : Prepared input equation) (parent : Fin prepared.flat.faceCount)
    (slot : Fin 3) : Vector3 Rational :=
  (prepared.flat.source parent slot).position prepared.ambient.proposal.positions

/-- Read the actual scheduled child corner through the retained final incidence vertex labels. -/
@[expose] public def childCorner (run : bank.Run) (child : Fin run.triangulation.2.1)
    (slot : Fin 3) : Vector3 Rational :=
  run.point (⟨child, slot⟩ : Corner run.triangulation.2.2).vertex

/-- Read the original chart edge from corner zero to its indicated corner. -/
@[expose] public def originalEdge (prepared : Prepared input equation) (parent : Fin prepared.flat.faceCount)
    (slot : Fin 3) : Vector3 Rational :=
  AffineCut.triangleEdge (originalCorner prepared parent) slot

/-- One original face's preparation uses exactly its two physical section edges. -/
public def originalChart (prepared : Prepared input equation) (parent : Fin prepared.flat.faceCount) :
    Chart.Preparation (originalEdge prepared parent 1) (originalEdge prepared parent 2) :=
  AffineCut.triangleChart (originalCorner prepared parent)

/-- The same original section coordinates read the same ambient affine position. -/
private theorem trianglePosition_eq (prepared : Prepared input equation) (parent : Fin prepared.flat.faceCount)
    (weights : Fin 3 → Rational) :
    AffineCut.trianglePosition (originalCorner prepared parent) weights = prepared.linearPosition parent weights :=
  (prepared.linearPosition_coordinates parent weights).symm

/-- The original face weights of an actual scheduled child corner, with exact spatial readback. -/
public abbrev CornerCoordinates (prepared : Prepared input equation) (parent : Fin prepared.flat.faceCount)
    (actual : Vector3 Rational) :=
  { weights : FaceLift.ConvexWeights // prepared.linearPosition parent weights.val = actual }

set_option genInjectivity false in
/-- Exact convex coordinates of one child, read in the original parent recorded by this particular run. -/
public structure ChildCoordinates (run : bank.Run) (child : Fin run.triangulation.2.1) where
  /-- Every coefficient row uses the precise scheduled point for that original child corner. -/
  corner : (slot : Fin 3) →
    CornerCoordinates prepared (run.faceParent child) (childCorner run child slot)

set_option genInjectivity false in
/-- Recover a particular child's original coordinates or retain a checked geometric obstruction. -/
public inductive ChildCoordinateCheck (run : bank.Run) (child : Fin run.triangulation.2.1) where
  /-- The actual original parent has zero spatial cross product. -/
  | degenerate (zero : Vector3.cross (originalEdge prepared (run.faceParent child) 1)
      (originalEdge prepared (run.faceParent child) 2) = ⟨0, 0, 0⟩)
  /-- This actual scheduled corner is outside its original parent's closed triangle. -/
  | outside (slot : Fin 3)
      (failure : CornerCoordinates prepared (run.faceParent child) (childCorner run child slot) → False)
  /-- All three exact scheduled corners retain their convex coordinates on their original parent. -/
  | located (saved : ChildCoordinates run child)

/-- Recover a child using the already computed chart of its original parent. -/
private def checkChildWith (run : bank.Run) (child : Fin run.triangulation.2.1)
    (preparation : Chart.Preparation (originalEdge prepared (run.faceParent child) 1)
      (originalEdge prepared (run.faceParent child) 2)) : ChildCoordinateCheck run child :=
  let parent := run.faceParent child
  match AffineCut.checkChildCoordinates (originalCorner prepared parent) (childCorner run child) preparation with
  | .degenerate zero => .degenerate zero
  | .outside slot failure => .outside slot (fun found =>
    failure ⟨found.val, (trianglePosition_eq prepared parent found.val.val).trans found.property⟩)
  | .located rows => .located ⟨fun slot =>
    let row := rows slot
    ⟨row.val, (trianglePosition_eq prepared parent row.val.val).symm.trans row.property⟩⟩

/-- Check one actual child in the exact original parent selected by the retained subdivision. -/
public def checkChildCoordinates (run : bank.Run) (child : Fin run.triangulation.2.1) :
    ChildCoordinateCheck run child :=
  checkChildWith run child (originalChart prepared (run.faceParent child))

/-- Check all exact children while reusing each original parent chart across its entire family. -/
public def checkChildBank (run : bank.Run) :
    DependentVector (fun child : Fin run.triangulation.2.1 => ChildCoordinateCheck run child) :=
  let charts := DependentVector.ofFn (originalChart prepared)
  DependentVector.ofFn fun child => checkChildWith run child (charts.get (run.faceParent child))

/-- The materialized bank uses the original checked construction at each exact child index. -/
public theorem checkChildBank_get (run : bank.Run) (child : Fin run.triangulation.2.1) :
    (checkChildBank run).get child = checkChildCoordinates run child := by
  unfold checkChildBank checkChildCoordinates
  rw [DependentVector.ofFn_get, DependentVector.ofFn_get]

/-- All three actual child corners stay on one closed side of the scheduled ambient plane. -/
public abbrev ChildConforms (run : bank.Run) (child : Fin run.triangulation.2.1) : Prop :=
  (∀ slot, 0 ≤ AffineFaceCut.level plane (childCorner run child slot)) ∨
    (∀ slot, AffineFaceCut.level plane (childCorner run child slot) ≤ 0)

/-- Inspect the actual final triangles for the scheduled plane, identifying the first straddling child. -/
public def checkPlaneConformance (run : bank.Run) : Check (ChildConforms run) :=
  Check.check (ChildConforms run)

namespace ChildCoordinates

variable {run : bank.Run} {child : Fin run.triangulation.2.1}

/-- A processed original facet-plane side remains valid on the actual scheduled child triangle.

The original convex coordinate rows carry an earlier side test across
this cut. The conclusion uses the actual positions of the child in
the same scheduled endpoint.
-/
public theorem inheritsFacet (saved : ChildCoordinates run child) (leaf : Box) (index : Fin 6) (slot : Fin 4)
    (previous : TriangleFacetConforms leaf index slot
      (fun original => spatialCoordinate (originalCorner prepared (run.faceParent child) original))) :
    TriangleFacetConforms leaf index slot (fun current => spatialCoordinate (childCorner run child current)) := by
  let parent := run.faceParent child
  let corner := fun original => spatialCoordinate (originalCorner prepared parent original)
  let weights := fun row => (saved.corner row).val.val
  have refined := previous.refines weights (fun row => (saved.corner row).val.property.1)
    (fun row => (saved.corner row).val.property.2)
  let facet := leaf.tetrahedronWeightPlane index slot
  have reads (row : Fin 3) :
      facet.normal.dot ⟨trianglePoint corner (weights row) 0, trianglePoint corner (weights row) 1,
        trianglePoint corner (weights row) 2⟩ + facet.constant =
      facet.normal.dot (childCorner run child row) + facet.constant := by
    have ambient :
        (⟨trianglePoint corner (weights row) 0, trianglePoint corner (weights row) 1,
          trianglePoint corner (weights row) 2⟩ : Vector3 Rational) = childCorner run child row := by
      refine (prepared.linearPosition_coordinates parent (weights row)).symm.trans ?_
      exact (saved.corner row).property
    exact congrArg (fun point => facet.normal.dot point + facet.constant) ambient
  rcases refined with above | below
  · exact Or.inl (fun row => (above row).trans_eq (reads row))
  · refine Or.inr (fun row => ?_)
    change facet.normal.dot (childCorner run child row) + facet.constant ≤ 0
    rw [← reads row]
    exact below row

end ChildCoordinates

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PlaneEdgeBank
