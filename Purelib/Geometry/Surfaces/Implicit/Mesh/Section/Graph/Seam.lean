module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Topology.Surface.Triangulation.Link

/-! # Read all actual paired mesh edges in their original covering graph charts -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Graph.Patch (NeighborhoodScale)
open Graph.Patch.NeighborhoodScale (CellChart)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {firstFace lastFace : Fin prepared.flat.faceCount}
  {firstWeights lastWeights : Fin 3 → Rational} {request : NeighborhoodScale equation box}

set_option genInjectivity false in
/-- Two graph charts share the original finite physical observation of their paired face lifts.

The original bracket and residual are retained only once. The paired
sample equality identifies this observation with the original bracket
sample on the other face.
-/
public structure GraphSeam (request : NeighborhoodScale equation box)
    (first : FaceLift prepared firstFace firstWeights) (last : FaceLift prepared lastFace lastWeights)
    (depth : Nat) where
  /-- The chart read from the first original tetrahedron. -/
  firstChart : CellChart request (input.partition.leaves.get (divNat first.cell)) (modNat first.cell)
  /-- The chart read from the other original tetrahedron. -/
  lastChart : CellChart request (input.partition.leaves.get (divNat last.cell)) (modNat last.cell)
  /-- The actual refined first original bracket and its ambient sample. -/
  observation : first.CrossingSample depth
  /-- The other original face lift has the same physical sample at this depth. -/
  paired : first.sample depth = last.sample depth

namespace GraphSeam

variable {first : FaceLift prepared firstFace firstWeights} {last : FaceLift prepared lastFace lastWeights}
  {depth : Nat}

/-- The shared original observation belongs to its first graph box. -/
public theorem inside_first (seam : GraphSeam request first last depth) :
    seam.firstChart.val.box.Contains seam.observation.point :=
  seam.observation.inside_chart seam.firstChart

/-- The same shared observation belongs to the other graph box, even when its axis differs. -/
public theorem inside_last (seam : GraphSeam request first last depth) :
    seam.lastChart.val.box.Contains seam.observation.point := by
  let other := last.crossingSample depth
  have inside := other.inside_chart seam.lastChart
  intro axis
  have equal := (seam.observation.sample_eq axis).trans
    ((congrArg (fun point => spatialCoordinate point axis) seam.paired).trans (other.sample_eq axis).symm)
  rw [equal]
  exact inside axis

/-- Read the already evaluated original polynomial residual of the shared point. -/
public def residual (seam : GraphSeam request first last depth) : Rational :=
  ratAbs seam.observation.bracket.lowerValue

/-- The residual is the absolute value of the original bracket endpoint's cached evaluation. -/
public theorem residual_eq (seam : GraphSeam request first last depth) :
    seam.residual = ratAbs seam.observation.bracket.lowerValue := (rfl)

/-- The first graph refines its fiber through the actual shared point. -/
public def readFirst (seam : GraphSeam request first last depth) (refinement : Nat) : Fin 3 → Rational :=
  let patch := seam.firstChart.val.patch
  patch.liftAt (patch.project seam.observation.point) (patch.project_inside seam.inside_first) refinement

/-- The other graph refines its own fiber through the same original point. -/
public def readLast (seam : GraphSeam request first last depth) (refinement : Nat) : Fin 3 → Rational :=
  let patch := seam.lastChart.val.patch
  patch.liftAt (patch.project seam.observation.point) (patch.project_inside seam.inside_last) refinement

/-- Both graph readings agree within the sum of their original finite coordinate allowances. -/
public theorem read_gap_le (seam : GraphSeam request first last depth)
    (firstDepth lastDepth : Nat) (axis : Fin 3) :
    ratAbs (seam.readFirst firstDepth axis - seam.readLast lastDepth axis) ≤
      seam.firstChart.val.patch.liftAtAllowance seam.residual firstDepth axis +
        seam.lastChart.val.patch.liftAtAllowance seam.residual lastDepth axis := by
  have paid : ratAbs (equation.eval seam.observation.point) ≤ seam.residual := by
    unfold residual
    rw [seam.observation.value_eq]
  exact seam.firstChart.val.patch.overlap_liftAt_le seam.lastChart.val.patch
    seam.inside_first seam.inside_last paid firstDepth lastDepth axis

/-- A coordinate transverse to both charts reads the original shared point on both sides. -/
public theorem read_transverse (seam : GraphSeam request first last depth) (firstDepth lastDepth : Nat)
    (axis : Fin 3) (firstTransverse : axis ≠ seam.firstChart.val.normal)
    (lastTransverse : axis ≠ seam.lastChart.val.normal) :
    seam.readFirst firstDepth axis = seam.observation.point axis ∧
      seam.readLast lastDepth axis = seam.observation.point axis :=
  ⟨seam.firstChart.val.patch.liftAt_project_transverse seam.inside_first firstDepth axis firstTransverse,
    seam.lastChart.val.patch.liftAt_project_transverse seam.inside_last lastDepth axis lastTransverse⟩

end GraphSeam
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

namespace Purelib.Geometry.Surfaces.Implicit.SectionMesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Graph.Patch (NeighborhoodScale)
open Graph.Patch.NeighborhoodScale (PartitionCover)
open SectionInput.Prepared (FaceLift)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : SectionInput.Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {request : NeighborhoodScale equation box}

/-- The original graph pair at one internal edge, with opposite directed clocks in its actual two occurrences. -/
public abbrev GraphSeamAt (request : NeighborhoodScale equation box) (mesh : SectionMesh proposal)
    (edge : Fin mesh.owner.internalEdges.length) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) (depth : Nat) :=
  let first := mesh.manifold.incidence.corner (.interior edge false)
  let last := mesh.manifold.incidence.corner (.interior edge true)
  let firstLift := prepared.liftEdge first.face first.position time unit.1 unit.2
  let lastLift := prepared.liftEdge last.face last.position (1 - time)
    (Arithmetic.sub_nonneg_direct unit.2)
    ((Arithmetic.sub_le_sub_left_direct unit.1 (1 : Rational)).trans_eq (by decide +kernel))
  FaceLift.GraphSeam request firstLift lastLift depth

/-- Keep the actual common observation of one original mated edge and its two covering graphs. -/
public def graphSeamAt (mesh : SectionMesh proposal) (covered : PartitionCover request prepared.sections)
    (edge : Fin mesh.owner.internalEdges.length) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (depth : Nat) : GraphSeamAt request mesh edge time unit depth := by
  let first := mesh.manifold.incidence.corner (.interior edge false)
  let last := mesh.manifold.incidence.corner (.interior edge true)
  let firstLift := prepared.liftEdge first.face first.position time unit.1 unit.2
  let lastLift := prepared.liftEdge last.face last.position (1 - time)
    (Arithmetic.sub_nonneg_direct unit.2)
    ((Arithmetic.sub_le_sub_left_direct unit.1 (1 : Rational)).trans_eq (by decide +kernel))
  have paired := prepared.liftMate_sample_eq mesh first last
    (mesh.manifold.incidence.mate_internal_corner edge false) time unit.1 unit.2 depth
  exact ⟨firstLift.chart covered, lastLift.chart covered, firstLift.crossingSample depth, paired⟩

/-- Read one shared clock observation for every original internal incidence, preserving the mesh's edge order. -/
public def graphSeams (mesh : SectionMesh proposal) (covered : PartitionCover request prepared.sections)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) (depth : Nat) :
    DependentVector (fun edge => GraphSeamAt request mesh edge time unit depth) :=
  DependentVector.ofFn (fun edge => mesh.graphSeamAt covered edge time unit depth)

/-- Looking up a seam returns the observation of that exact original mated edge. -/
public theorem graphSeams_get (mesh : SectionMesh proposal) (covered : PartitionCover request prepared.sections)
    (edge : Fin mesh.owner.internalEdges.length) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) (depth : Nat) :
    (mesh.graphSeams covered time unit depth).get edge = mesh.graphSeamAt covered edge time unit depth := by
  unfold graphSeams
  exact DependentVector.ofFn_get _ edge

end Purelib.Geometry.Surfaces.Implicit.SectionMesh
