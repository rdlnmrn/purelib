module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Area
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin.Check

/-! # Original implicit section faces in their covering graph charts -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Fin (Check divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Graph.Patch (NeighborhoodScale)
open Graph.Patch.NeighborhoodScale (CellChart PartitionCover)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation}

/-- Use the exact original oriented corner, at the initial clock of its actual edge. -/
public def liftCorner (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount) (slot : Fin 3) :
    FaceLift prepared face (edgeWeights slot 0) :=
  prepared.liftEdge face slot 0 le_rfl (by decide +kernel)

/-- Every original lifted corner uses the displayed global face's original tetrahedron. -/
public theorem liftCorner_cell (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount)
    (slot : Fin 3) :
    (prepared.liftCorner face slot).cell = (prepared.flat.locate face).1 := by
  unfold liftCorner
  exact prepared.liftEdge_cell _ _ _ _ _

/-- The original graph chart belongs to this exact global face's tetrahedron. -/
public def graphChart (prepared : Prepared input equation) {request : NeighborhoodScale equation box}
    (covered : PartitionCover request prepared.sections) (face : Fin prepared.flat.faceCount) :
    CellChart request (input.partition.leaves.get (divNat (prepared.flat.locate face).1))
      (modNat (prepared.flat.locate face).1) :=
  prepared.liftCorner_cell face 0 ▸ (prepared.liftCorner face 0).chart covered

/-- Keep the three original sampled crossing corners of this exact global face at one finite depth. -/
public abbrev FaceCorners (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount) (depth : Nat) :=
  DependentVector (fun slot : Fin 3 => (prepared.liftCorner face slot).CrossingSample depth)

/-- Sample each original ordered corner once, independently of the projection used to read it. -/
public def faceCorners (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount) (depth : Nat) :
    FaceCorners prepared face depth :=
  DependentVector.ofFn (fun slot => (prepared.liftCorner face slot).crossingSample depth)

namespace FaceCorners

variable {face : Fin prepared.flat.faceCount} {depth : Nat}

/-- Every retained face corner lies in the exact displayed leaf of its original global face. -/
public theorem inside_leaf (corners : FaceCorners prepared face depth) (slot : Fin 3) :
    (input.partition.leaves.get (divNat (prepared.flat.locate face).1)).Contains (corners.get slot).point := by
  rw [← prepared.liftCorner_cell face slot]
  exact (corners.get slot).inside_cell

/-- Every retained face corner is in its own original accepted covering graph. -/
public theorem inside_chart (corners : FaceCorners prepared face depth) {request : NeighborhoodScale equation box}
    (covered : PartitionCover request prepared.sections) (slot : Fin 3) :
    (prepared.graphChart covered face).val.box.Contains (corners.get slot).point :=
  (prepared.graphChart covered face).property.contains (corners.inside_leaf slot)

/-- Project the same three retained corners in their original oriented order into the supplied graph. -/
@[expose] public def project (corners : FaceCorners prepared face depth) {ambient : Box} {normal : Fin 3}
    (chart : Graph.Patch equation ambient normal) : CoordinateTriangle :=
  chart.projectedTriangle (corners.get 0).point (corners.get 1).point (corners.get 2).point

/-- Check that the same exact corners are available in another original graph box. -/
public def inspectChart (corners : FaceCorners prepared face depth) (ambient : Box) :
    Check (fun slot : Fin 3 => ambient.Contains (corners.get slot).point) :=
  let available := fun slot : Fin 3 => ambient.Contains (corners.get slot).point
  letI : DecidablePred available := fun slot => by
    let point := (corners.get slot).point
    letI : DecidablePred (fun axis : Fin 3 => (ambient.axis axis).Contains (point axis)) := fun axis =>
      inferInstanceAs (Decidable ((ambient.axis axis).lower ≤ point axis ∧ point axis ≤ (ambient.axis axis).upper))
    exact inferInstanceAs (Decidable (∀ axis, (ambient.axis axis).Contains (point axis)))
  Check.check available

end FaceCorners

/-- An ordered selection of the actual original global faces and their cached finite corner readings. -/
public abbrev CornersBank (prepared : Prepared input equation) {size : Nat}
    (occurrences : Fin size → Fin prepared.flat.faceCount) (depth : Nat) :=
  DependentVector (fun row => FaceCorners prepared (occurrences row) depth)

/-- Cache the requested original face occurrences without altering any global face index. -/
public def prepareCorners (prepared : Prepared input equation) {size : Nat}
    (occurrences : Fin size → Fin prepared.flat.faceCount) (depth : Nat) : CornersBank prepared occurrences depth :=
  DependentVector.ofFn (fun row => prepared.faceCorners (occurrences row) depth)

namespace CornersBank

variable {size depth : Nat} {faces : Fin size → Fin prepared.flat.faceCount}

set_option genInjectivity false in
/-- Check that every original retained face of this bank is in the same supplied chart box. -/
public inductive ChartOutcome (bank : CornersBank prepared faces depth) (ambient : Box) where
  /-- Every original sampled corner of every original face is inside the chart box. -/
  | inside (checked : ∀ face slot, ambient.Contains ((bank.get face).get slot).point)
  /-- The precise original face slot and corner failed that chart box. -/
  | outside (face : Fin size) (slot : Fin 3) (failed : ¬ ambient.Contains ((bank.get face).get slot).point)

/-- Check the actual chart memberships in original occurrence order, reporting the exact failed corner. -/
public def inspectChart (bank : CornersBank prepared faces depth) (ambient : Box) : bank.ChartOutcome ambient :=
  let ready := fun face => ∀ slot, ambient.Contains ((bank.get face).get slot).point
  letI : DecidablePred ready := fun face =>
    match (bank.get face).inspectChart ambient with
    | .valid checked => .isTrue checked
    | .invalid slot failed => .isFalse (fun expected => failed (expected slot))
  match Check.check ready with
  | .valid checked => .inside checked
  | .invalid face failed =>
    match (bank.get face).inspectChart ambient with
    | .valid checked => False.elim (failed checked)
    | .invalid slot missing => .outside face slot missing

end CornersBank

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
