module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant
public import Purelib.Data.Fin.Check
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Coordinates
import Purelib.Geometry.Space.Tetrahedron.SeparatingPlane
import Purelib.Tactic.Ring

/-! # Strict sampled affine sign on the original spatial box boundary -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Check divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space
open Box.Partition.Tetrahedra (Index Location)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {volume : SectionVolume equation partition}

/-- The ordered original tetrahedral vertex occurrences, preserving their owning leaf and tetrahedron. -/
public abbrev BoundaryVertexIndex (partition : box.Partition) := Fin ((partition.leaves.length * 6) * 4)

/-- A retained vertex on any original box face has a positive sampled reading. -/
public def BoundaryVertexPositive (volume : SectionVolume equation partition)
    (occurrence : BoundaryVertexIndex partition) : Prop :=
  let cell : Index partition := divNat occurrence
  let leaf := divNat cell
  let index := modNat cell
  let vertex := modNat occurrence
  ∀ (axis : Fin 3) (upper : Bool), (partition.leaves.get leaf).tetrahedronCoordinate index axis vertex =
    box.endpoint axis upper → 0 < ((volume.get leaf).get index).readings.value vertex

/-- Check the actual original boundary vertex signs with their original occurrence indices. -/
public def inspectPositiveBoundary (volume : SectionVolume equation partition) :
    Check (volume.BoundaryVertexPositive) := by
  letI : DecidablePred volume.BoundaryVertexPositive := fun occurrence => by
    unfold BoundaryVertexPositive
    infer_instance
  exact Check.check _

/-- Every original sampled placement on a root box face has positive affine value. -/
public def PositiveBoundary (volume : SectionVolume equation partition) : Prop :=
  ∀ (axis : Fin 3) (upper : Bool) {point : Fin 3 → Rational} (place : Location partition point),
    (box.face axis upper).Contains point → 0 < volume.affineValue place

/-- Read the strictly positive sample at an actual placement on a specified original outer face. -/
public theorem PositiveBoundary.atFace (ready : volume.PositiveBoundary) (axis : Fin 3) (upper : Bool)
    {point : Fin 3 → Rational} (place : Location partition point) (onFace : (box.face axis upper).Contains point) :
    0 < volume.affineValue place :=
  ready axis upper place onFace

/-- A point on an original box face has no weight on vertices strictly away from that face. -/
private theorem offFace_weight_zero {point : Fin 3 → Rational} (place : Location partition point)
    (axis : Fin 3) (upper : Bool) (fixed : point axis = box.endpoint axis upper) (vertex : Fin 4)
    (off : (partition.leaves.get place.1).tetrahedronCoordinate place.2.index axis vertex ≠ box.endpoint axis upper) :
    place.2.barycentric.weight vertex = 0 := by
  let child := partition.leaves.get place.1
  let coordinates := child.tetrahedronCoordinate place.2.index axis
  let weight := place.2.barycentric
  have within (slot : Fin 4) : (box.axis axis).Contains (coordinates slot) :=
    let parent := partition.leaf_refines (List.getElem_mem place.1.isLt) axis
    let inside := child.tetrahedronCoordinate_contains place.2.index axis slot
    ⟨parent.1.trans inside.1, inside.2.trans parent.2⟩
  have read : weight.affine coordinates = box.endpoint axis upper := (place.2.readback_coordinate axis).trans fixed
  cases upper
  · let boundary := (box.axis axis).lower
    let gap (slot : Fin 4) := coordinates slot - boundary
    have noNeg (slot : Fin 4) : 0 ≤ gap slot := Arithmetic.sub_nonneg_direct (within slot).1
    have positive : 0 < gap vertex := Arithmetic.sub_pos_direct
      ⟨(within vertex).1, fun reverse => off ((Basic.le_antisymm (coordinates vertex) boundary reverse
        (within vertex).1).trans (box.endpoint_lower axis).symm)⟩
    have vanished : weight.affine gap = 0 := by
      unfold Tetrahedron.Barycentric.affine
      calc
        _ = sumFin (fun slot => weight.weight slot * coordinates slot - weight.weight slot * boundary) :=
          sumFin_congr (fun slot => by unfold gap; ring1)
        _ = _ := by
          rw [sumFin_sub, sumFin_mul_right, weight.total, one_mul]
          change weight.affine coordinates - boundary = 0
          rw [read.trans (box.endpoint_lower axis), sub_self]
    exact weight.weight_zero_of_affine_zero gap noNeg vanished vertex positive
  · let boundary := (box.axis axis).upper
    let gap (slot : Fin 4) := boundary - coordinates slot
    have noNeg (slot : Fin 4) : 0 ≤ gap slot := Arithmetic.sub_nonneg_direct (within slot).2
    have positive : 0 < gap vertex := Arithmetic.sub_pos_direct
      ⟨(within vertex).2, fun reverse => off ((Basic.le_antisymm (coordinates vertex) boundary
        (within vertex).2 reverse).trans (box.endpoint_upper axis).symm)⟩
    have vanished : weight.affine gap = 0 := by
      unfold Tetrahedron.Barycentric.affine
      calc
        _ = sumFin (fun slot => weight.weight slot * boundary - weight.weight slot * coordinates slot) :=
          sumFin_congr (fun slot => by unfold gap; ring1)
        _ = _ := by
          rw [sumFin_sub, sumFin_mul_right, weight.total, one_mul]
          change boundary - weight.affine coordinates = 0
          rw [read.trans (box.endpoint_upper axis), sub_self]
    exact weight.weight_zero_of_affine_zero gap noNeg vanished vertex positive

/-- Positive sampled original boundary vertices pay every actual affine reading on those faces. -/
public theorem positiveBoundary_of_vertices (checked : ∀ occurrence, volume.BoundaryVertexPositive occurrence) :
    volume.PositiveBoundary := by
  intro axis upper point place onFace
  let child := partition.leaves.get place.1
  let coordinates := child.tetrahedronCoordinate place.2.index axis
  let values := ((volume.get place.1).get place.2.index).readings.value
  let weight := place.2.barycentric
  let boundary := box.endpoint axis upper
  have fixed := ((box.face_contains_iff axis upper point).mp onFace).2
  have positive (slot : Fin 4) (onWall : coordinates slot = boundary) : 0 < values slot := by
    let cell := Fin.mkDivMod place.1 place.2.index
    let occurrence := Fin.mkDivMod cell slot
    have sampled := checked occurrence
    unfold BoundaryVertexPositive at sampled
    dsimp only at sampled
    rw [show divNat occurrence = cell from divNat_mkDivMod _ _,
      show modNat occurrence = slot from modNat_mkDivMod _ _,
      show divNat cell = place.1 from divNat_mkDivMod _ _,
      show modNat cell = place.2.index from modNat_mkDivMod _ _] at sampled
    exact sampled axis upper onWall
  let paid (slot : Fin 4) := if coordinates slot = boundary then values slot else 1
  have paidPositive (slot : Fin 4) : 0 < paid slot := by
    unfold paid
    split
    · rename_i onWall
      exact positive slot onWall
    · decide +kernel
  have agree : weight.affine values = weight.affine paid := by
    unfold Tetrahedron.Barycentric.affine
    apply sumFin_congr
    intro slot
    unfold paid
    split
    · rfl
    · rename_i away
      rw [offFace_weight_zero place axis upper fixed slot away, zero_mul, zero_mul]
  change 0 < weight.affine values
  rw [agree]
  exact weight.affine_positive_of_all paid paidPositive

/-- Positivity on the sampled root boundary implies positivity at every actual boundary vertex occurrence. -/
public theorem vertices_of_positiveBoundary (ready : volume.PositiveBoundary)
    (occurrence : BoundaryVertexIndex partition) :
    volume.BoundaryVertexPositive occurrence := by
  let cell : Index partition := divNat occurrence
  let leaf := divNat cell
  let index := modNat cell
  let vertex := modNat occurrence
  let child := partition.leaves.get leaf
  let original := fun axis => child.tetrahedronCoordinate index axis vertex
  let weights := Tetrahedron.Barycentric.vertex vertex
  have each (axis : Fin 3) : weights.affine (child.tetrahedronCoordinate index axis) = original axis :=
    Tetrahedron.Barycentric.vertex_affine vertex (child.tetrahedronCoordinate index axis)
  have reads : weights.position (child.tetrahedronVertices index) = ⟨original 0, original 1, original 2⟩ :=
    (child.tetrahedron_position_eq index weights).trans (Vector3.ext (each 0) (each 1) (each 2))
  let place : Location partition original := ⟨leaf, ⟨index, weights, reads⟩⟩
  intro axis upper fixed
  have inside : box.Contains original := fun coordinate =>
    let childInside := child.tetrahedronCoordinate_contains index coordinate vertex
    let larger := partition.leaf_refines (List.getElem_mem leaf.isLt) coordinate
    ⟨larger.1.trans childInside.1, childInside.2.trans larger.2⟩
  have onFace : (box.face axis upper).Contains original :=
    (box.face_contains_iff axis upper original).mpr ⟨inside, fixed⟩
  have sample := ready axis upper place onFace
  have read : volume.affineValue place = ((volume.get leaf).get index).readings.value vertex :=
    Tetrahedron.Barycentric.vertex_affine vertex _
  rw [read] at sample
  exact sample

/-- The finite boundary-vertex check characterizes the actual sampled strict boundary condition. -/
public theorem positiveBoundary_iff : (∀ occurrence, volume.BoundaryVertexPositive occurrence) ↔
    volume.PositiveBoundary :=
  ⟨positiveBoundary_of_vertices, vertices_of_positiveBoundary⟩

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
