module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Homotopy
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Triangle.Projection
public import Purelib.Geometry.Space.Tetrahedron.Fiber
import Purelib.Geometry.Space.Box.Tetrahedra.Planes
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Fin
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Read the exact interpolant blend inside a common tetrahedron with retained original parents -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Data.Fin (Check divNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces Index vertices)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {first last : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation first} {target : SectionVolume equation last}
  {shared : CommonRefinement first last}

/-- Each actual spatial corner has nonnegative weights in the selected original tetrahedron. -/
@[expose] public def Fits (leaf : Box) (corners : Fin 4 → Vector3 Rational) (index : Fin 6) : Prop :=
  ∀ corner : Fin 4, ∀ slot : Fin 4, 0 ≤ leaf.tetrahedronWeights index (spatialCoordinate (corners corner)) slot

set_option genInjectivity false in
/-- All four actual spatial corners fit the retained original tetrahedron of the indexed original leaf. -/
public structure Parent (leaf : Box) (corners : Fin 4 → Vector3 Rational) where
  /-- The selected original tetrahedron. -/
  index : Fin 6
  /-- The exact corner tests in that selected original tetrahedron. -/
  fits : Fits leaf corners index

namespace Parent

variable {leaf : Box} {corners : Fin 4 → Vector3 Rational}

/-- Find an original tetrahedron that contains every actual corner or certify that none fits all four. -/
public def inspect (leaf : Box) (corners : Fin 4 → Vector3 Rational) :
    Except (PLift (∀ index, ¬ Fits leaf corners index)) (Parent leaf corners) := by
  letI (index : Fin 6) : Decidable (Fits leaf corners index) :=
    @Nat.decidableForallFin 4 _ (fun corner => @Nat.decidableForallFin 4 _ (fun slot =>
      inferInstanceAs (Decidable (0 ≤ leaf.tetrahedronWeights index (spatialCoordinate (corners corner)) slot))))
  match Check.check (fun index => ¬ Fits leaf corners index) with
  | .valid missing => exact .error ⟨missing⟩
  | .invalid index found =>
    exact .ok ⟨index, by if valid : Fits leaf corners index then exact valid else exact (found valid).elim⟩

/-- Locate one actual corner in the same retained original tetrahedron. -/
public def atCorner (saved : Parent leaf corners) (proper : leaf.Proper) (corner : Fin 4) :
    { located : leaf.TetrahedronLocation (spatialCoordinate (corners corner)) // located.index = saved.index } :=
  leaf.locateTetrahedronAt proper saved.index _ (saved.fits corner)

/-- Read a spatial coordinate of the actual common weighted point. -/
@[expose] public def pointAt (corners : Fin 4 → Vector3 Rational) (weights : Barycentric) (axis : Fin 3) : Rational :=
  weights.affine (fun corner => spatialCoordinate (corners corner) axis)

/-- Every common convex point belongs to the same retained original tetrahedron. -/
public def atWeights (saved : Parent leaf corners) (proper : leaf.Proper) (weights : Barycentric) :
    { located : leaf.TetrahedronLocation (pointAt corners weights) // located.index = saved.index } :=
  leaf.locateTetrahedronAt proper saved.index _ fun slot => by
    unfold pointAt Barycentric.affine
    rw [leaf.tetrahedronWeights_affine saved.index slot (fun corner => spatialCoordinate (corners corner))
      weights.weight weights.total]
    exact weight_sum_nonnegative _ fun corner =>
      Arithmetic.mul_nonneg_direct (weights.nonnegative corner) (saved.fits corner slot)

end Parent

/-- The original affine extension commutes with normalized interpolation of the four actual corners. -/
public theorem affineExtension_atWeights {partition : box.Partition} (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (corners : Fin 4 → Vector3 Rational) (weights : Barycentric) :
    volume.affineExtension leaf index (Parent.pointAt corners weights) =
      weights.affine (fun corner => volume.affineExtension leaf index (spatialCoordinate (corners corner))) := by
  let child := partition.leaves.get leaf
  let readings := ((volume.get leaf).get index).readings.value
  rw [volume.affineExtension_read]
  change (sumFin fun slot => child.tetrahedronWeights index (Parent.pointAt corners weights) slot * readings slot) =
    sumFin (fun corner => weights.weight corner *
      volume.affineExtension leaf index (spatialCoordinate (corners corner)))
  calc
    _ = sumFin (fun slot => sumFin (fun corner => weights.weight corner *
        (child.tetrahedronWeights index (spatialCoordinate (corners corner)) slot * readings slot))) := by
      apply sumFin_congr
      intro slot
      unfold Parent.pointAt Barycentric.affine
      rw [child.tetrahedronWeights_affine index slot (fun corner => spatialCoordinate (corners corner))
        weights.weight weights.total, ← sumFin_mul_right]
      exact sumFin_congr fun corner => mul_assoc _ _ _
    _ = _ := by
      rw [sumFin_swap]
      apply sumFin_congr
      intro corner
      rw [sumFin_mul_left, volume.affineExtension_read]

/-- The original located affine reading is the convex sum of the same original corner values. -/
public theorem Parent.affineValue_at {partition : box.Partition} (volume : SectionVolume equation partition)
    (proper : box.Proper) (leaf : Fin partition.leaves.length) {corners : Fin 4 → Vector3 Rational}
    (saved : Parent (partition.leaves.get leaf) corners) (weights : Barycentric) :
    let properLeaf := partition.leaf_proper proper (List.getElem_mem leaf.isLt)
    volume.affineValue ⟨leaf, (saved.atWeights properLeaf weights).val⟩ =
      weights.affine (fun slot => volume.affineValue ⟨leaf, (saved.atCorner properLeaf slot).val⟩) := by
  let properLeaf := partition.leaf_proper proper (List.getElem_mem leaf.isLt)
  let located := saved.atWeights properLeaf weights
  let corner := fun slot => saved.atCorner properLeaf slot
  change volume.affineValue ⟨leaf, located.val⟩ = _
  rw [← volume.affineExtension_eq_value proper leaf located.val, located.property, affineExtension_atWeights]
  apply sumFin_congr
  intro slot
  have same := volume.affineExtension_eq_value proper leaf (corner slot).val
  rw [(corner slot).property] at same
  exact congrArg (fun value => weights.weight slot * value) same

namespace Samples

/-- The actual four vertices of the given common tetrahedron from the original indexed vertex bank. -/
@[expose] public def cellCorners (saved : Samples source target shared) (cell : Index shared.partition) :
    Fin 4 → Vector3 Rational :=
  fun slot => saved.ambient.proposal.positions (saved.ambient.proposal.corner cell slot)

/-- These four exact bank positions are the actual original common tetrahedron vertices. -/
public theorem cellCorners_eq (saved : Samples source target shared) (cell : Index shared.partition) (slot : Fin 4) :
    saved.cellCorners cell slot = vertices shared.partition cell slot :=
  saved.ambient.vertex_eq cell slot

set_option genInjectivity false in
/-- Both original parent tetrahedra contain the full actual common tetrahedron. -/
public structure Parents (saved : Samples source target shared) (cell : Index shared.partition) where
  /-- The exact original first parent tetrahedron in the retained first enclosing leaf. -/
  firstLocation :
    Parent (first.leaves.get (shared.firstParents (divNat cell)).val) (saved.cellCorners cell)
  /-- The exact original last parent tetrahedron in the retained last enclosing leaf. -/
  lastLocation :
    Parent (last.leaves.get (shared.lastParents (divNat cell)).val) (saved.cellCorners cell)

set_option genInjectivity false in
/-- The actual cell supplies both original parent tetrahedra or retains the first exact parent failure. -/
public inductive CellOutcome (saved : Samples source target shared) (cell : Index shared.partition) where
  /-- The same original cell geometry has both original sampled parent tetrahedra. -/
  | placed (parents : Parents saved cell)
  /-- Each original tetrahedron of this first parent leaf fails at one or more original corner weights. -/
  | firstUnresolved (missing : ∀ index, ¬ Fits (first.leaves.get (shared.firstParents (divNat cell)).val)
      (saved.cellCorners cell) index)
  /-- The first side fits, but no original tetrahedron of the last parent leaf contains all common corners. -/
  | lastUnresolved (firstLocation : Parent
      (first.leaves.get (shared.firstParents (divNat cell)).val) (saved.cellCorners cell))
      (missing : ∀ index, ¬ Fits (last.leaves.get (shared.lastParents (divNat cell)).val)
        (saved.cellCorners cell) index)

/-- Check the actual common tetrahedron against all original parent tetrahedra when necessary. -/
public def inspectCell (saved : Samples source target shared) (cell : Index shared.partition) :
    CellOutcome saved cell :=
  match Parent.inspect (first.leaves.get (shared.firstParents (divNat cell)).val) (saved.cellCorners cell) with
  | .error missing => .firstUnresolved missing.down
  | .ok initial =>
    match Parent.inspect (last.leaves.get (shared.lastParents (divNat cell)).val) (saved.cellCorners cell) with
    | .error missing => .lastUnresolved initial missing.down
    | .ok final => .placed ⟨initial, final⟩

namespace Parents

variable {saved : Samples source target shared} {cell : Index shared.partition}

/-- The convex blend in an actual common tetrahedron reads exactly its retained original vertex blend.

The two original locations have the same common spatial point. The
individual corner reads use the actual original vertex samples and the
supplied checked faces of their own original partitions.
-/
public theorem value_at (parents : Parents saved cell) (proper : box.Proper)
    (firstFaces : CheckedFaces first)
    (lastFaces : CheckedFaces last)
    (weights : Barycentric) (time : Rational) :
    let firstLeaf := (shared.firstParents (divNat cell)).val
    let lastLeaf := (shared.lastParents (divNat cell)).val
    let initial := parents.firstLocation.atWeights (first.leaf_proper proper (List.getElem_mem firstLeaf.isLt)) weights
    let final := parents.lastLocation.atWeights (last.leaf_proper proper (List.getElem_mem lastLeaf.isLt)) weights
    value (source.affineValue ⟨firstLeaf, initial.val⟩) (target.affineValue ⟨lastLeaf, final.val⟩) time =
      weights.affine (fun slot =>
        let reading := saved.readings.get (saved.ambient.proposal.corner cell slot)
        value reading.firstValue reading.lastValue time) := by
  let firstLeaf := (shared.firstParents (divNat cell)).val
  let lastLeaf := (shared.lastParents (divNat cell)).val
  let firstProper := first.leaf_proper proper (List.getElem_mem firstLeaf.isLt)
  let lastProper := last.leaf_proper proper (List.getElem_mem lastLeaf.isLt)
  let reading := fun slot => saved.readings.get (saved.ambient.proposal.corner cell slot)
  have initial := parents.firstLocation.affineValue_at source proper firstLeaf weights
  have final := parents.lastLocation.affineValue_at target proper lastLeaf weights
  change value (source.affineValue ⟨firstLeaf, (parents.firstLocation.atWeights firstProper weights).val⟩)
    (target.affineValue ⟨lastLeaf, (parents.lastLocation.atWeights lastProper weights).val⟩) time = _
  rw [initial, final]
  have firstRead (slot : Fin 4) := (reading slot).firstValue_eq_at proper firstFaces
    ⟨firstLeaf, (parents.firstLocation.atCorner firstProper slot).val⟩
  have lastRead (slot : Fin 4) := (reading slot).lastValue_eq_at proper lastFaces
    ⟨lastLeaf, (parents.lastLocation.atCorner lastProper slot).val⟩
  unfold Barycentric.affine value
  rw [← sumFin_sub, ← sumFin_mul_left, ← sumFin_add]
  apply sumFin_congr
  intro slot
  change _ = weights.weight slot * ((reading slot).firstValue +
    time * ((reading slot).lastValue - (reading slot).firstValue))
  rw [firstRead slot, lastRead slot]
  let firstValue := source.affineValue ⟨firstLeaf, (parents.firstLocation.atCorner firstProper slot).val⟩
  let lastValue := target.affineValue ⟨lastLeaf, (parents.lastLocation.atCorner lastProper slot).val⟩
  let weight := weights.weight slot
  change weight * firstValue + time * (weight * lastValue - weight * firstValue) =
    weight * (firstValue + time * (lastValue - firstValue))
  ring1

end Parents
end Samples

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy
