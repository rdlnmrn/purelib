module

public import Purelib.RootIsolation.Power.Mesh
import Purelib.Data.List.Flatten.Index
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic

/-! # Bounded descendants in the actual refined mesh leaf spine -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
  (cells cells_add cells_length cells_refine locate locate_contains locate_mem)
open Purelib.Polynomial
open Purelib.RootIsolation

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {coarseBudget fineBudget : Budget cell clearance degree}

/-- Every exact ordered mesh leaf projects to the original cell partition's same ordered box. -/
public theorem leafBoxes_eq {budget : Budget cell clearance degree} (mesh : Mesh budget) :
    mesh.leaves.map (fun leaf => leaf.1.val) = cells budget.depth cell.box :=
  (congrArg (List.map fun leaf : Faces.Leaf mesh.vertices => leaf.1.val) mesh.leaves_eq).trans
    (mesh.vertices.faces_boxes mesh.atLeastTwo)

/-- A parent leaf and bounded dyadic child give one actual leaf index in the refined mesh.

The unchanged original partition uses consecutive child blocks of equal
size. The scalar index uses neither search nor a replacement mesh.
-/
@[expose] public def descendantLeaf (coarse : Mesh coarseBudget) (fine : Mesh fineBudget)
    (extra : Nat) (depthRead : fineBudget.depth = coarseBudget.depth + extra)
    (parent : Fin coarse.leaves.length) (child : Fin (4 ^ extra)) : Fin fine.leaves.length := by
  let width := 4 ^ extra
  have next : parent.val * width + child.val < (parent.val + 1) * width :=
    (Nat.add_lt_add_left child.isLt (parent.val * width)).trans_eq (Nat.succ_mul parent.val width).symm
  have count : coarse.leaves.length * width = fine.leaves.length :=
    (congrArg (· * width) coarse.leafCount).trans ((Nat.pow_add 4 coarseBudget.depth extra).symm.trans
      ((congrArg (4 ^ ·) depthRead.symm).trans fine.leafCount.symm))
  exact ⟨parent.val * width + child.val,
    (next.trans_le (Nat.mul_le_mul_right width (Nat.succ_le_of_lt parent.isLt))).trans_eq count⟩

/-- The actual descendant occurrence has precisely the child box of its given original parent occurrence. -/
public theorem descendantLeaf_box (coarse : Mesh coarseBudget) (fine : Mesh fineBudget)
    (extra : Nat) (depthRead : fineBudget.depth = coarseBudget.depth + extra)
    (parent : Fin coarse.leaves.length) (child : Fin (4 ^ extra)) :
    let atParent := coarse.leaves[parent.val]'parent.isLt
    let index := descendantLeaf coarse fine extra depthRead parent child
    let atChild := fine.leaves[index.val]'index.isLt
    atChild.1.val = (cells extra atParent.1.val)[child.val]'
      (child.isLt.trans_eq (cells_length extra atParent.1.val).symm) := by
  let coarseBox (leaf : Faces.Leaf coarse.vertices) := leaf.1.val
  let fineBox (leaf : Faces.Leaf fine.vertices) := leaf.1.val
  let parents := coarse.leaves.map coarseBox
  let children := fine.leaves.map fineBox
  have composed : children = parents.flatMap (cells extra) := fine.leafBoxes_eq.trans
    ((congrArg (fun depth => cells depth cell.box) depthRead).trans
      ((cells_add coarseBudget.depth extra cell.box).trans
        (congrArg (fun boxes => boxes.flatMap (cells extra)) coarse.leafBoxes_eq.symm)))
  let index := descendantLeaf coarse fine extra depthRead parent child
  have parentBound : parent.val < parents.length := parent.isLt.trans_eq (Map.length_map _ _).symm
  have childBound : index.val < children.length := index.isLt.trans_eq (Map.length_map _ _).symm
  have flatBound : index.val < (parents.flatMap (cells extra)).length :=
    childBound.trans_eq (congrArg List.length composed)
  have parentRead := Map.getElem_map coarseBox coarse.leaves parent.val parent.isLt parentBound
  have childRead := Map.getElem_map fineBox fine.leaves index.val index.isLt childBound
  have read := Flatten.getElem_flatMap_uniform parents (cells extra) (4 ^ extra)
    (fun box _ => cells_length extra box) parent.val parentBound child.val child.isLt flatBound
  have flatRead := (getElem_congr composed rfl childBound).trans read
  let childBox (parent : Box) := (cells extra parent)[child.val]'
    (child.isLt.trans_eq (cells_length extra parent).symm)
  have transported := congrArg childBox parentRead
  exact childRead.symm.trans (flatRead.trans transported)

/-- Materialize the exact original descendant indices using one saved block width and offset. -/
@[expose] public def descendantLeaves (coarse : Mesh coarseBudget) (fine : Mesh fineBudget)
    (extra : Nat) (depthRead : fineBudget.depth = coarseBudget.depth + extra) (parent : Fin coarse.leaves.length) :
    List (Fin fine.leaves.length) :=
  let width := 4 ^ extra
  let start := parent.val * width
  List.ofFn (n := width) fun child =>
    ⟨start + child.val, (descendantLeaf coarse fine extra depthRead parent child).isLt⟩

/-- The cached block preparation lists all original descendant indices in their same order. -/
public theorem descendantLeaves_eq (coarse : Mesh coarseBudget) (fine : Mesh fineBudget)
    (extra : Nat) (depthRead : fineBudget.depth = coarseBudget.depth + extra) (parent : Fin coarse.leaves.length) :
    descendantLeaves coarse fine extra depthRead parent =
      List.ofFn (descendantLeaf coarse fine extra depthRead parent) :=
  OfFn.Basic.ofFn_congr (fun _ => Fin.ext rfl)

/-- The actual native descendant occurrences retain the same complete ordered geometric footprint. -/
public theorem descendantLeafBoxes_eq (coarse : Mesh coarseBudget) (fine : Mesh fineBudget)
    (extra : Nat) (depthRead : fineBudget.depth = coarseBudget.depth + extra) (parent : Fin coarse.leaves.length) :
    let descendants := descendantLeaves coarse fine extra depthRead parent
    descendants.map (fun index => (fine.leaves[index.val]'index.isLt).1.val) =
      cells extra (coarse.leaves[parent.val]'parent.isLt).1.val := by
  let targets := cells extra (coarse.leaves[parent.val]'parent.isLt).1.val
  let native (index : Fin fine.leaves.length) := (fine.leaves[index.val]'index.isLt).1.val
  change (descendantLeaves coarse fine extra depthRead parent).map native = targets
  rw [descendantLeaves_eq, OfFn.Basic.map_ofFn]
  exact (OfFn.Basic.ofFn_congr_size (cells_length extra (coarse.leaves[parent.val]'parent.isLt).1.val).symm
    (fun child => native (descendantLeaf coarse fine extra depthRead parent child))
    (fun child : Fin targets.length => targets[child.val]'child.isLt) (fun child original same => by
      let childIndex : Fin targets.length := ⟨child.val, child.isLt.trans_eq (cells_length extra _).symm⟩
      have indexRead : childIndex = original := Fin.ext same
      exact (descendantLeaf_box coarse fine extra depthRead parent child).trans
        (congrArg (fun i : Fin targets.length => targets[i.val]'i.isLt) indexRead))).trans
    (OfFn.Basic.ofFn_getElem targets)

/-- The actual bounded native descendant list covers precisely the original parent's closed box.

The finite locator supplies the forward coverage. The ordered readback
recognizes its box as an actual retained occurrence, and any listed
descendant refines the same original parent box.
-/
public theorem descendantLeaves_covers (coarse : Mesh coarseBudget) (fine : Mesh fineBudget)
    (extra : Nat) (depthRead : fineBudget.depth = coarseBudget.depth + extra)
    (parent : Fin coarse.leaves.length) (point : Canonical) :
    let owner := (coarse.leaves[parent.val]'parent.isLt).1.val
    owner.Contains point ↔ ∃ index ∈ descendantLeaves coarse fine extra depthRead parent,
      (fine.leaves[index.val]'index.isLt).1.val.Contains point := by
  let owner := (coarse.leaves[parent.val]'parent.isLt).1.val
  let read (index : Fin fine.leaves.length) := (fine.leaves[index.val]'index.isLt).1.val
  let targets := descendantLeaves coarse fine extra depthRead parent
  have boxes : targets.map read = cells extra owner := descendantLeafBoxes_eq coarse fine extra depthRead parent
  constructor
  · intro inside
    let child := locate extra owner point
    have found : child ∈ targets.map read := boxes.symm ▸ locate_mem extra owner point
    obtain ⟨index, member, same⟩ := Map.mem_map.mp found
    exact ⟨index, member, (congrArg (fun box : Box => box.Contains point) same).mpr (locate_contains extra inside)⟩
  · rintro ⟨index, member, inside⟩
    have found : read index ∈ cells extra owner := boxes ▸ Map.mem_map_of_mem member
    exact (cells_refine extra owner found).contains inside

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh
