module
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.Append
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Curves.Hyperelliptic.Integration.CheckedDirectGeometry
public import Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinementsCore

import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Path.Gaussian.BoundaryRibbon
import Purelib.Integration.Path.Dyadic.DyadicBoundaryRibbon
public import Purelib.Integration.Path.Dyadic.DyadicPrimitivePaths
import Purelib.Tactic.Ring

open Purelib.Polynomial
open Purelib.Roots

public section

/-! Exact primitive paths of the retained checked midpoint tree. A child
count or a telescoping total alone is not used to identify vertex geometry. -/
namespace Purelib.Curves.Hyperelliptic.Paths.PreparedCheckedPrimitivePaths

open Purelib.Curves.Hyperelliptic.Integration.CheckedDirectGeometry (Mesh)

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Integration.Path.BoundaryRibbon (Coordinate Gaussian)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels (PreparedEdge)
open Purelib.Polynomial.ClearSheetContinuation.Subdivision (Endpoint)
open Purelib.Integration.Path.Dyadic.DyadicPrimitivePaths (dyadicIncrements)
open Purelib.Data.Gaussian.Basic.Canonical

open Purelib.Curves.Hyperelliptic in
open Purelib.Integration in
open Purelib.Data in
open Purelib.Geometry in
/-- The continuation midpoint equals the dyadic partition midpoint. -/
private theorem midpoint_eq (first last : Coordinate) :
    ClearSheetContinuation.midpoint first last = Rectangle.Partition.PreparedBoxPartitions.midpoint first last
      := by
  unfold ClearSheetContinuation.midpoint Rectangle.Partition.PreparedBoxPartitions.midpoint
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (c := 2) (by decide)
  calc
    _ = first + last := Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
    _ = first * 2 + ((last - first) / 2) * 2 := by
      rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)]; ring1
    _ = _ := by ring1

namespace CheckedDirectGeometry.Mesh

variable {genus : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {parent : PreparedEdge curve differential} {diameter : Coordinate} {depth :
    Nat} {left right : Endpoint}

open Purelib.Curves.Hyperelliptic in
open Purelib.Integration in
/-- Read the checked midpoint tree as the exact ordered dyadic primitive increments.

The original segment parameterization and retained endpoint parameters determine every child increment. -/
theorem primitive_increments (mesh : Mesh parent diameter depth left right) (value : Gaussian →
  Gaussian) :
    mesh.children.map (fun child => value (child.edge.point 1) - value (child.edge.point 0)) =
      dyadicIncrements (fun parameter => value (parent.segment.pointAt parameter))
        depth left.parameter right.parameter := by
  induction mesh with
  | leaf leaf _ =>
      change [value (leaf.edge.point 1) - value (leaf.edge.point 0)] = _
      rw [PreparedEdge.point_one, PreparedEdge.point_zero]
      rfl
  | split first second firstEq secondEq =>
      rw [Mesh.children, Data.List.Map.map_append, firstEq, secondEq,
        dyadicIncrements]
      dsimp only [Integration.CheckedDirectGeometry.midpoint]
      rw [midpoint_eq]

end CheckedDirectGeometry.Mesh

section
open Purelib.Integration
/-- Pointwise equality of sampled functions preserves every finite dyadic increment. -/
private theorem increments_congr {firstValue lastValue : Coordinate → Gaussian}
    (equal : ∀ parameter, firstValue parameter = lastValue parameter) (depth : Nat) (first last :
      Coordinate) :
    dyadicIncrements firstValue depth first last =
      dyadicIncrements lastValue depth first last := by
  induction depth generalizing first last with
  | zero => change [firstValue last - firstValue first] = [lastValue last - lastValue first]; rw [equal, equal]
  | succ depth ih =>
    let middle := Geometry.Rectangle.Partition.PreparedBoxPartitions.midpoint first last
    exact congrArg₂ List.append (ih first middle) (ih middle last)

/-- An affine parameter change commutes with the complete dyadic increment list. -/
private theorem increments_affine (value : Coordinate → Gaussian) (origin slope
  : Coordinate)
    (depth : Nat) (first last : Coordinate) :
    dyadicIncrements (fun parameter => value (origin + slope * parameter)) depth first
      last =
      dyadicIncrements value depth (origin + slope * first) (origin + slope * last) :=
        by
  induction depth generalizing first last with
  | zero => rfl
  | succ depth ih =>
    let middle := Geometry.Rectangle.Partition.PreparedBoxPartitions.midpoint first last
    let firstImage := origin + slope * first
    let lastImage := origin + slope * last
    have affine := Path.Dyadic.DyadicBoundaryRibbon.midpoint_affine origin slope first last
    exact (congrArg₂ List.append (ih first middle) (ih middle last)).trans
      (congrArg (fun point => dyadicIncrements value depth firstImage point ++
        dyadicIncrements value depth point lastImage) affine.symm)

end

open Purelib.Curves.Hyperelliptic in
open Purelib.Curves in
open Purelib.Integration in
open Purelib.Data in
/-- Convert dyadic primitive increments from a prepared edge's local parameter to its retained segment parameter.

The equality uses the exact left and requested right endpoint parameters without identifying functions by
extensionality. -/
theorem PreparedConstantModels.PreparedEdge.primitive_dyadic_increments
    {genus : Nat} {curve : HyperellipticCurve genus} {differential :
      Differential genus}
    (parent : PreparedEdge curve differential) (value : Gaussian → Gaussian)
      (depth : Nat) :
    dyadicIncrements (fun parameter => value (parent.point parameter)) depth 0 1 =
      dyadicIncrements (fun parameter => value (parent.segment.pointAt parameter))
        depth
        parent.left.parameter parent.request.endpoint.parameter := by
  have parameter (fraction : Coordinate) : value (parent.point fraction) =
      value (parent.segment.pointAt (parent.left.parameter +
        (parent.request.endpoint.parameter - parent.left.parameter) * fraction)) := by
    have equal := PreparedSheetContinuation.pointAt_parameterAt parent.segment parent.within
      parent.left parent.request fraction
    rw [PreparedSheetContinuation.parameterAt_eq_affine] at equal
    have reorder : parent.left.parameter + fraction * (parent.request.endpoint.parameter - parent.left.parameter) =
        parent.left.parameter + (parent.request.endpoint.parameter - parent.left.parameter) * fraction := by ring1
    rw [reorder] at equal
    exact congrArg value equal.symm
  rw [increments_congr parameter]
  have affine := increments_affine (fun parameter => value (parent.segment.pointAt parameter)) parent.left.parameter
    (parent.request.endpoint.parameter - parent.left.parameter) depth 0 1
  rw [Rat.Fraction.Field.mul_zero_direct, _root_.add_zero,
    Rat.Fraction.Field.mul_one_direct,
    show parent.left.parameter + (parent.request.endpoint.parameter - parent.left.parameter) =
      parent.request.endpoint.parameter by ring1] at affine
  exact affine

namespace CheckedDirectGeometry.Mesh

open Purelib.Curves.Hyperelliptic in
open Purelib.Curves in
open Purelib.Integration in
/-- Further subdivision of every checked child yields the original segment path at the summed depth.

The equality preserves the entire ordered increment list and all intermediate points. -/
theorem primitive_refined_increments
    {genus : Nat} {curve : HyperellipticCurve genus} {differential :
      Differential genus}
    {parent : PreparedEdge curve differential} {diameter : Coordinate} {depth : Nat} {left right :
      Endpoint}
    (mesh : Mesh parent diameter depth left right) (value : Gaussian → Gaussian)
      (fine : Nat) :
    (mesh.children.map (fun child =>
      dyadicIncrements (fun parameter => value (child.edge.point parameter)) fine 0
        1)).flatten =
      dyadicIncrements (fun parameter => value (parent.segment.pointAt parameter))
        (depth + fine) left.parameter right.parameter := by
  induction mesh with
  | leaf leaf _ =>
      change (dyadicIncrements (fun parameter => value (leaf.edge.point parameter))
        fine 0 1) ++ [] = _
      rw [Data.List.Append.append_nil,
        PreparedConstantModels.PreparedEdge.primitive_dyadic_increments leaf.edge,
        Nat.zero_add]
      rfl
  | split first second firstEq secondEq =>
      rw [Mesh.children, Data.List.Map.map_append, Data.List.Flatten.flatten_append, firstEq, secondEq,
        Nat.succ_add, dyadicIncrements]
      dsimp only [Integration.CheckedDirectGeometry.midpoint]
      rw [midpoint_eq]

end CheckedDirectGeometry.Mesh

namespace PreparedDirectDyadicRefinements

variable {genus : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}

section
open Purelib.Curves.Hyperelliptic
open Purelib.Integration
/-- Read a checked parent block as its exact primitive path on the parent's unit interval. -/
theorem checkedParentBlock_primitive_increments (parent : CenteredEdge curve differential)
    {diameter : Coordinate} {depth : Nat}
    (mesh : Mesh parent.edge diameter depth parent.edge.left
      parent.edge.request.endpoint)
    (value : Gaussian → Gaussian) :
    (Integration.PreparedDirectDyadicRefinements.checkedParentBlock parent mesh).children.map (fun child => value
      (child.edge.point 1) - value (child.edge.point 0)) =
      dyadicIncrements (fun parameter => value (parent.edge.point parameter)) depth 0 1
        := by
  rw [Integration.PreparedDirectDyadicRefinements.checkedParentBlock_children,
    CheckedDirectGeometry.Mesh.primitive_increments mesh,
    PreparedConstantModels.PreparedEdge.primitive_dyadic_increments parent.edge]

/-- Nested child refinement preserves the parent's complete primitive path at the combined depth. -/
theorem checkedParentBlock_primitive_refined_increments (parent : CenteredEdge curve differential)
    {diameter : Coordinate} {depth : Nat}
    (mesh : Mesh parent.edge diameter depth parent.edge.left
      parent.edge.request.endpoint)
    (value : Gaussian → Gaussian) (fine : Nat) :
    ((Integration.PreparedDirectDyadicRefinements.checkedParentBlock parent mesh).children.map (fun child =>
      dyadicIncrements (fun parameter => value (child.edge.point parameter)) fine 0
        1)).flatten =
      dyadicIncrements (fun parameter => value (parent.edge.point parameter)) (depth +
        fine) 0 1 := by
  rw [Integration.PreparedDirectDyadicRefinements.checkedParentBlock_children,
    CheckedDirectGeometry.Mesh.primitive_refined_increments mesh,
    PreparedConstantModels.PreparedEdge.primitive_dyadic_increments parent.edge]

end

open Purelib.Curves.Hyperelliptic in
open Purelib.Integration in
/-- Grouped checked refinements preserve complete primitive paths in the original parent order.

Refining each retained child again equals refining each original parent at the summed depth and concatenating those
paths. -/
theorem CheckedDirectMeshes.primitive_refined_increments
    {depth : Nat} {diameter : Coordinate} {parents : List (CenteredEdge curve differential)}
    (meshes : Integration.PreparedDirectDyadicRefinements.CheckedDirectMeshes depth diameter parents) (value :
      Gaussian → Gaussian) (fine : Nat) :
    (meshes.toBlocks.children.map (fun child =>
      dyadicIncrements (fun parameter => value (child.edge.point parameter)) fine 0
        1)).flatten =
      (parents.map (fun parent =>
        dyadicIncrements (fun parameter => value (parent.edge.point parameter)) (depth
          + fine) 0 1)).flatten := by
  induction meshes with
  | nil => rfl
  | @cons parent remaining mesh tail ih =>
      rw [Integration.PreparedDirectDyadicRefinements.CheckedDirectMeshes.toBlocks_cons_children,
        Data.List.Map.map_append, Data.List.Flatten.flatten_append]
      have head := checkedParentBlock_primitive_refined_increments parent mesh value fine
      rw [Integration.PreparedDirectDyadicRefinements.checkedParentBlock_children] at head
      exact congrArg₂ List.append head ih

end PreparedDirectDyadicRefinements

end Purelib.Curves.Hyperelliptic.Paths.PreparedCheckedPrimitivePaths
