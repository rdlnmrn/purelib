module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Focused
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Cover
import Purelib.Data.Fin
import Purelib.Tactic.QuotientFreeOmega

/-! # Retain one checked focused inverse occurrence with its actual omitted siblings -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
  (Focused Gaussian cells child cells_child_readback cells_length)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (LinkOrder)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
variable {equation : Sparse Rational 3} {ambient : Box} {partition : ambient.Partition}
variable {orders : VectorData (LinkOrder owner) vertexCount} {points : Fin vertexCount → Vector3 Rational}

/-- The original ordinal chooses a quadrant and its unchanged subordinal. -/
private theorem ordinal_parts {width : Nat} (position : Fin (4 * width)) :
    (divNat position).val * width + (modNat position).val = position.val := by
  rw [Nat.mul_comm (divNat position).val width]
  exact congrArg Fin.val (mkDivMod_divNat_modNat position)

/-- Read one exact parent occurrence at its original child ordinal. -/
private theorem child_get (depth : Nat) (box : RayBox) (position : Fin (cells (depth + 1) box).length)
    (horizontal vertical : Bool) (offset : Fin (4 ^ depth))
    (ordinal : position.val = ((if vertical then 2 else 0) + (if horizontal then 1 else 0)) * 4 ^ depth + offset.val) :
    (cells (depth + 1) box).get position =
      (cells depth (child box horizontal vertical)).get (Fin.cast (cells_length depth _).symm offset) := by
  let next := ((if vertical then 2 else 0) + (if horizontal then 1 else 0)) * 4 ^ depth + offset.val
  have inside : next < (cells (depth + 1) box).length := by
    rw [show next = position.val from ordinal.symm]
    exact position.isLt
  have shifted : (cells (depth + 1) box)[position.val]'position.isLt = (cells (depth + 1) box)[next]'inside :=
    getElem_congr rfl ordinal position.isLt
  exact shifted.trans (cells_child_readback depth box horizontal vertical offset.val offset.isLt inside)

/-- Retain a checked original inverse at one bounded ordinal using one split per focus level.

Every sibling of the focused path is the actual original quadrant marked
omitted in its entirety. The original cell entry moves through child
readback equations without inspecting any of those siblings or building a
complete level.
-/
public def TargetCover.atIndex : (depth : Nat) → (box : RayBox) → (position : Fin (cells depth box).length) →
    Option (GridCell equation partition orders points ((cells depth box).get position)) →
    TargetCover equation partition orders points box
  | 0, box, position, entry => by
    have zero : position.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ position.isLt)
    have selected : (cells 0 box).get position = box := by
      have index : position = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext zero
      rw [index]
      rfl
    exact .leaf (selected ▸ entry)
  | depth + 1, box, position, entry => by
    let width := 4 ^ depth
    have size : (cells (depth + 1) box).length = 4 * width := by
      rw [cells_length, Nat.pow_succ, Nat.mul_comm (4 ^ depth) 4]
    let coded := Fin.cast size position
    let quadrant : Fin 4 := divNat coded
    let offset : Fin width := modNat coded
    let step (horizontal vertical : Bool)
        (correct : quadrant.val = (if vertical then 2 else 0) + (if horizontal then 1 else 0)) :
        TargetCover equation partition orders points (child box horizontal vertical) :=
      let subPosition := Fin.cast (cells_length depth _).symm offset
      have ordinal : position.val = ((if vertical then 2 else 0) + (if horizontal then 1 else 0)) *
          4 ^ depth + offset.val := (ordinal_parts coded).symm.trans (by rw [correct])
      TargetCover.atIndex depth (child box horizontal vertical) subPosition
        (child_get depth box position horizontal vertical offset ordinal ▸ entry)
    if first : quadrant.val = 0 then
      exact .split (step false false first) (.leaf none) (.leaf none) (.leaf none)
    else if second : quadrant.val = 1 then
      exact .split (.leaf none) (step true false second) (.leaf none) (.leaf none)
    else if third : quadrant.val = 2 then
      exact .split (.leaf none) (.leaf none) (step false true third) (.leaf none)
    else
      have fourth : quadrant.val = 3 := by have bound := quadrant.isLt; omega0
      exact .split (.leaf none) (.leaf none) (.leaf none) (step true true fourth)

/-- Preserve a focused rectangle's exact ordinal, independent of how ties in the focus were selected. -/
public def TargetCover.ofFocused {depth : Nat} {box : RayBox} {focus : Gaussian}
    (cell : Focused box focus depth) (entry : Option (GridCell equation partition orders points cell.box)) :
    TargetCover equation partition orders points box :=
  TargetCover.atIndex depth box cell.index (cell.box_eq ▸ entry)

namespace AtlasGrid

/-- The original focused result supplies its selected checked cell and the actual omitted sibling rectangles. -/
public def FocusedInspection.targetCover {axis : Fin 3} {ray : Point Rational} {depth : Nat}
    {target : RayBox} {request : Rational} {matchHeightIndex allowIndependentCount : Bool}
    (saved : FocusedInspection equation partition orders points target axis ray depth request matchHeightIndex
      allowIndependentCount) :
    TargetCover (chartEquation axis equation) (chartPartition axis partition).partition orders
      (fun vertex => chartPoint axis (points vertex)) target :=
  TargetCover.ofFocused saved.targetCell saved.entry

end AtlasGrid

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
