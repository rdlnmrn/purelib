module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Refinement
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction.Order.Basic

/-! Complete directed rectangle perimeters subdivide in their original
coarse order. Inward reversal reverses both the coarse blocks and each
block's orientation; no coordinate occurrence is discarded. -/

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Geometry.Rational

/-- Reversing an axis word commutes with its complete signed descendant expansion. -/
public theorem reverseEdges_descendants (extra : Nat) (edges : List Edge)
    (axis : ∀ edge ∈ edges, edge.1.im = edge.2.im ∨ edge.1.re = edge.2.re) :
    (reverseEdges edges).flatMap (descendants extra) =
      reverseEdges (edges.flatMap (descendants extra)) := by
  induction edges with
  | nil => rfl
  | cons head tail previous =>
      have reversed : reverseEdges (head :: tail) = reverseEdges tail ++ [head.swap] := by
        unfold reverseEdges
        rewrite [Reverse.reverse_cons, Map.map_append]
        rfl
      have tailRead := previous (fun edge member => axis edge (List.mem_cons_of_mem head member))
      have headRead := descendants_swap extra head (axis head List.mem_cons_self)
      exact (congrArg (fun word => word.flatMap (descendants extra)) reversed).trans
        ((Flatten.flatMap_append (descendants extra) (reverseEdges tail) [head.swap]).trans
          ((congrArg₂ List.append tailRead
            (show ([head.swap].flatMap (descendants extra)) = reverseEdges (descendants extra head) from
              (Append.append_nil _).trans headRead)).trans
            (reverseEdges_append (descendants extra head) (tail.flatMap (descendants extra))).symm))

/-- A horizontal side's original coarse intervals expand into its exact finer side order. -/
public theorem horizontal_descendants (depth extra : Nat) (lower upper height : Fraction.Rational)
    (proper : lower < upper) :
    horizontalEdges (depth + extra) lower upper height =
      (horizontalEdges depth lower upper height).flatMap (descendants extra) := by
  exact (horizontalEdges_add depth extra lower upper height).trans
    (Flatten.flatMap_congr_direct
      (fun edge => horizontalEdges extra edge.1.re edge.2.re edge.1.im)
      (descendants extra) (horizontalEdges depth lower upper height) (by
        intro edge member
        have geometry := horizontalEdges_geometry depth lower upper height proper member
        exact (descendants_of_horizontal extra edge (geometry.2.1.trans geometry.2.2.symm)).symm))

/-- A vertical side's original coarse intervals expand into its exact finer side order. -/
public theorem vertical_descendants (depth extra : Nat) (horizontal lower upper : Fraction.Rational)
    (proper : lower < upper) :
    verticalEdges (depth + extra) horizontal lower upper =
      (verticalEdges depth horizontal lower upper).flatMap (descendants extra) := by
  exact (verticalEdges_add depth extra horizontal lower upper).trans
    (Flatten.flatMap_congr_direct
      (fun edge => verticalEdges extra edge.1.re edge.1.im edge.2.im)
      (descendants extra) (verticalEdges depth horizontal lower upper) (by
        intro edge member
        have geometry := verticalEdges_geometry depth horizontal lower upper proper member
        have different : edge.1.im ≠ edge.2.im := by
          intro same
          exact geometry.1.2 (same ▸ Fraction.Order.Basic.le_refl edge.1.im)
        exact (descendants_of_not_horizontal extra edge different).symm))

/-- The entire finer positive perimeter is the ordered descendant expansion of the original perimeter.

Every coarse edge contributes its complete directed block. Properness
ensures the original vertical sides are nonstationary, while the stored
axis directions handle top and left reversals explicitly.
-/
public theorem boundaryEdges_descendants (depth extra : Nat) (box : Box) (proper : box.Proper) :
    boundaryEdges (depth + extra) box = (boundaryEdges depth box).flatMap (descendants extra) := by
  have horizontal (height : Fraction.Rational) :=
    horizontal_descendants depth extra box.xLower box.xUpper height proper.1
  have vertical (position : Fraction.Rational) :=
    vertical_descendants depth extra position box.yLower box.yUpper proper.2
  have horizontalAxis (height : Fraction.Rational) :
      ∀ edge ∈ horizontalEdges depth box.xLower box.xUpper height,
        edge.1.im = edge.2.im ∨ edge.1.re = edge.2.re := by
    intro edge member
    have geometry := horizontalEdges_geometry depth box.xLower box.xUpper height proper.1 member
    exact Or.inl (geometry.2.1.trans geometry.2.2.symm)
  have verticalAxis (position : Fraction.Rational) :
      ∀ edge ∈ verticalEdges depth position box.yLower box.yUpper,
        edge.1.im = edge.2.im ∨ edge.1.re = edge.2.re := by
    intro edge member
    have geometry := verticalEdges_geometry depth position box.yLower box.yUpper proper.2 member
    exact Or.inr (geometry.2.1.trans geometry.2.2.symm)
  have top := (congrArg reverseEdges (horizontal box.yUpper)).trans
    (reverseEdges_descendants extra _ (horizontalAxis box.yUpper)).symm
  have left := (congrArg reverseEdges (vertical box.xLower)).trans
    (reverseEdges_descendants extra _ (verticalAxis box.xLower)).symm
  change horizontalEdges (depth + extra) box.xLower box.xUpper box.yLower ++
      (verticalEdges (depth + extra) box.xUpper box.yLower box.yUpper ++
        (reverseEdges (horizontalEdges (depth + extra) box.xLower box.xUpper box.yUpper) ++
          reverseEdges (verticalEdges (depth + extra) box.xLower box.yLower box.yUpper))) = _
  rewrite [boundaryEdges, Flatten.flatMap_append, Flatten.flatMap_append, Flatten.flatMap_append]
  exact congrArg₂ List.append (horizontal box.yLower)
    (congrArg₂ List.append (vertical box.xUpper) (congrArg₂ List.append top left))

/-- The entire finer inward perimeter retains every coarse inward block in its original traversal order. -/
public theorem reverseBoundaryEdges_descendants (depth extra : Nat) (box : Box) (proper : box.Proper) :
    reverseEdges (boundaryEdges (depth + extra) box) =
      (reverseEdges (boundaryEdges depth box)).flatMap (descendants extra) :=
  (congrArg reverseEdges (boundaryEdges_descendants depth extra box proper)).trans
    (reverseEdges_descendants extra (boundaryEdges depth box)
      (fun _edge member => boundaryEdges_axis depth box member)).symm

end Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
