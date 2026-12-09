module

import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.RefinementChildren.ClockWord
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Words
import Purelib.Data.List.Flatten.Index
import Purelib.Data.List.Map

/-! # Recover original coarse clocks at a fine signed key ordinal -/

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary

open Purelib.Data.List
open Purelib.Geometry.Rational.Affine (line)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (ParameterEdge dyadicEdges dyadicEdges_length)

/-- The exact row and child indices recover the original two affine clock coordinates.

The keys remain in the supplied signed order. The actual fine-word readback
and scalar ordinal pick the same coarse row and dyadic child.
-/
public theorem descendant_clockPoints
    (depth : Nat) (coarse fine : List Edge) (expanded : fine = coarse.flatMap (descendants depth))
    (index : Fin coarse.length) (child : Fin (2 ^ depth)) (position : Fin fine.length)
    (ordinal : 2 ^ depth * index.val + child.val = position.val)
    (axis : (coarse.get index).1.im = (coarse.get index).2.im ∨
      (coarse.get index).1.re = (coarse.get index).2.re)
    (intervals : List ParameterEdge) (read : intervals = dyadicEdges depth .first .last) :
    let width := (congrArg List.length read).trans (dyadicEdges_length depth .first .last)
    let interval := intervals.get (Fin.cast width.symm child)
    let key := coarse.get index
    fine.get position =
      (line key.1 (key.2 - key.1) interval.left.parameter, line key.1 (key.2 - key.1) interval.right.parameter) := by
  intro width interval key
  let children := descendants depth
  let clocks (parameter : ParameterEdge) :=
    (line key.1 (key.2 - key.1) parameter.left.parameter, line key.1 (key.2 - key.1) parameter.right.parameter)
  have lengths : ∀ entry ∈ coarse, (children entry).length = 2 ^ depth :=
    fun entry _ => descendants_length depth entry
  have inside := Flatten.flatMap_index_lt coarse children (2 ^ depth) lengths index child
  have native := Flatten.getElem_flatMap_uniform coarse children (2 ^ depth) lengths
    index.val index.isLt child.val child.isLt inside
  have fineIndex : position.val = index.val * 2 ^ depth + child.val :=
    ordinal.symm.trans (congrArg (fun offset => offset + child.val) (Nat.mul_comm (2 ^ depth) index.val))
  have descendantsRead := (descendants_clockWord depth key axis).trans (congrArg (List.map clocks) read.symm)
  have childBound : child.val < (children key).length := child.isLt.trans_eq (descendants_length depth key).symm
  have clockRead := getElem_congr descendantsRead (Eq.refl child.val) childBound
  let clockIndex := Fin.cast width.symm child
  have mapped := Map.getElem_map clocks intervals clockIndex.val clockIndex.isLt
    (clockIndex.isLt.trans_eq (Map.length_map clocks intervals).symm)
  exact (getElem_congr expanded fineIndex position.isLt).trans (native.trans (clockRead.trans mapped))

end Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
