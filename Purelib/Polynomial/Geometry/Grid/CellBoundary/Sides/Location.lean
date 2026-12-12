module

public import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Location
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Exact locations on the directed dyadic subedges of a selected grid side -/

namespace Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps.GridSide

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order.Basic (le_antisymm)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition

/-- A point of an enclosing side in a contained box lies on that box's same side.

The original side normals coincide by the corresponding two opposite
coordinate bounds. The transverse position is kept unchanged.
-/
public theorem onLine_of_refines (side : GridSide) {inner outer : Box} {point : Canonical}
    (within : inner.Refines outer) (inside : inner.Contains point) (onLine : side.OnLine outer point) :
    side.Exterior inner outer ∧ side.OnLine inner point := by
  cases side with
  | bottom =>
    have same := le_antisymm _ _ (inside.2.2.1.trans_eq onLine) within.2.2.1
    exact ⟨same, onLine.trans same.symm⟩
  | right =>
    have same := le_antisymm _ _ within.2.1 (onLine.symm.trans_le inside.2.1)
    exact ⟨same, onLine.trans same.symm⟩
  | top =>
    have same := le_antisymm _ _ within.2.2.2 (onLine.symm.trans_le inside.2.2.2)
    exact ⟨same, onLine.trans same.symm⟩
  | left =>
    have same := le_antisymm _ _ (inside.1.trans_eq onLine) within.1
    exact ⟨same, onLine.trans same.symm⟩

/-- Locate an actual point on its selected directed side at the original dyadic depth.

The two increasing axis locators read exact subedges. Top and left use
those same subedges with their actual reversed orientations and clocks.
-/
public def locateEdge (side : GridSide) (depth : Nat) {box : Box} (proper : box.Proper)
    (point : Canonical) (inside : box.Contains point) (onLine : side.OnLine box point) :
    PreparedBoxBoundary.Located (side.edges depth box) point := by
  cases side with
  | bottom =>
    have read := Purelib.Data.Gaussian.Basic.ext (left := (⟨point.re, box.yLower⟩ : Canonical)) (right := point)
      rfl onLine.symm
    exact read ▸ PreparedBoxBoundary.locateHorizontal depth box.xLower box.xUpper box.yLower point.re
      proper.1 ⟨inside.1, inside.2.1⟩
  | right =>
    have read := Purelib.Data.Gaussian.Basic.ext (left := (⟨box.xUpper, point.im⟩ : Canonical)) (right := point)
      onLine.symm rfl
    exact read ▸ PreparedBoxBoundary.locateVertical depth box.xUpper box.yLower box.yUpper point.im
      proper.2 inside.2.2
  | top =>
    have read := Purelib.Data.Gaussian.Basic.ext (left := (⟨point.re, box.yUpper⟩ : Canonical)) (right := point)
      rfl onLine.symm
    exact read ▸ (PreparedBoxBoundary.locateHorizontal depth box.xLower box.xUpper box.yUpper point.re
      proper.1 ⟨inside.1, inside.2.1⟩).reverse
  | left =>
    have read := Purelib.Data.Gaussian.Basic.ext (left := (⟨box.xLower, point.im⟩ : Canonical)) (right := point)
      onLine.symm rfl
    exact read ▸ (PreparedBoxBoundary.locateVertical depth box.xLower box.yLower box.yUpper point.im
      proper.2 inside.2.2).reverse

end Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps.GridSide
