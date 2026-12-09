module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Boundary.Exterior
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

/-! # Directed clock correspondence with the original physical strip exterior -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}

namespace ExteriorPiece

variable {slabs : Slabs strip cuts}

/-- The original normalized side parameter has the corresponding displayed supporting line. -/
private def OnSide (box : Box) (side : Index) (point : Canonical) : Prop :=
  if side.val = 0 then point.im = box.yLower
  else if side.val = 1 then point.re = box.xUpper
  else if side.val = 2 then point.im = box.yUpper
  else point.re = box.xLower

/-- Each exterior piece's endpoints lie on the corresponding original supporting line. -/
private theorem endpoint_support (slabs : Slabs strip cuts) {cell : slabs.Cell} {side : Index}
    (exterior : slabs.ExteriorSide cell side) :
    let child := (slabs.stripAt cell).box
    OnSide strip.box side (Corners.sideStart child side) ∧
      OnSide strip.box side (Corners.sideFinish child side) := by
  cases exterior with
  | bottom => exact ⟨rfl, rfl⟩
  | right last =>
      have terminal := slabs.chain.last_finish cell.val cell.isLt last
      exact ⟨terminal, terminal⟩
  | top => exact ⟨rfl, rfl⟩
  | left first =>
      have bound := first ▸ cell.isLt
      have same : cell = (⟨0, bound⟩ : slabs.Cell) := Fin.ext first
      have actual := congrArg (fun index : slabs.Cell => (slabs.intervals[index.val]'index.isLt).start) same
      have original := actual.trans (slabs.chain.first_start bound)
      exact ⟨original, original⟩

/-- The corresponding affine clock on the original normalized directed exterior side. -/
public def parentClock (piece : slabs.ExteriorPiece) (time : Rational) : Rational :=
  let child := (slabs.stripAt piece.1).box
  let side := piece.2.val
  let first := Corners.sideParameter strip.box side (Corners.sideStart child side)
  let last := Corners.sideParameter strip.box side (Corners.sideFinish child side)
  first + time * (last - first)

/-- Each generated exterior piece clock stays in the original directed parent unit interval. -/
public theorem parentClock_unit (checked : Prepared strip cuts depth) (piece : checked.slabs.ExteriorPiece)
    (time : Rational) (nonnegative : 0 ≤ time) (bounded : time ≤ 1) :
    0 ≤ piece.parentClock time ∧ piece.parentClock time ≤ 1 := by
  let slabs := checked.slabs
  let cell := piece.1
  let child := (slabs.stripAt cell).box
  let side := piece.2.val
  let endpoints := slabs.interval_inside (slabs.intervals[cell.val]'cell.isLt) (List.getElem_mem cell.isLt)
  have refines : child.Refines strip.box := ⟨endpoints.1.1, endpoints.2.2, Basic.le_refl _, Basic.le_refl _⟩
  have proper : strip.box.Proper := ⟨checked.proper, by change (0 : Rational) < 1; decide +kernel⟩
  have first := Corners.sideParameter_unit strip.box proper _
    (refines.contains (Corners.sideStart_inside child side)) side
  have last := Corners.sideParameter_unit strip.box proper _
    (refines.contains (Corners.sideFinish_inside child side)) side
  exact Box.coordinate_between first last ⟨nonnegative, bounded⟩

/-- The directed clock of each exterior piece runs strictly forward on its original side. -/
public theorem parentClock_strict (checked : Prepared strip cuts depth) (piece : checked.slabs.ExteriorPiece)
    {first last : Rational} (increasing : first < last) : piece.parentClock first < piece.parentClock last := by
  let child := (checked.slabs.stripAt piece.1).box
  let side := piece.2.val
  have childProper : child.Proper := ⟨checked.slabs.interval_proper _
    (List.getElem_mem piece.1.isLt), by change (0 : Rational) < 1; decide +kernel⟩
  have proper : strip.box.Proper := ⟨checked.proper, by change (0 : Rational) < 1; decide +kernel⟩
  have ordered := Corners.sideParameter_strict_of_proper strip.box child proper childProper side
  exact Arithmetic.add_lt_add_left_direct
    (Arithmetic.mul_lt_mul_of_pos_right_direct increasing (Arithmetic.sub_pos_direct ordered)) _

/-- The generated and original directed side clocks select the identical native chart parameter. -/
public theorem parameter_eq (checked : Prepared strip cuts depth) (piece : checked.slabs.ExteriorPiece)
    (time : Rational) : Boundary.parameter (checked.slabs.stripAt piece.1) piece.2.val time =
      Boundary.parameter strip piece.2.val (piece.parentClock time) := by
  let slab := checked.slabs.stripAt piece.1
  let side := piece.2.val
  let childStart := Corners.sideStart slab.box side
  let childFinish := Corners.sideFinish slab.box side
  let start := Corners.sideStart strip.box side
  let finish := Corners.sideFinish strip.box side
  let first := Corners.sideParameter strip.box side childStart
  let last := Corners.sideParameter strip.box side childFinish
  have support := endpoint_support checked.slabs piece.2.property
  have proper : strip.box.Proper := ⟨checked.proper, by change (0 : Rational) < 1; decide +kernel⟩
  have firstRead := Corners.line_sideParameter strip.box proper side childStart support.1
  have lastRead := Corners.line_sideParameter strip.box proper side childFinish support.2
  have same := Affine.line_interpolate start (finish - start) first last time
  change Affine.line start (finish - start) first = childStart at firstRead
  change Affine.line start (finish - start) last = childFinish at lastRead
  rw [firstRead, lastRead] at same
  have child := Boundary.parameter_eq slab side time
  have original := Boundary.parameter_eq strip side (piece.parentClock time)
  have exactPoint := child.trans (same.trans original.symm)
  exact Point.ext (congrArg Canonical.re exactPoint) (congrArg Canonical.im exactPoint)

/-- The original physical curve restricted to the retained clock is the actual generated exterior piece. -/
public theorem physical_eq (checked : Prepared strip cuts depth) (piece : checked.slabs.ExteriorPiece)
    (time : Rational) (nonnegative : 0 ≤ time) (bounded : time ≤ 1) :
    ((ofSlab checked piece.1).get piece.2.val).curve.point time =
      ((ofStrip strip).get piece.2.val).curve.point (piece.parentClock time) := by
  have original := piece.parentClock_unit checked time nonnegative bounded
  rw [((ofSlab checked piece.1).get piece.2.val).eval (checked.regularAt piece.1) time nonnegative bounded,
    ((ofStrip strip).get piece.2.val).eval checked.regular _ original.1 original.2,
    piece.parameter_eq checked]
  have same : (checked.slabs.stripAt piece.1).forward = strip.forward :=
    GraphStrip.forward_eq_of_ordinates rfl rfl
  rw [same]

/-- A selected horizontal cell or terminal vertical side contains the same original boundary parameter. -/
private theorem child_parameter (piece : slabs.ExteriorPiece) (point : Canonical)
    (inside : strip.box.Contains point) (support : OnSide strip.box piece.2.val point)
    (horizontal : (piece.2.val = 0 ∨ piece.2.val = 2) →
      (slabs.stripAt piece.1).horizontal.Contains point.re) :
    (slabs.stripAt piece.1).box.Contains point ∧ OnSide (slabs.stripAt piece.1).box piece.2.val point := by
  rcases piece with ⟨cell, side, exterior⟩
  let child := (slabs.stripAt cell).box
  have vertical : child.yLower ≤ point.im ∧ point.im ≤ child.yUpper := inside.2.2
  have endpoints := endpoint_support slabs exterior
  cases exterior with
  | bottom =>
    have bound := horizontal (Or.inl rfl)
    exact ⟨⟨bound.1, bound.2, vertical⟩, support⟩
  | right =>
    have atEnd : point.re = child.xUpper := support.trans endpoints.1.symm
    have bound : child.xLower ≤ point.re ∧ point.re ≤ child.xUpper := by
      rw [atEnd]
      exact ⟨child.x_valid, Basic.le_refl _⟩
    exact ⟨⟨bound.1, bound.2, vertical⟩, atEnd⟩
  | top =>
    have bound := horizontal (Or.inr rfl)
    exact ⟨⟨bound.1, bound.2, vertical⟩, support⟩
  | left =>
    have atStart : point.re = child.xLower := support.trans endpoints.1.symm
    have bound : child.xLower ≤ point.re ∧ point.re ≤ child.xUpper := by
      rw [atStart]
      exact ⟨Basic.le_refl _, child.x_valid⟩
    exact ⟨⟨bound.1, bound.2, vertical⟩, atStart⟩

/-- The original affine side stays on its corresponding transverse coordinate. -/
private theorem parameter_support (strip : GraphStrip) (side : Index) (time : Rational) :
    let param := Boundary.parameter strip side time
    OnSide strip.box side ⟨param.x, param.y⟩ := by
  dsimp only
  rw [Boundary.parameter_eq]
  have codes : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide +kernel
  rcases codes side with rfl | rfl | rfl | rfl
  · change (0 : Rational) + (time * (0 - 0) + 0 * (strip.horizontal.upper - strip.horizontal.lower)) = 0
    ring1
  · change strip.horizontal.upper + (time * (strip.horizontal.upper - strip.horizontal.upper) -
      0 * ((1 : Rational) - 0)) = strip.horizontal.upper
    ring1
  · change (1 : Rational) + (time * (1 - 1) + 0 * (strip.horizontal.lower - strip.horizontal.upper)) = 1
    ring1
  · change strip.horizontal.lower + (time * (strip.horizontal.lower - strip.horizontal.lower) -
      0 * ((0 : Rational) - 1)) = strip.horizontal.lower
    ring1

/-- Normalize the exact original side parameter to recover its clock. -/
private theorem parameter_clock (strip : GraphStrip) (proper : strip.box.Proper)
    (side : Index) (time : Rational) :
    let param := Boundary.parameter strip side time
    Corners.sideParameter strip.box side ⟨param.x, param.y⟩ = time := by
  dsimp only
  rw [Boundary.parameter_eq, Corners.sideParameter_line, Corners.sideParameter_start,
    Corners.sideParameter_finish strip.box proper]
  ring1

end ExteriorPiece

/-- Locate an arbitrary bounded clock of the actual parent boundary in its original exterior group.

The two graph sides use the original earliest horizontal cell scan. The
two terminal sides use their fixed original exterior occurrences. The
returned unit clock selects the same point without a new rational cut.
-/
public def Prepared.locateExterior (checked : Prepared strip cuts depth)
    (side : Index) (time : Rational) (nonnegative : 0 ≤ time) (bounded : time ≤ 1) :
    (piece : checked.slabs.ExteriorPiece) × {localTime : Rational //
      piece ∈ checked.exteriorGroup side ∧ 0 ≤ localTime ∧ localTime ≤ 1 ∧ piece.parentClock localTime = time} := by
  let param := Boundary.parameter strip side time
  let point : Canonical := ⟨param.x, param.y⟩
  have inside := Boundary.parameter_mem strip side time nonnegative bounded
  let selected := checked.slabs.locateHorizontal checked.proper param.x ⟨inside.1, inside.2.1⟩
  let chosen := checked.exteriorPosition side selected.val
  let piece := checked.exteriorPiece chosen.val
  have sameSide : piece.2.val = side := chosen.property.1
  have support : ExteriorPiece.OnSide strip.box piece.2.val point := by
    rw [sameSide]
    exact ExteriorPiece.parameter_support strip side time
  have horizontal (onBank : piece.2.val = 0 ∨ piece.2.val = 2) :
      (checked.slabs.stripAt piece.1).horizontal.Contains point.re := by
    rw [sameSide] at onBank
    rw [show piece.1 = selected.val from chosen.property.2 onBank]
    exact selected.property
  have child := piece.child_parameter point inside support horizontal
  let childStrip := checked.slabs.stripAt piece.1
  have proper : childStrip.box.Proper := ⟨checked.slabs.interval_proper _
    (List.getElem_mem piece.1.isLt), by change (0 : Rational) < 1; decide +kernel⟩
  have parentProper : strip.box.Proper := ⟨checked.proper, by change (0 : Rational) < 1; decide +kernel⟩
  let localTime := Corners.sideParameter childStrip.box piece.2.val point
  have timeBounds := Corners.sideParameter_unit childStrip.box proper point child.1 piece.2.val
  have localPoint := (Boundary.parameter_eq childStrip piece.2.val localTime).trans
    (Corners.line_sideParameter childStrip.box proper piece.2.val point child.2)
  have restricted := congrArg (fun p : Point Rational => (⟨p.x, p.y⟩ : Canonical))
    (piece.parameter_eq checked localTime)
  rw [sameSide] at restricted localPoint
  have samePoint := restricted.symm.trans localPoint
  have clock := congrArg (Corners.sideParameter strip.box side) samePoint
  rw [ExteriorPiece.parameter_clock strip parentProper side (piece.parentClock localTime),
    show Corners.sideParameter strip.box side point = time from ExteriorPiece.parameter_clock strip parentProper _ _]
    at clock
  have retained := (checked.mem_exteriorGroup side piece).mpr ⟨⟨chosen.val, rfl⟩, sameSide⟩
  exact ⟨piece, localTime, retained, timeBounds.1, timeBounds.2, clock⟩

/-- The selected source occurrence reads the exact original physical exterior point. -/
public theorem Prepared.locateExterior_physical (checked : Prepared strip cuts depth)
    (side : Index) (time : Rational) (nonnegative : 0 ≤ time) (bounded : time ≤ 1) :
    let location := checked.locateExterior side time nonnegative bounded
    ((ofSlab checked location.1.1).get location.1.2.val).curve.point location.2.val =
      ((ofStrip strip).get side).curve.point time := by
  let location := checked.locateExterior side time nonnegative bounded
  have proof := location.1.physical_eq checked location.2.val location.2.property.2.1 location.2.property.2.2.1
  have sideEq := ((checked.mem_exteriorGroup side location.1).mp location.2.property.1).2
  refine proof.trans ?_
  rw [sideEq, location.2.property.2.2.2]

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
