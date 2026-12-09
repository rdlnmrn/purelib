module
import Purelib.Data.List.Membership

public import Purelib.Geometry.Rational.Box.Subdivision.Exterior
public import Purelib.Topology.Chain.PathBoundary
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Data.List.Permutation

/-! # Original directed path and occurrence accounting for a coordinate cut -/

namespace Purelib.Geometry.Rational.Box.CoordinateCut

open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Affine (line_interpolate)
open Purelib.Geometry.Rational.Box.Gaussian.Corners
  (sideStart sideFinish sideParameter line_sideParameter SameSideSupport)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {box : Box}

/-- The actual two child perimeters retain all their original side occurrences. -/
@[expose] public def childSides : List (Fin 2 × Fin 4) :=
  ([0, 1] : List (Fin 2)).flatMap fun child => [(child, 0), (child, 1), (child, 2), (child, 3)]

/-- The ordered whole exterior matches the four original directed parent sides. -/
@[expose] public def exteriorWord (cut : CoordinateCut box) : List (Fin 2 × Fin 4) :=
  cut.exterior 0 ++ cut.exterior 1 ++ cut.exterior 2 ++ cut.exterior 3

/-- Each original side is an exact endpoint path of its directed child occurrences. -/
public theorem exterior_path (cut : CoordinateCut box) (side : Fin 4) :
    PathEndpoints (fun piece => sideStart (cut.child piece.1) piece.2)
      (fun piece => sideFinish (cut.child piece.1) piece.2)
      (cut.exterior side) (sideStart box side) (sideFinish box side) := by
  cases cut with
  | vertical coordinate inside =>
    refine Fin.cases (.cons (.cons (.nil _))) (Fin.cases (.cons (.nil _))
      (Fin.cases (.cons (.cons (.nil _))) (Fin.cases (.cons (.nil _)) (fun impossible => nomatch impossible)))) side
  | horizontal coordinate inside =>
    refine Fin.cases (.cons (.nil _)) (Fin.cases (.cons (.cons (.nil _)))
      (Fin.cases (.cons (.nil _)) (Fin.cases (.cons (.cons (.nil _))) (fun impossible => nomatch impossible)))) side

/-- The original side support fixes the transverse coordinate of each displayed point. -/
private def onSide (box : Box) (side : Fin 4) (point : Canonical) : Prop :=
  if side.val = 0 then point.im = box.yLower
  else if side.val = 1 then point.re = box.xUpper
  else if side.val = 2 then point.im = box.yUpper else point.re = box.xLower

/-- An actual exterior occurrence keeps its side code and both endpoints on the original supporting line. -/
private theorem exterior_support (cut : CoordinateCut box) (side : Fin 4) (piece : Fin 2 × Fin 4)
    (member : piece ∈ cut.exterior side) :
    piece.2 = side ∧ onSide box side (sideStart (cut.child piece.1) piece.2) ∧
      onSide box side (sideFinish (cut.child piece.1) piece.2) := by
  have indices : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices side with rfl | rfl | rfl | rfl <;> cases cut
  · change piece ∈ [(0, 0), (1, 0)] at member
    rcases Membership.mem_cons.mp member with rfl | other
    · exact ⟨rfl, rfl, rfl⟩
    · have same := Membership.mem_singleton.mp other
      cases same
      exact ⟨rfl, rfl, rfl⟩
  · change piece ∈ [(0, 0)] at member
    have same := Membership.mem_singleton.mp member
    cases same
    exact ⟨rfl, rfl, rfl⟩
  · change piece ∈ [(1, 1)] at member
    have same := Membership.mem_singleton.mp member
    cases same
    exact ⟨rfl, rfl, rfl⟩
  · change piece ∈ [(0, 1), (1, 1)] at member
    rcases Membership.mem_cons.mp member with rfl | other
    · exact ⟨rfl, rfl, rfl⟩
    · have same := Membership.mem_singleton.mp other
      cases same
      exact ⟨rfl, rfl, rfl⟩
  · change piece ∈ [(1, 2), (0, 2)] at member
    rcases Membership.mem_cons.mp member with rfl | other
    · exact ⟨rfl, rfl, rfl⟩
    · have same := Membership.mem_singleton.mp other
      cases same
      exact ⟨rfl, rfl, rfl⟩
  · change piece ∈ [(1, 2)] at member
    have same := Membership.mem_singleton.mp member
    cases same
    exact ⟨rfl, rfl, rfl⟩
  · change piece ∈ [(0, 3)] at member
    have same := Membership.mem_singleton.mp member
    cases same
    exact ⟨rfl, rfl, rfl⟩
  · change piece ∈ [(1, 3), (0, 3)] at member
    rcases Membership.mem_cons.mp member with rfl | other
    · exact ⟨rfl, rfl, rfl⟩
    · have same := Membership.mem_singleton.mp other
      cases same
      exact ⟨rfl, rfl, rfl⟩

/-- The original exterior child keeps its ordered side and the unchanged supporting line. -/
public theorem exterior_sameSideSupport (cut : CoordinateCut box) (side : Fin 4) (piece : Fin 2 × Fin 4)
    (member : piece ∈ cut.exterior side) :
    piece.2 = side ∧ SameSideSupport box (cut.child piece.1) side := by
  obtain ⟨code, first, _⟩ := cut.exterior_support side piece member
  exact ⟨code, (SameSideSupport.start_iff box (cut.child piece.1) side).mpr (code ▸ first)⟩

/-- An exterior child side retains its exact affine clock on its original directed parent side.

The initial and terminal clocks read the original parent coordinate of the
actual endpoints. The same native point equation therefore holds under any
original chart evaluation.
-/
public theorem exterior_sidePoint (cut : CoordinateCut box) (proper : box.Proper) (side : Fin 4)
    (piece : Fin 2 × Fin 4) (member : piece ∈ cut.exterior side) (time : Rational) :
    let first := sideParameter box side (sideStart (cut.child piece.1) piece.2)
    let last := sideParameter box side (sideFinish (cut.child piece.1) piece.2)
    (cut.child piece.1).sidePoint piece.2 time = box.sidePoint side (first + time * (last - first)) := by
  let start := sideStart box side
  let direction := sideFinish box side - start
  let childStart := sideStart (cut.child piece.1) piece.2
  let childFinish := sideFinish (cut.child piece.1) piece.2
  have support := (cut.exterior_support side piece member).2
  let first := sideParameter box side childStart
  let last := sideParameter box side childFinish
  have atFirst := line_sideParameter box proper side childStart support.1
  have atLast := line_sideParameter box proper side childFinish support.2
  have interpolates := line_interpolate start direction first last time
  change Rational.Affine.line start direction first = childStart at atFirst
  change Rational.Affine.line start direction last = childFinish at atLast
  change Rational.Affine.line childStart (childFinish - childStart) time = _
  rw [atFirst, atLast] at interpolates
  exact interpolates

/-- Every child occurrence appears in the original exterior ordering or in the single opposite pair.

The finite checker compares the exact two inventories including both
internal bank positions. Its certificate preserves repeated endpoints
without identifying distinct side occurrences.
-/
public theorem incidence (cut : CoordinateCut box) :
    List.Perm childSides (cut.exteriorWord ++ [(0, cut.bank 0), (1, cut.bank 1)]) := by
  let result := Permutation.certify childSides (cut.exteriorWord ++ [(0, cut.bank 0), (1, cut.bank 1)])
  have accepted : result.isOk = true := by
    cases cut <;> rfl
  cases read : result with
  | ok certificate => exact certificate.permutation
  | error invalid =>
    rewrite [read] at accepted
    cases accepted

end Purelib.Geometry.Rational.Box.CoordinateCut


namespace Purelib.Geometry.Rational.Box.Gaussian.Corners.SameSideSupport

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Affine (line_interpolate)

/-- Read the actual native side point with its original parent's affine clock.

The exact side incidence only requires the transverse supporting
coordinate to match. The directed affine clock is recovered from the
actual endpoints of the child in the same original proper parent.
-/
public theorem sidePoint {parent child : Box} {side : Fin 4}
    (support : SameSideSupport parent child side) (proper : parent.Proper) (time : Rational) :
    let first := sideParameter parent side (sideStart child side)
    let last := sideParameter parent side (sideFinish child side)
    child.sidePoint side time = parent.sidePoint side (first + time * (last - first)) := by
  have begins := line_sideParameter parent proper side _ ((start_iff parent child side).mp support)
  have finishes := line_sideParameter parent proper side _ ((finish_iff parent child side).mp support)
  have points := line_interpolate (sideStart parent side) (sideFinish parent side - sideStart parent side)
    (sideParameter parent side (sideStart child side)) (sideParameter parent side (sideFinish child side)) time
  rw [begins, finishes] at points
  exact points

end Purelib.Geometry.Rational.Box.Gaussian.Corners.SameSideSupport
