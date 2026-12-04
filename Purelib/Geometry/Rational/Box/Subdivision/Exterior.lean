module

public import Purelib.Geometry.Rational.Box.Subdivision.Boundary
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Surviving corners and straight junctions of a coordinate cut -/

namespace Purelib.Geometry.Rational.Box

open Purelib.Data.Gaussian
open Basic (Canonical mul_re mul_im sub_re sub_im)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (sub_pos_direct)
open Purelib.Geometry.Rational.Box.Gaussian.Corners (sideStart sideFinish sideFinish_inside)

namespace CoordinateCut

variable {box : Box}

/-- The cut lies strictly inside its cut coordinate interval. -/
@[expose] public def Interior : CoordinateCut box → Prop
  | .vertical coordinate _ => box.xLower < coordinate ∧ coordinate < box.xUpper
  | .horizontal coordinate _ => box.yLower < coordinate ∧ coordinate < box.yUpper

/-- Both actual children have strictly positive coordinate widths for an interior cut of a proper box. -/
public theorem child_proper (cut : CoordinateCut box) (proper : box.Proper)
    (interior : cut.Interior) (child : Fin 2) : (cut.child child).Proper := by
  cases cut with
  | vertical coordinate inside =>
    exact Fin.cases ⟨interior.1, proper.2⟩ (fun _ => ⟨interior.2, proper.2⟩) child
  | horizontal coordinate inside =>
    exact Fin.cases ⟨proper.1, interior.1⟩ (fun _ => ⟨proper.1, interior.2⟩) child

/-- The actual initial and terminal exterior child points are the two original side corners. -/
public theorem exterior_endpoints (cut : CoordinateCut box) (side : Fin 4) :
    (cut.exterior side).head?.map (fun piece => sideStart (cut.child piece.1) piece.2) =
        some (sideStart box side) ∧
      (cut.exterior side).getLast?.map (fun piece => sideFinish (cut.child piece.1) piece.2) =
        some (sideFinish box side) := by
  cases cut <;>
    refine Fin.cases ⟨rfl, rfl⟩ (Fin.cases ⟨rfl, rfl⟩
      (Fin.cases ⟨rfl, rfl⟩ (Fin.cases ⟨rfl, rfl⟩ (fun impossible => nomatch impossible)))) side

/-- The two original sides intersected by the cut, in counterclockwise occurrence order. -/
@[expose] public def splitSide : CoordinateCut box → Fin 2 → Fin 4
  | .vertical .. => Fin.cases 0 (fun _ => 2)
  | .horizontal .. => Fin.cases 1 (fun _ => 3)

/-- The two actual consecutive child sides of one subdivided exterior side. -/
@[expose] public def splitPieces (cut : CoordinateCut box) (side : Fin 2) :
    (Fin 2 × Fin 4) × (Fin 2 × Fin 4) :=
  Fin.cases ((0, cut.splitSide side), (1, cut.splitSide side))
    (fun _ => ((1, cut.splitSide side), (0, cut.splitSide side))) side

/-- The two consecutive side pieces appear in the actual ordered exterior. -/
public theorem exterior_splitPieces (cut : CoordinateCut box) (side : Fin 2) :
    cut.exterior (cut.splitSide side) = [(cut.splitPieces side).1, (cut.splitPieces side).2] := by
  cases cut <;> exact Fin.cases rfl (fun _ => rfl) side

/-- The first actual child side finishes at the start of the second one. -/
public theorem splitPieces_join (cut : CoordinateCut box) (side : Fin 2) :
    let first := (cut.splitPieces side).1
    let second := (cut.splitPieces side).2
    sideFinish (cut.child first.1) first.2 = sideStart (cut.child second.1) second.2 := by
  cases cut <;> exact Fin.cases rfl (fun _ => rfl) side

/-- The original parent parameter at the joint between the two directed exterior pieces. -/
@[expose] public def splitJoint (cut : CoordinateCut box) (side : Fin 2) : Canonical :=
  let first := (cut.splitPieces side).1
  sideFinish (cut.child first.1) first.2

/-- The joint is in the original parent parameter domain. -/
public theorem splitJoint_inside (cut : CoordinateCut box) (side : Fin 2) :
    box.Contains (cut.splitJoint side) :=
  let first := (cut.splitPieces side).1
  (cut.child_refines first.1).contains (sideFinish_inside (cut.child first.1) first.2)

/-- Both directed velocities at a subdivided exterior junction are positive multiples of one oriented native axis.

The common direction is one of the four oriented coordinate axes. An
interior cut certifies that both clock factors are strictly positive.
-/
public theorem splitPieces_velocities (cut : CoordinateCut box) (interior : cut.Interior) (side : Fin 2) :
    let first := (cut.splitPieces side).1
    let second := (cut.splitPieces side).2
    ∃ axis : Canonical, ∃ firstFactor secondFactor : Rational,
      axis ≠ 0 ∧ 0 < firstFactor ∧ 0 < secondFactor ∧
        (cut.child first.1).sideVector first.2 = ⟨firstFactor, 0⟩ * axis ∧
        (cut.child second.1).sideVector second.2 = ⟨secondFactor, 0⟩ * axis := by
  cases cut with
  | vertical coordinate inside =>
    refine Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)) side
    · refine ⟨1, coordinate - box.xLower, box.xUpper - coordinate, by decide,
        sub_pos_direct interior.1, sub_pos_direct interior.2, ?_, ?_⟩
      · change ((⟨coordinate, box.yLower⟩ : Canonical) - ⟨box.xLower, box.yLower⟩) =
          (⟨coordinate - box.xLower, 0⟩ : Canonical) * ⟨1, 0⟩
        apply Basic.ext <;> simp only [sub_re, sub_im, mul_re, mul_im] <;> ring1
      · change ((⟨box.xUpper, box.yLower⟩ : Canonical) - ⟨coordinate, box.yLower⟩) =
          (⟨box.xUpper - coordinate, 0⟩ : Canonical) * ⟨1, 0⟩
        apply Basic.ext <;> simp only [sub_re, sub_im, mul_re, mul_im] <;> ring1
    · refine ⟨-1, box.xUpper - coordinate, coordinate - box.xLower, by decide,
        sub_pos_direct interior.2, sub_pos_direct interior.1, ?_, ?_⟩
      · change ((⟨coordinate, box.yUpper⟩ : Canonical) - ⟨box.xUpper, box.yUpper⟩) =
          (⟨box.xUpper - coordinate, 0⟩ : Canonical) * ⟨-1, 0⟩
        apply Basic.ext <;> simp only [sub_re, sub_im, mul_re, mul_im] <;> ring1
      · change ((⟨box.xLower, box.yUpper⟩ : Canonical) - ⟨coordinate, box.yUpper⟩) =
          (⟨coordinate - box.xLower, 0⟩ : Canonical) * ⟨-1, 0⟩
        apply Basic.ext <;> simp only [sub_re, sub_im, mul_re, mul_im] <;> ring1
  | horizontal coordinate inside =>
    refine Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)) side
    · refine ⟨⟨0, 1⟩, coordinate - box.yLower, box.yUpper - coordinate, by decide,
        sub_pos_direct interior.1, sub_pos_direct interior.2, ?_, ?_⟩
      · change ((⟨box.xUpper, coordinate⟩ : Canonical) - ⟨box.xUpper, box.yLower⟩) =
          (⟨coordinate - box.yLower, 0⟩ : Canonical) * ⟨0, 1⟩
        apply Basic.ext <;> simp only [sub_re, sub_im, mul_re, mul_im] <;> ring1
      · change ((⟨box.xUpper, box.yUpper⟩ : Canonical) - ⟨box.xUpper, coordinate⟩) =
          (⟨box.yUpper - coordinate, 0⟩ : Canonical) * ⟨0, 1⟩
        apply Basic.ext <;> simp only [sub_re, sub_im, mul_re, mul_im] <;> ring1
    · refine ⟨⟨0, -1⟩, box.yUpper - coordinate, coordinate - box.yLower, by decide,
        sub_pos_direct interior.2, sub_pos_direct interior.1, ?_, ?_⟩
      · change ((⟨box.xLower, coordinate⟩ : Canonical) - ⟨box.xLower, box.yUpper⟩) =
          (⟨box.yUpper - coordinate, 0⟩ : Canonical) * ⟨0, -1⟩
        apply Basic.ext <;> simp only [sub_re, sub_im, mul_re, mul_im] <;> ring1
      · change ((⟨box.xLower, box.yLower⟩ : Canonical) - ⟨box.xLower, coordinate⟩) =
          (⟨coordinate - box.yLower, 0⟩ : Canonical) * ⟨0, -1⟩
        apply Basic.ext <;> simp only [sub_re, sub_im, mul_re, mul_im] <;> ring1

end CoordinateCut
end Purelib.Geometry.Rational.Box
