module

public import Purelib.Geometry.Rational.Box.Subdivision.Coordinate
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-! # Actual directed sides of a coordinate subdivision -/

namespace Purelib.Geometry.Rational.Box

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Affine (line line_reverse)
open Purelib.Geometry.Rational.Box.Gaussian.Corners (sideStart sideFinish)

/-- The actual native point at unit time on a counterclockwise box side. -/
@[expose] public def sidePoint (box : Box) (side : Fin 4) (time : Rational) : Canonical :=
  line (sideStart box side) (sideFinish box side - sideStart box side) time

/-- The actual native unit-clock velocity on a counterclockwise box side. -/
@[expose] public def sideVector (box : Box) (side : Fin 4) : Canonical :=
  sideFinish box side - sideStart box side

namespace CoordinateCut

variable {box : Box}

/-- The two actual internal banks in the order of the child boxes.

Side codes retain the counterclockwise boundary order of each child, so the
first bank runs in the opposite direction to the second bank.
-/
@[expose] public def bank : CoordinateCut box → Fin 2 → Fin 4
  | .vertical .. => Fin.cases 1 (fun _ => 3)
  | .horizontal .. => Fin.cases 2 (fun _ => 0)

/-- The ordered child occurrences covering an original directed exterior side.

Bottom, right, top and left retain their original orientations. In
particular the upper and left sides list pieces in descending coordinates.
-/
@[expose] public def exterior (cut : CoordinateCut box) (side : Fin 4) : List (Fin 2 × Fin 4) :=
  match cut with
  | .vertical .. =>
    Fin.cases [(0, 0), (1, 0)] (Fin.cases [(1, 1)]
      (Fin.cases [(1, 2), (0, 2)] (Fin.cases [(0, 3)] Fin.elim0))) side
  | .horizontal .. =>
    Fin.cases [(0, 0)] (Fin.cases [(0, 1), (1, 1)]
      (Fin.cases [(1, 2)] (Fin.cases [(1, 3), (0, 3)] Fin.elim0))) side

/-- The two native internal banks trace exactly the same points with reversed clocks. -/
public theorem bank_sidePoint (cut : CoordinateCut box) (time : Rational) :
    (cut.child 1).sidePoint (cut.bank 1) time = (cut.child 0).sidePoint (cut.bank 0) (1 - time) := by
  cases cut with
  | vertical coordinate inside =>
    exact line_reverse ⟨coordinate, box.yLower⟩ ⟨coordinate, box.yUpper⟩ time
  | horizontal coordinate inside =>
    exact line_reverse ⟨box.xUpper, coordinate⟩ ⟨box.xLower, coordinate⟩ time

/-- The two native internal banks have exact opposite velocities at their matched clocks. -/
public theorem bank_sideVector (cut : CoordinateCut box) :
    (cut.child 1).sideVector (cut.bank 1) = -(cut.child 0).sideVector (cut.bank 0) := by
  cases cut with
  | vertical coordinate inside =>
    change (⟨coordinate, box.yLower⟩ : Canonical) - ⟨coordinate, box.yUpper⟩ =
      -((⟨coordinate, box.yUpper⟩ : Canonical) - ⟨coordinate, box.yLower⟩)
    ring1
  | horizontal coordinate inside =>
    change (⟨box.xUpper, coordinate⟩ : Canonical) - ⟨box.xLower, coordinate⟩ =
      -((⟨box.xLower, coordinate⟩ : Canonical) - ⟨box.xUpper, coordinate⟩)
    ring1

/-- Mapping the two actual internal banks through the original chart preserves their reversed clocks. -/
public theorem bank_image {Image : Type} (cut : CoordinateCut box) (chart : Canonical → Image)
    (time : Rational) :
    chart ((cut.child 1).sidePoint (cut.bank 1) time) =
      chart ((cut.child 0).sidePoint (cut.bank 0) (1 - time)) :=
  congrArg chart (cut.bank_sidePoint time)

end CoordinateCut
end Purelib.Geometry.Rational.Box
