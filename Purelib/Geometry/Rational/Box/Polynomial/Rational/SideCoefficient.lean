module

public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Geometry.Rational.Affine
public import Purelib.Data.Vector.Basic
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Tactic.Ring

/-! Exact signed coefficients along the four rational box sides. -/

public section

namespace Purelib.Geometry.Rational.Box

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane
open Purelib.Geometry.Rational.Box.Gaussian

/-- Read the same original horizontal coefficient along the increasing bottom side, with its true displacement. -/
@[expose] def bottomCoefficient (box : Box) (horizontal : RationalFunction 2) (time : Rational) : Canonical :=
  ⟨(box.xUpper - box.xLower) * horizontal.eval (fun component =>
    if component.val = 0 then box.xLower + time * (box.xUpper - box.xLower) else box.yLower), 0⟩

/-- Read the same original vertical coefficient along the increasing right side, with its true displacement. -/
@[expose] def rightCoefficient (box : Box) (vertical : RationalFunction 2) (time : Rational) : Canonical :=
  ⟨(box.yUpper - box.yLower) * vertical.eval (fun component =>
    if component.val = 0 then box.xUpper else box.yLower + time * (box.yUpper - box.yLower)), 0⟩

/-- Read the original horizontal coefficient along the descending top side, retaining its negative displacement. -/
@[expose] def topCoefficient (box : Box) (horizontal : RationalFunction 2) (time : Rational) : Canonical :=
  ⟨(box.xLower - box.xUpper) * horizontal.eval (fun component =>
    if component.val = 0 then box.xUpper + time * (box.xLower - box.xUpper) else box.yUpper), 0⟩

/-- Read the original vertical coefficient along the descending left side, retaining its negative displacement. -/
@[expose] def leftCoefficient (box : Box) (vertical : RationalFunction 2) (time : Rational) : Canonical :=
  ⟨(box.yLower - box.yUpper) * vertical.eval (fun component =>
    if component.val = 0 then box.xLower else box.yUpper + time * (box.yLower - box.yUpper)), 0⟩

/-- Select the original bottom, right, top or left coefficient in its signed boundary order. -/
@[expose] def sideCoefficient (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (side : Fin 4) (time : Rational) : Canonical :=
  if side.val = 0 then bottomCoefficient box (forms.get 0) time
  else if side.val = 1 then rightCoefficient box (forms.get 1) time
  else if side.val = 2 then topCoefficient box (forms.get 0) time
  else leftCoefficient box (forms.get 1) time

/-- The original side selector retains its four signed coefficient branches. -/
theorem sideCoefficient_original (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (side : Fin 4) (time : Rational) :
    sideCoefficient box forms side time =
      if side.val = 0 then bottomCoefficient box (forms.get 0) time
      else if side.val = 1 then rightCoefficient box (forms.get 1) time
      else if side.val = 2 then topCoefficient box (forms.get 0) time
      else leftCoefficient box (forms.get 1) time :=
  rfl

/-- Along any horizontal segment `(x0, y) → (x1, y)`, the affine form reading reduces to `forms.get 0`. -/
private theorem horizontal_value (forms : VectorData (RationalFunction 2) 2)
    (x0 x1 y time : Rational) :
    (⟨(x1 - x0) * (forms.get 0).eval (fun component =>
        if component.val = 0 then x0 + time * (x1 - x0) else y), 0⟩ : Canonical) =
      let start : Canonical := ⟨x0, y⟩
      let direction : Canonical := (⟨x1, y⟩ : Canonical) - start
      let point := Affine.line start direction time
      (⟨RationalForm.value forms ⟨point.re, point.im⟩ ⟨direction.re, direction.im⟩, 0⟩ : Canonical) := by
  have point : Affine.line (⟨x0, y⟩ : Canonical) ((⟨x1, y⟩ : Canonical) - ⟨x0, y⟩) time =
      ⟨x0 + time * (x1 - x0), y⟩ := by
    apply Basic.ext
    · change x0 + (time * (x1 - x0) - 0 * _) = _
      ring1
    · change y + (time * (y - y) + 0 * _) = _
      ring1
  have direction : (⟨x1, y⟩ : Canonical) - (⟨x0, y⟩ : Canonical) = (⟨x1 - x0, 0⟩ : Canonical) := by
    apply Basic.ext
    · rfl
    · change y - y = 0
      ring1
  dsimp only
  rewrite [point, direction]
  apply Basic.ext
  · change (x1 - x0) * (forms.get 0).eval (Point.environment ⟨x0 + time * (x1 - x0), y⟩) =
      (x1 - x0) * (forms.get 0).eval (Point.environment ⟨x0 + time * (x1 - x0), y⟩) +
        0 * (forms.get 1).eval (Point.environment ⟨x0 + time * (x1 - x0), y⟩)
    ring1
  · rfl

/-- Along any vertical segment `(x, y0) → (x, y1)`, the affine form reading reduces to `forms.get 1`. -/
private theorem vertical_value (forms : VectorData (RationalFunction 2) 2)
    (x y0 y1 time : Rational) :
    (⟨(y1 - y0) * (forms.get 1).eval (fun component =>
        if component.val = 0 then x else y0 + time * (y1 - y0)), 0⟩ : Canonical) =
      let start : Canonical := ⟨x, y0⟩
      let direction : Canonical := (⟨x, y1⟩ : Canonical) - start
      let point := Affine.line start direction time
      (⟨RationalForm.value forms ⟨point.re, point.im⟩ ⟨direction.re, direction.im⟩, 0⟩ : Canonical) := by
  have point : Affine.line (⟨x, y0⟩ : Canonical) ((⟨x, y1⟩ : Canonical) - ⟨x, y0⟩) time =
      ⟨x, y0 + time * (y1 - y0)⟩ := by
    apply Basic.ext
    · change x + (time * (x - x) - 0 * _) = _
      ring1
    · change y0 + (time * (y1 - y0) + 0 * _) = _
      ring1
  have direction : (⟨x, y1⟩ : Canonical) - (⟨x, y0⟩ : Canonical) = (⟨0, y1 - y0⟩ : Canonical) := by
    apply Basic.ext
    · change x - x = 0
      ring1
    · rfl
  dsimp only
  rewrite [point, direction]
  apply Basic.ext
  · change (y1 - y0) * (forms.get 1).eval (Point.environment ⟨x, y0 + time * (y1 - y0)⟩) =
      0 * (forms.get 0).eval (Point.environment ⟨x, y0 + time * (y1 - y0)⟩) +
        (y1 - y0) * (forms.get 1).eval (Point.environment ⟨x, y0 + time * (y1 - y0)⟩)
    ring1
  · rfl

/-- Each signed box coefficient is the original form on its actual affine side position and displacement.

The same corner owners determine both the point and velocity. Zero-width
sides and every signed orientation remain literal; no curve, derivative,
source programme or observation is constructed by this geometric reading.
-/
theorem sideCoefficient_value (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (side : Fin 4) (time : Rational) :
    sideCoefficient box forms side time =
      (let start := Corners.sideStart box side
       let direction := Corners.sideFinish box side - start
       let point := Affine.line start direction time
       (⟨RationalForm.value forms ⟨point.re, point.im⟩ ⟨direction.re, direction.im⟩, 0⟩ : Canonical)) := by
  obtain ⟨value, bound⟩ := side
  match value, bound with
  | 0, _ => exact horizontal_value forms box.xLower box.xUpper box.yLower time
  | 1, _ => exact vertical_value forms box.xUpper box.yLower box.yUpper time
  | 2, _ => exact horizontal_value forms box.xUpper box.xLower box.yUpper time
  | 3, _ => exact vertical_value forms box.xLower box.yUpper box.yLower time

end Purelib.Geometry.Rational.Box

end
