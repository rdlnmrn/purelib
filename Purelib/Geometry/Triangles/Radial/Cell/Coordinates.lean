module

public import Purelib.Geometry.Triangles.Radial
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Exact original parameter of a retained radial cell image -/

namespace Purelib.Geometry.Triangles.Radial

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)

/-- Recover the exact original radial parameter, choosing the cell's first chord at scale zero. -/
public def cellParameter (region : Box) (query : Point Rational) : Point Rational :=
  let scale := query.x + query.y
  ⟨scale, if scale = 0 then region.yLower else query.y / scale⟩

/-- An admitted image point's actual recovered parameter stays in the same original box.

The positive-scale branch reads its unique rational chord. At scale
zero the original radial map collapses the entire closed chord interval
to the same original vertex, including the chosen lower endpoint.
-/
public theorem cellParameter_read (region : Box) (query : Point Rational)
    (inside : ∃ parameter : Point Rational, region.Contains ⟨parameter.x, parameter.y⟩ ∧ map.eval parameter = query) :
    let parameter := cellParameter region query
    region.Contains ⟨parameter.x, parameter.y⟩ ∧ map.eval parameter = query := by
  obtain ⟨parameter, member, original⟩ := inside
  let scale := query.x + query.y
  have scaleRead : scale = parameter.x := by
    calc
      _ = (map.eval parameter).x + (map.eval parameter).y :=
        congrArg (fun value : Point Rational => value.x + value.y) original.symm
      _ = _ := by
        rw [eval]
        change parameter.x * (1 - parameter.y) + parameter.x * parameter.y = parameter.x
        ring1
  dsimp only [cellParameter]
  change region.Contains ⟨scale, if scale = 0 then region.yLower else query.y / scale⟩ ∧
    map.eval ⟨scale, if scale = 0 then region.yLower else query.y / scale⟩ = query
  by_cases collapsed : scale = 0
  · rw [ite_eq_left collapsed, collapsed]
    have zero : parameter.x = 0 := scaleRead.symm.trans collapsed
    have parameterRead : (⟨0, parameter.y⟩ : Point Rational) = parameter := Point.ext zero.symm rfl
    have middle : map.eval ⟨0, parameter.y⟩ = query := (congrArg map.eval parameterRead).trans original
    exact ⟨⟨zero ▸ member.1, zero ▸ member.2.1, le_rfl, region.y_valid⟩,
      (eval_zero _).trans ((eval_zero _).symm.trans middle)⟩
  · rw [ite_eq_right collapsed]
    have chord : query.y / scale = parameter.y := by
      apply Fraction.Field.mul_right_cancel_of_ne collapsed
      calc
        _ = query.y := Fraction.Field.div_mul_cancel_of_ne _ _ collapsed
        _ = parameter.x * parameter.y := (congrArg Point.y original).symm.trans
          (congrArg Point.y (eval parameter))
        _ = _ := by rw [scaleRead]; ring1
    exact ⟨⟨scaleRead.symm ▸ member.1, scaleRead.symm ▸ member.2.1,
      chord.symm ▸ member.2.2.1, chord.symm ▸ member.2.2.2⟩,
        (congrArg map.eval (Point.ext scaleRead chord)).trans original⟩

end Purelib.Geometry.Triangles.Radial
