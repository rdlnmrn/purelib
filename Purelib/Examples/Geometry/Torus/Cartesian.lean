module

public import Purelib.Geometry.Space.Torus.Implicit
public import Purelib.Geometry.Surfaces.Implicit.Boundary
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Fin.Cases

/-!
# Cartesian subdivision of a rational ring torus

The sample fixes a finite three-axis subdivision of the enclosing box.
The exterior faces can subdivide more finely for the separate boundary
sign checks.
-/

namespace Purelib.Examples.Geometry.Torus.Cartesian

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Torus (Radii equation quartic equation_eval profile_circle horizontalRadius
  horizontalRadius_pos horizontalRadius_sq horizontalQuadrance_eq)
open Purelib.Geometry.Surfaces.Implicit (BoundaryPartition)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The regular ring torus with major radius 13/8 and unit minor radius. -/
public def radii : Radii := ⟨13 / 8, 1, by decide +kernel, by decide +kernel⟩

/-- The box containing the full zero level of the selected torus. -/
public def domain : Box :=
  ⟨fun axis => if axis = 2 then ⟨-(80 / 64), 80 / 64, by decide +kernel⟩
    else ⟨-(185 / 64), 185 / 64, by decide +kernel⟩⟩

/-- Every rational zero of the original equation belongs to the proposed enclosing box.

The two recovered circle equations bound the vertical coordinate and
horizontal quadrance directly by rational squares.
-/
public theorem contains_zero (point : Fin 3 → Rational) (zero : (equation radii).eval point = 0) :
    domain.Contains point := by
  let spatial : Vector3 Rational := ⟨point 0, point 1, point 2⟩
  have onLevel : quartic radii spatial = 0 := (equation_eval radii point).symm.trans zero
  let radius := horizontalRadius radii spatial
  have profile : (radius - 13 / 8) ^ 2 + point 2 ^ 2 = 1 ^ 2 := profile_circle radii spatial onLevel
  have radialSquare : (radius - 13 / 8) ^ 2 ≤ (1 : Rational) ^ 2 := by
    have sum := Arithmetic.add_le_add_direct (Basic.le_refl ((radius - 13 / 8) ^ 2))
      (Arithmetic.sq_nonneg_direct (point 2))
    rw [add_zero, profile] at sum
    exact sum
  have verticalSquare : point 2 ^ 2 ≤ (80 / 64 : Rational) ^ 2 := by
    have sum := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (radius - 13 / 8))
      (Basic.le_refl (point 2 ^ 2))
    rw [zero_add, profile] at sum
    exact sum.trans (by decide +kernel)
  have radiusBound : radius ≤ 185 / 64 := by
    have offset := Arithmetic.le_of_sq_le_sq_direct (by decide +kernel) radialSquare
    exact (Arithmetic.sub_le_iff_le_add_direct.mp offset).trans (by decide +kernel)
  have radiusSquare := Arithmetic.pow_le_pow_direct (horizontalRadius_pos radii spatial).le radiusBound 2
  have horizontal : point 0 ^ 2 + point 1 ^ 2 = radius ^ 2 :=
    (horizontalQuadrance_eq spatial).symm.trans (horizontalRadius_sq radii spatial onLevel).symm
  have firstSquare : point 0 ^ 2 ≤ (185 / 64 : Rational) ^ 2 := by
    have sum := Arithmetic.add_le_add_direct (Basic.le_refl (point 0 ^ 2))
      (Arithmetic.sq_nonneg_direct (point 1))
    rw [add_zero, horizontal] at sum
    exact sum.trans radiusSquare
  have secondSquare : point 1 ^ 2 ≤ (185 / 64 : Rational) ^ 2 := by
    have sum := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (point 0))
      (Basic.le_refl (point 1 ^ 2))
    rw [zero_add, horizontal] at sum
    exact sum.trans radiusSquare
  have bounds {reading cap : Rational} (positive : 0 ≤ cap) (squares : reading ^ 2 ≤ cap ^ 2) :
      -cap ≤ reading ∧ reading ≤ cap :=
    ⟨Arithmetic.neg_le_of_sq_le_sq_direct positive squares, Arithmetic.le_of_sq_le_sq_direct positive squares⟩
  intro axis
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
  · exact bounds (by decide +kernel) firstSquare
  · exact bounds (by decide +kernel) secondSquare
  · exact bounds (by decide +kernel) verticalSquare

/-- Split every crossed original leaf along a single coordinate plane. -/
private def cutAcross {box : Box} (partition : box.Partition) (axis : Fin 3)
    (coordinate : Rational) : box.Partition :=
  partition.refine fun child =>
    if below : (child.axis axis).lower < coordinate then
      if above : coordinate < (child.axis axis).upper then
        let cut : Box.Cut child := ⟨axis, coordinate, below, above⟩
        .split cut (.leaf cut.below) (.leaf cut.above)
      else .leaf child
    else .leaf child

/-- Read three original ordered banks of cuts in one hundred twenty-eighths of a unit. -/
private def cutNumerators : Fin 3 → List Rational :=
  Fin.cases [-213, -191, -157, -141, -53, 46, 135, 180, 212]
    (Fin.cases [-365, -215, -175, -149, -38, 47, 150, 171, 210]
      (fun _ => [-70, -50, -44, 45, 47, 68, 158]))

/-- Cut the enclosing box with all three entire banks of Cartesian planes. -/
public def partition : domain.Partition :=
  (List.ofFn (fun axis : Fin 3 => axis)).foldl (fun grid axis =>
    (cutNumerators axis).foldl (fun box numerator =>
      cutAcross box axis (numerator / 128)) grid) (.leaf domain)

/-- Subdivide the original enclosing faces for the independent boundary checks. -/
public def boundary (depth : Nat) : BoundaryPartition domain :=
  BoundaryPartition.bisect domain (Box.Partition.roundSchedule depth)

end Purelib.Examples.Geometry.Torus.Cartesian
