module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Data.List.Cartesian
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Tactic.Ring

/-! # Directed unit-square sides of the original generated polygon cells -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Vector (displacement scale transform)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- One original directed side of one original square cell. -/
abbrev SquareSide (triangles : Triangles saved) := SquareCell triangles × Fin 4

/-- Enumerate the original side occurrences in original cell and boundary order. -/
@[expose] def squareSides (triangles : Triangles saved) : List (SquareSide triangles) :=
  (squareCells triangles).flatMap
    (fun cell => (List.ofFn fun side : Fin 4 => side).map (fun side => (cell, side)))

/-- Every bounded square side occurs in the exact original inventory. -/
theorem mem_squareSides (triangles : Triangles saved) (side : SquareSide triangles) :
    side ∈ squareSides triangles := by
  obtain ⟨cell, index⟩ := side
  exact Flatten.mem_flatMap.mpr ⟨cell, mem_squareCells triangles cell,
    Map.mem_map.mpr ⟨index, OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, rfl⟩⟩

/-- Each exact original cell and local direction occurs once in the side inventory. -/
theorem squareSides_nodup (triangles : Triangles saved) : (squareSides triangles).Nodup :=
  Cartesian.productList_nodup _ _ (squareCells_nodup triangles)
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))

namespace SquareSide

/-- The first original native corner of the directed side. -/
@[expose] def nativeStart (side : SquareSide triangles) : Point Rational :=
  Chain.point (Corners.sideStart Box.unit side.2)

/-- The last original native corner of the directed side. -/
@[expose] def nativeFinish (side : SquareSide triangles) : Point Rational :=
  Chain.point (Corners.sideFinish Box.unit side.2)

/-- The original directed clock uses the affine combination of its two original corners. -/
@[expose] def nativePoint (side : SquareSide triangles) (time : Rational) : Point Rational :=
  affineCombination (1 - time) side.nativeStart time side.nativeFinish

/-- The original native starting corner belongs to the same unit box. -/
theorem nativeStart_mem (side : SquareSide triangles) : BarycentricSquare.Domain side.nativeStart :=
  Corners.sideStart_inside Box.unit side.2

/-- The original native terminal corner belongs to the same unit box. -/
theorem nativeFinish_mem (side : SquareSide triangles) : BarycentricSquare.Domain side.nativeFinish :=
  Corners.sideFinish_inside Box.unit side.2

/-- Every original unit clock tag stays in the same closed native box. -/
theorem nativePoint_mem (side : SquareSide triangles) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    BarycentricSquare.Domain (side.nativePoint time) := by
  have rest := Arithmetic.sub_nonneg_direct high
  have coordinate {first last : Rational} (firstLow : 0 ≤ first) (firstHigh : first ≤ 1)
      (lastLow : 0 ≤ last) (lastHigh : last ≤ 1) :
      0 ≤ (1 - time) * first + time * last ∧ (1 - time) * first + time * last ≤ 1 := by
    exact ⟨(show (0 : Rational) = 0 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct rest firstLow)
        (Arithmetic.mul_nonneg_direct low lastLow)),
      (Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct firstHigh rest)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct lastHigh low)).trans_eq (by ring1)⟩
  have starts := side.nativeStart_mem
  have finishes := side.nativeFinish_mem
  have first := coordinate starts.1 starts.2.1 finishes.1 finishes.2.1
  have last := coordinate starts.2.2.1 starts.2.2.2 finishes.2.2.1 finishes.2.2.2
  exact ⟨first.1, first.2, last.1, last.2⟩

/-- Read the physical starting point of the original selected side. -/
@[expose] def start (surface : triangles.Surface) (side : SquareSide triangles) : Point Rational :=
  (surface.squareMap side.1).eval side.nativeStart

/-- Read the physical terminal point of the original selected side. -/
@[expose] def finish (surface : triangles.Surface) (side : SquareSide triangles) : Point Rational :=
  (surface.squareMap side.1).eval side.nativeFinish

/-- Read the original directed side in its selected physical chart at the actual clock. -/
@[expose] def point (surface : triangles.Surface) (side : SquareSide triangles) (time : Rational) : Point Rational :=
  (surface.squareMap side.1).eval (side.nativePoint time)

/-- Read the chart's actual symbolic Jacobian on the original signed native displacement. -/
@[expose] def velocity (side : SquareSide triangles) {surface : triangles.Surface}
    (expressions : RationalMap.Expressions (surface.squareMap side.1)) (time : Rational) : Point Rational :=
  transform (Matrix.RationalFunctions.eval (environment (side.nativePoint time)) expressions.jacobian)
    (displacement side.nativeStart side.nativeFinish)

/-- The physical side position and velocity use its original endpoint weights and exact native clock. -/
theorem read (surface : triangles.Surface) (side : SquareSide triangles)
    (expressions : RationalMap.Expressions (surface.squareMap side.1)) (time : Rational)
    (low : 0 ≤ time) (high : time ≤ 1) :
    let a := BarycentricSquare.normalizer side.nativeStart
    let b := BarycentricSquare.normalizer side.nativeFinish
    let normal := (1 - time) * a + time * b
    point surface side time =
      scale normal⁻¹ (affineCombination ((1 - time) * a) (start surface side)
        (time * b) (finish surface side)) ∧
    side.velocity expressions time =
      scale (a * b / (normal * normal)) (displacement (start surface side) (finish surface side)) :=
  surface.squareSegment side.1 expressions side.nativeStart side.nativeFinish time
    side.nativeStart_mem side.nativeFinish_mem (side.nativePoint_mem time low high)

/-- Read the same physical directed square position through its compact barycentric evaluation. -/
def physicalPoint (surface : triangles.Surface) (side : SquareSide triangles) (time : Rational) : Point Rational :=
  surface.squarePoint side.1 (side.nativePoint time)

/-- Read the signed side velocity from its same original endpoints and exact projective factor. -/
@[noinline] def physicalVelocity (surface : triangles.Surface) (side : SquareSide triangles)
    (time : Rational) : Point Rational :=
  let a := BarycentricSquare.normalizer side.nativeStart
  let b := BarycentricSquare.normalizer side.nativeFinish
  let normal := (1 - time) * a + time * b
  scale (a * b / (normal * normal))
    (displacement (surface.squarePoint side.1 side.nativeStart) (surface.squarePoint side.1 side.nativeFinish))

/-- The direct point evaluator uses the same original chart and actual unit clock. -/
theorem physicalPoint_eq (surface : triangles.Surface) (side : SquareSide triangles) (time : Rational)
    (low : 0 ≤ time) (high : time ≤ 1) :
    side.physicalPoint surface time = side.point surface time :=
  surface.squarePoint_eq side.1 (side.nativePoint time) (side.nativePoint_mem time low high)

/-- The direct velocity evaluator reads the same actual original symbolic chart derivative. -/
theorem physicalVelocity_eq (surface : triangles.Surface) (side : SquareSide triangles)
    (expressions : RationalMap.Expressions (surface.squareMap side.1)) (time : Rational)
    (low : 0 ≤ time) (high : time ≤ 1) :
    side.physicalVelocity surface time = side.velocity expressions time := by
  unfold physicalVelocity
  rw [surface.squarePoint_eq side.1 side.nativeStart side.nativeStart_mem,
    surface.squarePoint_eq side.1 side.nativeFinish side.nativeFinish_mem]
  exact (side.read surface expressions time low high).2.symm

/-- The actual rectangular-side displacement is nonzero in its native coordinates. -/
theorem nativeDirection_nonzero (side : SquareSide triangles) :
    displacement side.nativeStart side.nativeFinish ≠ (⟨0, 0⟩ : Point Rational) := by
  change displacement (Chain.point (Corners.sideStart Box.unit side.2))
    (Chain.point (Corners.sideFinish Box.unit side.2)) ≠ _
  exact (by decide +kernel : ∀ index : Fin 4,
    displacement (Chain.point (Corners.sideStart Box.unit index))
      (Chain.point (Corners.sideFinish Box.unit index)) ≠ (⟨0, 0⟩ : Point Rational)) side.2

/-- The actual physical velocity of every original side is nonzero on its original unit clock. -/
theorem velocity_nonzero (surface : triangles.Surface) (side : SquareSide triangles)
    (expressions : RationalMap.Expressions (surface.squareMap side.1)) (time : Rational)
    (low : 0 ≤ time) (high : time ≤ 1) :
    side.velocity expressions time ≠ ⟨0, 0⟩ := by
  let point := side.nativePoint time
  have inside := side.nativePoint_mem time low high
  have domain := surface.squareMap_defined side.1 point inside
  have areaPositive := surface.positive side.1.1
  have floorPositive : (0 : Rational) < 1 / 27 :=
    Fraction.Order.Field.div_pos_direct (by decide) (by decide)
  have positive := (Arithmetic.mul_pos_direct areaPositive floorPositive).trans_le
    (surface.squareDeterminantFloor side.1 expressions point inside)
  let matrix := Matrix.RationalFunctions.eval (environment point) expressions.jacobian
  have nonzero : matrix.determinant ≠ 0 :=
    (expressions.determinant_eval point domain) ▸ positive.ne'
  exact Point.Vector.transform_nonzero ⟨matrix, nonzero⟩ _ side.nativeDirection_nonzero

end SquareSide

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

end
