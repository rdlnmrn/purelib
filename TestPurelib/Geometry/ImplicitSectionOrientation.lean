module

import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.CrossingStrip
meta import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.CrossingStrip
import Purelib.Geometry.Surfaces.Implicit.Mesh.Orientation
meta import Purelib.Geometry.Surfaces.Implicit.Mesh.Orientation
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field

/-! # Orientation of the original linear section shapes in both tetrahedral orders -/

namespace TestPurelib.Geometry.ImplicitSectionOrientation

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast (fromInt)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Space.Tetrahedron
open Purelib.Geometry.Surfaces.Implicit
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The displayed positive and negative determinant cases reflect the first coordinate. -/
private def positions (reflected : Bool) (index : Fin 4) : Vector3 Rational :=
  if index.val = 0 then ⟨0, 0, 0⟩
  else if index.val = 1 then ⟨if reflected then -1 else 1, 0, 0⟩
  else if index.val = 2 then ⟨0, 1, 0⟩
  else ⟨0, 0, 1⟩

/-- The first tetrahedron vertex is the lone negative value. -/
private def negativeApex (index : Fin 4) : Rational :=
  if index.val = 0 then -1 else 1

/-- The first tetrahedron vertex is the lone positive value. -/
private def positiveApex (index : Fin 4) : Rational :=
  if index.val = 0 then 1 else -1

/-- The first two values are negative and the last two are positive. -/
private def squareValues (index : Fin 4) : Rational :=
  if index.val < 2 then -1 else 1

/-- Retain the negative-apex condition on the exact original values. -/
private theorem negativeCut : TriangleSection negativeApex :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Retain the positive-apex condition through the same section on negated values. -/
private theorem positiveCut : TriangleSection (fun index => -positiveApex index) :=
  TriangleSection.ofPositiveApex (by decide +kernel) (by decide +kernel)

/-- Retain the original four values of the split quadrilateral. -/
private theorem squareCut : Quadrilateral squareValues :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- All emitted faces have the correct side, and every positive-apex key terminates at the original apex. -/
private def checked (reflected : Bool) : Bool :=
  let actual := positions reflected
  let negative := EdgeRoot.outwardTriangle (values := negativeApex) id actual negativeCut
  let positive := EdgeRoot.outwardPositiveTriangle (values := positiveApex) id actual positiveCut
  let square := EdgeRoot.outwardQuadrilateral (values := squareValues) id actual squareCut
  decide (0 < EdgeRoot.faceOrientation actual (actual 0) negative ∧
    EdgeRoot.faceOrientation actual (actual 0) positive < 0 ∧
    (∀ corner : Fin 3, (positive corner).val.finish = 0) ∧
    (∀ face : Fin 2, 0 < EdgeRoot.faceOrientation actual (actual 0) (square face)))

#guard checked false
#guard checked true

open Quadrilateral (Trace)

/-- Enumerate four rational entries in the original tetrahedron order. -/
private def ordered (zero one two three : Rational) : Fin 4 → Rational :=
  Fin.cases zero (Fin.cases one (Fin.cases two (Fin.cases three Fin.elim0)))

/-- The nonuniform original vertex values give a curved diagonal in shared fiber coordinates. -/
private def unequalValues : Fin 4 → Rational := ordered (-1) (-2) 1 1

/-- The original middle point lies on the nonuniform affine section and its diagonal. -/
private def diagonalMiddle : Barycentric :=
  ⟨ordered (1 / 2) 0 0 (1 / 2), by decide +kernel, by decide +kernel⟩

/-- Enclose the true crossing of the two original diagonals and recognize a coincident pair. -/
private def diagonalCrossing : Bool := Id.run do
  let cut : Quadrilateral unequalValues :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  let point := cut.point diagonalMiddle
  let straightSeam := ordered (-1) 0 0 1
  let curvedSeam := ordered 0 (-2) 0 1
  let straight := Trace.ofAffine squareValues straightSeam
  let curved := Trace.ofAffine unequalValues curvedSeam
  let interval : Bounds := ⟨0, 1, by decide +kernel⟩
  if mixed : point.Mixed Quadrilateral.labels then
    let fiber := point.fiber Quadrilateral.labels mixed
    match Trace.Crossing.inspect straight curved interval, Trace.Crossing.inspect straight straight interval with
    | .accepted crossing, .derivative _ =>
      let strip := Trace.Crossing.Strip.atDepth crossing 12
      let band := strip.bracket
      return decide (point.affine curvedSeam = 0 ∧ fiber.first.weight 1 = 2 / 5 ∧ fiber.last.weight 3 = 4 / 7 ∧
        band.interval.lower = 1696 / 4096 ∧ band.interval.upper = 1697 / 4096 ∧
        band.lowerValue < 0 ∧ 0 < band.upperValue ∧
        strip.rightPorts.1 < strip.leftPorts.1 ∧ strip.leftPorts.2 < strip.rightPorts.2 ∧
        Box.Content.boxContent strip.rectangle = 7 / fromInt 94896128)
    | _, _ => return false
  else return false

#guard diagonalCrossing

end TestPurelib.Geometry.ImplicitSectionOrientation
