module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.PeriodBoundary
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Reversal
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Tactic.Ring

/-! # Smooth seam readback between independently prepared polygons -/

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareBoundaryJets

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {loops otherLoops : List (List (Point Rational))}
  {saved : Prepared loops} {otherSaved : Prepared otherLoops}
  {triangles : Triangles saved} {otherTriangles : Triangles otherSaved}
  {surface : triangles.Surface} {other : otherTriangles.Surface}
  {metric : Field} {firstPartials lastPartials : Field.Expressions metric}

/-- The two original retained quotient curves follow the opposed half-side positions. -/
private theorem halfReverse {first : SquareSide triangles} {last : SquareSide otherTriangles}
    (firstJet : first.Jets surface) (lastJet : last.Jets other)
    (start : last.start other = first.finish surface) (finish : last.finish other = first.start surface)
    (startWeight : BarycentricSquare.normalizer last.nativeStart = BarycentricSquare.normalizer first.nativeFinish)
    (finishWeight : BarycentricSquare.normalizer last.nativeFinish = BarycentricSquare.normalizer first.nativeStart)
    (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    firstJet.curve.denominatorAt (1 - time) ≠ 0 ∧ lastJet.curve.denominatorAt time ≠ 0 ∧
      lastJet.curve.point time = firstJet.curve.point (1 - time) := by
  have reflectedLow := Arithmetic.sub_nonneg_direct high
  have reflectedHigh : 1 - time ≤ 1 := (Arithmetic.sub_le_sub_left_direct low 1).trans_eq (by ring1)
  refine ⟨?_, ?_, ?_⟩
  · rw [firstJet.curve_eq]
    exact first.curve_defined surface _ reflectedLow reflectedHigh
  · rw [lastJet.curve_eq]
    exact last.curve_defined other _ low high
  · have same : Chain.point (lastJet.curve.point time) = Chain.point (firstJet.curve.point (1 - time)) := by
      rw [lastJet.point time low high, firstJet.point _ reflectedLow reflectedHigh,
        last.physicalPoint_eq other time low high, first.physicalPoint_eq surface _ reflectedLow reflectedHigh]
      exact SquareSide.point_reverse_of_endpoints surface other start finish startWeight finishWeight time low high
    exact Canonical.ext (congrArg Point.x same) (congrArg Point.y same)

/-- Original matched exterior slots contribute their exact signed endpoint correction.

The two polygon preparations retain their separate vertices, half-side
jets and connection caches. The actual endpoints identify the reversed
physical segment in the common metric. The common native grid then
telescopes the original tagged readings, using both original half-sides.
-/
public theorem smoothAt_add_reverse_eq
    (first : SquareBoundaryJets surface) (last : SquareBoundaryJets other)
    (firstConnection : Connection.Expressions metric firstPartials)
    (lastConnection : Connection.Expressions metric lastPartials)
    (grid clock : Quadrature)
    (before : Fin triangles.mesh.triangulation.boundary.length)
    (after : Fin otherTriangles.mesh.triangulation.boundary.length)
    (start : Chain.point (otherTriangles.mesh.coordinate (other.exteriorCorner after).vertex) =
      Chain.point (triangles.mesh.coordinate (surface.exteriorCorner before).next.vertex))
    (finish : Chain.point (otherTriangles.mesh.coordinate (other.exteriorCorner after).next.vertex) =
      Chain.point (triangles.mesh.coordinate (surface.exteriorCorner before).vertex)) :
    let initial := first.smoothCoefficient firstConnection grid before false
    let terminal := first.smoothCoefficient firstConnection grid before true
    first.smoothAt firstConnection grid clock before + last.smoothAt lastConnection grid clock after =
      (1 / 2 : Rational) ^ clock.depth * ((initial 0 + terminal 0) - (initial 1 + terminal 1)) := by
  let f₀ := first.first.get before
  let f₁ := first.last.get before
  let g₀ := last.first.get after
  let g₁ := last.last.get after
  obtain ⟨start₀, finish₀, startWeight₀, finishWeight₀⟩ :=
    SquareSide.firstHalf_reverse_of_endpoints surface other (surface.exteriorCorner before)
      (other.exteriorCorner after) start finish
  obtain ⟨start₁, finish₁, startWeight₁, finishWeight₁⟩ :=
    SquareSide.firstHalf_reverse_of_endpoints other surface (other.exteriorCorner after)
      (surface.exteriorCorner before) finish.symm start.symm
  have initial := taggedWeightedTurning_add_reverse_eq f₀.first g₁.first f₀.second g₁.second
    firstConnection lastConnection grid.density
    (halfReverse f₀ g₁ start₀ finish₀ startWeight₀ finishWeight₀) clock
  have terminal := taggedWeightedTurning_add_reverse_eq f₁.first g₀.first f₁.second g₀.second
    firstConnection lastConnection grid.density
    (halfReverse f₁ g₀ finish₁.symm start₁.symm finishWeight₁.symm startWeight₁.symm) clock
  let readFirst (half : Bool) :=
    Cell.taggedReading clock.cells (first.smoothCoefficient firstConnection grid before half)
  let readLast (half : Bool) := Cell.taggedReading clock.cells (last.smoothCoefficient lastConnection grid after half)
  let coeffFirst := first.smoothCoefficient firstConnection grid before
  let rawFirst (half : Bool) :=
    match half with
    | false => weightedTurningCoefficient f₀.first f₀.second firstConnection grid.density
    | true => weightedTurningCoefficient f₁.first f₁.second firstConnection grid.density
  let rawLast (half : Bool) :=
    match half with
    | false => weightedTurningCoefficient g₀.first g₀.second lastConnection grid.density
    | true => weightedTurningCoefficient g₁.first g₁.second lastConnection grid.density
  have first_eq (half : Bool) (time : Rational) : coeffFirst half time = rawFirst half time :=
    first.smoothCoefficient_eq firstConnection grid before half time
  have last_eq (half : Bool) (time : Rational) :
      last.smoothCoefficient lastConnection grid after half time = rawLast half time :=
    last.smoothCoefficient_eq lastConnection grid after half time
  have readFirst_eq (half : Bool) : readFirst half = Cell.taggedReading clock.cells (rawFirst half) :=
    Cell.taggedReading_congr _ (fun cell _ => first_eq half cell.start)
  have readLast_eq (half : Bool) : readLast half = Cell.taggedReading clock.cells (rawLast half) :=
    Cell.taggedReading_congr _ (fun cell _ => last_eq half cell.start)
  let width := (1 / 2 : Rational) ^ clock.depth
  have left : readFirst false + readLast true = width * (coeffFirst false 0 - coeffFirst false 1) := by
    rw [readFirst_eq, readLast_eq, first_eq, first_eq]
    exact initial
  have right : readFirst true + readLast false = width * (coeffFirst true 0 - coeffFirst true 1) := by
    rw [readFirst_eq, readLast_eq, first_eq, first_eq]
    exact terminal
  change (readFirst false + readFirst true) + (readLast false + readLast true) =
    width * ((coeffFirst false 0 + coeffFirst true 0) - (coeffFirst false 1 + coeffFirst true 1))
  calc
    _ = (readFirst false + readLast true) + (readFirst true + readLast false) := by ring1
    _ = _ := by rw [left, right]; ring1

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareBoundaryJets
