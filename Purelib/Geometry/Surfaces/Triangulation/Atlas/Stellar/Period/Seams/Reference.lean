module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams.ClockOrder
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Integration.Partition.Interval.Reading.Clock
import Purelib.Tactic.Ring

/-! # Signed comparison of the original affine side reference quadratures -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Gaussian.Cast.Path (ofCoordinate)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature span)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}
  {edge : Fin mesh.owner.internalEdges.length} {reverse : Bool}
  {forward : mesh.SeamChange edge reverse} {backward : mesh.SeamChange edge (!reverse)}

/-- Compare the two independent affine reference readings at their common native depth.

The original oriented mate clock supplies the exact mapped endpoints
and its first-order remainder. Both original directed coefficients keep
their own left tags. The quadratic end correction and the two independent
tag errors are paid by the native dyadic width.
-/
public theorem seamReference_error (firstRates : mesh.SeamClockRates edge reverse forward)
    (lastRates : mesh.SeamClockRates edge (!reverse) backward)
    (native : Quadrature) (source target : Rational → Rational)
    (coefficientError magnitude targetSlope : Rational) (targetSlopeNonnegative : 0 ≤ targetSlope)
    (coefficient : ∀ time, span.Contains time →
      let corner := mesh.surface.incidence.corner (.interior edge reverse)
      let speed := ((mesh.seamClockProgram edge reverse forward).derivativeEval (ofCoordinate time)).re
      Fraction.abs (source time - speed * target (mesh.clock corner time)) ≤ coefficientError)
    (targetMagnitude : ∀ time, span.Contains time → Fraction.abs (target time) ≤ magnitude)
    (targetVariation : ∀ first last, span.Contains first → span.Contains last →
      Fraction.abs (target first - target last) ≤ targetSlope * Fraction.abs (first - last)) :
    Fraction.abs (Cell.taggedReading native.cells source + Cell.taggedReading native.cells target) ≤
      coefficientError + (1 / 2 : Rational) ^ native.depth *
        (firstRates.2.remainder * magnitude + targetSlope * (2 * firstRates.2.slope + 1)) := by
  let corner := mesh.surface.incidence.corner (.interior edge reverse)
  let other := mesh.surface.incidence.corner (.interior edge (!reverse))
  let paired := mesh.clock corner
  let program := mesh.seamClockProgram edge reverse forward
  let speed (time : Rational) := (program.derivativeEval (ofCoordinate time)).re
  have mates : mesh.surface.incidence.mate corner = some other :=
    mesh.surface.incidence.mate_internal_corner edge reverse
  have limits := mesh.clock_endpoints corner other mates
  have inside (time : Rational) (bound : span.Contains time) : span.Contains (paired time) :=
    mesh.clock_bounds corner other mates time bound.1 bound.2
  have remainder (cell : Cell) (member : cell ∈ Cell.dyadic span native.depth) :
      Fraction.abs (paired cell.finish - paired cell.start - speed cell.start * cell.signedLength) ≤
        firstRates.2.remainder * cell.signedLength ^ 2 := by
    have contained := Cell.dyadic_contained span native.depth member
    have estimate := firstRates.2.firstOrder cell.finish cell.start contained.2 contained.1
    rw [(mesh.seamClockProgram_original edge reverse forward _ contained.2.1 contained.2.2).2,
      (mesh.seamClockProgram_original edge reverse forward _ contained.1.1 contained.1.2).2] at estimate
    exact estimate
  have paid := Cell.taggedReading_opposite_clock_error span span native.depth native.depth paired speed source target
    limits.1 limits.2 inside
    (fun _ _ first last ordered => mesh.seamClock_nonincreasing firstRates lastRates first.1 last.2 ordered)
    coefficientError firstRates.2.remainder magnitude firstRates.2.slope targetSlope
    firstRates.2.remainderNonnegative targetSlopeNonnegative coefficient remainder
    (fun time admitted => targetMagnitude (paired time) (inside time admitted))
    (mesh.seamClock_difference_le edge reverse forward firstRates.2)
    targetVariation
  have unitWidth : span.width = 1 := by decide +kernel
  dsimp only at paid
  rw [unitWidth] at paid
  rw [native.cells_eq]
  exact paid.trans_eq (by ring1)

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
