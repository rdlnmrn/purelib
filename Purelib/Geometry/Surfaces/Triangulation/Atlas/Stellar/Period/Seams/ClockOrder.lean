module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams
import Purelib.Data.Rat.Interval.Unit.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Quantitative reversal of the original paired chart clock -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Cast.Path (ofCoordinate)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}
  {edge : Fin mesh.owner.internalEdges.length} {reverse : Bool}
  {forward : mesh.SeamChange edge reverse} {backward : mesh.SeamChange edge (!reverse)}

private theorem enlargedSq_bound {f : Rational → Rational} {slope first last : Rational}
    (bound : Fraction.abs (f first - f last) ≤ slope * Fraction.abs (first - last)) :
    (f first - f last) ^ 2 ≤ (1 + slope) ^ 2 * (first - last) ^ 2 := by
  have grows : slope ≤ 1 + slope := by
    simpa only [Fraction.Field.zero_add] using
      Arithmetic.add_le_add_right_direct (by decide +kernel : (0 : Rational) ≤ 1) slope
  have paid := bound.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct grows
    (Arithmetic.abs_nonneg_direct (first - last)))
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct (f first - f last)) paid 2
  rw [Bounds.Abs.abs_sq_direct,
    show ((1 + slope) * Fraction.abs (first - last)) ^ 2 =
      (1 + slope) ^ 2 * Fraction.abs (first - last) ^ 2 by ring1,
    Bounds.Abs.abs_sq_direct] at squared
  exact squared

/-- The same original opposite-edge clock is nonincreasing.

The paired transition programs give secant bounds in both directions.
The original physical chart inverses give the left-inverse equation.
Neither the clock order nor a denominator floor is a separate input.
-/
public theorem seamClock_nonincreasing (firstRates : mesh.SeamClockRates edge reverse forward)
    (lastRates : mesh.SeamClockRates edge (!reverse) backward)
    {first last : Rational} (lower : 0 ≤ first) (upper : last ≤ 1) (order : first ≤ last) :
    let corner := mesh.surface.incidence.corner (.interior edge reverse)
    mesh.clock corner last ≤ mesh.clock corner first := by
  let source := mesh.surface.incidence.corner (.interior edge reverse)
  let target := mesh.surface.incidence.corner (.interior edge (!reverse))
  have mate : mesh.surface.incidence.mate source = some target :=
    mesh.surface.incidence.mate_internal_corner edge reverse
  have positive {slope : Rational} (nonnegative : 0 ≤ slope) : 0 < (1 + slope) ^ 2 :=
    Arithmetic.pow_pos_direct ((by decide +kernel : (0 : Rational) < 1).trans_le (by
      simpa only [_root_.add_zero] using
        Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) nonnegative)) 2
  exact Interval.Unit.antitone_of_lipschitz_leftInverse (f := mesh.clock source) (g := mesh.clock target)
    (mesh.clock_endpoints source target mate).1 (mesh.clock_bounds source target mate)
    (mesh.seamClock_inverse edge reverse) (positive firstRates.2.slopeNonnegative)
    (positive lastRates.2.slopeNonnegative)
    (fun i j iLower iUpper jLower jUpper => enlargedSq_bound
      (mesh.seamClock_difference_le edge reverse forward firstRates.2 i j ⟨iLower, iUpper⟩ ⟨jLower, jUpper⟩))
    (fun i j iLower iUpper jLower jUpper => enlargedSq_bound
      (mesh.seamClock_difference_le edge (!reverse) backward lastRates.2 i j ⟨iLower, iUpper⟩ ⟨jLower, jUpper⟩))
    lower upper order

/-- The actual oriented rational seam clock has nonzero speed at every original unit time.

The prepared reverse map bounds the inverse difference at the original
paired points. The first-order estimate uses the actual forward program.
-/
public theorem seamClock_derivative_ne_zero (firstRates : mesh.SeamClockRates edge reverse forward)
    (lastRates : mesh.SeamClockRates edge (!reverse) backward)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    ((mesh.seamClockProgram edge reverse forward).derivativeEval (ofCoordinate time)).re ≠ 0 := by
  let source := mesh.surface.incidence.corner (.interior edge reverse)
  let target := mesh.surface.incidence.corner (.interior edge (!reverse))
  have mate : mesh.surface.incidence.mate source = some target :=
    mesh.surface.incidence.mate_internal_corner edge reverse
  apply firstRates.2.derivative_ne_zero (by decide +kernel) lastRates.2.slope lastRates.2.slopeNonnegative _ time inside
  intro first last firstInside lastInside
  have firstImage := mesh.clock_bounds source target mate first firstInside.1 firstInside.2
  have lastImage := mesh.clock_bounds source target mate last lastInside.1 lastInside.2
  have estimate := mesh.seamClock_difference_le edge (!reverse) backward lastRates.2
    (mesh.clock source first) (mesh.clock source last) firstImage lastImage
  change Fraction.abs (mesh.clock target (mesh.clock source first) -
    mesh.clock target (mesh.clock source last)) ≤ _ at estimate
  rw [mesh.seamClock_inverse edge reverse first firstInside.1 firstInside.2,
    mesh.seamClock_inverse edge reverse last lastInside.1 lastInside.2] at estimate
  rw [(mesh.seamClockProgram_original edge reverse forward first firstInside.1 firstInside.2).2,
    (mesh.seamClockProgram_original edge reverse forward last lastInside.1 lastInside.2).2]
  exact estimate

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
