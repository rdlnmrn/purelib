module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Mixed
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Radius
import Purelib.Tactic.Ring

/-!
# Singleton original-path winding

A retained positive pair clearance selects an actual nonzero coordinate at a
parameter of the original comparison. The singleton half-plane and its raw
index are then derived directly at that same original parameter.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Stationary

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Sign.Pair
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic (Certificate)

/-- The closed singleton interval at the original parameter. -/
@[expose] def interval (time : Rational) : Interval.Bounds := ⟨time, time, le_rfl⟩

/-- A nonzero original coordinate supplies its strict singleton sign certificate. -/
@[expose] def sign {p : Dense.Rational.Basic.CoordinatePolynomial} (time : Rational)
    (nonzero : p.eval time ≠ 0) : Certificate p (interval time) where
  sample := time
  sampleInside := ⟨le_rfl, le_rfl⟩
  margin := by
    have radius : Interval.Radius.sampleRadiusSq (interval time) time = 0 := by
      change Interval.Radius.sampleRadiusSq (interval time) (interval time).lower = 0
      rw [Interval.Radius.sampleRadiusSq_lower_eq_widthSq]
      change (time - time) ^ 2 = 0
      ring1
    rw [radius]
    have productZero : Dense.Rational.Bounds.Lipschitz.denseEvalSqLipschitzBound p (interval time) * 0 = 0 := by
      ring1
    rw [productZero]
    exact Arithmetic.exact_rational_sq_pos nonzero

/-- Select a nonzero coordinate by deciding the actual real-coordinate equality.

The retained clearance proves the imaginary coordinate is nonzero when the
real coordinate vanishes. The branch decision uses the original evaluation.
-/
@[expose] def halfPlane {edge : PolynomialEdge} {parameter : Rational}
    (whole : Comparison edge parameter)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart whole.interval)
    (time : Rational) (inside : whole.interval.Contains time) : HalfPlane edge (interval time) := by
  if realNonzero : edge.realPart.eval time ≠ 0 then
    exact .real (sign time realNonzero)
  else
    have imaginaryNonzero : edge.imagPart.eval time ≠ 0 := by
      cases clearance.eval_ne_zero inside with
      | inl real => exact False.elim (realNonzero real)
      | inr imaginary => exact imaginary
    exact .imaginary (sign time imaginaryNonzero)

/-- Every strict singleton half-plane has zero actual signed crossings. -/
theorem halfPlane_crossings {edge : PolynomialEdge} (time : Rational)
    (cell : HalfPlane edge (interval time)) : cell.crossings = 0 := by
  cases cell with
  | imaginary _ => rfl
  | imaginaryBound _ => rfl
  | real _ => exact Cut.crossing_self _ _ _
  | realBound _ => exact Cut.crossing_self _ _ _

/-- Build a geometric resolution of the actual singleton using the original pair clearance.

The selected whole-cell half-plane has no crossing, and the raw Cauchy index
subtracts the same endpoint variation from itself. No positive width is used.
-/
@[expose] def resolution {edge : PolynomialEdge} {parameter : Rational}
    (whole : Comparison edge parameter)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart whole.interval)
    (time : Rational) (inside : whole.interval.Contains time) :
    Resolution (edge.restrict time time) (interval time) := by
  let cell := (halfPlane whole clearance time inside).withEndpoints time time
  apply Resolution.geometric cell
  change Basic.Sturm.cauchyIndex2 edge.realPart edge.imagPart time time =
    quarterPhase edge time - quarterPhase edge time + 4 * cell.crossings
  rw [show cell.crossings = 0 from by
    exact halfPlane_crossings time cell]
  unfold Basic.Sturm.cauchyIndex2
  ring1

/-- The singleton comparison adopts the same geometric resolution and original parameter.

Both endpoint fields reuse one normalization sample from the supplied whole
comparison's cover at the actual original parameter.
-/
@[expose] def comparison {edge : PolynomialEdge} {parameter : Rational}
    (positive : 0 < parameter) (whole : Comparison edge parameter)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart whole.interval)
    (time : Rational) (inside : whole.interval.Contains time) :
    Comparison (edge.restrict time time) parameter :=
  let sample := (Sample.ofCover whole.traversal.cover parameter time inside).withEndpoints time time
  Comparison.ofResolutionAndSamples positive rfl rfl (resolution whole clearance time inside) sample sample

/-- The original singleton restriction is a forward mixed entry. -/
@[expose] def entry {edge : PolynomialEdge} {parameter : Rational}
    (positive : 0 < parameter) (whole : Comparison edge parameter)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart whole.interval)
    (time : Rational) (inside : whole.interval.Contains time) :
    Branch.Mixed.Entry (edge.restrict time time) parameter :=
  .forward (comparison positive whole clearance time inside)

/-- The actual singleton geometric traversal has zero crossings. -/
theorem crossings {edge : PolynomialEdge} {parameter : Rational}
    (positive : 0 < parameter) (whole : Comparison edge parameter)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart whole.interval)
    (time : Rational) (inside : whole.interval.Contains time) :
    (entry positive whole clearance time inside).crossings = 0 := by
  exact halfPlane_crossings time _

/-- The initial direction is the original whole-cover sample at the supplied parameter. -/
theorem initial_direction {edge : PolynomialEdge} {parameter : Rational}
    (positive : 0 < parameter) (whole : Comparison edge parameter)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart whole.interval)
    (time : Rational) (inside : whole.interval.Contains time) :
    (entry positive whole clearance time inside).initial =
      (Sample.ofCover whole.traversal.cover parameter time inside).direction := by
  rfl

/-- The actual doubled Cauchy index of the original singleton restriction is zero. -/
theorem raw {edge : PolynomialEdge} {parameter : Rational}
    (positive : 0 < parameter) (whole : Comparison edge parameter)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart whole.interval)
    (time : Rational) (inside : whole.interval.Contains time) :
    (edge.restrict time time).doubledWinding = 0 := by
  have result := (comparison positive whole clearance time inside).raw_eq
  change (edge.restrict time time).doubledWinding =
    quarterPhase edge time - quarterPhase edge time +
      4 * (entry positive whole clearance time inside).crossings at result
  rw [crossings positive whole clearance time inside] at result
  exact result.trans (by ring1)

/-- Both singleton endpoints retain the same normalized sample from the original whole cover. -/
theorem directions {edge : PolynomialEdge} {parameter : Rational}
    (positive : 0 < parameter) (whole : Comparison edge parameter)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart whole.interval)
    (time : Rational) (inside : whole.interval.Contains time) :
    (entry positive whole clearance time inside).initial =
      (entry positive whole clearance time inside).terminal := by
  rfl

/-- The singleton displacement is the zero lift, using its actual crossing and endpoint sample. -/
theorem turn {edge : PolynomialEdge} {parameter : Rational}
    (positive : 0 < parameter) (whole : Comparison edge parameter)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart whole.interval)
    (time : Rational) (inside : whole.interval.Contains time) :
    (entry positive whole clearance time inside).turn = Lifted.zero positive := by
  change Lifted.compose (Lifted.compose
    (Lifted.positiveTurn positive (entry positive whole clearance time inside).initial).inverse
    (Lifted.positiveTurn positive (entry positive whole clearance time inside).terminal))
    (Lifted.integerTurns positive (entry positive whole clearance time inside).crossings) = _
  rw [← directions positive whole clearance time inside, crossings positive whole clearance time inside,
    Lifted.inverse_compose, Lifted.zero_compose]
  rfl

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Stationary
