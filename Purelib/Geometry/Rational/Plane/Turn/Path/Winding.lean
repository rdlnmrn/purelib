module

public import Purelib.Geometry.Rational.Plane.Turn.Path
public import Purelib.Geometry.Rational.Plane.Turn.Path.HalfPlane
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Resolution
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Resolution.Signs
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Data.Rat.Sign.Typed
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.Sign.Pair.Cut
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Signs.Neutral
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Independent path turning and raw Cauchy winding

The retained resolution supplies strict whole-cell geometric witnesses and
proofs of their original raw-index readings. Event cells retain their actual
signed-chain certificates. The geometric cover computes positive-real-cut
crossings without reading any index.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Events.Resolution.Basic (CauchyEventResolution)
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair

/-- The original polynomial value's quarter phase at the included positive-real cut. -/
@[expose] def quarterPhase (edge : PolynomialEdge) (time : Rational) : Int :=
  Cut.quarterPhase (Sign.ofCoordinate (edge.realPart.eval time))
    (Sign.ofCoordinate (edge.imagPart.eval time))

/-- Read the actual whole-cell half-plane from the retained Cauchy scanner branch. -/
@[expose] def halfPlane {edge : PolynomialEdge} {interval : Interval.Bounds}
    (resolution : CauchyEventResolution edge.realPart edge.imagPart interval) : HalfPlane edge interval :=
  match resolution with
  | .neutral denominator _ => .imaginary denominator
  | .numerator certificate _ => .real certificate

/-- The formal event reads exactly the same geometric cut crossing as its retained whole-cell half-plane. -/
theorem crossing_eq {edge : PolynomialEdge} {interval : Interval.Bounds}
    (resolution : CauchyEventResolution edge.realPart edge.imagPart interval) :
    Cut.crossing resolution.signs.numerator resolution.signs.denominator
        (Sign.ofCoordinate (edge.imagPart.eval interval.lower))
        (Sign.ofCoordinate (edge.imagPart.eval interval.upper)) = (halfPlane resolution).crossings := by
  cases resolution with
  | neutral denominator chain =>
      exact Cut.crossing_of_imaginary_ne_zero _ _ _ _
        (Sign.ofCoordinate_ne_zero_iff.mpr (denominator.eval_ne_zero
          ⟨Purelib.Data.Rat.Fraction.Order.Basic.le_refl _, interval.valid⟩))
  | numerator certificate tail => rfl

/-- One original whole-cell raw index equals its positive-cut endpoint correction and four geometric crossings. -/
theorem cell_raw_eq {edge : PolynomialEdge} {interval : Interval.Bounds}
    (resolution : CauchyEventResolution edge.realPart edge.imagPart interval) :
    Basic.Sturm.cauchyIndex2 edge.realPart edge.imagPart interval.lower interval.upper =
      quarterPhase edge interval.upper - quarterPhase edge interval.lower +
        4 * (halfPlane resolution).crossings := by
  let signs := resolution.signs
  have finite := Cut.eventIndex2_eq signs.numerator signs.denominator
    (Sign.ofCoordinate (edge.realPart.eval interval.lower))
    (Sign.ofCoordinate (edge.imagPart.eval interval.lower))
    (Sign.ofCoordinate (edge.realPart.eval interval.upper))
    (Sign.ofCoordinate (edge.imagPart.eval interval.upper))
    signs.nonzero signs.numeratorLowerStable signs.denominatorLowerStable
    signs.numeratorUpperStable signs.denominatorUpperStable
  rewrite [crossing_eq resolution] at finite
  exact signs.index.trans finite

set_option genInjectivity false in
/-- A finite resolution of the original path, retaining each certified cell and interior cut.

Event cells retain their original scanner certificates. Geometric cells retain
their original half-plane and a proof of its raw-index formula. The cover is
read from those same strict whole-cell certificates.
-/
inductive Resolution (edge : PolynomialEdge) : Interval.Bounds → Type where
  /-- The original scanner has resolved this entire cell. -/
  | cell {interval : Interval.Bounds}
      (certificate : CauchyEventResolution edge.realPart edge.imagPart interval) : Resolution edge interval
  /-- A geometric cell retains its strict half-plane and its proved original raw-index formula. -/
  | geometric {interval : Interval.Bounds} (cell : HalfPlane edge interval)
      (raw : Basic.Sturm.cauchyIndex2 edge.realPart edge.imagPart interval.lower interval.upper =
        quarterPhase edge interval.upper - quarterPhase edge interval.lower + 4 * cell.crossings) :
      Resolution edge interval
  /-- Two consecutive original cells retain their shared actual parameter. -/
  | split {interval : Interval.Bounds} (cut : Rational)
      (afterStart : interval.lower < cut) (beforeStop : cut < interval.upper)
      (left : Resolution edge ⟨interval.lower, cut, afterStart.le⟩)
      (right : Resolution edge ⟨cut, interval.upper, beforeStop.le⟩) : Resolution edge interval

constructive_injectivity Resolution

namespace Resolution

/-- Read the original strict half-plane cover without recomputing a cell certificate. -/
@[expose] def cover {edge : PolynomialEdge} {interval : Interval.Bounds}
    (resolution : Resolution edge interval) : Cover edge interval :=
  match resolution with
  | .cell certificate => .cell (halfPlane certificate)
  | .geometric geometry _ => .cell geometry
  | .split cut afterStart beforeStop left right =>
      .split cut afterStart beforeStop left.cover right.cover

/-- Adopt the same certified cells and rational cuts under an endpoint view of the original edge. -/
@[expose] def withEndpoints {edge : PolynomialEdge} {interval : Interval.Bounds}
    (resolution : Resolution edge interval) (start stop : Rational) :
    Resolution (edge.restrict start stop) interval :=
  match resolution with
  | .cell certificate => .cell certificate
  | .geometric geometry raw => .geometric (geometry.withEndpoints start stop) (by
      rewrite [HalfPlane.withEndpoints_crossings]
      exact raw)
  | .split cut afterStart beforeStop left right =>
      .split cut afterStart beforeStop (left.withEndpoints start stop) (right.withEndpoints start stop)

/-- Endpoint viewing adopts an actual original whole-cell certificate without recomputing the scanner. -/
theorem withEndpoints_cell {edge : PolynomialEdge} {interval : Interval.Bounds}
    (certificate : CauchyEventResolution edge.realPart edge.imagPart interval) (start stop : Rational) :
    (Resolution.cell certificate).withEndpoints start stop =
      @Resolution.cell (edge.restrict start stop) interval certificate := rfl

/-- Every endpoint view retains the exact original geometric signed crossing sum. -/
theorem withEndpoints_crossings {edge : PolynomialEdge} {interval : Interval.Bounds}
    (resolution : Resolution edge interval) (start stop : Rational) :
    (resolution.withEndpoints start stop).cover.crossings = resolution.cover.crossings := by
  induction resolution with
  | cell certificate => cases certificate <;> rfl
  | geometric cell raw => exact cell.withEndpoints_crossings start stop
  | split cut afterStart beforeStop left right leftIH rightIH =>
      exact congrArg₂ (fun first second : Int => first + second) leftIH rightIH

/-- Raw winding along the original polynomial interval agrees with the independently computed whole-path crossings.

The positive-real-cut quarter phases remain at the actual open endpoints.
Each retained interior parameter cancels exactly once, while every whole-cell
crossing is preserved with the original raw normalization factor four.
-/
theorem raw_eq {edge : PolynomialEdge} {interval : Interval.Bounds}
    (resolution : Resolution edge interval) :
    Basic.Sturm.cauchyIndex2 edge.realPart edge.imagPart interval.lower interval.upper =
      quarterPhase edge interval.upper - quarterPhase edge interval.lower +
        4 * resolution.cover.crossings := by
  induction resolution with
  | cell certificate => exact cell_raw_eq certificate
  | geometric cell raw => exact raw
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      dsimp only [cover, Cover.crossings]
      calc
        _ = Basic.Sturm.cauchyIndex2 edge.realPart edge.imagPart interval.lower cut +
            Basic.Sturm.cauchyIndex2 edge.realPart edge.imagPart cut interval.upper :=
          Basic.cauchyIndex2_add _ _ _ _ _
        _ = (quarterPhase edge cut - quarterPhase edge interval.lower + 4 * left.cover.crossings) +
            (quarterPhase edge interval.upper - quarterPhase edge cut + 4 * right.cover.crossings) :=
          congrArg₂ (fun first second : Int => first + second) leftIH rightIH
        _ = _ := by ring1

end Resolution

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Sample

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data (Sign)

/-- The original retained normalization cache reads the included-positive-cut phase of its original value. -/
theorem quarterPhase_readback {edge : PolynomialEdge} {parameter time : Rational}
    (sample : Sample edge parameter time) :
    Winding.quarterPhase edge time = Purelib.Data.Sign.Pair.Cut.quarterPhase
      (Sign.ofCoordinate sample.direction.value.re) (Sign.ofCoordinate sample.direction.value.im) := by
  dsimp only [Winding.quarterPhase]
  exact congrArg₂ Purelib.Data.Sign.Pair.Cut.quarterPhase sample.real_sign sample.imaginary_sign

/-- Original retained samples with the same cached direction have the same included-positive-cut quarter phase.

Each sample's original positive normalization preserves both actual
coordinate signs, including axis endpoints. The equality consumes those
original caches and never re-normalizes or replaces either original value.
-/
theorem quarterPhase_eq_of_direction_eq {firstEdge secondEdge : PolynomialEdge}
    {parameter firstTime secondTime : Rational} (first : Sample firstEdge parameter firstTime)
    (second : Sample secondEdge parameter secondTime) (same : first.direction = second.direction) :
    Winding.quarterPhase firstEdge firstTime = Winding.quarterPhase secondEdge secondTime := by
  dsimp only [Winding.quarterPhase]
  apply congrArg₂ Purelib.Data.Sign.Pair.Cut.quarterPhase
  · exact first.real_sign.trans
      ((congrArg (fun direction => Sign.ofCoordinate direction.value.re) same).trans second.real_sign.symm)
  · exact first.imaginary_sign.trans
      ((congrArg (fun direction => Sign.ofCoordinate direction.value.im) same).trans second.imaginary_sign.symm)

end Purelib.Geometry.Rational.Plane.Turn.Path.Sample
