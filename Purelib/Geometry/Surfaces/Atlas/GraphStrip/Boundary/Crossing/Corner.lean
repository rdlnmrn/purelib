module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The original oriented signed corner between two crossing graph arcs -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

/-- Read the actual horizontal derivative of the original rational graph. -/
@[expose] public def slope (graph : RationalFunction 2) (x : Rational) : Rational :=
  (graph.derivative 0).eval (environment ⟨x, 0⟩)

/-- The directed top-boundary ray of the original graph points in decreasing horizontal direction. -/
@[expose] public def topRay (graph : RationalFunction 2) (x : Rational) : Canonical :=
  ⟨-1, -slope graph x⟩

/-- The positive boundary traversal arrives on the second graph and leaves on the first graph.

Each ray comes from its own original rational quotient derivative. The
whole affine ray connector has horizontal coordinate minus one.
-/
@[expose] public def cornerCurve (first second : RationalFunction 2) (x : Rational) : RationalCurve :=
  Line.segment (topRay second x) (topRay first x)

/-- Retain the actual rational ray curve and its original tangent differential. -/
public def corner (first second : RationalFunction 2) (x : Rational) : Prepared (cornerCurve first second x) 0 1 :=
  Prepared.ofCurve (cornerCurve first second x) 0 1

/-- The endpoint rays preserve the original oriented incidences at every rational candidate. -/
public theorem cornerCurve_endpoints (first second : RationalFunction 2) (x : Rational) :
    (cornerCurve first second x).point 0 = topRay second x ∧
      (cornerCurve first second x).point 1 = topRay first x := by
  unfold cornerCurve
  rw [Line.segment_point, Line.segment_point]
  constructor <;> apply Purelib.Data.Gaussian.Basic.ext <;> ring1

/-- The original ray connector never vanishes because its horizontal coordinate remains minus one. -/
public theorem corner_horizontal (first second : RationalFunction 2) (x time : Rational) :
    ((corner first second x).position 1 time).re = -1 := by
  have read := Line.segment_point (topRay second x) (topRay first x) time
  exact (congrArg Canonical.re read).trans (by dsimp only [topRay]; ring1)

/-- The original oriented ray connector's signed Euclidean coefficient. -/
public def cornerCoefficient (first second : RationalFunction 2) (x : Rational) : Rational → Rational :=
  let prepared := corner first second x
  fun time => (prepared.turningCoefficient 1 time).re

/-- The original angular coefficient uses the actual retained ray and its original tangent. -/
public theorem cornerCoefficient_eta (first second : RationalFunction 2) (x time : Rational) :
    cornerCoefficient first second x time =
    Turn.Differential.eta ((corner first second x).position 1 time) ((corner first second x).tangent 1 time) := by
  unfold cornerCoefficient
  rw [(corner first second x).turningCoefficient_unit]

/-- The exact chart slope of the affine connector between the two original directed rays. -/
@[expose] public def blendSlope (first second : RationalFunction 2) (x time : Rational) : Rational :=
  (1 - time) * slope second x + time * slope first x

/-- The exterior turn reads the original directed slope difference over the true squared ray norm. -/
public theorem cornerCoefficient_eq (first second : RationalFunction 2) (x time : Rational) :
    cornerCoefficient first second x time =
      (slope first x - slope second x) / (1 + blendSlope first second x time ^ 2) := by
  let saved := corner first second x
  have p := Line.segment_point (topRay second x) (topRay first x) time
  have v := Line.segment_tangent (topRay second x) (topRay first x) saved.differential time
  have point : saved.position 1 time = (⟨-1, -blendSlope first second x time⟩ : Pair Rational 1) := by
    apply Pair.ext
    · exact (congrArg Canonical.re p).trans (by dsimp only [topRay]; ring1)
    · exact (congrArg Canonical.im p).trans (by dsimp only [topRay, blendSlope]; ring1)
  have tangent : saved.tangent 1 time = (⟨0, -(slope first x - slope second x)⟩ : Pair Rational 1) := by
    apply Pair.ext
    · exact (congrArg Canonical.re v).trans ((Canonical.sub_re _ _).trans (by dsimp only [topRay]; ring1))
    · exact (congrArg Canonical.im v).trans ((Canonical.sub_im _ _).trans (by dsimp only [topRay]; ring1))
  unfold cornerCoefficient
  change (saved.turningCoefficient 1 time).re = _
  rw [saved.turningCoefficient_unit]
  change Turn.Differential.eta (saved.position 1 time) (saved.tangent 1 time) = _
  rw [point, tangent]
  dsimp only [Turn.Differential.eta, Pair.norm]
  exact congrArg₂ (fun numerator denominator : Rational => numerator / denominator) (by ring1) (by ring1)

/-- The original corner stays strictly negative whenever the actual two directed slopes have positive gap. -/
public theorem cornerCoefficient_negative {first second : RationalFunction 2} {x : Rational}
    (transverse : slope first x < slope second x) (time : Rational) :
    cornerCoefficient first second x time < 0 := by
  rw [cornerCoefficient_eq]
  have denominator : 0 < (1 : Rational) + blendSlope first second x time ^ 2 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct _)
  rw [Fraction.Field.div_eq_mul_inv_direct]
  exact Arithmetic.mul_neg_of_neg_of_pos_direct (Arithmetic.sub_neg_direct transverse)
    (Field.inv_pos_direct denominator)

set_option genInjectivity false in
/-- The original corner at each retained stage has a strictly isolated transverse incidence.

Every possible candidate lies in the original sign bracket. The actual
reversed top-boundary tangent of the second graph enters, and the tangent
of the first graph exits.
-/
public structure Transverse {extent : Bounds} {first second : RationalFunction 2}
    (crossing : UpperCrossing extent first second) where
  /-- The actual gap of the original directed graph slopes on the initial bracket. -/
  gap : ∀ x, crossing.initial.interval.Contains x → slope first x < slope second x

namespace Transverse

/-- Refinement keeps the original signed corner negative at every possible candidate and clock tag. -/
public theorem negative {extent : Bounds} {first second : RationalFunction 2}
    {crossing : UpperCrossing extent first second} (regular : Transverse crossing)
    (depth : Nat) {x : Rational} (inside : (crossing.bracket depth).interval.Contains x) (time : Rational) :
    cornerCoefficient first second x time < 0 :=
  let bounds := crossing.bracket_from_initial depth
  cornerCoefficient_negative (regular.gap x ⟨bounds.1.trans inside.1, inside.2.trans bounds.2⟩) time

end Transverse

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
