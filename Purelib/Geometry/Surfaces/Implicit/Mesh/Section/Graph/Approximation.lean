module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Variation
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Rational.Geometric.Scale
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Dyadic.Power
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
import Purelib.Tactic.Ring

/-! # Productive original points over exact implicit graph parameters -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow quarterRadius_scale_mono)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Approximation.Rational.Geometric.Scale (abs_le_halfPower)
open Purelib.Data.Gaussian.Norm.Coordinates (re_sub_sq_le_basic_normSq)
open Purelib.Data.Gaussian.RationalEmbedding (normSq_realPoint realPoint realPoint_re realPoint_sub)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Field (mul_pow_direct)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Interval.Bisection (Bracket)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box outer other : Box} {equation : Sparse Rational 3} {normal : Fin 3}

/-- Read one coordinate of the original graph fiber through its existing clock approximation. -/
private def coordinateApproximation (patch : Patch equation box normal) (tag : Point Rational)
    (inside : patch.Contains tag) (axis : Fin 3) : GeometricApproximation :=
  if axis = normal then (patch.bracket tag inside).clockApproximation
  else GeometricApproximation.exact (realPoint ((patch.fiber tag inside).base axis))

/-- A coordinate reading uses the same actual position on the original graph fiber. -/
private theorem coordinateApproximation_sample (patch : Patch equation box normal) (tag : Point Rational)
    (inside : patch.Contains tag) (depth : Nat) (axis : Fin 3) :
    ((patch.coordinateApproximation tag inside axis).sample depth).re =
      (patch.fiber tag inside).point (Bracket.latest ((patch.bracket tag inside).refine depth)).interval.lower
        axis := by
  by_cases selected : axis = normal
  · subst axis
    rw [coordinateApproximation, ite_eq_left rfl, Bracket.clockApproximation_sample, realPoint_re,
      (patch.fiber tag inside).point_direction]
  · rw [coordinateApproximation, ite_eq_right selected, GeometricApproximation.exact_sample, realPoint_re,
      (patch.fiber tag inside).point_transverse _ _ selected]

/-- The checked graph fiber gives a productive point of its own original polynomial.

The normal coordinate is the retained lower clock and the transverse
coordinates are exact. The original secant magnitude pays the residual
at the same finite stage, with the original bracket width controlling
the decreasing allowance.
-/
public def pointApproximation (patch : Patch equation box normal) (tag : Point Rational)
    (inside : patch.Contains tag) : PointApproximation box equation :=
  let magnitude := max (-(patch.tests.secants normal).range.lower) (patch.tests.secants normal).range.upper
  let span := (box.axis normal).width
  let sample (depth : Nat) :=
    (patch.fiber tag inside).point (Bracket.latest ((patch.bracket tag inside).refine depth)).interval.lower
  { coordinates := patch.coordinateApproximation tag inside
    inside := fun depth axis => by
      change (box.axis axis).Contains ((patch.coordinateApproximation tag inside axis).sample depth).re
      rw [patch.coordinateApproximation_sample tag inside depth axis]
      exact patch.sample_inside tag inside depth axis
    residual := fun depth => equation.eval (sample depth)
    residual_eq := fun depth => equation.eval_congr _ _ fun axis =>
      (patch.coordinateApproximation_sample tag inside depth axis).symm
    residualScale := (magnitude * span) ^ 2
    residualScale_nonneg := Arithmetic.sq_nonneg_direct _
    residual_bound := fun depth => by
      have paid := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
        (patch.sample_residual tag inside depth) 2
      change (ratAbs (equation.eval (sample depth))) ^ 2 ≤
        (magnitude * (Bracket.latest ((patch.bracket tag inside).refine depth)).interval.width) ^ 2 at paid
      rw [Bounds.Abs.abs_sq_direct, mul_pow_direct, patch.sample_width_sq tag inside depth] at paid
      refine paid.trans_eq ?_
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, mul_pow_direct, mul_assoc] }

/-- Every finite point reading preserves the original position and the original bracket depth. -/
public theorem pointApproximation_sample (patch : Patch equation box normal) (tag : Point Rational)
    (inside : patch.Contains tag) (depth : Nat) (axis : Fin 3) :
    (patch.pointApproximation tag inside).sample depth axis =
      (patch.fiber tag inside).point (Bracket.latest ((patch.bracket tag inside).refine depth)).interval.lower axis :=
  patch.coordinateApproximation_sample tag inside depth axis

/-- Every original sample of a graph point projects to its unchanged transverse parameter. -/
public theorem pointApproximation_project (patch : Patch equation box normal) (tag : Point Rational)
    (inside : patch.Contains tag) (depth : Nat) : patch.project ((patch.pointApproximation tag inside).sample depth) =
      tag := by
  let axes := graphAxes normal
  let fiber := patch.fiber tag inside
  let clock := (Bracket.latest ((patch.bracket tag inside).refine depth)).interval.lower
  change (⟨(patch.pointApproximation tag inside).sample depth axes.t,
    (patch.pointApproximation tag inside).sample depth axes.r⟩ : Point Rational) = tag
  rw [patch.pointApproximation_sample, patch.pointApproximation_sample,
    fiber.point_transverse clock axes.t (graphAxes_distinct normal).2.1,
    fiber.point_transverse clock axes.r (graphAxes_distinct normal).2.2]
  change (⟨if axes.t = axes.t then tag.x else tag.y,
    if axes.r = axes.t then tag.x else tag.y⟩ : Point Rational) = tag
  rw [ite_eq_left rfl, ite_eq_right (Ne.symm (graphAxes_distinct normal).1)]

/-- Read the two original real transverse coordinates at the same finite stage. -/
private abbrev parameter (horizontal vertical : GeometricApproximation) (stage : Nat) : Point Rational :=
  ⟨(horizontal.sample stage).re, (vertical.sample stage).re⟩

/-- The common squared scale bounds the movement of the real component of either original name. -/
private theorem coordinateGap (coordinate : GeometricApproximation) {scale : Rational}
    (bounds : coordinate.errorScale ≤ scale) {first last : Nat} (ordered : first ≤ last) :
    ratAbs ((coordinate.sample last).re - (coordinate.sample first).re) ≤
      (scale + 1) * (1 / 2 : Rational) ^ first := by
  have paid := (re_sub_sq_le_basic_normSq (coordinate.sample last) (coordinate.sample first)).trans
    ((coordinate.later_close ordered).trans (quarterRadius_scale_mono bounds first))
  exact abs_le_halfPower (coordinate.errorScale_nonneg.trans bounds) first paid

/-- The retained graph variation allowance contracts with an explicit rational spatial rate. -/
private theorem variationAllowance_le_halfPower (patch : Patch equation box normal) {rate : Rational}
    {first last : Nat} (ordered : first ≤ last) :
    patch.variationAllowance (rate * (1 / 2 : Rational) ^ first) first last ≤
      patch.variationAllowance rate 0 0 * (1 / 2 : Rational) ^ first := by
  let t := (1 / 2 : Rational) ^ first
  let width := (box.axis normal).width
  let magnitude := (patch.tests.secants normal).range.magnitude
  let secants := patch.secantMagnitudeSum
  let margin := patch.orientation.margin
  have earlier := Arithmetic.mul_le_mul_of_nonneg_right_direct (Dyadic.Power.halfPow_antitone ordered)
    (box.axis normal).width_nonneg
  rw [patch.variationAllowance_eq, patch.variationAllowance_eq, pow_zero, one_mul]
  refine (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Basic.le_refl (rate * t)) earlier)
    (Basic.le_refl _)).trans_eq ?_
  change rate * t + t * width + (magnitude * (t * width) + rate * t * secants) / margin =
    (rate + width + (magnitude * width + rate * secants) / margin) * t
  rw [Purelib.Algebra.Field.ExplicitField.div_eq_mul_inv, Purelib.Algebra.Field.ExplicitField.div_eq_mul_inv]
  ring1

/-- Lift two productive transverse coordinates to the actual original zero sheet.

The source parameter at each stage stays in the checked graph domain.
That stage's actual lower bracket gives all three output coordinates.
The normal secant and both finite clock widths pay a decreasing
Cartesian allowance, including when the coordinates are nonrational.
-/
public def pointApproximationFromCoordinates (patch : Patch equation box normal)
    (horizontal vertical : GeometricApproximation)
    (inside : ∀ stage, patch.Contains ⟨(horizontal.sample stage).re, (vertical.sample stage).re⟩) :
    PointApproximation box equation := by
  let scale := max horizontal.errorScale vertical.errorScale
  let rate := patch.variationAllowance (scale + 1) 0 0
  let magnitude := (patch.tests.secants normal).range.magnitude
  let width := (box.axis normal).width
  let sample (stage : Nat) := patch.liftAt (parameter horizontal vertical stage) (inside stage) stage
  let contained (stage : Nat) := patch.liftAt_inside (parameter horizontal vertical stage) (inside stage) stage
  let coordinates (axis : Fin 3) : GeometricApproximation := by
    let bound := (box.axis axis).squareBound
    have lower := (box.axis axis).sq_le_squareBound ⟨le_rfl, (box.axis axis).valid⟩
    have boundNonneg := (Arithmetic.sq_nonneg_direct _).trans lower
    refine ⟨fun stage => realPoint (sample stage axis), rate ^ 2, Arithmetic.sq_nonneg_direct _, ?_,
      bound, boundNonneg, ?_⟩
    · intro first last ordered
      have x := coordinateGap horizontal (scale := scale) (Basic.le_max_left _ _) ordered
      have y := coordinateGap vertical (scale := scale) (Basic.le_max_right _ _) ordered
      have paid := patch.liftAt_variation_le (parameter horizontal vertical first)
        (parameter horizontal vertical last) (inside first) (inside last) first last
        ((Arithmetic.abs_nonneg_direct _).trans x) x y axis
      have contracted := paid.trans (patch.variationAllowance_le_halfPower ordered)
      rw [realPoint_sub, normSq_realPoint, ← Bounds.Abs.abs_sq_direct, quarterRadius_eq_mul_pow,
        ← Dyadic.half_pow_sq first, ← mul_pow_direct]
      exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) contracted 2
    · intro stage
      rw [normSq_realPoint]
      exact (box.axis axis).sq_le_squareBound (contained stage axis)
  refine {
    coordinates := coordinates
    inside := fun stage axis => by
      change (box.axis axis).Contains (realPoint (sample stage axis)).re
      rw [realPoint_re]
      exact contained stage axis
    residual := fun stage => equation.eval (sample stage)
    residual_eq := fun stage => equation.eval_congr _ _ fun axis => (realPoint_re (sample stage axis)).symm
    residualScale := (magnitude * width) ^ 2
    residualScale_nonneg := Arithmetic.sq_nonneg_direct _
    residual_bound := fun stage => by
      have paid := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
        (patch.liftAt_residual (parameter horizontal vertical stage) (inside stage) stage) 2
      rw [Bounds.Abs.abs_sq_direct, mul_pow_direct, patch.selectedBracket_width_sq] at paid
      refine paid.trans_eq ?_
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, mul_pow_direct, mul_assoc]
      rfl }

/-- The productive lift uses the original graph bracket at the exact transverse sample and depth. -/
public theorem pointApproximationFromCoordinates_sample (patch : Patch equation box normal)
    (horizontal vertical : GeometricApproximation)
    (inside : ∀ stage, patch.Contains ⟨(horizontal.sample stage).re, (vertical.sample stage).re⟩)
    (stage : Nat) (axis : Fin 3) :
    (patch.pointApproximationFromCoordinates horizontal vertical inside).sample stage axis =
      patch.liftAt ⟨(horizontal.sample stage).re, (vertical.sample stage).re⟩ (inside stage) stage axis :=
  realPoint_re _

/-- The graph lift projects back to both supplied transverse coordinates at the same original stage. -/
public theorem pointApproximationFromCoordinates_project (patch : Patch equation box normal)
    (horizontal vertical : GeometricApproximation)
    (inside : ∀ stage, patch.Contains ⟨(horizontal.sample stage).re, (vertical.sample stage).re⟩) (stage : Nat) :
    patch.project ((patch.pointApproximationFromCoordinates horizontal vertical inside).sample stage) =
      ⟨(horizontal.sample stage).re, (vertical.sample stage).re⟩ := by
  let axes := graphAxes normal
  let tag := parameter horizontal vertical stage
  change (⟨(patch.pointApproximationFromCoordinates horizontal vertical inside).sample stage axes.t,
    (patch.pointApproximationFromCoordinates horizontal vertical inside).sample stage axes.r⟩ : Point Rational) = tag
  rw [patch.pointApproximationFromCoordinates_sample, patch.pointApproximationFromCoordinates_sample]
  exact patch.liftAt_project tag (inside stage) stage

/-- Read the same checked graph at a given productive sample's original transverse coordinates. -/
public def pointRead (patch : Patch equation box normal) (point : PointApproximation outer equation)
    (stage : Nat) (inside : box.Contains (point.sample stage)) (depth : Nat) : Fin 3 → Rational :=
  patch.liftAt (patch.project (point.sample stage)) (patch.project_inside inside) depth

/-- A finite name read is the original graph lift above its exact projected sample. -/
public theorem pointRead_eq (patch : Patch equation box normal) (point : PointApproximation outer equation)
    (stage : Nat) (inside : box.Contains (point.sample stage)) (depth : Nat) (axis : Fin 3) :
    patch.pointRead point stage inside depth axis =
      patch.liftAt (patch.project (point.sample stage)) (patch.project_inside inside) depth axis :=
  (rfl)

/-- The fixed graph reading's gap is paid by the same input residual and normal bracket. -/
public theorem pointRead_gap_le (patch : Patch equation box normal) (point : PointApproximation outer equation)
    (stage : Nat) (inside : box.Contains (point.sample stage)) (depth : Nat) (axis : Fin 3) :
    ratAbs (patch.pointRead point stage inside depth axis - point.sample stage axis) ≤
      patch.liftAtAllowance (ratAbs (point.residual stage)) depth axis :=
  patch.liftAtAllowance_covers inside (congrArg ratAbs (point.residual_eq stage).symm).le depth axis

set_option genInjectivity false in
/-- Two depth floors pay the original-point readback through one checked graph.

The input containment belongs to one fixed graph. The original point
and the graph can be refined independently at all later stages.
-/
public structure PointResolution (patch : Patch equation box normal) (point : PointApproximation outer equation)
    (cut : Nat) (contains : ∀ stage, cut ≤ stage → box.Contains (point.sample stage)) (tolerance : Rational) where
  /-- The productive input stage that pays the original equation residual. -/
  stage : Nat
  /-- The graph depth that pays its retained normal bracket width. -/
  depth : Nat
  /-- The paid source stage belongs to the supplied fixed graph tail. -/
  after : cut ≤ stage
  /-- Every independently later original reading meets the coordinate tolerance. -/
  gap : ∀ last refinement, (paid : stage ≤ last) → depth ≤ refinement → ∀ axis,
    ratAbs (patch.pointRead point last (contains last (after.trans paid)) refinement axis - point.sample last axis) <
      tolerance

/-- Choose finite source and graph depth floors from a positive coordinate tolerance. -/
public def resolvePoint (patch : Patch equation box normal) (point : PointApproximation outer equation)
    (cut : Nat) (contains : ∀ stage, cut ≤ stage → box.Contains (point.sample stage))
    (tolerance : Rational) (positive : 0 < tolerance) : patch.PointResolution point cut contains tolerance := by
  let part := tolerance / 2
  have partPositive := Field.div_pos_direct positive (by decide +kernel : (0 : Rational) < 2)
  let span := (box.axis normal).width
  let margin := patch.orientation.margin
  let residualFloor := point.residualDepth (part * margin)
  let widthFloor := firstQuarterBelow (span ^ 2) 0 (part ^ 2)
  let stage := max cut residualFloor
  have anchor := Purelib.Data.Nat.Order.le_max_left cut residualFloor
  refine ⟨stage, widthFloor, anchor, ?_⟩
  intro last refinement stagePaid depthPaid axis
  have permission := anchor.trans stagePaid
  have marginPositive := patch.orientation.margin_pos
  have residual := point.residual_lt (Arithmetic.mul_pos_direct partPositive marginPositive)
    ((Purelib.Data.Nat.Order.le_max_right cut residualFloor).trans stagePaid)
  have partRead : part + part = tolerance := Fraction.half_add_half tolerance
  apply (patch.pointRead_gap_le point last (contains last permission) refinement axis).trans_lt
  rw [patch.liftAtAllowance_eq]
  by_cases normalAxis : axis = normal
  · rw [ite_eq_left normalAxis]
    let base := patch.project (point.sample last)
    let baseInside := patch.project_inside (contains last permission)
    have cutoff := firstQuarterBelow_accurate (span ^ 2) (Arithmetic.sq_nonneg_direct span) 0 (part ^ 2)
      (Arithmetic.pow_pos_direct partPositive 2)
    have height := (quarterRadius_antitone (Arithmetic.sq_nonneg_direct span) depthPaid).trans_lt cutoff
    rw [← patch.selectedBracket_width_sq base baseInside refinement] at height
    have small := Bounds.Square.lt_of_sq_lt_sq_of_nonneg partPositive.le height
    rw [patch.selectedBracket_width] at small
    exact (Arithmetic.add_lt_add_direct small ((Field.div_lt_iff_pos marginPositive).mpr residual)).trans_eq partRead
  · rw [ite_eq_right normalAxis]
    exact positive

/-- Two independently resolved original samples agree when they read the same fiber of a checked chart.

Either sample and the common graph depth may be taken arbitrarily far
past its own paid floor. The original Cartesian gap pays the sum of
the two requested coordinate tolerances.
-/
public theorem PointResolution.close_of_project_eq (patch : Patch equation box normal)
    {first : PointApproximation outer equation} {last : PointApproximation other equation}
    {firstCut lastCut : Nat}
    {firstInside : ∀ stage, firstCut ≤ stage → box.Contains (first.sample stage)}
    {lastInside : ∀ stage, lastCut ≤ stage → box.Contains (last.sample stage)}
    {firstTolerance lastTolerance : Rational}
    (firstPaid : patch.PointResolution first firstCut firstInside firstTolerance)
    (lastPaid : patch.PointResolution last lastCut lastInside lastTolerance)
    {firstStage lastStage depth : Nat} (firstLater : firstPaid.stage ≤ firstStage)
    (lastLater : lastPaid.stage ≤ lastStage) (firstFine : firstPaid.depth ≤ depth)
    (lastFine : lastPaid.depth ≤ depth)
    (same : patch.project (first.sample firstStage) = patch.project (last.sample lastStage)) (axis : Fin 3) :
    ratAbs (first.sample firstStage axis - last.sample lastStage axis) < firstTolerance + lastTolerance := by
  let p := first.sample firstStage axis
  let q := last.sample lastStage axis
  let x := patch.pointRead first firstStage (firstInside firstStage (firstPaid.after.trans firstLater)) depth axis
  let y := patch.pointRead last lastStage (lastInside lastStage (lastPaid.after.trans lastLater)) depth axis
  have reads : x = y := patch.liftAt_eq_of_tag_eq same _ _ depth axis
  have px := firstPaid.gap firstStage depth firstLater firstFine axis
  have qy := lastPaid.gap lastStage depth lastLater lastFine axis
  change ratAbs (x - p) < firstTolerance at px
  change ratAbs (y - q) < lastTolerance at qy
  change ratAbs (p - q) < firstTolerance + lastTolerance
  rw [Bounds.Abs.abs_sub_comm_direct x p] at px
  calc
    _ = ratAbs ((p - x) + (y - q)) := congrArg ratAbs (by rw [reads]; ring1)
    _ ≤ ratAbs (p - x) + ratAbs (y - q) := Bounds.Abs.abs_add_le_direct _ _
    _ < _ := Arithmetic.add_lt_add_direct px qy

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
