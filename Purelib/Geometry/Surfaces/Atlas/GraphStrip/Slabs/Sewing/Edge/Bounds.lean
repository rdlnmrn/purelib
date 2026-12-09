module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Denominator
import Purelib.Geometry.Rational.Box.Polynomial.Variation
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # Uniform jet bounds for the original directed sewn curves -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJet

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector (displacement transform)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {corner : Corner layout.triangulation}

/-- The retained clock sits on the horizontal unit axis of the actual edge map. -/
private def clockBox : Box := ⟨0, 1, 0, 0, by decide +kernel, by decide +kernel⟩

/-- A numeric lower bound on an original literal quotient denominator on the same unit clock. -/
private abbrev ClockFloor (input : RationalFunction 2) :=
  {floor : Rational // 0 < floor ∧ ∀ tag : Canonical, clockBox.Contains tag →
    floor ≤ input.denominator.eval (environment (⟨tag.re, tag.im⟩ : Point Rational)) ^ 2}

/-- A quotient derivative squares the actual literal denominator and its paid floor. -/
private def ClockFloor.derivative {input : RationalFunction 2} (floor : ClockFloor input) :
    ClockFloor (input.derivative 0) := by
  refine ⟨floor.val ^ 2, Arithmetic.pow_pos_direct floor.property.1 2, ?_⟩
  intro tag inside
  change floor.val ^ 2 ≤ (Sparse.mul input.denominator input.denominator).eval
    (environment (⟨tag.re, tag.im⟩ : Point Rational)) ^ 2
  rw [Sparse.eval_mul, Fraction.Field.mul_pow_direct]
  exact (Arithmetic.pow_le_pow_direct floor.property.1.le (floor.property.2 tag inside) 2).trans_eq (pow_two _)

/-- The original graph chart floor bounds the exact edge-coordinate denominator on its original clock. -/
private def clockFloor {depth : Nat}
    (checked : Prepared (strips (layout.source corner.face).1) (cuts (layout.source corner.face).1) depth)
    (component : Fin 2) : ClockFloor (environment (layout.edgeMap corner) component) := by
  let saved := checked.chartDenominatorFloors
  refine ⟨saved.val.get component, (saved.property component).1, ?_⟩
  intro tag inside
  have ordinate : tag.im = 0 := Basic.le_antisymm _ _ inside.2.2.2 inside.2.2.1
  have position := layout.edgeParameter_inBox corner tag.re inside.1 inside.2.1
  have floor := (saved.property component).2 ⟨(layout.edgeParameter corner tag.re).x,
    (layout.edgeParameter corner tag.re).y⟩ position
  rw [chartCoordinates_eq] at floor
  rw [ordinate, layout.edgeMap_denominator]
  exact floor

/-- Read the actual edge-map coordinate denominator floor on the original unit clock. -/
public def coordinateDenominatorFloor {depth : Nat}
    (checked : Prepared (strips (layout.source corner.face).1) (cuts (layout.source corner.face).1) depth)
    (component : Fin 2) :
    {floor : Rational // 0 < floor ∧ ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      floor ≤ (environment (layout.edgeMap corner) component).denominator.eval
        (environment (⟨time, 0⟩ : Point Rational)) ^ 2} :=
  let floor := clockFloor checked component
  ⟨floor.val, floor.property.1, fun time lower upper =>
    floor.property.2 ⟨time, 0⟩ ⟨lower, upper, Basic.le_refl _, Basic.le_refl _⟩⟩

/-- The uniform lower squared length uses the original horizontal displacement or constant vertical fibre. -/
private def tangentFloor (layout : Sewing strips cuts points) (corner : Corner layout.triangulation) : Rational :=
  let strip := strips (layout.source corner.face).1
  let start := layout.sourcePoint corner
  let finish := layout.sourcePoint corner.next
  if finish.x = start.x then ((strip.upperAt start.x - strip.lowerAt start.x) * (finish.y - start.y)) ^ 2
  else (finish.x - start.x) ^ 2

/-- The original endpoint and positive-height geometry pays the same nonzero tangent throughout the unit clock. -/
private theorem tangentFloor_paid (jet : EdgeJet layout corner) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < tangentFloor layout corner ∧
      tangentFloor layout corner ≤ (jet.first.tangent time).re ^ 2 + (jet.first.tangent time).im ^ 2 := by
  let strip := strips (layout.source corner.face).1
  let start := layout.sourcePoint corner
  let finish := layout.sourcePoint corner.next
  let point := layout.edgeParameter corner time
  let velocity := jet.first.tangent time
  let expressions := RationalMap.Expressions.ofMap strip.forward
  let jacobian := Matrix.RationalFunctions.eval (environment point) expressions.jacobian
  let regular := layout.regular (layout.source corner.face).1
  have entries : jacobian.a = 1 ∧ jacobian.b = 0 ∧
      jacobian.d = strip.upperAt point.x - strip.lowerAt point.x :=
    GraphStrip.jacobian_entries regular expressions point (layout.edgeParameter_inside corner time lower upper)
  have actual := EdgeJet.tangent_transform layout corner jet expressions time lower upper
  have first : velocity.re = jacobian.a * (finish.x - start.x) + jacobian.b * (finish.y - start.y) :=
    congrArg Point.x actual
  have last : velocity.im = jacobian.c * (finish.x - start.x) + jacobian.d * (finish.y - start.y) :=
    congrArg Point.y actual
  have horizontal : velocity.re = finish.x - start.x := by
    rw [first, entries.1, entries.2.1]
    ring1
  unfold tangentFloor
  dsimp only
  by_cases vertical : finish.x = start.x
  · rw [ite_eq_left vertical]
    have distinct : finish.y ≠ start.y := by
      intro same
      exact layout.sourcePoint_ne corner (Point.ext vertical.symm same.symm)
    have height : 0 < strip.upperAt start.x - strip.lowerAt start.x :=
      Arithmetic.sub_pos_direct (regular.ordered _ (layout.sourcePoint_inside corner))
    have abscissa : point.x = start.x := by
      change (Point.Affine.affineCombination (1 - time) start time finish).x = _
      rw [Point.Affine.affineCombination_x, vertical]
      ring1
    have signed : velocity.im = (strip.upperAt start.x - strip.lowerAt start.x) * (finish.y - start.y) := by
      rw [last, entries.2.2, abscissa, vertical]
      ring1
    have delta : finish.y - start.y ≠ 0 := by
      intro zero
      apply distinct
      calc
        finish.y = (finish.y - start.y) + start.y := by ring1
        _ = start.y := by rw [zero, Fraction.Field.zero_add]
    refine ⟨Arithmetic.exact_rational_sq_pos (Fraction.Field.mul_ne_zero_direct height.ne' delta), ?_⟩
    rw [← signed]
    exact (show velocity.im ^ 2 = 0 + velocity.im ^ 2 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Basic.le_refl _))
  · rw [ite_eq_right vertical]
    have delta : finish.x - start.x ≠ 0 := by
      intro zero
      apply vertical
      calc
        finish.x = (finish.x - start.x) + start.x := by ring1
        _ = start.x := by rw [zero, Fraction.Field.zero_add]
    refine ⟨Arithmetic.exact_rational_sq_pos delta, ?_⟩
    rw [← horizontal]
    exact (show velocity.re ^ 2 = velocity.re ^ 2 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct _))

attribute [local irreducible] GraphStrip.forward in
/-- The actual first and second quotient jets read the original directed map's coordinate partials. -/
private theorem clockJets (jet : EdgeJet layout corner) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let map := layout.edgeMap corner
    let parameter := environment (⟨time, 0⟩ : Point Rational)
    let velocity := jet.first.tangent time
    let acceleration := jet.second.tangent time
    (map.x.derivative 0).eval parameter = velocity.re ∧
      (map.y.derivative 0).eval parameter = velocity.im ∧
      ((map.x.derivative 0).derivative 0).eval parameter = acceleration.re ∧
      ((map.y.derivative 0).derivative 0).eval parameter = acceleration.im := by
  rcases jet with ⟨curve, original, velocity, acceleration⟩
  cases original
  let map := layout.edgeMap corner
  let line := layout.edgeLine corner
  let expressions := RationalMap.Expressions.ofMap map
  have defined := layout.edgeMap_defined corner time lower upper
  have first := line.tangent velocity expressions time defined
  have second := line.acceleration_of_partials velocity acceleration rfl expressions.first expressions.first_eq
    expressions.second expressions.second_eq 0 1 (by decide +kernel) (layout.edgeMap_defined corner) time defined
  rw [expressions.first_eq 0 0, expressions.first_eq 0 1, Point.environment_zero, Point.environment_one] at first
  rw [expressions.second_eq 0 0 0, expressions.second_eq 0 0 1, expressions.first_eq 0 0,
    expressions.first_eq 0 1, Point.environment_zero, Point.environment_one] at second
  exact ⟨(congrArg Canonical.re first).symm, (congrArg Canonical.im first).symm,
    congrArg Point.x second, congrArg Point.y second⟩

set_option genInjectivity false in
/-- Certified upper bounds on both actual quotient jets, with a positive original tangent floor. -/
public structure JetBounds (jet : EdgeJet layout corner) where
  /-- The common magnitude bound on both original velocity coordinates. -/
  velocity : Rational
  /-- The common magnitude bound on both original acceleration coordinates. -/
  acceleration : Rational
  /-- The retained lower bound on the squared norm of the original tangent. -/
  floor : Rational
  /-- The lower bound is positive. -/
  positive : 0 < floor
  /-- At every actual unit time the bound reads both original jets. -/
  paid : ∀ time, 0 ≤ time → time ≤ 1 →
    let first := jet.first.tangent time
    let second := jet.second.tangent time
    (Fraction.abs first.re ≤ velocity ∧ Fraction.abs first.im ≤ velocity) ∧
      (Fraction.abs second.re ≤ acceleration ∧ Fraction.abs second.im ≤ acceleration) ∧
      floor ≤ first.re ^ 2 + first.im ^ 2

/-- A certified original sewn tangent is nonzero at every actual unit time. -/
public theorem JetBounds.tangent_ne_zero {jet : EdgeJet layout corner} (saved : JetBounds jet)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : jet.first.tangent time ≠ 0 := by
  intro zero
  have paid := (saved.paid time lower upper).2.2
  rw [zero] at paid
  exact (saved.positive.trans_le (paid.trans_eq (by decide +kernel))).false

/-- Build both actual jet ceilings from the saved graph denominators and the exact original edge clock.

The chart floor passes through the literal affine clock and its formal
quotient derivatives. The original endpoint geometry separately supplies
the positive tangent floor, including for the directed cell diagonals.
-/
@[noinline] public def jetBounds (jet : EdgeJet layout corner) {depth : Nat}
    (checked : Prepared (strips (layout.source corner.face).1) (cuts (layout.source corner.face).1) depth) :
    JetBounds jet := by
  let map := layout.edgeMap corner
  let floor := tangentFloor layout corner
  let first (index : Fin 2) := (environment map index).derivative 0
  let second (index : Fin 2) := (first index).derivative 0
  let firstFloor (index : Fin 2) : ClockFloor (first index) := (clockFloor checked index).derivative
  let secondFloor (index : Fin 2) : ClockFloor (second index) := (firstFloor index).derivative
  let firstBounds (index : Fin 2) := Box.AbsoluteBounds.ofQuotient (first index) clockBox
    (firstFloor index).val (firstFloor index).property.1 (firstFloor index).property.2
  let secondBounds (index : Fin 2) := Box.AbsoluteBounds.ofQuotient (second index) clockBox
    (secondFloor index).val (secondFloor index).property.1 (secondFloor index).property.2
  let velocity := max (firstBounds 0).val.value (firstBounds 1).val.value
  let acceleration := max (secondBounds 0).val.value (secondBounds 1).val.value
  refine ⟨velocity, acceleration, floor, (tangentFloor_paid jet 0 (Basic.le_refl _) (by decide +kernel)).1, ?_⟩
  intro time lower upper
  let tag : Canonical := ⟨time, 0⟩
  have inside : clockBox.Contains tag := ⟨lower, upper, Basic.le_refl _, Basic.le_refl _⟩
  have read := clockJets jet time lower upper
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, (tangentFloor_paid jet time lower upper).2⟩
  · rw [← read.1]
    exact ((firstBounds 0).magnitude tag inside).trans (Basic.le_max_left _ _)
  · rw [← read.2.1]
    exact ((firstBounds 1).magnitude tag inside).trans (Basic.le_max_right _ _)
  · rw [← read.2.2.1]
    exact ((secondBounds 0).magnitude tag inside).trans (Basic.le_max_left _ _)
  · rw [← read.2.2.2]
    exact ((secondBounds 1).magnitude tag inside).trans (Basic.le_max_right _ _)

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJet
