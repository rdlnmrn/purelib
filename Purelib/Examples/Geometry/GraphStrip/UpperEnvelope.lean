module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary.Signed
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Preparation
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.NumberTheory.SquareClass.Rational.Nonsquare
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The upper envelope of a parabola and a horizontal line -/

namespace Purelib.Examples.Geometry.GraphStrip.UpperEnvelope

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket midpoint lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Plane.Point (environment environment_zero)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Both original boundary graphs use the unit horizontal clock. -/
@[expose] public def extent : Bounds := ⟨0, 1, by decide +kernel⟩

/-- The original horizontal upper boundary graph has height one half. -/
@[expose] public def horizontal : RationalFunction 2 := .constant (1 / 2)

/-- The original curved upper boundary graph is the horizontal coordinate squared. -/
@[expose] public def parabola : RationalFunction 2 := (RationalFunction.coordinate 0).pow 2

/-- The same horizontal expression reads its given constant height. -/
public theorem horizontal_ordinate (x : Rational) : ordinate horizontal x = 1 / 2 :=
  RationalFunction.eval_constant _ _

/-- The original curved expression reads the square at its original horizontal coordinate. -/
public theorem parabola_ordinate (x : Rational) : ordinate parabola x = x ^ 2 := by
  change ((RationalFunction.coordinate 0).pow 2).eval (environment ⟨x, 0⟩) = x ^ 2
  rw [RationalFunction.eval_pow, RationalFunction.eval_coordinate, environment_zero]

/-- The original horizontal ordinate is constant on the whole horizontal span. -/
private theorem horizontal_mono (x y : Rational) (_ : extent.Contains x) (_ : extent.Contains y)
    (_ : x ≤ y) : ordinate horizontal x ≤ ordinate horizontal y := by
  rw [horizontal_ordinate, horizontal_ordinate]

/-- The original parabolic ordinate is nondecreasing on the nonnegative clock. -/
public theorem parabola_mono (x y : Rational) (inside : extent.Contains x) (_ : extent.Contains y)
    (increasing : x ≤ y) : ordinate parabola x ≤ ordinate parabola y := by
  rw [parabola_ordinate, parabola_ordinate]
  exact Arithmetic.pow_le_pow_direct inside.1 increasing 2

/-- The original parabolic ordinate increases at most twice the horizontal interval width. -/
public theorem parabola_variation (x y : Rational) (first : extent.Contains x) (last : extent.Contains y)
    (increasing : x ≤ y) : ordinate parabola y - ordinate parabola x ≤ 2 * (y - x) := by
  rw [parabola_ordinate, parabola_ordinate]
  have sumLe : y + x ≤ 2 := (Arithmetic.add_le_add_direct last.2 first.2).trans_eq (by decide +kernel)
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct sumLe (Arithmetic.sub_nonneg_direct increasing)
  exact (show y ^ 2 - x ^ 2 = (y + x) * (y - x) by ring1).trans_le paid

/-- The original parabola-minus-horizontal difference increases strictly over the unit clock. -/
private theorem difference_strict (x y : Rational) (first : extent.Contains x) (last : extent.Contains y)
    (increasing : x < y) : heightDifference horizontal parabola x < heightDifference horizontal parabola y :=
  UpperCrossing.increasing_of_quadratic (constant := -(1 / 2 : Rational)) (linear := 0) (quadratic := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (by decide +kernel))
    (fun coordinate _ => by
      rw [heightDifference, horizontal_ordinate, parabola_ordinate]
      ring1) x y first last increasing

/-- The initial sign bracket lies strictly inside the original chart interval. -/
@[expose] public def initialInterval : Bounds := ⟨7 / 10, 3 / 4, by decide +kernel⟩

/-- The exact preparation of the original interval retains both endpoint observations. -/
private def preparation : UpperCrossing.Preparation extent horizontal parabola initialInterval :=
  UpperCrossing.prepare extent horizontal parabola initialInterval

/-- The executable bracket check accepts the original interval. -/
private theorem preparation_accepted : preparation.Accepted := by decide +kernel

/-- Both initial endpoints certify the opposite signs of the same original boundary difference. -/
public theorem initialSigns :
    heightDifference horizontal parabola initialInterval.lower < 0 ∧
      0 < heightDifference horizontal parabola initialInterval.upper :=
  (preparation.accepted_iff.mp preparation_accepted).2

/-- The exact retained switch of the two original rational boundary graphs. -/
public def crossing : UpperCrossing extent horizontal parabola :=
  preparation.crossing preparation_accepted (fun _ _ => ⟨RationalFunction.defined_constant _ _,
    RationalFunction.defined_pow _ _ (RationalFunction.defined_ofPolynomial _ _) 2⟩) difference_strict

/-- The constructed crossing starts with the original interval and exact endpoint evaluations. -/
private theorem crossing_initial :
    crossing.initial = Bracket.ofInterval _ _ initialInterval initialSigns.1.le initialSigns.2.le :=
  preparation.crossing_initial preparation_accepted _ _ initialSigns.1.le initialSigns.2.le

/-- No rational horizontal coordinate solves the original intersection equation. -/
public theorem noRationalJoin (x : Rational) : ordinate parabola x ≠ ordinate horizontal x := by
  rw [parabola_ordinate, horizontal_ordinate]
  intro root
  apply Purelib.NumberTheory.SquareClass.Rational.Nonsquare.square_ne_two (2 * x)
  calc
    (2 * x) ^ 2 = 4 * x ^ 2 := by ring1
    _ = 2 := by rw [root]; decide +kernel

/-- Every selected bracket lies between the same original rational endpoints. -/
public theorem bracket_in_initial (depth : Nat) : (crossing.bracket depth).interval.Refines initialInterval := by
  have retained := crossing.bracket_from_initial depth
  rw [crossing_initial] at retained
  exact retained

/-- Each stage encloses the same original switch with strict opposite signs. -/
public theorem stageSigns (depth : Nat) :
    let b := crossing.bracket depth
    ordinate parabola b.interval.lower < ordinate horizontal b.interval.lower ∧
      ordinate horizontal b.interval.upper < ordinate parabola b.interval.upper := by
  let b := crossing.bracket depth
  have lower := b.below
  have upper := b.above
  rw [b.lower_eq, heightDifference] at lower
  rw [b.upper_eq, heightDifference] at upper
  exact ⟨lt_of_le_of_ne (Fraction.Order.Boundary.sub_nonpositive_iff.mp lower) (noRationalJoin _),
    lt_of_le_of_ne (Arithmetic.le_of_sub_nonneg_direct upper) (noRationalJoin _).symm⟩

/-- The current rational split uses the midpoint of the same retained sign bracket. -/
public def cut (depth : Nat) : Rational :=
  midpoint (crossing.bracket depth).interval

/-- The displayed split belongs to its exact retained parameter bracket. -/
public theorem cut_inside (depth : Nat) : (crossing.bracket depth).interval.Contains (cut depth) :=
  ⟨lower_le_midpoint _, midpoint_le_upper _⟩

/-- The first two retained stages have these exact distinct rational cut coordinates. -/
public theorem cut_zero_one : cut 0 = 29 / 40 ∧ cut 1 = 57 / 80 := by
  constructor
  · rw [cut, crossing.bracket_zero, crossing_initial]
    decide +kernel
  · rw [cut, crossing.bracket_succ 0, crossing.bracket_zero, crossing_initial]
    decide +kernel

/-- The physical region in the unit square below the larger of the two original boundary graphs. -/
@[expose] public def Contains (point : Canonical) : Prop :=
  Box.unit.Contains point ∧ point.im ≤ UpperCrossing.upper horizontal parabola point.re

/-- The independent rational classification switches between the same original two graphs at this stage. -/
@[expose] public def ApproxContains (depth : Nat) (point : Canonical) : Prop :=
  Box.unit.Contains point ∧ point.im ≤ UpperCrossing.switched horizontal parabola (cut depth) point.re

/-- The selected first rational cell retains its original horizontal graph. -/
public def firstCell (depth : Nat) : GraphStrip :=
  let saved := crossing.bracket_inside depth
  ⟨⟨0, cut depth, saved.1.trans (cut_inside depth).1⟩, .constant 0, horizontal⟩

/-- The selected last rational cell retains its original parabolic graph. -/
public def lastCell (depth : Nat) : GraphStrip :=
  let saved := crossing.bracket_inside depth
  ⟨⟨cut depth, 1, (cut_inside depth).2.trans saved.2⟩, .constant 0, parabola⟩

/-- The first original cell has its literal horizontal domain and its constant lower and upper ordinates. -/
public theorem firstCell_geometry (depth : Nat) (x : Rational) :
    ((firstCell depth).horizontal.Contains x ↔ 0 ≤ x ∧ x ≤ cut depth) ∧
      (firstCell depth).lowerAt x = 0 ∧ (firstCell depth).upperAt x = ordinate horizontal x :=
  ⟨Iff.rfl, RationalFunction.eval_constant _ _, rfl⟩

/-- The last original cell has its literal horizontal domain and its original parabolic ordinate. -/
public theorem lastCell_geometry (depth : Nat) (x : Rational) :
    ((lastCell depth).horizontal.Contains x ↔ cut depth ≤ x ∧ x ≤ 1) ∧
      (lastCell depth).lowerAt x = 0 ∧ (lastCell depth).upperAt x = ordinate parabola x :=
  ⟨Iff.rfl, RationalFunction.eval_constant _ _, rfl⟩

/-- The two actual rational cells have fixed positive height and defined original boundary graphs. -/
public theorem cells_regular (depth : Nat) :
    (firstCell depth).Regular ∧ (lastCell depth).Regular := by
  have lower := fun x : Rational => RationalFunction.defined_constant (environment ⟨x, 0⟩) 0
  have onCut := cut_inside depth
  have start := (bracket_in_initial depth).1.trans onCut.1
  have positive : 0 < cut depth := (by decide +kernel : (0 : Rational) < 7 / 10).trans_le start
  constructor
  · refine ⟨fun x _ => lower x, fun x _ => RationalFunction.defined_constant _ _, ?_⟩
    intro x _
    change ordinate (.constant 0) x < ordinate horizontal x
    rw [horizontal_ordinate, show ordinate (.constant 0) x = 0 from RationalFunction.eval_constant _ _]
    decide +kernel
  · refine ⟨fun x _ => lower x,
      fun _ _ => RationalFunction.defined_pow _ _ (RationalFunction.defined_ofPolynomial _ _) 2, ?_⟩
    intro x inside
    change ordinate (.constant 0) x < ordinate parabola x
    rw [parabola_ordinate, show ordinate (.constant 0) x = 0 from RationalFunction.eval_constant _ _]
    exact Arithmetic.pow_pos_direct (positive.trans_le inside.1) 2

/-- The actual cut assigns every original rational tag to the appropriate restricted graph cell.

The left cell owns the shared cut clock. The independently constructed
mask is exactly this directed choice of membership in the two retained
rational graph cells.
-/
public theorem approx_cells (depth : Nat) (point : Canonical) :
    ApproxContains depth point ↔
      if point.re ≤ cut depth then (firstCell depth).Contains ⟨point.re, point.im⟩
      else (lastCell depth).Contains ⟨point.re, point.im⟩ := by
  have zero := show ordinate (.constant 0) point.re = 0 from RationalFunction.eval_constant _ _
  by_cases before : point.re ≤ cut depth
  · unfold ApproxContains UpperCrossing.switched
    rw [ite_eq_left before, ite_eq_left before]
    change (Box.unit.Contains point ∧ point.im ≤ ordinate horizontal point.re) ↔
      (0 ≤ point.re ∧ point.re ≤ cut depth) ∧ ordinate (.constant 0) point.re ≤ point.im ∧
        point.im ≤ ordinate horizontal point.re
    rw [zero, horizontal_ordinate]
    have cutLe := (cut_inside depth).2.trans (crossing.bracket_inside depth).2
    exact ⟨fun member => ⟨⟨member.1.1, before⟩, member.1.2.2.1, member.2⟩,
      fun member => ⟨⟨member.1.1, member.1.2.trans cutLe, member.2.1,
        member.2.2.trans (by decide +kernel)⟩, member.2.2⟩⟩
  · have after := (Arithmetic.lt_of_not_ge_direct before).le
    unfold ApproxContains UpperCrossing.switched
    rw [ite_eq_right before, ite_eq_right before]
    change (Box.unit.Contains point ∧ point.im ≤ ordinate parabola point.re) ↔
      (cut depth ≤ point.re ∧ point.re ≤ 1) ∧ ordinate (.constant 0) point.re ≤ point.im ∧
        point.im ≤ ordinate parabola point.re
    rw [zero, parabola_ordinate]
    have cutNonnegative := (crossing.bracket_inside depth).1.trans (cut_inside depth).1
    refine ⟨fun member => ⟨⟨after, member.1.2.1⟩, member.1.2.2.1, member.2⟩, ?_⟩
    intro member
    have horizontalNonnegative : 0 ≤ point.re := cutNonnegative.trans member.1.1
    have square := (Arithmetic.pow_le_pow_direct horizontalNonnegative member.1.2 2).trans_eq (by
      decide +kernel : (1 : Rational) ^ 2 = 1)
    exact ⟨⟨horizontalNonnegative, member.1.2, member.2.1, member.2.2.trans square⟩, member.2.2⟩

/-- The physical uncertainty box retains the original parabolic heights at the current bracket endpoints. -/
public def enclosure (depth : Nat) : Box := crossing.box depth parabola_mono

/-- Both original directed upper arcs lie in this same box while their horizontal clock is bracketed. -/
public theorem arcs_enclosed (depth : Nat) {x : Rational} (inside : (crossing.bracket depth).interval.Contains x) :
    (enclosure depth).Contains ⟨x, ordinate horizontal x⟩ ∧
      (enclosure depth).Contains ⟨x, ordinate parabola x⟩ :=
  crossing.arcs_enclosed depth horizontal_mono parabola_mono inside

/-- The two independent classifications agree away from the actual localized uncertainty box. -/
public theorem contains_iff_outside (depth : Nat) (point : Canonical) (outside : ¬ (enclosure depth).Contains point) :
    Contains point ↔ ApproxContains depth point := by
  by_cases unit : Box.unit.Contains point
  · have horizontalInside : extent.Contains point.re := ⟨unit.1, unit.2.1⟩
    by_cases equal : point.im ≤ UpperCrossing.upper horizontal parabola point.re ↔
      point.im ≤ UpperCrossing.switched horizontal parabola (cut depth) point.re
    · exact ⟨fun inside => ⟨unit, equal.mp inside.2⟩, fun inside => ⟨unit, equal.mpr inside.2⟩⟩
    · exact False.elim (outside (crossing.mem_box_of_different depth horizontal_mono parabola_mono
        (cut_inside depth) point horizontalInside equal))
  · exact ⟨fun inside => False.elim (unit inside.1), fun inside => False.elim (unit inside.1)⟩

/-- Two separately selected rational brackets yield the same classification off the union of their uncertainty boxes. -/
public theorem two_brackets_agree (first last : Nat) (point : Canonical)
    (outsideFirst : ¬ (enclosure first).Contains point) (outsideLast : ¬ (enclosure last).Contains point) :
    ApproxContains first point ↔ ApproxContains last point :=
  (contains_iff_outside first point outsideFirst).symm.trans (contains_iff_outside last point outsideLast)

/-- The retained clock uncertainty is exactly one twentieth times the dyadic contraction. -/
public theorem width (depth : Nat) :
    (crossing.bracket depth).interval.width = (1 / 2 : Rational) ^ depth * (1 / 20) := by
  rw [crossing.bracket_width, crossing_initial]
  congr 1

/-- The retained physical uncertainty has at most twice the squared horizontal width. -/
public theorem enclosure_content_le (depth : Nat) :
    Box.Content.boxContent (enclosure depth) ≤ 2 * ((1 / 2 : Rational) ^ depth * (1 / 20)) ^ 2 := by
  have paid := crossing.box_content_le depth parabola_mono 2 parabola_variation
  rwa [width] at paid

/-- The actual selected irrational-intersection candidate has a shrinking original equation residual. -/
public theorem cut_residual (depth : Nat) :
    Fraction.abs ((cut depth) ^ 2 - 1 / 2) ≤ 2 * ((1 / 2 : Rational) ^ depth * (1 / 20)) := by
  let b := (crossing.bracket depth).interval
  have bracket := crossing.bracket_inside depth
  have inside := cut_inside depth
  have signs := stageSigns depth
  have lowerInside : extent.Contains b.lower := ⟨bracket.1, b.valid.trans bracket.2⟩
  have upperInside : extent.Contains b.upper := ⟨bracket.1.trans b.valid, bracket.2⟩
  have selected : extent.Contains (cut depth) := ⟨bracket.1.trans inside.1, inside.2.trans bracket.2⟩
  have lower := parabola_mono b.lower (cut depth) lowerInside selected inside.1
  have upper := parabola_mono (cut depth) b.upper selected upperInside inside.2
  have vertical := parabola_variation b.lower b.upper lowerInside upperInside b.valid
  change ordinate parabola b.lower < ordinate horizontal b.lower ∧
    ordinate horizontal b.upper < ordinate parabola b.upper at signs
  have atLow := parabola_ordinate b.lower
  have atCut := parabola_ordinate (cut depth)
  have atHigh := parabola_ordinate b.upper
  rw [atLow, atCut] at lower
  rw [atCut, atHigh] at upper
  rw [atLow, atHigh] at vertical
  rw [atLow, atHigh, horizontal_ordinate b.lower, horizontal_ordinate b.upper] at signs
  have left := (Arithmetic.sub_le_sub_right_direct upper (1 / 2)).trans
    (Arithmetic.sub_le_sub_left_direct signs.1.le (b.upper ^ 2))
  have right := (Arithmetic.sub_le_sub_right_direct signs.2.le ((cut depth) ^ 2)).trans
    (Arithmetic.sub_le_sub_left_direct lower (b.upper ^ 2))
  change max ((cut depth) ^ 2 - 1 / 2) (-((cut depth) ^ 2 - 1 / 2)) ≤ _
  rw [show -((cut depth) ^ 2 - 1 / 2) = 1 / 2 - (cut depth) ^ 2 by ring1]
  change b.upper ^ 2 - b.lower ^ 2 ≤ 2 * (crossing.bracket depth).interval.width at vertical
  rw [width] at vertical
  exact (Basic.max_le left right).trans vertical

/-- The physical mesh selected for this actual enclosure retains its paid extra content. -/
public def physicalMesh (depth : Nat) (extra : Rational) : Mesh Box.unit :=
  Mesh.coverMesh Box.unit [enclosure depth] extra

/-- The original selected mesh samples meeting the enclosure have a signed curvature-density budget.

The same retained enclosure constructs the mesh and selects its affected
samples. The bound applies to any supplied signed density on the unit square.
-/
public theorem enclosed_samples_weighted (depth : Nat) {extra ceiling : Rational} (positive : 0 < extra)
    (nonnegative : 0 ≤ ceiling) (source : Canonical → Rational)
    (bounds : ∀ point, Box.unit.Contains point → -ceiling ≤ source point ∧ source point ≤ ceiling) :
    let observation := (physicalMesh depth extra).observe source
    let total := ((observation.boundarySamples [enclosure depth]).map Mesh.Sample.weighted).sum
    let allowance := (2 * ((1 / 2 : Rational) ^ depth * (1 / 20)) ^ 2 + extra) * ceiling
    (-allowance) ≤ total ∧ total ≤ allowance := by
  have paid := Mesh.coverMesh_observation_weighted_bounds Box.unit [enclosure depth] positive nonnegative source bounds
  have content := Arithmetic.add_le_add_direct (enclosure_content_le depth) (Basic.le_refl extra)
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct content nonnegative
  change -((Box.Content.boxContent (enclosure depth) + 0 + extra) * ceiling) ≤ _ ∧ _ ≤
    (Box.Content.boxContent (enclosure depth) + 0 + extra) * ceiling at paid
  rw [show Box.Content.boxContent (enclosure depth) + 0 = Box.Content.boxContent (enclosure depth) by ring1] at paid
  exact ⟨(Arithmetic.neg_le_neg_direct scaled).trans paid.1, paid.2.trans scaled⟩

end Purelib.Examples.Geometry.GraphStrip.UpperEnvelope
