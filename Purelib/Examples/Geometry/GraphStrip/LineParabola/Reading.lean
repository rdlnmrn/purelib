module

public import Purelib.Examples.Geometry.GraphStrip.LineParabola.Metric
public import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric
/-! # Finite signed payment for the original varying-metric crossing -/

namespace Purelib.Examples.Geometry.GraphStrip.LineParabola

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary (UpperCrossing ordinate)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.Approximation.Gaussian.Observation (Request)

/-- Select the retained rational switch candidate at a given original depth. -/
@[expose] public def cut (depth : Nat) : Cut crossing := .atDepth crossing depth

/-- The chosen midpoint cut retains its exact original depth. -/
public theorem cut_depth (depth : Nat) : (cut depth).depth = depth := Cut.atDepth_depth crossing depth

/-- The original metric corner is read at the retained incoming graph apex on the original clock. -/
public def readCorner {owner : UpperCrossing extent line parabola} (candidate : Cut owner)
    (grid : Quadrature) : Rational :=
  let marker := candidate.marker
  Clock.taggedReading grid.cells (metricCorner ⟨marker, ordinate parabola marker⟩ marker)

/-- The original varying metric retains the same signed directed corner on the full shared clock. -/
public theorem readCorner_eq {owner : UpperCrossing extent line parabola} (candidate : Cut owner) (grid : Quadrature) :
    readCorner candidate grid = candidate.cornerReading grid := by
  unfold readCorner
  rw [Cut.cornerReading_tags]
  have positive : 0 < 1 + candidate.marker :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) candidate.marker_inside.1
  exact Clock.taggedReading_congr grid.cells (fun cell _ =>
    metricCorner_read ⟨candidate.marker, ordinate parabola candidate.marker⟩ candidate.marker cell.start positive)

set_option genInjectivity false in
/-- The original smooth and corner readings from two independent selected brackets.

The two ends of the unresolved span use their respective original
geodesic coefficients in the same varying metric. Both independent
corner observations retain the actual same clock.
-/
public structure BoundaryReading (earlier later : Cut crossing) where
  /-- The actual shared quadrature. -/
  grid : Quadrature
  /-- The actual original post-crossing arc's omitted reading. -/
  firstSmooth : OmittedArc (crossing.bracket earlier.depth).interval (geodesic line)
  /-- The actual original pre-crossing arc's omitted reading. -/
  lastSmooth : OmittedArc (crossing.bracket earlier.depth).interval (geodesic parabola)
  /-- The actual original corner at the earlier candidate. -/
  firstCorner : Rational
  /-- The earlier candidate retains the original varying-metric signed corner sample. -/
  firstCorner_eq : firstCorner = readCorner earlier grid
  /-- The actual original corner at the independently selected later candidate. -/
  lastCorner : Rational
  /-- The later candidate retains that same original signed corner source at its different marker. -/
  lastCorner_eq : lastCorner = readCorner later grid

namespace BoundaryReading

/-- Evaluate the two original omitted arc fragments and two original signed corner readings. -/
public def read (earlier later : Cut crossing) (depth : Nat) : BoundaryReading earlier later :=
  let grid := Quadrature.build depth
  ⟨grid, .beforeMarker earlier (geodesic line) depth, .afterMarker earlier (geodesic parabola) depth,
    readCorner earlier grid, rfl, readCorner later grid, rfl⟩

/-- Retain the actual open-arc omissions and the absolute difference of both observed corner angles. -/
@[expose] public def residual {earlier later : Cut crossing} (saved : BoundaryReading earlier later) : Rational :=
  Fraction.abs saved.firstSmooth.total + Fraction.abs saved.lastSmooth.total +
    Fraction.abs (saved.firstCorner - saved.lastCorner)

/-- Both actual varying-metric smooth readings and same-clock corner difference fit the joint enclosure width. -/
public theorem residual_le {earlier later : Cut crossing} (saved : BoundaryReading earlier later)
    (ordered : earlier.depth ≤ later.depth) :
    saved.residual ≤ 9 * (crossing.bracket earlier.depth).interval.width := by
  have enclosed {x : Rational} (inside : (crossing.bracket earlier.depth).interval.Contains x) :
      extent.Contains x :=
    let retained := crossing.bracket_inside earlier.depth
    ⟨retained.1.trans inside.1, inside.2.trans retained.2⟩
  have smooth := OmittedArc.pair_total_le saved.firstSmooth saved.lastSmooth
    (by decide +kernel : (0 : Rational) ≤ 1) (by decide +kernel : (0 : Rational) ≤ 2)
    (fun x inside => geodesic_line_bounds x (enclosed inside))
    (fun x inside => geodesic_parabola_bounds x (enclosed inside))
  have corner := earlier.cornerReading_sub_le later ordered saved.grid slopeModulus
  have normalizedCorner : Fraction.abs (saved.firstCorner - saved.lastCorner) ≤
        6 * (crossing.bracket earlier.depth).interval.width := by
    rw [saved.firstCorner_eq, saved.lastCorner_eq, readCorner_eq, readCorner_eq]
    have factor : 2 + 4 * slopeModulus.ceiling ^ 2 = (6 : Rational) := by
      rw [slopeModulus_ceiling]
      decide +kernel
    rwa [factor, slopeModulus_rate, Fraction.Field.one_mul] at corner
  exact (Arithmetic.add_le_add_direct smooth normalizedCorner).trans_eq (by ring1)

end BoundaryReading

/-- The whole unit square supplies the original common horizontal extent. -/
private theorem horizontal (point : Canonical) (inside : Box.unit.Contains point) : extent.Contains point.re :=
  ⟨inside.1, inside.2.1⟩

/-- The two original masked physical curvature reads on one selected adaptive cover. -/
public abbrev AreaReading (depth : Nat) {extra : Rational} (positive : 0 < extra) :=
  Cut.AreaComparison (cut depth) (cut (depth + 1)) ordinateModulus Box.unit (ceiling := 1) positive density

set_option genInjectivity false in
/-- All actual original readings retained by one bounded numerical comparison. -/
public structure Readings (depth : Nat) {extra : Rational} (positive : 0 < extra) where
  /-- Keep the actual two independent physical sample words and their common tube allowance. -/
  area : AreaReading depth positive
  /-- Retain both independent original directed corner samples and both omitted smooth reads. -/
  boundary : BoundaryReading (cut depth) (cut (depth + 1))

namespace Readings

/-- Acquire all of the original signed physical and boundary samples for this finite attempt. -/
public def read (depth clockDepth : Nat) {extra : Rational} (positive : 0 < extra) : Readings depth positive :=
  ⟨(cut depth).compareArea (cut (depth + 1)) ordinateModulus Box.unit horizontal positive (by decide +kernel)
    density density_bounded, .read (cut depth) (cut (depth + 1)) clockDepth⟩

/-- The joint certified numerical allowance retains the actual area cover and the signed boundary width. -/
@[expose] public def allowance {depth : Nat} {extra : Rational} {positive : 0 < extra}
    (saved : Readings depth positive) : Rational :=
  saved.area.allowance + 9 * (crossing.bracket depth).interval.width

/-- The area cover is nonnegative and the joint allowance contains the original boundary budget. -/
public theorem allowance_boundary_le {depth : Nat} {extra : Rational} {positive : 0 < extra}
    (saved : Readings depth positive) :
    9 * (crossing.bracket depth).interval.width ≤ saved.allowance := by
  have areaNonnegative : 0 ≤ saved.area.allowance :=
    (Arithmetic.abs_nonneg_direct (saved.area.first.total - saved.area.last.total)).trans
      (Basic.max_le saved.area.upper_bound ((Arithmetic.neg_le_neg_direct saved.area.lower_bound).trans_eq (by ring1)))
  have boundary := Arithmetic.add_le_add_right_direct areaNonnegative (9 * (crossing.bracket depth).interval.width)
  exact (show _ = 0 + 9 * (crossing.bracket depth).interval.width by ring1).trans_le boundary

/-- The actual variation of the three original signed contributions is bounded by the retained allowances. -/
public theorem paid {depth : Nat} {extra : Rational} {positive : 0 < extra} (saved : Readings depth positive) :
    Fraction.abs (saved.area.first.total - saved.area.last.total) + saved.boundary.residual ≤
      saved.allowance := by
  have normal : -(-(saved.area.allowance)) = saved.area.allowance := by ring1
  have area := Basic.max_le saved.area.upper_bound
    ((Arithmetic.neg_le_neg_direct saved.area.lower_bound).trans_eq normal)
  have ordered : (cut depth).depth ≤ (cut (depth + 1)).depth := by
    rw [cut_depth, cut_depth]
    exact Nat.le_succ depth
  have boundary := saved.boundary.residual_le ordered
  change _ ≤ saved.area.allowance + 9 * (crossing.bracket depth).interval.width
  rw [cut_depth] at boundary
  exact Arithmetic.add_le_add_direct area boundary

/-- The actual joint allowance decays with the retained bracket widths and the selected cover allowance. -/
public theorem read_allowance_le (depth clockDepth : Nat) {extra : Rational} (positive : 0 < extra) :
    (read depth clockDepth positive).allowance ≤ (1 / 2 : Rational) ^ depth + 2 * extra := by
  let w := (crossing.bracket depth).interval.width
  let ws := (crossing.bracket (depth + 1)).interval.width
  have cap : signedMaskCeiling (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) (1 : Rational) = 2 := by
    decide +kernel
  have area := (cut depth).compareArea_allowance (cut (depth + 1)) ordinateModulus Box.unit horizontal
    positive (by decide +kernel : (0 : Rational) ≤ 1) density density_bounded
  dsimp only at area
  rw [ordinateModulus_ceiling, cut_depth, cut_depth] at area
  have areaBound : (read depth clockDepth positive).area.allowance ≤
      (3 * 1 * w ^ 2 + 3 * 1 * ws ^ 2 + extra) * 2 :=
    area.trans_eq (congrArg ((3 * 1 * w ^ 2 + 3 * 1 * ws ^ 2 + extra) * ·) cap)
  have nonnegative : 0 ≤ w := Arithmetic.sub_nonneg_direct (crossing.bracket depth).interval.valid
  have latestNN : 0 ≤ ws := Arithmetic.sub_nonneg_direct (crossing.bracket (depth + 1)).interval.valid
  have latest : ws ≤ w := by
    have nested := crossing.bracket_refines (Nat.le_succ depth)
    exact Arithmetic.sub_le_sub_direct nested.2 nested.1
  have atMostOne : w ≤ 1 := by
    have kept := crossing.bracket_inside depth
    exact (Arithmetic.sub_le_sub_direct kept.2 kept.1).trans_eq (by decide +kernel : (1 : Rational) - 0 = 1)
  have square : w ^ 2 ≤ w := by
    have multiplied := Arithmetic.mul_le_mul_of_nonneg_left_direct atMostOne nonnegative
    refine (show w ^ 2 = w * w by ring1).trans_le (multiplied.trans_eq (by ring1))
  have latestSq : ws ^ 2 ≤ w := (Arithmetic.pow_le_pow_direct latestNN latest 2).trans square
  have areaPaid : (read depth clockDepth positive).area.allowance ≤ 12 * w + 2 * extra := by
    apply areaBound.trans
    have bounded := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct square (by decide +kernel : (0 : Rational) ≤ 3 * 1))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct latestSq (by decide +kernel : (0 : Rational) ≤ 3 * 1))
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.add_le_add_right_direct bounded extra) (by decide +kernel)).trans_eq (by ring1)
  have combined := Arithmetic.add_le_add_right_direct areaPaid (9 * w)
  have decay : 21 * w ≤ (1 / 2 : Rational) ^ depth := by
    change 21 * (crossing.bracket depth).interval.width ≤ _
    rw [bracket_width]
    have small := Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide +kernel : (21 / 40 : Rational) ≤ 1)
      (Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) depth)
    have algebra : 21 * ((1 / 2 : Rational) ^ depth * (1 / 40)) =
        (1 / 2 : Rational) ^ depth * (21 / 40) := by
      calc
        _ = (1 / 2 : Rational) ^ depth * (21 * (1 / 40)) := by ring1
        _ = _ := congrArg (fun factor : Rational => (1 / 2 : Rational) ^ depth * factor) (by decide +kernel)
    rw [algebra]
    exact small.trans_eq (by ring1)
  exact (combined.trans_eq (by ring1 : 12 * w + 2 * extra + 9 * w = 21 * w + 2 * extra)).trans
    (Arithmetic.add_le_add_right_direct decay (2 * extra))

end Readings

set_option genInjectivity false in
/-- A bounded attempt retains the actual original readings and exact remaining enclosure obligation. -/
public inductive Outcome (request : Request) (depth : Nat) {extra : Rational} (positive : 0 < extra)
  | paid (saved : Readings depth positive) (payment : saved.allowance ^ 2 < request.targetSq)
  | inconclusive (saved : Readings depth positive) (remaining : request.targetSq ≤ saved.allowance ^ 2)

namespace Outcome

/-- An inconclusive result retains its actual unresolved joint allowance. -/
@[expose] public def Unresolved {request : Request} {depth : Nat} {extra : Rational} {positive : 0 < extra} :
    Outcome request depth positive → Prop
  | .paid _ _ => False
  | .inconclusive _ _ => True

end Outcome

/-- Decide the original joint request at the given independent bracket depths and actual shared clocks. -/
public def tryRead (request : Request) (depth clockDepth : Nat) {extra : Rational} (positive : 0 < extra) :
    Outcome request depth positive :=
  let saved := Readings.read depth clockDepth positive
  if paid : saved.allowance ^ 2 < request.targetSq then .paid saved paid
  else .inconclusive saved (Arithmetic.le_of_not_gt_direct paid)

/-- Exhausted depth returns the actual inconclusive result when its full enclosure cannot pay the request. -/
public theorem tryRead_unresolved (request : Request) (depth clockDepth : Nat) {extra : Rational}
    (positive : 0 < extra) (remaining : request.targetSq ≤ (Readings.read depth clockDepth positive).allowance ^ 2) :
    (tryRead request depth clockDepth positive).Unresolved := by
  unfold tryRead
  rw [dite_eq_right (fun paid => paid.2 remaining)]
  exact True.intro

/-- Split a positive squared request into a scalar allowance small enough to square again. -/
private def budget (request : Request) : Rational := min 1 (request.targetSq / 2)

/-- Every positive squared request has a positive split scalar allowance. -/
private theorem budget_positive (request : Request) : 0 < budget request := by
  unfold budget
  exact Basic.lt_min (by decide +kernel) (Field.div_pos_direct request.positive (by decide +kernel))

/-- The selected additional physical cover area consumes one eighth of the scalar allowance. -/
public def coverExtra (request : Request) : Rational := budget request / 8

/-- The selected mesh allowance is positive and constructs an actual adaptive physical cover. -/
public theorem coverExtra_positive (request : Request) : 0 < coverExtra request :=
  Field.div_pos_direct (budget_positive request) (by decide +kernel)

/-- Choose two successive original sign brackets at a sufficient finite contraction depth. -/
public def requestDepth (request : Request) : Nat :=
  Depth.rateDepth (1 / 2) 1 (budget request / 2)

/-- Assemble the actual original readings at the selected positive request. -/
public def requestedReadings (request : Request) : Readings (requestDepth request) (coverExtra_positive request) :=
  let depth := requestDepth request
  Readings.read depth depth (coverExtra_positive request)

/-- The automatic finite selection pays the original joint squared request. -/
public theorem requestedReadings_paid (request : Request) :
    (requestedReadings request).allowance ^ 2 < request.targetSq := by
  let saved := requestedReadings request
  let allowance := saved.allowance
  let target := budget request
  have selected := Depth.rateDepth_sufficient (rate := (1 / 2 : Rational)) (width := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Field.div_pos_direct (budget_positive request) (by decide +kernel : (0 : Rational) < 2))
  have depthPaid : (1 / 2 : Rational) ^ requestDepth request ≤ target / 2 := by
    change (1 / 2 : Rational) ^ requestDepth request * 1 ≤ _ at selected
    exact (show _ = (1 / 2 : Rational) ^ requestDepth request * 1 by ring1).trans_le selected
  have natural : 0 ≤ allowance :=
    (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 9)
      (Arithmetic.sub_nonneg_direct (crossing.bracket (requestDepth request)).interval.valid)).trans
        saved.allowance_boundary_le
  have upper : allowance ≤ target := by
    have compare := Readings.read_allowance_le (requestDepth request) (requestDepth request)
      (coverExtra_positive request)
    change allowance ≤ (1 / 2 : Rational) ^ requestDepth request + 2 * coverExtra request at compare
    apply compare.trans ((Arithmetic.add_le_add_right_direct depthPaid _).trans ?_)
    have constants : (1 / 2 : Rational) + 2 * (1 / 8) = 3 / 4 := by decide +kernel
    change target / 2 + 2 * (target / 8) ≤ target
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    rw [show (2 : Rational)⁻¹ = 1 / 2 by decide +kernel, show (8 : Rational)⁻¹ = 1 / 8 by decide +kernel]
    have regroup : target * (1 / 2) + 2 * (target * (1 / 8)) = target * (3 / 4) := by
      rw [← constants]
      ring1
    rw [regroup]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide +kernel : (3 / 4 : Rational) ≤ 1)
      (budget_positive request).le).trans_eq (by ring1)
  have targetUnit : target ≤ 1 := Basic.min_le_left _ _
  have targetHalf : target ≤ request.targetSq / 2 := Basic.min_le_right _ _
  have strict : request.targetSq / 2 < request.targetSq := by
    have less := Arithmetic.mul_lt_mul_of_pos_left_direct request.positive
      (by decide +kernel : (1 / 2 : Rational) < 1)
    rw [Fraction.Field.div_eq_mul_inv_direct, show (2 : Rational)⁻¹ = 1 / 2 by decide +kernel]
    exact less.trans_eq (by ring1)
  change allowance ^ 2 < request.targetSq
  calc
    _ = allowance * allowance := by ring1
    _ ≤ allowance * 1 := Arithmetic.mul_le_mul_of_nonneg_left_direct (upper.trans targetUnit) natural
    _ = allowance := by ring1
    _ ≤ target := upper
    _ ≤ request.targetSq / 2 := targetHalf
    _ < request.targetSq := strict

/-- A positive request retains the genuine numerical readings and their strict joint payment. -/
public def requestReading (request : Request) :
    Outcome request (requestDepth request) (coverExtra_positive request) :=
  .paid (requestedReadings request) (requestedReadings_paid request)

end Purelib.Examples.Geometry.GraphStrip.LineParabola
