module

public import Purelib.Geometry.Space.Box.Clearance

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood.Boundary
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
-- Read the original mixed attempt's residual depth without duplicating its selector.
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Tactic.Ring

/-! # Paid graph anchors from the retained crossings of original tetrahedra -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.NeighborhoodScale

open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow_accurate)
open Purelib.Data.Fin (Check)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_sq_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection (Inspection VertexReadings MixedAttempt)

variable {equation : Sparse Rational 3} {outer cell : Box} {index : Fin 6}

/-- The common center of the four original tetrahedron weights. -/
private def center : Barycentric :=
  ⟨fun _ => 1 / 4, fun _ => by decide +kernel, by decide +kernel⟩

/-- The original centers have positive mass on each of the retained nonempty faces. -/
private theorem center_mixed {readings : VertexReadings equation cell index} (attempt : MixedAttempt readings) :
    center.Mixed readings.label := by
  have mass (side : Bool) (vertex : Fin 4) (selected : readings.label vertex = side) :
      0 < center.mass readings.label side := by
    let weights := center.part readings.label side
    have nonnegative (slot : Fin 4) : 0 ≤ weights slot := by
      change 0 ≤ (if readings.label slot = side then (1 / 4 : Rational) else 0)
      by_cases onSide : readings.label slot = side
      · rw [ite_eq_left onSide]
        decide +kernel
      · rw [ite_eq_right onSide]
    have weight : weights vertex = 1 / 4 := by
      change (if readings.label vertex = side then (1 / 4 : Rational) else 0) = _
      exact ite_eq_left selected
    have paid := weight_le_sum weights nonnegative vertex
    rw [weight] at paid
    exact (by decide +kernel : (0 : Rational) < 1 / 4).trans_le paid
  exact ⟨mass false attempt.first.val attempt.first.property, mass true attempt.last.val attempt.last.property⟩

/-- The initial full crossing clock has width one for any original admitted mixed query. -/
private theorem center_clock_width {readings : VertexReadings equation cell index} {attempt : MixedAttempt readings}
    (certificate : attempt.Admitted) :
    (certificate.faceSigns.crossing center (center_mixed attempt)).interval.width = 1 := by
  let interval := (certificate.faceSigns.crossing center (center_mixed attempt)).interval
  let cover := certificate.faceSigns.crossing_interval center (center_mixed attempt)
  have lower : interval.lower = 0 := Basic.le_antisymm _ _
    ((cover 0).mpr ⟨le_rfl, by decide +kernel⟩).1
    ((cover interval.lower).mp ⟨le_rfl, interval.valid⟩).1
  have upper : interval.upper = 1 := Basic.le_antisymm _ _
    ((cover interval.upper).mp ⟨interval.valid, le_rfl⟩).2
    ((cover 1).mpr ⟨by decide +kernel, le_rfl⟩).2
  change interval.upper - interval.lower = 1
  rw [upper, lower]
  decide +kernel

/-- The admitted crossing's actual retained finite sample at the computed shared depth. -/
private def anchorSample {readings : VertexReadings equation cell index} {attempt : MixedAttempt readings}
    (certificate : attempt.Admitted) (tolerance : Rational) : Barycentric :=
  certificate.lowerSample center (center_mixed attempt) (attempt.residualDepth tolerance)

/-- The actual original finite sample meets the supplied positive residual tolerance. -/
private theorem anchorSample_residual {readings : VertexReadings equation cell index} {attempt : MixedAttempt readings}
    (certificate : attempt.Admitted) {tolerance : Rational} (positive : 0 < tolerance) :
    Fraction.abs (equation.eval (fun axis => (anchorSample certificate tolerance).affine
      (cell.tetrahedronCoordinate index axis))) < tolerance := by
  let location := anchorSample certificate tolerance
  let point := fun axis => location.affine (cell.tetrahedronCoordinate index axis)
  have bound := certificate.lowerSample_residual center (center_mixed attempt) (attempt.residualDepth tolerance)
  dsimp only at bound
  rw [center_clock_width certificate, show (1 : Rational) ^ 2 = 1 by decide +kernel] at bound
  have changed : attempt.slope.magnitude ^ 2 * quarterRadius 1 (attempt.residualDepth tolerance) =
      quarterRadius (attempt.slope.magnitude ^ 2) (attempt.residualDepth tolerance) := by
    rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    ring1
  rw [changed] at bound
  have spans : quarterRadius (attempt.slope.magnitude ^ 2) (attempt.residualDepth tolerance) < tolerance ^ 2 := by
    unfold MixedAttempt.residualDepth
    exact firstQuarterBelow_accurate _ (Arithmetic.sq_nonneg_direct _) 0 _
      (Arithmetic.pow_pos_direct positive 2)
  change (spatialEval equation (location.position (cell.tetrahedronVertices index))) ^ 2 ≤ _ at bound
  rw [cell.tetrahedron_position_eq index location, spatialEval_coordinates equation point] at bound
  have paid := bound.trans_lt spans
  rw [← abs_sq_direct (equation.eval point)] at paid
  exact Bounds.Square.lt_of_sq_lt_sq_of_nonneg positive.le paid

variable (request : NeighborhoodScale equation outer)

set_option genInjectivity false in
/-- A checked graph anchor on the original barycentric tetrahedron, using one selected original derivative. -/
public structure Anchor (cell : Box) (index : Fin 6) where
  /-- The original tetrahedral coordinates of the finite sample. -/
  sample : Barycentric
  /-- The exact original coordinate selected for the graph normal. -/
  normal : Fin 3
  /-- The original wall clearance that pays the variational graph box. -/
  hasRoom : request.HasRoom (fun axis => sample.affine (cell.tetrahedronCoordinate index axis))
  /-- The chosen original derivative meets the common positive lower bound. -/
  slope : request.derivative ≤ Fraction.abs ((equation.coordinateDerivative normal).eval
      (fun axis => sample.affine (cell.tetrahedronCoordinate index axis)))
  /-- The original polynomial residual fits the common graph budget. -/
  residual : Fraction.abs (equation.eval (fun axis => sample.affine (cell.tetrahedronCoordinate index axis))) ≤
    request.residualBudget

  /-- The retained transverse depth, no smaller box than the guaranteed neighborhood. -/
  depth : Nat
  /-- The retained chart includes the base chart's transverse scale. -/
  depth_le : depth ≤ request.transverseDepth
  /-- The original verified patch at the selected depth. -/
  certificate : Patch equation
    (neighborhoodBox (request.inside_of_room hasRoom) (request.regular_of_margin slope) depth) normal
  /-- The certificate keeps the exact equation tests at the selected box. -/
  certificate_tests : certificate.tests = PatchTests.ofEquation equation
    (neighborhoodBox (request.inside_of_room hasRoom) (request.regular_of_margin slope) depth) normal

namespace Anchor

variable {request} (anchor : Anchor request cell index)

/-- Read the anchor's exact spatial position at its original tetrahedral coordinates. -/
@[expose] public def point (axis : Fin 3) : Rational :=
  anchor.sample.affine (cell.tetrahedronCoordinate index axis)

/-- The actual anchor belongs to its original cell. -/
public theorem inside_cell : cell.Contains anchor.point :=
  cell.tetrahedron_contains index anchor.sample

/-- The exact graph box generated at the retained transverse depth. -/
@[expose] public def box : Box :=
  neighborhoodBox (request.inside_of_room anchor.hasRoom) (request.regular_of_margin anchor.slope)
    anchor.depth

/-- The selected original graph neighborhood stays inside the enclosing polynomial box. -/
public theorem box_refines : anchor.box.Refines outer :=
  neighborhoodBox_refines (request.inside_of_room anchor.hasRoom)
    (request.regular_of_margin anchor.slope) anchor.depth

/-- Read the retained certified graph centered on this actual finite sample. -/
@[expose] public def patch : Patch equation anchor.box anchor.normal := anchor.certificate

/-- The original graph inspector certifies exactly the displayed sampled patch. -/
public theorem inspect_certifies :
    Patch.inspect equation anchor.box anchor.normal = .certified anchor.patch (by
      unfold Anchor.patch
      exact anchor.certificate_tests) :=
  Patch.inspect_certifies _ _

/-- The selected neighborhood still contains the guaranteed chart about the original anchor. -/
public theorem base_refines :
    (neighborhoodBox (request.inside_of_room anchor.hasRoom) (request.regular_of_margin anchor.slope)
      request.transverseDepth).Refines anchor.box :=
  neighborhoodBox_refines_of_depth_le (request.inside_of_room anchor.hasRoom)
    (request.regular_of_margin anchor.slope) anchor.depth_le

/-- Each point of the whole original cell is covered by this certified graph box at the paid width. -/
public theorem covers (widths : ∀ axis, (cell.axis axis).width ≤ request.radius) :
    cell.Refines anchor.box :=
  (request.covers_cell (request.inside_of_room anchor.hasRoom) (request.regular_of_margin anchor.slope)
    anchor.hasRoom anchor.slope anchor.inside_cell widths).trans anchor.base_refines

/-- Find the shallowest larger neighborhood certified by the original inspector.

The recursion tries the wider depths first and reuses the first successful
patch. The guaranteed neighborhood supplies the finite fallback.
-/
private def enlarge (saved : Anchor request cell index) :
    (remaining : Nat) → remaining ≤ request.transverseDepth → Anchor request cell index
  | 0, _ => saved
  | next + 1, within =>
    let depthLe := (Nat.le_succ next).trans within
    let earlier := enlarge saved next depthLe
    if earlier.depth < request.transverseDepth then earlier
    else
      let candidate := neighborhoodBox (request.inside_of_room saved.hasRoom)
        (request.regular_of_margin saved.slope) next
      match Patch.inspect equation candidate saved.normal with
      | .certified patch reads =>
        ⟨saved.sample, saved.normal, saved.hasRoom, saved.slope, saved.residual, next, depthLe, patch, reads⟩
      | .unresolvedSecant _ | .unresolvedFaces .. => saved

/-- The original retained chart contains a buffered neighborhood of its cell.

The displayed margin dilates both ends of every original interval.
The original anchor remains inside that enlarged box, so the same
checked graph coverage law applies with the enlarged widths.
-/
public theorem covers_near (saved : Anchor request cell index) {gap : Rational} (nonnegative : 0 ≤ gap)
    (widths : ∀ axis, (cell.axis axis).width + gap + gap ≤ request.radius)
    {point other : Fin 3 → Rational} (inside : cell.Contains point)
    (close : ∀ axis, Fraction.abs (other axis - point axis) ≤ gap) : saved.box.Contains other := by
  let outerCell : Box := ⟨fun axis =>
    let span := cell.axis axis
    ⟨span.lower - gap, span.upper + gap, by
      have first := Arithmetic.sub_le_sub_left_direct nonnegative span.lower
      rw [show span.lower - 0 = span.lower by ring1] at first
      have last := Arithmetic.add_le_add_direct (Basic.le_refl span.upper) nonnegative
      rw [add_zero] at last
      exact first.trans (span.valid.trans last)⟩⟩
  have extended {center query : Fin 3 → Rational} (contained : cell.Contains center)
      (paid : ∀ axis, Fraction.abs (query axis - center axis) ≤ gap) : outerCell.Contains query := by
    intro axis
    have forward := (Basic.le_max_left (query axis - center axis) (-(query axis - center axis))).trans (paid axis)
    have reverse := (Basic.le_max_right (query axis - center axis) (-(query axis - center axis))).trans (paid axis)
    have lower : -gap ≤ query axis - center axis := by
      have negated := Arithmetic.neg_le_neg_direct reverse
      rw [neg_neg] at negated
      exact negated
    change (cell.axis axis).lower - gap ≤ query axis ∧ query axis ≤ (cell.axis axis).upper + gap
    constructor
    · calc
        _ ≤ center axis - gap := Arithmetic.sub_le_sub_right_direct (contained axis).1 gap
        _ = center axis + -gap := by ring1
        _ ≤ center axis + (query axis - center axis) :=
          Arithmetic.add_le_add_direct (Basic.le_refl _) lower
        _ = _ := by ring1
    · calc
        _ = center axis + (query axis - center axis) := by ring1
        _ ≤ center axis + gap := Arithmetic.add_le_add_direct (Basic.le_refl _) forward
        _ ≤ _ := Arithmetic.add_le_add_right_direct (contained axis).2 gap
  have containsAnchor : outerCell.Contains saved.point := extended saved.inside_cell (fun axis => by
    rw [sub_self, show Fraction.abs (0 : Rational) = 0 by decide +kernel]
    exact nonnegative)
  have pays (axis : Fin 3) : (outerCell.axis axis).width ≤ request.radius := by
    have width : (outerCell.axis axis).width = (cell.axis axis).width + gap + gap := by
      change ((cell.axis axis).upper + gap) - ((cell.axis axis).lower - gap) = _
      unfold Interval.Bounds.width
      ring1
    rw [width]
    exact widths axis
  exact ((request.covers_cell (request.inside_of_room saved.hasRoom) (request.regular_of_margin saved.slope)
    saved.hasRoom saved.slope containsAnchor pays).trans saved.base_refines).contains (extended inside close)

end Anchor

/-- Select the first original derivative that pays the same pointwise regularity margin. -/
private def selectNormal (equation : Sparse Rational 3) (point : Fin 3 → Rational) (margin : Rational)
    (existsNormal : ∃ axis, margin ≤ Fraction.abs ((equation.coordinateDerivative axis).eval point)) :
    {axis : Fin 3 // margin ≤ Fraction.abs ((equation.coordinateDerivative axis).eval point)} := by
  let acceptable := fun axis : Fin 3 => margin ≤ Fraction.abs ((equation.coordinateDerivative axis).eval point)
  exact match Check.check (fun axis => ¬ acceptable axis) with
    | .valid missing => False.elim (by
      obtain ⟨axis, signed⟩ := existsNormal
      exact missing axis signed)
    | .invalid axis possible =>
      if signed : acceptable axis then ⟨axis, signed⟩ else False.elim (possible signed)

/-- The common residual request simultaneously pays the original wall, derivative and chart margins. -/
private def crossingBudget (request : NeighborhoodScale equation outer) (boundary : Rational) : Rational :=
  min (boundary / 2) (min request.derivative request.residualBudget)

/-- A positive boundary and common scales give a positive actual crossing budget. -/
private theorem crossingBudget_pos (request : NeighborhoodScale equation outer)
    {boundary : Rational} (positive : 0 < boundary) : 0 < crossingBudget request boundary :=
  Basic.lt_min (Field.div_pos_direct positive (by decide +kernel))
    (Basic.lt_min request.derivative_pos request.residualBudget_pos)

/-- Build an executable paid anchor from the actual admitted crossing in an original tetrahedron.

The usual finite clock depth selects the original tetrahedral sample.
Positive wall and pointwise regularity margins pay its room and derivative
selection. The graph retains the original sample even when the level
does not contain an exact rational zero in this tetrahedron.
-/
public def ofAdmitted (wallSecants : SecantRanges equation outer) {boundary derivative : Rational}
    (boundaryPositive : 0 < boundary) (derivativePositive : 0 < derivative)
    (excluded : ∀ axis upper point, (outer.face axis upper).Contains point →
      boundary ≤ Fraction.abs (equation.eval point))
    (regular : ∀ point, outer.Contains point →
      derivative ≤ Fraction.abs (equation.eval point) ∨
        ∃ axis, derivative ≤ Fraction.abs ((equation.coordinateDerivative axis).eval point))
    (refines : cell.Refines outer) {readings : VertexReadings equation cell index} {attempt : MixedAttempt readings}
    (certificate : attempt.Admitted) :
    Anchor (ofBoundary wallSecants boundaryPositive derivativePositive) cell index := by
  let request := ofBoundary wallSecants boundaryPositive derivativePositive
  let budget := crossingBudget request boundary
  let sample := anchorSample certificate budget
  let point := fun axis => sample.affine (cell.tetrahedronCoordinate index axis)
  have inside : outer.Contains point := refines.contains (cell.tetrahedron_contains index sample)
  have residual : Fraction.abs (equation.eval point) < budget :=
    anchorSample_residual certificate (crossingBudget_pos request boundaryPositive)
  have wall := residual.le.trans (Basic.min_le_left (boundary / 2) (min request.derivative request.residualBudget))
  have slopeLimit := residual.trans_le ((Basic.min_le_right _ _).trans
    (Basic.min_le_left request.derivative request.residualBudget))
  have chartLimit := residual.le.trans ((Basic.min_le_right _ _).trans
    (Basic.min_le_right request.derivative request.residualBudget))
  have direction : ∃ axis, request.derivative ≤ Fraction.abs ((equation.coordinateDerivative axis).eval point) := by
    have actual := regular point inside
    rw [← ofBoundary_derivative wallSecants boundaryPositive derivativePositive] at actual
    exact actual.resolve_left slopeLimit.2
  let normal := selectNormal equation point request.derivative direction
  have room := hasRoom_of_boundary wallSecants boundaryPositive derivativePositive excluded inside wall
  have inside := request.inside_of_room room
  have regular := request.regular_of_margin normal.property
  let chart := request.patch inside regular room normal.property chartLimit
  exact ⟨sample, normal.val, room, normal.property, chartLimit,
    request.transverseDepth, le_rfl, chart, request.patch_tests inside regular room normal.property chartLimit⟩

set_option genInjectivity false in
/-- A retained original tetrahedron has a whole-cell graph or its original signed exclusion. -/
public inductive CellCover (request : NeighborhoodScale equation outer)
    (inspection : Inspection equation cell index) where
  /-- The original cache excludes every point below its positive clearance. -/
  | excluded (positive : 0 < inspection.clearance)
      (bound : ∀ weights : Barycentric, inspection.clearance ≤ Fraction.abs
        (spatialEval equation (weights.position (cell.tetrahedronVertices index))))
  /-- The graph anchors on the original admitted crossing and carries the complete cell. -/
  | covered (anchor : Anchor request cell index) (covers : cell.Refines anchor.box)

/-- A retained graph anchor paired with the coverage of its entire original tetrahedral cell. -/
public abbrev CellChart (request : NeighborhoodScale equation outer) (cell : Box) (index : Fin 6) :=
  {anchor : Anchor request cell index // cell.Refines anchor.box}

/-- A signed exclusion cannot also certify a crossing in the same original tetrahedron. -/
private theorem noCrossing_of_exclusion {inspection : Inspection equation cell index} {point : Barycentric}
    (positive : 0 < inspection.clearance)
    (separation : ∀ weights : Barycentric, inspection.clearance ≤ Fraction.abs
      (spatialEval equation (weights.position (cell.tetrahedronVertices index))))
    (crossing : inspection.CrossingAt point) : False := by
  let observation := anchorSample crossing.admitted inspection.clearance
  have small := anchorSample_residual crossing.admitted positive
  have outside := separation observation
  let coordinates := fun axis => observation.affine (cell.tetrahedronCoordinate index axis)
  rw [cell.tetrahedron_position_eq index observation,
    spatialEval_coordinates equation coordinates] at outside
  exact small.2 outside

/-- Read the graph of an actual admitted crossing from its original cell cover.

The excluded branch is impossible because a finite observation of this
admitted crossing has residual strictly below the claimed exclusion.
The retained graph anchor and box coverage are read without rebuilding them.
-/
public def CellCover.chartOfCrossing {request : NeighborhoodScale equation outer}
    {inspection : Inspection equation cell index} {point : Barycentric}
    (covered : CellCover request inspection) (crossing : inspection.CrossingAt point) :
    CellChart request cell index := by
  match covered with
  | .covered anchor inside => exact ⟨anchor, inside⟩
  | .excluded positive separation => exact (noCrossing_of_exclusion positive separation crossing).elim

/-- Read the actual common endpoint clearance of the retained whole-cell graph.

The unit initial bound for a signed exclusion has no geometric
constraint, since that original cell supplies no chart.
-/
public def CellCover.refinementClearance {request : NeighborhoodScale equation outer}
    {inspection : Inspection equation cell index} (covered : CellCover request inspection) : Rational :=
  match covered with
  | .excluded .. => 1
  | .covered anchor _ => cell.refinementClearance anchor.box

/-- Every retained whole-cell cover has nonnegative clearance. -/
public theorem CellCover.refinementClearance_nonneg {request : NeighborhoodScale equation outer}
    {inspection : Inspection equation cell index} (covered : CellCover request inspection) :
    0 ≤ covered.refinementClearance := by
  cases covered with
  | excluded _ _ =>
    change (0 : Rational) ≤ 1
    decide +kernel
  | covered _ contained => exact Box.refinementClearance_nonneg contained

/-- Reading below the common widths pays the actual endpoint clearance of any retained cell cover. -/
public theorem CellCover.clearance_paid {scale : NeighborhoodScale equation outer}
    {inspection : Inspection equation cell index} (saved : CellCover scale inspection)
    {gap : Rational} (nonnegative : 0 ≤ gap) (excluded : gap ≤ 1)
    (widths : ∀ axis, (cell.axis axis).width + gap + gap ≤ scale.radius) :
    gap ≤ saved.refinementClearance := by
  cases saved with
  | excluded _ _ => exact excluded
  | covered chart _ =>
    apply Box.le_refinementClearance_iff.mpr
    intro point inside
    apply Box.le_clearance
    intro axis
    have below := chart.covers_near nonnegative widths inside (other := fun direction => point direction - gap)
      (fun direction => by
        rw [show point direction - gap - point direction = -gap by ring1,
          Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_of_nonnegative nonnegative])
    have above := chart.covers_near nonnegative widths inside (other := fun direction => point direction + gap)
      (fun direction => by
        rw [show point direction + gap - point direction = gap by ring1,
          Bounds.Abs.abs_of_nonnegative nonnegative])
    have lower := Arithmetic.sub_le_sub_left_direct (below axis).1 (point axis)
    have upper := Arithmetic.sub_le_sub_right_direct (above axis).2 (point axis)
    rw [show point axis - (point axis - gap) = gap by ring1] at lower
    rw [show point axis + gap - point axis = gap by ring1] at upper
    exact Basic.le_min lower upper

/-- For a crossing, the clearance belongs to the same original graph returned by the chart lookup. -/
public theorem CellCover.refinementClearance_chartOfCrossing {request : NeighborhoodScale equation outer}
    {inspection : Inspection equation cell index} {point : Barycentric}
    (covered : CellCover request inspection) (crossing : inspection.CrossingAt point) :
    covered.refinementClearance = cell.refinementClearance (covered.chartOfCrossing crossing).val.box := by
  cases covered with
  | excluded positive separation => exact (noCrossing_of_exclusion positive separation crossing).elim
  | covered _ _ => rfl

/-- An original mixed inspection needs a covering graph for its admitted crossing. -/
@[expose] public def NeedsChart (inspection : Inspection equation cell index) : Prop :=
  match inspection with
  | .mixed .. => True
  | _ => False

/-- Read whether a graph is needed from the original inspection's exact decision. -/
public instance needsChartDecidable (inspection : Inspection equation cell index) :
    Decidable (NeedsChart inspection) := by
  unfold NeedsChart
  cases inspection <;> infer_instance

/-- Cover a resolved original tetrahedron without searching for an exact zero.

Single-sign tetrahedra retain their original exclusion margin. A mixed
tetrahedron uses its original finite crossing and the common enclosure
depth. The radius hypothesis concerns the widths of this same cell.
-/
public def coverCellIfNeeded (wallSecants : SecantRanges equation outer) {boundary derivative : Rational}
    (boundaryPositive : 0 < boundary) (derivativePositive : 0 < derivative)
    (excluded : ∀ axis upper point, (outer.face axis upper).Contains point →
      boundary ≤ Fraction.abs (equation.eval point))
    (regular : ∀ point, outer.Contains point →
      derivative ≤ Fraction.abs (equation.eval point) ∨
        ∃ axis, derivative ≤ Fraction.abs ((equation.coordinateDerivative axis).eval point))
    (refines : cell.Refines outer) (inspection : Inspection equation cell index) (ready : inspection.Resolved)
    (widths : NeedsChart inspection →
      ∀ axis, (cell.axis axis).width ≤ (ofBoundary wallSecants boundaryPositive derivativePositive).radius) :
    CellCover (ofBoundary wallSecants boundaryPositive derivativePositive) inspection := by
  cases inspection with
  | gridZero _ _ _ => exact ready.elim
  | oneSide readings side nonzero same range =>
    let original := Inspection.oneSide readings side nonzero same range
    apply CellCover.excluded (original.clearance_pos ready)
    intro point
    apply Arithmetic.le_of_not_gt_direct
    intro small
    let crossing := original.locateCrossing ready point small
    let isMixed : Inspection equation cell index → Bool
      | .mixed _ _ => true
      | _ => false
    have impossible : false = true := congrArg isMixed crossing.original
    cases impossible
  | mixed _ attempt =>
    let anchor := ofAdmitted wallSecants boundaryPositive derivativePositive excluded regular refines ready
    exact .covered anchor (anchor.covers (widths True.intro))

/-- Cover a resolved cell whose widths already pay the common radius. -/
public def coverCell (wallSecants : SecantRanges equation outer) {boundary derivative : Rational}
    (boundaryPositive : 0 < boundary) (derivativePositive : 0 < derivative)
    (excluded : ∀ axis upper point, (outer.face axis upper).Contains point →
      boundary ≤ Fraction.abs (equation.eval point))
    (regular : ∀ point, outer.Contains point →
      derivative ≤ Fraction.abs (equation.eval point) ∨
        ∃ axis, derivative ≤ Fraction.abs ((equation.coordinateDerivative axis).eval point))
    (refines : cell.Refines outer)
    (widths : ∀ axis, (cell.axis axis).width ≤ (ofBoundary wallSecants boundaryPositive derivativePositive).radius)
    (inspection : Inspection equation cell index) (ready : inspection.Resolved) :
    CellCover (ofBoundary wallSecants boundaryPositive derivativePositive) inspection :=
  coverCellIfNeeded wallSecants boundaryPositive derivativePositive excluded regular
    refines inspection ready (fun _ => widths)

set_option genInjectivity false in
/-- The result of checking the exact chart endpoints of one original resolved section. -/
public inductive CellCover.Attempt (request : NeighborhoodScale equation outer)
    (inspection : Inspection equation cell index) where
  /-- The original resolved section has its signed exclusion or whole-cell chart. -/
  | covered (result : CellCover request inspection)
  /-- The retained original chart fails to cover the source interval on this axis. -/
  | tooWide (anchor : Anchor request cell index) (mixed : NeedsChart inspection) (axis : Fin 3)
      (failed : ¬ (cell.axis axis).Refines (anchor.box.axis axis))

namespace CellCover.Attempt

/-- Read whether the original whole-cell check was accepted. -/
@[expose] public def Ready {inspection : Inspection equation cell index} {request : NeighborhoodScale equation outer} :
    CellCover.Attempt request inspection → Prop
  | .covered _ => True
  | .tooWide .. => False

/-- Decide acceptance from the retained exact chart or obstruction. -/
public instance {inspection : Inspection equation cell index} {request : NeighborhoodScale equation outer}
    (attempt : CellCover.Attempt request inspection) : Decidable attempt.Ready := by
  cases attempt <;> unfold Ready <;> infer_instance

/-- Read the original accepted cell coverage without rerunning endpoint tests. -/
public def result {inspection : Inspection equation cell index} {request : NeighborhoodScale equation outer} :
    (attempt : CellCover.Attempt request inspection) → attempt.Ready → CellCover request inspection
  | .covered coverage, _ => coverage
  | .tooWide .., ready => ready.elim

end CellCover.Attempt

/-- Inspect the whole cell against the actual enlarged checked neighborhood of its original crossing.

Cells may be covered even when their width exceeds the uniform sufficient
radius. A failed cell retains its actual chart and the exact endpoint test
that stopped it. Single-sign cells keep the original exclusion proof.
-/
public def inspectCell (wallSecants : SecantRanges equation outer) {boundary derivative : Rational}
    (boundaryPositive : 0 < boundary) (derivativePositive : 0 < derivative)
    (excluded : ∀ axis upper point, (outer.face axis upper).Contains point →
      boundary ≤ Fraction.abs (equation.eval point))
    (regular : ∀ point, outer.Contains point →
      derivative ≤ Fraction.abs (equation.eval point) ∨
        ∃ axis, derivative ≤ Fraction.abs ((equation.coordinateDerivative axis).eval point))
    (refines : cell.Refines outer) (inspection : Inspection equation cell index) (ready : inspection.Resolved) :
    CellCover.Attempt (ofBoundary wallSecants boundaryPositive derivativePositive) inspection := by
  cases inspection with
  | gridZero _ _ _ => exact ready.elim
  | oneSide readings side nonzero same range =>
    exact .covered (coverCellIfNeeded wallSecants boundaryPositive derivativePositive excluded regular
      refines (.oneSide readings side nonzero same range) ready (fun missing => missing.elim))
  | mixed _ attempt =>
    let guaranteed := ofAdmitted wallSecants boundaryPositive derivativePositive excluded regular refines ready
    let anchor := guaranteed.enlarge (ofBoundary wallSecants boundaryPositive derivativePositive).transverseDepth le_rfl
    exact match Check.check (fun axis => (cell.axis axis).Refines (anchor.box.axis axis)) with
    | .valid contained => .covered (.covered anchor contained)
    | .invalid axis failed => .tooWide anchor True.intro axis failed

/-- The exact signed exclusion, accepted chart or endpoint obstruction at every original section index. -/
public abbrev PartitionAttempt (request : NeighborhoodScale equation outer) {partition : outer.Partition}
    (sections : SectionVolume equation partition) :=
  DependentVector fun leaf : Fin partition.leaves.length =>
    DependentVector fun index : Fin 6 => CellCover.Attempt request ((sections.get leaf).get index)

/-- The exact finite graph or exclusion outcomes at all original section indices. -/
public abbrev PartitionCover (request : NeighborhoodScale equation outer) {partition : outer.Partition}
    (sections : SectionVolume equation partition) :=
  DependentVector fun leaf : Fin partition.leaves.length =>
    DependentVector fun index : Fin 6 => CellCover request ((sections.get leaf).get index)

/-- Cover the original partition, charging the common radius only at admitted mixed tetrahedra. -/
public def coverPartitionIfNeeded (wallSecants : SecantRanges equation outer) {boundary derivative : Rational}
    (boundaryPositive : 0 < boundary) (derivativePositive : 0 < derivative)
    (excluded : ∀ axis upper point, (outer.face axis upper).Contains point →
      boundary ≤ Fraction.abs (equation.eval point))
    (regular : ∀ point, outer.Contains point →
      derivative ≤ Fraction.abs (equation.eval point) ∨
        ∃ axis, derivative ≤ Fraction.abs ((equation.coordinateDerivative axis).eval point))
    {partition : outer.Partition} (sections : SectionVolume equation partition)
    (resolved : ∀ leaf, sections.LeafResolved leaf)
    (widths : ∀ (leaf : Fin partition.leaves.length) (index : Fin 6),
      NeedsChart ((sections.get leaf).get index) → ∀ axis,
      ((partition.leaves.get leaf).axis axis).width ≤
        (ofBoundary wallSecants boundaryPositive derivativePositive).radius) :
    PartitionCover (ofBoundary wallSecants boundaryPositive derivativePositive) sections :=
  DependentVector.ofFn fun leaf => DependentVector.ofFn fun index =>
    coverCellIfNeeded wallSecants boundaryPositive derivativePositive excluded regular
      (partition.leaf_refines (List.get_mem partition.leaves leaf))
      ((sections.get leaf).get index) (resolved leaf index) (widths leaf index)

/-- Cover the complete admitted original partition relative to the same wall, regularity and width scales. -/
public def coverPartition (wallSecants : SecantRanges equation outer) {boundary derivative : Rational}
    (boundaryPositive : 0 < boundary) (derivativePositive : 0 < derivative)
    (excluded : ∀ axis upper point, (outer.face axis upper).Contains point →
      boundary ≤ Fraction.abs (equation.eval point))
    (regular : ∀ point, outer.Contains point →
      derivative ≤ Fraction.abs (equation.eval point) ∨
        ∃ axis, derivative ≤ Fraction.abs ((equation.coordinateDerivative axis).eval point))
    {partition : outer.Partition} (sections : SectionVolume equation partition)
    (resolved : ∀ leaf, sections.LeafResolved leaf)
    (widths : ∀ leaf : Fin partition.leaves.length, ∀ axis,
      ((partition.leaves.get leaf).axis axis).width ≤
        (ofBoundary wallSecants boundaryPositive derivativePositive).radius) :
    PartitionCover (ofBoundary wallSecants boundaryPositive derivativePositive) sections :=
  coverPartitionIfNeeded wallSecants boundaryPositive derivativePositive excluded regular
    sections resolved (fun leaf _ _ => widths leaf)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.NeighborhoodScale
