module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Budget
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Components
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment.Comparison
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Projection
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Bisection.Bracket
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.List.Maximum
import Purelib.Polynomial.Multivariate.Evaluation

/-! # Executable return comparisons from every rational point of an original implicit face -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.Transition

open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat
open List.Maximum (nonnegativeMaximum le_nonnegativeMaximum_of_mem)
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)
open SectionVolume (ObservationComparison)

variable {box : Box} {leftInput rightInput : SectionInput box} {equation : Sparse Rational 3}
  {left : Prepared leftInput equation} {right : Prepared rightInput equation}
  {leftProposal : MeshProposal left.flat.source} {rightProposal : MeshProposal right.flat.source}
  {index : Fin left.flat.faceCount} {weights : Fin 3 → Rational}
  {saved : SecantRanges equation box} {requestedGap : Rational}

/-- Once a quarter of the original clearance is paid, the result is strictly below that clearance. -/
private theorem quarter_lt_self {margin : Rational} (positive : 0 < margin) :
    margin / 4 < margin :=
  (Field.div_le_div_of_nonneg_left_direct positive.le
    (by decide +kernel : (0 : Rational) < 2) (by decide +kernel : (2 : Rational) ≤ 4)).trans_lt
    (Field.half_lt_self positive)

set_option genInjectivity false in
/-- The actual two finite transitions and comparison starting at an arbitrary original source face point.

The first sample also locates in its own mesh with the original exact
linear position. Both cached brackets, the ambient segment split and
its rates are retained. No original rational root is selected.
-/
public structure ResolvedRoundTrip (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (seed : FaceLift left index weights) (budget : ReturnBudget left right saved requestedGap) where
  /-- The depth computed for the original source bracket. -/
  forwardDepth : Nat
  /-- The retained forward observation and its target projection. -/
  forward : Transition leftMesh rightMesh seed forwardDepth
  /-- The depth computed for the actual target bracket. -/
  returnDepth : Nat
  /-- The retained return observation and its source projection. -/
  returned : Transition rightMesh leftMesh forward.target.lift returnDepth
  /-- The first observation located in the original source mesh. -/
  origin : LocatedFace left forward.sample.point
  /-- The source location preserves the original lifted linear position. -/
  origin_eq : left.linearPosition origin.index origin.coordinates.val = left.linearPosition index weights
  /-- The actual first and return observations fit the common physical displacement. -/
  close : ∀ axis, ratAbs (returned.sample.point axis - forward.sample.point axis) ≤ budget.gap
  /-- The original segment comparison uses those same observations and the first cached residual. -/
  comparison : ObservationComparison left.clearance saved
    ⟨forward.sample.bracket.lowerValue, forward.sample.value_eq⟩ origin.original returned.target.original
  /-- The compared segment spends at most half the original source clearance. -/
  halfPaid : comparison.residual.bound ≤ left.clearance.margin / 2

namespace ReturnBudget

/-- The original coordinate-gap allowance is positive on the proper prepared box. -/
public theorem gap_pos (budget : ReturnBudget left right saved requestedGap) : 0 < budget.gap := by
  have clocks : 0 < budget.clockWidth + budget.clockWidth :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct budget.clockWidth_pos.le budget.clockWidth_pos
  exact (Arithmetic.mul_pos_direct clocks (Interval.Bounds.width_pos (left.proper 0))).trans_le
    (budget.spatial_paid 0)

/-- The original location and its refined fiber sample pay the common coordinate-gap allowance.

The location uses the target partition of the budget. The same cached
ambient value pays the distance to the original root clock, and the
actual retained bracket width pays the remaining displacement.
-/
public theorem sampleGap_le (budget : ReturnBudget left right saved requestedGap) {point : Fin 3 → Rational}
    (location : LocatedFace right point) (value : {read : Rational // read = equation.eval point})
    (small : ratAbs value.val ≤ budget.residual) {depth : Nat}
    (sample : location.lift.CrossingSample depth) (width : sample.bracket.interval.width ≤ budget.clockWidth)
    (axis : Fin 3) : ratAbs (sample.point axis - point axis) ≤ budget.gap := by
  let floor := location.original.attempt.clockFloor
  have floorLe : right.sections.clockFloor ≤ floor := location.original.clockFloor_ge
  have floorPos : 0 < floor := (right.sections.clockFloor_pos right.sectionsReady).trans_le floorLe
  have clockGap : ratAbs value.val / floor ≤ budget.clockWidth :=
    (Field.div_le_iff_pos floorPos).mpr ((small.trans budget.clock_paid).trans
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct floorLe budget.clockWidth_pos.le).trans_eq (mul_comm _ _)))
  let leaf := rightInput.partition.leaves.get location.original.leaf
  have contains := rightInput.partition.leaf_refines (List.getElem_mem location.original.leaf.isLt)
  have pairedNonneg : 0 ≤ budget.clockWidth + budget.clockWidth :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct budget.clockWidth_pos.le budget.clockWidth_pos.le)
  have sameValue : ratAbs (equation.eval point) ≤ ratAbs value.val :=
    (congrArg ratAbs value.property.symm).le
  have gap := location.sample_gap (ratAbs value.val) sameValue depth axis
  have sameBracket := (location.refined_bracket_agrees depth).1.trans
    (congrArg Bracket.interval sample.bracket_eq).symm
  dsimp only at gap sameBracket
  rw [← sample.sample_eq axis, sameBracket, Bounds.Abs.abs_sub_comm_direct] at gap
  have localWidth : (leaf.axis axis).width ≤ (box.axis axis).width :=
    Arithmetic.sub_le_sub_direct (contains axis).2 (contains axis).1
  exact gap.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.add_le_add_direct width clockGap) (leaf.axis axis).width_nonneg).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct localWidth pairedNonneg).trans (budget.spatial_paid axis)))

/-- Compute the original quantitative round trip above the specified source and target depths.

The return depth uses the actual target face of the forward observation.
Increasing either depth preserves the budget for the original displacement
and the whole joining segment.
-/
public def roundTripAtLeast (budget : ReturnBudget left right saved requestedGap)
    (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (seed : FaceLift left index weights) (forwardFloor : Nat) (returnFloor : Fin right.flat.faceCount → Nat) :
    {trip : ResolvedRoundTrip leftMesh rightMesh seed budget //
      forwardFloor ≤ trip.forwardDepth ∧ returnFloor trip.forward.target.index ≤ trip.returnDepth} := by
  let depth := Nat.max (seed.residualDepth budget.residual) forwardFloor
  let first := seed.crossingSample depth
  have small := first.residual_lt budget.residual_pos (Purelib.Data.Nat.Order.le_max_left _ _)
  have own : ratAbs first.bracket.lowerValue < left.clearance.margin :=
    (small.trans_le budget.source_paid).trans (quarter_lt_self left.clearance.positive)
  have target : ratAbs first.bracket.lowerValue < right.clearance.margin :=
    (small.trans_le budget.target_paid).trans (Field.half_lt_self right.clearance.positive)
  let origin := left.locateNearFace first.point first.inside (first.value_eq ▸ own)
  let forward := seed.transitionOfSample leftMesh rightMesh first target
  let returnSeed := forward.target.lift
  let budgetDepth := Nat.max (returnSeed.residualDepth left.clearance.margin) (bracketDepth budget.clockWidth)
  let returnDepth := Nat.max budgetDepth (returnFloor forward.target.index)
  let last := returnSeed.crossingSample returnDepth
  have budgetSufficient : budgetDepth ≤ returnDepth := Purelib.Data.Nat.Order.le_max_left _ _
  have returns : ratAbs last.bracket.lowerValue < left.clearance.margin :=
    last.residual_lt left.clearance.positive ((Purelib.Data.Nat.Order.le_max_left _ _).trans budgetSufficient)
  let returned := returnSeed.transitionOfSample rightMesh leftMesh last returns
  have width := last.width_lt budget.clockWidth_pos ((Purelib.Data.Nat.Order.le_max_right _ _).trans budgetSufficient)
  have close (axis : Fin 3) : ratAbs (last.point axis - first.point axis) ≤ budget.gap :=
    budget.sampleGap_le forward.target ⟨first.bracket.lowerValue, first.value_eq⟩ small.le last width.le axis
  let residual := saved.segmentResidual first.inside last.inside ⟨first.bracket.lowerValue, first.value_eq⟩
  have halfPaid : residual.bound ≤ left.clearance.margin / 2 :=
    residual.bound_eq.trans_le (budget.segmentAllowance_le _ _ _ small.le close)
  have covered := halfPaid.trans_lt (Field.half_lt_self left.clearance.positive)
  let comparison := ObservationComparison.ofResidual left.sectionsReady left.proper left.clearance left.checkedFaces
    origin.original returned.target.original residual covered
  have retained := ObservationComparison.ofResidual_residual left.sectionsReady left.proper left.clearance
    left.checkedFaces origin.original returned.target.original residual covered
  let trip : ResolvedRoundTrip leftMesh rightMesh seed budget :=
    ⟨depth, forward, returnDepth, returned, origin, first.locateNearFace_linearPosition own,
      close, comparison, (congrArg SecantRanges.SegmentResidual.bound retained).trans_le halfPaid⟩
  exact ⟨trip, Purelib.Data.Nat.Order.le_max_right _ _, Purelib.Data.Nat.Order.le_max_right _ _⟩

/-- Use the common budget's sufficient depths for the original quantitative round trip. -/
public def roundTrip (budget : ReturnBudget left right saved requestedGap)
    (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (seed : FaceLift left index weights) : ResolvedRoundTrip leftMesh rightMesh seed budget :=
  (budget.roundTripAtLeast leftMesh rightMesh seed 0 (fun _ => 0)).val

end ReturnBudget

namespace ResolvedRoundTrip

variable {leftMesh : SectionMesh leftProposal} {rightMesh : SectionMesh rightProposal}
  {seed : FaceLift left index weights} {budget : ReturnBudget left right saved requestedGap}

/-- The returned location stays in the source face's original checked component.

The actual forward observation begins in that component. The original
segment comparison pays clearance at every intermediate point, and
the segment's ordered tetrahedral pieces connect the return location.
-/
public theorem component_eq (trip : ResolvedRoundTrip leftMesh rightMesh seed budget)
    (partition : ComponentPartition leftMesh.manifold.incidence) :
    partition.root index = partition.root trip.returned.target.index := by
  let first := trip.forward.sample
  let last := trip.returned.sample
  have start (axis : Fin 3) : first.point axis = Box.segmentPoint first.point last.point 0 axis := by
    change first.point axis = first.point axis + (last.point axis - first.point axis) * 0
    ring1
  have value_eq : first.bracket.lowerValue = equation.eval (Box.segmentPoint first.point last.point 0) :=
    first.value_eq.trans (equation.eval_congr _ _ start)
  have unit : (0 : Rational) ≤ 1 := by decide +kernel
  have small : ratAbs first.bracket.lowerValue < left.clearance.margin :=
    (congrArg ratAbs value_eq).trans_le
      (trip.comparison.residual.covers 0 le_rfl unit) |>.trans_lt trip.comparison.covered
  exact (first.component_eq leftMesh partition trip.origin small).trans
    (component_eq_of_covered_segment leftMesh partition trip.origin trip.returned.target trip.comparison)

/-- The actual returned linear point and original linear point obey the retained source segment rates. -/
public theorem projectedDistance (trip : ResolvedRoundTrip leftMesh rightMesh seed budget) (axis : Fin 3) :
    ratAbs (spatialCoordinate (left.linearPosition index weights) axis -
      spatialCoordinate (left.linearPosition trip.returned.target.index trip.returned.target.coordinates.val) axis) ≤
        trip.comparison.rates.get axis := by
  rw [← trip.origin_eq, trip.origin.linearCoordinate_eq, trip.returned.target.linearCoordinate_eq]
  exact trip.comparison.distance axis

end ResolvedRoundTrip

/-- Compute one positive projection rate ceiling for all three original source coordinates. -/
public def projectionRateCap (left : Prepared leftInput equation) : Rational :=
  max 1 (nonnegativeMaximum (List.ofFn (fun axis : Fin 3 => left.sections.projectionGapRate left.clearance axis)))

/-- The shared ceiling is separated from zero. -/
private theorem projectionRateCap_pos (left : Prepared leftInput equation) : 0 < projectionRateCap left :=
  (show (0 : Rational) < 1 by decide +kernel).trans_le (Basic.le_max_left _ _)

/-- Every original uniform source coordinate rate is at most the common ceiling. -/
private theorem le_projectionRateCap (left : Prepared leftInput equation) (axis : Fin 3) :
    left.sections.projectionGapRate left.clearance axis ≤ projectionRateCap left :=
  (le_nonnegativeMaximum_of_mem (mem_ofFn.mpr ⟨axis, rfl⟩)).trans (Basic.le_max_right _ _)

/-- Compute a common sampling budget for every rational point of every original source face.

The request is the desired error in each projected linear coordinate.
The uniform source rates convert it to a physical motion allowance.
-/
public def ReturnBudget.forProjection (left : Prepared leftInput equation) (right : Prepared rightInput equation)
    (saved : SecantRanges equation box) (accuracy : Rational) (positive : 0 < accuracy) :
    ReturnBudget left right saved (accuracy / projectionRateCap left) :=
  ReturnBudget.prepare left right saved _ (Field.div_pos_direct positive (projectionRateCap_pos left))

/-- A retained covered segment pays the requested gap in the actual endpoint projections.

The comparison retains the original endpoint locations and their split.
The same budget bounds its actual residual and ambient displacements.
-/
public theorem ReturnBudget.projectedCoordinateGap_le {accuracy : Rational}
    (budget : ReturnBudget left right saved (accuracy / projectionRateCap left))
    {first last : Fin 3 → Rational} {value : {read : Rational // read = equation.eval first}}
    (start : LocatedFace left first) (finish : LocatedFace left last)
    (comparison : ObservationComparison left.clearance saved value start.original finish.original)
    (halfPaid : comparison.residual.bound ≤ left.clearance.margin / 2)
    (close : ∀ axis, ratAbs (last axis - first axis) ≤ budget.gap) (axis : Fin 3) :
    ratAbs (spatialCoordinate (left.linearPosition start.index start.coordinates.val) axis -
      spatialCoordinate (left.linearPosition finish.index finish.coordinates.val) axis) ≤ accuracy := by
  have rate := left.sections.segmentProjectionRate_le_gapRate_mul left.sectionsReady left.proper left.clearance
    comparison.split comparison.residual.bound halfPaid budget.gap budget.gap_pos.le close axis
  rw [← comparison.rates_eq axis] at rate
  rw [start.linearCoordinate_eq, finish.linearCoordinate_eq]
  calc
    _ ≤ left.sections.projectionGapRate left.clearance axis * budget.gap :=
      (comparison.distance axis).trans rate
    _ ≤ projectionRateCap left * budget.gap :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct (le_projectionRateCap left axis) budget.gap_pos.le
    _ ≤ projectionRateCap left * (accuracy / projectionRateCap left) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct budget.gap_le (projectionRateCap_pos left).le
    _ = accuracy := (mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne _ _ (projectionRateCap_pos left).ne')

/-- Every retained round trip at this common budget pays the requested error in original linear coordinates. -/
public theorem ResolvedRoundTrip.projectedDistance_le
    {leftMesh : SectionMesh leftProposal} {rightMesh : SectionMesh rightProposal}
    {seed : FaceLift left index weights} {accuracy : Rational}
    {budget : ReturnBudget left right saved (accuracy / projectionRateCap left)}
    (trip : ResolvedRoundTrip leftMesh rightMesh seed budget) (axis : Fin 3) :
    ratAbs (spatialCoordinate (left.linearPosition index weights) axis -
      spatialCoordinate (left.linearPosition trip.returned.target.index trip.returned.target.coordinates.val) axis) ≤
        accuracy := by
  rw [← trip.origin_eq]
  exact budget.projectedCoordinateGap_le trip.origin trip.returned.target trip.comparison trip.halfPaid trip.close axis

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.Transition
