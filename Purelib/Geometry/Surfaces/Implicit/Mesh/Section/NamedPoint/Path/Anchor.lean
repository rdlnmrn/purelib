module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Path
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Budget
import Purelib.Data.Fin.Cases
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.SmallWidth
import Purelib.Geometry.Space.Box.Tetrahedra.Segment
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Resolution
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Projection
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Continuity
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Lift
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment.Comparison
import Purelib.Tactic.Ring

/-! # A checked segment collar joining a productive level-set point to a rational observation -/

namespace Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path

open Purelib.Data.Fin.Cases (three)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative abs_sub_comm_direct)
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open SmallWidth (shrinkingWidth shrinkingWidth_pos coefficient_mul_shrinkingWidth_lt)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open SectionInput.Prepared
open FaceLift.Transition (ReturnBudget)
open SectionVolume (ObservationComparison)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}

/-- One common nonnegative rate for the three exact projected Cartesian coordinates. -/
public def projectionCap (prepared : SectionInput.Prepared input equation) : Rational :=
  let rate := prepared.sections.projectionGapRate prepared.clearance
  max (rate 0) (max (rate 1) (rate 2))

/-- The common projection rate bounds each actual coordinate's rate. -/
public theorem projectionRate_le_cap (prepared : SectionInput.Prepared input equation) (axis : Fin 3) :
    prepared.sections.projectionGapRate prepared.clearance axis ≤ projectionCap prepared := by
  unfold projectionCap
  rcases three axis with rfl | rfl | rfl
  · exact Basic.le_max_left _ _
  · exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  · exact (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)

/-- The common projection rate is nonnegative. -/
public theorem projectionCap_nonneg (prepared : SectionInput.Prepared input equation) :
    0 ≤ projectionCap prepared :=
  (prepared.sections.projectionGapRate_nonneg prepared.clearance 0).trans (projectionRate_le_cap prepared 0)

set_option genInjectivity false in
/-- A retained rational anchor and a paid collar for the later original named samples.

Every later sample stays within half the displacement budget of that
same actual observation. Its residual and a smaller affine displacement
budget pay projection and lift across the checked tetrahedra.
-/
public structure Anchor (prepared : SectionInput.Prepared input equation) (saved : SecantRanges equation box)
    (point : PointApproximation box equation) where
  /-- The requested upper bound used to compute the same retained return budget. -/
  requested : Rational
  /-- The actual original section's clearance, secant and clock budgets. -/
  budget : ReturnBudget prepared prepared saved requested
  /-- The original point stage used as the rational center. -/
  depth : Nat
  /-- The center's genuine residual pays half the original return allowance. -/
  residual : ratAbs (point.residual depth) ≤ budget.residual * (1 / 2)
  /-- Every later true sample stays within half the common coordinate allowance. -/
  tail : ∀ stage axis, ratAbs (point.sample (depth + stage) axis - point.sample depth axis) ≤ budget.gap * (1 / 2)
  /-- The original collar leaves enough room to compare the two exact fiber projections. -/
  affinePaid : (prepared.sections.affineGapRate * projectionCap prepared) * budget.gap ≤ prepared.clearance.margin / 2

namespace Anchor

variable {prepared : SectionInput.Prepared input equation} {saved : SecantRanges equation box}
  {point : PointApproximation box equation}

/-- Construct a rational anchor at or beyond the supplied original finite floor.

The finite depth selectors pay the original residual and all Cartesian
displacements with room for the projected fiber motion. No face is
selected by a limit membership test.
-/
public def prepare (prepared : SectionInput.Prepared input equation) (saved : SecantRanges equation box)
    (point : PointApproximation box equation) (floor : Nat) : { anchor : Anchor prepared saved point //
      floor ≤ anchor.depth } := by
  let factor := prepared.sections.affineGapRate * projectionCap prepared
  have factorNonneg : 0 ≤ factor := Arithmetic.mul_nonneg_direct prepared.sections.affineGapRate_nonneg
    (projectionCap_nonneg prepared)
  have halfPositive := Field.div_pos_direct prepared.clearance.positive (by decide +kernel : (0 : Rational) < 2)
  let request := shrinkingWidth factor (prepared.clearance.margin / 2)
  let requestedPositive := shrinkingWidth_pos factorNonneg halfPositive
  let budget := ReturnBudget.prepare prepared prepared saved request requestedPositive
  have half : (0 : Rational) < 1 / 2 := by decide +kernel
  let residual := point.residualDepth (budget.residual * (1 / 2))
  let displacement := point.displacementDepth (budget.gap * (1 / 2))
  let depth := max floor (max residual displacement)
  have residualReached : residual ≤ depth := (Purelib.Data.Nat.Order.le_max_left _ _).trans
    (Purelib.Data.Nat.Order.le_max_right _ _)
  have displacementReached : displacement ≤ depth := (Purelib.Data.Nat.Order.le_max_right _ _).trans
    (Purelib.Data.Nat.Order.le_max_right _ _)
  refine ⟨⟨request, budget, depth, ?_, ?_, ?_⟩, Purelib.Data.Nat.Order.le_max_left _ _⟩
  · exact (point.residual_lt (Arithmetic.mul_pos_direct budget.residual_pos half) residualReached).le
  · intro stage axis
    exact (point.displacement_lt (Arithmetic.mul_pos_direct budget.gap_pos half) displacementReached
      (Nat.le_add_right _ _) axis).le
  · exact (Arithmetic.mul_le_mul_of_nonneg_left_direct budget.gap_le factorNonneg).trans
      (coefficient_mul_shrinkingWidth_lt factorNonneg halfPositive).le

/-- Interpolate the actual displayed point toward its original rational anchor. -/
@[expose] public def ambient (anchor : Anchor prepared saved point) (clock : Clock) (stage : Nat) :
    Fin 3 → Rational :=
  Box.segmentPoint (point.sample anchor.depth) (point.sample (anchor.depth + stage)) (1 - clock.val)

/-- Subtracting the original unit clock gives another original unit clock. -/
private theorem unit_reverse (clock : Clock) : 0 ≤ 1 - clock.val ∧ 1 - clock.val ≤ 1 :=
  ⟨Arithmetic.sub_nonneg_direct clock.property.2,
    (Arithmetic.sub_le_sub_left_direct clock.property.1 (1 : Rational)).trans_eq (by decide +kernel)⟩

/-- All actual interpolated original samples remain inside the original root box. -/
public theorem ambient_inside (anchor : Anchor prepared saved point) (clock : Clock) (stage : Nat) :
    box.Contains (anchor.ambient clock stage) :=
  box.segmentPoint_contains (point.inside anchor.depth) (point.inside (anchor.depth + stage))
    (unit_reverse clock).1 (unit_reverse clock).2

/-- The interpolated initial clock reads the actual later named point coordinate. -/
public theorem ambient_first (anchor : Anchor prepared saved point) (stage : Nat) (axis : Fin 3) :
    anchor.ambient Clock.first stage axis = point.sample (anchor.depth + stage) axis := by
  change point.sample anchor.depth axis +
    (point.sample (anchor.depth + stage) axis - point.sample anchor.depth axis) * (1 - 0) = _
  ring1

/-- The interpolated final clock reads the same exact rational anchor at all stages. -/
public theorem ambient_last (anchor : Anchor prepared saved point) (stage : Nat) (axis : Fin 3) :
    anchor.ambient Clock.last stage axis = point.sample anchor.depth axis := by
  change point.sample anchor.depth axis +
    (point.sample (anchor.depth + stage) axis - point.sample anchor.depth axis) * (1 - 1) = _
  ring1

/-- Each interpolated point retains half the coordinate budget from the same original anchor. -/
public theorem ambient_close_anchor (anchor : Anchor prepared saved point)
    (clock : Clock) (stage : Nat) (axis : Fin 3) :
    ratAbs (anchor.ambient clock stage axis - point.sample anchor.depth axis) ≤ anchor.budget.gap * (1 / 2) := by
  have difference : anchor.ambient clock stage axis - point.sample anchor.depth axis =
      (point.sample (anchor.depth + stage) axis - point.sample anchor.depth axis) * (1 - clock.val) := by
    dsimp only [ambient, Box.segmentPoint]
    ring1
  rw [difference, abs_mul_direct, abs_of_nonnegative (unit_reverse clock).1]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (unit_reverse clock).2
    (Arithmetic.abs_nonneg_direct _)).trans ((mul_one _).trans_le (anchor.tail stage axis))

/-- Any two interpolated samples fit the same paid diameter, even at different stages. -/
public theorem ambient_close (anchor : Anchor prepared saved point)
    (first last : Clock) (earlier later : Nat) (axis : Fin 3) :
    ratAbs (anchor.ambient last later axis - anchor.ambient first earlier axis) ≤ anchor.budget.gap := by
  let center := point.sample anchor.depth axis
  let left := anchor.ambient first earlier axis
  let right := anchor.ambient last later axis
  change ratAbs (right - left) ≤ anchor.budget.gap
  rw [show right - left = (right - center) + (center - left) by ring1]
  have start := (abs_sub_comm_direct center left).le.trans (anchor.ambient_close_anchor first earlier axis)
  have finish := anchor.ambient_close_anchor last later axis
  exact (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct finish start).trans_eq (by
    rw [← mul_add, show (1 / 2 : Rational) + 1 / 2 = 1 by decide +kernel, mul_one]))

/-- The actual interpolated polynomial residual pays the original quarter clearance. -/
public theorem ambient_residual (anchor : Anchor prepared saved point) (clock : Clock) (stage : Nat) :
    ratAbs (equation.eval (anchor.ambient clock stage)) ≤ prepared.clearance.margin / 4 := by
  let first := point.sample anchor.depth
  let last := point.sample (anchor.depth + stage)
  let value := point.residual anchor.depth
  let half : Rational := 1 / 2
  have halfNonneg : 0 ≤ half := by decide +kernel
  have small : ratAbs value ≤ (prepared.clearance.margin / 4) * half :=
    anchor.residual.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct anchor.budget.source_paid halfNonneg)
  have paid := anchor.budget.segmentAllowance_le_scaled first last value half halfNonneg small (anchor.tail stage)
  have quarter : (prepared.clearance.margin / 2) * half = prepared.clearance.margin / 4 := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = prepared.clearance.margin * ((2 : Rational)⁻¹ * half) := by ring1
      _ = _ := by rw [show (2 : Rational)⁻¹ * half = (4 : Rational)⁻¹ by
        change (2 : Rational)⁻¹ * (1 / 2) = (4 : Rational)⁻¹
        decide +kernel]
  exact (saved.segmentAllowance_covers (point.inside anchor.depth) (point.inside (anchor.depth + stage))
    ⟨value, point.residual_eq anchor.depth⟩ (1 - clock.val) (unit_reverse clock).1 (unit_reverse clock).2).trans
      (paid.trans_eq quarter)

/-- The original quarter-clearance is at most the original half-clearance. -/
private theorem quarter_le_half : prepared.clearance.margin / 4 ≤ prepared.clearance.margin / 2 := by
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide +kernel) prepared.clearance.positive.le

/-- Locate the actual retained interpolated observation using the original near-face checker. -/
public def location (anchor : Anchor prepared saved point) (clock : Clock) (stage : Nat) :
    LocatedFace prepared (anchor.ambient clock stage) :=
  prepared.locateNearFace (anchor.ambient clock stage) (anchor.ambient_inside clock stage)
    (((anchor.ambient_residual clock stage).trans quarter_le_half).trans_lt
      (Field.half_lt_self prepared.clearance.positive))

/-- The original clock displacement pays the exact coordinate gaps at the same displayed stage. -/
public theorem ambient_clock_gap (anchor : Anchor prepared saved point)
    (first last : Clock) (stage : Nat) (axis : Fin 3) :
    ratAbs (anchor.ambient last stage axis - anchor.ambient first stage axis) ≤
      (anchor.budget.gap * (1 / 2)) * ratAbs (last.val - first.val) := by
  let center := point.sample anchor.depth axis
  let later := point.sample (anchor.depth + stage) axis
  change ratAbs (center + (later - center) * (1 - last.val) -
    (center + (later - center) * (1 - first.val))) ≤ _
  rw [show center + (later - center) * (1 - last.val) -
      (center + (later - center) * (1 - first.val)) = (later - center) * (first.val - last.val) by ring1,
    abs_mul_direct, abs_sub_comm_direct first.val last.val]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct (anchor.tail stage axis) (Arithmetic.abs_nonneg_direct _)

/-- On each clock the interpolated observations move no more than their original source tail. -/
public theorem ambient_stage_gap (anchor : Anchor prepared saved point)
    (clock : Clock) (earlier later : Nat) (axis : Fin 3) :
    ratAbs (anchor.ambient clock later axis - anchor.ambient clock earlier axis) ≤
      ratAbs (point.sample (anchor.depth + later) axis - point.sample (anchor.depth + earlier) axis) := by
  let center := point.sample anchor.depth axis
  let first := point.sample (anchor.depth + earlier) axis
  let last := point.sample (anchor.depth + later) axis
  change ratAbs (center + (last - center) * (1 - clock.val) -
    (center + (first - center) * (1 - clock.val))) ≤ ratAbs (last - first)
  rw [show center + (last - center) * (1 - clock.val) -
      (center + (first - center) * (1 - clock.val)) = (last - first) * (1 - clock.val) by ring1,
    abs_mul_direct, abs_of_nonnegative (unit_reverse clock).1]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (unit_reverse clock).2
    (Arithmetic.abs_nonneg_direct _)).trans_eq (mul_one _)

/-- The actual linear projections of two collar samples inherit the checked spatial projection rate.

The full ambient segment remains within the residual allowance, even
when its original observations lie in different tetrahedron rows.
-/
public theorem projected_gap (anchor : Anchor prepared saved point)
    (first last : Clock) (earlier later : Nat) (gap : Rational) (nonnegative : 0 ≤ gap)
    (close : ∀ axis, ratAbs (anchor.ambient last later axis - anchor.ambient first earlier axis) ≤ gap)
    (axis : Fin 3) :
    let left := anchor.location first earlier
    let right := anchor.location last later
    ratAbs (spatialCoordinate (prepared.linearPosition right.index right.coordinates.val) axis -
      spatialCoordinate (prepared.linearPosition left.index left.coordinates.val) axis) ≤
      prepared.sections.projectionGapRate prepared.clearance axis * gap := by
  let left := anchor.location first earlier
  let right := anchor.location last later
  let value := equation.eval (anchor.ambient first earlier)
  let residual := saved.segmentResidual (anchor.ambient_inside first earlier) (anchor.ambient_inside last later)
    ⟨value, rfl⟩
  have residualCost := anchor.budget.segmentAllowance_le_scaled _ _ value 1 (by decide +kernel)
    ((anchor.ambient_residual first earlier).trans_eq (mul_one _).symm)
    (fun axis => (anchor.ambient_close first last earlier later axis).trans_eq (mul_one _).symm)
  have halfPaid : residual.bound ≤ prepared.clearance.margin / 2 :=
    residual.bound_eq.trans_le (residualCost.trans_eq (mul_one _))
  let compared := ObservationComparison.ofResidual prepared.sectionsReady prepared.proper prepared.clearance
    prepared.checkedFaces left.original right.original residual
    (halfPaid.trans_lt (Field.half_lt_self prepared.clearance.positive))
  have read := ObservationComparison.ofResidual_residual prepared.sectionsReady prepared.proper prepared.clearance
    prepared.checkedFaces left.original right.original residual
    (halfPaid.trans_lt (Field.half_lt_self prepared.clearance.positive))
  have paid : compared.residual.bound ≤ prepared.clearance.margin / 2 := by
    change compared.residual = residual at read
    rw [read]
    exact halfPaid
  change ratAbs (spatialCoordinate (prepared.linearPosition right.index right.coordinates.val) axis -
    spatialCoordinate (prepared.linearPosition left.index left.coordinates.val) axis) ≤ _
  rw [left.linearCoordinate_eq, right.linearCoordinate_eq, abs_sub_comm_direct]
  exact compared.distance_le_gap prepared.sectionsReady prepared.proper paid gap nonnegative close axis

/-- The original fiber returns across the collar satisfy the retained geometric lift rate.

The affine budget pays the actual projected points. Equal-depth samples
of their actual original fibers then use the same global comparison
whether the original locations agree or cross a partition seam.
-/
public theorem lift_gap (anchor : Anchor prepared saved point)
    (first last : Clock) (earlier later : Nat) (gap : Rational) (nonnegative : 0 ≤ gap)
    (localGap : gap ≤ anchor.budget.gap)
    (close : ∀ axis, ratAbs (anchor.ambient last later axis - anchor.ambient first earlier axis) ≤ gap)
    (depth : Nat) (axis : Fin 3) :
    let left := (anchor.location first earlier).lift
    let right := (anchor.location last later).lift
    ratAbs ((left.crossingSample depth).point axis - (right.crossingSample depth).point axis) ≤
      prepared.sections.liftGapRate prepared.clearance axis * (projectionCap prepared * gap) +
        (1 / 2 : Rational) ^ depth * prepared.sections.liftDepthRate axis := by
  let left := (anchor.location first earlier).lift
  let right := (anchor.location last later).lift
  have factor := projectionCap_nonneg prepared
  have paid : prepared.sections.affineGapRate * (projectionCap prepared * gap) ≤ prepared.clearance.margin / 2 := by
    rw [← mul_assoc]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct localGap
      (Arithmetic.mul_nonneg_direct prepared.sections.affineGapRate_nonneg factor)).trans anchor.affinePaid
  have spatial (selected : Fin 3) :
      ratAbs (spatialCoordinate (prepared.linearPosition (anchor.location last later).index
        (anchor.location last later).coordinates.val) selected -
        spatialCoordinate (prepared.linearPosition (anchor.location first earlier).index
          (anchor.location first earlier).coordinates.val) selected) ≤ projectionCap prepared * gap :=
    (anchor.projected_gap first last earlier later gap nonnegative close selected).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (projectionRate_le_cap prepared selected) nonnegative)
  exact left.sampleDistance right (projectionCap prepared * gap)
    (Arithmetic.mul_nonneg_direct factor nonnegative) spatial paid depth axis

end Anchor
end Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path
