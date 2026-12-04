module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Path.Anchor
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Continuity
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Scale
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Fin.Cases
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Bounds.Square
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Resolution
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius

/-! # Productive original fiber returns across a paid collar -/

namespace Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path.Anchor

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric.Scale (abs_le_halfPower)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Fin.Cases (three)
open Purelib.Data.Gaussian.Norm.Coordinates (re_sub_sq_le_basic_normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_re realPoint_sub normSq_realPoint)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_sq_direct abs_sub_comm_direct)
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open SectionInput.Prepared

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : SectionInput.Prepared input equation} {saved : SecantRanges equation box}
  {point : PointApproximation box equation}

/-- Keep the finite return depth on the actual located fiber, paying the unit residual target. -/
public def returnDepth (anchor : Anchor prepared saved point) (clock : Clock) (stage : Nat) : Nat :=
  max stage ((anchor.location clock stage).lift.residualDepth ((1 / 2 : Rational) ^ stage))

/-- The return depth is at least the requested original dyadic stage. -/
public theorem returnDepth_ge (anchor : Anchor prepared saved point) (clock : Clock) (stage : Nat) :
    stage ≤ anchor.returnDepth clock stage :=
  Purelib.Data.Nat.Order.le_max_left _ _

/-- Keep the actual original crossing observation of the exact projected point. -/
public def returnSample (anchor : Anchor prepared saved point) (clock : Clock) (stage : Nat) :
    (anchor.location clock stage).lift.CrossingSample (anchor.returnDepth clock stage) :=
  let lifted := (anchor.location clock stage).lift
  let clockDepth := max stage (lifted.residualDepth ((1 / 2 : Rational) ^ stage))
  lifted.crossingSample clockDepth

/-- The retained return is exactly the original located fiber sampled at the computed depth. -/
public theorem returnSample_eq (anchor : Anchor prepared saved point) (clock : Clock) (stage : Nat) :
    anchor.returnSample clock stage =
      (anchor.location clock stage).lift.crossingSample (anchor.returnDepth clock stage) := (rfl)

/-- The retained original fiber value is smaller than the positive unit dyadic allowance. -/
public theorem returnSample_residual (anchor : Anchor prepared saved point) (clock : Clock) (stage : Nat) :
    ratAbs (anchor.returnSample clock stage).bracket.lowerValue ≤ (1 / 2 : Rational) ^ stage :=
  ((anchor.returnSample clock stage).residual_lt (Arithmetic.pow_pos_direct (by decide +kernel) _)
    (Purelib.Data.Nat.Order.le_max_right _ _)).le

/-- The coefficient for changes of actual original projected endpoint coordinates. -/
public def spatialRate (prepared : SectionInput.Prepared input equation) (axis : Fin 3) : Rational :=
  prepared.sections.liftGapRate prepared.clearance axis * projectionCap prepared

/-- The spatial coefficient is nonnegative. -/
public theorem spatialRate_nonneg (prepared : SectionInput.Prepared input equation) (axis : Fin 3) :
    0 ≤ spatialRate prepared axis :=
  Arithmetic.mul_nonneg_direct (prepared.sections.liftGapRate_nonneg prepared.clearance axis)
    (projectionCap_nonneg prepared)

/-- The original lift rate and both actual brackets pay a common finite depth. -/
public def bracketRate (prepared : SectionInput.Prepared input equation) (axis : Fin 3) : Rational :=
  prepared.sections.liftDepthRate axis + 2 * (box.axis axis).width

/-- The bracket coefficient retains the original lift rate and original box span. -/
public theorem bracketRate_eq (prepared : SectionInput.Prepared input equation) (axis : Fin 3) :
    bracketRate prepared axis = prepared.sections.liftDepthRate axis + 2 * (box.axis axis).width := (rfl)

/-- The original bracket coefficient is nonnegative. -/
public theorem bracketRate_nonneg (prepared : SectionInput.Prepared input equation) (axis : Fin 3) :
    0 ≤ bracketRate prepared axis :=
  (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct (prepared.sections.liftDepthRate_nonneg axis)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (box.axis axis).width_nonneg))

/-- Two actual returned samples obey the spatial clearance and a common original dyadic bracket error.

The chosen depths need not agree. Both retained original brackets refine
the common finite depth, and the exact projected section points pay the
spatial comparison in the same checked partition.
-/
public theorem return_gap (anchor : Anchor prepared saved point)
    (first last : Clock) (earlier later floor : Nat)
    (earlyPaid : floor ≤ earlier) (latePaid : floor ≤ later)
    (gap : Rational) (nonnegative : 0 ≤ gap) (localGap : gap ≤ anchor.budget.gap)
    (close : ∀ axis, ratAbs (anchor.ambient last later axis - anchor.ambient first earlier axis) ≤ gap)
    (axis : Fin 3) :
    ratAbs ((anchor.returnSample last later).point axis - (anchor.returnSample first earlier).point axis) ≤
      spatialRate prepared axis * gap + (1 / 2 : Rational) ^ floor * bracketRate prepared axis := by
  let start := (anchor.returnSample first earlier).point axis
  let finish := (anchor.returnSample last later).point axis
  let firstOld := ((anchor.location first earlier).lift.crossingSample floor).point axis
  let lastOld := ((anchor.location last later).lift.crossingSample floor).point axis
  let dyadic := (1 / 2 : Rational) ^ floor
  let span := (box.axis axis).width
  have left := ((anchor.location first earlier).lift.crossingSample floor).refinementDistance
    (anchor.returnSample first earlier) (earlyPaid.trans (anchor.returnDepth_ge first earlier)) axis
  have right := ((anchor.location last later).lift.crossingSample floor).refinementDistance
    (anchor.returnSample last later) (latePaid.trans (anchor.returnDepth_ge last later)) axis
  have move := anchor.lift_gap first last earlier later gap nonnegative localGap close floor axis
  have middle : ratAbs (lastOld - firstOld) ≤ spatialRate prepared axis * gap +
      dyadic * prepared.sections.liftDepthRate axis :=
    (abs_sub_comm_direct _ _).le.trans (move.trans_eq (by
      unfold spatialRate
      ring1))
  have leftRead : ratAbs (firstOld - start) ≤ dyadic * span := (abs_sub_comm_direct _ _).le.trans left
  change ratAbs (finish - start) ≤ _
  rw [show finish - start = (finish - lastOld) + ((lastOld - firstOld) + (firstOld - start)) by ring1]
  calc
    _ ≤ ratAbs (finish - lastOld) + ratAbs ((lastOld - firstOld) + (firstOld - start)) := abs_add_le_direct _ _
    _ ≤ dyadic * span + ((spatialRate prepared axis * gap + dyadic * prepared.sections.liftDepthRate axis) +
        dyadic * span) :=
      Arithmetic.add_le_add_direct right ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct middle leftRead))
    _ = _ := by unfold bracketRate; ring1

/-- The common coefficient of the original productive Cartesian name. -/
private def sourceScale (point : PointApproximation box equation) : Rational :=
  max (point.coordinates 0).errorScale (max (point.coordinates 1).errorScale (point.coordinates 2).errorScale)

/-- Each original coordinate uses at most the common coefficient. -/
private theorem error_le_scale (point : PointApproximation box equation) (axis : Fin 3) :
    (point.coordinates axis).errorScale ≤ sourceScale point := by
  unfold sourceScale
  rcases three axis with rfl | rfl | rfl
  · exact Basic.le_max_left _ _
  · exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  · exact (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)

/-- The common coordinate coefficient is nonnegative. -/
private theorem sourceScale_nonneg (point : PointApproximation box equation) : 0 ≤ sourceScale point :=
  (point.coordinates 0).errorScale_nonneg.trans (error_le_scale point 0)

/-- Retain a dyadic rate between two stages of the original coordinate stream. -/
private theorem source_gap (point : PointApproximation box equation)
    {earlier later floor : Nat} (ordered : earlier ≤ later) (previous : floor ≤ earlier) (axis : Fin 3) :
    ratAbs (point.sample later axis - point.sample earlier axis) ≤
      (sourceScale point + 1) * (1 / 2 : Rational) ^ floor := by
  let coordinate := point.coordinates axis
  apply abs_le_halfPower (sourceScale_nonneg point) floor
  exact (re_sub_sq_le_basic_normSq _ _).trans ((coordinate.later_close ordered).trans
    ((quarterRadius_scale_mono
      (error_le_scale point axis) earlier).trans (quarterRadius_antitone (sourceScale_nonneg point) previous)))

/-- The returned coordinate's common tail coefficient at any fixed interpolation clock. -/
private def tailRate (prepared : SectionInput.Prepared input equation) (point : PointApproximation box equation)
    (axis : Fin 3) : Rational :=
  spatialRate prepared axis * (sourceScale point + 1) + bracketRate prepared axis

/-- The returned samples at a fixed original clock form a productive Cartesian tail. -/
private theorem return_stage_gap (anchor : Anchor prepared saved point) (clock : Clock)
    {earlier later : Nat} (ordered : earlier ≤ later) (axis : Fin 3) :
    ratAbs ((anchor.returnSample clock later).point axis - (anchor.returnSample clock earlier).point axis) ≤
      (1 / 2 : Rational) ^ earlier * tailRate prepared point axis := by
  let dyadic := (1 / 2 : Rational) ^ earlier
  let allowable := (sourceScale point + 1) * dyadic
  let gap := min anchor.budget.gap allowable
  have close (selected : Fin 3) :
      ratAbs (anchor.ambient clock later selected - anchor.ambient clock earlier selected) ≤ gap :=
    Basic.le_min (anchor.ambient_close clock clock earlier later selected)
      ((anchor.ambient_stage_gap clock earlier later selected).trans
        (source_gap point (Nat.add_le_add_left ordered _) (Nat.le_add_left _ _) selected))
  have nonnegative : 0 ≤ gap := (Arithmetic.abs_nonneg_direct _).trans (close 0)
  have exact := anchor.return_gap clock clock earlier later earlier (Nat.le_refl _) ordered gap nonnegative
    (Basic.min_le_left _ _) close axis
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right anchor.budget.gap allowable)
    (spatialRate_nonneg prepared axis)
  exact exact.trans ((Arithmetic.add_le_add_direct paid (Basic.le_refl _)).trans_eq (by
    unfold allowable tailRate
    ring1))

/-- The actual original fiber returns at a fixed interpolation clock give a productive level-set point.

Every sample retains the genuine original face location and its
bisection. The ambient stage comparison and both refined original
brackets give the rational coordinate tail and vanishing residual.
-/
public def returnedPoint (anchor : Anchor prepared saved point) (clock : Clock) : PointApproximation box equation where
  coordinates axis := by
    let span := (box.axis axis).squareBound
    let rate := tailRate prepared point axis
    have spanNonneg := (Arithmetic.sq_nonneg_direct _).trans
      ((box.axis axis).sq_le_squareBound ⟨Basic.le_refl _, (box.axis axis).valid⟩)
    refine ⟨fun stage => realPoint ((anchor.returnSample clock stage).point axis), rate ^ 2,
      Arithmetic.sq_nonneg_direct _, ?_, span, spanNonneg, ?_⟩
    · intro earlier later ordered
      have close := return_stage_gap anchor clock ordered axis
      rw [realPoint_sub, normSq_realPoint, ← abs_sq_direct, quarterRadius_eq_mul_pow, ← Dyadic.half_pow_sq,
        ← Fraction.Field.mul_pow_direct]
      exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
        (close.trans_eq (Fraction.Field.mul_comm _ _)) 2
    · intro stage
      rw [normSq_realPoint]
      exact (box.axis axis).sq_le_squareBound ((anchor.returnSample clock stage).inside axis)
  inside stage axis := by
    change (box.axis axis).Contains (realPoint ((anchor.returnSample clock stage).point axis)).re
    rw [realPoint_re]
    exact (anchor.returnSample clock stage).inside axis
  residual stage := (anchor.returnSample clock stage).bracket.lowerValue
  residual_eq stage :=
    (anchor.returnSample clock stage).value_eq.trans (equation.eval_congr _ _ (fun axis => (realPoint_re _).symm))
  residualScale := 1
  residualScale_nonneg := by decide +kernel
  residual_bound stage := by
    rw [quarterRadius_eq_mul_pow, one_mul, ← Dyadic.half_pow_sq, ← abs_sq_direct]
    exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) (anchor.returnSample_residual clock stage) 2

/-- The returned name reads the same retained original bracket sample at every stage. -/
public theorem returnedPoint_sample (anchor : Anchor prepared saved point) (clock : Clock) (stage : Nat)
    (axis : Fin 3) : (anchor.returnedPoint clock).sample stage axis = (anchor.returnSample clock stage).point axis :=
  realPoint_re _

/-- A single joined-coordinate bound controls a clock step and both actual return brackets. -/
private def clockRate (anchor : Anchor prepared saved point) (axis : Fin 3) : Rational :=
  spatialRate prepared axis * (anchor.budget.gap * (1 / 2)) + bracketRate prepared axis

/-- The clock rate is nonnegative on all original Cartesian axes. -/
private theorem clockRate_nonneg (anchor : Anchor prepared saved point) (axis : Fin 3) :
    0 ≤ anchor.clockRate axis := by
  have half : (0 : Rational) ≤ 1 / 2 := by decide +kernel
  exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct (spatialRate_nonneg prepared axis)
      (Arithmetic.mul_nonneg_direct anchor.budget.gap_pos.le half)) (bracketRate_nonneg prepared axis))

/-- A finite upper bound for the three original clock coefficients. -/
private def clockCap (anchor : Anchor prepared saved point) : Rational :=
  max (anchor.clockRate 0) (max (anchor.clockRate 1) (anchor.clockRate 2))

/-- The common clock bound pays each actual retained coordinate. -/
private theorem clockRate_le_cap (anchor : Anchor prepared saved point) (axis : Fin 3) :
    anchor.clockRate axis ≤ anchor.clockCap := by
  unfold clockCap
  rcases three axis with rfl | rfl | rfl
  · exact Basic.le_max_left _ _
  · exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  · exact (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)

/-- The same interpolation stage at close clocks pays the original dyadic rate on every axis. -/
private theorem return_clock_gap (anchor : Anchor prepared saved point)
    (first last : Clock) {floor stage : Nat}
    (closeClock : ratAbs (last.val - first.val) ≤ (1 / 2 : Rational) ^ floor) (paid : floor ≤ stage)
    (axis : Fin 3) :
    ratAbs ((anchor.returnSample last stage).point axis - (anchor.returnSample first stage).point axis) ≤
      (1 / 2 : Rational) ^ floor * anchor.clockRate axis := by
  let dyadic := (1 / 2 : Rational) ^ floor
  let scale := anchor.budget.gap * (1 / 2)
  let desired := scale * dyadic
  let gap := min anchor.budget.gap desired
  have scaleNonneg : 0 ≤ scale := Arithmetic.mul_nonneg_direct anchor.budget.gap_pos.le (by decide +kernel)
  have near (selected : Fin 3) :
      ratAbs (anchor.ambient last stage selected - anchor.ambient first stage selected) ≤ gap :=
    Basic.le_min (anchor.ambient_close first last stage stage selected)
      ((anchor.ambient_clock_gap first last stage selected).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct closeClock scaleNonneg))
  have nonnegative : 0 ≤ gap := (Arithmetic.abs_nonneg_direct _).trans (near 0)
  have actual := anchor.return_gap first last stage stage floor paid paid gap nonnegative
    (Basic.min_le_left _ _) near axis
  have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right anchor.budget.gap desired)
    (spatialRate_nonneg prepared axis)
  exact actual.trans ((Arithmetic.add_le_add_direct bound (Basic.le_refl _)).trans_eq (by
    unfold clockRate desired scale
    ring1))

/-- The exact original returned names form a uniformly productive level-set path.

The retained original anchor and each actual original fiber are used at
all clocks. A single rational coordinate allowance pays the whole
path, including clocks whose samples cross a tetrahedron face.
-/
public def path (anchor : Anchor prepared saved point) : Path box equation where
  point := anchor.returnedPoint
  control gap positive := by
    let cap := anchor.clockCap + 1
    have capNonnegative : 0 ≤ anchor.clockCap :=
      (anchor.clockRate_nonneg 0).trans (anchor.clockRate_le_cap 0)
    have capPositive : 0 < cap := Arithmetic.add_pos_of_nonneg_of_pos_direct capNonnegative (by decide +kernel)
    let tolerance := gap / cap
    have tolerancePositive : 0 < tolerance := Field.div_pos_direct positive capPositive
    let depth := firstQuarterBelow 1 0 (tolerance ^ 2)
    let dyadic := (1 / 2 : Rational) ^ depth
    have accuracy := firstQuarterBelow_accurate 1 (by decide +kernel) 0 (tolerance ^ 2)
      (Arithmetic.exact_rational_sq_pos tolerancePositive.ne')
    rw [quarterRadius_eq_mul_pow, one_mul, ← Dyadic.half_pow_sq] at accuracy
    have precise : dyadic * cap ≤ gap := ((Field.lt_div_iff_pos capPositive).mp
      (Bounds.Square.lt_of_sq_lt_sq_of_nonneg tolerancePositive.le accuracy)).le
    have allRate (axis : Fin 3) : anchor.clockRate axis ≤ cap :=
      (anchor.clockRate_le_cap axis).trans ((show anchor.clockCap = anchor.clockCap + 0 by rw [add_zero]).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide +kernel)))
    refine ⟨(depth, depth), ?_⟩
    intro first last near stage paid axis
    rw [returnedPoint_sample, returnedPoint_sample]
    exact (return_clock_gap anchor first last near paid axis).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct (allRate axis)
        (Arithmetic.pow_nonneg_direct (by decide +kernel) _)).trans precise)

/-- The path observation reads exactly its retained original return sample. -/
public theorem path_sample (anchor : Anchor prepared saved point) (clock : Clock) (stage : Nat)
    (axis : Fin 3) : (anchor.path.point clock).sample stage axis = (anchor.returnSample clock stage).point axis :=
  returnedPoint_sample anchor clock stage axis

end Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path.Anchor
