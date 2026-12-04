module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary
public import Purelib.Geometry.Triangles.AffineStrip
public import Purelib.Integration.Partition.Interval
import Purelib.Geometry.Surfaces.Implicit.Graph.Sample
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # A rational target-plane envelope of an original implicit boundary subedge -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.ClippedTriangle (Axis toPoint)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {sourceBox targetBox : Box} {source target : Fin 3}
  {patch : Patch equation sourceBox source} {triangle : Triangle} {side : Fin 3}

set_option genInjectivity false in
/-- A directed subedge retains two original clocks and their independently lifted endpoints. -/
public structure Subedge (patch : Patch equation sourceBox source) (triangle : Triangle) (side : Fin 3) where
  /-- The exact retained interval on the original triangle side. -/
  clocks : ClockCell
  /-- The first retained clock lies in the original unit side interval. -/
  firstInside : 0 ≤ clocks.start ∧ clocks.start ≤ 1
  /-- The last retained clock lies in the original unit side interval. -/
  lastInside : 0 ≤ clocks.finish ∧ clocks.finish ≤ 1
  /-- The original three triangle vertices belong to the source patch. -/
  vertices : ∀ slot, patch.Contains (triangle.vertex slot)
  /-- First endpoint's original graph bracket depth. -/
  firstDepth : Nat
  /-- Last endpoint's original graph bracket depth. -/
  lastDepth : Nat
  /-- The retained ambient point at the first original clock. -/
  start : Fin 3 → Rational
  /-- The retained ambient point at the last original clock. -/
  finish : Fin 3 → Rational
  /-- The first point is the original lower graph bracket at its first clock and depth. -/
  start_eq : start =
    patch.triangleSideLift triangle vertices firstDepth side firstInside.1 firstInside.2
  /-- The last point is the original lower graph bracket at its last clock and depth. -/
  finish_eq : finish =
    patch.triangleSideLift triangle vertices lastDepth side lastInside.1 lastInside.2

namespace Subedge

/-- Retain the actual original two bracket endpoints for a directed triangle side interval. -/
public def prepare (patch : Patch equation sourceBox source) (triangle : Triangle) (side : Fin 3)
    (vertices : ∀ slot, patch.Contains (triangle.vertex slot)) (clocks : ClockCell)
    (firstInside : 0 ≤ clocks.start ∧ clocks.start ≤ 1) (lastInside : 0 ≤ clocks.finish ∧ clocks.finish ≤ 1)
    (firstDepth lastDepth : Nat) : Subedge patch triangle side :=
  ⟨clocks, firstInside, lastInside, vertices, firstDepth, lastDepth,
    patch.triangleSideLift triangle vertices firstDepth side firstInside.1 firstInside.2,
    patch.triangleSideLift triangle vertices lastDepth side lastInside.1 lastInside.2, rfl, rfl⟩

/-- The retained subedge constructor keeps the actual original directed clock interval. -/
public theorem prepare_clocks (patch : Patch equation sourceBox source) (triangle : Triangle) (side : Fin 3)
    (vertices : ∀ slot, patch.Contains (triangle.vertex slot)) (clocks : ClockCell)
    (firstInside : 0 ≤ clocks.start ∧ clocks.start ≤ 1) (lastInside : 0 ≤ clocks.finish ∧ clocks.finish ≤ 1)
    (firstDepth lastDepth : Nat) :
    (prepare patch triangle side vertices clocks firstInside lastInside firstDepth lastDepth).clocks = clocks := (rfl)

/-- The retained first endpoint lies in its original source box. -/
public theorem start_inside (edge : Subedge patch triangle side) : sourceBox.Contains edge.start := by
  rw [edge.start_eq]
  exact (patch.triangleSideLift_inside triangle edge.vertices edge.firstDepth side
    edge.firstInside.1 edge.firstInside.2).1

/-- The retained first endpoint projects to its exact original clock. -/
public theorem project_start (edge : Subedge patch triangle side) :
    patch.project edge.start = triangle.edge side edge.clocks.start := by
  rw [edge.start_eq]
  exact (patch.triangleSideLift_inside triangle edge.vertices edge.firstDepth side
    edge.firstInside.1 edge.firstInside.2).2

/-- The retained last endpoint projects to its exact original clock. -/
public theorem project_finish (edge : Subedge patch triangle side) :
    patch.project edge.finish = triangle.edge side edge.clocks.finish := by
  rw [edge.finish_eq]
  exact (patch.triangleSideLift_inside triangle edge.vertices edge.lastDepth side
    edge.lastInside.1 edge.lastInside.2).2

/-- The subclock on the original source-side support keeps its literal endpoint clocks. -/
@[expose] public def originalClock (edge : Subedge patch triangle side) (clock : Rational) : Rational :=
  (1 - clock) * edge.clocks.start + clock * edge.clocks.finish

/-- The target coordinate that remains affine on the original source side. -/
@[expose] public def fixedAxis (source target : Fin 3) : Axis :=
  if (graphAxes target).t = source then .y else .x

set_option genInjectivity false in
/-- The original graph-slope error uniformly encloses all low-residual points on this subedge.

The quantification stays on the actual original affine support and its
closed subclock. The endpoint error is evaluated from the retained
actual bracket samples separately.
-/
public structure Bound (edge : Subedge patch triangle side) (ranges : DerivativeRanges equation sourceBox)
    (residual : Rational) where
  /-- The uniform original height remainder at the subclock. -/
  middleError : Rational
  /-- The evaluated absolute height remainder at the retained endpoint. -/
  endError : Rational
  /-- The retained endpoint remainder is the original graph Taylor error at the two original lifted endpoints. -/
  endError_eq : endError = Fraction.abs (sampleError ranges source edge.start edge.finish)
  /-- The stored original scalar allowance is nonnegative. -/
  middle_nonnegative : 0 ≤ middleError
  /-- The allowance applies to every original supported low-residual ambient point. -/
  middle_paid : ∀ {clock : Rational}, 0 ≤ clock → clock ≤ 1 → ∀ {point : Fin 3 → Rational},
    sourceBox.Contains point → patch.project point = triangle.edge side (edge.originalClock clock) →
      Fraction.abs (equation.eval point) ≤ residual →
        Fraction.abs (sampleError ranges source edge.start point) ≤ middleError

namespace Bound

variable {edge : Subedge patch triangle side} {ranges : DerivativeRanges equation sourceBox} {residual : Rational}

/-- The target strip half-width uses the uniform original error and the actual endpoint remainder. -/
public def radius (saved : Bound edge ranges residual) : Rational :=
  saved.middleError + saved.endError

/-- The half-width is nonnegative for the same retained endpoints. -/
public theorem radius_nonnegative (saved : Bound edge ranges residual) : 0 ≤ saved.radius :=
  (show (0 : Rational) = 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct saved.middle_nonnegative
      ((Arithmetic.abs_nonneg_direct _).trans_eq saved.endError_eq.symm))

/-- Exact magnitude of the target chart's area envelope around the original projected subedge. -/
public def area (saved : Bound edge ranges residual) (chart : Patch equation targetBox target) : Rational :=
  2 * saved.radius * AffineStrip.span (fixedAxis source target)
    (chart.project edge.start) (chart.project edge.finish)

/-- The computed area is the actual two oriented triangle contributions of the strip in magnitude. -/
public theorem area_eq (saved : Bound edge ranges residual) (chart : Patch equation targetBox target) :
    saved.area chart =
      AffineStrip.area (fixedAxis source target) (chart.project edge.start) (chart.project edge.finish)
        saved.radius :=
  (AffineStrip.area_eq _ _ _ saved.radius_nonnegative).symm

/-- Read the actual changed coordinate as the signed offset from the original chord. -/
public def offset (edge : Subedge patch triangle side) (chart : Patch equation targetBox target)
    (clock : Rational) (point : Fin 3 → Rational) : Rational :=
  let linear := affineCombination (1 - clock) (chart.project edge.start) clock (chart.project edge.finish)
  let actual := chart.project point
  match fixedAxis source target with
  | .x => actual.y - linear.y
  | .y => actual.x - linear.x

/-- A zero absolute scalar difference forces equality of its two actual coordinates. -/
private theorem equal_of_abs_sub_le_zero {first last : Rational} (tiny : Fraction.abs (first - last) ≤ 0) :
    first = last := by
  have above : first - last ≤ 0 := (Basic.le_max_left _ _).trans tiny
  have below := Arithmetic.neg_le_neg_direct ((Basic.le_max_right (first - last) (-(first - last))).trans tiny)
  rw [neg_zero, neg_neg] at below
  have exactZero := Basic.le_antisymm (first - last) 0 above below
  calc
    _ = (first - last) + last := by ring1
    _ = _ := by rw [exactZero, zero_add]

/-- The actual target projection is the band point at the same original subclock and paid offset. -/
public theorem covers (saved : Bound edge ranges residual) (chart : Patch equation targetBox target)
    {clock : Rational} (lower : 0 ≤ clock) (upper : clock ≤ 1)
    {point : Fin 3 → Rational} (inside : sourceBox.Contains point)
    (onSide : patch.project point = triangle.edge side (edge.originalClock clock))
    (small : Fraction.abs (equation.eval point) ≤ residual) :
    let displacement := offset edge chart clock point
    chart.project point = AffineStrip.point (fixedAxis source target) (chart.project edge.start)
      (chart.project edge.finish) clock displacement ∧ Fraction.abs displacement ≤ saved.radius := by
  let middle := saved.middle_paid lower upper inside onSide small
  have firstRead : Fraction.abs (sampleError ranges source
      (patch.triangleSideLift triangle edge.vertices edge.firstDepth side edge.firstInside.1 edge.firstInside.2)
      point) ≤ saved.middleError := by
    rw [← edge.start_eq]
    exact middle
  have lastRead : Fraction.abs (sampleError ranges source
      (patch.triangleSideLift triangle edge.vertices edge.firstDepth side edge.firstInside.1 edge.firstInside.2)
      (patch.triangleSideLift triangle edge.vertices edge.lastDepth side edge.lastInside.1 edge.lastInside.2)) ≤
      saved.endError := by
    rw [← edge.start_eq, ← edge.finish_eq, saved.endError_eq]
  have error := abs_triangleSide_projected_edge_gap_le patch chart ranges triangle edge.vertices side
    edge.firstInside.1 edge.firstInside.2 edge.lastInside.1 edge.lastInside.2
    edge.firstDepth edge.lastDepth lower onSide firstRead lastRead
  dsimp only at error
  rw [← edge.start_eq, ← edge.finish_eq] at error
  have radiusPaid : saved.middleError + clock * saved.endError ≤ saved.radius := by
    unfold radius
    exact Arithmetic.add_le_add_direct le_rfl
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct upper
        ((Arithmetic.abs_nonneg_direct _).trans_eq saved.endError_eq.symm)).trans_eq
        (one_mul _))
  let q := chart.project point
  let c := affineCombination (1 - clock) (chart.project edge.start) clock (chart.project edge.finish)
  by_cases changed : (graphAxes target).t = source
  · have fixed : (graphAxes target).r ≠ source := fun same =>
      (graphAxes_distinct target).1 (changed.trans same.symm)
    rw [ite_eq_left changed, ite_eq_right fixed] at error
    dsimp only [offset, fixedAxis]
    rw [ite_eq_left changed]
    exact ⟨Point.ext (by change q.x = c.x + (q.x - c.x); ring1)
      (equal_of_abs_sub_le_zero error.2), error.1.trans radiusPaid⟩
  · rw [ite_eq_right changed] at error
    dsimp only [offset, fixedAxis]
    rw [ite_eq_right changed]
    have moved : Fraction.abs (q.y - c.y) ≤ saved.radius := by
      by_cases same : (graphAxes target).r = source
      · rw [ite_eq_left same] at error
        exact error.2.trans radiusPaid
      · rw [ite_eq_right same] at error
        exact error.2.trans saved.radius_nonnegative
    exact ⟨Point.ext (equal_of_abs_sub_le_zero error.1)
      (by change q.y = c.y + (q.y - c.y); ring1), moved⟩

/-- Place an actual retained original side point in an indexed target envelope triangle. -/
public def locate (saved : Bound edge ranges residual) (chart : Patch equation targetBox target)
    {clock : Rational} (lower : 0 ≤ clock) (upper : clock ≤ 1)
    {point : Fin 3 → Rational} (inside : sourceBox.Contains point)
    (onSide : patch.project point = triangle.edge side (edge.originalClock clock))
    (small : Fraction.abs (equation.eval point) ≤ residual) :
    {index : Fin 2 //
      let face := AffineStrip.face (fixedAxis source target) (chart.project edge.start)
        (chart.project edge.finish) saved.radius index
      LiesOnTriangle (chart.project point) (toPoint face.first) (toPoint face.second) (toPoint face.third)} := by
  have paid := saved.covers chart lower upper inside onSide small
  let located := AffineStrip.locate (fixedAxis source target) (chart.project edge.start) (chart.project edge.finish)
    lower upper paid.2
  exact ⟨located.val, paid.1.symm ▸ located.property⟩

end Bound
end Subedge

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary
