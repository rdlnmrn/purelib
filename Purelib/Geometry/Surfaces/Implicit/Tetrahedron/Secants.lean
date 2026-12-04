module

public import Purelib.Geometry.Surfaces.Implicit.Segment
public import Purelib.Geometry.Space.Box.Tetrahedra
public import Purelib.Geometry.Space.Tetrahedron.FaceBounds
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-!
# Directional secant checks on a tetrahedron's original fibers

A directional interval attached to a box can prove strict increase on
the original affine clock of any tetrahedral fiber whose displacement
falls in the retained coordinate intervals.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_mul_direct abs_of_nonnegative)
open Fraction.Order.Arithmetic (lt_of_sub_pos_direct mul_pos_direct sub_pos_direct)
open Interval (Bounds)
open Purelib.Geometry.Space
open Tetrahedron (Barycentric)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

/-- Read the three components of the original spatial vector. -/
@[expose] public def spatialCoordinate (point : Vector3 Rational) : Fin 3 → Rational :=
  Fin.cases point.t (fun tail => Fin.cases point.r (fun rest => Fin.cases point.s Fin.elim0 rest) tail)

/-- Evaluate the original sparse equation at a spatial point. -/
public def spatialEval (equation : Sparse Rational 3) (point : Vector3 Rational) : Rational :=
  equation.eval (spatialCoordinate point)

/-- An assembled spatial vector reads each original coordinate. -/
public theorem spatialCoordinate_assembled (point : Fin 3 → Rational) (axis : Fin 3) :
    spatialCoordinate ⟨point 0, point 1, point 2⟩ axis = point axis := by
  have all : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide
  rcases all axis with equal | equal | equal <;> cases equal <;> rfl

/-- Evaluating at the assembled vector reads the original three-coordinate environment. -/
public theorem spatialEval_coordinates (equation : Sparse Rational 3) (point : Fin 3 → Rational) :
    spatialEval equation ⟨point 0, point 1, point 2⟩ = equation.eval point :=
  equation.eval_congr _ _ (spatialCoordinate_assembled point)

/-- Read the original terminal-minus-initial displacement of a tetrahedral fiber. -/
public def fiberDisplacement {labels : Fin 4 → Bool} (fiber : Tetrahedron.Fiber labels)
    (vertices : Fin 4 → Vector3 Rational) (axis : Fin 3) : Rational :=
  spatialCoordinate (fiber.last.position vertices) axis - spatialCoordinate (fiber.first.position vertices) axis

/-- Pair the original polynomial gradient at a point with the oriented displacement of the fiber. -/
@[expose] public def fiberDerivative (equation : Sparse Rational 3) {labels : Fin 4 → Bool}
    (fiber : Tetrahedron.Fiber labels) (vertices : Fin 4 → Vector3 Rational) (point : Fin 3 → Rational) :
    Rational :=
  SecantRanges.coordinatePairing (fiberDisplacement fiber vertices)
    (fun axis => (equation.coordinateDerivative axis).eval point)

/-- The clock derivative is the dot product of the actual displacement and original gradient. -/
public theorem fiberDerivative_eq_dot (equation : Sparse Rational 3) {labels : Fin 4 → Bool}
    (fiber : Tetrahedron.Fiber labels) (vertices : Fin 4 → Vector3 Rational) (point : Fin 3 → Rational) :
    let derivative := fun axis => (equation.coordinateDerivative axis).eval point
    fiberDerivative equation fiber vertices point =
      ((fiber.last.position vertices).sub (fiber.first.position vertices)).dot
        ⟨derivative 0, derivative 1, derivative 2⟩ :=
  (rfl)

/-- The spatial readback is the affine combination of the same original coordinate readings. -/
private theorem spatialCoordinate_position (box : Box) (index : Fin 6) (point : Barycentric) (axis : Fin 3) :
    spatialCoordinate (point.position (box.tetrahedronVertices index)) axis =
      point.affine (box.tetrahedronCoordinate index axis) := by
  rw [box.tetrahedron_position_eq index point]
  have all : ∀ direction : Fin 3, direction = 0 ∨ direction = 1 ∨ direction = 2 := by decide
  rcases all axis with equal | equal | equal <;> cases equal <;> rfl

/-- The fiber displacement is the difference of its endpoints' original affine coordinate readings. -/
public theorem fiberDisplacement_original (box : Box) (index : Fin 6) {labels : Fin 4 → Bool}
    (fiber : Tetrahedron.Fiber labels) (axis : Fin 3) :
    fiberDisplacement fiber (box.tetrahedronVertices index) axis =
      fiber.last.affine (box.tetrahedronCoordinate index axis) -
        fiber.first.affine (box.tetrahedronCoordinate index axis) := by
  unfold fiberDisplacement
  rw [spatialCoordinate_position, spatialCoordinate_position]

/-- Changes in the original affine clock give the same coordinate factor in every original axis. -/
private theorem atTime_coordinate_gap (box : Box) (index : Fin 6) {labels : Fin 4 → Bool}
    (fiber : Tetrahedron.Fiber labels) {first last : Rational}
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) (axis : Fin 3) :
    spatialCoordinate ((fiber.atTime last lastInside.1 lastInside.2).position (box.tetrahedronVertices index)) axis -
      spatialCoordinate ((fiber.atTime first firstInside.1 firstInside.2).position
        (box.tetrahedronVertices index)) axis =
      (last - first) * fiberDisplacement fiber (box.tetrahedronVertices index) axis := by
  rw [spatialCoordinate_position, spatialCoordinate_position, fiberDisplacement_original,
    fiber.atTime_affine, fiber.atTime_affine]
  ring1

/-- A barycentric position in an original tetrahedron stays in the original box. -/
private theorem position_inside (box : Box) (index : Fin 6) (point : Barycentric) :
    box.Contains (spatialCoordinate (point.position (box.tetrahedronVertices index))) := by
  intro axis
  rw [spatialCoordinate_position]
  exact box.tetrahedron_contains index point axis

/-- A forward lower secant bound up to an interior clock bounds the original directional derivative.

The finite calculation uses a positive rational clock step chosen from a
putative derivative gap and the exact quadratic polynomial remainder.
It uses the original box coordinate magnitudes and widths.
-/
public theorem fiberDerivative_ge_of_forward_secants {equation : Sparse Rational 3} (box : Box)
    (index : Fin 6) {labels : Fin 4 → Bool} (fiber : Tetrahedron.Fiber labels)
    {first right floor radius span : Rational} (firstInside : 0 ≤ first) (ordered : first < right)
    (rightInside : right ≤ 1) (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius)
    (widths : ∀ axis, (box.axis axis).width ≤ span)
    (paid : ∀ next, first < next → next ≤ right →
      (next - first) * floor ≤ fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) next -
        fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) first) :
    let initial := (fiber.atTime first firstInside (ordered.le.trans rightInside)).position
      (box.tetrahedronVertices index)
    floor ≤ fiberDerivative equation fiber (box.tetrahedronVertices index) (spatialCoordinate initial) := by
  dsimp only
  let vertices := box.tetrahedronVertices index
  let initial := (fiber.atTime first firstInside (ordered.le.trans rightInside)).position vertices
  let start := spatialCoordinate initial
  let derivative := fiberDerivative equation fiber vertices start
  let coefficient := equation.secantWidthCoefficient radius
  let sum := coefficient 0 + coefficient 1 + coefficient 2
  let bound := Fraction.abs sum * span ^ 2
  change floor ≤ derivative
  apply Arithmetic.le_of_not_gt_direct
  intro assumed
  have bound_nonneg : 0 ≤ bound := Arithmetic.mul_nonneg_direct
    (Arithmetic.abs_nonneg_direct sum) (Arithmetic.sq_nonneg_direct span)
  have divisor_pos : 0 < bound + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct
    bound_nonneg (by decide +kernel)
  let gap := floor - derivative
  have gap_pos : 0 < gap := sub_pos_direct assumed
  have half_pos : 0 < gap / 2 := Field.div_pos_direct gap_pos (by decide +kernel)
  let step := min (right - first) ((gap / 2) / (bound + 1))
  have step_pos : 0 < step := Basic.lt_min (sub_pos_direct ordered)
    (Field.div_pos_direct half_pos divisor_pos)
  let next := first + step
  have next_gt : first < next := by
    apply lt_of_sub_pos_direct
    exact (show step = next - first by dsimp only [next]; ring1) ▸ step_pos
  have next_le : next ≤ right := by
    have small := Basic.min_le_left (right - first) ((gap / 2) / (bound + 1))
    exact (Arithmetic.add_le_add_direct (Basic.le_refl first) small).trans_eq
      (by ring1)
  have next_nonneg := firstInside.trans next_gt.le
  have next_upper := next_le.trans rightInside
  let final := (fiber.atTime next next_nonneg next_upper).position vertices
  let finish := spatialCoordinate final
  have clock_eq : next - first = step := by dsimp only [next]; ring1
  have gaps (axis : Fin 3) : finish axis - start axis = step * fiberDisplacement fiber vertices axis :=
    (atTime_coordinate_gap box index fiber ⟨firstInside, ordered.le.trans rightInside⟩
      ⟨next_nonneg, next_upper⟩ axis).trans (congrArg (fun gap => gap * fiberDisplacement fiber vertices axis)
        clock_eq)
  have gap_le (axis : Fin 3) : Fraction.abs (finish axis - start axis) ≤ step * span := by
    rw [gaps, abs_mul_direct,
      abs_of_nonnegative step_pos.le, fiberDisplacement_original]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (((box.axis axis).abs_sub_le_width (box.tetrahedron_contains index fiber.last axis)
        (box.tetrahedron_contains index fiber.first axis)).trans (widths axis)) step_pos.le
  have remainder := SecantRanges.abs_affineError_le_of_gaps equation
    (position_inside box index _) (position_inside box index _) magnitudes gap_le
  change Fraction.abs (SecantRanges.affineError equation start finish) ≤
    (coefficient 0 + coefficient 1 + coefficient 2) * (step * span) ^ 2 at remainder
  have enlarged : sum * (step * span) ^ 2 ≤ Fraction.abs sum * (step * span) ^ 2 :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_left sum (-sum))
      (Arithmetic.sq_nonneg_direct (step * span))
  have upper : SecantRanges.affineError equation start finish ≤ bound * step ^ 2 :=
    ((Basic.le_max_left _ _).trans (remainder.trans enlarged)).trans_eq
      (by dsimp only [bound]; ring1)
  have observed := paid next next_gt next_le
  rw [clock_eq, fiber.restrict_atTime vertices (spatialEval equation) next next_nonneg next_upper,
    fiber.restrict_atTime vertices (spatialEval equation) first firstInside (ordered.le.trans rightInside)] at observed
  change step * floor ≤ equation.eval finish - equation.eval start at observed
  have delta : equation.eval finish - equation.eval start =
      step * derivative + SecantRanges.affineError equation start finish := by
    unfold SecantRanges.affineError
    dsimp only [derivative, fiberDerivative, SecantRanges.coordinatePairing]
    rw [gaps 0, gaps 1, gaps 2]
    ring1
  have limit : step * floor ≤ step * (derivative + bound * step) := by
    rw [delta] at observed
    exact (observed.trans (Arithmetic.add_le_add_direct
      (Basic.le_refl _) upper)).trans_eq (by ring1)
  have limitRight : floor * step ≤ (derivative + bound * step) * step :=
    (mul_comm _ _).trans_le (limit.trans_eq (mul_comm _ _))
  have lower := Arithmetic.le_of_mul_le_mul_right_direct limitRight step_pos
  have gap_le_step : gap ≤ bound * step := by
    have canceled := Arithmetic.sub_le_sub_right_direct lower derivative
    exact canceled.trans_eq (by ring1)
  have step_le := Basic.min_le_right (right - first) ((gap / 2) / (bound + 1))
  have step_paid := (Field.le_div_iff_pos divisor_pos).mp step_le
  have less : bound * step < gap :=
    (show bound * step ≤ step * (bound + 1) by
      apply Arithmetic.le_of_sub_nonneg_direct
      exact (show step = step * (bound + 1) - bound * step by ring1) ▸ step_pos.le)
      |>.trans_lt (step_paid.trans_lt (Field.half_lt_self gap_pos))
  exact less.2 gap_le_step

/-- Enclose each coordinate of an original signed tetrahedral face from its vertices. -/
public def faceBox (box : Box) (index : Fin 6) {labels : Fin 4 → Bool}
    (side : Bool) (seed : { vertex : Fin 4 // labels vertex = side }) : Box :=
  ⟨fun axis => Barycentric.faceBounds (box.tetrahedronCoordinate index axis) labels side seed.val seed.property⟩

/-- Each axis of the retained face box is the hull of the original labeled vertex coordinates. -/
public theorem faceBox_axis (box : Box) (index : Fin 6) {labels : Fin 4 → Bool}
    (side : Bool) (seed : {vertex : Fin 4 // labels vertex = side}) (axis : Fin 3) :
    (faceBox box index side seed).axis axis =
      Barycentric.faceBounds (box.tetrahedronCoordinate index axis) labels side seed.val seed.property :=
  (rfl)

/-- A location supported on the original signed face stays in its retained box. -/
private theorem faceBox_contains (box : Box) (index : Fin 6) {labels : Fin 4 → Bool}
    (side : Bool) (seed : { vertex : Fin 4 // labels vertex = side }) (point : Barycentric)
    (outside : ∀ vertex, labels vertex ≠ side → point.weight vertex = 0) :
    (faceBox box index side seed).Contains (spatialCoordinate (point.position (box.tetrahedronVertices index))) := by
  intro axis
  rw [spatialCoordinate_position]
  exact point.faceBounds_affine (box.tetrahedronCoordinate index axis) labels side seed.val seed.property outside

/-- An original face range encloses the equation value at each of its barycentric points. -/
public theorem faceRange_contains {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
    {labels : Fin 4 → Bool} (side : Bool) (seed : { vertex : Fin 4 // labels vertex = side })
    (range : ValueRange equation (faceBox box index side seed)) (point : Barycentric)
    (outside : ∀ vertex, labels vertex ≠ side → point.weight vertex = 0) :
    range.range.Contains (spatialEval equation (point.position (box.tetrahedronVertices index))) :=
  range.contains (faceBox_contains box index side seed point outside)

/-- Enclose a displacement from the false face to the true face in each original coordinate. -/
public def faceDisplacements (box : Box) (index : Fin 6) {labels : Fin 4 → Bool}
    (first : { vertex : Fin 4 // labels vertex = false }) (last : { vertex : Fin 4 // labels vertex = true }) :
    Fin 3 → Bounds :=
  fun axis => Interval.Arithmetic.sub ((faceBox box index true last).axis axis)
    ((faceBox box index false first).axis axis)

/-- A vertex outside one binary face belongs to the complementary face. -/
public theorem complementaryLabel {label side : Bool} (different : label ≠ side) :
    label = !side := by
  cases side <;> cases label <;> first | exact rfl | exact (different rfl).elim

/-- Every original tetrahedral fiber has its displacement in the retained face difference intervals. -/
public theorem faceDisplacements_contains (box : Box) (index : Fin 6) {labels : Fin 4 → Bool}
    (first : { vertex : Fin 4 // labels vertex = false }) (last : { vertex : Fin 4 // labels vertex = true })
    (fiber : Tetrahedron.Fiber labels) (axis : Fin 3) :
    (faceDisplacements box index first last axis).Contains
      (fiberDisplacement fiber (box.tetrahedronVertices index) axis) := by
  have firstInside := faceBox_contains box index false first fiber.first
    (fun vertex other => fiber.first_off vertex (complementaryLabel other))
  have lastInside := faceBox_contains box index true last fiber.last
    (fun vertex other => fiber.last_off vertex (complementaryLabel other))
  exact Interval.Arithmetic.sub_contains (lastInside axis) (firstInside axis)

/-- Strict enclosure signs on the retained face boxes certify the original complementary face signs. -/
public theorem faceSignsOfBoxes (equation : Sparse Rational 3) (box : Box) (index : Fin 6)
    {labels : Fin 4 → Bool} (first : { vertex : Fin 4 // labels vertex = false })
    (last : { vertex : Fin 4 // labels vertex = true })
    (firstRange : ValueRange equation (faceBox box index false first))
    (lastRange : ValueRange equation (faceBox box index true last))
    (negative : firstRange.range.upper < 0) (positive : 0 < lastRange.range.lower) :
    FaceSigns (box.tetrahedronVertices index) labels (spatialEval equation) := by
  constructor
  · intro point off
    have inside := faceBox_contains box index false first point
      (fun vertex other => off vertex (complementaryLabel other))
    exact (firstRange.contains inside).2.trans_lt negative
  · intro point off
    have inside := faceBox_contains box index true last point
      (fun vertex other => off vertex (complementaryLabel other))
    exact positive.trans_le (lastRange.contains inside).1

namespace SecantRanges

/-- The exact difference factor on the original affine clock stays in the retained directional range. -/
public theorem restrict_factor {equation : Sparse Rational 3} {box : Box} {labels : Fin 4 → Bool}
    (saved : SecantRanges equation box) (displacement : Fin 3 → Bounds)
    (index : Fin 6) (fiber : Tetrahedron.Fiber labels)
    (vectorInside : ∀ axis, (displacement axis).Contains (fiberDisplacement fiber (box.tetrahedronVertices index) axis))
    {first last : Rational} (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) :
    ∃ slope, (saved.directional displacement).Contains slope ∧
      fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) last -
        fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) first = (last - first) * slope := by
  let vertices := box.tetrahedronVertices index
  rw [fiber.restrict_atTime vertices _ first firstInside.1 firstInside.2,
    fiber.restrict_atTime vertices _ last lastInside.1 lastInside.2]
  let firstPoint := (fiber.atTime first firstInside.1 firstInside.2).position vertices
  let lastPoint := (fiber.atTime last lastInside.1 lastInside.2).position vertices
  change ∃ slope, (saved.directional displacement).Contains slope ∧
    equation.eval (spatialCoordinate lastPoint) - equation.eval (spatialCoordinate firstPoint) =
      (last - first) * slope
  apply saved.factor displacement (position_inside box index _) (position_inside box index _) vectorInside
  exact atTime_coordinate_gap box index fiber firstInside lastInside

/-- The exact fiber difference uses one original enclosed secant factor per axis.

All three factors act on the displacement of the same original pair
of fiber endpoints. They also remain available when the clock gap is zero.
-/
public theorem restrict_coordinateFactors {equation : Sparse Rational 3} {box : Box} {labels : Fin 4 → Bool}
    (saved : SecantRanges equation box) (index : Fin 6) (fiber : Tetrahedron.Fiber labels)
    {first last : Rational} (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) :
    ∃ factors : Fin 3 → Rational, (∀ axis, (saved axis).range.Contains (factors axis)) ∧
      fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) last -
        fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) first =
          (last - first) * coordinatePairing (fiberDisplacement fiber (box.tetrahedronVertices index)) factors := by
  let vertices := box.tetrahedronVertices index
  rw [fiber.restrict_atTime vertices _ first firstInside.1 firstInside.2,
    fiber.restrict_atTime vertices _ last lastInside.1 lastInside.2]
  let firstPoint := spatialCoordinate ((fiber.atTime first firstInside.1 firstInside.2).position vertices)
  let lastPoint := spatialCoordinate ((fiber.atTime last lastInside.1 lastInside.2).position vertices)
  rcases saved.coordinateFactors
      (position_inside box index (fiber.atTime first firstInside.1 firstInside.2))
      (position_inside box index (fiber.atTime last lastInside.1 lastInside.2)) with
    ⟨factors, factorsInside, exactFactors⟩
  change ∃ factors : Fin 3 → Rational, (∀ axis, (saved axis).range.Contains (factors axis)) ∧
      equation.eval lastPoint - equation.eval firstPoint =
        (last - first) * coordinatePairing (fiberDisplacement fiber vertices) factors
  have same : equation.eval lastPoint - equation.eval firstPoint =
      coordinatePairing (fun axis => lastPoint axis - firstPoint axis) factors := exactFactors
  refine ⟨factors, factorsInside, ?_⟩
  have gaps (axis : Fin 3) : lastPoint axis - firstPoint axis =
      (last - first) * fiberDisplacement fiber vertices axis :=
    atTime_coordinate_gap box index fiber firstInside lastInside axis
  rw [same, coordinatePairing, coordinatePairing, gaps 0, gaps 1, gaps 2]
  ring1

/-- Positive secants certify increase on the original affine clock of a tetrahedral fiber. -/
public theorem restrict_lt {equation : Sparse Rational 3} {box : Box} {labels : Fin 4 → Bool}
    (saved : SecantRanges equation box) (displacement : Fin 3 → Bounds)
    (strict : 0 < (saved.directional displacement).lower) (index : Fin 6)
    (fiber : Tetrahedron.Fiber labels)
    (vectorInside : ∀ axis, (displacement axis).Contains (fiberDisplacement fiber (box.tetrahedronVertices index) axis))
    {first last : Rational} (firstLower : 0 ≤ first) (lastUpper : last ≤ 1) (ordered : first < last) :
    fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) first <
      fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) last := by
  have firstInside := And.intro firstLower (ordered.le.trans lastUpper)
  have lastInside := And.intro (firstLower.trans ordered.le) lastUpper
  rcases saved.restrict_factor displacement index fiber vectorInside firstInside lastInside with
    ⟨slope, slopeInside, same⟩
  apply lt_of_sub_pos_direct
  rw [same]
  exact mul_pos_direct (sub_pos_direct ordered) (strict.trans_le slopeInside.1)

/-- Certify every original fiber in the tetrahedron from a single retained positive direction range. -/
public theorem restrict_lt_of_faces {equation : Sparse Rational 3} {box : Box} {labels : Fin 4 → Bool}
    (saved : SecantRanges equation box) (index : Fin 6)
    (firstVertex : { vertex : Fin 4 // labels vertex = false })
    (lastVertex : { vertex : Fin 4 // labels vertex = true })
    (strict : 0 < (saved.directional (faceDisplacements box index firstVertex lastVertex)).lower)
    (fiber : Tetrahedron.Fiber labels) {first last : Rational}
    (firstLower : 0 ≤ first) (lastUpper : last ≤ 1) (ordered : first < last) :
    fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) first <
      fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) last :=
  saved.restrict_lt _ strict index fiber (faceDisplacements_contains box index firstVertex lastVertex fiber)
    firstLower lastUpper ordered

end SecantRanges

end Purelib.Geometry.Surfaces.Implicit

namespace Purelib.Geometry.Space.Box.TetrahedronLocation

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Surfaces.Implicit (SecantRanges spatialEval spatialEval_coordinates)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The sampled affine interpolant has an original secant factor on every coordinate line of one tetrahedron.

Both observations use the same original tetrahedron and exact vertex
sample function. The interval may come from a common enclosing
regularity box, even when another mesh uses different leaves.
-/
public theorem affine_axisFactor {equation : Sparse Rational 3} {domain leaf : Box}
    (saved : SecantRanges equation domain) (proper : leaf.Proper) (enclosed : leaf.Refines domain)
    {first last : Fin 3 → Rational} (left : leaf.TetrahedronLocation first)
    (right : leaf.TetrahedronLocation last) (index : right.index = left.index) (axis : Fin 3)
    (same : ∀ other, other ≠ axis → first other = last other) (values : Fin 4 → Rational)
    (reads : ∀ vertex, values vertex = spatialEval equation (leaf.tetrahedronVertices left.index vertex)) :
    ∃ factor, (saved axis).range.Contains factor ∧
      right.barycentric.affine values - left.barycentric.affine values = (last axis - first axis) * factor := by
  let edge := Box.tetrahedronAxisEdge left.index axis
  let lower := fun other => leaf.tetrahedronCoordinate left.index other edge.1
  let upper := fun other => leaf.tetrahedronCoordinate left.index other edge.2
  have physical (other : Fin 3) :
      upper other - lower other = if other = axis then (leaf.axis axis).width else 0 :=
    leaf.tetrahedronAxisEdge_gap left.index axis other
  have off (other : Fin 3) (different : other ≠ axis) : lower other = upper other := by
    have zero := physical other
    rw [ite_eq_right different] at zero
    exact ((show upper other = (upper other - lower other) + lower other by ring1).trans
      (congrArg (fun value => value + lower other) zero)).trans (zero_add _) |>.symm
  obtain ⟨factor, inside, slope⟩ := saved.axisFactor axis
    (enclosed.contains (fun other => leaf.tetrahedronCoordinate_contains left.index other edge.1))
    (enclosed.contains (fun other => leaf.tetrahedronCoordinate_contains left.index other edge.2)) off
  have difference : values edge.2 - values edge.1 = (leaf.axis axis).width * factor := by
    rw [reads edge.2, reads edge.1, leaf.tetrahedronVertices_eq, leaf.tetrahedronVertices_eq,
      spatialEval_coordinates equation upper, spatialEval_coordinates equation lower, slope, physical axis,
      ite_eq_left (Eq.refl axis)]
  have firstRead := sumFin_congr (fun vertex => congrArg (fun weight => weight * values vertex)
    (leaf.tetrahedronWeights_of_location proper left vertex))
  have lastRead := sumFin_congr (fun vertex => congrArg (fun weight => weight * values vertex)
    (leaf.tetrahedronWeights_of_location proper right vertex))
  have width : 0 < (leaf.axis axis).width := Arithmetic.sub_pos_direct (proper axis)
  refine ⟨factor, inside, ?_⟩
  change (sumFin fun vertex => right.barycentric.weight vertex * values vertex) -
    (sumFin fun vertex => left.barycentric.weight vertex * values vertex) = _
  rw [← firstRead, ← lastRead, index, leaf.tetrahedronAffine_axis_gap left.index axis first last same values]
  change ((last axis - first axis) / (leaf.axis axis).width) * (values edge.2 - values edge.1) = _
  rw [difference, ← mul_assoc, Fraction.Field.div_mul_cancel_of_ne _ _ width.ne']


end Purelib.Geometry.Space.Box.TetrahedronLocation
