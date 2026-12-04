module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clearance
import Purelib.Tactic.Ring

/-! # Selecting an interior sample of the original implicit crossing -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open TetrahedronInspection (Inspection MixedAttempt VertexReadings)
open Purelib.Polynomial.Multivariate (Sparse)

namespace TetrahedronInspection.MixedAttempt

variable {box : Box} {equation : Sparse Rational 3} {index : Fin 6}
  {readings : VertexReadings equation box index}

/-- A residual below this cutoff pays the original face signs and transverse derivative. -/
public def samplingClearance (attempt : MixedAttempt readings) : Rational :=
  let separation := (Inspection.mixed readings attempt).clearance
  match attempt.regularity with
  | none => separation
  | some regularity => min separation regularity.derivativeCutoff

/-- Choose a depth for the retained original slope and a requested positive residual bound. -/
@[expose] public def residualDepth (attempt : MixedAttempt readings) (margin : Rational) : Nat :=
  firstQuarterBelow (attempt.slope.magnitude ^ 2) 0 (margin ^ 2)

/-- The chosen depth bounds the original residual below the sampling clearance. -/
public def interiorDepth (attempt : MixedAttempt readings) : Nat :=
  attempt.residualDepth attempt.samplingClearance

end TetrahedronInspection.MixedAttempt

namespace SectionInput.Prepared.FaceLift

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

/-- Read the sampling clearance of the lift's exact original mixed inspection. -/
public def samplingClearance (lifted : FaceLift prepared index weights) : Rational :=
  lifted.attempt.samplingClearance

/-- The admitted crossing has positive sampling clearance. -/
public theorem samplingClearance_pos (lifted : FaceLift prepared index weights) : 0 < lifted.samplingClearance := by
  have positive := (Inspection.mixed lifted.readings lifted.attempt).clearance_pos lifted.admitted
  cases mode : lifted.attempt.regularity with
  | none => rw [samplingClearance, MixedAttempt.samplingClearance, mode]; exact positive
  | some regularity =>
    rw [samplingClearance, MixedAttempt.samplingClearance, mode]
    exact Basic.lt_min positive regularity.derivativeCutoff_pos

/-- The sampling clearance is bounded by the original separations on the two faces. -/
public theorem samplingClearance_le (lifted : FaceLift prepared index weights) :
    lifted.samplingClearance ≤ (Inspection.mixed lifted.readings lifted.attempt).clearance := by
  cases mode : lifted.attempt.regularity with
  | none => rw [samplingClearance, MixedAttempt.samplingClearance, mode]
  | some _ => rw [samplingClearance, MixedAttempt.samplingClearance, mode]; exact Basic.min_le_left _ _

/-- Apply the original mixed inspection's depth selector to the requested residual. -/
public def residualDepth (lifted : FaceLift prepared index weights) (margin : Rational) : Nat :=
  lifted.attempt.residualDepth margin

/-- The chosen depth bounds the original residual below the sampling clearance. -/
public def interiorDepth (lifted : FaceLift prepared index weights) : Nat :=
  lifted.attempt.interiorDepth

/-- A lifted point uses the sampling depth of its retained original inspection. -/
public theorem interiorDepth_eq_attempt (lifted : FaceLift prepared index weights) :
    lifted.interiorDepth = lifted.attempt.interiorDepth := (rfl)

/-- The selected interior depth has squared allowance smaller than the original clearance squared. -/
public theorem interiorDepth_residualAllowance (lifted : FaceLift prepared index weights) :
    quarterRadius (lifted.attempt.slope.magnitude ^ 2) lifted.interiorDepth < lifted.samplingClearance ^ 2 :=
  firstQuarterBelow_accurate _ (Arithmetic.sq_nonneg_direct _) 0 _
    (Arithmetic.pow_pos_direct lifted.samplingClearance_pos 2)

/-- The initial clock interval has width one for every original lifted fiber. -/
public theorem clock_width (lifted : FaceLift prepared index weights) :
    lifted.crossing.interval.width = 1 := by
  let interval := lifted.crossing.interval
  let cover := lifted.crossing_interval
  have lower : interval.lower = 0 := Basic.le_antisymm interval.lower 0
    ((cover 0).mpr ⟨Basic.le_refl _, by decide⟩).1
    ((cover interval.lower).mp ⟨Basic.le_refl _, interval.valid⟩).1
  have upper : interval.upper = 1 := Basic.le_antisymm interval.upper 1
    ((cover interval.upper).mp ⟨interval.valid, Basic.le_refl _⟩).2
    ((cover 1).mpr ⟨by decide, Basic.le_refl _⟩).2
  change interval.upper - interval.lower = 1
  rw [lower, upper]
  decide

/-- Choose enough midpoint rounds for the original unit bracket to have the requested positive width. -/
public def bracketDepth (width : Rational) : Nat :=
  firstQuarterBelow 1 0 (width ^ 2)

/-- The actual retained bracket width is less than the requested width at sufficient depth. -/
public theorem CrossingSample.width_lt {lifted : FaceLift prepared index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) {width : Rational} (positive : 0 < width)
    (sufficient : bracketDepth width ≤ depth) :
    sample.bracket.interval.width < width := by
  have oneNonneg : (0 : Rational) ≤ 1 := by decide +kernel
  have selected := firstQuarterBelow_accurate 1 oneNonneg 0 (width ^ 2)
    (Arithmetic.exact_rational_sq_pos positive.ne')
  have paid := (quarterRadius_antitone oneNonneg sufficient).trans_lt selected
  have actual := lifted.crossing.refine_latest_width_sq depth
  rw [← sample.bracket_eq, lifted.clock_width, show (1 : Rational) ^ 2 = 1 by decide +kernel] at actual
  exact Bounds.Square.lt_of_sq_lt_sq_of_nonneg positive.le (actual.trans_lt paid)

/-- The same sample evaluated in its original tetrahedron gives the cached polynomial residual. -/
private theorem CrossingSample.value_eq_barycentric {lifted : FaceLift prepared index weights}
    {depth : Nat} (sample : lifted.CrossingSample depth) :
    sample.bracket.lowerValue = spatialEval equation (sample.barycentric.position
      ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell))) := by
  let child := input.partition.leaves.get (divNat lifted.cell)
  let native := modNat lifted.cell
  let coords := fun axis => sample.barycentric.affine (child.tetrahedronCoordinate native axis)
  have same : equation.eval sample.point = equation.eval coords :=
    equation.eval_congr _ _ sample.point_eq
  have position : sample.barycentric.position (child.tetrahedronVertices native) =
      ⟨coords 0, coords 1, coords 2⟩ :=
    child.tetrahedron_position_eq native sample.barycentric
  exact sample.value_eq.trans (same.trans
    ((spatialEval_coordinates equation coords).symm.trans (congrArg (spatialEval equation) position.symm)))

/-- The actual retained lower residual has the original slope's squared quarter-radius allowance. -/
public theorem CrossingSample.residualSq_le_quarterRadius {lifted : FaceLift prepared index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) :
    sample.bracket.lowerValue ^ 2 ≤ quarterRadius (lifted.attempt.slope.magnitude ^ 2) depth := by
  have residual := sample.residual_sq
  rw [lifted.clock_width, show (1 : Rational) ^ 2 = 1 by decide] at residual
  have scale : lifted.attempt.slope.magnitude ^ 2 * quarterRadius 1 depth =
      quarterRadius (lifted.attempt.slope.magnitude ^ 2) depth := by
    rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    ring1
  rw [scale] at residual
  exact residual

/-- At sufficient depth the actual cached residual is smaller than the requested positive bound. -/
public theorem CrossingSample.residual_lt {lifted : FaceLift prepared index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) {separation : Rational} (positive : 0 < separation)
    (sufficient : lifted.residualDepth separation ≤ depth) :
    Fraction.abs sample.bracket.lowerValue < separation := by
  have selectedAt := firstQuarterBelow_accurate (lifted.attempt.slope.magnitude ^ 2)
    (Arithmetic.sq_nonneg_direct _) 0 (separation ^ 2) (Arithmetic.exact_rational_sq_pos positive.ne')
  have selected := (quarterRadius_antitone (Arithmetic.sq_nonneg_direct lifted.attempt.slope.magnitude)
    sufficient).trans_lt selectedAt
  have below : sample.bracket.lowerValue ^ 2 < separation ^ 2 :=
    sample.residualSq_le_quarterRadius.trans_lt selected
  rw [← Bounds.Abs.abs_sq_direct] at below
  exact Bounds.Square.lt_of_sq_lt_sq_of_nonneg positive.le below

/-- The original retained lower sample is within the computed sampling clearance at sufficient depth. -/
public theorem CrossingSample.residual_small {lifted : FaceLift prepared index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) (sufficient : lifted.interiorDepth ≤ depth) :
    Fraction.abs sample.bracket.lowerValue < lifted.samplingClearance :=
  sample.residual_lt lifted.samplingClearance_pos sufficient

/-- Starting at the computed finite depth, the lower-endpoint sample has a strictly interior clock. -/
public theorem CrossingSample.clock_interior {lifted : FaceLift prepared index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) (sufficient : lifted.interiorDepth ≤ depth) :
    0 < sample.bracket.interval.lower ∧ sample.bracket.interval.lower < 1 := by
  let inspection := Inspection.mixed lifted.readings lifted.attempt
  have small := (sample.residual_small sufficient).trans_le lifted.samplingClearance_le
  have covered : Fraction.abs (spatialEval equation (sample.barycentric.position
      ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)))) <
      inspection.clearance := sample.value_eq_barycentric ▸ small
  let located := inspection.locateCrossing lifted.admitted sample.barycentric covered
  have mass : sample.barycentric.mass lifted.readings.label true = sample.bracket.interval.lower := by
    rw [sample.barycentric_eq]
    exact (lifted.point.fiber lifted.readings.label lifted.mixed).atTime_mass
      sample.bracket.interval.lower sample.clock.1 sample.clock.2
  have mixed : sample.barycentric.Mixed lifted.readings.label := located.mixed
  exact ⟨mass ▸ mixed.2, mass ▸ mixed.clock_lt_one⟩

/-- The original admitted clock floor gives a common derivative estimate at depth sufficient for sampling. -/
public theorem CrossingSample.fiberDerivative_ge {lifted : FaceLift prepared index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) (sufficient : lifted.interiorDepth ≤ depth) :
    lifted.attempt.clockFloor / 2 ≤ fiberDerivative equation (lifted.point.fiber lifted.readings.label lifted.mixed)
      ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)) sample.point := by
  let child := input.partition.leaves.get (divNat lifted.cell)
  let native := modNat lifted.cell
  let fiber := lifted.point.fiber lifted.readings.label lifted.mixed
  cases mode : lifted.attempt.regularity with
  | none =>
    have positive := lifted.admitted.clockPositive
    rw [lifted.attempt.clockFloor_of_none mode] at positive
    have inside (axis : Fin 3) : (child.axis axis).Contains (sample.point axis) := by
      rw [sample.point_eq axis]
      exact child.tetrahedron_contains native sample.barycentric axis
    rw [lifted.attempt.clockFloor_of_none mode]
    have half : lifted.attempt.slope.lower / 2 ≤ lifted.attempt.slope.lower := by
      apply (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 2)).2
      have ordered := Arithmetic.add_le_add_direct (Basic.le_refl lifted.attempt.slope.lower) positive.le
      have unchanged : lifted.attempt.slope.lower + 0 = lifted.attempt.slope.lower := by ring1
      exact (unchanged.symm.trans_le ordered).trans_eq (by ring1)
    exact half.trans (lifted.attempt.fiberDerivative_contains fiber inside).1
  | some regularity =>
    have small := sample.residual_small sufficient
    rw [samplingClearance, MixedAttempt.samplingClearance, mode] at small
    have paid := regularity.derivative_ge fiber sample.bracket.interval.lower sample.clock.1 sample.clock.2
      (sample.bracket.lower_eq ▸ small.trans_le (Basic.min_le_right _ _))
    let coordinates := fun axis => sample.barycentric.affine (child.tetrahedronCoordinate native axis)
    have shape : (sample.barycentric.position (child.tetrahedronVertices native)) =
        ⟨coordinates 0, coordinates 1, coordinates 2⟩ :=
      child.tetrahedron_position_eq native sample.barycentric
    have same (axis : Fin 3) :
        spatialCoordinate (sample.barycentric.position (child.tetrahedronVertices native)) axis = sample.point axis :=
      (congrArg (fun pos => spatialCoordinate pos axis) shape).trans
        ((spatialCoordinate_assembled coordinates axis).trans (sample.point_eq axis).symm)
    have derivative_eq : fiberDerivative equation fiber (child.tetrahedronVertices native)
        (spatialCoordinate (sample.barycentric.position (child.tetrahedronVertices native))) =
        fiberDerivative equation fiber (child.tetrahedronVertices native) sample.point := by
      have reads (axis : Fin 3) := (equation.coordinateDerivative axis).eval_congr _ _ same
      dsimp only [fiberDerivative, SecantRanges.coordinatePairing]
      rw [reads 0, reads 1, reads 2]
    rw [sample.barycentric_eq] at derivative_eq
    rw [lifted.attempt.clockFloor_of_some mode]
    exact paid.trans_eq derivative_eq

/-- At the computed interior depth the actual original derivative along the fiber is positive. -/
public theorem CrossingSample.fiberDerivative_pos {lifted : FaceLift prepared index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) (sufficient : lifted.interiorDepth ≤ depth) :
    0 < fiberDerivative equation (lifted.point.fiber lifted.readings.label lifted.mixed)
      ((input.partition.leaves.get (divNat lifted.cell)).tetrahedronVertices (modNat lifted.cell)) sample.point :=
  (Field.div_pos_direct lifted.admitted.clockPositive (by decide +kernel)).trans_le
    (sample.fiberDerivative_ge sufficient)

end SectionInput.Prepared.FaceLift

end Purelib.Geometry.Surfaces.Implicit
