module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialRefinement
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.TangentFrameBound
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Bounds.Abs
import Purelib.LinearAlgebra.Coordinates3.Vector.Rational
import Purelib.Tactic.Ring

/-! # Spatial denominator bounds from the admitted original implicit face

The retained clock floor bounds the actual gradient pairing after the
original residual cutoff. The original leaf widths bound the Euclidean
quadrance of the transversal. Every auxiliary read is a left tag of a
positive-width cell, so the squared pivot term pays a grid-specific floor.
At clock depth one past admission, the original frame volume pays a
second coefficient. Together both coefficients give a common bound at
every rational auxiliary time.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Transversal (WeightedInput WeightedVariation)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights}
  {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
  {jet : PolynomialJet first} {quarter : QuarterPeriod.Quadrature}

/-- Sum the squared original leaf widths in the three ambient axes. -/
private def widthQuadrance (seed : FaceLift prepared index weights) : Rational :=
  let widths := fun axis => ((input.partition.leaves.get (divNat seed.cell)).axis axis).width
  widths 0 ^ 2 + widths 1 ^ 2 + widths 2 ^ 2

/-- The prepared proper leaf gives a positive sum of the squared original widths. -/
private theorem widthQuadrance_pos (seed : FaceLift prepared index weights) : 0 < seed.widthQuadrance := by
  let leaf := input.partition.leaves.get (divNat seed.cell)
  let widths := fun axis => (leaf.axis axis).width
  have proper := input.partition.leaf_proper prepared.proper (List.getElem_mem (divNat seed.cell).isLt)
  have positive : 0 < widths 0 := Arithmetic.sub_pos_direct (proper 0)
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (Arithmetic.pow_pos_direct positive 2)
      (Arithmetic.sq_nonneg_direct (widths 1))) (Arithmetic.sq_nonneg_direct (widths 2))

/-- The original positive clock floor pays half as a derivative margin. -/
private theorem pivot_positive (seed : FaceLift prepared index weights) : 0 < seed.attempt.clockFloor / 2 :=
  Field.div_pos_direct seed.admitted.clockPositive (by decide +kernel)

/-- A positive upper quadrance bound follows from the three original coordinate widths. -/
private theorem clockDirection_quadrance_le (lifted : FaceLift prepared index weights) :
    lifted.clockDirection.quadrance ≤ lifted.widthQuadrance := by
  let widths := fun axis => ((input.partition.leaves.get (divNat lifted.cell)).axis axis).width
  have coordinate (axis : Fin 3) :
      (spatialCoordinate lifted.clockDirection axis) ^ 2 ≤ (widths axis) ^ 2 := by
    have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
      (lifted.spatialClockDirection_abs_le axis) 2
    rwa [Bounds.Abs.abs_sq_direct] at squared
  have reading : lifted.clockDirection.quadrance =
      (spatialCoordinate lifted.clockDirection 0) ^ 2 + (spatialCoordinate lifted.clockDirection 1) ^ 2 +
        (spatialCoordinate lifted.clockDirection 2) ^ 2 := by
    let direction := lifted.clockDirection
    change direction.quadrance = direction.t ^ 2 + direction.r ^ 2 + direction.s ^ 2
    unfold Vector3.quadrance Vector3.dot
    ring1
  exact reading.trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (coordinate 0) (coordinate 1)) (coordinate 2))

/-- The original half-clock bound and transversal widths give a gradient quadrance floor. -/
private def gradientFloor (seed : FaceLift prepared index weights) : Rational :=
  (seed.attempt.clockFloor / 2) ^ 2 / seed.widthQuadrance

/-- The gradient floor is strictly positive. -/
private theorem gradientFloor_pos (seed : FaceLift prepared index weights) : 0 < seed.gradientFloor :=
  Field.div_pos_direct (Arithmetic.pow_pos_direct seed.pivot_positive 2) seed.widthQuadrance_pos

/-- A paid original gradient pairing certifies the same positive squared size lower bound. -/
private theorem gradientFloor_le (lifted : FaceLift prepared index weights) (normal : Vector3 Rational)
    (paid : lifted.attempt.clockFloor / 2 ≤ normal.dot lifted.clockDirection) :
    lifted.gradientFloor ≤ normal.quadrance := by
  let transversal := lifted.clockDirection
  have pivot := Arithmetic.pow_le_pow_direct lifted.pivot_positive.le paid 2
  have lagrange := Vector3.lagrange normal transversal
  have dotLe : normal.dot transversal ^ 2 ≤ normal.quadrance * transversal.quadrance := by
    have augmented := Arithmetic.add_le_add_direct (Basic.le_refl (normal.dot transversal ^ 2))
      (Vector3.Rational.quadrance_nonneg (normal.cross transversal))
    have unchanged : normal.dot transversal ^ 2 + 0 = normal.dot transversal ^ 2 := by ring1
    exact (unchanged.symm.trans_le augmented).trans_eq lagrange
  have paidCap := Arithmetic.mul_le_mul_of_nonneg_left_direct (lifted.clockDirection_quadrance_le)
    (Vector3.Rational.quadrance_nonneg normal)
  exact (Field.div_le_iff_pos lifted.widthQuadrance_pos).mpr (pivot.trans (dotLe.trans paidCap))

/-- The exact auxiliary left tags are separated from the endpoint by a common original cell width. -/
private theorem auxiliaryGap (quarter : QuarterPeriod.Quadrature) {cell : Cell} (belongs : cell ∈ quarter.cells) :
    (1 / 2 : Rational) ^ quarter.depth ≤ 1 - cell.start := by
  rw [← quarter.signedLength belongs]
  exact Arithmetic.sub_le_sub_right_direct (quarter.contained belongs).2.2 cell.start

/-- The common squared denominator lower bound on one original face and its retained auxiliary grid. -/
public def spatialPeriodFloor (seed : FaceLift prepared index weights) (quarter : QuarterPeriod.Quadrature) :
    Rational :=
  (seed.gradientFloor * (seed.attempt.clockFloor / 2) ^ 2 * ((1 / 2 : Rational) ^ quarter.depth) ^ 2) ^ 2

/-- The admitted clock and auxiliary grid give a positive squared denominator floor. -/
public theorem spatialPeriodFloor_pos (seed : FaceLift prepared index weights) (quarter : QuarterPeriod.Quadrature) :
    0 < seed.spatialPeriodFloor quarter := by
  exact Arithmetic.pow_pos_direct (Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct seed.gradientFloor_pos (Arithmetic.pow_pos_direct seed.pivot_positive 2))
    (Arithmetic.pow_pos_direct (Arithmetic.pow_pos_direct (by decide +kernel) quarter.depth) 2)) 2

/-- A sufficiently refined original crossing pays the same computed floor at each original auxiliary tag. -/
private theorem periodFloor_le_crossing {coordinates : ConvexWeights} {depth : Nat}
    (sample : (seed.withWeights coordinates).CrossingSample depth) (jet : PolynomialJet first)
    (sufficient : (seed.withWeights coordinates).interiorDepth ≤ depth) (scale : Rational)
    {cell : Cell} (belongs : cell ∈ quarter.cells) :
    seed.spatialPeriodFloor quarter ≤ (sample.weightedPeriodInput jet rfl scale cell.start).denominator ^ 2 := by
  let lifted := seed.withWeights coordinates
  let normal := PolynomialJet.gradient first 2 sample.point
  let pivot := seed.attempt.clockFloor / 2
  let gap := (1 / 2 : Rational) ^ quarter.depth
  have paid : pivot ≤ normal.dot lifted.clockDirection := sample.gradient_dot_clockDirection_ge first sufficient
  have size : seed.gradientFloor ≤ normal.quadrance := gradientFloor_le lifted normal paid
  have p2 := Arithmetic.pow_le_pow_direct seed.pivot_positive.le paid 2
  have gapPos : 0 < gap := Arithmetic.pow_pos_direct (by decide +kernel) _
  have gap2 := Arithmetic.pow_le_pow_direct gapPos.le (auxiliaryGap quarter belongs) 2
  have pivotTerm := Arithmetic.mul_le_mul_direct p2 gap2 (Arithmetic.sq_nonneg_direct _)
    (Arithmetic.sq_nonneg_direct _)
  let volume := Vector3.determinant (lifted.chartTangent 0 sample.bracket.interval.lower)
    (lifted.chartTangent 1 sample.bracket.interval.lower) lifted.clockDirection
  have areaNonneg := Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct
    (Arithmetic.sq_nonneg_direct volume) (Vector3.Rational.quadrance_nonneg normal))
    (Arithmetic.sq_nonneg_direct cell.start)
  have weighted := Arithmetic.add_le_add_direct pivotTerm areaNonneg
  rw [show pivot ^ 2 * gap ^ 2 + 0 = pivot ^ 2 * gap ^ 2 by ring1] at weighted
  have leftNonneg : 0 ≤ pivot ^ 2 * gap ^ 2 :=
    Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _)
  have denominator := Arithmetic.mul_le_mul_direct size weighted leftNonneg (Vector3.Rational.quadrance_nonneg normal)
  rw [sample.weightedPeriodInput_eq (seed := seed) jet rfl scale cell.start, WeightedInput.denominator_eq,
    Transversal.periodDenominator_def]
  unfold spatialPeriodFloor
  have scaled :
      seed.gradientFloor * pivot ^ 2 * gap ^ 2 ≤ normal.quadrance *
        ((normal.dot lifted.clockDirection) ^ 2 * (1 - cell.start) ^ 2 +
          volume ^ 2 * normal.quadrance * cell.start ^ 2) :=
    (Fraction.Field.mul_assoc _ _ _).trans_le denominator
  exact Arithmetic.pow_le_pow_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct seed.gradientFloor_pos.le
      (Arithmetic.sq_nonneg_direct _)) (Arithmetic.sq_nonneg_direct _)) scaled 2

namespace CurvatureObservation.Sample

/-- Every retained signed curvature sample pays the original face's computed squared floor. -/
public theorem spatialPeriodFloor_le {extraDepth : Nat} {row column : Cell}
    (sample : Sample seed jet quarter extraDepth row column) {cell : Cell} (belongs : cell ∈ quarter.cells) :
    seed.spatialPeriodFloor quarter ≤ (sample.periodInput cell.start).denominator ^ 2 := by
  rw [sample.periodInput_eq]
  rcases sample with ⟨point, _, lift, chart, cellEq, crossing, _, _, _, _⟩
  rcases chart with ⟨scaleInside, chordInside, rfl⟩
  exact periodFloor_le_crossing (coordinates := radialConvexWeights point scaleInside chordInside)
    crossing jet (Nat.le_add_right _ _) point.x belongs

end CurvatureObservation.Sample

/-- Compute the weighted variation from the same retained jet and the admitted original face floor. -/
public def prepareSpatialVariation (seed : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    (jet : PolynomialJet first) (quarter : QuarterPeriod.Quadrature) :
    WeightedVariation (weightedInputRadiusSq jet) (seed.spatialPeriodFloor quarter) :=
  Transversal.weightedVariation _ _ (weightedInputRadiusSq_nonneg jet) (seed.spatialPeriodFloor_pos quarter)

/-- The minimum of the original two quadratic coefficient floors. -/
private def periodCoefficientFloor (seed : FaceLift prepared index weights) : Rational :=
  min ((seed.attempt.clockFloor / 2) ^ 2) (seed.chartFrameFloor ^ 2 * seed.gradientFloor)

/-- Both original quadratic coefficients have strictly positive lower bounds. -/
private theorem periodCoefficientFloor_pos (seed : FaceLift prepared index weights) :
    0 < seed.periodCoefficientFloor :=
  Basic.lt_min (Arithmetic.pow_pos_direct seed.pivot_positive 2)
    (Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct seed.chartFrameFloor_pos 2) seed.gradientFloor_pos)

/-- The original positive denominator floor is uniform over the auxiliary clock. -/
public def uniformPeriodDenominatorFloor (seed : FaceLift prepared index weights) : Rational :=
  seed.gradientFloor * (seed.periodCoefficientFloor / 2)

/-- The original pivot and frame admission make the uniform denominator floor strictly positive. -/
public theorem uniformPeriodDenominatorFloor_pos (seed : FaceLift prepared index weights) :
    0 < seed.uniformPeriodDenominatorFloor :=
  Arithmetic.mul_pos_direct seed.gradientFloor_pos (Field.div_pos_direct seed.periodCoefficientFloor_pos
    (by decide +kernel))

/-- A squared denominator floor common to every auxiliary time on the original admitted face. -/
public def uniformSpatialPeriodFloor (seed : FaceLift prepared index weights) : Rational :=
  seed.uniformPeriodDenominatorFloor ^ 2

/-- Original pivot and frame admission give a strictly positive uniform squared floor. -/
public theorem uniformSpatialPeriodFloor_pos (seed : FaceLift prepared index weights) :
    0 < seed.uniformSpatialPeriodFloor :=
  Arithmetic.pow_pos_direct seed.uniformPeriodDenominatorFloor_pos 2

/-- The same uniform bound pays the actual two clock-weighted terms on the lifted original face. -/
private theorem uniformPeriodDenominatorFloor_le_crossing {coordinates : ConvexWeights} {depth : Nat}
    (sample : (seed.withWeights coordinates).CrossingSample depth) (jet : PolynomialJet first)
    (sufficient : (seed.withWeights coordinates).interiorDepth + 1 ≤ depth) (scale auxiliary : Rational) :
    seed.uniformPeriodDenominatorFloor ≤ (sample.weightedPeriodInput jet rfl scale auxiliary).denominator := by
  let lifted := seed.withWeights coordinates
  let normal := PolynomialJet.gradient first 2 sample.point
  let clock := sample.bracket.interval.lower
  let volume := Vector3.determinant (lifted.chartTangent 0 clock) (lifted.chartTangent 1 clock) lifted.clockDirection
  let coefficient := seed.periodCoefficientFloor
  have depthPaid := (Nat.le_succ lifted.interiorDepth).trans sufficient
  have pivot : seed.attempt.clockFloor / 2 ≤ normal.dot lifted.clockDirection :=
    sample.gradient_dot_clockDirection_ge first depthPaid
  have size : seed.gradientFloor ≤ normal.quadrance := gradientFloor_le lifted normal pivot
  have clockPaid := sample.clockMargin_le sufficient
  have sameMargin : lifted.clockMargin = seed.clockMargin :=
    seed.clockMargin_reweight coordinates.val coordinates.property.1 coordinates.property.2
  rw [sameMargin] at clockPaid
  have volumePaid : seed.chartFrameFloor ≤ volume := seed.chartFrameFloor_le coordinates clock clockPaid.1 clockPaid.2
  have firstCoefficient : coefficient ≤ (normal.dot lifted.clockDirection) ^ 2 :=
    (Basic.min_le_left _ _).trans (Arithmetic.pow_le_pow_direct seed.pivot_positive.le pivot 2)
  have lastCoefficient : coefficient ≤ volume ^ 2 * normal.quadrance := (Basic.min_le_right _ _).trans
    (Arithmetic.mul_le_mul_direct (Arithmetic.pow_le_pow_direct seed.chartFrameFloor_pos.le volumePaid 2)
      size seed.gradientFloor_pos.le (Arithmetic.sq_nonneg_direct _))
  have unitNorm := QuarterPeriod.floor_le_norm (parameter := 1) (lower := 1)
    (by decide +kernel) (Basic.le_refl _) (Basic.le_refl _) auxiliary
  have timeFloor : (1 / 2 : Rational) ≤ (1 - auxiliary) ^ 2 + auxiliary ^ 2 := by
    change (1 / 2 : Rational) ≤ (1 - auxiliary) ^ 2 + 1 * auxiliary ^ 2 at unitNorm
    rw [Fraction.Field.one_mul] at unitNorm
    exact unitNorm
  have quadratic : coefficient / 2 ≤
      (normal.dot lifted.clockDirection) ^ 2 * (1 - auxiliary) ^ 2 +
        volume ^ 2 * normal.quadrance * auxiliary ^ 2 := by
    calc
      coefficient / 2 = coefficient * (1 / 2) := by
        rw [Fraction.Field.div_eq_mul_inv_direct coefficient 2, Fraction.Field.div_eq_mul_inv_direct 1 2,
          Fraction.Field.one_mul]
      _ ≤ coefficient * ((1 - auxiliary) ^ 2 + auxiliary ^ 2) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct timeFloor seed.periodCoefficientFloor_pos.le
      _ = coefficient * (1 - auxiliary) ^ 2 + coefficient * auxiliary ^ 2 := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct firstCoefficient (Arithmetic.sq_nonneg_direct _))
        (Arithmetic.mul_le_mul_of_nonneg_right_direct lastCoefficient (Arithmetic.sq_nonneg_direct _))
  have nonnegative : 0 ≤ coefficient / 2 :=
    Field.div_nonneg_direct seed.periodCoefficientFloor_pos.le (by decide +kernel)
  have paid := Arithmetic.mul_le_mul_direct size quadratic nonnegative (Vector3.Rational.quadrance_nonneg normal)
  rw [sample.weightedPeriodInput_eq (seed := seed) jet rfl scale auxiliary, WeightedInput.denominator_eq,
    Transversal.periodDenominator_def]
  exact paid

namespace CurvatureObservation.Sample

/-- One extra original clock round makes the uniform floor valid at every actual auxiliary read. -/
public theorem uniformPeriodDenominatorFloor_le {extraDepth : Nat} {row column : Cell}
    (sample : Sample seed jet quarter extraDepth row column) (refined : 0 < extraDepth) (auxiliary : Rational) :
    seed.uniformPeriodDenominatorFloor ≤ (sample.periodInput auxiliary).denominator := by
  rw [sample.periodInput_eq]
  rcases sample with ⟨point, _, lift, chart, cellEq, crossing, _, _, _, _⟩
  rcases chart with ⟨scaleInside, chordInside, rfl⟩
  exact uniformPeriodDenominatorFloor_le_crossing (coordinates := radialConvexWeights point scaleInside chordInside)
    crossing jet (Nat.add_le_add_left refined _) point.x auxiliary

/-- The original sampled denominator also pays the common squared floor. -/
public theorem uniformSpatialPeriodFloor_le {extraDepth : Nat} {row column : Cell}
    (sample : Sample seed jet quarter extraDepth row column) (refined : 0 < extraDepth) (auxiliary : Rational) :
    seed.uniformSpatialPeriodFloor ≤ (sample.periodInput auxiliary).denominator ^ 2 :=
  Arithmetic.pow_le_pow_direct seed.uniformPeriodDenominatorFloor_pos.le
    (sample.uniformPeriodDenominatorFloor_le refined auxiliary) 2

end CurvatureObservation.Sample

/-- Compute the same weighted variation from the original face across all auxiliary grids. -/
public def prepareUniformSpatialVariation (seed : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    (jet : PolynomialJet first) :
    WeightedVariation (weightedInputRadiusSq jet) seed.uniformSpatialPeriodFloor :=
  Transversal.weightedVariation _ _ (weightedInputRadiusSq_nonneg jet) seed.uniformSpatialPeriodFloor_pos

/-- Uniform variation reads the original radius and common positive denominator floor. -/
public theorem prepareUniformSpatialVariation_eq (seed : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    (jet : PolynomialJet first) :
    seed.prepareUniformSpatialVariation jet =
      Transversal.weightedVariation _ _ (weightedInputRadiusSq_nonneg jet) seed.uniformSpatialPeriodFloor_pos := (rfl)

/-- The original face and jet give a single coefficient for native unweighted quarter motion. -/
public def quarterMotionRate (seed : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    (jet : PolynomialJet first) : Rational :=
  1 + (seed.prepareUniformSpatialVariation jet).rate * weightedInputRateSq jet

/-- Pay the unweighted quarter change between two actual crossings of the same original face.

A unit radial multiplier leaves the native density unchanged. The
original chart supplies both the common denominator floor and the same
dyadic bound on the two original coefficient families.
-/
public theorem crossingQuarter_sub_le {initialWeights laterWeights : ConvexWeights}
    {initialDepth laterDepth : Nat} (jet : PolynomialJet first) (quarter : QuarterPeriod.Quadrature)
    (initial : (seed.withWeights initialWeights).CrossingSample initialDepth)
    (later : (seed.withWeights laterWeights).CrossingSample laterDepth) (spatialDepth : Nat)
    (initialDeep : spatialDepth ≤ initialDepth) (laterDeep : spatialDepth ≤ laterDepth)
    (initialInterior : (seed.withWeights initialWeights).interiorDepth + 1 ≤ initialDepth)
    (laterInterior : (seed.withWeights laterWeights).interiorDepth + 1 ≤ laterDepth)
    (close : weightGap initialWeights laterWeights ≤ 5 * (1 / 2 : Rational) ^ spatialDepth) :
    let early := initial.preparePeriodDensity jet ((Nat.le_succ _).trans initialInterior)
    let late := later.preparePeriodDensity jet ((Nat.le_succ _).trans laterInterior)
    Fraction.abs (Cell.taggedReading quarter.cells late.val - Cell.taggedReading quarter.cells early.val) ≤
      seed.quarterMotionRate jet * (1 / 2 : Rational) ^ spatialDepth := by
  intro early late
  let variation := seed.prepareUniformSpatialVariation jet
  let rate := variation.rate * weightedInputRateSq jet
  let step := (1 / 2 : Rational) ^ spatialDepth
  have stepNonnegative : 0 ≤ step := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have rateNonnegative : 0 ≤ rate :=
    Arithmetic.mul_nonneg_direct variation.rate_nonnegative (weightedInputRateSq_nonneg jet)
  have coefficientNonnegative : 0 ≤ 1 + rate :=
    (zero_add (0 : Rational)).symm.trans_le
      (Arithmetic.add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 1) rateNonnegative)
  have unit : (0 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1 := by decide +kernel
  have localized {coordinates : ConvexWeights} {depth : Nat}
      (crossing : (seed.withWeights coordinates).CrossingSample depth)
      (internal : (seed.withWeights coordinates).interiorDepth + 1 ≤ depth) (time : Rational) :
      let input := crossing.weightedPeriodInput jet rfl 1 time
      input.gradient.dot input.transversal ≠ 0 ∧
        Vector3.determinant input.first input.second input.transversal ≠ 0 ∧
        seed.uniformSpatialPeriodFloor ≤ input.denominator ^ 2 := by
    intro input
    have admitted := (Nat.le_succ _).trans internal
    have interior := crossing.clock_interior admitted
    have pivot := crossing.gradient_dot_clockDirection_pos first admitted
    have determinant := (seed.withWeights coordinates).chartFrame_ne_zero _ interior.1 interior.2
    have denominator := uniformPeriodDenominatorFloor_le_crossing crossing jet internal 1 time
    have read := crossing.weightedPeriodInput_eq (seed := seed) jet rfl 1 time
    refine ⟨?_, ?_, ?_⟩
    · unfold input
      rw [read]
      exact pivot.ne'
    · unfold input
      rw [read]
      exact determinant
    · exact Arithmetic.pow_le_pow_direct seed.uniformPeriodDenominatorFloor_pos.le denominator 2
  have value {coordinates : ConvexWeights} {depth : Nat}
      (crossing : (seed.withWeights coordinates).CrossingSample depth)
      (admitted : (seed.withWeights coordinates).interiorDepth ≤ depth) (time : Rational) :
      (crossing.weightedPeriodInput jet rfl 1 time).value = (crossing.preparePeriodDensity jet admitted).val time := by
    rw [crossing.weightedPeriodInput_value (seed := seed) jet rfl 1 time, Fraction.Field.one_mul]
    exact ((crossing.preparePeriodDensity jet admitted).property time).symm
  have pointwise (cell : Cell) (member : cell ∈ quarter.cells) :
      Fraction.abs (late.val cell.start - early.val cell.start) ≤ (1 + rate) * step := by
    let time := cell.start
    let a := initial.weightedPeriodInput jet rfl 1 time
    let b := later.weightedPeriodInput jet rfl 1 time
    let distance := weightedInputRateSq jet * step ^ 2
    have same : Fraction.abs ((1 : Rational) - 1) ≤ step := by
      rw [_root_.sub_self, Bounds.Abs.abs_of_nonnegative (Basic.le_refl (0 : Rational))]
      exact stepNonnegative
    have gap : a.Gap b distance :=
      weightedInput_gap jet initial later spatialDepth initialDeep laterDeep close 1 1 time same
    have aLocal := localized initial initialInterior time
    have bLocal := localized later laterInterior time
    have timeUnit := (quarter.contained member).1
    have aWithin := weightedInput_within jet initial 1 time unit timeUnit
    have bWithin := weightedInput_within jet later 1 time unit timeUnit
    have bound := variation.paid a b distance
      (Arithmetic.mul_nonneg_direct (weightedInputRateSq_nonneg jet) (Arithmetic.sq_nonneg_direct step))
      aWithin bWithin gap aLocal.1 bLocal.1 aLocal.2.1 bLocal.2.1 aLocal.2.2 bLocal.2.2
    have aRead : a.value = early.val time := value initial ((Nat.le_succ _).trans initialInterior) time
    have bRead : b.value = late.val time := value later ((Nat.le_succ _).trans laterInterior) time
    rw [aRead, bRead] at bound
    change Fraction.abs (late.val time - early.val time) ≤ (1 + rate) * step
    rw [Bounds.Abs.abs_sub_comm_direct]
    apply Arithmetic.nonnegative_le_of_sq_le_sq
      (Arithmetic.mul_nonneg_direct coefficientNonnegative stepNonnegative)
    rw [Bounds.Abs.abs_sq_direct, Fraction.Field.mul_pow_direct]
    exact (bound.trans_eq (mul_assoc variation.rate (weightedInputRateSq jet) (step ^ 2)).symm).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct
        (CurvatureObservation.Sample.rate_le_squared rate rateNonnegative) (Arithmetic.sq_nonneg_direct step))
  have folded := quarter.chain.weightedReading_sub_le quarter.ordered
    (fun cell => late.val cell.start) (fun cell => early.val cell.start) pointwise
  exact folded.trans_eq (by change ((1 : Rational) - 0) * ((1 + rate) * step) = (1 + rate) * step; ring1)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
