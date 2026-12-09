module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Face.Neighborhood
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Variation
public import Purelib.RootIsolation.Power.MeshCoords.Variation
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Data.Gaussian.Norm.Separation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Nat.Order
import Purelib.Tactic.Ring

open Purelib.Polynomial.Dense.Gaussian

/-!
# Uniform numerator separation in the selected original face

The original selected physical sheet supplies one saved inverse query.
Its actual source box, the same row-polynomial cache and supplied H list
pay spatial and residual variation before one later anchor is observed.
Every nearby query in the same leaf/sheet keeps a uniform numerator floor.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation

open Purelib
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ScalarBudget
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
  {prepared : FaceEvaluation rows nonzero budget mesh coordinates} {polynomial : CoefficientPolynomial}
  {current : Nat} {sampled : Sampling prepared polynomial current}

set_option genInjectivity false in
/-- Four retained numerical bounds from the same selected original leaf and inverse source box.

Each scalar is computed once before the residual search. The base slope,
inverse margin, saved-row slope and supplied H slope keep their original
owners and exact scalar readbacks; none is reconstructed by a callback.
-/
structure SpatialBounds (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current) : Type where
  /-- The positive Lipschitz bound of the defining polynomial on the selected leaf. -/
  slopeData : {value : Fraction.Rational // value = Bounds.Box.denseLipschitzBound curve.polynomial
    (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.val ∧ 0 < value}
  /-- The positive inverse derivative separation margin at the selected physical sheet. -/
  marginData : {value : Fraction.Rational // value =
    (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
      (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).2.corners.lowerLeft
      sampled.physicalSheet).margin ∧ 0 < value}
  /-- The nonnegative base-point variation bound for the saved differential rows. -/
  rowsScaleData : {value : Fraction.Rational // value = rows.xVariationBound
    (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.val
      (Coordinates.Evaluations.sourceBox mesh coordinates sampled.physicalSheet) ∧ 0 ≤ value}
  /-- The positive Lipschitz bound of the supplied H polynomial on the inverse source box. -/
  numeratorSlopeData : {value : Fraction.Rational // value = Bounds.Box.denseLipschitzBound polynomial
    (Coordinates.Evaluations.sourceBox mesh coordinates sampled.physicalSheet) ∧ 0 < value}

namespace SpatialBounds

/-- Read the same retained original base-polynomial box slope. -/
@[expose] def slope (bounds : SpatialBounds prepared polynomial sampled) : Fraction.Rational := bounds.slopeData.val

/-- Read the same original selected inverse derivative margin. -/
@[expose] def margin (bounds : SpatialBounds prepared polynomial sampled) : Fraction.Rational := bounds.marginData.val

/-- Read the saved rows' common base-point variation multiplier. -/
@[expose] def rowsScale (bounds : SpatialBounds prepared polynomial sampled) : Fraction.Rational :=
  bounds.rowsScaleData.val

/-- Read the supplied H polynomial's original source-box slope. -/
@[expose] def numeratorSlope (bounds : SpatialBounds prepared polynomial sampled) : Fraction.Rational :=
  bounds.numeratorSlopeData.val

end SpatialBounds

/-- Retain the four original finite numerical bounds without observing a sample or rebuilding a row. -/
private def prepareSpatialBounds (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current) :
    SpatialBounds prepared polynomial sampled :=
  let leaf := coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)
  let inverse := coordinates.get mesh (Coordinates.firstRow mesh coordinates)
  let sourceBox := (inverse.inverse sampled.physicalSheet).state.box
  let slope := Bounds.Box.denseLipschitzBound curve.polynomial leaf.1.val
  let margin := (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
      leaf.2.corners.lowerLeft sampled.physicalSheet).margin
  let rowsScale := rows.xVariationBound leaf.1.val sourceBox
  let numeratorSlope := Bounds.Box.denseLipschitzBound polynomial sourceBox
  ⟨⟨slope, rfl, Bounds.Box.denseLipschitzBound_pos _ _⟩,
    ⟨margin, rfl, (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
      leaf.2.corners.lowerLeft sampled.physicalSheet).margin_pos⟩,
    ⟨rowsScale, rfl, rows.xVariationBound_nonneg _ _⟩,
    ⟨numeratorSlope, rfl, Bounds.Box.denseLipschitzBound_pos _ _⟩⟩

set_option genInjectivity false in
/-- Original bounds, one paid radius/stage and the same original query's later Y/H anchor readings.

The original selected H-tail lower quadrance pays both bivariate terms.
The existing inverse VariationPayment retains its actual Search.Selection.
After that payment one selected Y sample is saved, then H is evaluated
on that SAME scalar once; no new H program or sheet family is constructed.
-/
structure SpatialPreparation (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current)
    (start : Nat) (cap : Fraction.Rational) : Type where
  /-- The four retained original leaf and inverse source-box scalar bounds. -/
  bounds : SpatialBounds prepared polynomial sampled
  /-- The paid inverse variation radius and stage search. -/
  payment : Coordinates.QueryAt.VariationPayment bounds.slope bounds.margin
    (sampled.apartTail.2.lowerSq / (16 * (bounds.numeratorSlope + 1))) (max start sampled.stage)
    (min cap (sampled.apartTail.2.lowerSq / (32 * (bounds.rowsScale + 1))))
  /-- The later Y anchor observed at the paid variation stage. -/
  anchorData : {point : Canonical // point =
    (Coordinates.Evaluations.get prepared.queries sampled.physicalSheet).geometric.sample payment.selection.stage}
  /-- The scalar H anchor evaluated once at the saved Y anchor with its lower bound. -/
  readingData : {reading : Canonical // reading = polynomial.eval anchorData.val ∧
    sampled.apartTail.2.lowerSq ≤ normSq reading}

/-- Pay uniform bivariate variation before observing one later anchor in the same selected inverse program.

The supplied polynomial is the SAME saved H value. No row/H/query/root
constructor is invoked here. Both the later Y anchor and scalar H reading
are retained as values; the original H-program readback proves their
sample identity without another numerical observation.
-/
def prepareSpatial (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current)
    (start : Nat) (cap : Fraction.Rational) (capPositive : 0 < cap) :
    SpatialPreparation prepared polynomial sampled start cap := by
  let bounds := prepareSpatialBounds prepared polynomial sampled
  let lower := sampled.apartTail.2.lowerSq
  have lowerPositive : 0 < lower := sampled.apartTail.2.positive
  let tolerance := lower / (16 * (bounds.numeratorSlope + 1))
  have verticalPositive : 0 < bounds.numeratorSlope + 1 := Arithmetic.add_pos_of_pos_of_nonneg_direct
    bounds.numeratorSlopeData.property.2 (by decide)
  have horizontalPositive : 0 < bounds.rowsScale + 1 :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Fraction.Rational) < 1)
      bounds.rowsScaleData.property.2).trans_eq (Fraction.Field.add_comm 1 bounds.rowsScale)
  have tolerancePositive : 0 < tolerance := Field.div_pos_direct lowerPositive
    (Arithmetic.mul_pos_direct (by decide) verticalPositive)
  let safeCap := min cap (lower / (32 * (bounds.rowsScale + 1)))
  have safeCapPositive : 0 < safeCap := Basic.lt_min capPositive
    (Field.div_pos_direct lowerPositive (Arithmetic.mul_pos_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)) horizontalPositive))
  let payment := Coordinates.QueryAt.prepareVariationPayment bounds.slope bounds.margin tolerance
    (max start sampled.stage) safeCap bounds.slopeData.property.2 bounds.marginData.property.2
    tolerancePositive safeCapPositive
  let query := Coordinates.Evaluations.get prepared.queries sampled.physicalSheet
  let anchor := query.geometric.sample payment.selection.stage
  let reading := polynomial.eval anchor
  have sameProgram := congrArg (fun output : GeometricApproximation => output.sample payment.selection.stage)
    (sampled.programs.property sampled.physicalSheet)
  have readingEq : reading = sampled.selectedProgram.sample payment.selection.stage :=
    (Evaluation.Geometric.polynomialEval_sample polynomial query.geometric payment.selection.stage).symm.trans
      sameProgram.symm
  have later : sampled.apartTail.1 ≤ payment.selection.stage :=
    sampled.apartTail_floor.trans_le
      ((Data.Nat.Order.le_max_right start sampled.stage).trans payment.selection.lower)
  have bounded := (sampled.selectedProgram.tail sampled.apartTail.1).sample_lower
    sampled.apartTail.2 payment.selection.stage
  have clamped : max sampled.apartTail.1 payment.selection.stage = payment.selection.stage :=
    (Data.Nat.Order.max_eq_natMax _ _).trans (Nat.max_eq_right later)
  have anchorLower : lower ≤ normSq reading :=
    (bounded.trans_eq (congrArg (fun index => normSq (sampled.selectedProgram.sample index)) clamped)).trans_eq
      (congrArg normSq readingEq).symm
  exact ⟨bounds, payment, ⟨anchor, rfl⟩, ⟨reading, rfl, anchorLower⟩⟩

/-- A nonnegative scalar weight spends at most the same sixteenth of a positive lower quadrance. -/
private theorem weighted_sixteenth {lower weight : Fraction.Rational} (positive : 0 < lower)
    (nonnegative : 0 ≤ weight) : weight * (lower / (16 * (weight + 1))) ≤ lower / 16 := by
  have shiftPositive : 0 < weight + 1 := (Arithmetic.add_pos_of_pos_of_nonneg_direct
    (by decide : (0 : Fraction.Rational) < 1) nonnegative).trans_eq (by ring1)
  have denominatorPositive : 0 < 16 * (weight + 1) := Arithmetic.mul_pos_direct (by decide) shiftPositive
  have shift : weight ≤ weight + 1 := (show weight = weight + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide))
  have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct shift positive.le
  have scalar : (lower / 16) * (16 * (weight + 1)) = lower * (weight + 1) := by
    calc
      (lower / 16) * (16 * (weight + 1)) = ((lower / 16) * 16) * (weight + 1) := by ring1
      _ = lower * (weight + 1) := congrArg (· * (weight + 1))
        (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  have paid : (weight * lower) / (16 * (weight + 1)) ≤ lower / 16 :=
    (Field.div_le_iff_pos denominatorPositive).mpr ((show weight * lower = lower * weight by ring1).trans_le
      (upper.trans_eq scalar.symm))
  exact (show weight * (lower / (16 * (weight + 1))) =
    (weight * lower) / (16 * (weight + 1)) by
      change weight * (lower * (16 * (weight + 1))⁻¹) =
        (weight * lower) * (16 * (weight + 1))⁻¹
      exact (Fraction.Field.mul_assoc _ _ _).symm).trans_le paid

namespace SpatialPreparation

variable {start : Nat} {cap : Fraction.Rational}

/-- Read the same later Y anchor observed after the spatial payment. -/
@[expose] def anchor (spatial : SpatialPreparation prepared polynomial sampled start cap) : Canonical :=
  spatial.anchorData.val

/-- Read the same scalar H anchor evaluated once on the saved Y reading. -/
@[expose] def reading (spatial : SpatialPreparation prepared polynomial sampled start cap) : Canonical :=
  spatial.readingData.val

/-- The new actual H anchor keeps the original selected program's positive lower quadrance. -/
theorem reading_lower (spatial : SpatialPreparation prepared polynomial sampled start cap) :
    sampled.apartTail.2.lowerSq ≤ normSq spatial.reading := spatial.readingData.property.2

/-- The common paid stage also lies after the original selected H-tail floor. -/
theorem floor_ge (spatial : SpatialPreparation prepared polynomial sampled start cap) :
    sampled.stage ≤ spatial.payment.selection.stage :=
  (Data.Nat.Order.le_max_right start sampled.stage).trans spatial.payment.selection.lower

/-- Every nearby same-sheet query reading preserves a quarter of the original H lower quadrance.

The query retains the SAME original leaf/sheet inverse, with arbitrary
actual simplex clocks and independent later stage. Its actual input lies
within the paid square-distance budget from the original face point.
All rows, complementary powers and bivariate cross terms remain present.
-/
theorem numerator_lower (spatial : SpatialPreparation prepared polynomial sampled start cap)
    (polynomial_eq : polynomial = prepared.polynomial)
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit)
    (stage : Nat) (later : spatial.payment.selection.stage ≤ stage)
    (distance : normSq (query.input.sample stage - prepared.point) ≤ 2 * spatial.payment.radius ^ 2) :
    sampled.apartTail.2.lowerSq / 4 ≤ normSq
      (sumFin (fun denominator : Fin (degree.value - 1) =>
        (rows.val denominator).eval (query.input.sample stage) *
          query.geometric.sample stage ^ (degree.value - 1 - (denominator.val + 1)))) := by
  let reference := Coordinates.Evaluations.get prepared.queries sampled.physicalSheet
  let sourceBox := Coordinates.Evaluations.sourceBox mesh coordinates sampled.physicalSheet
  let lower := sampled.apartTail.2.lowerSq
  let A := spatial.bounds.rowsScale
  let LH := spatial.bounds.numeratorSlope
  have positive : 0 < lower := sampled.apartTail.2.positive
  have An : 0 ≤ A := spatial.bounds.rowsScaleData.property.2
  have LHn : 0 ≤ LH := spatial.bounds.numeratorSlopeData.property.2.le
  have referencePoint := prepared.input_sample sampled.physicalSheet spatial.payment.selection.stage
  have queryDistance : normSq
      (query.input.sample stage - reference.input.sample spatial.payment.selection.stage) ≤
      2 * spatial.payment.radius ^ 2 :=
    (congrArg (fun point : Canonical => normSq (query.input.sample stage - point)) referencePoint).trans_le distance
  have vertical := spatial.payment.readings_close query reference spatial.bounds.slopeData.property.1
    spatial.bounds.marginData.property.1 stage spatial.payment.selection.stage later (Nat.le_refl _) queryDistance
  have anchorEq := spatial.anchorData.property
  have vertical' : normSq (query.geometric.sample stage - spatial.anchor) ≤ lower / (16 * (LH + 1)) :=
    (congrArg (fun point : Canonical => normSq (query.geometric.sample stage - point)) anchorEq).trans_le vertical
  have radiusPositive := spatial.payment.radius_bounds.1
  have radiusSquare : spatial.payment.radius ^ 2 ≤ spatial.payment.radius := by
    calc
      spatial.payment.radius ^ 2 = spatial.payment.radius * spatial.payment.radius := by ring1
      _ ≤ spatial.payment.radius * 1 := Arithmetic.mul_le_mul_of_nonneg_left_direct
        spatial.payment.radius_bounds.2.1 radiusPositive.le
      _ = spatial.payment.radius := Fraction.Field.mul_one_direct _
  have radiusCap : spatial.payment.radius ≤ lower / (32 * (A + 1)) :=
    spatial.payment.radius_bounds.2.2.trans (Basic.min_le_right _ _)
  have APositive : 0 < A + 1 :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Fraction.Rational) < 1) An).trans_eq (by ring1)
  have xDenominatorPositive : 0 < 32 * (A + 1) := Arithmetic.mul_pos_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)) APositive
  have xDistance : normSq (query.input.sample stage - prepared.point) ≤ lower / (16 * (A + 1)) := by
    apply (Field.le_div_iff_pos
      (Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 16) APositive)).mpr
    have radiusPaid := (Field.le_div_iff_pos xDenominatorPositive).mp radiusCap
    calc
      normSq (query.input.sample stage - prepared.point) * (16 * (A + 1)) ≤
          (2 * spatial.payment.radius ^ 2) * (16 * (A + 1)) :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct distance
          (Arithmetic.mul_nonneg_direct (by decide) APositive.le)
      _ = spatial.payment.radius ^ 2 * (32 * (A + 1)) := by ring1
      _ ≤ spatial.payment.radius * (32 * (A + 1)) :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct radiusSquare xDenominatorPositive.le
      _ ≤ lower := radiusPaid
  have horizontal := (Arithmetic.mul_le_mul_of_nonneg_left_direct xDistance An).trans
    (weighted_sixteenth positive An)
  have verticalPaid := (Arithmetic.mul_le_mul_of_nonneg_left_direct vertical' LHn).trans
    (weighted_sixteenth positive LHn)
  have combined : 2 * (A * normSq (query.input.sample stage - prepared.point) +
      LH * normSq (query.geometric.sample stage - spatial.anchor)) ≤ lower / 4 := by
    apply (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct horizontal verticalPaid) (by decide : (0 : Fraction.Rational) ≤ 2)).trans_eq
    apply Fraction.Field.mul_right_cancel_of_ne (c := (4 : Fraction.Rational)) (by decide)
    calc
      (2 * (lower / 16 + lower / 16)) * 4 = (lower / 16) * 16 := by ring1
      _ = lower := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
      _ = (lower / 4) * 4 := (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)).symm
  have numerator := rows.eval_variation
    (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.val sourceBox polynomial
    (query.input.sample stage) prepared.point (query.geometric.sample stage) spatial.anchor
    (polynomial_eq.trans prepared.polynomial_eq) A LH spatial.bounds.rowsScaleData.property.1
    spatial.bounds.numeratorSlopeData.property.1 (query.input_inside stage) prepared.point_inside
    (query.geometric_inside stage) (Eq.mpr (congrArg sourceBox.Contains anchorEq)
      (reference.geometric_inside spatial.payment.selection.stage))
  have close := (numerator.trans combined).trans
    (Field.divide_mono spatial.reading_lower (by decide : (0 : Fraction.Rational) < 4))
  have savedReading := spatial.readingData.property.1
  have sameReference := congrArg (fun point : Canonical => normSq
    ((sumFin (fun denominator : Fin (degree.value - 1) =>
      (rows.val denominator).eval (query.input.sample stage) *
        query.geometric.sample stage ^ (degree.value - 1 - (denominator.val + 1)))) - point)) savedReading.symm
  have tailClose := (Data.Gaussian.Norm.Bounds.normSq_sub_symm spatial.reading
    (sumFin (fun denominator : Fin (degree.value - 1) =>
      (rows.val denominator).eval (query.input.sample stage) *
        query.geometric.sample stage ^ (degree.value - 1 - (denominator.val + 1))))).trans_le
      (sameReference.symm.trans_le close)
  exact (Field.divide_mono spatial.reading_lower (by decide : (0 : Fraction.Rational) < 4)).trans
    (Data.Gaussian.Norm.Bounds.quarter_normSq_le_of_close _ _ tailClose)

end SpatialPreparation

/-- The same paid spatial cache and original positive square in its actual physical-sheet face.

Both components are existing exact retained views. The original square
uses the paid radius as its numerical cap and keeps the same coefficient,
Y/H names, encoded mesh face and source inverse bank.
-/
@[expose] def SpatialNeighborhood (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current)
    (value : Value prepared polynomial sampled) (start : Nat) (cap : Fraction.Rational) : Type 1 :=
  (spatial : SpatialPreparation prepared polynomial sampled start cap) ×
    Neighborhood prepared polynomial sampled value spatial.payment.radius

/-- Prepare one actual paid physical-face square while reusing the original numerator and mixed-value operations.

Spatial payment precedes its one later Y/H anchor observation. The original
neighborhood constructor is invoked once at that paid radius; its original
coefficient preparation and triangle square are retained without copying.
-/
def prepareSpatialNeighborhood (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current)
    (value : Value prepared polynomial sampled) (start : Nat) (cap : Fraction.Rational) (capPositive : 0 < cap) :
    SpatialNeighborhood prepared polynomial sampled value start cap :=
  let spatial := prepareSpatial prepared polynomial sampled start cap capPositive
  let neighborhood := prepareNeighborhood prepared polynomial sampled value spatial.payment.radius
    spatial.payment.radius_bounds.1
  ⟨spatial, neighborhood⟩

namespace SpatialNeighborhood

variable {value : Value prepared polynomial sampled} {start : Nat} {cap : Fraction.Rational}

/-- Read the same paid original inverse and numerator cache. -/
@[expose] def spatial (retained : SpatialNeighborhood prepared polynomial sampled value start cap) :
    SpatialPreparation prepared polynomial sampled start cap := retained.1

/-- Read the same original mixed-value and actual physical-face square preparation. -/
@[expose] def neighborhood (retained : SpatialNeighborhood prepared polynomial sampled value start cap) :
    Neighborhood prepared polynomial sampled value retained.spatial.payment.radius := retained.2

/-- Ordinary membership in the actual saved square supplies the paid basepoint distance internally. -/
theorem input_distance (retained : SpatialNeighborhood prepared polynomial sampled value start cap)
    {point : Canonical} (inside : retained.neighborhood.box.Contains point) :
    normSq (point - prepared.point) ≤ 2 * retained.spatial.payment.radius ^ 2 := by
  have square := retained.neighborhood.square.normSq_sub_center_le inside
  have radiusOrder := retained.neighborhood.square.radius_bounds.2
  have squares := Arithmetic.pow_le_pow_direct retained.neighborhood.square.radius_bounds.1.le radiusOrder 2
  exact square.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct squares (by decide))

/-- Every later same-sheet query inside the actual saved square has the uniform original cleared-numerator floor.

The only point hypothesis is membership in the exact constructed domain.
Its distance payment is derived from the same square and radius readback;
no extra containment, inverse-selection, winding or nonvanishing witness
is supplied. The denominator's lower bound is a separate assertion.
-/
theorem numerator_lower_on_box (retained : SpatialNeighborhood prepared polynomial sampled value start cap)
    (polynomial_eq : polynomial = prepared.polynomial)
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit)
    (stage : Nat) (later : retained.spatial.payment.selection.stage ≤ stage)
    (inside : retained.neighborhood.box.Contains (query.input.sample stage)) :
    sampled.apartTail.2.lowerSq / 4 ≤ normSq
      (sumFin (fun denominator : Fin (degree.value - 1) =>
        (rows.val denominator).eval (query.input.sample stage) *
          query.geometric.sample stage ^ (degree.value - 1 - (denominator.val + 1)))) :=
  retained.spatial.numerator_lower polynomial_eq query stage later (retained.input_distance inside)

end SpatialNeighborhood

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation
