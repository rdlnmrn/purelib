module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
public import Purelib.RootIsolation.Power.MeshCoords.InverseModel
public import Purelib.Riemann.Normalization.InverseRootComparison.Power
public import Purelib.Riemann.Normalization.InverseModelOverlap
public import Purelib.RootIsolation.Power.MeshCoords.Variation.Box
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Power.Residual.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Same-sheet alignment of retained reciprocal-power models

An original temporal payment precedes the same Y anchor observation. The
saved polynomial slope then pays one smaller square using that identical
selection. The original model is restricted without changing its value
or residual caches. Initial alignment concerns the actual same-bank Y
readings, not a root chosen from a small power residual.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt

open Purelib
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ScalarBudget
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Riemann.Normalization

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : FaceIndex coordinates} {center : Canonical} {sourceBox slopeBox : Box}
  {sourceRadius : Fraction.Rational} {output : GeometricApproximation} {radicand : Canonical} {current : Nat}
  {denominator : ValuePreparation output radicand current}

set_option genInjectivity false in
/-- The actual inverse degree, finite mismatch table, Taylor coefficient and original same-bank temporal payment. -/
structure AlignmentScalars (coordinates : Coordinates mesh) (position : FaceIndex coordinates)
    (denominator : ValuePreparation output radicand current)
    (start : Nat) : Type where
  /-- The actual retained inverse degree and its defining identity. -/
  inverseData : {a : Canonical // a = InverseRootPolynomial.Power.inverse degree}
  /-- The finite mismatch polynomial and its defining identity. -/
  mismatchData : {p : CoefficientPolynomial // p =
    InverseRootComparison.Power.mismatchPolynomial degree.value inverseData.val}
  /-- The positive finite Taylor remainder coefficient on the residual box. -/
  coefficientData : {C : Fraction.Rational // C = Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
    mismatchData.val InverseRootPolynomial.Power.residualBox ∧ 0 < C}
  /-- The positive common unit and Taylor mismatch allowance. -/
  allowanceData : {t : Fraction.Rational // t = min 1 (1 / (8 * coefficientData.val)) ∧ 0 < t}
  /-- The positive original inverse certificate margin. -/
  marginData : {b : Fraction.Rational // b =
    (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
      (coordinates.leaf mesh position.1).2.corners.lowerLeft position.2.1).margin ∧ 0 < b}
  /-- The positive requested same-Y quadrance difference tolerance. -/
  toleranceData : {t : Fraction.Rational // t = denominator.lower * allowanceData.val / 4 ∧ 0 < t}
  /-- The original finite temporal request, with its actual stopping stage. -/
  selection : Search.Selection 1 start (toleranceData.val * marginData.val / 64)

namespace AlignmentScalars

variable {start : Nat}

/-- Read the actual retained inverse degree. -/
@[expose] def inverse (scalars : AlignmentScalars coordinates position denominator start) : Canonical :=
  scalars.inverseData.val

/-- Read the same finite mismatch table. -/
@[expose] def mismatch
    (scalars : AlignmentScalars coordinates position denominator start) : CoefficientPolynomial :=
  scalars.mismatchData.val

/-- Read the original finite Taylor coefficient once. -/
@[expose] def coefficient
    (scalars : AlignmentScalars coordinates position denominator start) : Fraction.Rational :=
  scalars.coefficientData.val

/-- Read the common unit and Taylor mismatch allowance. -/
@[expose] def allowance
    (scalars : AlignmentScalars coordinates position denominator start) : Fraction.Rational :=
  scalars.allowanceData.val

/-- Read the same original inverse certificate's margin. -/
@[expose] def margin
    (scalars : AlignmentScalars coordinates position denominator start) : Fraction.Rational :=
  scalars.marginData.val

/-- Read the requested same-Y quadrance difference. -/
@[expose] def tolerance
    (scalars : AlignmentScalars coordinates position denominator start) : Fraction.Rational :=
  scalars.toleranceData.val

/-- The mismatch allowance is strictly positive. -/
theorem allowance_positive
    (scalars : AlignmentScalars coordinates position denominator start) : 0 < scalars.allowance :=
  scalars.allowanceData.property.2

/-- The same allowance pays both the unit box and original Taylor ratio. -/
theorem allowance_bounds (scalars : AlignmentScalars coordinates position denominator start) :
    scalars.allowance ≤ 1 ∧ scalars.allowance ≤ 1 / (8 * scalars.coefficient) := by
  rw [show scalars.allowance = min 1 (1 / (8 * scalars.coefficient)) from scalars.allowanceData.property.1]
  exact ⟨Basic.min_le_left _ _, Basic.min_le_right _ _⟩

end AlignmentScalars

/-- Pay original same-sheet temporal closeness using the actual retained mismatch constants. -/
def AlignmentScalars.ofConstants (coordinates : Coordinates mesh) (position : FaceIndex coordinates)
    (denominator : ValuePreparation output radicand current)
    (constants : InverseRootComparison.Power.MismatchConstants degree)
    (start : Nat) : AlignmentScalars coordinates position denominator start := by
  let allowance := constants.allowance
  have allowancePositive : 0 < allowance := constants.allowance_positive
  let margin := (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
      (coordinates.leaf mesh position.1).2.corners.lowerLeft position.2.1).margin
  have marginPositive : 0 < margin :=
    (ScalarBudget.FibreAt.inverseSeparation (budget := budget.data)
      (coordinates.leaf mesh position.1).2.corners.lowerLeft position.2.1).margin_pos
  let tolerance := denominator.lower * allowance / 4
  have tolerancePositive : 0 < tolerance := Field.div_pos_direct
    (Arithmetic.mul_pos_direct denominator.lower_positive allowancePositive) (by decide)
  have sixtyFourPositive : (0 : Fraction.Rational) < 64 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)
  have targetPositive : 0 < tolerance * margin / 64 :=
    Field.div_pos_direct (Arithmetic.mul_pos_direct tolerancePositive marginPositive) sixtyFourPositive
  let selection : Search.Selection 1 start (tolerance * margin / 64) :=
    Search.Selection.build 1 (by decide) start (tolerance * margin / 64) targetPositive
  exact ⟨⟨constants.inverse, constants.inverse_eq⟩, ⟨constants.polynomial, constants.polynomial_eq⟩,
    ⟨constants.coefficient, constants.coefficient_eq, constants.coefficient_positive⟩,
    ⟨constants.allowance, constants.allowance_eq, constants.allowance_positive⟩,
    ⟨margin, rfl, marginPositive⟩, ⟨tolerance, rfl, tolerancePositive⟩, selection⟩

/-- The shared alignment constructor retains the exact supplied mismatch allowance. -/
private theorem alignmentAllowanceRead (coordinates : Coordinates mesh) (position : FaceIndex coordinates)
    (denominator : ValuePreparation output radicand current)
    (constants : InverseRootComparison.Power.MismatchConstants degree) (start : Nat) :
    (AlignmentScalars.ofConstants coordinates position denominator constants start).allowance =
      constants.allowance := rfl

/-- The alignment payment reads the same actual supplied finite mismatch allowance. -/
theorem AlignmentScalars.ofConstants_allowance (coordinates : Coordinates mesh) (position : FaceIndex coordinates)
    (denominator : ValuePreparation output radicand current)
    (constants : InverseRootComparison.Power.MismatchConstants degree) (start : Nat) :
    (AlignmentScalars.ofConstants coordinates position denominator constants start).allowance =
      constants.allowance := alignmentAllowanceRead coordinates position denominator constants start

/-- Pay original same-sheet temporal closeness before observing the reciprocal seed's Y anchor. -/
def prepareAlignmentScalars (coordinates : Coordinates mesh) (position : FaceIndex coordinates)
    (denominator : ValuePreparation output radicand current)
    (start : Nat) : AlignmentScalars coordinates position denominator start := by
  let constants := InverseRootComparison.Power.prepareMismatchConstants degree
  exact AlignmentScalars.ofConstants coordinates position denominator constants start

/-- A smaller original square refining the same seed domain and paying its saved spatial variation radius. -/
@[expose] def AlignmentDomain (center : Canonical) (sourceBox : Box) (sourceRadius : Fraction.Rational)
    {start : Nat}
    (scalars : AlignmentScalars coordinates position denominator start)
    (seed : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator scalars.selection.stage)
    (variation : VariationPayment seed.scalars.slopeData.val scalars.margin scalars.tolerance start
      sourceRadius) : Type :=
  (radius : {r : Fraction.Rational // r = min seed.domain.1.val variation.radius ∧ 0 < r}) ×
    {box : Box // box = Box.Square.Centered.Affine.centeredSquare center radius.val radius.property.2.le ∧
      box.Proper ∧ box.Refines seed.domain.2.val ∧ box.Contains center ∧
        ∀ point, box.Contains point → normSq (point - center) ≤ 2 * variation.radius ^ 2}

/-- The actual temporal payment, once-observed original seed, smaller square and same restricted Model. -/
@[expose] def AlignedInversePreparation (coordinates : Coordinates mesh) (position : FaceIndex coordinates)
    (center : Canonical) (sourceBox : Box) (sourceRadius : Fraction.Rational)
    (denominator : ValuePreparation output radicand current)
    (start : Nat) : Type :=
  (scalars : AlignmentScalars coordinates position denominator start) ×
  (seed : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
    center sourceBox sourceRadius denominator scalars.selection.stage) ×
  ((variationData : {payment : VariationPayment seed.scalars.slopeData.val scalars.margin
    scalars.tolerance start sourceRadius // payment.selection = scalars.selection}) ×
    (domain : AlignmentDomain center sourceBox sourceRadius scalars seed variationData.val) ×
    {model : InverseRootPolynomial.Model polynomial domain.2.val degree //
      model = InverseModelOverlap.Model.restrictTo seed.model domain.2.property.2.2.1})

/-- Construct a same-sheet reciprocal seed with one original temporal payment and no repeated box-slope scan.

The temporal target is independent of the slope. The original seed is
prepared at its paid floor, then its retained slope and the SAME selection
are passed to VariationPayment.ofSelection. Only a smaller square and
original restrictTo wrapper are added; neither polynomial cache is rebuilt.
-/
def AlignedInversePreparation.ofSeed {start : Nat}
    (scalars : AlignmentScalars coordinates position denominator start)
    (seed : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator scalars.selection.stage)
    (sourcePositive : 0 < sourceRadius) :
    AlignedInversePreparation (slopeBox := slopeBox) coordinates position
      center sourceBox sourceRadius denominator start := by
  let variation := VariationPayment.ofSelection seed.scalars.slopeData.val scalars.margin
    scalars.tolerance start sourceRadius scalars.selection seed.scalars.slopeData.property.2
    scalars.marginData.property.2 scalars.toleranceData.property.2 sourcePositive
  let radius := min seed.domain.1.val variation.radius
  have positive : 0 < radius := Basic.lt_min seed.domain.1.property.2.1 variation.radius_bounds.1
  let box := Box.Square.Centered.Affine.centeredSquare center radius positive.le
  have refines : box.Refines seed.domain.2.val := by
    rw [seed.domain.2.property.1]
    have bounded : radius ≤ seed.domain.1.val := Basic.min_le_left _ _
    exact ⟨Arithmetic.sub_le_sub_left_direct bounded _, Arithmetic.add_le_add_direct (Basic.le_refl _) bounded,
      Arithmetic.sub_le_sub_left_direct bounded _, Arithmetic.add_le_add_direct (Basic.le_refl _) bounded⟩
  have centerInside : box.Contains center := by
    have lower (coordinate : Fraction.Rational) : coordinate - radius ≤ coordinate :=
      (Arithmetic.sub_le_sub_left_direct positive.le coordinate).trans_eq (by ring1)
    have upper (coordinate : Fraction.Rational) : coordinate ≤ coordinate + radius :=
      (show coordinate = coordinate + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) positive.le)
    exact ⟨lower _, upper _, lower _, upper _⟩
  have spatial : ∀ point, box.Contains point → normSq (point - center) ≤ 2 * variation.radius ^ 2 := by
    intro point inside
    have square := Arithmetic.mul_le_mul_direct (Basic.min_le_right seed.domain.1.val variation.radius)
      (Basic.min_le_right seed.domain.1.val variation.radius) positive.le variation.radius_bounds.1.le
    have bounded : radius ^ 2 ≤ variation.radius ^ 2 := by simpa only [pow_two] using square
    exact (Box.Square.Centered.centeredSquare_normSq_sub_center_le center positive.le inside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded (by decide))
  let domain : AlignmentDomain center sourceBox sourceRadius scalars seed variation :=
    ⟨⟨radius, rfl, positive⟩, ⟨box, rfl, Box.Square.Centered.centeredSquare_proper center positive,
      refines, centerInside, spatial⟩⟩
  let model := InverseModelOverlap.Model.restrictTo seed.model refines
  have same := VariationPayment.ofSelection_selection seed.scalars.slopeData.val scalars.margin
    scalars.tolerance start sourceRadius scalars.selection seed.scalars.slopeData.property.2
    scalars.marginData.property.2 scalars.toleranceData.property.2 sourcePositive
  exact ⟨scalars, seed, ⟨⟨variation, same⟩, domain, ⟨model, rfl⟩⟩⟩

namespace AlignedInversePreparation

variable {start : Nat} {lastHalf : Fin 2}

/-- The original retained finite alignment payments. -/
@[expose] def scalars
    (retained : AlignedInversePreparation (slopeBox := slopeBox) coordinates position
      center sourceBox sourceRadius denominator start) :
    AlignmentScalars coordinates position denominator start :=
  retained.1

/-- The same original once-observed seed and its actual anchor and inverse. -/
@[expose] def seed
    (retained : AlignedInversePreparation (slopeBox := slopeBox) coordinates position
      center sourceBox sourceRadius denominator start) :
    InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator retained.scalars.selection.stage :=
  retained.2.1

/-- The original spatial payment and its shared temporal selection identity. -/
@[expose] def variationData
    (retained : AlignedInversePreparation (slopeBox := slopeBox) coordinates position
      center sourceBox sourceRadius denominator start) :
    {payment : VariationPayment retained.seed.scalars.slopeData.val retained.scalars.margin
      retained.scalars.tolerance start sourceRadius // payment.selection = retained.scalars.selection} :=
  retained.2.2.1

/-- Read the same original spatial payment holding its already-completed temporal selection. -/
@[expose] def variation
    (retained : AlignedInversePreparation (slopeBox := slopeBox) coordinates position
      center sourceBox sourceRadius denominator start) :
    VariationPayment retained.seed.scalars.slopeData.val retained.scalars.margin
      retained.scalars.tolerance start sourceRadius :=
  retained.variationData.val

/-- The actual smaller square with its original seed-domain containment. -/
@[expose] def domain
    (retained : AlignedInversePreparation (slopeBox := slopeBox) coordinates position
      center sourceBox sourceRadius denominator start) :
    AlignmentDomain center sourceBox sourceRadius retained.scalars retained.seed retained.variation :=
  retained.2.2.2.1

/-- The same restricted original Model and its restriction identity. -/
@[expose] def modelData
    (retained : AlignedInversePreparation (slopeBox := slopeBox) coordinates position
      center sourceBox sourceRadius denominator start) :
    {model : InverseRootPolynomial.Model polynomial retained.domain.2.val degree //
      model = InverseModelOverlap.Model.restrictTo retained.seed.model retained.domain.2.property.2.2.1} :=
  retained.2.2.2.2

/-- Read the same restricted original Model without reconstructing its wrapper or polynomial fields. -/
@[expose] def model
    (retained : AlignedInversePreparation (slopeBox := slopeBox) coordinates position
      center sourceBox sourceRadius denominator start) :
    InverseRootPolynomial.Model polynomial retained.domain.2.val degree :=
  retained.modelData.val

/-- Restriction keeps the original actual seed polynomial exactly. -/
theorem model_value
    (retained : AlignedInversePreparation (slopeBox := slopeBox) coordinates position
      center sourceBox sourceRadius
      denominator start) :
    retained.model.value = retained.seed.model.value :=
  congrArg InverseRootPolynomial.Model.value retained.modelData.property

/-- The retained square automatically aligns the same-bank Y readings with the actual initial seed.

The query's original leaf and sheet are the selected physical parents.
Its point lies in the saved smaller square and its stage follows the
original temporal payment. No caller supplies root matching or a small
analytic mismatch certificate.
-/
theorem initial_mismatch
    (retained : AlignedInversePreparation (slopeBox := slopeBox) coordinates position
      center sourceBox sourceRadius
      denominator start)
    {centerOuter centerInner : Fraction.Rational}
    {centerOuterUnit : 0 ≤ centerOuter ∧ centerOuter ≤ 1}
    {centerInnerUnit : 0 ≤ centerInner ∧ centerInner ≤ 1}
    (centerQuery : QueryAt budget mesh coordinates position centerOuter centerInner centerOuterUnit centerInnerUnit)
    (center_eq : center = centerQuery.input.sample 0) (output_eq : output = centerQuery.geometric)
    (sourceInside : ∀ point, sourceBox.Contains point → slopeBox.Contains point)
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      outer inner outerUnit innerUnit)
    (inside : retained.domain.2.val.Contains (query.input.sample 0)) (stage : Nat)
    (later : retained.scalars.selection.stage ≤ stage) :
    normSq (1 - query.geometric.sample stage * retained.model.value.eval (query.input.sample 0)) ≤
      retained.scalars.allowance / 4 := by
  have inputSame : query.input.sample stage = query.input.sample 0 :=
    (query.input_sample stage).trans (query.input_sample 0).symm
  have centerSame : centerQuery.input.sample retained.seed.scalars.request.stage = center :=
    ((centerQuery.input_sample retained.seed.scalars.request.stage).trans
      (centerQuery.input_sample 0).symm).trans center_eq.symm
  have distance : normSq (centerQuery.input.sample retained.seed.scalars.request.stage - query.input.sample stage) ≤
      2 * retained.variation.radius ^ 2 := by
    have symmetry : normSq (center - query.input.sample 0) = normSq (query.input.sample 0 - center) :=
      (congrArg normSq (show center - query.input.sample 0 = -(query.input.sample 0 - center) by
        ring1)).trans (Gaussian.Norm.Basic.normSq_neg _)
    have sampleDifference := congrArg₂ (fun first last : Canonical => normSq (first - last))
      centerSame inputSame
    have reading := sampleDifference.trans symmetry
    exact reading.trans_le (retained.domain.2.property.2.2.2.2 _ inside)
  have seedLater : retained.variation.selection.stage ≤ retained.seed.scalars.request.stage :=
    (congrArg (fun request => request.stage) retained.variationData.property).trans_le retained.seed.stage_ge
  have queryLater : retained.variation.selection.stage ≤ stage :=
    (congrArg (fun request => request.stage) retained.variationData.property).trans_le later
  have centerBox : slopeBox.Contains (centerQuery.input.sample retained.seed.scalars.request.stage) := by
    have sourceCenter := retained.seed.domain.2.property.2.2.1.contains retained.seed.domain.2.property.2.2.2.1
    exact centerSame.symm ▸ sourceInside center sourceCenter
  have queryBox : slopeBox.Contains (query.input.sample stage) := by
    have sourcePoint := retained.seed.domain.2.property.2.2.1.contains
      (retained.domain.2.property.2.2.1.contains inside)
    exact inputSame.symm ▸ sourceInside (query.input.sample 0) sourcePoint
  have close := retained.variation.readings_close_on_box centerQuery query slopeBox
    retained.seed.scalars.slopeData.property.1 retained.scalars.marginData.property.1
    _ stage seedLater queryLater centerBox queryBox distance
  have anchorRead := retained.seed.anchor_eq.trans
    (congrArg (fun output : GeometricApproximation => output.sample retained.seed.scalars.request.stage)
      output_eq)
  have closeAnchor : normSq (retained.seed.anchor - query.geometric.sample stage) ≤ retained.scalars.tolerance :=
    (congrArg (fun anchor : Canonical => normSq (anchor - query.geometric.sample stage)) anchorRead).trans_le close
  have anchorPositive : 0 < normSq retained.seed.anchor :=
    denominator.lower_positive.trans_le retained.seed.anchor_lower
  have anchorNonzero : retained.seed.anchor ≠ 0 := by
    intro zero
    exact (lt_irrefl 0 (anchorPositive.trans_eq
      ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero))).elim
  have mismatch : 1 - query.geometric.sample stage * retained.model.value.eval (query.input.sample 0) =
      (retained.seed.anchor - query.geometric.sample stage) * retained.seed.anchor⁻¹ := by
    rw [retained.model_value, retained.seed.model_value, Dense.Basic.DensePolynomial.eval_constant,
      retained.seed.inverse_eq]
    have cancel := Gaussian.Basic.Canonical.mul_inv_cancel retained.seed.anchor anchorNonzero
    calc
      _ = retained.seed.anchor * retained.seed.anchor⁻¹ -
        query.geometric.sample stage * retained.seed.anchor⁻¹ := by rw [cancel]
      _ = _ := by ring1
  have inverseNorm : normSq (retained.seed.anchor⁻¹) = (normSq retained.seed.anchor)⁻¹ := by
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using
      Gaussian.Basic.Canonical.normSq_inv retained.seed.anchor anchorNonzero
  rw [mismatch, Gaussian.Norm.Basic.normSq_mul, inverseNorm]
  have numerator := Arithmetic.mul_le_mul_of_nonneg_right_direct closeAnchor
    (Field.inv_pos_direct anchorPositive).le
  have divided : retained.scalars.tolerance / normSq retained.seed.anchor ≤
      retained.scalars.tolerance / denominator.lower :=
    Field.div_le_div_of_nonneg_left_direct retained.scalars.toleranceData.property.2.le
      denominator.lower_positive retained.seed.anchor_lower
  have paid : retained.scalars.tolerance / denominator.lower = retained.scalars.allowance / 4 := by
    have toleranceEq : retained.scalars.tolerance =
        denominator.lower * retained.scalars.allowance / 4 :=
      retained.scalars.toleranceData.property.1
    rw [toleranceEq]
    apply Fraction.Field.mul_right_cancel_of_ne (c := denominator.lower)
      denominator.lower_positive.ne'
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ denominator.lower_positive.ne']
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact numerator.trans (divided.trans_eq paid)

/-- One original later quarter-radius request pays actual root noise and division on the same smaller square. -/
@[expose] def RefinementPayment (bound : Fraction.Rational)
    (retained : AlignedInversePreparation (slopeBox := slopeBox) coordinates position
      center sourceBox sourceRadius
      denominator start) : Type :=
  (target : {t : Fraction.Rational // t = min (bound / 4)
    (retained.scalars.allowance * bound / (256 * (normSq retained.scalars.inverse + 1))) ∧ 0 < t}) ×
    Search.Selection 1 retained.scalars.selection.stage target.val

/-- Pay the actual root-residual forcing term before any requested later query reading is observed. -/
def prepareRefinementPayment (bound : Fraction.Rational) (positiveBound : 0 < bound)
    (retained : AlignedInversePreparation (slopeBox := slopeBox) coordinates position
      center sourceBox sourceRadius denominator start) :
    RefinementPayment bound retained := by
  let target := min (bound / 4)
    (retained.scalars.allowance * bound / (256 * (normSq retained.scalars.inverse + 1)))
  have factorPositive : 0 < normSq retained.scalars.inverse + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Gaussian.Norm.Basic.normSq_nonneg _) (by decide)
  have twoFiftySixPositive : (0 : Fraction.Rational) < 256 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)
  have positive : 0 < target := Basic.lt_min (Field.div_pos_direct positiveBound (by decide))
    (Field.div_pos_direct (Arithmetic.mul_pos_direct retained.scalars.allowance_positive positiveBound)
      (Arithmetic.mul_pos_direct twoFiftySixPositive factorPositive))
  exact ⟨⟨target, rfl, positive⟩, Search.Selection.build 1 (by decide)
    retained.scalars.selection.stage target positive⟩

/-- Every finite original reciprocal refinement agrees quantitatively with the SAME actual nearby Y reading.

Both original payments and the original selected seed are retained values.
The query's leaf and sheet parents are the original selected physical
ones. Its original power residual and full-cell clearance pay the noise
bound internally; its saved smaller-square containment pays the initial
alignment. No caller supplies a branch or analytic matching certificate.
-/
theorem refine_reading_error
    (retained : AlignedInversePreparation (slopeBox := slopeBox) coordinates position
      center sourceBox sourceRadius
      denominator start)
    {centerOuter centerInner : Fraction.Rational}
    {centerOuterUnit : 0 ≤ centerOuter ∧ centerOuter ≤ 1}
    {centerInnerUnit : 0 ≤ centerInner ∧ centerInner ≤ 1}
    (centerQuery : QueryAt budget mesh coordinates position centerOuter centerInner centerOuterUnit centerInnerUnit)
    (center_eq : center = centerQuery.input.sample 0) (output_eq : output = centerQuery.geometric)
    (sourceInSlope : ∀ point, sourceBox.Contains point → slopeBox.Contains point)
    (region : Clearance.Box.Region.RegionClearance polynomial sourceBox)
    (payment : RefinementPayment region.bound retained)
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      outer inner outerUnit innerUnit)
    (inside : retained.domain.2.val.Contains (query.input.sample 0))
    (stage : Nat) (later : payment.2.stage ≤ stage) (index : Nat) :
    normSq ((retained.model.refinePower retained.scalars.inverse retained.scalars.inverseData.property index).value.eval
        (query.input.sample 0) - (query.geometric.sample stage)⁻¹) ≤
      (quarterRadius (retained.scalars.allowance / 4) index +
        64 * normSq retained.scalars.inverse * (quarterRadius 1 stage / region.bound)) /
          normSq (query.geometric.sample stage) := by
  let point := query.input.sample 0
  let root := query.geometric.sample stage
  let rootError := quarterRadius 1 stage / region.bound
  have inputSame : query.input.sample stage = point :=
    (query.input_sample stage).trans (query.input_sample 0).symm
  have rootResidual : normSq (root ^ degree.value - polynomial.eval point) ≤
      quarterRadius 1 stage :=
    (congrArg (fun x : Canonical => normSq (root ^ degree.value - polynomial.eval x))
      inputSame).symm.trans_le (query.power_residual stage)
  have sourceInside := retained.seed.domain.2.property.2.2.1.contains
    (retained.domain.2.property.2.2.1.contains inside)
  have radicandLower := region.lower point sourceInside
  have radiusNonnegative : 0 ≤ quarterRadius 1 stage := quarterRadius_nonneg (by decide) stage
  have errorNonnegative : 0 ≤ rootError := Field.div_nonneg_direct radiusNonnegative region.positive.le
  have scaledResidual : normSq (root ^ degree.value - polynomial.eval point) ≤
      rootError * normSq (polynomial.eval point) := by
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct radicandLower errorNonnegative
    have cancellation : rootError * region.bound = quarterRadius 1 stage :=
      Fraction.Field.div_mul_cancel_of_ne _ _ region.positive.ne'
    exact rootResidual.trans (cancellation.symm.trans_le scaled)
  have stagePaid : quarterRadius 1 stage ≤ payment.1.val :=
    (payment.2.later_accurate later).le
  have targetBound : payment.1.val ≤ region.bound / 4 :=
    payment.1.property.1.trans_le (Basic.min_le_left _ _)
  have powerPaid : normSq (root ^ degree.value - polynomial.eval point) ≤
      normSq (polynomial.eval point) / 4 :=
    rootResidual.trans (stagePaid.trans (targetBound.trans (Field.divide_mono radicandLower (by decide))))
  have rootLower := Gaussian.Power.Residual.Bounds.normSq_lower_of_power_residual degree.positive powerPaid
  have radicandPositive : 0 < normSq (polynomial.eval point) := region.positive.trans_le radicandLower
  have rootPositive : 0 < normSq root := (Basic.lt_min (by decide)
    (Field.div_pos_direct radicandPositive (by decide))).trans_le rootLower
  have rootNonzero : root ≠ 0 := by
    intro zero
    exact (lt_irrefl 0 (rootPositive.trans_eq
      ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero))).elim
  have targetNoise : payment.1.val ≤ retained.scalars.allowance * region.bound /
      (256 * (normSq retained.scalars.inverse + 1)) :=
    payment.1.property.1.trans_le (Basic.min_le_right _ _)
  have factorPositive : 0 < normSq retained.scalars.inverse + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Gaussian.Norm.Basic.normSq_nonneg _) (by decide)
  have twoFiftySixPositive : (0 : Fraction.Rational) < 256 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)
  have cleared := (Field.le_div_iff_pos (Arithmetic.mul_pos_direct twoFiftySixPositive factorPositive)).mp
      (stagePaid.trans targetNoise)
  have noise : 64 * normSq retained.scalars.inverse * rootError ≤ retained.scalars.allowance / 4 := by
    apply (Field.le_div_iff_pos (by decide : (0 : Fraction.Rational) < 4)).mpr
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := region.bound) ?_ region.positive
    have enlarge : normSq retained.scalars.inverse ≤ normSq retained.scalars.inverse + 1 :=
      (show normSq retained.scalars.inverse = normSq retained.scalars.inverse + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide))
    have enlarged := Arithmetic.mul_le_mul_of_nonneg_right_direct enlarge
      (Arithmetic.mul_nonneg_direct radiusNonnegative
        twoFiftySixPositive.le)
    calc
      (64 * normSq retained.scalars.inverse * rootError) * 4 * region.bound =
          (rootError * region.bound) * (256 * normSq retained.scalars.inverse) :=
        by ring1
      _ = quarterRadius 1 stage * (256 * normSq retained.scalars.inverse) :=
        congrArg (fun scalar : Fraction.Rational => scalar * (256 * normSq retained.scalars.inverse))
          (Fraction.Field.div_mul_cancel_of_ne _ _ region.positive.ne')
      _ ≤ quarterRadius 1 stage * (256 * (normSq retained.scalars.inverse + 1)) := by
        exact (show quarterRadius 1 stage * (256 * normSq retained.scalars.inverse) =
          normSq retained.scalars.inverse * (quarterRadius 1 stage * 256) by ring1).trans_le
            (enlarged.trans_eq (by ring1))
      _ ≤ retained.scalars.allowance * region.bound := cleared
  have paymentLater : retained.scalars.selection.stage ≤ stage := payment.2.lower.trans later
  have initial := retained.initial_mismatch centerQuery center_eq output_eq sourceInSlope
    query inside stage paymentLater
  have combined : retained.scalars.allowance / 4 + 64 * normSq retained.scalars.inverse * rootError ≤
      retained.scalars.allowance := by
    have twoPaid : retained.scalars.allowance / 4 + retained.scalars.allowance / 4 ≤
        retained.scalars.allowance := by
      apply Arithmetic.le_of_mul_le_mul_right_direct (c := (4 : Fraction.Rational)) ?_ (by decide)
      have identity : (retained.scalars.allowance / 4 + retained.scalars.allowance / 4) * 4 =
          2 * retained.scalars.allowance := by
        calc
          _ = (retained.scalars.allowance / 4) * 4 + (retained.scalars.allowance / 4) * 4 := by ring1
          _ = 2 * retained.scalars.allowance := by
            rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)]; ring1
      exact identity.trans_le ((Arithmetic.mul_le_mul_of_nonneg_right_direct
        (by decide : (2 : Fraction.Rational) ≤ 4) retained.scalars.allowance_positive.le).trans_eq
          (Fraction.Field.mul_comm _ _))
    exact (Arithmetic.add_le_add_direct (Basic.le_refl _) noise).trans twoPaid
  exact InverseRootComparison.Power.Model.refine_inverse_error retained.model retained.scalars.inverse
    retained.scalars.inverseData.property retained.scalars.mismatch retained.scalars.mismatchData.property
    retained.scalars.coefficient retained.scalars.coefficientData.property.1 point inside root rootNonzero
    errorNonnegative scaledResidual initial (combined.trans retained.scalars.allowance_bounds.1)
    (combined.trans retained.scalars.allowance_bounds.2) index

end AlignedInversePreparation

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt
