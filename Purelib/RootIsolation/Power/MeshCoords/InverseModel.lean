module

public import Purelib.RootIsolation.Power.MeshCoords.Value
public import Purelib.Riemann.Normalization.InverseRootPolynomial.Seed
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Nat.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Reciprocal-power preparation from retained ordinary queries

The same supplied Y output and its original ValuePreparation pay one
anchor. An actual source square and its retained slope supply the original
finite Model. The original energy branch and boundary branch differ only
in their source domain; no numerator nonvanishing is required here.
-/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt

open Purelib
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
open Purelib.Riemann.Normalization

set_option genInjectivity false in
/-- The original slope, Model ceiling, actual Y lower power and one retained residual request. -/
public structure InverseScalars (polynomial : CoefficientPolynomial) (degree : Nat.Positive.RootDegree)
    (slopeBox : Box) {output : GeometricApproximation} {radicand : Canonical} {current : Nat}
    (denominator : ValuePreparation output radicand current) (start : Nat) : Type where
  /-- The positive polynomial slope bound on the supplied slope box. -/
  slopeData : {bound : Fraction.Rational // bound = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial
    slopeBox ∧ 0 < bound}
  /-- The positive inverse-root power model threshold ceiling. -/
  ceilingData : {bound : Fraction.Rational // bound = InverseRootPolynomial.Power.threshold degree ∧ 0 < bound}
  /-- The positive degree power of the retained denominator lower bound. -/
  lowerPowerData : {bound : Fraction.Rational // bound = denominator.lower ^ degree.value ∧ 0 < bound}
  /-- The positive seed residual target derived from ceiling and denominator lower power. -/
  targetData : {bound : Fraction.Rational // bound = ceilingData.val * lowerPowerData.val / 4 ∧ 0 < bound}
  /-- The retained finite residual search selection. -/
  request : Search.Selection 1 (max start denominator.request.stage) targetData.val

variable {polynomial : CoefficientPolynomial} {degree : Nat.Positive.RootDegree} {slopeBox : Box}
  {output : GeometricApproximation} {radicand : Canonical} {current : Nat}
  {denominator : ValuePreparation output radicand current}

/-- A smaller centered square refines the actual supplied source box and pays the original seed variation. -/
@[expose] public def InverseDomain (center : Canonical) (sourceBox : Box) (sourceRadius : Fraction.Rational)
    {start : Nat} (scalars : InverseScalars polynomial degree slopeBox denominator start) : Type :=
  (radius : {bound : Fraction.Rational // bound = InverseRootPolynomial.Power.seedRadius
    sourceRadius scalars.targetData.val scalars.slopeData.val ∧ 0 < bound ∧ bound ≤ sourceRadius ∧
      scalars.slopeData.val * (2 * bound ^ 2) ≤ scalars.targetData.val}) ×
  {box : Box // box = Box.Square.Centered.Affine.centeredSquare center radius.val radius.property.2.1.le ∧
    box.Proper ∧ box.Refines sourceBox ∧ box.Contains center ∧
      ∀ point, box.Contains point → normSq (point - center) ≤ 2 * radius.val ^ 2}

set_option genInjectivity false in
/-- The original five-field inverse preparation indexed by actual center, output, payment and source domain values.

This structure retains the original scalars, domain, paid Y anchor,
reciprocal and original Model. The constructor consumes the original query
and exact output and radicand readbacks to prove the same-anchor association.
-/
public structure InversePreparation (center : Canonical) (sourceBox : Box) (sourceRadius : Fraction.Rational)
    (denominator : ValuePreparation output radicand current) (start : Nat) : Type where
  /-- The same retained slope, ceiling, denominator power and finite request. -/
  scalars : InverseScalars polynomial degree slopeBox denominator start
  /-- The same smaller square and its original physical-face containment. -/
  domain : InverseDomain center sourceBox sourceRadius scalars
  /-- The actual once-observed anchor of the original selected Y program and its lower bound. -/
  anchorData : {point : Canonical // point = output.sample scalars.request.stage ∧ denominator.lower ≤ normSq point}
  /-- The once-computed reciprocal of the actual saved anchor. -/
  inverseData : {point : Canonical // point = anchorData.val⁻¹}
  /-- The original finite Model prepared from that retained reciprocal and ceiling. -/
  modelData : {model : InverseRootPolynomial.Model polynomial domain.2.val degree //
    model.value = Dense.Basic.DensePolynomial.constant inverseData.val ∧ model.bound = scalars.ceilingData.val}

/-- Consume the same retained Model ceiling and slope before the original residual search. -/
public def InverseScalars.ofCeiling (polynomial : CoefficientPolynomial) (degree : Nat.Positive.RootDegree)
    (slopeBox : Box) (denominator : ValuePreparation output radicand current)
    (slope : Fraction.Rational) (slope_eq : slope = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial slopeBox)
    (slopePositive : 0 < slope)
    (ceiling : {bound : Fraction.Rational // bound = InverseRootPolynomial.Power.threshold degree ∧ 0 < bound})
    (start : Nat) : InverseScalars polynomial degree slopeBox denominator start := by
  let lowerPower := denominator.lower ^ degree.value
  have lowerPositive : 0 < lowerPower := Arithmetic.pow_pos_direct denominator.lower_positive degree.value
  let target := ceiling.val * lowerPower / 4
  have targetPositive : 0 < target := Field.div_pos_direct
    (Arithmetic.mul_pos_direct ceiling.property.2 lowerPositive) (by decide)
  let request := Search.Selection.build 1 (by decide) (max start denominator.request.stage) target targetPositive
  exact ⟨⟨slope, slope_eq, slopePositive⟩,
    ceiling,
    ⟨lowerPower, rfl, lowerPositive⟩, ⟨target, rfl, targetPositive⟩, request⟩

/-- Retain the actual supplied slope before the unchanged original residual search. -/
private def prepareScalars (polynomial : CoefficientPolynomial) (degree : Nat.Positive.RootDegree)
    (slopeBox : Box) (denominator : ValuePreparation output radicand current)
    (slope : Fraction.Rational) (slope_eq : slope = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial slopeBox)
    (slopePositive : 0 < slope) (start : Nat) : InverseScalars polynomial degree slopeBox denominator start := by
  let ceiling := InverseRootPolynomial.Power.threshold degree
  exact InverseScalars.ofCeiling polynomial degree slopeBox denominator slope slope_eq slopePositive
    ⟨ceiling, rfl, InverseRootPolynomial.Power.threshold_positive degree⟩ start

/-- Restrict the actual centered source square using the unchanged original seedRadius operation. -/
private def prepareDomain (center : Canonical) (sourceBox : Box) (sourceRadius : Fraction.Rational)
    (sourcePositive : 0 < sourceRadius)
    (source_eq : sourceBox = Box.Square.Centered.Affine.centeredSquare center sourceRadius sourcePositive.le)
    {start : Nat} (scalars : InverseScalars polynomial degree slopeBox denominator start) :
    InverseDomain center sourceBox sourceRadius scalars := by
  let radius := InverseRootPolynomial.Power.seedRadius sourceRadius scalars.targetData.val scalars.slopeData.val
  have positive : 0 < radius := InverseRootPolynomial.Power.seedRadius_positive
    sourcePositive scalars.targetData.property.2 scalars.slopeData.property.2.le
  have bounded : radius ≤ sourceRadius := (InverseRootPolynomial.Power.seedRadius_bounds _ _ _).1
  have payment : scalars.slopeData.val * (2 * radius ^ 2) ≤ scalars.targetData.val :=
    InverseRootPolynomial.Power.seedRadius_payment sourcePositive scalars.targetData.property.2
      scalars.slopeData.property.2.le
  let box := Box.Square.Centered.Affine.centeredSquare center radius positive.le
  have refines : box.Refines sourceBox := by
    rw [source_eq]
    exact ⟨Arithmetic.sub_le_sub_left_direct bounded _,
      Arithmetic.add_le_add_direct (Basic.le_refl center.re) bounded,
      Arithmetic.sub_le_sub_left_direct bounded _,
      Arithmetic.add_le_add_direct (Basic.le_refl center.im) bounded⟩
  have centerInside : box.Contains center := by
    have lower (coordinate : Fraction.Rational) : coordinate - radius ≤ coordinate :=
      (Arithmetic.sub_le_sub_left_direct positive.le coordinate).trans_eq (by ring1)
    have upper (coordinate : Fraction.Rational) : coordinate ≤ coordinate + radius :=
      (show coordinate = coordinate + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) positive.le)
    exact ⟨lower center.re, upper center.re, lower center.im, upper center.im⟩
  exact ⟨⟨radius, rfl, positive, bounded, payment⟩, ⟨box, rfl,
    Box.Square.Centered.centeredSquare_proper center positive, refines, centerInside,
    fun _ inside => Box.Square.Centered.centeredSquare_normSq_sub_center_le center positive.le inside⟩⟩

variable {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : FaceIndex coordinates} {outer inner : Fraction.Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}

/-- Build the same original seed from its actual retained scalar request and source-square values. -/
public def InversePreparation.ofScalars
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (center : Canonical) (center_eq : center = query.input.sample 0)
    (output : GeometricApproximation) (output_eq : output = query.geometric)
    (radicand : Canonical) (radicand_eq : radicand = polynomial.eval center)
    (denominator : ValuePreparation output radicand current)
    (sourceBox : Box) (sourceRadius : Fraction.Rational) (sourcePositive : 0 < sourceRadius)
    (source_eq : sourceBox = Box.Square.Centered.Affine.centeredSquare center sourceRadius sourcePositive.le)
    (slopeBox : Box)
    (sourceInside : ∀ point, sourceBox.Contains point → slopeBox.Contains point)
    (start : Nat) (scalars : InverseScalars polynomial degree slopeBox denominator start) :
    InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator start := by
  let domain := prepareDomain center sourceBox sourceRadius sourcePositive source_eq scalars
  let stage := scalars.request.stage
  let anchor := output.sample stage
  let inverse := anchor⁻¹
  let tail := denominator.apartTail
  have later : denominator.request.stage ≤ stage :=
    (Data.Nat.Order.le_max_right start denominator.request.stage).trans scalars.request.lower
  have tailLater : tail.1 ≤ stage := denominator.apartTail_floor.trans_le later
  have clamped : max tail.1 stage = stage := (Data.Nat.Order.max_eq_natMax _ _).trans (Nat.max_eq_right tailLater)
  have anchorLower : denominator.lower ≤ normSq anchor := denominator.apartTail_lowerSq.symm.trans_le
    (((output.tail tail.1).sample_lower tail.2 stage).trans_eq
      (congrArg (fun index => normSq (output.sample index)) clamped))
  have centerAtStage : query.input.sample stage = center :=
    ((query.input_sample stage).trans (query.input_sample 0).symm).trans center_eq.symm
  have radicandAtStage : radicand = polynomial.eval (query.input.sample stage) :=
    radicand_eq.trans (congrArg polynomial.eval centerAtStage).symm
  have powerResidual : normSq (anchor ^ degree.value - radicand) ≤ quarterRadius 1 stage :=
    (congrArg₂ (fun sheet value : Canonical => normSq (sheet ^ degree.value - value))
      (congrArg (fun program : GeometricApproximation => program.sample stage) output_eq) radicandAtStage).trans_le
        (query.power_residual stage)
  have centerSlope : slopeBox.Contains center :=
    sourceInside center (domain.2.property.2.2.1.contains domain.2.property.2.2.2.1)
  have small : ∀ point, domain.2.val.Contains point →
      normSq (1 - polynomial.eval point * inverse ^ degree.value) ≤ scalars.ceilingData.val := by
    intro point inside
    have pointInside := sourceInside point (domain.2.property.2.2.1.contains inside)
    have variation : normSq (polynomial.eval point - radicand) ≤
        scalars.slopeData.val * normSq (point - center) :=
      (congrArg (fun value : Canonical => normSq (polynomial.eval point - value)) radicand_eq).trans_le
        ((Dense.Gaussian.Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial
          pointInside centerSlope).trans_eq
          (congrArg (fun value => value * normSq (point - center)) scalars.slopeData.property.1).symm)
    have upper := InverseRootPolynomial.Power.inverse_seed_residual_le degree.value anchor inverse
      (polynomial.eval point) radicand rfl denominator.lower (quarterRadius 1 stage)
      (scalars.slopeData.val * normSq (point - center)) denominator.lower_positive anchorLower powerResidual variation
    have spatial : scalars.slopeData.val * normSq (point - center) ≤ scalars.targetData.val :=
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (domain.2.property.2.2.2.2 point inside)
        scalars.slopeData.property.2.le).trans domain.1.property.2.2.2
    have temporal : quarterRadius 1 stage ≤ scalars.targetData.val :=
      scalars.request.allowance_eq.symm.trans_le scalars.request.accurate.le
    have paid := Field.divide_mono
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct temporal spatial)
        (by decide : (0 : Fraction.Rational) ≤ 2))
      (Arithmetic.pow_pos_direct denominator.lower_positive degree.value)
    have total : 2 * (scalars.targetData.val + scalars.targetData.val) / denominator.lower ^ degree.value =
        scalars.ceilingData.val := by
      rw [scalars.targetData.property.1, scalars.lowerPowerData.property.1]
      apply Fraction.Field.mul_right_cancel_of_ne (c := denominator.lower ^ degree.value)
        (Arithmetic.pow_pos_direct denominator.lower_positive degree.value).ne'
      rw [Fraction.Field.div_mul_cancel_of_ne _ _
        (Arithmetic.pow_pos_direct denominator.lower_positive degree.value).ne']
      have four : (scalars.ceilingData.val * denominator.lower ^ degree.value / 4) * 4 =
          scalars.ceilingData.val * denominator.lower ^ degree.value :=
        Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
      exact (show 2 * (scalars.ceilingData.val * denominator.lower ^ degree.value / 4 +
        scalars.ceilingData.val * denominator.lower ^ degree.value / 4) =
          (scalars.ceilingData.val * denominator.lower ^ degree.value / 4) * 4 by ring1).trans four
    exact upper.trans (paid.trans_eq total)
  have smallCanonical : ∀ point, domain.2.val.Contains point →
      Gaussian.Basic.Canonical.normSq (1 - polynomial.eval point * inverse ^ degree.value) ≤
        scalars.ceilingData.val := by
    intro point inside
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using small point inside
  let model := InverseRootPolynomial.Model.ofSeedPower degree polynomial domain.2.val inverse scalars.ceilingData.val
    scalars.ceilingData.property.1 smallCanonical
  exact ⟨scalars, domain, ⟨anchor, rfl, anchorLower⟩, ⟨inverse, rfl⟩, ⟨model,
    InverseRootPolynomial.Model.ofSeedPower_value degree polynomial domain.2.val inverse scalars.ceilingData.val
      scalars.ceilingData.property.1 smallCanonical,
    InverseRootPolynomial.Model.ofSeedPower_bound degree polynomial domain.2.val inverse scalars.ceilingData.val
      scalars.ceilingData.property.1 smallCanonical⟩⟩

/-- Prepare the original Model from the actual query output, its saved Y payment and supplied source-square caches.

The same actual polynomial, center, output, radicand and ValuePreparation
supply the unchanged finite residual search and anchor. The source box
and slope are values: the energy specialization can retain its original
leaf slope, while a boundary specialization supplies its derived open box.
All geometric domain evidence is derived by those actual constructors;
no root matching or analytic comparison premise is required here.
-/
public def prepareInverseModel
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (center : Canonical) (center_eq : center = query.input.sample 0)
    (output : GeometricApproximation) (output_eq : output = query.geometric)
    (radicand : Canonical) (radicand_eq : radicand = polynomial.eval center)
    (denominator : ValuePreparation output radicand current)
    (sourceBox : Box) (sourceRadius : Fraction.Rational) (sourcePositive : 0 < sourceRadius)
    (source_eq : sourceBox = Box.Square.Centered.Affine.centeredSquare center sourceRadius sourcePositive.le)
    (slopeBox : Box) (slope : Fraction.Rational)
    (slope_eq : slope = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial slopeBox)
    (slopePositive : 0 < slope)
    (sourceInside : ∀ point, sourceBox.Contains point → slopeBox.Contains point)
    (start : Nat) : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator start := by
  let scalars := prepareScalars polynomial degree slopeBox denominator slope slope_eq slopePositive start
  exact InversePreparation.ofScalars query center center_eq output output_eq radicand radicand_eq denominator
    sourceBox sourceRadius sourcePositive source_eq slopeBox sourceInside start scalars

public section

namespace InversePreparation

variable {center : Canonical} {sourceBox : Box} {sourceRadius : Fraction.Rational} {start : Nat}

/-- Read the actual once-observed anchor of the original selected Y program. -/
@[expose] def anchor (retained : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator start) : Canonical := retained.anchorData.val

/-- Read the same once-computed reciprocal of the actual saved anchor. -/
@[expose] def inverse
    (retained : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator start) : Canonical :=
  retained.inverseData.val

/-- Read the original finite Model prepared from that retained reciprocal and ceiling. -/
@[expose] def model (retained : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator start) :
    InverseRootPolynomial.Model polynomial retained.domain.2.val degree := retained.modelData.val

/-- The saved anchor is the exact reading at the same original paid stage. -/
theorem anchor_eq (retained : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator start) :
    retained.anchor = output.sample retained.scalars.request.stage :=
  retained.anchorData.property.1

/-- The saved anchor meets the same selected output tail's positive quadrance floor. -/
theorem anchor_lower (retained : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator start) :
    denominator.lower ≤ normSq retained.anchor := retained.anchorData.property.2

/-- The retained reciprocal belongs to that same actual anchor. -/
theorem inverse_eq (retained : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator start) : retained.inverse = retained.anchor⁻¹ :=
  retained.inverseData.property

/-- The original Model stores exactly the retained reciprocal's constant polynomial. -/
theorem model_value (retained : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator start) :
    retained.model.value = Dense.Basic.DensePolynomial.constant retained.inverse := retained.modelData.property.1

/-- The original Model stores exactly the retained paid numerical ceiling. -/
theorem model_bound (retained : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator start) :
    retained.model.bound = retained.scalars.ceilingData.val := retained.modelData.property.2

/-- The paid seed observation is cofinal with the actual requested starting stage. -/
theorem stage_ge (retained : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator start) :
    start ≤ retained.scalars.request.stage :=
  (Data.Nat.Order.le_max_left start denominator.request.stage).trans
    retained.scalars.request.lower

/-- The initial constant polynomial is aligned exactly with its same original Y anchor.

This identity names the retained actual anchor. It is stronger than a
small power residual, while propagation to nearby later Y readings
remains a separate finite comparison claim.
-/
theorem anchor_alignment
    (retained : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := slopeBox)
      center sourceBox sourceRadius denominator start) (point : Canonical) :
    retained.model.value.eval point * retained.anchor = 1 := by
  have positive : 0 < normSq retained.anchor :=
    denominator.lower_positive.trans_le retained.anchor_lower
  have nonzero : retained.anchor ≠ 0 := by
    intro zero
    have impossible := positive.trans_eq ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero)
    exact (lt_irrefl 0 impossible).elim
  rw [retained.model_value, Dense.Basic.DensePolynomial.eval_constant]
  exact (congrArg (fun inverse : Canonical => inverse * retained.anchor) retained.inverse_eq).trans
    (Gaussian.Basic.Canonical.inv_mul_cancel retained.anchor nonzero)

end InversePreparation

end

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt
