module

import Purelib.Roots.Power.Frame.Preparation.Budget
import Purelib.Roots.Power.Frame.Preparation.Budget.Coordinates
public import Purelib.Roots.Power.Frame.Preparation.Region.InverseModel
public import Purelib.Roots.Power.MeshCoords.InverseModel.Boundary
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# One retained reciprocal model on an entire later ordinary leaf

A uniform source and dyadic depth payment precede the final mesh. Each
leaf and sheet then supplies one actual point query, one original Y
payment and one aligned Model. The returned original boundary preparation
covers both halves and every closed side of the same saved leaf.
-/

namespace Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt

open Purelib
open Purelib.Roots.Power.Frame.Preparation renaming Budget -> ScalarBudget
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {baseBudget : Budget cell clearance degree} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {box : Box} {lower upper : Fraction.Rational}
  {source : InverseSource baseBudget savedPolynomial box lower upper}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}

/-- Exact rational reassociation of the original quarter tolerance and spatial denominator. -/
private theorem quarter_ratio (first allowance margin slope : Fraction.Rational) (slopePositive : 0 < slope) :
    (first * allowance / 4) * margin / (64 * slope) = first * allowance * margin / (256 * slope) := by
  have largePositive : (0 : Fraction.Rational) < 256 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)
  have smallPositive : (0 : Fraction.Rational) < 64 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)
  apply Fraction.Field.mul_right_cancel_of_ne (c := 256 * slope)
    (Arithmetic.mul_pos_direct largePositive slopePositive).ne'
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.mul_pos_direct largePositive slopePositive).ne']
  calc
    _ = (((first * allowance / 4) * margin / (64 * slope)) * (64 * slope)) * 4 := by ring1
    _ = ((first * allowance / 4) * margin) * 4 := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.mul_pos_direct smallPositive slopePositive).ne']
    _ = ((first * allowance / 4) * 4) * margin := by ring1
    _ = first * allowance * margin := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)]

/-- The fixed degree identities determine the same mismatch allowance in every original alignment tuple. -/
private theorem allowance_same {budget : Budget cell clearance degree} {mesh : Mesh budget}
    {coordinates : Coordinates mesh} {position : FaceIndex coordinates}
    {output : GeometricApproximation} {radicand : Canonical} {current start : Nat}
    {denominator : ValuePreparation output radicand current}
    (scalars : AlignmentScalars coordinates position denominator start)
    (constants : InverseRootComparison.Power.MismatchConstants degree) :
    scalars.allowance = constants.allowance := by
  have inverseSame : scalars.inverse = constants.inverse :=
    scalars.inverseData.property.trans constants.inverse_eq.symm
  have polynomialSame : scalars.mismatch = constants.polynomial := scalars.mismatchData.property.trans
    ((congrArg (fun value => InverseRootComparison.Power.mismatchPolynomial degree.value value) inverseSame).trans
      constants.polynomial_eq.symm)
  have coefficientSame : scalars.coefficient = constants.coefficient := scalars.coefficientData.property.1.trans
    ((congrArg (fun value => Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound value
      InverseRootPolynomial.Power.residualBox) polynomialSame).trans constants.coefficient_eq.symm)
  exact scalars.allowanceData.property.1.trans
    ((congrArg (fun value : Fraction.Rational => min 1 (1 / (8 * value))) coefficientSame).trans
      constants.allowance_eq.symm)

/-- The actual original aligned domain retains the uniform radius when its original lower and margin do. -/
private theorem aligned_radius_le {budget : Budget cell clearance degree} {mesh : Mesh budget}
    {coordinates : Coordinates mesh} {position : FaceIndex coordinates} {center : Canonical} {sourceBox : Box}
    {output : GeometricApproximation} {radicand : Canonical} {current start : Nat}
    {denominator : ValuePreparation output radicand current}
    (paid : InverseSource.InverseRadius source constants ceiling)
    (retained : AlignedInversePreparation (slopeBox := source.ambient) coordinates position center sourceBox
      source.radius denominator start)
    (floorBound : paid.floor ≤ denominator.lower) (marginRead : retained.scalars.margin = paid.margin) :
    paid.radius ≤ retained.domain.1.val := by
  have slopeRead : retained.seed.scalars.slopeData.val = source.slope :=
    retained.seed.scalars.slopeData.property.1.trans source.slope_eq.symm
  have ceilingRead : retained.seed.scalars.ceilingData.val = ceiling.val :=
    retained.seed.scalars.ceilingData.property.1.trans ceiling.property.1.symm
  have lowerRead : retained.seed.scalars.lowerPowerData.val = denominator.lower ^ degree.value :=
    retained.seed.scalars.lowerPowerData.property.1
  have targetRead : retained.seed.scalars.targetData.val = ceiling.val * denominator.lower ^ degree.value / 4 :=
    retained.seed.scalars.targetData.property.1.trans
      (congrArg₂ (fun first last : Fraction.Rational => first * last / 4) ceilingRead lowerRead)
  have seedRead : retained.seed.domain.1.val = InverseRootPolynomial.Power.seedRadius source.radius
      (ceiling.val * denominator.lower ^ degree.value / 4) source.slope :=
    retained.seed.domain.1.property.1.trans
      (congrArg₂ (fun target slope : Fraction.Rational =>
        InverseRootPolynomial.Power.seedRadius source.radius target slope) targetRead slopeRead)
  have seedBound : paid.radius ≤ retained.seed.domain.1.val :=
    (paid.radius_le_seedRadius denominator.lower floorBound).trans_eq seedRead.symm
  have toleranceRead : retained.scalars.tolerance = denominator.lower * constants.allowance / 4 :=
    retained.scalars.toleranceData.property.1.trans
      (congrArg (fun value : Fraction.Rational => denominator.lower * value / 4)
        (allowance_same retained.scalars constants))
  have ratioRead : retained.scalars.tolerance * retained.scalars.margin / (64 * retained.seed.scalars.slopeData.val) =
      denominator.lower * constants.allowance * paid.margin / (256 * source.slope) :=
    (congrArg (fun values : Fraction.Rational × (Fraction.Rational × Fraction.Rational) =>
      values.1 * values.2.1 / (64 * values.2.2))
      (congrArg₂ Prod.mk toleranceRead (congrArg₂ Prod.mk marginRead slopeRead))).trans
        (quarter_ratio denominator.lower constants.allowance paid.margin source.slope source.slopeData.property.2)
  have variationRead : retained.variation.radius = min 1 (min source.radius
      (denominator.lower * constants.allowance * paid.margin / (256 * source.slope))) :=
    retained.variation.2.property.1.trans (congrArg (fun value : Fraction.Rational => min 1
      (min source.radius value)) ratioRead)
  have variationBound : paid.radius ≤ retained.variation.radius :=
    (paid.radius_le_variationRadius denominator.lower floorBound).trans_eq variationRead.symm
  exact (Basic.le_min seedBound variationBound).trans_eq retained.domain.1.property.1.symm

set_option cleanup.letToHave false in
/-- Prepare one actual boundary Model covering the entire same final leaf and sheet.

The mesh is the original retained budget at its chosen depth, and the
query is an actual supplied value on that mesh. The original source
clearance, inverse-target radius, Y program and five-field Model are
retained. No H nonvanishing, caller matching or coverage certificate is
required. The uniform depth Search was completed before this mesh.
-/
public def prepareOnLeaf (degree : Nat.Positive.RootDegree) (baseBudget : Budget cell clearance degree)
    (depth : Nat) (ordered : baseBudget.depth ≤ depth) (fineBudget : Budget cell clearance degree)
    (budget_eq : fineBudget = baseBudget.withDepthFloor depth) (mesh : Mesh fineBudget)
    (coordinates : Coordinates mesh) (position : FaceIndex coordinates)
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : QueryAt fineBudget mesh coordinates position outer inner outerUnit innerUnit)
    (source : InverseSource baseBudget savedPolynomial box lower upper)
    (constants : InverseRootComparison.Power.MismatchConstants degree)
    (ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value})
    (paid : InverseSource.InverseRadius source constants ceiling) (current start : Nat) :
    {retained : BoundaryPreparation query current start // paid.radius ≤ retained.aligned.domain.1.val} := by
  let leaf : Faces.Leaf mesh.vertices := coordinates.leaf mesh position.1
  have depthRead : fineBudget.depth = depth := (congrArg Budget.depth budget_eq).trans
    (baseBudget.withDepthFloor_depth_of_le depth ordered)
  have member : leaf.1.val ∈ PreparedBoxPartitions.cells depth cell.box :=
    (congrArg (fun value : Nat => leaf.1.val ∈ PreparedBoxPartitions.cells value cell.box) depthRead).mp leaf.1.property
  let center : Canonical := query.input.sample 0
  let output : GeometricApproximation := query.geometric
  let radicand : Canonical := polynomial.eval center
  have inCell : cell.box.Contains center := fineBudget.leaf_contains
    leaf.1.property (query.input_inside 0)
  let denominator : ValuePreparation output radicand current :=
    prepareValue query output rfl radicand rfl (clearance.eval_ne_zero inCell) current
  let pointSource := source.atLeaf depth ordered leaf.1.val member center (query.input_inside 0)
  have ambientRead := source.atLeaf_ambient depth ordered leaf.1.val member center (query.input_inside 0)
  have innerRead : pointSource.2.2.2.1.val = Box.Square.Centered.Affine.centeredSquare center source.radius
      source.radius_bounds.1.le :=
    source.atLeaf_box depth ordered leaf.1.val member center (query.input_inside 0)
  have refines : pointSource.2.2.2.1.val.Refines source.ambient :=
    (congrArg (fun value : Box => pointSource.2.2.2.1.val.Refines value) ambientRead).mp
      pointSource.2.2.2.1.property.2.2.2
  let scalars : AlignmentScalars coordinates position denominator start :=
    AlignmentScalars.ofConstants coordinates position denominator constants start
  let seedScalars : InverseScalars polynomial degree source.ambient denominator scalars.selection.stage :=
    InverseScalars.ofCeiling polynomial degree source.ambient denominator source.slope
    source.slope_eq source.slopeData.property.2 ceiling scalars.selection.stage
  let seed : InversePreparation (polynomial := polynomial) (degree := degree) (slopeBox := source.ambient)
      center pointSource.2.2.2.1.val source.radius denominator scalars.selection.stage :=
    InversePreparation.ofScalars query center rfl output rfl radicand rfl denominator
    pointSource.2.2.2.1.val source.radius source.radius_bounds.1 innerRead source.ambient
    (fun _point inside => refines.contains inside) scalars.selection.stage seedScalars
  let aligned : AlignedInversePreparation (slopeBox := source.ambient) coordinates position center
      pointSource.2.2.2.1.val source.radius denominator start :=
    AlignedInversePreparation.ofSeed scalars seed source.radius_bounds.1
  have bankRadius : (coordinates.get mesh position.1).radius = baseBudget.data.coordinateRadius :=
    (coordinates.get mesh position.1).radius_eq.trans
      ((congrArg (fun budget : Budget cell clearance degree => budget.data.coordinateRadius) budget_eq).trans
        (congrArg ScalarBudget.coordinateRadius (baseBudget.withDepthFloor_data depth)))
  have lowerRead : paid.floor = min 1 (clearance.bound / 4) := paid.floor_eq.trans
    (congrArg (fun value : Fraction.Rational => min 1 (value / 4)) source.ambientData.property.2.2.1)
  have actualLower : denominator.lower = min 1 (normSq radicand / 4) := denominator.lower_eq.trans
    (congrArg (fun value : Fraction.Rational => min 1 value) denominator.target_eq)
  have lowerBound : paid.floor ≤ denominator.lower := lowerRead.trans_le
    ((Basic.min_le_min (Basic.le_refl (1 : Fraction.Rational))
      (Field.divide_mono (clearance.lower center inCell) (by decide : (0 : Fraction.Rational) < 4))).trans_eq
        actualLower.symm)
  have marginRead : aligned.scalars.margin = paid.margin := aligned.scalars.marginData.property.1.trans
    ((((ScalarBudget.FibreAt.inverseSeparation_margin (budget := fineBudget.data)
      (coordinates.leaf mesh position.1).2.corners.lowerLeft position.2.1).trans
      (Segment.Budget.margin_eq fineBudget.data)).trans
      ((congrArg (fun budget : Budget cell clearance degree => Segment.margin budget.source) budget_eq).trans
        (congrArg Segment.margin (baseBudget.withDepthFloor_source depth)))).trans paid.marginData.property.1.symm)
  have bounded : paid.radius ≤ aligned.domain.1.val := aligned_radius_le paid aligned lowerBound marginRead
  let result : BoundaryPreparation query current start := by
    refine ⟨⟨center, rfl⟩, ⟨output, rfl⟩, ⟨radicand, rfl⟩, denominator,
      ⟨⟨source.ambient, (congrArg (fun value : Box => value.StrictContains center) ambientRead).mp
        pointSource.1.property⟩, ⟨source.slope, source.slope_eq, source.slopeData.property.2⟩,
        ⟨source.radius, source.radius_bounds.1⟩,
        ⟨pointSource.2.2.2.1.val, innerRead, pointSource.2.2.2.1.property.2.1,
          pointSource.2.2.2.1.property.2.2.1, refines⟩,
        ⟨pointSource.2.2.2.2.val, pointSource.2.2.2.2.property.1, ?_⟩⟩, aligned⟩
    intro point inside
    exact (pointSource.2.2.2.2.property.2 point inside).trans_eq
      (congrArg (fun value : Fraction.Rational => value ^ 2) bankRadius.symm)
  exact ⟨result, bounded⟩

set_option cleanup.letToHave false in
/-- The newly anchored leaf uses the same retained source ambient and the original fixed half-clearance.

The equalities read the actual fields of the prepared source square.
Changing the spatial depth or the leaf anchor keeps these two bounds.
-/
public theorem prepareOnLeaf_source_bounds (degree : Nat.Positive.RootDegree)
    (baseBudget : Budget cell clearance degree) (depth : Nat) (ordered : baseBudget.depth ≤ depth)
    (fineBudget : Budget cell clearance degree) (budget_eq : fineBudget = baseBudget.withDepthFloor depth)
    (mesh : Mesh fineBudget) (coordinates : Coordinates mesh) (position : FaceIndex coordinates)
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : QueryAt fineBudget mesh coordinates position outer inner outerUnit innerUnit)
    (source : InverseSource baseBudget savedPolynomial box lower upper)
    (constants : InverseRootComparison.Power.MismatchConstants degree)
    (ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value})
    (paid : InverseSource.InverseRadius source constants ceiling) (current start : Nat) :
    let prepared := (prepareOnLeaf degree baseBudget depth ordered fineBudget budget_eq mesh coordinates position
      query source constants ceiling paid current start).val
    prepared.source.1.val = source.ambient ∧ prepared.region.bound = clearance.bound / 2 := by
  let leaf := coordinates.leaf mesh position.1
  have depthRead : fineBudget.depth = depth := (congrArg Budget.depth budget_eq).trans
    (baseBudget.withDepthFloor_depth_of_le depth ordered)
  have member : leaf.1.val ∈ PreparedBoxPartitions.cells depth cell.box :=
    (congrArg (fun value : Nat => leaf.1.val ∈ PreparedBoxPartitions.cells value cell.box) depthRead).mp leaf.1.property
  exact ⟨rfl,
    (source.atLeaf depth ordered leaf.1.val member (query.input.sample 0) (query.input_inside 0)).2.2.2.2.property.1⟩

/-- A paid later leaf lies in the same saved aligned square, including all of its closed sides. -/
public theorem whole_leaf_inside {depth : Nat} {fineBudget : Budget cell clearance degree}
    {mesh : Mesh fineBudget}
    {coordinates : Coordinates mesh} {position : FaceIndex coordinates}
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    {query : QueryAt fineBudget mesh coordinates position outer inner outerUnit innerUnit}
    {current start : Nat} (paid : InverseSource.InverseRadius source constants ceiling)
    (retained : BoundaryPreparation query current start) (radiusBound : paid.radius ≤ retained.aligned.domain.1.val)
    (budget_eq : fineBudget = baseBudget.withDepthFloor depth)
    (later : paid.selection.stage ≤ depth) (point : Canonical)
    (inside : (coordinates.leaf mesh position.1).1.val.Contains point) :
    retained.aligned.domain.2.val.Contains point := by
  have ordered : baseBudget.depth ≤ depth := paid.selection.lower.trans later
  have depthRead : fineBudget.depth = depth := (congrArg Budget.depth budget_eq).trans
    (baseBudget.withDepthFloor_depth_of_le depth ordered)
  have member : (coordinates.leaf mesh position.1).1.val ∈ PreparedBoxPartitions.cells depth cell.box :=
    (congrArg (fun value : Nat => (coordinates.leaf mesh position.1).1.val ∈
      PreparedBoxPartitions.cells value cell.box) depthRead).mp (coordinates.leaf mesh position.1).1.property
  have distance := Box.normSq_sub_le_diagonalSq inside (query.input_inside 0)
  have diagonal := paid.leaf_diagonal_small depth later member
  have square : paid.radius ^ 2 ≤ retained.aligned.domain.1.val ^ 2 :=
    Arithmetic.pow_le_pow_direct paid.radius_bounds.1.le radiusBound 2
  have quarter : paid.radius ^ 2 / 4 ≤ paid.radius ^ 2 := by
    apply (Field.div_le_iff_pos (by decide : (0 : Fraction.Rational) < 4)).mpr
    exact (show paid.radius ^ 2 = paid.radius ^ 2 * 1 by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide : (1 : Fraction.Rational) ≤ 4)
        (Arithmetic.pow_nonneg_direct paid.radius_bounds.1.le 2))
  have centerRead := congrArg (fun value : Canonical => normSq (point - value)) retained.center_eq
  have near : normSq (point - retained.center) ≤ retained.aligned.domain.1.val ^ 2 :=
    centerRead.trans_le (distance.trans (diagonal.le.trans (quarter.trans square)))
  have original := Box.Square.Centered.centeredBox_contains_of_normSq_sub_le
    retained.aligned.domain.1.property.2.le near
  exact (congrArg (fun value : Box => value.Contains point) retained.aligned.domain.2.property.1).mpr original

/-- Prepare one original point query and one same-sheet Model for a retained leaf.

The actual final budget, mesh, inverse bank and global numerical caches
are supplied as values. The fixed first-half vertex is only the model's
anchor; the same returned domain covers both halves and all four sides.
-/
public def prepareLeaf (degree : Nat.Positive.RootDegree) (baseBudget : Budget cell clearance degree)
    (depth : Nat) (ordered : baseBudget.depth ≤ depth) (fineBudget : Budget cell clearance degree)
    (budget_eq : fineBudget = baseBudget.withDepthFloor depth) (mesh : Mesh fineBudget)
    (coordinates : Coordinates mesh) (row : Fin coordinates.count) (sheet : Fin degree.value)
    (source : InverseSource baseBudget savedPolynomial box lower upper)
    (constants : InverseRootComparison.Power.MismatchConstants degree)
    (ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value})
    (paid : InverseSource.InverseRadius source constants ceiling) (current start : Nat) :
    (query : QueryAt fineBudget mesh coordinates (row, sheet, (0 : Fin 2)) 0 0
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩) ×
      {retained : BoundaryPreparation query current start // paid.radius ≤ retained.aligned.domain.1.val} :=
  let query : QueryAt fineBudget mesh coordinates (row, sheet, (0 : Fin 2)) 0 0
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ :=
    prepareAt fineBudget mesh coordinates (row, sheet, (0 : Fin 2)) 0 0
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  let retained : {value : BoundaryPreparation query current start //
      paid.radius ≤ value.aligned.domain.1.val} :=
    prepareOnLeaf degree baseBudget depth ordered fineBudget budget_eq mesh coordinates
      (row, sheet, (0 : Fin 2)) query source constants ceiling paid current start
  ⟨query, retained⟩

/-- Every actual query on either half of the paid leaf has the same retained initial reciprocal branch. -/
public theorem whole_leaf_initial_mismatch {depth : Nat} {fineBudget : Budget cell clearance degree}
    {mesh : Mesh fineBudget} {coordinates : Coordinates mesh} {position : FaceIndex coordinates}
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    {query : QueryAt fineBudget mesh coordinates position outer inner outerUnit innerUnit}
    {current start : Nat} (paid : InverseSource.InverseRadius source constants ceiling)
    (retained : BoundaryPreparation query current start) (radiusBound : paid.radius ≤ retained.aligned.domain.1.val)
    (budget_eq : fineBudget = baseBudget.withDepthFloor depth) (depthLater : paid.selection.stage ≤ depth)
    {lastHalf : Fin 2} {lastOuter lastInner : Fraction.Rational}
    {lastOuterUnit : 0 ≤ lastOuter ∧ lastOuter ≤ 1} {lastInnerUnit : 0 ≤ lastInner ∧ lastInner ≤ 1}
    (last : QueryAt fineBudget mesh coordinates (position.1, position.2.1, lastHalf)
      lastOuter lastInner lastOuterUnit lastInnerUnit)
    (stage : Nat) (later : retained.aligned.scalars.selection.stage ≤ stage) :
    normSq (1 - last.geometric.sample stage * retained.aligned.model.value.eval (last.input.sample 0)) ≤
      retained.aligned.scalars.allowance / 4 :=
  retained.aligned.initial_mismatch query retained.center_eq retained.output_eq
    (fun _point inside => retained.source.2.2.2.1.property.2.2.2.contains inside) last
    (whole_leaf_inside paid retained radiusBound budget_eq depthLater _ (last.input_inside 0)) stage later

/-- The same finite reciprocal refinement is aligned to every saved query on either half of the whole leaf. -/
public theorem whole_leaf_refine_reading_error {depth : Nat} {fineBudget : Budget cell clearance degree}
    {mesh : Mesh fineBudget} {coordinates : Coordinates mesh} {position : FaceIndex coordinates}
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    {query : QueryAt fineBudget mesh coordinates position outer inner outerUnit innerUnit}
    {current start : Nat} (paid : InverseSource.InverseRadius source constants ceiling)
    (retained : BoundaryPreparation query current start) (radiusBound : paid.radius ≤ retained.aligned.domain.1.val)
    (budget_eq : fineBudget = baseBudget.withDepthFloor depth) (depthLater : paid.selection.stage ≤ depth)
    (payment : AlignedInversePreparation.RefinementPayment retained.region.bound retained.aligned)
    {lastHalf : Fin 2} {lastOuter lastInner : Fraction.Rational}
    {lastOuterUnit : 0 ≤ lastOuter ∧ lastOuter ≤ 1} {lastInnerUnit : 0 ≤ lastInner ∧ lastInner ≤ 1}
    (last : QueryAt fineBudget mesh coordinates (position.1, position.2.1, lastHalf)
      lastOuter lastInner lastOuterUnit lastInnerUnit)
    (stage : Nat) (later : payment.2.stage ≤ stage) (index : Nat) :
    normSq ((retained.aligned.model.refinePower retained.aligned.scalars.inverse
      retained.aligned.scalars.inverseData.property index).value.eval (last.input.sample 0) -
        (last.geometric.sample stage)⁻¹) ≤
      (quarterRadius (retained.aligned.scalars.allowance / 4) index +
        64 * normSq retained.aligned.scalars.inverse * (quarterRadius 1 stage / retained.region.bound)) /
          normSq (last.geometric.sample stage) :=
  retained.aligned.refine_reading_error query retained.center_eq retained.output_eq
    (fun _point inside => retained.source.2.2.2.1.property.2.2.2.contains inside)
    retained.region payment last
    (whole_leaf_inside paid retained radiusBound budget_eq depthLater _ (last.input_inside 0)) stage later index

/-- The original query and boundary-Model tuples stored once at every actual leaf and sheet.

The two original dependent vectors retain the actual leaf and sheet
indices. Both triangle halves subsequently read this SAME entry; the
alias introduces no new model, cache record or alternate coordinate bank.
-/
@[expose] public def LeafModels {fineBudget : Budget cell clearance degree} {mesh : Mesh fineBudget}
    (coordinates : Coordinates mesh) (paid : InverseSource.InverseRadius source constants ceiling)
    (current start : Nat) : Type 3 :=
  DependentVector fun row : Fin coordinates.count =>
    DependentVector fun sheet : Fin degree.value =>
      (query : QueryAt fineBudget mesh coordinates (row, sheet, (0 : Fin 2)) 0 0
        ⟨by decide, by decide⟩ ⟨by decide, by decide⟩) ×
        {retained : BoundaryPreparation query current start // paid.radius ≤ retained.radius}

/-- Materialize one original returned Model for every actual leaf and sheet.

The actual row and sheet counts are retained before either callback. The
same supplied source/degree/radius values feed prepareLeaf, with no
second per-half or per-side model preparation.
-/
public def prepareLeaves (degree : Nat.Positive.RootDegree) (baseBudget : Budget cell clearance degree)
    (depth : Nat) (ordered : baseBudget.depth ≤ depth) (fineBudget : Budget cell clearance degree)
    (budget_eq : fineBudget = baseBudget.withDepthFloor depth) (mesh : Mesh fineBudget)
    (coordinates : Coordinates mesh)
    (source : InverseSource baseBudget savedPolynomial box lower upper)
    (constants : InverseRootComparison.Power.MismatchConstants degree)
    (ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value})
    (paid : InverseSource.InverseRadius source constants ceiling) (current start : Nat) :
    LeafModels coordinates paid current start :=
  let count := coordinates.count
  let sheets := degree.value
  DependentVector.ofFn (size := count) fun row =>
    DependentVector.ofFn (size := sheets) fun sheet =>
      Sigma.casesOn
        (prepareLeaf degree baseBudget depth ordered fineBudget budget_eq mesh coordinates row sheet
          source constants ceiling paid current start)
        (fun query retained =>
          ⟨query, retained.val, retained.property.trans_eq retained.val.radius_eq.symm⟩)

set_option cleanup.letToHave false in
/-- Each actual stored leaf and sheet keeps the original source ambient and half-clearance.

The proof reads the entries of the same original prepared leaf bank.
Neither its numerical bounds nor the associated root data are reconstructed.
-/
public theorem prepareLeaves_source_bounds (degree : Nat.Positive.RootDegree)
    (baseBudget : Budget cell clearance degree) (depth : Nat) (ordered : baseBudget.depth ≤ depth)
    (fineBudget : Budget cell clearance degree) (budget_eq : fineBudget = baseBudget.withDepthFloor depth)
    (mesh : Mesh fineBudget) (coordinates : Coordinates mesh)
    (source : InverseSource baseBudget savedPolynomial box lower upper)
    (constants : InverseRootComparison.Power.MismatchConstants degree)
    (ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value})
    (paid : InverseSource.InverseRadius source constants ceiling) (current start : Nat)
    (row : Fin coordinates.count) (sheet : Fin degree.value) :
    let models := prepareLeaves degree baseBudget depth ordered fineBudget budget_eq mesh coordinates
      source constants ceiling paid current start
    let model := ((models.get row).get sheet).2.val
    model.source.1.val = source.ambient ∧ model.region.bound = clearance.bound / 2 := by
  let Entry (row : Fin coordinates.count) (sheet : Fin degree.value) :=
    (query : QueryAt fineBudget mesh coordinates (row, sheet, (0 : Fin 2)) 0 0
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩) ×
      {retained : BoundaryPreparation query current start // paid.radius ≤ retained.radius}
  let entry (row : Fin coordinates.count) (sheet : Fin degree.value) : Entry row sheet :=
    Sigma.casesOn
      (prepareLeaf degree baseBudget depth ordered fineBudget budget_eq mesh coordinates row sheet
        source constants ceiling paid current start)
      (fun query retained =>
        ⟨query, retained.val, retained.property.trans_eq retained.val.radius_eq.symm⟩)
  let make (row : Fin coordinates.count) : DependentVector (Entry row) := DependentVector.ofFn (entry row)
  let models := prepareLeaves degree baseBudget depth ordered fineBudget budget_eq mesh coordinates
    source constants ceiling paid current start
  have rowRead : models.get row = make row := DependentVector.ofFn_get make row
  have leafRead : (models.get row).get sheet = entry row sheet :=
    (congrArg (fun choices : DependentVector (Entry row) => choices.get sheet) rowRead).trans
      (DependentVector.ofFn_get (entry row) sheet)
  let read (owner : Entry row sheet) : Prop :=
    owner.2.val.source.1.val = source.ambient ∧ owner.2.val.region.bound = clearance.bound / 2
  let query := prepareAt fineBudget mesh coordinates (row, sheet, (0 : Fin 2)) 0 0
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have original : read (entry row sheet) := prepareOnLeaf_source_bounds degree baseBudget depth ordered
    fineBudget budget_eq mesh coordinates (row, sheet, (0 : Fin 2)) query source constants ceiling paid current start
  exact (congrArg read leafRead).mpr original

end Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt
