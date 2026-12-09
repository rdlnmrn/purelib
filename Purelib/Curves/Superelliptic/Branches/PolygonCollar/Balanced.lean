module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Basic
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions.Balanced
import Purelib.Curves.Superelliptic.Branches.Polygon.Directions
import Purelib.Curves.Superelliptic.Branches.Polygon.Directions.Balanced
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Polygon.Collar.Width
import Purelib.Topology.Chain.PathBoundary.Cyclic

/-!
# Balanced positive-width collars of the original joined polygon

The finite direction request is paid before producing one refined path.
Its actual polygon and balanced corner bank produce the original collar
at an exact width proportional to the retained dyadic step. The certificate
retains local width payments, not geometric separation of nonneighbor faces.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_eq_mul_pow quarterRadius_le_scale)
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar

open ParameterSampling (DirectionPreparation)

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

/-- A positive proportional width pays at most one fortieth of the original common length floor.

The scalar value is retained independently of the selected depth. Its
certificate controls the same incident projections and direction bank
used by the original collar builder.
-/
@[expose] public def WidthRatio (overlaps : BranchOverlaps cycle start capSquare)
    (sampling : ParameterSampling overlaps requested) (prepared : sampling.DirectionPreparation) : Type :=
  {value : Fraction.Rational // 0 < value ∧
    value ≤ (min 1 (((overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound /
      sampling.lipschitz) / 4)) / 40}

/-- One eightieth of the original common length floor is positive and pays its one-fortieth bound.

The original derivative margin, affine-step floor and multiplier make
that common length floor positive. Dividing by eighty preserves its
positivity and stays below the same floor divided by forty.
-/
public theorem defaultWidthRatio_bounds (overlaps : BranchOverlaps cycle start capSquare)
    (sampling : ParameterSampling overlaps requested) (prepared : sampling.DirectionPreparation) :
    let length := min 1 (((overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound /
      sampling.lipschitz) / 4);
    0 < length / 80 ∧ length / 80 ≤ length / 40 := by
  let alpha := (overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound / sampling.lipschitz
  let length := min 1 (alpha / 4)
  have alphaPositive : 0 < alpha := Field.div_pos_direct
    (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos
      prepared.stepBound_positive) sampling.lipschitz_positive
  have lengthPositive : 0 < length := Basic.lt_min (by decide : (0 : Fraction.Rational) < 1)
    (Field.div_pos_direct alphaPositive (by decide : (0 : Fraction.Rational) < 4))
  exact ⟨Field.div_pos_direct lengthPositive
      (Fraction.Cast.Order.natCast_pos_direct (n := 80) (by decide)),
    Field.div_le_div_of_nonneg_left_direct lengthPositive.le
      (Fraction.Cast.Order.natCast_pos_direct (n := 40) (by decide))
      (Fraction.Cast.Order.natCast_le_direct (m := 40) (n := 80) (by decide))⟩

/-- Retain exactly one eightieth of the original positive common length floor. -/
@[expose] public def defaultWidthRatio (overlaps : BranchOverlaps cycle start capSquare)
    (sampling : ParameterSampling overlaps requested) (prepared : sampling.DirectionPreparation) :
    WidthRatio overlaps sampling prepared :=
  ⟨(min 1 (((overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound /
      sampling.lipschitz) / 4)) / 80,
    (defaultWidthRatio_bounds overlaps sampling prepared).1,
    (defaultWidthRatio_bounds overlaps sampling prepared).2⟩

/-- Exact quantitative bounds for the original stored corner bank at the supplied dyadic depth. -/
@[expose] public def DirectionBounds (sampling : ParameterSampling overlaps requested)
    (prepared : sampling.DirectionPreparation) (depth : Nat)
    {path : ParameterPath overlaps requested} (polygon : Polygon path) (directions : polygon.CornerDirections) : Prop :=
  let length := min 1 (((overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound /
    sampling.lipschitz) / 4);
  let step := (1 / 2 : Fraction.Rational) ^ depth;
  (∀ index, Gaussian.Norm.Basic.normSq (directions.get index).val ≤ 4) ∧
  ∀ index : Fin polygon.joinedReadings.length,
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index;
    let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1;
    let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1;
    (length * step / 4 ≤ Rational.Polygon.Collar.projection source target (directions.get index).val) ∧
      length * step / 4 ≤ Rational.Polygon.Collar.projection source target (directions.get next).val

/-- The original selected depth, refined path, joined polygon, balanced bank and exact-width collar.

All values retain their original owners. The final proof gives the same
width formula and quantitative incident projections for the stored bank;
the collar retains its own materialized coordinates, mesh and cycle caches.
The optional target and certified ratio retain the original defaults.
-/
@[expose] public def BalancedPreparation (overlaps : BranchOverlaps cycle start capSquare)
    (sampling : ParameterSampling overlaps requested) (prepared : sampling.DirectionPreparation)
    (selectTarget : DirectionPreparation.Target sampling prepared :=
      fun coefficient positive => ⟨DirectionPreparation.balancedTarget sampling prepared coefficient,
        (DirectionPreparation.defaultTarget sampling prepared coefficient positive).property⟩)
    (ratio : WidthRatio overlaps sampling prepared := defaultWidthRatio overlaps sampling prepared) : Type 2 :=
  (balanced : DirectionPreparation.BalancedPreparation overlaps sampling prepared selectTarget) ×
  (retained : {value : ParameterPath overlaps requested // value = balanced.2.2.val.refineSeams.path}) ×
  (polygon : Polygon retained.val) ×
  (directions : polygon.CornerDirections) ×
  {collar : Collar polygon directions //
    collar.width = ratio.val * (1 / 2 : Fraction.Rational) ^ balanced.2.2.val.depth ∧
      DirectionBounds sampling prepared balanced.2.2.val.depth polygon directions}

namespace BalancedPreparation

variable {sampling : ParameterSampling overlaps requested} {prepared : sampling.DirectionPreparation}
  {selectTarget : DirectionPreparation.Target sampling prepared} {ratio : WidthRatio overlaps sampling prepared}

/-- Read the retained balanced direction preparation. -/
@[expose] public def balanced (p : BalancedPreparation overlaps sampling prepared selectTarget ratio) :
    DirectionPreparation.BalancedPreparation overlaps sampling prepared selectTarget :=
  p.1

/-- Read the retained seam-refined parameter path with its original readback identity. -/
@[expose] public def retained (p : BalancedPreparation overlaps sampling prepared selectTarget ratio) :
    {value : ParameterPath overlaps requested // value = p.balanced.2.2.val.refineSeams.path} :=
  p.2.1

/-- Read the retained joined polygon on the seam-refined path. -/
@[expose] public def polygon (p : BalancedPreparation overlaps sampling prepared selectTarget ratio) :
    Polygon p.retained.val :=
  p.2.2.1

/-- Read the retained balanced corner directions of the polygon. -/
@[expose] public def directions (p : BalancedPreparation overlaps sampling prepared selectTarget ratio) :
    p.polygon.CornerDirections :=
  p.2.2.2.1

/-- Read the retained exact-width collar with its width and direction-bound guarantees. -/
@[expose] public def collar (p : BalancedPreparation overlaps sampling prepared selectTarget ratio) :
    {collar : Collar p.polygon p.directions //
      collar.width = ratio.val * (1 / 2 : Fraction.Rational) ^ p.balanced.2.2.val.depth ∧
        DirectionBounds sampling prepared p.balanced.2.2.val.depth p.polygon p.directions} :=
  p.2.2.2.2

end BalancedPreparation

/-- Prepare the original balanced bank using the retained finite payments and actual path.

The scalar transports compare only depth, multiplier and affine-step
readings. The returned value is the same original corner bank, with its
norm and projection estimates retained as an erasing proof subtype.
-/
private def prepare_directions (sampling : ParameterSampling overlaps requested)
    (prepared : sampling.DirectionPreparation) {selectTarget : DirectionPreparation.Target sampling prepared}
    (balanced : DirectionPreparation.BalancedPreparation overlaps sampling prepared selectTarget)
    (path : ParameterPath overlaps requested) (pathEq : path = balanced.2.2.val.refineSeams.path)
    (polygon : Polygon path) :
    {directions : polygon.CornerDirections //
      DirectionBounds sampling prepared balanced.2.2.val.depth polygon directions} := by
  let actual := balanced.2.2.val
  let coefficient := balanced.1.val
  let margin := (overlaps.cap.neighborhoods.separation higher).margin
  let alpha := margin * prepared.stepBound / sampling.lipschitz
  let length := min 1 (alpha / 4)
  let step := (1 / 2 : Fraction.Rational) ^ actual.depth
  have coefficientPositive : 0 < coefficient := balanced.1.property.1
  have bounded (index : Fin cycle.edges.length) : actual.coefficient index ≤ coefficient :=
    balanced.coefficient_le index
  have actualStep : actual.stepBound = prepared.stepBound :=
    (congrArg (fun value : sampling.DirectionPreparation => value.stepBound) balanced.2.2.property.1).trans
      (prepared.withDepthFloor_stepBound balanced.2.1.stage)
  have pathDepth : path.sampling.depth = actual.depth :=
    (congrArg (fun value : ParameterPath overlaps requested => value.sampling.depth) pathEq).trans
      (actual.refineSeams.path_depth.trans actual.refineSeams_depth)
  have pathMultiplier : path.sampling.lipschitz = sampling.lipschitz :=
    (congrArg (fun value : ParameterPath overlaps requested => value.sampling.lipschitz) pathEq).trans
      actual.refineSeams.path_lipschitz
  have alphaSame : margin * actual.stepBound / path.sampling.lipschitz = alpha := by
    rewrite [actualStep, pathMultiplier]
    rfl
  have stepPositive : 0 < step := Arithmetic.pow_pos_direct
    (by decide : (0 : Fraction.Rational) < 1 / 2) actual.depth
  have stepSquared : step ^ 2 = quarterRadius 1 path.sampling.depth :=
    (Dyadic.half_pow_sq actual.depth).trans
      (((Fraction.Field.one_mul _).symm.trans (quarterRadius_eq_mul_pow 1 actual.depth).symm).trans
        (congrArg (fun depth => quarterRadius 1 depth) pathDepth.symm))
  have linearPaid : 64 * coefficient * quarterRadius 1 path.sampling.depth ≤
      margin * actual.stepBound / path.sampling.lipschitz :=
    (congrArg (fun depth => 64 * coefficient * quarterRadius 1 depth) pathDepth).trans_le
      (balanced.2.2.property.2.1.trans_eq
        (congrArg (fun multiplier => margin * actual.stepBound / multiplier)
          (actual.sampling_lipschitz.trans pathMultiplier.symm)))
  have conePaid : 4 * (2 * (16 * coefficient + 1) * (36 * coefficient + 9) +
      (16 * coefficient + 1) ^ 2) * step ≤
      (min 1 ((margin * actual.stepBound / path.sampling.lipschitz) / 4)) ^ 2 :=
    balanced.2.2.property.2.2.trans_eq
      (congrArg (fun allowance => (min 1 (allowance / 4)) ^ 2) alphaSame.symm)
  let directions := balancedDirections actual path pathEq polygon coefficient coefficientPositive
    bounded step stepPositive stepSquared linearPaid conePaid
  have normBound (index : Fin polygon.joinedReadings.length) :
      Gaussian.Norm.Basic.normSq (directions.get index).val ≤ 4 :=
    balancedDirections_normSq_le actual path pathEq polygon coefficient coefficientPositive
      bounded step stepPositive stepSquared linearPaid conePaid index
  have projections (index : Fin polygon.joinedReadings.length) :
      let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index;
      let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1;
      let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1;
      (length * step / 4 ≤ Rational.Polygon.Collar.projection source target (directions.get index).val) ∧
        length * step / 4 ≤ Rational.Polygon.Collar.projection source target (directions.get next).val := by
    have bound := balancedDirections_projections actual path pathEq polygon coefficient coefficientPositive
      bounded step stepPositive stepSquared linearPaid conePaid index
    have first := Eq.mp (congrArg (fun allowance => allowance * step / 4 ≤
      Rational.Polygon.Collar.projection (polygon.joinedReadings[index.val]'index.isLt).2.1.1
        (polygon.joinedReadings[index.val]'index.isLt).2.2.1 (directions.get index).val)
      (congrArg (fun allowance => min 1 (allowance / 4)) alphaSame)) bound.1
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    have last := Eq.mp (congrArg (fun allowance => allowance * step / 4 ≤
      Rational.Polygon.Collar.projection (polygon.joinedReadings[index.val]'index.isLt).2.1.1
        (polygon.joinedReadings[index.val]'index.isLt).2.2.1 (directions.get next).val)
      (congrArg (fun allowance => min 1 (allowance / 4)) alphaSame)) bound.2
    have targetSame := congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos index)
    exact ⟨first.trans_eq (congrArg (fun target => Rational.Polygon.Collar.projection
      (polygon.joinedReadings[index.val]'index.isLt).2.1.1 target (directions.get index).val) targetSame),
      last.trans_eq (congrArg (fun target => Rational.Polygon.Collar.projection
        (polygon.joinedReadings[index.val]'index.isLt).2.1.1 target (directions.get next).val) targetSame)⟩
  exact ⟨directions, normBound, projections⟩

/-- The original bounded bank pays the proportional width without imposing a linear displacement surrogate. -/
private theorem width_paid (sampling : ParameterSampling overlaps requested)
    (prepared : sampling.DirectionPreparation) (depth : Nat)
    {path : ParameterPath overlaps requested} (polygon : Polygon path) (directions : polygon.CornerDirections)
    (bounds : DirectionBounds sampling prepared depth polygon directions)
    (selectedRatio : WidthRatio overlaps sampling prepared) :
    let step := (1 / 2 : Fraction.Rational) ^ depth;
    let width := selectedRatio.val * step;
    0 < width ∧ width ≤ 1 ∧ Paid polygon directions width := by
  let alpha := (overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound / sampling.lipschitz
  let length := min 1 (alpha / 4)
  let step := (1 / 2 : Fraction.Rational) ^ depth
  let ratio := selectedRatio.val
  let width := ratio * step
  have alphaPositive : 0 < alpha := Field.div_pos_direct
    (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos
      prepared.stepBound_positive) sampling.lipschitz_positive
  have lengthPositive : 0 < length := Basic.lt_min (by decide : (0 : Fraction.Rational) < 1)
    (Field.div_pos_direct alphaPositive (by decide : (0 : Fraction.Rational) < 4))
  have stepPositive : 0 < step := Arithmetic.pow_pos_direct
    (by decide : (0 : Fraction.Rational) < 1 / 2) depth
  have fortyPositive : (0 : Fraction.Rational) < 40 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 40) (by decide)
  have ratioPositive : 0 < ratio := selectedRatio.property.1
  have widthPositive : 0 < width := Arithmetic.mul_pos_direct ratioPositive stepPositive
  have stepUnit : step ≤ 1 :=
    (Arithmetic.pow_le_pow_direct (by decide : (0 : Fraction.Rational) ≤ 1 / 2)
      (by decide : (1 / 2 : Fraction.Rational) ≤ 1) depth).trans_eq (one_pow depth)
  have ratioUnit : ratio ≤ 1 := selectedRatio.property.2.trans
    ((Field.divide_mono (Basic.min_le_left (1 : Fraction.Rational) (alpha / 4)) fortyPositive).trans
      ((Field.div_le_iff_pos fortyPositive).mpr
        ((Fraction.Cast.Order.natCast_le_direct (m := 1) (n := 40) (by decide)).trans_eq
          (Fraction.Field.one_mul (40 : Fraction.Rational)).symm)))
  have widthUnit : width ≤ 1 :=
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct ratioUnit stepPositive.le).trans_eq
      (Fraction.Field.one_mul step)).trans stepUnit
  have ratioBound : ratio ≤ length / 40 := selectedRatio.property.2
  refine ⟨widthPositive, widthUnit, ?_⟩
  intro index
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  exact Rational.Polygon.Collar.scaled_width_paid
    (polygon.joinedReadings[index.val]'index.isLt).2.1.1
    (polygon.joinedReadings[next.val]'next.isLt).2.1.1
    (directions.get index).val (directions.get next).val lengthPositive.le stepPositive.le
    (bounds.2 index).1 (bounds.2 index).2 (bounds.1 index) (bounds.1 next) ratioBound

/-- Prepare the original joined polygon's balanced collar at its exact positive proportional width.

One common coefficient and one finite depth request precede the single
refined path. The retained balanced bank pays every original edge request,
so the original collar builder keeps the supplied width without shrinking it.
The optional callback controls the same single request, and the certified
ratio defaults to one eightieth of the original common length floor.
-/
public def prepareBalanced (overlaps : BranchOverlaps cycle start capSquare)
    (sampling : ParameterSampling overlaps requested) (prepared : sampling.DirectionPreparation)
    (selectTarget : DirectionPreparation.Target sampling prepared :=
      fun coefficient positive => ⟨DirectionPreparation.balancedTarget sampling prepared coefficient,
        (DirectionPreparation.defaultTarget sampling prepared coefficient positive).property⟩)
    (ratio : WidthRatio overlaps sampling prepared := defaultWidthRatio overlaps sampling prepared) :
    BalancedPreparation overlaps sampling prepared selectTarget ratio := by
  let balanced := DirectionPreparation.prepareBalanced overlaps sampling prepared selectTarget
  let retained := ofPreparation balanced.2.2.val
  let polygon := retained.2
  let directions := prepare_directions sampling prepared balanced retained.1.val retained.1.property polygon
  let step := (1 / 2 : Fraction.Rational) ^ balanced.2.2.val.depth
  let width := ratio.val * step
  have paid := width_paid sampling prepared balanced.2.2.val.depth polygon directions.val directions.property ratio
  let built := build polygon directions.val width paid.1
  have widthEq : built.val.width = width :=
    build_width_of_paid polygon directions.val width paid.1 paid.2.1 paid.2.2
  exact ⟨balanced, retained.1, polygon, directions.val, built.val, widthEq,
    directions.property.1, directions.property.2⟩

end ParameterPath.Polygon.Collar

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
