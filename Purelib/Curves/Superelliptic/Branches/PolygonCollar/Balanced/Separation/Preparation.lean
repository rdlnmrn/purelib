module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.Completion
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Target.Energy
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation.Balanced
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field

/-!
# Preparation of a separated balanced collar

The original sampling seed, direction preparation, sheet summary and inner
cap determine the scalar floors for one finite depth request. The actual
retained path and collar supply clearance to the separation checker.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_eq_mul_pow quarterRadius_pos)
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

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

open ParameterSampling (DirectionPreparation)

/-- A local target refinement keeps the original geometric payment at every folded coefficient. -/
private abbrev TargetTightening (seed : Separation.SamplingPreparation overlaps requested)
    (initial : seed.sampling.DirectionPreparation) :=
  (original : DirectionPreparation.Target seed.sampling initial) →
    {target : DirectionPreparation.Target seed.sampling initial //
      ∀ coefficient positive, (target coefficient positive).val ≤ (original coefficient positive).val}

/-- Retain each depth-independent scalar once and certify the same original proportional ratio. -/
private def prepare_scales (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested)
    (initial : seed.sampling.DirectionPreparation)
    (sheet : Separation.SheetClearance cycle overlaps.coordinates) (inner : InnerCap overlaps)
    (tighten : TargetTightening seed initial) (payment : Fraction.Rational → Nat → Prop)
    (certifies : ∀ (original : DirectionPreparation.Target seed.sampling initial)
      (balanced : DirectionPreparation.BalancedPreparation overlaps seed.sampling initial (tighten original).val),
      payment balanced.1.val balanced.2.2.val.depth) :
    {scales : GeometricScales overlaps seed initial sheet inner //
      ∀ (balanced :
        DirectionPreparation.BalancedPreparation overlaps seed.sampling initial scales.tolerance.target),
        payment balanced.1.val balanced.2.2.val.depth} := by
  let length := lengthFloor overlaps seed.sampling initial
  let clearance := separationCoefficient overlaps seed initial sheet
  let ratio := widthRatio length clearance
  let tolerance := fixedTolerance overlaps inner
  have lengthPositive : 0 < length := lengthFloor_positive overlaps seed.sampling initial
  have clearancePositive : 0 < clearance := separationCoefficient_positive overlaps seed initial sheet
  have ratioBounds := widthRatio_bounds lengthPositive clearancePositive
  have localBound : ratio ≤ length / 40 := ratioBounds.2.1.trans
    (Field.div_le_div_of_nonneg_left_direct lengthPositive.le
      (Fraction.Cast.Order.natCast_pos_direct (n := 40) (by decide))
      (Fraction.Cast.Order.natCast_le_direct (m := 40) (n := 80) (by decide)))
  have widthBound : ratio ≤
      (min 1 (((overlaps.cap.neighborhoods.separation higher).margin * initial.stepBound /
        seed.sampling.lipschitz) / 4)) / 40 :=
    localBound.trans_eq (congrArg (fun value => value / 40) (lengthFloor_eq overlaps seed.sampling initial))
  let certified : WidthRatio overlaps seed.sampling initial := ⟨ratio, ratioBounds.1, widthBound⟩
  have tolerancePositive : 0 < tolerance := fixedTolerance_positive overlaps inner
  let original : DirectionPreparation.Target seed.sampling initial := fun coefficient positive =>
    ⟨(geometricTarget seed.sampling initial length clearance ratio tolerance
        lengthPositive clearancePositive ratioBounds.1 tolerancePositive coefficient positive).val,
      (geometricTarget seed.sampling initial length clearance ratio tolerance
        lengthPositive clearancePositive ratioBounds.1 tolerancePositive coefficient positive).property⟩
  let chosen := tighten original
  let scales : GeometricScales overlaps seed initial sheet inner :=
    ⟨⟨length, lengthPositive, rfl⟩, ⟨clearance, clearancePositive, rfl⟩,
      ⟨certified, rfl, ratioBounds.2.2.2⟩, ⟨tolerance, ⟨tolerancePositive, rfl⟩, chosen.val, chosen.property⟩⟩
  exact ⟨scales, certifies original⟩

/-- Refinement and the retained path preserve the initial scalar separation coefficient exactly. -/
private theorem retained_coefficient (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested)
    (initial : seed.sampling.DirectionPreparation)
    (sheet : Separation.SheetClearance cycle overlaps.coordinates) (inner : InnerCap overlaps)
    (scales : GeometricScales overlaps seed initial sheet inner)
    (localPrepared : GeometricPreparation overlaps seed initial sheet inner scales) :
    Separation.clearanceCoefficient overlaps
      (Separation.ofDirections overlaps seed localPrepared.1.2.2.val localPrepared.2.1) sheet =
      scales.clearance.val := by
  let actual := localPrepared.1.2.2.val
  let separated := Separation.ofDirections overlaps seed actual localPrepared.2.1
  have originalStep : actual.stepBound = initial.stepBound :=
    (congrArg (fun value : seed.sampling.DirectionPreparation => value.stepBound)
      localPrepared.1.2.2.property.1).trans (initial.withDepthFloor_stepBound localPrepared.1.2.1.stage)
  have pathMultiplier : separated.path.sampling.lipschitz = seed.sampling.lipschitz :=
    (congrArg (fun value : ParameterPath overlaps seed.budget => value.sampling.lipschitz)
      localPrepared.2.1.property).trans actual.refineSeams.path_lipschitz
  have originalCoefficient := Separation.clearanceCoefficient_eq overlaps separated sheet
  have savedStep : separated.directions.stepBound = initial.stepBound := originalStep
  rewrite [savedStep, pathMultiplier] at originalCoefficient
  exact originalCoefficient.trans ((separationCoefficient_eq overlaps seed initial sheet).symm.trans
    scales.clearance.property.2.symm)

/-- The original single request pays all geometric scalar bounds at the same retained path depth. -/
private theorem retained_payments (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested)
    (initial : seed.sampling.DirectionPreparation)
    (sheet : Separation.SheetClearance cycle overlaps.coordinates) (inner : InnerCap overlaps)
    (scales : GeometricScales overlaps seed initial sheet inner)
    (localPrepared : GeometricPreparation overlaps seed initial sheet inner scales) :
    let coefficient := localPrepared.1.1.val
    let squaredstep := quarterRadius 1 localPrepared.2.1.val.sampling.depth
    4 * scales.ratio.val.val ^ 2 * squaredstep < scales.tolerance.val ∧
      4 * (8 * coefficient + 2) * squaredstep ^ 2 < scales.clearance.val * squaredstep ∧
      64 * (2 * coefficient + 4) * (8 * coefficient + 2) * squaredstep <
        (scales.ratio.val.val * scales.length.val) ^ 2 := by
  let selected := localPrepared.1
  let actual := selected.2.2.val
  have pathDepth : localPrepared.2.1.val.sampling.depth = actual.depth :=
    (congrArg (fun value : ParameterPath overlaps seed.budget => value.sampling.depth)
      localPrepared.2.1.property).trans (actual.refineSeams.path_depth.trans actual.refineSeams_depth)
  have paid : quarterRadius 1 localPrepared.2.1.val.sampling.depth <
      (geometricTarget seed.sampling initial scales.length.val scales.clearance.val
        scales.ratio.val.val scales.tolerance.val
        scales.length.property.1 scales.clearance.property.1 scales.ratio.val.property.1 scales.tolerance.property.1
        selected.1.val selected.1.property.1).val :=
    ((congrArg (fun depth => quarterRadius 1 depth) pathDepth).trans_lt selected.target_paid).trans_le
      (scales.tolerance.target_le selected.1.val selected.1.property.1)
  exact geometricTarget_bounds seed.sampling initial scales.length.val scales.clearance.val scales.ratio.val.val
    scales.tolerance.val scales.length.property.1 scales.clearance.property.1 scales.ratio.val.property.1
    scales.tolerance.property.1 selected.1.val selected.1.property.1
    (quarterRadius_pos (by decide) _) paid

/-- Finish an actual retained balanced collar at supplied scalar values and paid original bounds.

All geometric owners are direct value arguments. One original clearance
and the same collar enter the existing query checker; the helper returns
the existing completion tuple without another path, bank or collar build.
-/
private def complete_retained (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested) (actual : seed.sampling.DirectionPreparation)
    (retained : {path : ParameterPath overlaps seed.budget // path = actual.refineSeams.path})
    (polygon : Polygon retained.val) (directions : polygon.CornerDirections) (collar : Collar polygon directions)
    (sheet : Separation.SheetClearance cycle overlaps.coordinates) (inner : InnerCap overlaps)
    (coefficient length clearanceCoefficient ratio tolerance : Fraction.Rational)
    (coefficientPositive : 0 < coefficient)
    (paid : Separation.DirectionPayments overlaps actual retained.val coefficient)
    (coefficientEq : Separation.clearanceCoefficient overlaps
      (Separation.ofDirections overlaps seed actual retained) sheet = clearanceCoefficient)
    (widthEq : collar.width = ratio * (1 / 2 : Fraction.Rational) ^ actual.depth)
    (directionBound : ∀ index, Gaussian.Norm.Basic.normSq (directions.get index).val ≤ 4)
    (ratioPaid : 16 * ratio ^ 2 < clearanceCoefficient)
    (toleranceEq : tolerance = fixedTolerance overlaps inner)
    (geometricPaid :
      let squaredstep := quarterRadius 1 retained.val.sampling.depth;
      4 * ratio ^ 2 * squaredstep < tolerance ∧
      4 * (8 * coefficient + 2) * squaredstep ^ 2 < clearanceCoefficient * squaredstep ∧
      64 * (2 * coefficient + 4) * (8 * coefficient + 2) * squaredstep < (ratio * length) ^ 2) :
    RetainedCompletion overlaps seed actual retained polygon directions collar inner
      coefficient length clearanceCoefficient ratio tolerance
      ((1 / 2 : Fraction.Rational) ^ actual.depth) (quarterRadius 1 retained.val.sampling.depth) := by
  let path := retained.val
  let squaredstep := quarterRadius 1 path.sampling.depth
  let halfstep := (1 / 2 : Fraction.Rational) ^ actual.depth
  let separated := Separation.ofDirections overlaps seed actual retained
  let clearance := Separation.globalClearance overlaps separated polygon sheet coefficient
    coefficientPositive paid.1 paid.2.1
  have clearanceEq : clearance.val = clearanceCoefficient * squaredstep :=
    (Separation.globalClearance_val overlaps separated polygon sheet coefficient
      coefficientPositive paid.1 paid.2.1).trans
      (congrArg (fun value => value * squaredstep) coefficientEq)
  have pathDepth : path.sampling.depth = actual.depth :=
    (congrArg (fun value : ParameterPath overlaps seed.budget => value.sampling.depth)
      retained.property).trans (actual.refineSeams.path_depth.trans actual.refineSeams_depth)
  have stepSquared : halfstep ^ 2 = squaredstep :=
    (Dyadic.half_pow_sq actual.depth).trans
      (((Fraction.Field.one_mul _).symm.trans (quarterRadius_eq_mul_pow 1 actual.depth).symm).trans
        (congrArg (fun depth => quarterRadius 1 depth) pathDepth.symm))
  have offsetPaid : 4 * ratio ^ 2 * squaredstep < fixedTolerance overlaps inner :=
    geometricPaid.1.trans_eq toleranceEq
  have nearClose := scaled_width_near overlaps path polygon directions collar inner clearance
    ratio halfstep squaredstep clearanceCoefficient widthEq stepSquared directionBound
    (quarterRadius_pos (by decide) _) offsetPaid ratioPaid clearanceEq
  let near : NearPreparation polygon directions inner collar.width :=
    ⟨clearance, ⟨collar, Basic.le_refl _, nearClose.1, nearClose.2⟩⟩
  let finished : SeparatedPreparation polygon directions inner collar.width :=
    buildSeparated overlaps separated polygon directions inner collar.width collar.positive near
  have same : finished.1.val = collar :=
    buildSeparated_collar overlaps separated polygon directions inner collar.width collar.positive near
  have finishedWidth : finished.1.val.width = ratio * halfstep :=
    (congrArg (fun value : Collar polygon directions => value.width) same).trans widthEq
  have interpolationPaid : 4 * (8 * coefficient + 2) * squaredstep ^ 2 < clearance.val :=
    geometricPaid.2.1.trans_eq clearanceEq.symm
  exact ⟨⟨separated, rfl⟩, ⟨clearance, clearanceEq⟩,
    ⟨finished, same, finishedWidth, geometricPaid.1, interpolationPaid, geometricPaid.2.2⟩⟩

/-- Specialize the actual-value finishing helper to the same retained local balanced preparation. -/
private def complete (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested)
    (initial : seed.sampling.DirectionPreparation)
    (sheet : Separation.SheetClearance cycle overlaps.coordinates) (inner : InnerCap overlaps)
    (scales : GeometricScales overlaps seed initial sheet inner)
    (localPrepared : GeometricPreparation overlaps seed initial sheet inner scales) :
    GeometricCompletion overlaps seed initial sheet inner scales localPrepared := by
  let selected := localPrepared.1
  let actual := selected.2.2.val
  let path := localPrepared.2.1.val
  have paid : Separation.DirectionPayments overlaps actual path selected.1.val :=
    Separation.selected_payments overlaps seed.sampling initial selected path localPrepared.2.1.property
  have coefficientEq := retained_coefficient overlaps seed initial sheet inner scales localPrepared
  have geometricPaid := retained_payments overlaps seed initial sheet inner scales localPrepared
  exact complete_retained overlaps seed actual localPrepared.2.1 localPrepared.2.2.1 localPrepared.2.2.2.1
    localPrepared.2.2.2.2.val sheet inner selected.1.val scales.length.val scales.clearance.val scales.ratio.val.val
    scales.tolerance.val selected.1.property.1 paid coefficientEq localPrepared.2.2.2.2.property.1
    localPrepared.2.2.2.2.property.2.1 scales.ratio.property.2 scales.tolerance.property.2 geometricPaid

/-- Assemble the same retained original owners through their exact preparation view. -/
private def assemble (cycle : lifted.Cycle base) (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested)
    (initial : seed.sampling.DirectionPreparation)
    (sheet : Separation.SheetClearance cycle overlaps.coordinates) (inner : InnerCap overlaps)
    (scales : GeometricScales overlaps seed initial sheet inner)
    (localPrepared : GeometricPreparation overlaps seed initial sheet inner scales)
    (completed : GeometricCompletion overlaps seed initial sheet inner scales localPrepared) :
    SeparatedBalancedPreparation cycle overlaps requested :=
  ⟨seed, initial, sheet, inner, scales, localPrepared, completed⟩

set_option cleanup.letToHave false in
/-- Prepare one original local geometry while retaining the supplied target's actual depth payment. -/
private def prepareWithTarget (boundary : exteriors.HoleBoundary neighbors hole)
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    (cycle : lifted.Cycle base) {start : Nat} (overlaps : BranchOverlaps cycle start capSquare)
    (requested : Fraction.Rational) (positive : 0 < requested)
    (payment : Fraction.Rational → Nat → Prop)
    (tighten : ∀ (seed : Separation.SamplingPreparation overlaps requested)
      (initial : seed.sampling.DirectionPreparation), TargetTightening seed initial)
    (certifies : ∀ (seed : Separation.SamplingPreparation overlaps requested)
      (initial : seed.sampling.DirectionPreparation) (original : DirectionPreparation.Target seed.sampling initial)
      (balanced : DirectionPreparation.BalancedPreparation overlaps seed.sampling initial
        (tighten seed initial original).val), payment balanced.1.val balanced.2.2.val.depth) :
    {retained : SeparatedBalancedPreparation cycle overlaps requested //
      let localPrepared := retained.localPrepared
      payment localPrepared.1.1.val localPrepared.2.1.val.sampling.depth} := by
  let seed := Separation.prepareSampling boundary overlaps requested positive
  let sampling := seed.sampling
  let initial := sampling.prepareDirections
  let sheet := Separation.prepareSheets cycle overlaps overlaps.coordinates
  let inner := overlaps.innerCap
  let retainedScales := prepare_scales overlaps seed initial sheet inner (tighten seed initial) payment
    (certifies seed initial)
  let scales := retainedScales.val
  let localPrepared : GeometricPreparation overlaps seed initial sheet inner scales :=
    prepareBalanced overlaps sampling initial scales.tolerance.target scales.ratio.val
  let completed := complete overlaps seed initial sheet inner scales localPrepared
  let retained := assemble cycle overlaps seed initial sheet inner scales localPrepared completed
  let actual := localPrepared.1.2.2.val
  have same : localPrepared.2.1.val.sampling.depth = actual.depth :=
    (congrArg (fun value : ParameterPath overlaps seed.budget => value.sampling.depth)
      localPrepared.2.1.property).trans (actual.refineSeams.path_depth.trans actual.refineSeams_depth)
  exact ⟨retained, Eq.mpr (congrArg (payment localPrepared.1.1.val) same)
    (retainedScales.property localPrepared.1)⟩

/-- Prepare the original positive separated balanced collar from its boundary and requested accuracy.

All depth-independent data are retained before the single coefficient
fold and finite request. The original local builder materializes one path,
polygon, balanced bank and exact-width collar. Its existing quantitative
clearance and supplied near preparation feed the original checker directly;
no geometric, winding, numerical or orientation certificate is supplied.
-/
public def prepareSeparated (boundary : exteriors.HoleBoundary neighbors hole)
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    (cycle : lifted.Cycle base) {start : Nat} (overlaps : BranchOverlaps cycle start capSquare)
    (requested : Fraction.Rational) (positive : 0 < requested) :
    SeparatedBalancedPreparation cycle overlaps requested :=
  (prepareWithTarget boundary cycle overlaps requested positive (fun _ _ => True)
    (fun _ _ original => ⟨original, fun _ _ => Basic.le_refl _⟩)
    (fun _ _ _ _ => True.intro)).val

/-- Prepare the original separated collar while paying its supplied signed energy reserve.

The exact geometric and energy requests select one depth before the
original path, direction and collar producers run. The resulting
certificate pays the original folded coefficient at that same depth.
-/
public def prepareSeparatedForEnergy (boundary : exteriors.HoleBoundary neighbors hole)
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    (cycle : lifted.Cycle base) {start : Nat} (overlaps : BranchOverlaps cycle start capSquare)
    (requested : Fraction.Rational) (positive : 0 < requested)
    (slope reserve : Fraction.Rational) (slopeNonnegative : 0 ≤ slope) (reservePositive : 0 < reserve) :
    {retained : SeparatedBalancedPreparation cycle overlaps requested //
      let localPrepared := retained.localPrepared
      slope * (1 / 2 : Fraction.Rational) ^ localPrepared.2.1.val.sampling.depth *
        annularEnergyScale localPrepared.1.1.val cycle.edges.length < reserve} :=
  prepareWithTarget boundary cycle overlaps requested positive
    (fun coefficient depth => slope * (1 / 2 : Fraction.Rational) ^ depth *
      annularEnergyScale coefficient cycle.edges.length < reserve)
    (fun _ _ original => ⟨annularEnergyTarget original slope reserve slopeNonnegative reservePositive,
      annularEnergyTarget_le original slope reserve slopeNonnegative reservePositive⟩)
    (fun _ _ original balanced => annularEnergyTarget_paid original slope reserve slopeNonnegative reservePositive
      balanced)

end ParameterPath.Polygon.Collar

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
