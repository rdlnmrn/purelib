module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Queries
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Target
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Polygon.Collar.Width
import Purelib.Tactic.Ring
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Target.Energy
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation.Balanced
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Cast.Order

/-!
# Readbacks of a separated balanced collar

The preparation exposes its original sampling stage, local balanced
realization, clearance and separated collar, with exact width and
interpolation guarantees at the selected depth.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar

section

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
  {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

/-- A paid squared width controls every original stored offset through its exact coordinate readback. -/
private theorem inner_close_of_scalar_payment (path : ParameterPath overlaps requested)
    (polygon : Polygon path) (directions : polygon.CornerDirections) (collar : Collar polygon directions)
    (ratio halfstep squaredstep tolerance : Fraction.Rational)
    (widthEq : collar.width = ratio * halfstep) (stepSquared : halfstep ^ 2 = squaredstep)
    (directionBound : ∀ index, Gaussian.Norm.Basic.normSq (directions.get index).val ≤ 4)
    (paid : 4 * ratio ^ 2 * squaredstep < tolerance) : InnerClose polygon collar tolerance := by
  have widthProduct : collar.width ^ 2 * 4 = 4 * ratio ^ 2 * squaredstep :=
    (congrArg (fun value => value ^ 2 * 4) widthEq).trans
      ((show (ratio * halfstep) ^ 2 * 4 = 4 * ratio ^ 2 * halfstep ^ 2 by ring1).trans
        (congrArg (fun value => 4 * ratio ^ 2 * value) stepSquared))
  intro index
  exact (congrArg (fun value => Gaussian.Norm.Basic.normSq
      (value - (polygon.joinedReadings[index.val]'index.isLt).2.1.1)) (collar.inner_eq index)).trans_lt
    (Rational.Polygon.Collar.point_close_of_normSq_le
      (polygon.joinedReadings[index.val]'index.isLt).2.1.1 (directions.get index).val
      (directionBound index) (widthProduct.trans_lt paid))

/-- The fixed and actual clearance minima pay the same collar's original finishing tolerance.

Each component is compared with its own retained chart, inner-cap,
nonneighbor or winding budget. The winding division keeps the original
one-quarter then one-half factors through an explicit scalar equality.
-/
private theorem fixed_tolerance_min_le_separated_tolerance (overlaps : BranchOverlaps cycle start capSquare)
    (path : ParameterPath overlaps requested) (polygon : Polygon path) (inner : InnerCap overlaps)
    (clearance : polygon.NonneighborClearance) :
    min (fixedTolerance overlaps inner) (clearance.val / 4) ≤
      separatedTolerance overlaps inner clearance := by
  let common := min (fixedTolerance overlaps inner) (clearance.val / 4)
  have fixedBound : common ≤ fixedTolerance overlaps inner := Basic.min_le_left _ _
  have innerBound := fixedBound.trans (fixedTolerance_le_inner overlaps inner)
  have chartBound := fixedBound.trans (fixedTolerance_le_chart overlaps inner)
  have edgeBound : common ≤ clearance.val / 4 := Basic.min_le_right _ _
  have windingSame : overlaps.parameters.lower / 8 = (overlaps.parameters.lower / 4) / 2 := by
    calc
      overlaps.parameters.lower / 8 = overlaps.parameters.lower * (8 : Fraction.Rational)⁻¹ :=
        Fraction.Field.div_eq_mul_inv_direct _ _
      _ = overlaps.parameters.lower * ((4 : Fraction.Rational) * 2)⁻¹ :=
        congrArg (fun value : Fraction.Rational => overlaps.parameters.lower * value⁻¹) (by decide)
      _ = overlaps.parameters.lower * ((4 : Fraction.Rational)⁻¹ * (2 : Fraction.Rational)⁻¹) :=
        congrArg (fun value => overlaps.parameters.lower * value) (Fraction.Field.inv_mul_direct _ _)
      _ = (overlaps.parameters.lower * (4 : Fraction.Rational)⁻¹) * (2 : Fraction.Rational)⁻¹ := by ring1
      _ = (overlaps.parameters.lower / 4) / 2 :=
        ((congrArg (fun value => value * (2 : Fraction.Rational)⁻¹)
          (Fraction.Field.div_eq_mul_inv_direct overlaps.parameters.lower 4)).trans
          (Fraction.Field.div_eq_mul_inv_direct (overlaps.parameters.lower / 4) 2)).symm
  have windingBound := (fixedBound.trans (fixedTolerance_le_winding overlaps inner)).trans_eq windingSame
  exact (Basic.le_min (Basic.le_min innerBound (Basic.le_min edgeBound chartBound)) windingBound).trans_eq
    (separatedTolerance_eq overlaps inner clearance).symm

/-- Two paid squared displacements control the actual collar at its original finishing tolerance.

The same original coordinate readback supplies strict offset comparisons
at the fixed tolerance and one quarter of the supplied boundary clearance.
Their minimum pays the original finishing tolerance, so the original
face-to-edge interpolation gives near-boundary control on that same mesh.
-/
public theorem scaled_width_near (overlaps : BranchOverlaps cycle start capSquare)
    (path : ParameterPath overlaps requested) (polygon : Polygon path) (directions : polygon.CornerDirections)
    (collar : Collar polygon directions) (inner : InnerCap overlaps) (clearance : polygon.NonneighborClearance)
    (ratio halfstep squaredstep coefficient : Fraction.Rational)
    (widthEq : collar.width = ratio * halfstep) (stepSquared : halfstep ^ 2 = squaredstep)
    (directionBound : ∀ index, Gaussian.Norm.Basic.normSq (directions.get index).val ≤ 4)
    (squaredstepPositive : 0 < squaredstep)
    (offsetPaid : 4 * ratio ^ 2 * squaredstep < fixedTolerance overlaps inner)
    (clearancePaid : 16 * ratio ^ 2 < coefficient) (clearanceEq : clearance.val = coefficient * squaredstep) :
    NearBoundary polygon collar (separatedTolerance overlaps inner clearance) ∧
      InnerClose polygon collar (separatedTolerance overlaps inner clearance) := by
  have fixedClose := inner_close_of_scalar_payment path polygon directions collar ratio halfstep squaredstep
    (fixedTolerance overlaps inner) widthEq stepSquared directionBound offsetPaid
  have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct clearancePaid squaredstepPositive
  have quarterPaid : 4 * ratio ^ 2 * squaredstep < clearance.val / 4 := by
    have productPaid : 4 * ratio ^ 2 * squaredstep < (coefficient * squaredstep) / 4 :=
      (Field.lt_div_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
        ((show (4 * ratio ^ 2 * squaredstep) * 4 = (16 * ratio ^ 2) * squaredstep by ring1).trans_lt scaled)
    exact productPaid.trans_eq (congrArg (fun value => value / 4) clearanceEq.symm)
  have clearanceClose := inner_close_of_scalar_payment path polygon directions collar ratio halfstep squaredstep
    (clearance.val / 4) widthEq stepSquared directionBound quarterPaid
  have commonClose : InnerClose polygon collar (min (fixedTolerance overlaps inner) (clearance.val / 4)) :=
    fun index => Basic.lt_min (fixedClose index) (clearanceClose index)
  have close := inner_close_mono polygon collar commonClose
    (fixed_tolerance_min_le_separated_tolerance overlaps path polygon inner clearance)
  exact ⟨near_boundary_of_inner_close polygon collar (separatedTolerance_positive overlaps inner clearance) close,
    close⟩

open ParameterSampling (DirectionPreparation)

/-- The same geometric tolerance and the actual tightened direction target.

The original fixed tolerance and positive length, clearance and width
ratio still determine the geometric ceiling. The target is the single
retained callback used by the derivative and path preparation.
-/
public structure GeometricTolerance (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested)
    (initial : seed.sampling.DirectionPreparation) (inner : InnerCap overlaps)
    (length clearance ratio : Fraction.Rational)
    (lengthPositive : 0 < length) (clearancePositive : 0 < clearance) (ratioPositive : 0 < ratio) where
  /-- The same original geometric tolerance. -/
  val : Fraction.Rational
  /-- The tolerance is positive and reads the original fixed tolerance exactly. -/
  property : 0 < val ∧ val = fixedTolerance overlaps inner
  /-- The actual direction target supplied to the original local path builder. -/
  target : DirectionPreparation.Target seed.sampling initial
  /-- The selected target pays the original geometric ceiling at the same folded coefficient. -/
  target_le : ∀ coefficient positive,
    (target coefficient positive).val ≤
      (geometricTarget seed.sampling initial length clearance ratio val lengthPositive clearancePositive ratioPositive
        property.1 coefficient positive).val

/-- Positive scalar floors and the original certified ratio retained before selecting a path depth.

The four values retain their exact original readbacks. The ratio is the
original width-ratio subtype, bounded additionally by the supplied global
clearance coefficient; no direction bank or polygon appears in this cache.
-/
@[expose] public def GeometricScales (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested)
    (initial : seed.sampling.DirectionPreparation)
    (sheet : Separation.SheetClearance cycle overlaps.coordinates) (inner : InnerCap overlaps) : Type :=
  (length : {value : Fraction.Rational // 0 < value ∧ value = lengthFloor overlaps seed.sampling initial}) ×
  (clearance :
    {value : Fraction.Rational // 0 < value ∧ value = separationCoefficient overlaps seed initial sheet}) ×
  ((ratio : {value : WidthRatio overlaps seed.sampling initial //
      value.val = widthRatio length.val clearance.val ∧ 16 * value.val ^ 2 < clearance.val}) ×
    GeometricTolerance overlaps seed initial inner length.val clearance.val ratio.val.val
      length.property.1 clearance.property.1 ratio.val.property.1)

namespace GeometricScales

variable {seed : Separation.SamplingPreparation overlaps requested}
  {initial : seed.sampling.DirectionPreparation}
  {sheet : Separation.SheetClearance cycle overlaps.coordinates} {inner : InnerCap overlaps}

/-- Read the retained positive length floor with its readback identity. -/
@[expose] public def length (scales : GeometricScales overlaps seed initial sheet inner) :
    {value : Fraction.Rational // 0 < value ∧ value = lengthFloor overlaps seed.sampling initial} :=
  scales.1

/-- Read the retained positive separation coefficient with its readback identity. -/
@[expose] public def clearance (scales : GeometricScales overlaps seed initial sheet inner) :
    {value : Fraction.Rational // 0 < value ∧ value = separationCoefficient overlaps seed initial sheet} :=
  scales.2.1

/-- Read the retained certified proportional width ratio bounded by the clearance coefficient. -/
@[expose] public def ratio (scales : GeometricScales overlaps seed initial sheet inner) :
    {value : WidthRatio overlaps seed.sampling initial //
      value.val = widthRatio scales.length.val scales.clearance.val ∧
        16 * value.val ^ 2 < scales.clearance.val} :=
  scales.2.2.1

/-- Read the retained geometric tolerance and tightened direction target. -/
@[expose] public def tolerance (scales : GeometricScales overlaps seed initial sheet inner) :
    GeometricTolerance overlaps seed initial inner scales.length.val scales.clearance.val scales.ratio.val.val
      scales.length.property.1 scales.clearance.property.1 scales.ratio.val.property.1 :=
  scales.2.2.2

end GeometricScales

/-- The original local balanced preparation specialized to the same retained geometric scalar values.

Its type index reads the actual cached callback and its existing width
ratio. The original geometric target is still paid by that callback.
-/
@[expose] public def GeometricPreparation (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested)
    (initial : seed.sampling.DirectionPreparation)
    (sheet : Separation.SheetClearance cycle overlaps.coordinates) (inner : InnerCap overlaps)
    (scales : GeometricScales overlaps seed initial sheet inner) : Type 2 :=
  BalancedPreparation overlaps seed.sampling initial
    scales.tolerance.target scales.ratio.val

/-- The original separation with its exact supplied directions and retained seam-refined path.

The same original owners are actual arguments. Its equality preserves the
original constructor and retained path without expanding a local balanced
preparation's dependent projections into the separation certificate.
-/
@[expose] public def RetainedSeparation (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested) (actual : seed.sampling.DirectionPreparation)
    (retained : {path : ParameterPath overlaps seed.budget // path = actual.refineSeams.path}) : Type 2 :=
  {separated : Separation overlaps requested // separated = Separation.ofDirections overlaps seed actual retained}

/-- Exact original collar identity, proportional width and geometric payments for a finished separation.

The polygon, bank, collar, inner cap and supplied clearance retain their
original owners. Every numerical factor is an actual scalar argument;
this predicate introduces no reconstructed owner or geometric certificate.
-/
@[expose] public def CompletionResult {path : ParameterPath overlaps requested}
    (polygon : Polygon path) (directions : polygon.CornerDirections) (collar : Collar polygon directions)
    (inner : InnerCap overlaps) (coefficient length ratio tolerance halfstep squaredstep : Fraction.Rational)
    (clearance : polygon.NonneighborClearance)
    (finished : SeparatedPreparation polygon directions inner collar.width) : Prop :=
  finished.1.val = collar ∧
  finished.1.val.width = ratio * halfstep ∧
  4 * ratio ^ 2 * squaredstep < tolerance ∧
  4 * (8 * coefficient + 2) * squaredstep ^ 2 < clearance.val ∧
  64 * (2 * coefficient + 4) * (8 * coefficient + 2) * squaredstep < (ratio * length) ^ 2

/-- The same original retained separation, proportional clearance and finished collar at supplied scalar values.

The tuple is the original saved separation subtype, original nonneighbor
clearance subtype and original finished result subtype. Keeping their
actual owners and scalar arguments separate avoids unfolding dependent
balanced-preparation projections while elaborating the certificate fields.
-/
@[expose] public def RetainedCompletion (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested) (actual : seed.sampling.DirectionPreparation)
    (retained : {path : ParameterPath overlaps seed.budget // path = actual.refineSeams.path})
    (polygon : Polygon retained.val) (directions : polygon.CornerDirections) (collar : Collar polygon directions)
    (inner : InnerCap overlaps)
    (coefficient length clearanceCoefficient ratio tolerance halfstep squaredstep : Fraction.Rational) : Type 2 :=
  RetainedSeparation overlaps seed actual retained ×
  (clearance : {value : polygon.NonneighborClearance // value.val = clearanceCoefficient * squaredstep}) ×
  {finished : SeparatedPreparation polygon directions inner collar.width //
    CompletionResult polygon directions collar inner coefficient length ratio tolerance halfstep squaredstep
      clearance.val finished}

/-- Exact completion of an original balanced preparation at an arbitrary retained target and ratio.

The target, certified ratio and complete local preparation are actual
original values. Keeping the target generic while reading the local
fields prevents a specialized callback from being expanded through each
dependent projection; the tuple and scalar guarantees remain unchanged.
-/
@[expose] public def BalancedCompletion (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested) (initial : seed.sampling.DirectionPreparation)
    (selectTarget : DirectionPreparation.Target seed.sampling initial)
    (ratio : WidthRatio overlaps seed.sampling initial)
    (localPrepared : BalancedPreparation overlaps seed.sampling initial selectTarget ratio)
    (inner : InnerCap overlaps) (length clearanceCoefficient tolerance : Fraction.Rational) : Type 2 :=
  RetainedCompletion overlaps seed localPrepared.balanced.2.2.val localPrepared.retained
    localPrepared.polygon localPrepared.directions localPrepared.collar.val inner
    localPrepared.balanced.1.val length clearanceCoefficient ratio.val tolerance
    ((1 / 2 : Fraction.Rational) ^ localPrepared.balanced.2.2.val.depth)
    (quarterRadius 1 localPrepared.retained.val.sampling.depth)

/-- The original quantitative clearance and separated-collar result on the same balanced realization.

The saved separation uses the actual retained local path. The original
nonneighbor floor is exactly its coefficient times the squared dyadic
step. Final certification retains that same collar, its exact proportional
width and the interpolation and signed-side payments at the common depth.
-/
@[expose] public def GeometricCompletion (overlaps : BranchOverlaps cycle start capSquare)
    (seed : Separation.SamplingPreparation overlaps requested)
    (initial : seed.sampling.DirectionPreparation)
    (sheet : Separation.SheetClearance cycle overlaps.coordinates) (inner : InnerCap overlaps)
    (scales : GeometricScales overlaps seed initial sheet inner)
    (localPrepared : GeometricPreparation overlaps seed initial sheet inner scales) : Type 2 :=
  BalancedCompletion overlaps seed initial
    scales.tolerance.target scales.ratio.val localPrepared inner
    scales.length.val scales.clearance.val scales.tolerance.val

section
attribute [local irreducible] GeometricPreparation GeometricCompletion

/-- The original pre-path caches, single local preparation and same realized separated collar.

Every data component has its original owner. The record retains the
sampling seed, initial directions, source-box clearance, inner cap and
four scalar values before one common coefficient and depth request. The
final result is the existing separated-collar certificate and query family.
-/
public structure SeparatedBalancedPreparation (cycle : lifted.Cycle base)
    (overlaps : BranchOverlaps cycle start capSquare) (requested : Fraction.Rational) where
  /-- The retained affine sampling preparation seed. -/
  seed : Separation.SamplingPreparation overlaps requested
  /-- The retained initial direction preparation before balanced depth refinement. -/
  initial : seed.sampling.DirectionPreparation
  /-- The retained source-box sheet clearance summary. -/
  sheet : Separation.SheetClearance cycle overlaps.coordinates
  /-- The retained strictly interior branch cap. -/
  inner : InnerCap overlaps
  /-- The retained positive geometric scalar floors, width ratio and tolerance. -/
  scales : GeometricScales overlaps seed initial sheet inner
  /-- The retained local balanced preparation at the saved geometric scales. -/
  localPrepared : GeometricPreparation overlaps seed initial sheet inner scales
  /-- The retained quantitative clearance and separated-collar completion certificate. -/
  completed : GeometricCompletion overlaps seed initial sheet inner scales localPrepared

end

namespace GeometricCompletion

variable {seed : Separation.SamplingPreparation overlaps requested}
  {initial : seed.sampling.DirectionPreparation}
  {sheet : Separation.SheetClearance cycle overlaps.coordinates} {inner : InnerCap overlaps}
  {scales : GeometricScales overlaps seed initial sheet inner}

/-- The exact original nonneighbor-clearance type of the supplied local balanced polygon. -/
@[expose] public def Clearance (localPrepared : GeometricPreparation overlaps seed initial sheet inner scales) : Type :=
  localPrepared.polygon.NonneighborClearance

/-- Read the saved original boundary clearance through its generic completion. -/
@[expose] public def clearance {localPrepared : GeometricPreparation overlaps seed initial sheet inner scales}
    (completed : GeometricCompletion overlaps seed initial sheet inner scales localPrepared) :
    Clearance localPrepared := completed.2.1.val

/-- The exact original separated-collar result type of the supplied local balanced realization. -/
@[expose] public def Result (localPrepared : GeometricPreparation overlaps seed initial sheet inner scales) : Type 1 :=
  SeparatedPreparation localPrepared.polygon localPrepared.directions inner localPrepared.collar.val.width

/-- Read the saved original separated-collar certificate through its generic completion. -/
@[expose] public def result {localPrepared : GeometricPreparation overlaps seed initial sheet inner scales}
    (completed : GeometricCompletion overlaps seed initial sheet inner scales localPrepared) :
    Result localPrepared := completed.2.2.val

end GeometricCompletion

end

section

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
  {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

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

end

section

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
  {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

namespace SeparatedBalancedPreparation

variable {cycle : lifted.Cycle base} {overlaps : BranchOverlaps cycle start capSquare}

/-- Read the original retained affine sampling stage. -/
@[expose] public def samplingPreparation (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    Separation.SamplingPreparation overlaps requested := prepared.seed

/-- Read the exact local balanced preparation with its original single coefficient, request, path and collar. -/
@[expose] public def localPreparation (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    GeometricPreparation overlaps prepared.seed prepared.initial prepared.sheet prepared.inner prepared.scales :=
  prepared.localPrepared

/-- Read the retained seam-refined parameter path from the local balanced preparation. -/
@[expose] public def retainedPath (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    ParameterPath overlaps prepared.seed.budget :=
  prepared.localPreparation.retained.val

/-- Read the retained joined polygon directly from the separated balanced preparation. -/
@[expose] public def polygon (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    Polygon prepared.retainedPath :=
  prepared.localPreparation.polygon

/-- Read the retained balanced corner directions directly from the separated balanced preparation. -/
@[expose] public def directions (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    prepared.polygon.CornerDirections :=
  prepared.localPreparation.directions

/-- Read the retained exact-width collar directly from the separated balanced preparation. -/
@[expose] public def collar (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    Collar prepared.polygon prepared.directions :=
  prepared.localPreparation.collar.val

/-- Read the same saved separation enclosing the original retained path. -/
@[expose] public def separation (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    Separation overlaps requested := prepared.completed.1.val

/-- The saved separation encloses the local preparation's exact selected directions and actual retained path. -/
public theorem separation_eq (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    prepared.separation = Separation.ofDirections overlaps prepared.samplingPreparation
      prepared.localPreparation.balanced.2.2.val prepared.localPreparation.retained :=
  prepared.completed.1.property

/-- Read the original uniform nonneighbor clearance of the same local polygon. -/
@[expose] public def clearance (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    GeometricCompletion.Clearance prepared.localPreparation :=
  GeometricCompletion.clearance prepared.completed

/-- Read the same separated collar, inner clearance and original query family. -/
@[expose] public def result (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    GeometricCompletion.Result prepared.localPreparation :=
  GeometricCompletion.result prepared.completed

/-- The final separation and query certificates retain the exact original balanced collar. -/
public theorem result_collar (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    prepared.result.1.val = prepared.collar :=
  prepared.completed.2.2.property.1

/-- The actual final width is the saved proportional ratio times the same selected dyadic half-step. -/
public theorem width_eq (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    prepared.result.1.val.width = prepared.scales.ratio.val.val *
      (1 / 2 : Fraction.Rational) ^ prepared.localPreparation.balanced.2.2.val.depth :=
  prepared.completed.2.2.property.2.1

/-- The retained interpolation error is strictly smaller than the same original nonneighbor floor. -/
public theorem interpolation_paid (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    4 * (8 * prepared.localPreparation.balanced.1.val + 2) *
      quarterRadius 1 prepared.retainedPath.sampling.depth ^ 2 < prepared.clearance.val :=
  prepared.completed.2.2.property.2.2.2.1

end SeparatedBalancedPreparation

end

end ParameterPath.Polygon.Collar

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
