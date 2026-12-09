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

/-!
# Geometric completion of a separated balanced collar

The carrier retains the original separation, actual nonneighbor clearance,
and balanced collar at the common selected depth. The width laws connect
its stored offsets to the original separation tolerance.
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

set_option genInjectivity false in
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

set_option genInjectivity false in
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

end ParameterPath.Polygon.Collar

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
