module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation.Clearance
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions.Balanced
import Purelib.Curves.Superelliptic.Branches.Polygon

/-!
# Automatic balanced separation of the original parameter polygon

The affine and sheet banks are retained before point production. One
balanced direction request selects the common depth, and one original
path and polygon consume those same caches. The original nonneighbor
clearance uses the resulting quantitative payments directly.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_pos quarterRadius_nonneg quarterRadius_le_scale)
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

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

public section

namespace ParameterPath.Separation

open ParameterSampling (DirectionPreparation)

/-- The actual retained directions pay their common coefficient and both finite depth allowances.

The linear allowance controls local affine separation. The half-step
allowance controls the original balanced corner directions. Both concern
the same path depth, multiplier and saved affine-step floor.
-/
@[expose] def DirectionPayments (overlaps : BranchOverlaps cycle start capSquare)
    {sampling : ParameterSampling overlaps requested} (directions : sampling.DirectionPreparation)
    (path : ParameterPath overlaps requested) (coefficient : Fraction.Rational) : Prop :=
  (∀ index, directions.coefficient index ≤ coefficient) ∧
  (64 * coefficient * quarterRadius 1 path.sampling.depth ≤
    (overlaps.cap.neighborhoods.separation higher).margin * directions.stepBound /
      path.sampling.lipschitz) ∧
  4 * (2 * (16 * coefficient + 1) * (36 * coefficient + 9) + (16 * coefficient + 1) ^ 2) *
      (1 / 2 : Fraction.Rational) ^ path.sampling.depth ≤
    (min 1 (((overlaps.cap.neighborhoods.separation higher).margin * directions.stepBound /
      path.sampling.lipschitz) / 4)) ^ 2

/-- Scalar readbacks transport the original balanced payments to the single retained separation path. -/
theorem selected_payments (overlaps : BranchOverlaps cycle start capSquare)
    (sampling : ParameterSampling overlaps requested) (initial : sampling.DirectionPreparation)
    {selectTarget : DirectionPreparation.Target sampling initial}
    (selected : DirectionPreparation.BalancedPreparation overlaps sampling initial selectTarget)
    (path : ParameterPath overlaps requested) (pathEq : path = selected.2.2.val.refineSeams.path) :
    DirectionPayments overlaps selected.2.2.val path selected.1.val := by
  let actual := selected.2.2.val
  let margin := (overlaps.cap.neighborhoods.separation higher).margin
  have pathDepth : path.sampling.depth = actual.depth :=
    (congrArg (fun value : ParameterPath overlaps requested => value.sampling.depth) pathEq).trans
      (actual.refineSeams.path_depth.trans actual.refineSeams_depth)
  have pathMultiplier : path.sampling.lipschitz = sampling.lipschitz :=
    (congrArg (fun value : ParameterPath overlaps requested => value.sampling.lipschitz) pathEq).trans
      actual.refineSeams.path_lipschitz
  have originalStep : actual.stepBound = initial.stepBound :=
    (congrArg (fun value : sampling.DirectionPreparation => value.stepBound)
      selected.2.2.property.1).trans (initial.withDepthFloor_stepBound selected.2.1.stage)
  have alphaSame : margin * actual.stepBound / path.sampling.lipschitz =
      margin * initial.stepBound / sampling.lipschitz := by
    rewrite [originalStep, pathMultiplier]
    rfl
  have linearPaid : 64 * selected.1.val * quarterRadius 1 path.sampling.depth ≤
      margin * actual.stepBound / path.sampling.lipschitz :=
    (congrArg (fun depth => 64 * selected.1.val * quarterRadius 1 depth) pathDepth).trans_le
      (selected.2.2.property.2.1.trans_eq
        (congrArg (fun multiplier => margin * actual.stepBound / multiplier)
          (actual.sampling_lipschitz.trans pathMultiplier.symm)))
  have conePaid :
      4 * (2 * (16 * selected.1.val + 1) * (36 * selected.1.val + 9) + (16 * selected.1.val + 1) ^ 2) *
          (1 / 2 : Fraction.Rational) ^ path.sampling.depth ≤
        (min 1 ((margin * actual.stepBound / path.sampling.lipschitz) / 4)) ^ 2 :=
    (congrArg (fun depth =>
      4 * (2 * (16 * selected.1.val + 1) * (36 * selected.1.val + 9) + (16 * selected.1.val + 1) ^ 2) *
        (1 / 2 : Fraction.Rational) ^ depth) pathDepth).trans_le
      (selected.2.2.property.2.2.trans_eq
        (congrArg (fun allowance => (min 1 (allowance / 4)) ^ 2) alphaSame.symm))
  exact ⟨selected.coefficient_le, linearPaid, conePaid⟩

/-- The original separation value built from the supplied selected direction cache, with its scalar payments. -/
@[expose] def SelectedSeparation (overlaps : BranchOverlaps cycle start capSquare)
    (seed : SamplingPreparation overlaps requested) (directions : seed.sampling.DirectionPreparation)
    (coefficient : Fraction.Rational) : Type 2 :=
  {value : Separation overlaps requested // value = ofDirections overlaps seed directions ∧
    DirectionPayments overlaps value.directions value.path coefficient}

/-- The original joined polygon and fixed sheet summary with their exact quantitative nonneighbor clearance. -/
@[expose] def Realization (cycle : lifted.Cycle base) (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested) : Type 1 :=
  (polygon : Polygon separated.path) ×
  (sheet : SheetClearance cycle overlaps.coordinates) ×
  {clearance : polygon.NonneighborClearance //
    clearance.val = clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth}

namespace Realization

/-- The exact original nonneighbor-clearance type of this realization's retained polygon. -/
@[expose] def Clearance {cycle : lifted.Cycle base} {overlaps : BranchOverlaps cycle start capSquare}
    {separated : Separation overlaps requested} (realized : Realization cycle overlaps separated) : Type :=
  realized.1.NonneighborClearance

/-- Read the same original nonneighbor clearance directly from its retained realization. -/
@[expose] def clearance {cycle : lifted.Cycle base} {overlaps : BranchOverlaps cycle start capSquare}
    {separated : Separation overlaps requested} (realized : Realization cycle overlaps separated) :
    Clearance realized := realized.2.2.val

end Realization

set_option genInjectivity false in
/-- The actual sampling stage, balanced request, original separation path, polygon and uniform clearance.

The nominal record retains the original caches and their exact ownership.
Its final value is the original nonneighbor-clearance subtype at the
computed coefficient times the same path's squared dyadic step.
-/
structure BalancedPreparation (cycle : lifted.Cycle base) (overlaps : BranchOverlaps cycle start capSquare)
    (requested : Fraction.Rational) : Type 2 where
  /-- The retained affine sampling preparation stored before point production. -/
  seed : SamplingPreparation overlaps requested
  /-- The retained initial direction preparation before balanced depth refinement. -/
  initial : seed.sampling.DirectionPreparation
  /-- The retained balanced coefficient, request and refined direction preparation. -/
  selected : DirectionPreparation.BalancedPreparation overlaps seed.sampling initial
  /-- The retained separation path with its identity and direction payments. -/
  separatedData : SelectedSeparation overlaps seed selected.2.2.val selected.1.val
  /-- The retained polygon, sheet clearance and uniform nonneighbor clearance. -/
  realizationData : Realization cycle overlaps separatedData.val

/-- Produce one separation path from the same original selected directions and retain its quantitative payments. -/
private def selectSeparation (overlaps : BranchOverlaps cycle start capSquare)
    (seed : SamplingPreparation overlaps requested) (initial : seed.sampling.DirectionPreparation)
    (selected : DirectionPreparation.BalancedPreparation overlaps seed.sampling initial) :
    SelectedSeparation overlaps seed selected.2.2.val selected.1.val := by
  let separated := ofDirections overlaps seed selected.2.2.val
  have paid : DirectionPayments overlaps separated.directions separated.path selected.1.val :=
    selected_payments overlaps seed.sampling initial selected separated.path separated.path_eq
  exact ⟨separated, rfl, paid⟩

/-- Produce the original joined polygon and its clearance from the same actual separation and fixed sheet summary. -/
private def realize (cycle : lifted.Cycle base) (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested) (sheet : SheetClearance cycle overlaps.coordinates)
    (coefficient : Fraction.Rational) (positive : 0 < coefficient)
    (paid : DirectionPayments overlaps separated.directions separated.path coefficient) :
    Realization cycle overlaps separated := by
  let polygon := Polygon.ofPath separated.path
  let clearance := globalClearance overlaps separated polygon sheet coefficient positive paid.1 paid.2.1
  exact ⟨polygon, sheet, clearance,
    globalClearance_val overlaps separated polygon sheet coefficient positive paid.1 paid.2.1⟩

/-- Assemble the original retained stages through the exact dependent tuple view. -/
private def assemble (cycle : lifted.Cycle base) (overlaps : BranchOverlaps cycle start capSquare)
    (seed : SamplingPreparation overlaps requested) (initial : seed.sampling.DirectionPreparation)
    (selected : DirectionPreparation.BalancedPreparation overlaps seed.sampling initial)
    (separated : SelectedSeparation overlaps seed selected.2.2.val selected.1.val)
    (realization : Realization cycle overlaps separated.val) : BalancedPreparation cycle overlaps requested :=
  ⟨seed, initial, selected, separated, realization⟩

/-- Select the joint depth before constructing the original path and its uniform nonneighbor clearance.

One affine preparation, original direction bank, sheet summary and finite
balanced request precede one path and polygon. The original clearance
constructor consumes those exact retained values and paid inequalities;
no numerical or geometric certificate is supplied by the caller.
-/
def prepareBalanced (boundary : exteriors.HoleBoundary neighbors hole)
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    (cycle : lifted.Cycle base) {start : Nat} (overlaps : BranchOverlaps cycle start capSquare)
    (requested : Fraction.Rational) (positive : 0 < requested) :
    BalancedPreparation cycle overlaps requested := by
  let seed := prepareSampling boundary overlaps requested positive
  let initial := seed.sampling.prepareDirections
  let sheet := prepareSheets cycle overlaps overlaps.coordinates
  let selected := DirectionPreparation.prepareBalanced overlaps seed.sampling initial
  let separated := selectSeparation overlaps seed initial selected
  let realization := realize cycle overlaps separated.val sheet selected.1.val selected.1.property.1
    separated.property.2
  exact assemble cycle overlaps seed initial selected separated realization

namespace BalancedPreparation

variable {cycle : lifted.Cycle base} {overlaps : BranchOverlaps cycle start capSquare}

/-- Read the original affine sampling preparation stored before point production. -/
@[expose] def samplingPreparation (prepared : BalancedPreparation cycle overlaps requested) :
    SamplingPreparation overlaps requested := prepared.seed

/-- Read the original direction bank before the single balanced depth refinement. -/
@[expose] def initialDirections (prepared : BalancedPreparation cycle overlaps requested) :
    prepared.samplingPreparation.sampling.DirectionPreparation := prepared.initial

/-- Read the same common coefficient, finite request and original refined direction bank. -/
@[expose] def selection (prepared : BalancedPreparation cycle overlaps requested) :
    DirectionPreparation.BalancedPreparation overlaps
      prepared.samplingPreparation.sampling prepared.initialDirections :=
  prepared.selected

/-- Read the original separation preparation and its same single retained path. -/
@[expose] def separation (prepared : BalancedPreparation cycle overlaps requested) :
    Separation overlaps requested := prepared.separatedData.val

/-- The stored separation was built from the same selected original directions and sampling stage. -/
theorem separation_eq (prepared : BalancedPreparation cycle overlaps requested) :
    prepared.separation = ofDirections overlaps prepared.samplingPreparation prepared.selection.2.2.val :=
  prepared.separatedData.property.1

/-- Read the same retained polygon, sheet summary and exact clearance as one original realization. -/
@[expose] def realization (prepared : BalancedPreparation cycle overlaps requested) :
    Realization cycle overlaps prepared.separation := prepared.realizationData

/-- Read the actual joined polygon built once from the retained separation path. -/
@[expose] def polygon (prepared : BalancedPreparation cycle overlaps requested) :
    Polygon prepared.separation.path := prepared.realization.1

/-- Read the same depth-independent summary of the original source-sheet boxes. -/
@[expose] def sheetClearance (prepared : BalancedPreparation cycle overlaps requested) :
    SheetClearance cycle overlaps.coordinates := prepared.realization.2.1

/-- Read the original nonneighbor-clearance certificate for the same stored polygon. -/
@[expose] def nonneighborClearance (prepared : BalancedPreparation cycle overlaps requested) :
    Realization.Clearance prepared.realization := Realization.clearance prepared.realization

/-- Read the one computed maximum of the original retained row coefficients. -/
@[expose] def coefficient (prepared : BalancedPreparation cycle overlaps requested) : Fraction.Rational :=
  prepared.selection.1.val

/-- The stored common coefficient is positive. -/
theorem coefficient_positive (prepared : BalancedPreparation cycle overlaps requested) : 0 < prepared.coefficient :=
  prepared.selection.1.property.1

/-- The actual stored path pays both finite allowances using its same direction bank and common coefficient. -/
theorem directions_paid (prepared : BalancedPreparation cycle overlaps requested) :
    DirectionPayments overlaps prepared.separation.directions prepared.separation.path prepared.coefficient :=
  prepared.separatedData.property.2

/-- The retained clearance uses the computed uniform coefficient and the same path's squared dyadic step. -/
theorem clearance_val (prepared : BalancedPreparation cycle overlaps requested) :
    prepared.nonneighborClearance.val = clearanceCoefficient overlaps prepared.separation prepared.sheetClearance *
      quarterRadius 1 prepared.separation.path.sampling.depth := prepared.realizationData.2.2.property

end BalancedPreparation

end ParameterPath.Separation

end

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
