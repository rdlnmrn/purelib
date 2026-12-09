module

public import Purelib.Curves.Superelliptic.Infinity.Boundary
public import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.RootIsolation.Exact.Separation
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Tactic.Ring

/-!
# Scalar payments and signed-source subdivision

The original boundary source and actual leading-power isolation supply
residual/spatial coefficients, one saved positive gap and one bounded
geometric selection. Its scalar movement laws keep the actual independent
reading indices. The original signed source branch and dyadic Step use
that same retained selection without preparing point observations.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Geometry.Rational
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (PowerRealization)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent Comparison)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

/-- The residual coefficient of the original normalized signed-reading bound.

The same source box supplies the numerator power slope. The original
derivative margin and actual outer-frame radius pay the inverse spatial
factor, including both independent residual clocks.
-/
def componentResidualScale (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) : Rational :=
  let occurrence := saved.occurrences.get source
  let bound := (Occurrence.Coordinates.sourceBox occurrence coordinates sheet).normSqBound
  2 * (16 * ApproximationQuotientVariation.powerSlope bound curve.infinityBasePower /
    occurrence.derivativeMargin) * ((saved.framed.bank.radius ^ 2) ^ curve.infinityRootPower)⁻¹

/-- The spatial coefficient of the original normalized signed-reading bound.

The supplied residual coefficient is retained as a value. The original
key direction and inverse source bounds supply the remaining spatial
term, without constructing another coordinate or sampling program.
-/
def componentSpaceScale (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (residual : Rational) : Rational :=
  let occurrence := saved.occurrences.get source
  let bound := (Occurrence.Coordinates.sourceBox occurrence coordinates sheet).normSqBound
  2 * (bound ^ curve.infinityBasePower *
    inverseSlope saved.framed.bank.ambient.normSqBound (saved.framed.bank.radius ^ 2) curve.infinityRootPower *
      normSq (occurrence.key.2 - occurrence.key.1)) + residual * occurrence.movementScale

/-- The original normalized residual coefficient is nonnegative. -/
theorem componentResidualScale_nonnegative (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) :
    0 ≤ componentResidualScale saved source coordinates sheet := by
  let occurrence := saved.occurrences.get source
  have slope := ApproximationQuotientVariation.powerSlope_nonnegative
    (Occurrence.Coordinates.sourceBox occurrence coordinates sheet).normSqBound_nonneg curve.infinityBasePower
  have quotient := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)).le slope)
    occurrence.derivativeMargin_positive.le
  have lowerPositive := Arithmetic.pow_pos_direct saved.framed.bank.radius_positive 2
  have inversePositive := Field.inv_pos_direct (Arithmetic.pow_pos_direct lowerPositive curve.infinityRootPower)
  exact Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 2 by decide) quotient) inversePositive.le

/-- A nonnegative retained residual coefficient gives a nonnegative normalized spatial coefficient. -/
theorem componentSpaceScale_nonnegative (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (residual : Rational) (nonnegative : 0 ≤ residual) :
    0 ≤ componentSpaceScale saved source coordinates sheet residual := by
  let occurrence := saved.occurrences.get source
  have powerNonnegative := Arithmetic.pow_nonneg_direct
    (Occurrence.Coordinates.sourceBox occurrence coordinates sheet).normSqBound_nonneg curve.infinityBasePower
  have inverseNonnegative := inverseSlope_nonnegative saved.framed.bank.ambient.normSqBound_nonneg
    (Arithmetic.pow_pos_direct saved.framed.bank.radius_positive 2) curve.infinityRootPower
  have spatial := Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct powerNonnegative inverseNonnegative)
    (normSq_nonneg (occurrence.key.2 - occurrence.key.1))
  exact Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 2 by decide) spatial)
    (Arithmetic.mul_nonneg_direct nonnegative occurrence.movementScale_nonneg)

/-- The normalized scalar movement expression factors into its spatial and residual coefficients.

All arguments are numerical values. Only rational distributivity and
the owned division equation enter this identity; no retained coordinate
or sampling owner is unfolded by the polynomial calculation.
-/
private theorem normalized_scale_eq
    (powerBound powerSlope inverseScale margin inversePower movement direction square
      firstResidual lastResidual : Rational) :
    2 * (powerBound * (inverseScale * (direction * square)) +
      (powerSlope * (16 * (movement * square + firstResidual + lastResidual) / margin)) * inversePower) =
      (2 * (powerBound * inverseScale * direction) +
        (2 * (16 * powerSlope / margin) * inversePower) * movement) * square +
          (2 * (16 * powerSlope / margin) * inversePower) * (firstResidual + lastResidual) := by
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Construct one bounded geometric selection from the supplied positive scalar gap.

The coefficient, original start and gap/64 request are unchanged. The
scalar boundary keeps the positivity proof independent of the owners
from which these actual numerical values were read.
-/
private def prepareComponentSelection (residual space gap : Rational)
    (residualNonnegative : 0 ≤ residual) (spaceNonnegative : 0 ≤ space) (gapPositive : 0 < gap)
    (initial : Nat) : Search.Selection (space + 2 * residual) initial (gap / 64) :=
  Search.Selection.build (space + 2 * residual)
    (Arithmetic.add_le_add_direct spaceNonnegative
      (Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 2 by decide) residualNonnegative)) initial
    (gap / 64) (Field.div_pos_direct gapPositive (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)))

namespace ComponentSampling

/-- An actual nonnegative scalar coefficient with its exact retained-value equation. -/
@[expose] def Coefficient (expected : Rational) : Type :=
  {value : Rational // value = expected ∧ 0 ≤ value}

/-- An actual positive scalar gap with its exact retained-value equation. -/
@[expose] def PositiveGap (expected : Rational) : Type :=
  {value : Rational // value = expected ∧ 0 < value}

end ComponentSampling

/-- Exact retained scalar coefficients, the original isolation gap and one bounded geometric selection.

The tuple adds only scalar data and the original Search.Selection. Its
equalities bind C and D to the same signed source and G to the supplied
leading-power cache's original isolation; the selection pays G/64 once.
-/
@[expose] def ComponentSampling (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (powers : LeadingPowers charts)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) (initial : Nat) :=
  (residual : ComponentSampling.Coefficient (componentResidualScale saved source coordinates sheet)) ×
    (space : ComponentSampling.Coefficient (componentSpaceScale saved source coordinates sheet residual.val)) ×
    (gap : ComponentSampling.PositiveGap powers.frame.isolation.separationGap) ×
      Search.Selection (space.val + 2 * residual.val) initial (gap.val / 64)

section SamplingProducer

variable (curve prepared charts)

/-- Pay the actual normalized source bound against the same retained leading-power isolation once.

The supplied source and leading-power cache remain values. The residual,
spatial and gap scalars are computed before the single bounded selection;
no point, inverse, root family or matching is prepared by this operation.
-/
def prepareComponentSampling (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (powers : LeadingPowers charts)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) (initial : Nat) :
    ComponentSampling saved powers source coordinates sheet initial := by
  let residual : ComponentSampling.Coefficient (componentResidualScale saved source coordinates sheet) :=
    ⟨componentResidualScale saved source coordinates sheet, rfl,
      componentResidualScale_nonnegative saved source coordinates sheet⟩
  let space : ComponentSampling.Coefficient
      (componentSpaceScale saved source coordinates sheet residual.val) :=
    ⟨componentSpaceScale saved source coordinates sheet residual.val, rfl,
      componentSpaceScale_nonnegative saved source coordinates sheet residual.val residual.property.2⟩
  let gap : ComponentSampling.PositiveGap powers.frame.isolation.separationGap :=
    ⟨powers.frame.isolation.separationGap, rfl, powers.frame.isolation.separationGap_positive⟩
  let selection := prepareComponentSelection residual.val space.val gap.val
    residual.property.2 space.property.2 gap.property.2 initial
  exact ⟨residual, space, gap, selection⟩

end SamplingProducer

namespace ComponentSampling

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {powers : LeadingPowers charts} {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {initial : Nat}

/-- Read the same cached residual coefficient and its original-source equality. -/
def residual (sampling : ComponentSampling saved powers source coordinates sheet initial) :
    Coefficient (componentResidualScale saved source coordinates sheet) := sampling.1

/-- Read the same cached spatial coefficient and its retained-residual equality. -/
def space (sampling : ComponentSampling saved powers source coordinates sheet initial) :
    Coefficient (componentSpaceScale saved source coordinates sheet sampling.residual.val) := sampling.2.1

/-- Read the same positive scalar from the supplied leading-power isolation. -/
def gap (sampling : ComponentSampling saved powers source coordinates sheet initial) :
    PositiveGap powers.frame.isolation.separationGap := sampling.2.2.1

/-- Read the single original bounded search receipt. -/
def selection (sampling : ComponentSampling saved powers source coordinates sheet initial) :
    Search.Selection (sampling.space.val + 2 * sampling.residual.val) initial (sampling.gap.val / 64) :=
  sampling.2.2.2

/-- The same selected stage is a common spatial depth and raw-reading floor. -/
def stage (sampling : ComponentSampling saved powers source coordinates sheet initial) : Nat :=
  sampling.selection.stage

/-- The retained common stage is at least the original requested starting index. -/
theorem stage_lower (sampling : ComponentSampling saved powers source coordinates sheet initial) :
    initial ≤ sampling.stage :=
  sampling.selection.lower

/-- The internally requested normalization tolerance is strictly positive. -/
theorem tolerance_positive (sampling : ComponentSampling saved powers source coordinates sheet initial) :
    0 < sampling.gap.val / 64 :=
  Field.div_pos_direct sampling.gap.property.2 (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))

/-- The retained residual value equals its same original signed-source formula. -/
private theorem residual_eq (sampling : ComponentSampling saved powers source coordinates sheet initial) :
    sampling.residual.val = componentResidualScale saved source coordinates sheet := sampling.residual.property.1

/-- The retained spatial value uses the same actual saved residual coefficient. -/
private theorem space_eq (sampling : ComponentSampling saved powers source coordinates sheet initial) :
    sampling.space.val = componentSpaceScale saved source coordinates sheet sampling.residual.val :=
  sampling.space.property.1

/-- The actual normalized bound factors through the same retained C and D scalars.

Both points use the same original signed source and physical inverse
sheet. Only the affine direction law and scalar reassociation are used;
the two output observations and their residual indices remain independent.
-/
theorem movement_bound (sampling : ComponentSampling saved powers source coordinates sheet initial)
    {time otherTime : Rational} {inside : 0 ≤ time ∧ time ≤ 1} {otherInside : 0 ≤ otherTime ∧ otherTime ≤ 1}
    (first : Occurrence.Samples (saved.occurrences.get source) coordinates sheet time inside)
    (last : Occurrence.Samples (saved.occurrences.get source) coordinates sheet otherTime otherInside)
    (firstIndex lastIndex : Nat) :
    normSq (first.geometric.sample firstIndex ^ curve.infinityBasePower *
        ((saved.occurrences.get source).point time ^ curve.infinityRootPower)⁻¹ -
      last.geometric.sample lastIndex ^ curve.infinityBasePower *
        ((saved.occurrences.get source).point otherTime ^ curve.infinityRootPower)⁻¹) ≤
      sampling.space.val * (time - otherTime) ^ 2 + sampling.residual.val *
        (quarterRadius 1 firstIndex + quarterRadius 1 lastIndex) := by
  let occurrence := saved.occurrences.get source
  let sourceBound : Rational := (Occurrence.Coordinates.sourceBox occurrence coordinates sheet).normSqBound
  let powerBound : Rational := sourceBound ^ curve.infinityBasePower
  let powerSlope : Rational := ApproximationQuotientVariation.powerSlope sourceBound curve.infinityBasePower
  let inverseScale : Rational :=
    inverseSlope saved.framed.bank.ambient.normSqBound (saved.framed.bank.radius ^ 2) curve.infinityRootPower
  let margin : Rational := occurrence.derivativeMargin
  let inversePower : Rational := ((saved.framed.bank.radius ^ 2) ^ curve.infinityRootPower)⁻¹
  let movement : Rational := occurrence.movementScale
  let direction : Rational := normSq (occurrence.key.2 - occurrence.key.1)
  let square : Rational := (time - otherTime) ^ 2
  let firstResidual : Rational := quarterRadius 1 firstIndex
  let lastResidual : Rational := quarterRadius 1 lastIndex
  have distance : normSq (occurrence.point time - occurrence.point otherTime) = direction * square :=
    (congrArg₂ (fun first last : Canonical => normSq (first - last))
      (occurrence.point_eq time) (occurrence.point_eq otherTime)).trans
        (Affine.normSq_line_sub occurrence.key.1 (occurrence.key.2 - occurrence.key.1) time otherTime)
  have residualRead : sampling.residual.val = 2 * (16 * powerSlope / margin) * inversePower :=
    sampling.residual_eq
  have spaceRead : sampling.space.val =
      2 * (powerBound * inverseScale * direction) + sampling.residual.val * movement := sampling.space_eq
  have original := saved.occurrences.normalized_movement_bound source coordinates sheet first last
    curve.infinityBasePower curve.infinityRootPower firstIndex lastIndex
  have displacementRead := congrArg (fun distance : Rational =>
    2 * (powerBound * (inverseScale * distance) +
      (powerSlope * (16 * (movement * square + firstResidual + lastResidual) / margin)) * inversePower)) distance
  have residualTransport := congrArg (fun residual : Rational =>
    (2 * (powerBound * inverseScale * direction) + residual * movement) * square +
      residual * (firstResidual + lastResidual)) residualRead.symm
  have spaceTransport := congrArg (fun space : Rational =>
    space * square + sampling.residual.val * (firstResidual + lastResidual)) spaceRead.symm
  exact original.trans_eq (displacementRead.trans
    ((normalized_scale_eq powerBound powerSlope inverseScale margin inversePower movement direction square
      firstResidual lastResidual).trans (residualTransport.trans spaceTransport)))

/-- The one stored selection pays every sufficiently fine pair of actual normalized observations.

The spatial depth and both original residual indices may increase
independently. All readings still use the same retained inverse bank,
signed occurrence and physical sheet.
-/
theorem movement_lt (sampling : ComponentSampling saved powers source coordinates sheet initial)
    {time otherTime : Rational} {inside : 0 ≤ time ∧ time ≤ 1} {otherInside : 0 ≤ otherTime ∧ otherTime ≤ 1}
    (first : Occurrence.Samples (saved.occurrences.get source) coordinates sheet time inside)
    (last : Occurrence.Samples (saved.occurrences.get source) coordinates sheet otherTime otherInside)
    {depth firstIndex lastIndex : Nat} (depthLater : sampling.stage ≤ depth)
    (spatial : (time - otherTime) ^ 2 ≤ quarterRadius 1 depth)
    (firstLater : sampling.stage ≤ firstIndex) (lastLater : sampling.stage ≤ lastIndex) :
    normSq (first.geometric.sample firstIndex ^ curve.infinityBasePower *
        ((saved.occurrences.get source).point time ^ curve.infinityRootPower)⁻¹ -
      last.geometric.sample lastIndex ^ curve.infinityBasePower *
        ((saved.occurrences.get source).point otherTime ^ curve.infinityRootPower)⁻¹) < sampling.gap.val / 64 :=
  (sampling.movement_bound first last firstIndex lastIndex).trans_lt
    (Search.Selection.spatial_pair_bound
      (spaceScale := sampling.space.val) (residualScale := sampling.residual.val) sampling.selection
      sampling.space.property.2 sampling.residual.property.2 depthLater spatial firstLater lastLater)

end ComponentSampling

/-- The same automatic radius branch with additional component sampling only in its mixed case.

The first field retains the complete original ParameterRadius and its
exact readback to the supplied boundary bank. A seed-only branch keeps
its original singleton-or-reciprocal reason; it does not fabricate an
aligned family or report component continuation in the reciprocal case.
-/
@[expose] def SourceComponentSampling (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) (initial : Nat) :=
  (radius : {value : ParameterRadius retained movementStart // value = saved.radius}) ×
    match radius.val with
    | PSum.inl _seed => PUnit
    | PSum.inr aligned => ComponentSampling saved aligned.powers source coordinates sheet initial

section SourceSamplingProducer

variable (curve prepared charts)

/-- Read the existing radius branch and compute only its genuine mixed component payment.

Branch elimination consumes the saved value directly. The seed-only
case retains its original reason without extra work; the mixed case
passes its same leading-power value to the single source-payment constructor.
-/
def prepareSourceComponentSampling (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) (initial : Nat) :
    SourceComponentSampling saved source coordinates sheet initial := by
  match read : saved.radius with
  | PSum.inl seed => exact ⟨⟨PSum.inl seed, read.symm⟩, PUnit.unit⟩
  | PSum.inr aligned =>
    let sampling := prepareComponentSampling curve prepared charts saved aligned.powers source coordinates sheet initial
    exact ⟨⟨PSum.inr aligned, read.symm⟩, sampling⟩

end SourceSamplingProducer

namespace ComponentSampling

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {powers : LeadingPowers charts} {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {initial : Nat}

/-- One actual edge of the original unit-interval subdivision at the paid depth.

The original ParameterEdge retains its own two unit clocks. Membership
binds it to the original midpoint subdivision, so its displacement is
derived internally rather than supplied as an analytic closeness premise.
-/
@[expose] def Step (sampling : ComponentSampling saved powers source coordinates sheet initial) : Type :=
  {edge : Subdivision.ParameterEdge // edge ∈ Subdivision.dyadicEdges sampling.stage
    ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩}

/-- Every retained subdivision step pays the same spatial allowance as the single original selection.

Original unit endpoints fix the initial squared displacement to one.
The existing dyadic-edge theorem gives the exact quarter-radius at the
retained selection stage without inspecting any coordinate samples.
-/
theorem step_displacement (sampling : ComponentSampling saved powers source coordinates sheet initial)
    (step : sampling.Step) :
    (step.val.left.parameter - step.val.right.parameter) ^ 2 = quarterRadius 1 sampling.stage := by
  have original := Subdivision.dyadicEdges_displacement sampling.stage
    (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint)
    (⟨1, by constructor <;> decide⟩ : Subdivision.Endpoint) step.property
  have initial : ((0 : Rational) - 1) ^ 2 = 1 := by decide
  exact original.trans (congrArg (fun scale : Rational => quarterRadius scale sampling.stage) initial)

end ComponentSampling

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
