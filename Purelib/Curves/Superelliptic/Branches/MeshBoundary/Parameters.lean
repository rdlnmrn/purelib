module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Nat.Order

open Purelib.Data.Rat.Fraction

/-!
# Power-frame continuation on saved reciprocal perimeter keys

The original signed source occurrence supplies every actual base point and
its whole-key boundary lower bound. Positive reciprocal norm bounds and
one quadratic movement coefficient pay the same original finite power-frame
trace between supplied original endpoint frames. The two scalar cache
identities below retain already-read grid bounds; they are not additional
containment or matching hypotheses.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame
open Purelib.Riemann.Branches
open Purelib.Topology.Surface.Sewing

variable {chosenDepth : Nat} {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences

variable {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}
  {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (point bank.ambient.xLower bank.ambient.yLower)
    (point bank.ambient.xLower bank.ambient.yLower)}
  {saved : prepared.FrameSources frame walk}

/-- Every actual unit point of a saved perimeter key is nonzero. -/
private theorem point_nonzero (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    (occurrences.get source).point time ≠ 0 := by
  have positive := (Order.Arithmetic.pow_pos_direct bank.radius_positive 2).trans_le
    (occurrences.point_norm_lower source inside)
  intro zero
  exact positive.ne' ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero)

/-- The actual upper grid quadrance is positive on a retained nonempty perimeter key. -/
theorem upper_positive (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length)
    (endpoint : ClearSheetContinuation.Subdivision.Endpoint) : 0 < bank.ambient.normSqBound :=
  (Order.Arithmetic.pow_pos_direct bank.radius_positive 2).trans_le
    ((occurrences.point_norm_lower source endpoint.inside).trans
      (bank.ambient.normSq_le_normSqBound (occurrences.point_boundary source endpoint.inside).1))

/-- Every actual reciprocal key point meets the inverse ambient quadrance floor. -/
theorem reciprocal_lower (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    bank.ambient.normSqBound⁻¹ ≤ normSq (((occurrences.get source).point time)⁻¹) := by
  have positive := (Order.Arithmetic.pow_pos_direct bank.radius_positive 2).trans_le
    (occurrences.point_norm_lower source inside)
  exact (Fraction.Order.Field.inv_le_inv_of_pos_direct positive
    (bank.ambient.normSq_le_normSqBound (occurrences.point_boundary source inside).1)).trans_eq
      ((congrArg normSq (Gaussian.Field.inv_eq ((occurrences.get source).point time))).trans
        (Gaussian.Field.normSq_inv _ (point_nonzero occurrences source inside))).symm

/-- Every actual reciprocal key point lies below the inverse retained radius-square ceiling. -/
theorem reciprocal_upper (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    normSq (((occurrences.get source).point time)⁻¹) ≤ (bank.radius ^ 2)⁻¹ :=
  ((congrArg normSq (Gaussian.Field.inv_eq ((occurrences.get source).point time))).trans
    (Gaussian.Field.normSq_inv _ (point_nonzero occurrences source inside))).trans_le
    (Fraction.Order.Field.inv_le_inv_of_pos_direct
      (Order.Arithmetic.pow_pos_direct bank.radius_positive 2)
      (occurrences.point_norm_lower source inside))

/-- The original saved reciprocal key has a quadratic variation bound with its actual signed direction.

The reciprocal-power bound uses exponent one and both real point owners.
Their original signed-point readbacks reduce only the scalar displacement
to the exact same affine key; no reciprocal chord or unit-circle path is used.
-/
theorem reciprocal_variation (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length)
    {first last : Fraction.Rational} (firstInside : 0 ≤ first ∧ first ≤ 1)
    (lastInside : 0 ≤ last ∧ last ≤ 1) :
    normSq (((occurrences.get source).point first)⁻¹ - ((occurrences.get source).point last)⁻¹) ≤
      (inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
        normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1)) * (first - last) ^ 2 := by
  let occurrence := occurrences.get source
  have reciprocal := normSq_inv_sub_inv_le bank.ambient.normSqBound_nonneg
    (Order.Arithmetic.pow_pos_direct bank.radius_positive 2) 1
    (bank.ambient.normSq_le_normSqBound (occurrences.point_boundary source firstInside).1)
    (bank.ambient.normSq_le_normSqBound (occurrences.point_boundary source lastInside).1)
    (occurrences.point_norm_lower source firstInside) (occurrences.point_norm_lower source lastInside)
  rewrite [pow_one, pow_one] at reciprocal
  have displacement := (congrArg₂ (fun left right => normSq (left - right))
    (occurrence.point_eq first) (occurrence.point_eq last)).trans
      (Affine.normSq_line_sub occurrence.key.1 (occurrence.key.2 - occurrence.key.1) first last)
  exact reciprocal.trans_eq
    ((congrArg (fun distance => inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 * distance)
      displacement).trans (Fraction.Field.mul_assoc _ _ _).symm)

/-- The original power-frame transport with its same retained numerical budget on one saved reciprocal key.

The cached lower and upper grid scalars are values. The endpoint frames
remain the supplied original frames at this actual key's reciprocal input
values, with all their original occurrences and labels.
-/
@[expose] def ParameterTransport (occurrences : saved.SourceOccurrences)
    (source : Fin saved.positions.length) (lower upper : Fraction.Rational)
    (upper_eq : upper = bank.ambient.normSqBound) (parameterDegree : Nat.Positive.RootDegree)
    (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (first : Power.Frame.Realization (((occurrences.get source).point left.parameter)⁻¹) parameterDegree)
    (last : Power.Frame.Realization (((occurrences.get source).point right.parameter)⁻¹) parameterDegree) : Type 1 :=
  (budget : Preparation.Budget upper⁻¹ lower⁻¹ parameterDegree) ×
    Preparation.Budget.Transport budget (fun time => ((occurrences.get source).point time)⁻¹)
      (fun _time inside => (congrArg (fun bound : Fraction.Rational => bound⁻¹) upper_eq).trans_le
        (reciprocal_lower occurrences source inside)) left right first last

/-- Prepare a finite actual reciprocal-key transport without a caller movement or matching certificate.

The original occurrence is read once. The two retained scalar grid bounds
and one direction coefficient pay the shared Budget and original dyadic
Trace construction. The supplied minimum sampling depth is combined with
the original variation depth before creating any target. Both endpoint
frames are supplied as values and the terminal preparation is reused. This operation
does not identify its return map with a separately selected unit loop.
-/
def prepareParameterTransport (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length)
    (lower upper : Fraction.Rational) (lower_eq : lower = bank.radius ^ 2)
    (upper_eq : upper = bank.ambient.normSqBound) (parameterDegree : Nat.Positive.RootDegree)
    (atLeastTwo : 2 ≤ parameterDegree.value)
    (left right : ClearSheetContinuation.Subdivision.Endpoint) (ordered : left.parameter ≤ right.parameter)
    (first : Power.Frame.Realization (((occurrences.get source).point left.parameter)⁻¹) parameterDegree)
    (last : Power.Frame.Realization (((occurrences.get source).point right.parameter)⁻¹) parameterDegree)
    (minimumDepth : Nat := 0) :
    ParameterTransport occurrences source lower upper upper_eq parameterDegree left right first last := by
  let occurrence := occurrences.get source
  have lowerPositive : 0 < lower :=
    (Order.Arithmetic.pow_pos_direct bank.radius_positive 2).trans_eq lower_eq.symm
  have upperPositive : 0 < upper := (upper_positive occurrences source left).trans_eq upper_eq.symm
  let budget := Preparation.Budget.ofBounds upper⁻¹ (Fraction.Order.Field.inv_pos_direct upperPositive)
    lower⁻¹ (Fraction.Order.Field.inv_pos_direct lowerPositive) parameterDegree
  let slope := inverseSlope upper lower 1
  let coefficient := slope * normSq (occurrence.key.2 - occurrence.key.1)
  have nonnegative : 0 ≤ coefficient := Order.Arithmetic.mul_nonneg_direct
    (inverseSlope_nonnegative upperPositive.le lowerPositive 1) (Gaussian.Norm.Basic.normSq_nonneg _)
  have coefficient_eq : coefficient = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq (occurrence.key.2 - occurrence.key.1) :=
    congrArg (fun value => value * normSq (occurrence.key.2 - occurrence.key.1))
      (congrArg₂ (fun ceiling floor => inverseSlope ceiling floor 1) upper_eq lower_eq)
  let parameterAt := fun time => (occurrence.point time)⁻¹
  have parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → upper⁻¹ ≤ normSq (parameterAt time) :=
    fun _time inside => (congrArg (fun bound : Fraction.Rational => bound⁻¹) upper_eq).trans_le
      (reciprocal_lower occurrences source inside)
  have parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ budget.upper := by
    intro time inside
    exact (reciprocal_upper occurrences source inside).trans_eq
      ((congrArg (fun bound : Fraction.Rational => bound⁻¹) lower_eq).symm.trans budget.upper_eq.symm)
  have variation : ∀ first last, (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
      normSq (parameterAt first - parameterAt last) ≤ coefficient * (first - last) ^ 2 := by
    intro first last firstInside lastInside
    exact (reciprocal_variation occurrences source firstInside lastInside).trans_eq
      (congrArg (fun bound => bound * (first - last) ^ 2) coefficient_eq.symm)
  let transport := Preparation.Budget.Transport.ofFrames budget parameterAt parameterLower parameterUpper
    coefficient nonnegative variation atLeastTwo left right ordered first last minimumDepth
  exact ⟨budget, transport⟩

/-- The privately reduced original factory retains its requested minimum in the same selected core depth. -/
private theorem prepareParameterTransport_minimum_le_impl
    (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length)
    (lower upper : Fraction.Rational) (lower_eq : lower = bank.radius ^ 2)
    (upper_eq : upper = bank.ambient.normSqBound) (parameterDegree : Nat.Positive.RootDegree)
    (atLeastTwo : 2 ≤ parameterDegree.value)
    (left right : ClearSheetContinuation.Subdivision.Endpoint) (ordered : left.parameter ≤ right.parameter)
    (first : Power.Frame.Realization (((occurrences.get source).point left.parameter)⁻¹) parameterDegree)
    (last : Power.Frame.Realization (((occurrences.get source).point right.parameter)⁻¹) parameterDegree)
    (minimumDepth : Nat := 0) :
    minimumDepth ≤ (prepareParameterTransport occurrences source lower upper lower_eq upper_eq parameterDegree
      atLeastTwo left right ordered first last minimumDepth).2.binaryDepth := by
  unfold prepareParameterTransport
  dsimp only
  apply (Nat.Order.le_max_left minimumDepth _).trans_eq
  exact (Preparation.Budget.Transport.ofFrames_binaryDepth
    _ (fun time => ((occurrences.get source).point time)⁻¹) _ _ _ _ _
    atLeastTwo left right ordered first last minimumDepth).symm

/-- The saved reciprocal-key transport reaches at least its same supplied minimum sampling depth.

The scalar readback specializes the original core maximum-depth law on the
same cached budget, variation coefficient and endpoint frames. Its private
implementation reduces only this factory; the public numerical algorithm
remains opaque and the retained result type is unchanged.
-/
theorem prepareParameterTransport_minimum_le
    (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length)
    (lower upper : Fraction.Rational) (lower_eq : lower = bank.radius ^ 2)
    (upper_eq : upper = bank.ambient.normSqBound) (parameterDegree : Nat.Positive.RootDegree)
    (atLeastTwo : 2 ≤ parameterDegree.value)
    (left right : ClearSheetContinuation.Subdivision.Endpoint) (ordered : left.parameter ≤ right.parameter)
    (first : Power.Frame.Realization (((occurrences.get source).point left.parameter)⁻¹) parameterDegree)
    (last : Power.Frame.Realization (((occurrences.get source).point right.parameter)⁻¹) parameterDegree)
    (minimumDepth : Nat := 0) :
    minimumDepth ≤ (prepareParameterTransport occurrences source lower upper lower_eq upper_eq parameterDegree
      atLeastTwo left right ordered first last minimumDepth).2.binaryDepth :=
  prepareParameterTransport_minimum_le_impl occurrences source lower upper lower_eq upper_eq parameterDegree
    atLeastTwo left right ordered first last minimumDepth

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
