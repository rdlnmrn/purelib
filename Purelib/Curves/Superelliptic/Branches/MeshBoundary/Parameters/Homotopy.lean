module

public import Purelib.Geometry.Rational.Affine.ReciprocalRadial
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters
import Purelib.Data.Gaussian.Norm.Bounds
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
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
A retained dyadic request also pays an endpoint-fixed straight comparison
from the true reciprocal subarc to its endpoint chord, with one uniform
positive quadrance floor and the same original upper bound.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_eq_mul_pow quarterRadius_nonneg quarterRadius_le_scale)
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

namespace Occurrence

/-- The straight homotopy from the true reciprocal affine-clock path to its reciprocal-endpoint chord.

Both rational clocks enter the same affine scalar formulas. On the unit
spatial interval the source clock is the original parameter-edge
interpolation; the positive-band laws require the stated unit clock bounds.
The source point is inverted before the homotopy is formed.
-/
def reciprocalChord (occurrence : exteriors.Occurrence)
    (edge : ClearSheetContinuation.Subdivision.ParameterEdge)
    (time mix : Fraction.Rational) : Canonical :=
  let parameter := (1 - time) * edge.left.parameter + time * edge.right.parameter
  let actual := (occurrence.point parameter)⁻¹
  let first := (occurrence.point edge.left.parameter)⁻¹
  let last := (occurrence.point edge.right.parameter)⁻¹
  let chord := Affine.line first (last - first) time
  Affine.line actual (chord - actual) mix

/-- Both original reciprocal endpoints and the true interpolated source are retained by the homotopy. -/
theorem reciprocalChord_eq (occurrence : exteriors.Occurrence)
    (edge : ClearSheetContinuation.Subdivision.ParameterEdge)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) (mix : Fraction.Rational) :
    occurrence.reciprocalChord edge time mix =
      Affine.line (occurrence.point (edge.interpolate time unit).parameter)⁻¹
        (Affine.line (occurrence.point edge.left.parameter)⁻¹
            ((occurrence.point edge.right.parameter)⁻¹ - (occurrence.point edge.left.parameter)⁻¹) time -
          (occurrence.point (edge.interpolate time unit).parameter)⁻¹) mix := by
  have parameterRead := edge.interpolate_parameter time unit
  have reading := congrArg (fun parameter : Fraction.Rational =>
    Affine.line (occurrence.point parameter)⁻¹
      (Affine.line (occurrence.point edge.left.parameter)⁻¹
          ((occurrence.point edge.right.parameter)⁻¹ - (occurrence.point edge.left.parameter)⁻¹) time -
        (occurrence.point parameter)⁻¹) mix) parameterRead.symm
  exact reading

/-- The source of the homotopy is the true reciprocal affine-clock path at every rational spatial clock. -/
theorem reciprocalChord_source (occurrence : exteriors.Occurrence)
    (edge : ClearSheetContinuation.Subdivision.ParameterEdge) (time : Fraction.Rational) :
    occurrence.reciprocalChord edge time 0 =
      (occurrence.point ((1 - time) * edge.left.parameter + time * edge.right.parameter))⁻¹ := by
  change Affine.line _ _ 0 = _
  exact Affine.line_zero _ _

/-- The target of the homotopy is the same reciprocal-endpoint chord at every rational spatial clock. -/
theorem reciprocalChord_target (occurrence : exteriors.Occurrence)
    (edge : ClearSheetContinuation.Subdivision.ParameterEdge) (time : Fraction.Rational) :
    occurrence.reciprocalChord edge time 1 =
      Affine.line (occurrence.point edge.left.parameter)⁻¹
        ((occurrence.point edge.right.parameter)⁻¹ - (occurrence.point edge.left.parameter)⁻¹) time := by
  change Affine.line _ (_ - _) 1 = _
  exact Affine.line_one _ _

/-- Every homotopy stage fixes the same original source reciprocal endpoint exactly. -/
theorem reciprocalChord_left (occurrence : exteriors.Occurrence)
    (edge : ClearSheetContinuation.Subdivision.ParameterEdge) (mix : Fraction.Rational) :
    occurrence.reciprocalChord edge 0 mix =
      (occurrence.point edge.left.parameter)⁻¹ := by
  have parameterRead : (edge.interpolate 0 (by constructor <;> decide)).parameter = edge.left.parameter := by
    rewrite [edge.interpolate_parameter]
    ring1
  have actualRead := congrArg (fun value : Fraction.Rational => (occurrence.point value)⁻¹) parameterRead
  have chordRead := Affine.line_zero (occurrence.point edge.left.parameter)⁻¹
    ((occurrence.point edge.right.parameter)⁻¹ - (occurrence.point edge.left.parameter)⁻¹)
  have same := congrArg₂ (fun first last : Canonical => Affine.line first (last - first) mix) actualRead chordRead
  exact (occurrence.reciprocalChord_eq edge 0 (by constructor <;> decide) mix).trans
    (same.trans (Affine.Segment.line_self _ mix))

/-- Every homotopy stage fixes the same original target reciprocal endpoint exactly. -/
theorem reciprocalChord_right (occurrence : exteriors.Occurrence)
    (edge : ClearSheetContinuation.Subdivision.ParameterEdge) (mix : Fraction.Rational) :
    occurrence.reciprocalChord edge 1 mix =
      (occurrence.point edge.right.parameter)⁻¹ := by
  have parameterRead : (edge.interpolate 1 (by constructor <;> decide)).parameter = edge.right.parameter := by
    rewrite [edge.interpolate_parameter]
    ring1
  have actualRead := congrArg (fun value : Fraction.Rational => (occurrence.point value)⁻¹) parameterRead
  have chordRead := Affine.line_one (occurrence.point edge.left.parameter)⁻¹
    (occurrence.point edge.right.parameter)⁻¹
  have same := congrArg₂ (fun first last : Canonical => Affine.line first (last - first) mix) actualRead chordRead
  exact (occurrence.reciprocalChord_eq edge 1 (by constructor <;> decide) mix).trans
    (same.trans (Affine.Segment.line_self _ mix))

end Occurrence

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences

variable {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}
  {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (Gaussian.Components.Basic.point bank.ambient.xLower bank.ambient.yLower)
    (Gaussian.Components.Basic.point bank.ambient.xLower bank.ambient.yLower)}
  {saved : prepared.FrameSources frame walk}

section ReciprocalReflectionBounds

open Purelib.Data.Rat.Fraction.Order

/-- The actual first native source occurrence of the same retained nonempty perimeter. -/
@[expose] def firstSource (_occurrences : saved.SourceOccurrences) : Fin saved.positions.length :=
  ⟨0, saved.keys_positive.trans_eq saved.positions_length.symm⟩

/-- The actual final native source occurrence, retaining the original saved key index. -/
@[expose] def lastSource (_occurrences : saved.SourceOccurrences) : Fin saved.positions.length :=
  Fin.cast saved.positions_length.symm
    ⟨saved.keys.length - 1, Nat.sub_lt saved.keys_positive (by decide : 0 < 1)⟩

set_option genInjectivity false in
/-- One retained global base point, its quadrance/inverse and the common radial-comparison bounds.

The original first native occurrence determines the normalizer. Its
reciprocal, positive floor and ceiling are computed once before source
or mixing-clock queries. Every entry remains an actual scalar value
with its original source and defining readback.
-/
structure ReciprocalReflection (occurrences : saved.SourceOccurrences) : Type where
  /-- The retained Gaussian base point with its identity to the first source occurrence. -/
  baseData : {value : Canonical // value = (occurrences.get occurrences.firstSource).point 0}
  /-- The retained quadrance of the base point with its radius and ambient bounds. -/
  normalizerData : {value : Fraction.Rational // value = normSq baseData.val ∧
    bank.radius ^ 2 ≤ value ∧ value ≤ bank.ambient.normSqBound}
  /-- The retained reciprocal normalizer with its inverted scalar bounds. -/
  reciprocalData : {value : Fraction.Rational // value = normalizerData.val⁻¹ ∧
    bank.ambient.normSqBound⁻¹ ≤ value ∧ value ≤ (bank.radius ^ 2)⁻¹}
  /-- The retained strictly positive comparison floor. -/
  floorData : {value : Fraction.Rational //
    value = bank.ambient.normSqBound⁻¹ ^ 2 * bank.radius ^ 2 ∧ 0 < value}
  /-- The retained strictly positive comparison ceiling. -/
  ceilingData : {ceiling : Fraction.Rational //
    ceiling = (bank.radius ^ 2)⁻¹ ^ 2 * bank.ambient.normSqBound ∧ 0 < ceiling}

/-- Prepare one global reflection cache from its actual retained original first point.

The supplied value is retained before any source or clock callback. The
same quadrance, reciprocal and positive band constants are then computed
once, in their original order.
-/
def ReciprocalReflection.ofBase (occurrences : saved.SourceOccurrences) (base : Canonical)
    (baseRead : base = (occurrences.get occurrences.firstSource).point 0) : ReciprocalReflection occurrences := by
  let first := occurrences.firstSource
  let normalizer := normSq base
  let reciprocal := normalizer⁻¹
  let lower := bank.radius ^ 2
  let upper := bank.ambient.normSqBound
  let inverseLower := lower⁻¹
  let inverseUpper := upper⁻¹
  let floor := inverseUpper ^ 2 * lower
  let ceiling := inverseLower ^ 2 * upper
  have lowerPositive : 0 < lower := Arithmetic.pow_pos_direct bank.radius_positive 2
  have sourceLower : lower ≤ normalizer :=
    (occurrences.point_norm_lower first (by constructor <;> decide)).trans_eq (congrArg normSq baseRead).symm
  have sourceUpper : normalizer ≤ upper :=
    (congrArg normSq baseRead).trans_le (bank.ambient.normSq_le_normSqBound
      (occurrences.point_boundary first (by constructor <;> decide)).1)
  have normalizerPositive := lowerPositive.trans_le sourceLower
  have upperPositive := normalizerPositive.trans_le sourceUpper
  have reciprocalLower := Field.inv_le_inv_of_pos_direct normalizerPositive sourceUpper
  have reciprocalUpper := Field.inv_le_inv_of_pos_direct lowerPositive sourceLower
  have floorPositive := Arithmetic.mul_pos_direct
    (Arithmetic.pow_pos_direct (Field.inv_pos_direct upperPositive) 2) lowerPositive
  have ceilingPositive := Arithmetic.mul_pos_direct
    (Arithmetic.pow_pos_direct (Field.inv_pos_direct lowerPositive) 2) upperPositive
  exact ⟨⟨base, baseRead⟩, ⟨normalizer, rfl, sourceLower, sourceUpper⟩,
    ⟨reciprocal, rfl, reciprocalLower, reciprocalUpper⟩, ⟨floor, rfl, floorPositive⟩,
    ⟨ceiling, rfl, ceilingPositive⟩⟩

/-- Prepare the actual first-point normalizer and its numerical comparison constants once. -/
def prepareReciprocalReflection (occurrences : saved.SourceOccurrences) : ReciprocalReflection occurrences :=
  ReciprocalReflection.ofBase occurrences ((occurrences.get occurrences.firstSource).point 0) rfl

namespace ReciprocalReflection

open Purelib.Geometry.Rational.Affine
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {occurrences : saved.SourceOccurrences}

/-- Read the retained Gaussian base point before any reciprocal or norm is computed again. -/
@[expose] def base (entry : ReciprocalReflection occurrences) : Canonical := entry.baseData.val

/-- Read the actual quadrance of that same retained first native point. -/
@[expose] def normalizer (entry : ReciprocalReflection occurrences) : Fraction.Rational := entry.normalizerData.val

/-- Read the same cached reciprocal normalizer as a numerical value. -/
@[expose] def reciprocal (entry : ReciprocalReflection occurrences) : Fraction.Rational := entry.reciprocalData.val

/-- Read the same cached strictly positive comparison floor. -/
@[expose] def floor (entry : ReciprocalReflection occurrences) : Fraction.Rational := entry.floorData.val

/-- Read the same cached finite comparison ceiling. -/
@[expose] def ceiling (entry : ReciprocalReflection occurrences) : Fraction.Rational := entry.ceilingData.val

/-- The retained base point belongs to the actual original first source occurrence. -/
theorem base_eq (entry : ReciprocalReflection occurrences) :
    entry.base = (occurrences.get occurrences.firstSource).point 0 := entry.baseData.property

/-- The retained normalizer and both bounds concern the same original base point. -/
theorem normalizer_spec (entry : ReciprocalReflection occurrences) :
    entry.normalizer = normSq entry.base ∧ bank.radius ^ 2 ≤ entry.normalizer ∧
      entry.normalizer ≤ bank.ambient.normSqBound := entry.normalizerData.property

/-- The retained reciprocal keeps its actual normalizer and original positive scalar bounds. -/
theorem reciprocal_spec (entry : ReciprocalReflection occurrences) :
    entry.reciprocal = entry.normalizer⁻¹ ∧ bank.ambient.normSqBound⁻¹ ≤ entry.reciprocal ∧
      entry.reciprocal ≤ (bank.radius ^ 2)⁻¹ := entry.reciprocalData.property

/-- The cached floor retains its original scalar formula and strict positivity. -/
theorem floor_spec (entry : ReciprocalReflection occurrences) :
    entry.floor = bank.ambient.normSqBound⁻¹ ^ 2 * bank.radius ^ 2 ∧ 0 < entry.floor :=
  entry.floorData.property

/-- The cached ceiling retains its original scalar formula and strict positivity. -/
theorem ceiling_spec (entry : ReciprocalReflection occurrences) :
    entry.ceiling = (bank.radius ^ 2)⁻¹ ^ 2 * bank.ambient.normSqBound ∧ 0 < entry.ceiling :=
  entry.ceilingData.property

/-- The scalar radial comparison on the same actual original occurrence and its supplied clock. -/
def point (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (time mix : Fraction.Rational) : Canonical :=
  ReciprocalRadial.reflection ((occurrences.get source).point time) entry.reciprocal mix

/-- The initial row is the same true reciprocal source, with the original signed direction. -/
theorem source (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (time : Fraction.Rational) : entry.point source time 0 = ((occurrences.get source).point time)⁻¹ :=
  ReciprocalRadial.reflection_zero _ _

/-- The final row is the same original reflected source with the cached reciprocal normalizer. -/
theorem target (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (time : Fraction.Rational) :
    entry.point source time 1 = scale entry.reciprocal (Gaussian.Basic.conj ((occurrences.get source).point time)) :=
  ReciprocalRadial.reflection_one _ _

/-- Every actual source/mixing clock stays between the same cached positive floor and ceiling. -/
theorem bounds (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    {time mix : Fraction.Rational} (timeUnit : 0 ≤ time ∧ time ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    entry.floor ≤ normSq (entry.point source time mix) ∧ normSq (entry.point source time mix) ≤ entry.ceiling := by
  have sourceLower := occurrences.point_norm_lower source timeUnit
  have sourceUpper := bank.ambient.normSq_le_normSqBound (occurrences.point_boundary source timeUnit).1
  have original := ReciprocalRadial.reflection_bounds ((occurrences.get source).point time)
    (Arithmetic.pow_pos_direct bank.radius_positive 2) sourceLower sourceUpper
    entry.reciprocal_spec.2.1 entry.reciprocal_spec.2.2 mixUnit
  exact ⟨entry.floor_spec.1.trans_le original.1, original.2.trans_eq entry.ceiling_spec.1.symm⟩

/-- The same actual radial parameter is nonzero throughout its paid source rectangle. -/
theorem nonzero (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    {time mix : Fraction.Rational} (timeUnit : 0 ≤ time ∧ time ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    entry.point source time mix ≠ 0 := by
  have positive := entry.floor_spec.2.trans_le (entry.bounds source timeUnit mixUnit).1
  intro zero
  exact positive.ne' ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero)

/-- The actual global base point stays fixed at every mixing clock. -/
theorem base_fixed (entry : ReciprocalReflection occurrences) (mix : Fraction.Rational) :
    entry.point occurrences.firstSource 0 mix = entry.base⁻¹ := by
  have normalizer := entry.normalizer_spec.1.trans (congrArg normSq entry.base_eq)
  have reciprocal := entry.reciprocal_spec.1.trans
    (congrArg (fun value : Fraction.Rational => value⁻¹) normalizer)
  exact (ReciprocalRadial.reflection_fixed ((occurrences.get occurrences.firstSource).point 0)
    entry.reciprocal mix reciprocal).trans (congrArg (fun value : Canonical => value⁻¹) entry.base_eq.symm)

/-- Any original source point with the anchor's quadrance stays fixed throughout the reflection.

The reflected scale is the same retained reciprocal normalizer. Equality
of quadrances identifies it with the inverse quadrance of the actual
source point without preparing another reciprocal or point.
-/
theorem fixed_of_norm_eq (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (time mix : Fraction.Rational)
    (same : normSq ((occurrences.get source).point time) = normSq entry.base) :
    entry.point source time mix = ((occurrences.get source).point time)⁻¹ := by
  have reciprocal : entry.reciprocal = (normSq ((occurrences.get source).point time))⁻¹ :=
    entry.reciprocal_spec.1.trans
      (congrArg (fun value : Fraction.Rational => value⁻¹) (entry.normalizer_spec.1.trans same.symm))
  exact ReciprocalRadial.reflection_fixed ((occurrences.get source).point time) entry.reciprocal mix reciprocal

/-- The same comparison reads the original signed source endpoint at every mixing clock. -/
theorem source_endpoint (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (mix : Fraction.Rational) :
    entry.point source 0 mix =
      ReciprocalRadial.reflection (occurrences.get source).key.1 entry.reciprocal mix :=
  congrArg (fun value : Canonical => ReciprocalRadial.reflection value entry.reciprocal mix)
    (((occurrences.get source).point_eq 0).trans (Affine.line_zero _ _))

/-- The same comparison reads the original signed target endpoint at every mixing clock. -/
theorem target_endpoint (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (mix : Fraction.Rational) :
    entry.point source 1 mix =
      ReciprocalRadial.reflection (occurrences.get source).key.2 entry.reciprocal mix :=
  congrArg (fun value : Canonical => ReciprocalRadial.reflection value entry.reciprocal mix)
    (((occurrences.get source).point_eq 1).trans (Affine.line_one _ _))

/-- Adjacent source rectangles have the same actual scalar boundary column, including the cyclic join.

The original saved signed-key endpoint law supplies this equality.
It does not identify separately prepared root frames or fibre caches.
-/
theorem cyclic (entry : ReciprocalReflection occurrences) (index : Fin saved.keys.length)
    (mix : Fraction.Rational) :
    entry.point (Fin.cast saved.positions_length.symm index) 1 mix =
      entry.point (Fin.cast saved.positions_length.symm
        (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index)) 0 mix :=
  (entry.target_endpoint _ mix).trans
    ((congrArg (fun value : Canonical => ReciprocalRadial.reflection value entry.reciprocal mix)
      (occurrences.cyclic_key index)).trans (entry.source_endpoint _ mix).symm)

/-- The actual closing endpoint stays at the same retained reciprocal base point throughout the comparison. -/
theorem closing_fixed (entry : ReciprocalReflection occurrences) (mix : Fraction.Rational) :
    entry.point occurrences.lastSource 1 mix = entry.base⁻¹ := by
  let lastKey : Fin saved.keys.length :=
    ⟨saved.keys.length - 1, Nat.sub_lt saved.keys_positive (by decide : 0 < 1)⟩
  have lastValue : lastKey.val + 1 = saved.keys.length :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt saved.keys_positive)
  have noSuccessor : ¬lastKey.val + 1 < saved.keys.length := Nat.not_lt_of_ge lastValue.ge
  have wrapped : Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive lastKey =
      ⟨0, saved.keys_positive⟩ :=
    Fin.Cyclic.Successor.cyclicSuccessor_of_not_lt saved.keys_positive lastKey noSuccessor
  have nextRead : Fin.cast saved.positions_length.symm
      (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive lastKey) = occurrences.firstSource :=
    (congrArg (Fin.cast saved.positions_length.symm) wrapped).trans (Fin.ext rfl)
  exact (entry.cyclic lastKey mix).trans
    ((congrArg (fun source => entry.point source 0 mix) nextRead).trans (entry.base_fixed mix))

/-- The original retained base point is nonzero by its same paid radius bound. -/
theorem base_nonzero (entry : ReciprocalReflection occurrences) : entry.base ≠ 0 := by
  have lower := entry.normalizer_spec.2.1.trans_eq entry.normalizer_spec.1
  have positive : 0 < normSq entry.base :=
    (Arithmetic.pow_pos_direct bank.radius_positive 2).trans_le lower
  intro vanished
  have zero := (congrArg normSq vanished).trans Gaussian.Norm.Basic.normSq_zero
  exact positive.ne' zero

/-- The cached reciprocal normalizer is strictly positive for the same original base. -/
theorem reciprocal_positive (entry : ReciprocalReflection occurrences) : 0 < entry.reciprocal := by
  have reciprocal : entry.reciprocal = (normSq entry.base)⁻¹ :=
    entry.reciprocal_spec.1.trans (congrArg (fun value : Fraction.Rational => value⁻¹) entry.normalizer_spec.1)
  exact (Fraction.Order.Field.inv_pos_direct (Gaussian.Norm.Basic.normSq_pos entry.base_nonzero)).trans_eq
    reciprocal.symm

/-- The retained reflection ceiling also bounds its cached reciprocal normalizer.

The radius bound and ambient quadrance bound are those already retained
by the original reflection; no new comparison budget is constructed.
-/
theorem reciprocal_le_ceiling (entry : ReciprocalReflection occurrences) : entry.reciprocal ≤ entry.ceiling := by
  let radiusSquare := bank.radius ^ 2
  let inverse := radiusSquare⁻¹
  have positive : 0 < radiusSquare := Arithmetic.pow_pos_direct bank.radius_positive 2
  have inversePositive : 0 < inverse := Fraction.Order.Field.inv_pos_direct positive
  have bounded : radiusSquare ≤ bank.ambient.normSqBound :=
    entry.normalizer_spec.2.1.trans entry.normalizer_spec.2.2
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct bounded inversePositive.le
  have cancel : inverse * radiusSquare = 1 := Fraction.Field.inv_mul_cancel radiusSquare positive.ne'
  have oneLe : (1 : Fraction.Rational) ≤ inverse * bank.ambient.normSqBound := cancel.symm.trans_le scaled
  have scaledAgain := Arithmetic.mul_le_mul_of_nonneg_left_direct oneLe inversePositive.le
  have ceilingRead : inverse * (inverse * bank.ambient.normSqBound) = entry.ceiling := by
    calc
      inverse * (inverse * bank.ambient.normSqBound) = inverse ^ 2 * bank.ambient.normSqBound := by ring1
      _ = entry.ceiling := entry.ceiling_spec.1.symm
  have inverseLe : inverse ≤ entry.ceiling :=
    (Fraction.Field.mul_one_direct inverse).symm.trans_le (scaledAgain.trans_eq ceilingRead)
  exact entry.reciprocal_spec.2.2.trans inverseLe

/-- Scale a segment floor using the same retained reciprocal normalizer.

Both original endpoints and the directed interpolation clock are kept.
The output floor reads the reflection's cached reciprocal, whose defining
equality identifies it with the inverse quadrance of the original base.
-/
theorem line_mul_inv_lower (entry : ReciprocalReflection occurrences) (source finish : Canonical)
    (time floor : Fraction.Rational) (lower : floor ≤ normSq (Affine.line source (finish - source) time)) :
    floor * entry.reciprocal ≤ normSq (Affine.line (source * entry.base⁻¹)
      (finish * entry.base⁻¹ - source * entry.base⁻¹) time) := by
  have reciprocal : entry.reciprocal = (normSq entry.base)⁻¹ :=
    entry.reciprocal_spec.1.trans (congrArg (fun value : Fraction.Rational => value⁻¹) entry.normalizer_spec.1)
  have scale : floor / normSq entry.base = floor * entry.reciprocal :=
    (Fraction.Field.div_eq_mul_inv_direct floor (normSq entry.base)).trans
      (congrArg (floor * ·) reciprocal.symm)
  exact scale.symm.trans_le
    (Affine.Segment.normSq_line_mul_inv_lower source finish entry.base entry.base_nonzero time floor lower)

/-- Normalizing the actual reflected target by its original reciprocal anchor conjugates the same normalized source.

The multiplier is the original retained base point, whose reciprocal is
this homotopy's actual fixed anchor. The same signed source occurrence and
rational path clock remain unchanged. The identity describes their complete
point programs and retains the cached reciprocal normalizer as supplied.
-/
theorem target_normalized (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (time : Fraction.Rational) :
    entry.point source time 1 * entry.base =
      Gaussian.Basic.conj ((occurrences.get source).point time * entry.base⁻¹) := by
  have reflectedBase : scale entry.reciprocal (Gaussian.Basic.conj entry.base) = entry.base⁻¹ :=
    (congrArg (fun value : Canonical => scale entry.reciprocal (Gaussian.Basic.conj value)) entry.base_eq).trans
      ((entry.target occurrences.firstSource 0).symm.trans (entry.base_fixed 1))
  have conjugatedScale : scale entry.reciprocal entry.base =
      Gaussian.Basic.conj (scale entry.reciprocal (Gaussian.Basic.conj entry.base)) := by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, Gaussian.Basic.conj, Gaussian.Scale.scale_re, Gaussian.Scale.scale_im] <;>
      ring1
  have scaledBase : scale entry.reciprocal entry.base = Gaussian.Basic.conj entry.base⁻¹ :=
    conjugatedScale.trans (congrArg Gaussian.Basic.conj reflectedBase)
  exact (congrArg (· * entry.base) (entry.target source time)).trans
    (((Gaussian.Scale.scale_mul_product entry.reciprocal
        (Gaussian.Basic.conj ((occurrences.get source).point time)) entry.base).symm.trans
      (Gaussian.Scale.scale_mul_right entry.reciprocal
        (Gaussian.Basic.conj ((occurrences.get source).point time)) entry.base)).trans
      ((congrArg (Gaussian.Basic.conj ((occurrences.get source).point time) * ·) scaledBase).trans
        (Gaussian.Basic.conj_mul ((occurrences.get source).point time) entry.base⁻¹).symm))

/-- The normalized original source anchor is exactly one at every homotopy clock. -/
theorem base_normalized (entry : ReciprocalReflection occurrences) (mix : Fraction.Rational) :
    entry.point occurrences.firstSource 0 mix * entry.base = 1 :=
  (congrArg (· * entry.base) (entry.base_fixed mix)).trans
    (Gaussian.Basic.Canonical.inv_mul_cancel entry.base entry.base_nonzero)

/-- The normalized original closing endpoint is exactly one at every homotopy clock. -/
theorem closing_normalized (entry : ReciprocalReflection occurrences) (mix : Fraction.Rational) :
    entry.point occurrences.lastSource 1 mix * entry.base = 1 :=
  (congrArg (· * entry.base) (entry.closing_fixed mix)).trans
    (Gaussian.Basic.Canonical.inv_mul_cancel entry.base entry.base_nonzero)

/-- The final row is the affine line through the same ordered reflected source keys. -/
theorem target_line (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (time : Fraction.Rational) :
    entry.point source time 1 =
      Affine.line (scale entry.reciprocal (Gaussian.Basic.conj (occurrences.get source).key.1))
        (scale entry.reciprocal (Gaussian.Basic.conj (occurrences.get source).key.2) -
          scale entry.reciprocal (Gaussian.Basic.conj (occurrences.get source).key.1)) time := by
  have sourceRead := ((occurrences.get source).point_eq time).trans
    (ReciprocalRadial.source_eq_line (occurrences.get source).key.1
      (occurrences.get source).key.2 time).symm
  exact (congrArg (fun value : Canonical => ReciprocalRadial.reflection value entry.reciprocal 1)
    sourceRead).trans (ReciprocalRadial.reflection_line_target _ _ _ _)

/-- The spatial comparison coefficient combines an actual reciprocal cache value and its reflected key. -/
@[expose] def spatialCoefficient (entry : ReciprocalReflection occurrences)
    (source : Fin saved.positions.length) (reciprocalScale : Fraction.Rational) : Fraction.Rational :=
  reciprocalScale + entry.reciprocal ^ 2 *
    normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1)

/-- Two actual source clocks share one quadratic radial-comparison coefficient.

The original reciprocal coefficient is a supplied numerical cache with
its exact scalar readback. The remaining term concerns the same signed
key and the one retained global reciprocal normalizer.
-/
theorem spatial_variation (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    {first last mix : Fraction.Rational} (firstUnit : 0 ≤ first ∧ first ≤ 1)
    (lastUnit : 0 ≤ last ∧ last ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    normSq (entry.point source first mix - entry.point source last mix) ≤
      entry.spatialCoefficient source reciprocalScale * (first - last) ^ 2 := by
  let occurrence := occurrences.get source
  let firstPoint := occurrence.point first
  let lastPoint := occurrence.point last
  let reflectedScale := entry.reciprocal ^ 2 * normSq (occurrence.key.2 - occurrence.key.1)
  have upperPositive := upper_positive occurrences source ⟨0, by constructor <;> decide⟩
  have reciprocalNonnegative : 0 ≤ reciprocalScale :=
    Eq.mpr (congrArg (fun value : Fraction.Rational => 0 ≤ value) scaleRead)
      (Arithmetic.mul_nonneg_direct
        (inverseSlope_nonnegative upperPositive.le
          (Arithmetic.pow_pos_direct bank.radius_positive 2) 1)
        (Gaussian.Norm.Basic.normSq_nonneg _))
  have reflectedNonnegative : 0 ≤ reflectedScale := Arithmetic.mul_nonneg_direct
    (Arithmetic.sq_nonneg_direct entry.reciprocal) (Gaussian.Norm.Basic.normSq_nonneg _)
  have reciprocalInSum : reciprocalScale ≤ entry.spatialCoefficient source reciprocalScale :=
    (show reciprocalScale = reciprocalScale + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct le_rfl reflectedNonnegative)
  have reflectedInSum : reflectedScale ≤ entry.spatialCoefficient source reciprocalScale :=
    (show reflectedScale = 0 + reflectedScale by ring1).trans_le
      (Arithmetic.add_le_add_direct reciprocalNonnegative le_rfl)
  have reciprocalRead := (reciprocal_variation occurrences source firstUnit lastUnit).trans_eq
    (congrArg (fun value : Fraction.Rational => value * (first - last) ^ 2) scaleRead.symm)
  have reciprocalBound := reciprocalRead.trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct reciprocalInSum
      (Arithmetic.sq_nonneg_direct (first - last)))
  have conjugateDistance : normSq (Gaussian.Basic.conj firstPoint - Gaussian.Basic.conj lastPoint) =
      normSq (firstPoint - lastPoint) :=
    (Gaussian.Norm.Basic.normSq_eq_canonical _).trans
      ((Gaussian.Basic.Canonical.normSq_conj_sub firstPoint lastPoint).trans
        (Gaussian.Norm.Basic.normSq_eq_canonical _).symm)
  have sourceDistance := (congrArg₂ (fun left right : Canonical => normSq (left - right))
    (occurrence.point_eq first) (occurrence.point_eq last)).trans
      (Affine.normSq_line_sub occurrence.key.1 (occurrence.key.2 - occurrence.key.1) first last)
  have reflectedRead :
      normSq (scale entry.reciprocal (Gaussian.Basic.conj firstPoint) -
        scale entry.reciprocal (Gaussian.Basic.conj lastPoint)) = reflectedScale * (first - last) ^ 2 :=
    (congrArg normSq (Gaussian.Scale.scale_sub entry.reciprocal
      (Gaussian.Basic.conj firstPoint) (Gaussian.Basic.conj lastPoint)).symm).trans
        ((Gaussian.Scale.normSq_scale _ _).trans
          ((congrArg (fun value : Fraction.Rational => entry.reciprocal ^ 2 * value)
            (conjugateDistance.trans sourceDistance)).trans (Fraction.Field.mul_assoc _ _ _).symm))
  have reflectedBound := reflectedRead.trans_le
    (Arithmetic.mul_le_mul_of_nonneg_right_direct reflectedInSum
      (Arithmetic.sq_nonneg_direct (first - last)))
  exact ReciprocalRadial.reflection_variation firstPoint lastPoint entry.reciprocal mix
    reciprocalBound reflectedBound mixUnit

/-- One source point has a uniform quadratic bound in two independent mixing clocks. -/
theorem mixing_variation (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    {time : Fraction.Rational} (timeUnit : 0 ≤ time ∧ time ≤ 1) (first last : Fraction.Rational) :
    normSq (entry.point source time first - entry.point source time last) ≤
      (4 * entry.ceiling) * (first - last) ^ 2 := by
  let inverse := ((occurrences.get source).point time)⁻¹
  let reflected := scale entry.reciprocal (Gaussian.Basic.conj ((occurrences.get source).point time))
  have sourceBound : normSq inverse ≤ entry.ceiling :=
    (congrArg normSq (entry.source source time)).symm.trans_le
      (entry.bounds source timeUnit (by constructor <;> decide)).2
  have targetBound : normSq reflected ≤ entry.ceiling :=
    (congrArg normSq (entry.target source time)).symm.trans_le
      (entry.bounds source timeUnit (by constructor <;> decide)).2
  have directionBound : normSq (reflected - inverse) ≤ 4 * entry.ceiling :=
    (Gaussian.Norm.Bounds.normSq_sub_le_two reflected inverse).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct targetBound sourceBound)
        (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 2) (by decide))).trans_eq (by ring1))
  exact (Affine.normSq_line_sub inverse (reflected - inverse) first last).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_right_direct directionBound
      (Arithmetic.sq_nonneg_direct (first - last)))

/-- Independent source and mixing clocks have one explicit two-coordinate comparison bound. -/
theorem variation (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    {first last mix otherMix : Fraction.Rational} (firstUnit : 0 ≤ first ∧ first ≤ 1)
    (lastUnit : 0 ≤ last ∧ last ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    normSq (entry.point source first mix - entry.point source last otherMix) ≤
      2 * (entry.spatialCoefficient source reciprocalScale * (first - last) ^ 2 +
        (4 * entry.ceiling) * (mix - otherMix) ^ 2) :=
  (Gaussian.Norm.Bounds.normSq_sub_le_via (entry.point source first mix)
    (entry.point source last mix) (entry.point source last otherMix)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct
          (entry.spatial_variation source reciprocalScale scaleRead firstUnit lastUnit mixUnit)
          (entry.mixing_variation source lastUnit mix otherMix))
        (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 2) (by decide)))

/-- Retain actual source and inverse values before querying their same radial comparison column.

The supplied inverse is stored directly. Only the reflected endpoint and
direction are computed; the same global normalizer is read as a value.
The subtype retains both the actual source readback and unchanged inverse.
-/
def prepareColumn (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (time : Subdivision.Endpoint) (sourcePoint inverse : Canonical)
    (source_eq : sourcePoint = (occurrences.get source).point time.parameter)
    (inverse_eq : inverse = sourcePoint⁻¹) :
    {column : ReciprocalRadial.Reflection sourcePoint entry.reciprocal //
      sourcePoint = (occurrences.get source).point time.parameter ∧ column.1.val = inverse} :=
  ⟨ReciprocalRadial.Reflection.ofInverse sourcePoint inverse inverse_eq entry.reciprocal, source_eq,
    ReciprocalRadial.Reflection.ofInverse_source sourcePoint inverse inverse_eq entry.reciprocal⟩

/-- A retained column evaluates the same original occurrence without another inverse query. -/
theorem column_point (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (time : Subdivision.Endpoint) {sourcePoint inverse : Canonical}
    (column : {actual : ReciprocalRadial.Reflection sourcePoint entry.reciprocal //
      sourcePoint = (occurrences.get source).point time.parameter ∧ actual.1.val = inverse})
    (mix : Fraction.Rational) : column.val.point mix = entry.point source time.parameter mix :=
  (column.val.point_eq mix).trans
    (congrArg (fun value : Canonical => ReciprocalRadial.reflection value entry.reciprocal mix) column.property.1)

/-- The complete cached source column inherits the same original rectangle bounds. -/
theorem column_bounds (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (time : Subdivision.Endpoint) {sourcePoint inverse : Canonical}
    (column : {actual : ReciprocalRadial.Reflection sourcePoint entry.reciprocal //
      sourcePoint = (occurrences.get source).point time.parameter ∧ actual.1.val = inverse})
    {mix : Fraction.Rational} (unit : 0 ≤ mix ∧ mix ≤ 1) :
    entry.floor ≤ normSq (column.val.point mix) ∧ normSq (column.val.point mix) ≤ entry.ceiling := by
  have reading := congrArg normSq (entry.column_point source time column mix)
  have original := entry.bounds source time.inside unit
  exact ⟨original.1.trans_eq reading.symm, reading.trans_le original.2⟩

/-- The actual retained reciprocal coefficient and reflected key give a nonnegative spatial allowance. -/
theorem spatialCoefficient_nonnegative (entry : ReciprocalReflection occurrences)
    (source : Fin saved.positions.length) (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1)) :
    0 ≤ entry.spatialCoefficient source reciprocalScale := by
  have upperPositive := upper_positive occurrences source ⟨0, by constructor <;> decide⟩
  have reciprocalNonnegative : 0 ≤ reciprocalScale :=
    Eq.mpr (congrArg (fun value : Fraction.Rational => 0 ≤ value) scaleRead)
      (Arithmetic.mul_nonneg_direct
        (inverseSlope_nonnegative upperPositive.le (Arithmetic.pow_pos_direct bank.radius_positive 2) 1)
        (Gaussian.Norm.Basic.normSq_nonneg _))
  have reflectedNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.sq_nonneg_direct entry.reciprocal) (Gaussian.Norm.Basic.normSq_nonneg
      ((occurrences.get source).key.2 - (occurrences.get source).key.1))
  exact (Fraction.Field.zero_add 0).symm.trans_le
    (Arithmetic.add_le_add_direct reciprocalNonnegative reflectedNonnegative)

/-- One retained coefficient pays both actual radial-comparison clock directions. -/
@[expose] def clockCoefficient (entry : ReciprocalReflection occurrences)
    (source : Fin saved.positions.length) (reciprocalScale : Fraction.Rational) : Fraction.Rational :=
  2 * (entry.spatialCoefficient source reciprocalScale + 4 * entry.ceiling)

/-- Prepare one original scalar budget from the same retained positive reflection floor and ceiling. -/
def prepareBudget (entry : ReciprocalReflection occurrences) (parameterDegree : Nat.Positive.RootDegree) :
    Preparation.Budget entry.floor entry.ceiling parameterDegree :=
  Preparation.Budget.ofBounds entry.floor entry.floor_spec.2 entry.ceiling entry.ceiling_spec.2 parameterDegree

/-- Pay one finite two-clock request without changing the original reciprocal or chord requests.

The scalar coefficient is computed once from its supplied original
reciprocal cache and the same global reflection values. The budget is an
actual retained value; this operation neither casts nor rebuilds it.
-/
def prepareClocks (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    {degree : Nat.Positive.RootDegree} (budget : Preparation.Budget entry.floor entry.ceiling degree)
    (initial : Nat) : Search.Selection (entry.clockCoefficient source reciprocalScale) initial budget.bound := by
  let spatial := entry.spatialCoefficient source reciprocalScale
  let coefficient := 2 * (spatial + 4 * entry.ceiling)
  have reflectedNonnegative := Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)).le entry.ceiling_spec.2.le
  have sumNonnegative : 0 ≤ spatial + 4 * entry.ceiling :=
    (Fraction.Field.zero_add 0).symm.trans_le
      (Arithmetic.add_le_add_direct (entry.spatialCoefficient_nonnegative source reciprocalScale scaleRead)
        reflectedNonnegative)
  have coefficientNonnegative := Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide)).le sumNonnegative
  exact Search.Selection.build coefficient coefficientNonnegative initial budget.bound budget.bound_positive

/-- Two retained points in one actual radial clock cell pay the same original scalar budget margin. -/
theorem cell_small (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    {degree : Nat.Positive.RootDegree} (budget : Preparation.Budget entry.floor entry.ceiling degree)
    {initial : Nat} (clocks : Search.Selection (entry.clockCoefficient source reciprocalScale) initial budget.bound)
    (depth : Nat) (later : clocks.stage ≤ depth) (timeEdge mixEdge : Subdivision.ParameterEdge)
    (timeMember : timeEdge ∈ Subdivision.dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (mixMember : mixEdge ∈ Subdivision.dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (time otherTime mix otherMix : Subdivision.Endpoint)
    (timeInside : timeEdge.left.parameter ≤ time.parameter ∧ time.parameter ≤ timeEdge.right.parameter)
    (otherTimeInside : timeEdge.left.parameter ≤ otherTime.parameter ∧ otherTime.parameter ≤ timeEdge.right.parameter)
    (mixInside : mixEdge.left.parameter ≤ mix.parameter ∧ mix.parameter ≤ mixEdge.right.parameter)
    (otherMixInside : mixEdge.left.parameter ≤ otherMix.parameter ∧ otherMix.parameter ≤ mixEdge.right.parameter) :
    normSq (entry.point source time.parameter mix.parameter -
      entry.point source otherTime.parameter otherMix.parameter) < budget.bound := by
  have variation := entry.variation source reciprocalScale scaleRead
    (first := time.parameter) (last := otherTime.parameter)
    (mix := mix.parameter) (otherMix := otherMix.parameter) time.inside otherTime.inside mix.inside
  have timeGap := (timeEdge.squared_between_le time.parameter otherTime.parameter
    timeInside otherTimeInside).trans_eq
      ((Subdivision.dyadicEdges_displacement depth
        (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ⟨1, by constructor <;> decide⟩ timeMember).trans
          (congrArg (fun value : Fraction.Rational => quarterRadius value depth)
            (show ((0 : Fraction.Rational) - 1) ^ 2 = 1 by decide)))
  have mixGap := (mixEdge.squared_between_le mix.parameter otherMix.parameter
    mixInside otherMixInside).trans_eq
      ((Subdivision.dyadicEdges_displacement depth
        (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ⟨1, by constructor <;> decide⟩ mixMember).trans
          (congrArg (fun value : Fraction.Rational => quarterRadius value depth)
            (show ((0 : Fraction.Rational) - 1) ^ 2 = 1 by decide)))
  have spatialNonnegative := entry.spatialCoefficient_nonnegative source reciprocalScale scaleRead
  have mixingNonnegative := Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)).le entry.ceiling_spec.2.le
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct timeGap spatialNonnegative)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct mixGap mixingNonnegative))
    (Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide)).le
  have scalar : 2 * (entry.spatialCoefficient source reciprocalScale * quarterRadius 1 depth +
      (4 * entry.ceiling) * quarterRadius 1 depth) =
      quarterRadius (entry.clockCoefficient source reciprocalScale) depth := by
    simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow, clockCoefficient]
    ring1
  exact (variation.trans (paid.trans_eq scalar)).trans_lt (clocks.later_accurate later)

end ReciprocalReflection

end ReciprocalReflectionBounds

/-- The actual reciprocal-key variation coefficient, reciprocal floor and one retained dyadic search.

Both scalar caches are values. The existing Selection pays a quarter of
that same reciprocal floor, retaining its original start, finite fuel,
returned stage and attained allowance without another search owner.
-/
@[expose] def ReciprocalChordSampling (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length)
    (lower upper : Fraction.Rational) (initial : Nat) :=
  (scale : {value : Fraction.Rational // value = inverseSlope upper lower 1 *
    normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1)}) ×
    (floor : {value : Fraction.Rational // value = upper⁻¹}) ×
      Search.Selection scale.val initial (floor.val / 4)

/-- Pay an off-zero reciprocal arc-to-chord comparison from the same actual key and retained grid scalars.

The original boundary lower and ambient upper readbacks give positive
bounds internally. One existing geometric search chooses the finite
dyadic floor; no closeness, nonzero or homotopy certificate is requested.
-/
def prepareReciprocalChordSampling (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length)
    (lower upper : Fraction.Rational) (lower_eq : lower = bank.radius ^ 2)
    (upper_eq : upper = bank.ambient.normSqBound) (initial : Nat) :
    ReciprocalChordSampling occurrences source lower upper initial := by
  let occurrence := occurrences.get source
  let scale := inverseSlope upper lower 1 * normSq (occurrence.key.2 - occurrence.key.1)
  let floor := upper⁻¹
  have lowerPositive : 0 < lower := Eq.mpr (congrArg (fun value : Fraction.Rational => 0 < value) lower_eq)
    (Order.Arithmetic.pow_pos_direct bank.radius_positive 2)
  have upperPositive : 0 < upper := Eq.mpr (congrArg (fun value : Fraction.Rational => 0 < value) upper_eq)
    (upper_positive occurrences source ⟨0, by constructor <;> decide⟩)
  have nonnegative := Order.Arithmetic.mul_nonneg_direct
    (inverseSlope_nonnegative upperPositive.le lowerPositive 1)
    (Gaussian.Norm.Basic.normSq_nonneg (occurrence.key.2 - occurrence.key.1))
  have positive : 0 < floor / 4 := Fraction.Order.Field.div_pos_direct
    (Fraction.Order.Field.inv_pos_direct upperPositive)
    (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide))
  let selection := Search.Selection.build scale nonnegative initial (floor / 4) positive
  exact ⟨⟨scale, rfl⟩, ⟨floor, rfl⟩, selection⟩

namespace ReciprocalChordSampling

variable {occurrences : saved.SourceOccurrences} {source : Fin saved.positions.length}
  {lower upper : Fraction.Rational} {initial : Nat}

/-- Read the same retained reciprocal variation coefficient and its scalar identity. -/
@[expose] def scale (sampling : ReciprocalChordSampling occurrences source lower upper initial) :
    {value : Fraction.Rational // value = inverseSlope upper lower 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1)} := sampling.1

/-- Read the same retained reciprocal quadrance floor and its scalar identity. -/
@[expose] def floor (sampling : ReciprocalChordSampling occurrences source lower upper initial) :
    {value : Fraction.Rational // value = upper⁻¹} := sampling.2.1

/-- Read the original finite search paid against the actual cached scale and floor. -/
@[expose] def selection (sampling : ReciprocalChordSampling occurrences source lower upper initial) :
    Search.Selection sampling.scale.val initial (sampling.floor.val / 4) := sampling.2.2

open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

/-- The retained coefficient bounds two actual reciprocal readings on their same signed source. -/
private theorem parameter_variation (sampling : ReciprocalChordSampling occurrences source lower upper initial)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    {first last : Fraction.Rational} (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1) :
    normSq (((occurrences.get source).point first)⁻¹ - ((occurrences.get source).point last)⁻¹) ≤
      sampling.scale.val * (first - last) ^ 2 := by
  have scaleRead := sampling.scale.property.trans
    (congrArg (fun value : Fraction.Rational => value *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
      (congrArg₂ (fun ceiling floor : Fraction.Rational => inverseSlope ceiling floor 1) upper_eq lower_eq))
  exact (reciprocal_variation occurrences source firstUnit lastUnit).trans_eq
    (congrArg (fun value : Fraction.Rational => value * (first - last) ^ 2) scaleRead.symm)

/-- Two independent spatial clocks on one true reciprocal subarc share its retained quadratic coefficient. -/
private theorem arc_variation (sampling : ReciprocalChordSampling occurrences source lower upper initial)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (edge : Subdivision.ParameterEdge) (first last : Fraction.Rational)
    (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1) :
    normSq (((occurrences.get source).point (edge.interpolate first firstUnit).parameter)⁻¹ -
        ((occurrences.get source).point (edge.interpolate last lastUnit).parameter)⁻¹) ≤
      (sampling.scale.val * (edge.left.parameter - edge.right.parameter) ^ 2) * (first - last) ^ 2 := by
  have moved := sampling.parameter_variation lower_eq upper_eq
    (edge.interpolate first firstUnit).inside (edge.interpolate last lastUnit).inside
  have distanceRead := congrArg (fun value : Fraction.Rational => value ^ 2)
    (edge.interpolate_difference first last firstUnit lastUnit)
  have scalar : ((edge.right.parameter - edge.left.parameter) * (first - last)) ^ 2 =
      (edge.left.parameter - edge.right.parameter) ^ 2 * (first - last) ^ 2 := by ring1
  have paid := moved.trans_eq
    (congrArg (fun value : Fraction.Rational => sampling.scale.val * value) (distanceRead.trans scalar))
  exact paid.trans_eq (by ring1)

/-- The same retained coefficient bounds the reciprocal endpoint displacement in either orientation. -/
private theorem endpoint_variation (sampling : ReciprocalChordSampling occurrences source lower upper initial)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (edge : Subdivision.ParameterEdge) :
    normSq (((occurrences.get source).point edge.left.parameter)⁻¹ -
        ((occurrences.get source).point edge.right.parameter)⁻¹) ≤
      sampling.scale.val * (edge.left.parameter - edge.right.parameter) ^ 2 :=
  sampling.parameter_variation lower_eq upper_eq edge.left.inside edge.right.inside

/-- A fixed unit homotopy clock preserves the same spatial coefficient on the arc/chord pair. -/
private theorem spatial_variation (sampling : ReciprocalChordSampling occurrences source lower upper initial)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (edge : Subdivision.ParameterEdge) (first last mix : Fraction.Rational)
    (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1)
    (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    normSq ((occurrences.get source).reciprocalChord edge first mix -
      (occurrences.get source).reciprocalChord edge last mix) ≤
      (sampling.scale.val * (edge.left.parameter - edge.right.parameter) ^ 2) * (first - last) ^ 2 := by
  let occurrence := occurrences.get source
  let left := (occurrence.point edge.left.parameter)⁻¹
  let right := (occurrence.point edge.right.parameter)⁻¹
  let firstActual := (occurrence.point (edge.interpolate first firstUnit).parameter)⁻¹
  let lastActual := (occurrence.point (edge.interpolate last lastUnit).parameter)⁻¹
  let firstChord := Affine.line left (right - left) first
  let lastChord := Affine.line left (right - left) last
  have arc := sampling.arc_variation lower_eq upper_eq edge first last firstUnit lastUnit
  have endpoints := (Gaussian.Norm.Bounds.normSq_sub_symm right left).trans_le
    (sampling.endpoint_variation lower_eq upper_eq edge)
  have chord := (Affine.normSq_line_sub left (right - left) first last).trans_le
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct endpoints
      (Order.Arithmetic.sq_nonneg_direct (first - last)))
  have compared := Affine.Segment.normSq_line_sub_line_le_of_endpoint_bounds
    firstActual firstChord lastActual lastChord arc chord mixUnit
  have read := congrArg₂ (fun left right : Canonical => normSq (left - right))
    (occurrence.reciprocalChord_eq edge first firstUnit mix)
    (occurrence.reciprocalChord_eq edge last lastUnit mix)
  exact read.trans_le compared

/-- One true reciprocal point and its endpoint-chord point have distance at most four original subedge variations. -/
private theorem curve_chord_distance (sampling : ReciprocalChordSampling occurrences source lower upper initial)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (edge : Subdivision.ParameterEdge) (ordered : edge.left.parameter ≤ edge.right.parameter)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    normSq (Affine.line ((occurrences.get source).point edge.left.parameter)⁻¹
        (((occurrences.get source).point edge.right.parameter)⁻¹ -
          ((occurrences.get source).point edge.left.parameter)⁻¹) time -
      ((occurrences.get source).point (edge.interpolate time unit).parameter)⁻¹) ≤
      4 * (sampling.scale.val * (edge.left.parameter - edge.right.parameter) ^ 2) := by
  let occurrence := occurrences.get source
  let left := (occurrence.point edge.left.parameter)⁻¹
  let right := (occurrence.point edge.right.parameter)⁻¹
  let actual := (occurrence.point (edge.interpolate time unit).parameter)⁻¹
  let chord := Affine.line left (right - left) time
  let coefficient := sampling.scale.val * (edge.left.parameter - edge.right.parameter) ^ 2
  have between := edge.interpolate_between ordered time unit
  have distance := edge.squared_displacement_le (edge.interpolate time unit).parameter between.1 between.2
  have curve := (sampling.parameter_variation lower_eq upper_eq edge.left.inside
    (edge.interpolate time unit).inside).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct distance sampling.selection.scaleNonnegative)
  have chordClose := (Affine.Segment.normSq_source_sub_line_le left right unit).trans
    (sampling.endpoint_variation lower_eq upper_eq edge)
  have chordReverse := (Gaussian.Norm.Bounds.normSq_sub_symm chord left).trans_le chordClose
  have upper := (Gaussian.Norm.Bounds.normSq_sub_le_via chord left actual).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct chordReverse curve)
      (show (0 : Fraction.Rational) ≤ 2 by decide))
  exact upper.trans_eq (show 2 * (coefficient + coefficient) = 4 * coefficient by ring1)

/-- Independent homotopy clocks retain four times the original subedge coefficient at a fixed spatial clock. -/
private theorem mix_variation (sampling : ReciprocalChordSampling occurrences source lower upper initial)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (edge : Subdivision.ParameterEdge) (ordered : edge.left.parameter ≤ edge.right.parameter)
    (time mix otherMix : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    normSq ((occurrences.get source).reciprocalChord edge time mix -
      (occurrences.get source).reciprocalChord edge time otherMix) ≤
      (4 * (sampling.scale.val * (edge.left.parameter - edge.right.parameter) ^ 2)) * (mix - otherMix) ^ 2 := by
  let occurrence := occurrences.get source
  let actual := (occurrence.point (edge.interpolate time unit).parameter)⁻¹
  let chord := Affine.line (occurrence.point edge.left.parameter)⁻¹
    ((occurrence.point edge.right.parameter)⁻¹ - (occurrence.point edge.left.parameter)⁻¹) time
  have gap := sampling.curve_chord_distance lower_eq upper_eq edge ordered time unit
  have moved := (Affine.normSq_line_sub actual (chord - actual) mix otherMix).trans_le
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct gap
      (Order.Arithmetic.sq_nonneg_direct (mix - otherMix)))
  have read := congrArg₂ (fun left right : Canonical => normSq (left - right))
    (occurrence.reciprocalChord_eq edge time unit mix)
    (occurrence.reciprocalChord_eq edge time unit otherMix)
  exact read.trans_le moved

/-- Both independent clocks of the actual reciprocal arc/chord homotopy obey explicit quadratic bounds.

The original dyadic edge supplies its ordered endpoint clocks. The
retained source coefficient C gives D=C*(left-right)^2 on that same edge.
Spatial displacement costs 2D and homotopy displacement costs 8D. No
observation, spatial or homotopy clock is identified with another.
-/
theorem two_clock_variation (sampling : ReciprocalChordSampling occurrences source lower upper initial)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (depth : Nat) (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (time otherTime mix otherMix : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1) (otherUnit : 0 ≤ otherTime ∧ otherTime ≤ 1)
    (_mixUnit : 0 ≤ mix ∧ mix ≤ 1) (otherMixUnit : 0 ≤ otherMix ∧ otherMix ≤ 1) :
    normSq ((occurrences.get source).reciprocalChord edge time mix -
      (occurrences.get source).reciprocalChord edge otherTime otherMix) ≤
      2 * (sampling.scale.val * (edge.left.parameter - edge.right.parameter) ^ 2) * (time - otherTime) ^ 2 +
        8 * (sampling.scale.val * (edge.left.parameter - edge.right.parameter) ^ 2) * (mix - otherMix) ^ 2 := by
  let occurrence := occurrences.get source
  let first := occurrence.reciprocalChord edge time mix
  let middle := occurrence.reciprocalChord edge time otherMix
  let last := occurrence.reciprocalChord edge otherTime otherMix
  let coefficient := sampling.scale.val * (edge.left.parameter - edge.right.parameter) ^ 2
  have ordered := (Subdivision.dyadicEdges_between depth
    (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ⟨1, by constructor <;> decide⟩ (by decide) member).2.1
  have mixed := sampling.mix_variation lower_eq upper_eq edge ordered time mix otherMix unit
  have spatial := sampling.spatial_variation lower_eq upper_eq edge time otherTime otherMix unit otherUnit otherMixUnit
  have via := (Gaussian.Norm.Bounds.normSq_sub_le_via first middle last).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct mixed spatial)
      (show (0 : Fraction.Rational) ≤ 2 by decide))
  exact via.trans_eq (show
    2 * (4 * coefficient * (mix - otherMix) ^ 2 + coefficient * (time - otherTime) ^ 2) =
      2 * coefficient * (time - otherTime) ^ 2 + 8 * coefficient * (mix - otherMix) ^ 2 by ring1)

/-- One common power-root budget and one finite two-clock payment on the same reciprocal homotopy.

The budget retains a quarter of the original sampling floor and the
original reciprocal ceiling. The same search begins at the retained
off-zero stage and pays both spatial clock directions, including diagonals.
-/
@[expose] def HomotopyPayment
    (sampling : ReciprocalChordSampling occurrences source lower upper initial)
    (parameterDegree : Nat.Positive.RootDegree) : Type :=
  (budget : Preparation.Budget (sampling.floor.val / 4) lower⁻¹ parameterDegree) ×
    Search.Selection (10 * sampling.scale.val) sampling.selection.stage budget.bound

/-- Prepare one scalar budget and one common finite clock depth from the original reciprocal sampling.

The actual sampling floor supplies its positive budget floor. The
original radius identity supplies the reciprocal ceiling. The original
Budget and Selection constructors each run once on these retained values.
-/
def prepareHomotopyPayment (sampling : ReciprocalChordSampling occurrences source lower upper initial)
    (lower_eq : lower = bank.radius ^ 2) (parameterDegree : Nat.Positive.RootDegree) :
    HomotopyPayment sampling parameterDegree := by
  have lowerPositive : 0 < lower := Eq.mpr (congrArg (fun value : Fraction.Rational => 0 < value) lower_eq)
    (Order.Arithmetic.pow_pos_direct bank.radius_positive 2)
  let budget := Preparation.Budget.ofBounds (sampling.floor.val / 4) sampling.selection.targetPositive
    lower⁻¹ (Fraction.Order.Field.inv_pos_direct lowerPositive) parameterDegree
  have coefficientNonnegative := Order.Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 10) (by decide)).le sampling.selection.scaleNonnegative
  let clocks := Search.Selection.build (10 * sampling.scale.val) coefficientNonnegative
    sampling.selection.stage budget.bound budget.bound_positive
  exact ⟨budget, clocks⟩

namespace HomotopyPayment

variable {sampling : ReciprocalChordSampling occurrences source lower upper initial}
  {parameterDegree : Nat.Positive.RootDegree}

/-- Read the same retained common scalar root-preparation budget. -/
@[expose] def budget (payment : HomotopyPayment sampling parameterDegree) :
    Preparation.Budget (sampling.floor.val / 4) lower⁻¹ parameterDegree := payment.1

/-- Read the same finite search that pays both clock directions below the retained budget margin. -/
@[expose] def clocks (payment : HomotopyPayment sampling parameterDegree) :
    Search.Selection (10 * sampling.scale.val) sampling.selection.stage payment.budget.bound := payment.2

/-- An original unit-interval dyadic edge has its exact retained quarter-radius displacement. -/
private theorem dyadic_gap (depth : Nat) (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    (edge.left.parameter - edge.right.parameter) ^ 2 = quarterRadius 1 depth :=
  (Subdivision.dyadicEdges_displacement depth
    (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ⟨1, by constructor <;> decide⟩ member).trans
      (congrArg (fun value : Fraction.Rational => quarterRadius value depth)
        (show ((0 : Fraction.Rational) - 1) ^ 2 = 1 by decide))

/-- The two retained quadratic clock terms share one explicit ten-fold allowance. -/
private theorem weighted_clock_bound {coefficient gap spatial mixing : Fraction.Rational}
    (nonnegative : 0 ≤ coefficient) (gapNonnegative : 0 ≤ gap) (gapSmall : gap ≤ 1) (depth : Nat)
    (spatialSmall : spatial ≤ quarterRadius 1 depth) (mixingSmall : mixing ≤ quarterRadius 1 depth) :
    2 * (coefficient * gap) * spatial + 8 * (coefficient * gap) * mixing ≤
      quarterRadius (10 * coefficient) depth := by
  have productNonnegative := Order.Arithmetic.mul_nonneg_direct nonnegative gapNonnegative
  have productBound : coefficient * gap ≤ coefficient :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct gapSmall nonnegative).trans_eq
      (Fraction.Field.mul_one_direct coefficient)
  have quarterNonnegative := quarterRadius_nonneg (show (0 : Fraction.Rational) ≤ 1 by decide) depth
  have timePaid := (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    spatialSmall productNonnegative).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct productBound quarterNonnegative)
  have mixPaid := (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    mixingSmall productNonnegative).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct productBound quarterNonnegative)
  have weighted := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct timePaid
      (show (0 : Fraction.Rational) ≤ 2 by decide))
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct mixPaid
      (show (0 : Fraction.Rational) ≤ 8 by decide))
  have leftRead : 2 * (coefficient * gap) * spatial + 8 * (coefficient * gap) * mixing =
      2 * ((coefficient * gap) * spatial) + 8 * ((coefficient * gap) * mixing) := by ring1
  have rightRead : 2 * (coefficient * quarterRadius 1 depth) + 8 * (coefficient * quarterRadius 1 depth) =
      quarterRadius (10 * coefficient) depth := by
    simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]
    ring1
  exact leftRead.trans_le (weighted.trans_eq rightRead)

/-- Two clock points in one paid dyadic rectangle have displacement below the same common root margin.

The spatial and homotopy clocks are independent. Each belongs to its
original clock-edge interval, so this includes both diagonals as well as
the four sides. The underlying reciprocal key edge and all its endpoints
remain the same original occurrences throughout.
-/
theorem cell_small (payment : HomotopyPayment sampling parameterDegree)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (baseDepth : Nat) (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.dyadicEdges baseDepth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (clockDepth : Nat) (later : payment.clocks.stage ≤ clockDepth)
    (timeEdge mixEdge : Subdivision.ParameterEdge)
    (timeMember : timeEdge ∈ Subdivision.dyadicEdges clockDepth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (mixMember : mixEdge ∈ Subdivision.dyadicEdges clockDepth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (time otherTime mix otherMix : Subdivision.Endpoint)
    (timeInside : timeEdge.left.parameter ≤ time.parameter ∧ time.parameter ≤ timeEdge.right.parameter)
    (otherTimeInside : timeEdge.left.parameter ≤ otherTime.parameter ∧ otherTime.parameter ≤ timeEdge.right.parameter)
    (mixInside : mixEdge.left.parameter ≤ mix.parameter ∧ mix.parameter ≤ mixEdge.right.parameter)
    (otherMixInside : mixEdge.left.parameter ≤ otherMix.parameter ∧ otherMix.parameter ≤ mixEdge.right.parameter) :
    normSq ((occurrences.get source).reciprocalChord edge time.parameter mix.parameter -
      (occurrences.get source).reciprocalChord edge otherTime.parameter otherMix.parameter) <
        payment.budget.bound := by
  have variation := sampling.two_clock_variation lower_eq upper_eq baseDepth edge member
    time.parameter otherTime.parameter mix.parameter otherMix.parameter
    time.inside otherTime.inside mix.inside otherMix.inside
  have baseGap := (dyadic_gap baseDepth edge member).trans_le
    (quarterRadius_le_scale (show (0 : Fraction.Rational) ≤ 1 by decide) baseDepth)
  have timeGap := (timeEdge.squared_between_le time.parameter otherTime.parameter timeInside otherTimeInside).trans_eq
    (dyadic_gap clockDepth timeEdge timeMember)
  have mixGap := (mixEdge.squared_between_le mix.parameter otherMix.parameter mixInside otherMixInside).trans_eq
    (dyadic_gap clockDepth mixEdge mixMember)
  have uniform := weighted_clock_bound sampling.selection.scaleNonnegative
    (Order.Arithmetic.sq_nonneg_direct (edge.left.parameter - edge.right.parameter))
    baseGap clockDepth timeGap mixGap
  exact (variation.trans uniform).trans_lt (payment.clocks.later_accurate later)

end HomotopyPayment

end ReciprocalChordSampling

/-- Every sufficiently refined actual reciprocal subarc and its endpoint chord share one off-zero homotopy band.

The same original dyadic edge fixes both spatial endpoints. Every spatial
and homotopy clock lies in the unit interval. The paid finite search
bounds the complete straight homotopy below by a quarter of the original
reciprocal floor and above by the original reciprocal radius-square ceiling.
No equality of the reciprocal curve with its chord is asserted.
-/
theorem reciprocal_chord_homotopy_bounds (occurrences : saved.SourceOccurrences)
    (source : Fin saved.positions.length) (lower upper : Fraction.Rational)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    {initial : Nat} (sampling : ReciprocalChordSampling occurrences source lower upper initial)
    (depth : Nat) (later : sampling.selection.stage ≤ depth)
    (edge : ClearSheetContinuation.Subdivision.ParameterEdge)
    (member : edge ∈ ClearSheetContinuation.Subdivision.dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (time mix : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) (mixUnit : 0 ≤ mix ∧ mix ≤ 1) :
    sampling.floor.val / 4 ≤ normSq ((occurrences.get source).reciprocalChord edge time mix) ∧
      normSq ((occurrences.get source).reciprocalChord edge time mix) ≤ lower⁻¹ := by
  let occurrence := occurrences.get source
  let interpolated := edge.interpolate time unit
  let first := (occurrence.point edge.left.parameter)⁻¹
  let last := (occurrence.point edge.right.parameter)⁻¹
  let actual := (occurrence.point interpolated.parameter)⁻¹
  let chord := Affine.line first (last - first) time
  let homotopy := Affine.line actual (chord - actual) mix
  let displacement := (edge.left.parameter - edge.right.parameter) ^ 2
  have ordered := (ClearSheetContinuation.Subdivision.dyadicEdges_between depth
    (⟨0, by constructor <;> decide⟩ : ClearSheetContinuation.Subdivision.Endpoint)
    ⟨1, by constructor <;> decide⟩ (by decide) member).2.1
  have between := edge.interpolate_between ordered time unit
  have subDistance := edge.squared_displacement_le interpolated.parameter between.1 between.2
  have scaleRead := sampling.scale.property.trans
    (congrArg (fun value : Fraction.Rational => value * normSq (occurrence.key.2 - occurrence.key.1))
      (congrArg₂ (fun ceiling floor : Fraction.Rational => inverseSlope ceiling floor 1) upper_eq lower_eq))
  have curveVariation := (reciprocal_variation occurrences source edge.left.inside interpolated.inside).trans_eq
    (congrArg (fun value : Fraction.Rational => value * (edge.left.parameter - interpolated.parameter) ^ 2)
      scaleRead.symm)
  have curveClose : normSq (first - actual) ≤ sampling.scale.val * displacement :=
    curveVariation.trans (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct subDistance
      sampling.selection.scaleNonnegative)
  have endpointVariation := (reciprocal_variation occurrences source edge.left.inside edge.right.inside).trans_eq
    (congrArg (fun value : Fraction.Rational => value * displacement) scaleRead.symm)
  have chordClose : normSq (first - chord) ≤ sampling.scale.val * displacement :=
    (Affine.Segment.normSq_source_sub_line_le first last unit).trans endpointVariation
  have convex := Affine.Segment.normSq_line_sub_line_le_of_endpoint_bounds first first actual chord
    curveClose chordClose mixUnit
  have constantRead := congrArg (fun value : Canonical => normSq (value - homotopy))
    (Affine.Segment.line_self first mix)
  have centered := constantRead.symm.trans_le convex
  have actualRead := congrArg (fun value : Canonical => normSq (first - value))
    (occurrence.reciprocalChord_eq edge time unit mix)
  have close := actualRead.trans_le centered
  have displacementRead := ClearSheetContinuation.Subdivision.dyadicEdges_displacement depth
    (⟨0, by constructor <;> decide⟩ : ClearSheetContinuation.Subdivision.Endpoint)
    ⟨1, by constructor <;> decide⟩ member
  have unitDistance : ((0 : Fraction.Rational) - 1) ^ 2 = 1 := by decide
  have distanceRead := displacementRead.trans
    (congrArg (fun value : Fraction.Rational => quarterRadius value depth) unitDistance)
  have paidRead : sampling.scale.val * displacement = quarterRadius sampling.scale.val depth := by
    exact (congrArg (fun value : Fraction.Rational => sampling.scale.val * value) distanceRead).trans (by
      simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow, Fraction.one_mul]
      rfl)
  have paid := paidRead.trans_lt (sampling.selection.later_accurate later)
  have firstLower : sampling.floor.val ≤ normSq first :=
    (sampling.floor.property.trans (congrArg (fun value : Fraction.Rational => value⁻¹) upper_eq)).trans_le
      (reciprocal_lower occurrences source edge.left.inside)
  have positiveLower := Affine.Segment.normSq_line_lower_of_close first
    (occurrence.reciprocalChord edge time mix) firstLower (close.trans_lt paid).le
    (show (0 : Fraction.Rational) ≤ 1 ∧ 1 ≤ 1 by constructor <;> decide)
  have lowerRead := congrArg normSq (Affine.line_one first (occurrence.reciprocalChord edge time mix))
  have ceilingRead := congrArg (fun value : Fraction.Rational => value⁻¹) lower_eq
  have firstUpper := (reciprocal_upper occurrences source edge.left.inside).trans_eq ceilingRead.symm
  have lastUpper := (reciprocal_upper occurrences source edge.right.inside).trans_eq ceilingRead.symm
  have actualUpper := (reciprocal_upper occurrences source interpolated.inside).trans_eq ceilingRead.symm
  have chordUpper := Affine.Segment.normSq_line_le_of_endpoint_bounds first last firstUpper lastUpper unit
  have homotopyUpper := Affine.Segment.normSq_line_le_of_endpoint_bounds actual chord actualUpper chordUpper mixUnit
  have normRead := congrArg normSq (occurrence.reciprocalChord_eq edge time unit mix)
  exact ⟨positiveLower.trans_eq lowerRead, normRead.trans_le homotopyUpper⟩

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
