module

public import Purelib.Curves.Hyperelliptic.Charts.Infinity
import Purelib.Roots.SquareRoot.Continuation.SquareRootSheets
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Rational.SquareRoot.Radius.Dyadic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedExteriorReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRootNames
import Purelib.Curves.Hyperelliptic.Differentials.PreparedModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Approximation.InverseModelOverlap
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalPrimitives
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInverseModelOverlap
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPathSamples
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Curves.Hyperelliptic.Branches.PreparedPrimitiveSheets
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Normalization.OwnerSeededInverseRoot
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.PreparedBoundarySegments
import Purelib.Curves.Hyperelliptic.Paths.TracedPrimitiveNeighborhood
import Purelib.Curves.Hyperelliptic.Readings.PreparedObservationNeighborhoods
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
import Purelib.Roots.SquareRoot.Continuation.SquareRootChannelOwnership
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Tactic.Ring
import Purelib.Algebra.Semiring.Normalization
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Approximation.Gaussian.Segment.Increment
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Power
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Algebra.Field.ExplicitField
import Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Readings.SeededPrimitiveBounds
import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Purelib.Integration.InverseModel.InverseModelDerivativeBounds
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Gaussian

public section

open Purelib
open Purelib.Approximation
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Rational.SquareRoot.Radius.Dyadic
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalPrimitives
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalPrimitives.Patch
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Geometry.ClearPath
open _root_.Purelib.Polynomial.Geometry renaming ClearPath -> ClearPath
open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
open Purelib.Approximation.InverseModelOverlap
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name

/-!
# Source/reciprocal sheet agreement throughout a covered boundary arc

The two initial neighborhoods are built from the actual prepared source
occurrence and its attached reciprocal owner. The finite root comparison
fixes their initial polynomial sign. Denominator-cleared sign constancy
then propagates that same sign throughout their common covered prefix.
The source and reciprocal refinement indices are independent.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalSheets

open Purelib.Curves.Hyperelliptic.Curves
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open PreparedBoundarySegments (ParentOnBoundary)
open PreparedPrimitiveSheets (CompatiblePatch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalPrimitives (Patch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalSamples (Attachment)
open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Approximation.InverseModelOverlap (SignAlignment)
open Purelib.Curves.Hyperelliptic.Branches.Cuts (Ambient)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence (exact)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed (mul)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {genus leftCount rightCount : Nat} {curve : HyperellipticCurve genus}
  {differential : Differential genus}
  {parent : CenteredEdge curve differential} {boundary :
    ParentOnBoundary parent (Ambient curve)}
  {attached : Attachment parent boundary}

/-- The original source root and attached reciprocal root satisfy the retained exact coordinate-scaling equivalence. -/
private def initialRoots (source : CompatiblePatch parent leftCount) (reciprocal : Patch parent boundary attached
  rightCount)
    (first : ContinuedNeighborhood.Point source.neighborhood (parent.edge.point 0))
    (second : ContinuedNeighborhood.Point reciprocal.patch (parent.edge.point 0)⁻¹) :
    NamedEquivalent (mul (exact
      (ReciprocalRootNames.factor genus (parent.edge.point 0))) first.certificate.value).name
      second.certificate.value.name := by
  let original := PreparedModels.rootAtCached curve parent.edge.segment parent.edge.within
    parent.edge.left parent.edge.owner parent.edge.request parent.edge.cached parent.edge.ordered parent.edge.small
    0 parent.edge.baseInside
  have sourceRoots : NamedEquivalent original.value.name first.certificate.value.name := by
    have same := source.point_equivalent 0 parent.edge.baseInside first
    unfold PreparedConstantModels.PreparedEdge.rootName at same
    exact same
  have multiplied := Congruence.coherentMul_respects
    (exact (ReciprocalRootNames.factor genus (parent.edge.point 0)))
    (exact (ReciprocalRootNames.factor genus (parent.edge.point 0)))
      first.certificate.value original.value
    (NamedEquivalent.refl _) sourceRoots.symm
  exact multiplied.trans ((PreparedReciprocalSamples.root parent boundary).prepared.equivalent.trans
    (attached.equivalent.trans (reciprocal.pointEquivalent second)))

/-- At the original starting point, arbitrary source and reciprocal model stages select the same nearest root branch. -/
theorem initial_nearest (source : CompatiblePatch parent leftCount) (reciprocal : Patch parent boundary attached
  rightCount)
    (leftIndex rightIndex : Nat) :
    Norm.Basic.normSq ((source.neighborhood.base.refine leftIndex).value.eval (parent.edge.point
      0) -
      ReciprocalInverseModelOverlap.value curve (reciprocal.patch.base.refine rightIndex) (parent.edge.point 0)) ≤
    Norm.Basic.normSq ((source.neighborhood.base.refine leftIndex).value.eval (parent.edge.point
      0) +
      ReciprocalInverseModelOverlap.value curve (reciprocal.patch.base.refine rightIndex) (parent.edge.point 0)) := by
  let first := ContinuedNeighborhood.Point.acquire source.neighborhood (parent.edge.point 0) source.start_inside
  let second := ContinuedNeighborhood.Point.acquire reciprocal.patch (parent.edge.point 0)⁻¹ reciprocal.start_inside
  exact ReciprocalInverseModelOverlap.scaled_equivalent_nearest first second source.start_inside reciprocal.start_inside
    (initialRoots source reciprocal first second)
      leftIndex rightIndex

/-- The retained initial source and reciprocal polynomial models select the unflipped alignment at any original stage
pair. -/
theorem initial_flip (source : CompatiblePatch parent leftCount) (reciprocal : Patch parent boundary attached
  rightCount)
    (leftIndex rightIndex : Nat) :
    (SignAlignment.build ((source.neighborhood.base.refine
      leftIndex).value.eval (parent.edge.point 0))
      (ReciprocalInverseModelOverlap.value curve (reciprocal.patch.base.refine rightIndex) (parent.edge.point 0))).flip
        = false := by
  have nearest := initial_nearest source reciprocal
    leftIndex rightIndex
  simp only [Norm.Basic.normSq_eq_canonical, -eq_self, -iff_self] at nearest
  unfold SignAlignment.build
  rw [dite_eq_left nearest]

/-- A retained, positive common source interval. Coverage quantifies over the actual inverted arc, not a list of points
or the reciprocal endpoint chord. -/
structure CommonPrefix (source : CompatiblePatch parent leftCount) (reciprocal : Patch parent boundary attached
  rightCount) where
  /-- The retained positive fraction of the original source interval covered by both patches. -/ fraction :
    Rational
  /-- The retained common source fraction is strictly positive. -/ positive : 0 < fraction
  /-- The retained common source fraction is at most one. -/ upper : fraction ≤ 1
  /-- Every original source point up to the retained fraction lies in the source patch. -/ source_contains : ∀
    parameter, 0 ≤ parameter ∧ parameter ≤ fraction → source.neighborhood.box.Contains (parent.edge.point parameter)
  /-- Every actual reciprocal image point up to the retained fraction lies in the reciprocal patch. -/
    reciprocal_contains : ∀ parameter, 0 ≤ parameter ∧ parameter ≤ fraction → reciprocal.patch.box.Contains
    (parent.edge.point parameter)⁻¹

constructive_injectivity CommonPrefix

namespace CommonPrefix

variable {source : CompatiblePatch parent leftCount} {reciprocal : Patch parent boundary attached rightCount}

/-- The original prefix movement squared norm equals its parameter squared times the full source displacement squared
norm. -/
private theorem source_movement (parent : CenteredEdge curve differential) (parameter :
  Rational) :
    Norm.Basic.normSq (parent.edge.point parameter - parent.edge.point 0) = parameter ^ 2 *
      Norm.Basic.normSq parent.model.displacement := by
  change Norm.Basic.normSq (parent.edge.localSegment.pointAt parameter -
    parent.edge.localSegment.pointAt 0) =
    parameter ^ 2 * Norm.Basic.normSq (parent.edge.localSegment.pointAt 1 -
      parent.edge.localSegment.pointAt 0)
  rw [parent.edge.localSegment.normSq_pointAt_sub_pointAt parameter 0,
    parent.edge.localSegment.normSq_pointAt_sub_pointAt 1 0]
  ring1

/-- The original prefix movement squared norm equals its parameter squared times the full source displacement squared
norm. -/
theorem source_movement_for_build (parent : CenteredEdge curve differential) (parameter :
  Rational) :
    Norm.Basic.normSq (parent.edge.point parameter - parent.edge.point 0) = parameter ^ 2 *
      Norm.Basic.normSq parent.model.displacement := by
  change Norm.Basic.normSq (parent.edge.localSegment.pointAt parameter -
    parent.edge.localSegment.pointAt 0) =
    parameter ^ 2 * Norm.Basic.normSq (parent.edge.localSegment.pointAt 1 -
      parent.edge.localSegment.pointAt 0)
  rw [parent.edge.localSegment.normSq_pointAt_sub_pointAt parameter 0,
    parent.edge.localSegment.normSq_pointAt_sub_pointAt 1 0]
  ring1

/-- Intersect the already proved reciprocal coverage with a finite source radius calculation. This succeeds without a
geometric or sign-check premise. -/
@[expose] def build (source : CompatiblePatch parent leftCount) (reciprocal : Patch parent boundary attached rightCount)
  :
    CommonPrefix source reciprocal := by
  let covered := CoveredPrefix.build reciprocal
  let scale := Norm.Basic.normSq parent.model.displacement + 1
  have scalePositive : 0 < scale := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Norm.Basic.normSq_nonneg _) (by decide)
  let target := source.neighborhood.radius ^ 2 / scale
  have targetPositive : 0 < target := Field.div_pos_direct
    (Arithmetic.pow_pos_direct source.neighborhood.radius_positive 2) scalePositive
  let sourceFraction := Geometric.dyadicSquareRadius target
  let fraction := min covered.fraction sourceFraction
  have positive : 0 < fraction := Basic.lt_min covered.positive (Geometric.dyadicSquareRadius_positive
    target)
  refine ⟨fraction, positive, (Basic.min_le_left _ _).trans covered.upper, ?_, ?_⟩
  · intro parameter inside
    have parameterLe : parameter ≤ sourceFraction := inside.2.trans (Basic.min_le_right _ _)
    have paid : Norm.Basic.normSq (parent.edge.point parameter - parent.edge.point 0) ≤
      source.neighborhood.radius ^ 2 := by
      rw [source_movement_for_build]
      calc
        _ ≤ sourceFraction ^ 2 * scale := Arithmetic.mul_le_mul_direct
          (Arithmetic.pow_le_pow_direct inside.1 parameterLe 2)
          (le_add_of_nonneg_right (by decide : (0 : Rational) ≤ 1))
          (Norm.Basic.normSq_nonneg _) (Arithmetic.sq_nonneg_direct _)
        _ ≤ target * scale := Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Geometric.dyadicSquareRadius_sq_lt targetPositive).le scalePositive.le
        _ = _ := Fraction.Field.div_mul_cancel_of_ne _ _ scalePositive.ne'
    rw [source.neighborhood.box_eq, source.center_eq]
    exact Centered.centeredBox_contains_of_normSq_sub_le source.neighborhood.radius_positive.le paid
  · intro parameter inside
    exact covered.contains parameter ⟨inside.1, inside.2.trans (Basic.min_le_left _ _)⟩

/-- The original prepared parent parametrization is its retained starting point plus the scaled original displacement.
-/
private theorem point_line (parent : CenteredEdge curve differential) (parameter :
  Rational) :
    parent.edge.point parameter = Affine.line (parent.edge.point 0) parent.model.displacement parameter := by
  change parent.edge.localSegment.pointAt parameter = Affine.line (parent.edge.localSegment.pointAt 0)
    (parent.edge.localSegment.pointAt 1 - parent.edge.localSegment.pointAt 0) parameter
  rw [ClearSegment.pointAt_zero, ClearSegment.pointAt_one]
  apply Basic.ext <;>
    simp only [ClearSegment.pointAt, Affine.line,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im,
      Scale.scale_re, Scale.scale_im, Basic.add_re,
        Basic.add_im, Basic.mul_re, Basic.mul_im, -eq_self, -iff_self] <;>
        ring1

/-- Actual retained ownership fixes the unflipped branch throughout every rational point of the covered source interval,
at arbitrary model indices. -/
theorem flip_false (covered : CommonPrefix source
  reciprocal) (leftIndex rightIndex : Nat)
    (parameter : Rational) (inside : 0 ≤ parameter ∧ parameter ≤ covered.fraction) :
    (SignAlignment.build ((source.neighborhood.base.refine leftIndex).value.eval (parent.edge.point parameter))
      (ReciprocalInverseModelOverlap.value curve (reciprocal.patch.base.refine rightIndex) (parent.edge.point
        parameter))).flip = false := by
  let interval : Interval.Bounds := ⟨0, covered.fraction, covered.positive.le⟩
  have leftContains (parameter : Rational) (inside : interval.Contains parameter) :
      source.neighborhood.base.box.Contains (Affine.line (parent.edge.point 0) parent.model.displacement parameter) :=
        by
    rw [← point_line]
    exact source.neighborhood.box_refines.contains (covered.source_contains parameter inside)
  have rightContains (parameter : Rational) (inside : interval.Contains parameter) :
      reciprocal.patch.base.box.Contains (Affine.line (parent.edge.point 0) parent.model.displacement parameter)⁻¹ := by
    rw [← point_line]
    exact reciprocal.patch.box_refines.contains (covered.reciprocal_contains parameter inside)
  have lower (parameter : Rational) (inside : interval.Contains parameter) :
      1 ≤ Norm.Basic.normSq (Affine.line (parent.edge.point 0) parent.model.displacement
        parameter) := by
    rw [← point_line]
    exact PreparedExteriorReciprocal.boundary_norm_lower (boundary.point ⟨inside.1, inside.2.trans covered.upper⟩)
  have same := ReciprocalInverseModelOverlap.flip_eq (source.neighborhood.base.refine leftIndex)
    (reciprocal.patch.base.refine rightIndex) (parent.edge.point 0) parent.model.displacement interval
    leftContains rightContains lower (first := 0) (last := parameter) ⟨le_rfl, covered.positive.le⟩ inside
  rw [← point_line, ←
    point_line] at same
  exact same.symm.trans (initial_flip source reciprocal
    leftIndex rightIndex)

/-- The quantitative model discrepancy now follows the same branch at every point of the actual arc. Both residual terms
decay under refinement; there is no fixed prepared-center error floor in this chart-to-chart comparison. -/
theorem distance_le (covered : CommonPrefix source
  reciprocal) (leftIndex rightIndex : Nat)
    (parameter : Rational) (inside : 0 ≤ parameter ∧ parameter ≤ covered.fraction) :
    Norm.Basic.normSq ((source.neighborhood.base.refine leftIndex).value.eval (parent.edge.point
      parameter) -
      ReciprocalInverseModelOverlap.value curve (reciprocal.patch.base.refine rightIndex) (parent.edge.point parameter))
        ≤
      6 * ((source.neighborhood.base.refine leftIndex).bound + (reciprocal.patch.base.refine rightIndex).bound) *
        Norm.Basic.normSq ((source.neighborhood.base.refine leftIndex).value.eval
          (parent.edge.point parameter)) := by
  let left := source.neighborhood.base.refine leftIndex
  let right := reciprocal.patch.base.refine rightIndex
  let alignment := SignAlignment.build (left.value.eval (parent.edge.point parameter))
    (ReciprocalInverseModelOverlap.value curve right (parent.edge.point parameter))
  have leftResidual : Norm.Basic.normSq (1 - curve.polynomial.eval (parent.edge.point parameter)
    *
      (left.value.eval (parent.edge.point parameter)) ^ 2) ≤ left.bound := by
    rw [← left.residual_eq, Norm.Basic.normSq_eq_canonical]
    exact left.residualBound _ (source.neighborhood.box_refines.contains (covered.source_contains parameter inside))
  have rightResidual := ReciprocalInverseModelOverlap.residual right
    (PreparedExteriorReciprocal.parent_point_nonzero boundary ⟨inside.1, inside.2.trans covered.upper⟩)
    (reciprocal.patch.box_refines.contains (covered.reciprocal_contains parameter inside))
  rw [Norm.Basic.normSq_eq_canonical] at leftResidual rightResidual
  have bound := alignment.distance_le leftResidual rightResidual left.bound_sixteenth
  simp only [← Norm.Basic.normSq_eq_canonical, -eq_self, -iff_self] at bound
  have selected : alignment.value = ReciprocalInverseModelOverlap.value curve right (parent.edge.point parameter) := by
    rw [alignment.value_eq, covered.flip_false leftIndex rightIndex parameter inside]
    rfl
  rw [selected] at bound
  exact bound

end CommonPrefix

/-- Reuse an actual reciprocal reading's owner while acquiring the compatible source patch and their common covered
interval. -/
@[expose] def acquire {target : Rational} (reading : PreparedReciprocalSamples.Reading parent boundary target)
  :
    (source : CompatiblePatch parent genus) × (reciprocal : Patch parent boundary reading.owned.attached genus) ×
      CommonPrefix source reciprocal :=
  let source := CompatiblePatch.acquire parent genus
  let reciprocal := build reading.owned.attached genus
  ⟨source, reciprocal, CommonPrefix.build source
    reciprocal⟩

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalSheets
@[expose] public section

namespace Purelib.Curves.Hyperelliptic.Charts.Infinity

open Purelib.Curves.Hyperelliptic
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Curves.Hyperelliptic.Branches

/-- Either square-root sheet of the transformed nonzero radicand at the chart origin is immediately available to the
finite root machinery. -/
def originSquareRoot {genus : Nat} (curve : Hyperelliptic.Basic.HyperellipticCurve genus)
    (sheet : Fin 2) : SquareRootSheets.Sheet
      (Evaluation.eval (curveRadicand curve) 0) :=
  SquareRootSheets.sheet
    (curveRadicand_origin_ne curve) sheet

end Purelib.Curves.Hyperelliptic.Charts.Infinity

end

open Purelib.Polynomial.Dense.Gaussian.Bounds

open Purelib.Data.Rat.Fraction.Order

public section

open Purelib
open Purelib.Approximation
open Purelib.Approximation.Rational.Geometric
open Purelib.Curves.Hyperelliptic
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Geometry.Rational.Box
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Primitive
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive

/-!
# Finite primitive substitution on a sheet-matched reciprocal arc

Compare the source primitive with the negative reciprocal primitive on the
actual inverted path. Finite subdivision removes both Taylor remainders and
the non-affine inversion remainder. Only the two inverse-model residuals
remain; no prepared-center allowance or fixed error floor is introduced.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalPrimitiveGlue

open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Curves.Hyperelliptic.Readings
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open PreparedBoundarySegments (ParentOnBoundary)
open Purelib.Curves.Hyperelliptic.Branches.PreparedPrimitiveSheets (CompatiblePatch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalPrimitives (Patch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalSamples (Attachment)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalSheets (CommonPrefix)
open PreparedPrimitiveSamples (differentialNumerator)
open Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive (PrimitiveModel)
open Purelib.Curves.Hyperelliptic.Branches.Cuts (Ambient)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic.Canonical

variable {genus leftCount rightCount : Nat} {curve : HyperellipticCurve genus}
  {differential : Differential genus}
  {parent : CenteredEdge curve differential} {boundary :
    ParentOnBoundary parent (Ambient curve)}
  {attached : Attachment parent boundary} {source : CompatiblePatch
    parent leftCount}
  {reciprocal : Patch parent boundary attached rightCount} {leftIndex rightIndex : Nat}

/-- The original differential numerator and reciprocal coordinate factor satisfy the exact reversed-differential
substitution identity at a nonzero point. -/
theorem numerator_factor (differential : Differential genus) (point : Basic.Canonical)
  (nonzero : point ≠ 0) :
    (differentialNumerator differential).eval point * ReciprocalRootNames.factor genus point =
      (point⁻¹) ^ 2 * (differentialNumerator (HyperellipticReciprocal.reversedDifferential differential)).eval point⁻¹
        := by
  rw [PreparedPrimitiveSamples.differentialNumerator_eval, PreparedPrimitiveSamples.differentialNumerator_eval,
    ReciprocalRootNames.factor]
  have balance : genus + 1 = differential.exponent + (2 + (HyperellipticReciprocal.reversedDifferential
    differential).exponent) := by
    have equation := HyperellipticReciprocal.differential_balance differential
    omega
  rw [balance, pow_add]
  calc
    _ = (point ^ differential.exponent * (point⁻¹) ^ differential.exponent) *
        (point⁻¹) ^ (2 + (HyperellipticReciprocal.reversedDifferential differential).exponent) := by ring1
    _ = _ := by
      rw [← Algebra.Semiring.Normalization.product_pow, Algebra.Field.ExplicitField.mul_inv_cancel point nonzero,
        one_pow, Basic.one_mul, pow_add]

/-- A fixed, coefficient-computed density ceiling, independent of either inverse-model refinement index and of the
chosen point of the common arc. -/
@[expose] def density (source : CompatiblePatch parent leftCount) : Rational :=
  6 * Box.denseEvalNormMajorant (differentialNumerator differential) source.neighborhood.base.box
    *
    (SeededPrimitiveBounds.derivativeBounds source.neighborhood.base).inverseUpper

/-- The retained coefficient-computed source density ceiling is strictly positive. -/
theorem density_positive (source : CompatiblePatch parent leftCount) : 0 <
  density source :=
  Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (by decide) (Box.denseEvalNormMajorant_pos _ _))
    (SeededPrimitiveBounds.derivativeBounds source.neighborhood.base).inverseUpper_positive

/-- The retained source density times the sum of the original source and reciprocal inverse-model residual bounds. -/
@[expose] def coefficientError (source : CompatiblePatch parent leftCount) (reciprocal : Patch
  parent boundary attached rightCount)
    (leftIndex rightIndex : Nat) : Rational :=
  density source *
    ((source.neighborhood.base.refine leftIndex).bound + (reciprocal.patch.base.refine rightIndex).bound)

/-- The retained two-model coefficient error allowance is nonnegative. -/
theorem coefficientError_nonnegative : 0 ≤
  coefficientError source reciprocal leftIndex
  rightIndex :=
  Arithmetic.mul_nonneg_direct
    (density_positive source).le
    (add_nonneg (source.neighborhood.base.refine leftIndex).bound_nonnegative (reciprocal.patch.base.refine
      rightIndex).bound_nonnegative)

/-- The derivative substitution is valid on the whole covered source arc, using the sign selected by its original
operational root occurrence. -/
theorem coefficient_distance_le (covered : CommonPrefix source reciprocal)
    (left : PrimitiveModel source.neighborhood leftIndex (differentialNumerator differential))
    (right : PrimitiveModel reciprocal.patch rightIndex
      (differentialNumerator (HyperellipticReciprocal.reversedDifferential differential)))
    (parameter : Rational) (inside : 0 ≤ parameter ∧ parameter ≤ covered.fraction) :
    Norm.Basic.normSq (left.coefficient.eval (parent.edge.point parameter) - (parent.edge.point
      parameter)⁻¹ ^ 2 *
      right.coefficient.eval (parent.edge.point parameter)⁻¹) ≤
        coefficientError source reciprocal
        leftIndex rightIndex := by
  let point := parent.edge.point parameter
  have nonzero := PreparedExteriorReciprocal.parent_point_nonzero boundary ⟨inside.1, inside.2.trans covered.upper⟩
  have identity : left.coefficient.eval point - point⁻¹ ^ 2 * right.coefficient.eval point⁻¹ =
      (differentialNumerator differential).eval point *
        ((source.neighborhood.base.refine leftIndex).value.eval point -
          ReciprocalInverseModelOverlap.value curve (reciprocal.patch.base.refine rightIndex) point) := by
    rw [left.coefficient_eq, right.coefficient_eq]
    dsimp only [ReciprocalInverseModelOverlap.value]
    have transport := numerator_factor
      differential point nonzero
    calc
      _ = (differentialNumerator differential).eval point * (source.neighborhood.base.refine leftIndex).value.eval point
        -
          ((differentialNumerator differential).eval point * ReciprocalRootNames.factor genus point) *
            (reciprocal.patch.base.refine rightIndex).value.eval point⁻¹ := by rw [transport]; ring1
      _ = _ := by ring1
  have pointInside := source.neighborhood.box_refines.contains (covered.source_contains parameter inside)
  have numeratorBound := Box.normSq_eval_le_denseEvalNormMajorant (differentialNumerator
    differential) pointInside
  have inverseBound := (SeededPrimitiveBounds.derivativeBounds source.neighborhood.base).value_le
    (source.neighborhood.base.refine leftIndex) pointInside
  rw [← Norm.Basic.normSq_eq_canonical] at inverseBound
  have sumNonnegative := add_nonneg (source.neighborhood.base.refine leftIndex).bound_nonnegative
    (reciprocal.patch.base.refine rightIndex).bound_nonnegative
  rw [identity, Norm.Basic.normSq_mul]
  calc
    _ ≤ Norm.Basic.normSq ((differentialNumerator differential).eval point) *
        (6 * ((source.neighborhood.base.refine leftIndex).bound + (reciprocal.patch.base.refine rightIndex).bound) *
          Norm.Basic.normSq ((source.neighborhood.base.refine leftIndex).value.eval point)) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct (covered.distance_le leftIndex rightIndex parameter
        inside) (Norm.Basic.normSq_nonneg _)
    _ = (6 * ((source.neighborhood.base.refine leftIndex).bound + (reciprocal.patch.base.refine rightIndex).bound)) *
        (Norm.Basic.normSq ((differentialNumerator differential).eval point) *
          Norm.Basic.normSq ((source.neighborhood.base.refine leftIndex).value.eval point)) := by
          ring1
    _ ≤ (6 * ((source.neighborhood.base.refine leftIndex).bound + (reciprocal.patch.base.refine rightIndex).bound)) *
        (Box.denseEvalNormMajorant (differentialNumerator differential)
          source.neighborhood.base.box *
          (SeededPrimitiveBounds.derivativeBounds source.neighborhood.base).inverseUpper) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_direct numeratorBound inverseBound (Norm.Basic.normSq_nonneg
          _)
          (Box.denseEvalNormMajorant_pos _ _).le)
        (Arithmetic.mul_nonneg_direct (by decide) sumNonnegative)
    _ = _ := by
      dsimp only [coefficientError,
        density];
      ring1

/-- Between original ambient-boundary points, inversion's nonlinear remainder squared norm is bounded by the fourth
power of the source movement. -/
private theorem inversion_remainder {first last : Basic.Canonical}
    (firstBoundary : Boundary.OnBoxBoundary (Ambient curve) first)
    (lastBoundary : Boundary.OnBoxBoundary (Ambient curve) last) :
    Norm.Basic.normSq (last⁻¹ - first⁻¹ + (first⁻¹) ^ 2 * (last - first)) ≤
      Norm.Basic.normSq (last - first) ^ 2 := by
  have firstNonzero := PreparedExteriorReciprocal.boundary_nonzero firstBoundary
  have lastNonzero := PreparedExteriorReciprocal.boundary_nonzero lastBoundary
  have denominatorNonzero := Field.mul_ne_zero_direct (Power.pow_ne_zero_direct _ firstNonzero 2)
    lastNonzero
  have identity : last⁻¹ - first⁻¹ + (first⁻¹) ^ 2 * (last - first) = (last - first) ^ 2 / (first ^ 2 * last) := by
    apply Field.mul_right_cancel_of_ne denominatorNonzero
    rw [Algebra.Field.ExplicitField.div_mul_cancel _ denominatorNonzero]
    calc
      _ = first ^ 2 * (last * last⁻¹) - first * last * (first * first⁻¹) +
          (last - first) * last * (first * first⁻¹) ^ 2 := by ring1
      _ = _ := by rw [Algebra.Field.ExplicitField.mul_inv_cancel first firstNonzero,
        Algebra.Field.ExplicitField.mul_inv_cancel last lastNonzero]; ring1
  have denominatorLower : (1 : Rational) ≤ Norm.Basic.normSq (first ^ 2 * last) := by
    rw [Norm.Basic.normSq_mul, Power.normSq_pow]
    have square := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1)
      (PreparedExteriorReciprocal.boundary_norm_lower firstBoundary) 2
    rw [one_pow] at square
    simpa only [Fraction.Field.one_mul, -eq_self, -iff_self] using Arithmetic.mul_le_mul_direct
      square (PreparedExteriorReciprocal.boundary_norm_lower lastBoundary) (by decide)
        (Arithmetic.sq_nonneg_direct _)
  rw [identity, Field.normSq_div _ _ denominatorNonzero, Power.normSq_pow]
  apply (Field.div_le_iff_pos (Norm.Basic.normSq_pos denominatorNonzero)).mpr
  simpa only [Fraction.Field.mul_one_direct, -eq_self, -iff_self] using
    Arithmetic.mul_le_mul_of_nonneg_left_direct denominatorLower
      (Arithmetic.sq_nonneg_direct _)

/- The finite substitution estimate works for arbitrary checked polynomial
primitives. Both the owner-based local arc and the uniform complete cover
consume this same proof. -/
namespace Comparison

variable {leftCoefficient rightCoefficient : InverseRootPolynomial.Polynomial}
  {leftBox rightBox : InverseRootPolynomial.Box}

/-- The retained combined Taylor and inversion remainder ceiling of the original source and reciprocal polynomial
primitives. -/
private def remainderCeiling
    (left : Certificate.DensePrimitive leftCoefficient leftBox)
    (right : Certificate.DensePrimitive rightCoefficient rightBox) : Rational :=
  4 * left.remainderBound + 8 * right.remainderBound +
    8 * Box.denseEvalNormMajorant rightCoefficient rightBox

/-- The difference between the source primitive and the correctly oriented reciprocal primitive, at an actual source
parameter. -/
@[expose] def comparisonValue (parent : CenteredEdge curve differential)
    (left : Certificate.DensePrimitive leftCoefficient leftBox)
    (right : Certificate.DensePrimitive rightCoefficient rightBox) (parameter : Rational) : Gaussian :=
  left.value.eval (parent.edge.point parameter) + right.value.eval (parent.edge.point parameter)⁻¹

/-- The original two-primitive comparison increment is bounded by its coefficient discrepancy and the retained quartic
Taylor and inversion remainder. -/
private theorem local_increment_bound (boundary : ParentOnBoundary parent (Ambient curve))
    (interval : Interval.Bounds)
    (within : ∀ parameter, interval.Contains parameter → 0 ≤ parameter ∧ parameter ≤ 1)
    (left : Certificate.DensePrimitive leftCoefficient leftBox)
    (right : Certificate.DensePrimitive rightCoefficient rightBox)
    (sourceContains : ∀ parameter, interval.Contains parameter → leftBox.Contains (parent.edge.point parameter))
    (reciprocalContains : ∀ parameter, interval.Contains parameter → rightBox.Contains (parent.edge.point parameter)⁻¹)
    (error : Rational)
    (coefficientBound : ∀ parameter, interval.Contains parameter →
      Norm.Basic.normSq (leftCoefficient.eval (parent.edge.point parameter) -
        (parent.edge.point parameter)⁻¹ ^ 2 * rightCoefficient.eval (parent.edge.point parameter)⁻¹) ≤ error)
    {first last : Rational} (firstInside : interval.Contains first)
    (lastInside : interval.Contains last) :
    Norm.Basic.normSq
      (comparisonValue parent left
      right last - comparisonValue
      parent left right first) ≤
      2 * error * Norm.Basic.normSq (parent.edge.point last - parent.edge.point first) +
        remainderCeiling left right *
          Norm.Basic.normSq (parent.edge.point last - parent.edge.point first) ^ 2 := by
  let start := parent.edge.point first
  let finish := parent.edge.point last
  let delta := finish - start
  let inverseDelta := finish⁻¹ - start⁻¹
  let firstCoefficient := leftCoefficient.eval start
  let lastCoefficient := rightCoefficient.eval start⁻¹
  let sourceError := left.value.eval finish - left.value.eval start - firstCoefficient * delta
  let reciprocalError := right.value.eval finish⁻¹ - right.value.eval start⁻¹ - lastCoefficient * inverseDelta
  let inversionError := inverseDelta + start⁻¹ ^ 2 * delta
  let sourceBoundary := boundary.point (within first firstInside)
  let finishBoundary := boundary.point (within last lastInside)
  have sourceTaylor : Norm.Basic.normSq sourceError ≤ left.remainderBound *
    Norm.Basic.normSq delta ^ 2 :=
    left.increment_bound (sourceContains first firstInside) (sourceContains last lastInside)
  have inverseDistance : Norm.Basic.normSq inverseDelta ≤
    Norm.Basic.normSq delta :=
    PreparedReciprocalSamples.inverse_movement_between sourceBoundary finishBoundary
  have reciprocalTaylor : Norm.Basic.normSq reciprocalError ≤ right.remainderBound *
    Norm.Basic.normSq delta ^ 2 :=
    (right.increment_bound (reciprocalContains first firstInside) (reciprocalContains last lastInside)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) inverseDistance 2)
          right.remainderBound_nonnegative)
  have inversionBound : Norm.Basic.normSq (lastCoefficient * inversionError) ≤
      Box.denseEvalNormMajorant rightCoefficient rightBox *
        Norm.Basic.normSq delta ^ 2 := by
    rw [Norm.Basic.normSq_mul]
    exact Arithmetic.mul_le_mul_direct
      (Box.normSq_eval_le_denseEvalNormMajorant rightCoefficient (reciprocalContains first
        firstInside))
      (inversion_remainder sourceBoundary
        finishBoundary) (Norm.Basic.normSq_nonneg _)
      (Box.denseEvalNormMajorant_pos _ _).le
  have linearBound : Norm.Basic.normSq ((firstCoefficient - start⁻¹ ^ 2 * lastCoefficient) *
    delta) ≤
      error * Norm.Basic.normSq delta := by
    rw [Norm.Basic.normSq_mul]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (coefficientBound first firstInside) (Norm.Basic.normSq_nonneg _)
  have remainderBound : Norm.Basic.normSq (sourceError + (reciprocalError + lastCoefficient *
    inversionError)) ≤
      2 * (left.remainderBound + 2 * (right.remainderBound +
        Box.denseEvalNormMajorant rightCoefficient rightBox)) *
          Norm.Basic.normSq delta ^ 2 := by
    have inner := (Norm.Bounds.normSq_add_le_two reciprocalError (lastCoefficient * inversionError)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add reciprocalTaylor inversionBound) (by
        decide))
    exact (Norm.Bounds.normSq_add_le_two sourceError _).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add sourceTaylor inner) (by decide)).trans_eq
        (by ring1))
  have identity : comparisonValue
    parent left right last -
    comparisonValue parent left right
    first =
      (sourceError + (reciprocalError + lastCoefficient * inversionError)) +
        (firstCoefficient - start⁻¹ ^ 2 * lastCoefficient) * delta := by
    dsimp only [comparisonValue,
      sourceError, reciprocalError, inversionError, inverseDelta, delta, start, finish]
    ring1
  rw [identity]
  exact (Norm.Bounds.normSq_add_le_two _ _).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add remainderBound linearBound) (by
      decide)).trans_eq
      (by dsimp only
        [remainderCeiling, delta,
        start, finish]; ring1))

/-- Finite subdivision removes all Taylor and inversion remainder terms. The resulting whole-arc estimate pays only the
supplied coefficient error; the two consumers below and in `UniformReciprocalPrimitives` derive that error from their
checked inverse models. -/
theorem increment_difference_le (boundary : ParentOnBoundary parent (Ambient curve))
    (interval : Interval.Bounds)
    (within : ∀ parameter, interval.Contains parameter → 0 ≤ parameter ∧ parameter ≤ 1)
    (left : Certificate.DensePrimitive leftCoefficient leftBox)
    (right : Certificate.DensePrimitive rightCoefficient rightBox)
    (sourceContains : ∀ parameter, interval.Contains parameter → leftBox.Contains (parent.edge.point parameter))
    (reciprocalContains : ∀ parameter, interval.Contains parameter → rightBox.Contains (parent.edge.point parameter)⁻¹)
    (error : Rational)
    (coefficientBound : ∀ parameter, interval.Contains parameter →
      Norm.Basic.normSq (leftCoefficient.eval (parent.edge.point parameter) -
        (parent.edge.point parameter)⁻¹ ^ 2 * rightCoefficient.eval (parent.edge.point parameter)⁻¹) ≤ error)
    {first last : Rational} (firstInside : interval.Contains first)
    (lastInside : interval.Contains last) :
    Norm.Basic.normSq
      (comparisonValue parent left
      right last - comparisonValue
      parent left right first) ≤
      2 * error * Norm.Basic.normSq parent.model.displacement * (last - first) ^ 2 := by
  let quartic := remainderCeiling left
    right * Norm.Basic.normSq parent.model.displacement ^ 2
  apply Gaussian.Segment.Increment.remove_quartic
    (comparisonValue parent left
    right) interval
    (2 * error * Norm.Basic.normSq parent.model.displacement)
    quartic ?_ lastInside firstInside
  intro last first lastInside firstInside
  have movement : Norm.Basic.normSq (parent.edge.point last - parent.edge.point first) =
      (last - first) ^ 2 * Norm.Basic.normSq parent.model.displacement := by
    change Norm.Basic.normSq (parent.edge.localSegment.pointAt last -
      parent.edge.localSegment.pointAt first) =
      (last - first) ^ 2 * Norm.Basic.normSq (parent.edge.localSegment.pointAt 1 -
        parent.edge.localSegment.pointAt 0)
    rw [parent.edge.localSegment.normSq_pointAt_sub_pointAt last first,
      parent.edge.localSegment.normSq_pointAt_sub_pointAt 1 0]
    ring1
  exact (local_increment_bound
    boundary interval within left right sourceContains reciprocalContains error coefficientBound firstInside
    lastInside).trans_eq (by rw [movement]; dsimp only [quartic]; ring1)

end Comparison

/-- The difference between the source primitive and the correctly oriented reciprocal primitive, at an actual source
parameter. -/
@[expose] def comparisonValue
    (left : PrimitiveModel source.neighborhood leftIndex (differentialNumerator differential))
    (right : PrimitiveModel reciprocal.patch rightIndex
      (differentialNumerator (HyperellipticReciprocal.reversedDifferential differential))) (parameter :
        Rational) : Gaussian :=
  left.primitive.value.eval (parent.edge.point parameter) + right.primitive.value.eval (parent.edge.point parameter)⁻¹

/-- Finite subdivision removes all Taylor and inversion remainder terms. The resulting whole-arc primitive comparison
pays only the two shrinking inverse-model residuals, with no caller transport equality or exact root. -/
theorem increment_difference_le (covered : CommonPrefix source reciprocal)
    (left : PrimitiveModel source.neighborhood leftIndex (differentialNumerator differential))
    (right : PrimitiveModel reciprocal.patch rightIndex
      (differentialNumerator (HyperellipticReciprocal.reversedDifferential differential)))
    {first last : Rational} (firstInside : 0 ≤ first ∧ first ≤ covered.fraction)
    (lastInside : 0 ≤ last ∧ last ≤ covered.fraction) :
    Norm.Basic.normSq
      (comparisonValue left right last -
      comparisonValue left right first) ≤
      2 * coefficientError source reciprocal
        leftIndex rightIndex * Norm.Basic.normSq parent.model.displacement * (last - first) ^ 2
        := by
  exact Comparison.increment_difference_le
    boundary ⟨0, covered.fraction, covered.positive.le⟩
    (fun _ inside => ⟨inside.1, inside.2.trans covered.upper⟩) left.primitive right.primitive
    covered.source_contains covered.reciprocal_contains
      (coefficientError source reciprocal
      leftIndex rightIndex)
    (coefficient_distance_le covered left right)
      firstInside lastInside

/-- Increment readback, allowance and closeness laws for a local primitive gluing request. -/
structure RequestLaws (covered : CommonPrefix source reciprocal) (target : Rational)
    (leftIndex rightIndex : Nat)
    (left : PrimitiveModel source.neighborhood leftIndex (differentialNumerator differential))
    (right : PrimitiveModel reciprocal.patch rightIndex
      (differentialNumerator (HyperellipticReciprocal.reversedDifferential differential)))
    (sourceIncrement reciprocalIncrement : Basic.Canonical) (error : Rational) : Prop where
  /-- The cached source increment is exactly the retained source polynomial's endpoint difference. -/
  sourceIncrement_eq : sourceIncrement = left.primitive.value.eval (parent.edge.point covered.fraction) -
    left.primitive.value.eval (parent.edge.point 0)
  /-- The reciprocal increment is exactly the negative retained polynomial difference at inverted endpoints. -/
  reciprocalIncrement_eq : reciprocalIncrement =
    -(right.primitive.value.eval (parent.edge.point covered.fraction)⁻¹ -
      right.primitive.value.eval (parent.edge.point 0)⁻¹)
  /-- The retained allowance is twice the coefficient error times displacement norm and prefix square. -/
  error_eq : error = 2 * coefficientError source reciprocal leftIndex rightIndex *
    Norm.Basic.normSq parent.model.displacement * covered.fraction ^ 2
  /-- The cached comparison allowance is strictly below the original requested target. -/
  error_lt : error < target
  /-- The cached original source and reciprocal increments differ within the retained squared-norm allowance. -/
  close : Norm.Basic.normSq (sourceIncrement - reciprocalIncrement) ≤ error

/-- Requested primitive matching on one fixed covered arc. Both increments and the checked numerical bound are retained,
so downstream sewing need not evaluate the primitive polynomials again. The arc is independent of target. -/
structure Request (covered : CommonPrefix source reciprocal) (target : Rational) where
  /-- The retained source inverse-model refinement index for the original comparison target. -/
  leftIndex : Nat
  /-- The retained reciprocal inverse-model refinement index for the original comparison target. -/
  rightIndex : Nat
  /-- The cached source primitive model at its retained refinement index. -/
  left : PrimitiveModel source.neighborhood leftIndex (differentialNumerator differential)
  /-- The cached reciprocal primitive model at its retained refinement index. -/
  right : PrimitiveModel reciprocal.patch rightIndex
    (differentialNumerator (HyperellipticReciprocal.reversedDifferential differential))
  /-- The cached original source primitive increment over the fixed common prefix. -/
  sourceIncrement : Basic.Canonical
  /-- The cached negatively oriented reciprocal primitive increment over the actual inverted prefix. -/
  reciprocalIncrement : Basic.Canonical
  /-- The cached two-model comparison allowance on the original common source arc. -/
  error : Rational
  /-- Increment readback, allowance and closeness laws for the gluing request. -/
  laws : RequestLaws covered target leftIndex rightIndex left right sourceIncrement
    reciprocalIncrement error

constructive_injectivity Request

namespace Request

/-- The cached source increment is exactly the retained source polynomial's endpoint difference. -/
theorem sourceIncrement_eq {covered : CommonPrefix source reciprocal} {target : Rational}
    (request : Request covered target) :
    request.sourceIncrement =
      request.left.primitive.value.eval (parent.edge.point covered.fraction) -
        request.left.primitive.value.eval (parent.edge.point 0) :=
  request.laws.sourceIncrement_eq

/-- The reciprocal increment is exactly the negative retained polynomial difference at inverted endpoints. -/
theorem reciprocalIncrement_eq {covered : CommonPrefix source reciprocal} {target : Rational}
    (request : Request covered target) :
    request.reciprocalIncrement =
      -(request.right.primitive.value.eval (parent.edge.point covered.fraction)⁻¹ -
        request.right.primitive.value.eval (parent.edge.point 0)⁻¹) :=
  request.laws.reciprocalIncrement_eq

/-- The retained allowance is twice the coefficient error times displacement norm and prefix square. -/
theorem error_eq {covered : CommonPrefix source reciprocal} {target : Rational}
    (request : Request covered target) :
    request.error = 2 * coefficientError source reciprocal request.leftIndex request.rightIndex *
      Norm.Basic.normSq parent.model.displacement * covered.fraction ^ 2 :=
  request.laws.error_eq

/-- The cached comparison allowance is strictly below the original requested target. -/
theorem error_lt {covered : CommonPrefix source reciprocal} {target : Rational}
    (request : Request covered target) :
    request.error < target :=
  request.laws.error_lt

/-- The cached original source and reciprocal increments differ within the retained squared-norm allowance. -/
theorem close {covered : CommonPrefix source reciprocal} {target : Rational}
    (request : Request covered target) :
    Norm.Basic.normSq (request.sourceIncrement - request.reciprocalIncrement) ≤ request.error :=
  request.laws.close

/-- Select independent source and reciprocal refinement stages for the positive target and cache both original primitive
increments with their exact comparison bound. -/
@[expose] def build (covered : CommonPrefix source reciprocal) (target : Rational) (positive : 0 < target) :
  Request covered target := by
  let weight := 2 * density source *
    Norm.Basic.normSq parent.model.displacement * covered.fraction ^ 2
  have weightNonnegative : 0 ≤ weight := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide)
        (density_positive source).le)
        (Norm.Basic.normSq_nonneg _))
    (Arithmetic.sq_nonneg_direct _)
  have weightPositive : 0 < weight + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct weightNonnegative
    (by decide)
  let denominator := 2 * (weight + 1)
  have denominatorPositive : 0 < denominator := Arithmetic.mul_pos_direct (by decide) weightPositive
  let tolerance := target / denominator
  have tolerancePositive : 0 < tolerance := Field.div_pos_direct positive denominatorPositive
  let leftIndex := Search.firstQuarterBelow source.neighborhood.base.model.bound 0 tolerance
  let rightIndex := Search.firstQuarterBelow reciprocal.patch.base.model.bound 0 tolerance
  have leftSmall : (source.neighborhood.base.refine leftIndex).bound < tolerance := by
    change (source.neighborhood.base.model.refine leftIndex).bound < tolerance
    rw [InverseRootPolynomial.Model.refine_bound]
    exact Search.firstQuarterBelow_accurate _ source.neighborhood.base.model.bound_nonnegative 0 _ tolerancePositive
  have rightSmall : (reciprocal.patch.base.refine rightIndex).bound < tolerance := by
    change (reciprocal.patch.base.model.refine rightIndex).bound < tolerance
    rw [InverseRootPolynomial.Model.refine_bound]
    exact Search.firstQuarterBelow_accurate _ reciprocal.patch.base.model.bound_nonnegative 0 _ tolerancePositive
  let left := PrimitiveModel.ofIndex source.neighborhood leftIndex (differentialNumerator differential)
  let right := PrimitiveModel.ofIndex reciprocal.patch rightIndex
    (differentialNumerator (HyperellipticReciprocal.reversedDifferential differential))
  let error := 2 * coefficientError source
    reciprocal leftIndex rightIndex * Norm.Basic.normSq parent.model.displacement *
    covered.fraction ^ 2
  have errorSmall : error < target := by
    have errorIdentity : error = weight *
        ((source.neighborhood.base.refine leftIndex).bound + (reciprocal.patch.base.refine rightIndex).bound) := by
      dsimp only [error, weight,
        coefficientError]
      ring1
    rw [errorIdentity]
    calc
      _ ≤ (weight + 1) * ((source.neighborhood.base.refine leftIndex).bound + (reciprocal.patch.base.refine
        rightIndex).bound) :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          (le_add_of_nonneg_right (by decide : (0 : Rational) ≤ 1))
          (add_nonneg (source.neighborhood.base.refine leftIndex).bound_nonnegative
            (reciprocal.patch.base.refine rightIndex).bound_nonnegative)
      _ < (weight + 1) * (tolerance + tolerance) :=
        Arithmetic.mul_lt_mul_of_pos_left_direct weightPositive
          (Arithmetic.add_lt_add_direct leftSmall rightSmall)
      _ = tolerance * denominator := by dsimp only [denominator]; ring1
      _ = target := Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'
  refine
    { leftIndex := leftIndex
      rightIndex := rightIndex
      left := left
      right := right
      sourceIncrement := left.primitive.value.eval (parent.edge.point covered.fraction) -
        left.primitive.value.eval (parent.edge.point 0)
      reciprocalIncrement := -(right.primitive.value.eval (parent.edge.point covered.fraction)⁻¹ -
        right.primitive.value.eval (parent.edge.point 0)⁻¹)
      error := error
      laws :=
        { sourceIncrement_eq := rfl
          reciprocalIncrement_eq := rfl
          error_eq := rfl
          error_lt := errorSmall
          close := ?_ } }
  have identity : left.primitive.value.eval (parent.edge.point covered.fraction) - left.primitive.value.eval
    (parent.edge.point 0) -
      -(right.primitive.value.eval (parent.edge.point covered.fraction)⁻¹ - right.primitive.value.eval
        (parent.edge.point 0)⁻¹) =
        comparisonValue left right
          covered.fraction - comparisonValue left
          right 0 := by
    dsimp only [comparisonValue]
    ring1
  rw [identity]
  have bound := increment_difference_le covered
    left right (first := 0) (last := covered.fraction)
    ⟨le_rfl, covered.positive.le⟩ ⟨covered.positive.le, le_rfl⟩
  exact bound.trans_eq (by dsimp only [error]; ring1)

end Request

/-- Start with the reciprocal reading already owned by the original period bank. The source occurrence, reciprocal
occurrence, fixed common arc, both primitive models, requested indices and matching increments are constructed
internally. This is local gluing, not yet a full-boundary subdivision. -/
@[expose] def acquire {readingTarget : Rational} (reading : PreparedReciprocalSamples.Reading parent boundary
  readingTarget)
    (target : Rational) (positive : 0 < target) :
    (source : CompatiblePatch parent genus) × (reciprocal : Patch parent boundary reading.owned.attached
      genus) ×
      (covered : CommonPrefix source reciprocal) ×
        Request covered target :=
  let patches := PreparedReciprocalSheets.acquire reading
  ⟨patches.1, patches.2.1, patches.2.2,
    Request.build patches.2.2 target positive⟩

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalPrimitiveGlue

end
