module

public import Purelib.Topology.Surface.Sewing.Bilinear.Samples.ClosedWord
public import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive
public import Purelib.Topology.Surface.Word.NormalFormMagnitude
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Topology.Surface.Cut.GeneratorBounds
import Purelib.Topology.Surface.Cut.WordErrors
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.Span
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # One fixed magnitude for the two cached cut primitives and their handle readings -/

namespace Purelib.Topology.Surface.Sewing.Bilinear.Samples

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq_eq_canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
  (mul_nonneg_direct pow_le_pow_direct sq_nonneg_direct)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection
  (coordinateLength coordinateLength_nonnegative normSq_le_coordinateLength_sq)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
open Purelib.Topology.Polygon.Stokes (OrientedTriangle PrimitivePoint)
open Purelib.Topology.Surface.Boundary.DualCoordinateBounds (DualMagnitude)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)
open Purelib.Topology.Surface.Word.NormalFormMagnitude

/-- Bound the local, cut-vertex and normalized handle readings from one local span.

The original sewn face count bounds the cut-vertex magnitudes. The
complete dual factor magnifies the generator increments selected by the
original closed word before they are evaluated in handle coordinates.
-/
public def pairingMagnitude (faceCount : Nat) (localSpan factor : Rational) : Rational :=
  let vertexBound := ((faceCount : Rational) * localSpan) ^ 2
  max (localSpan ^ 2) (max vertexBound (factor * (4 * vertexBound)))

/-- The local term of the common magnitude is nonnegative. -/
public theorem pairingMagnitude_nonnegative (faceCount : Nat) (localSpan factor : Rational) :
    0 ≤ pairingMagnitude faceCount localSpan factor :=
  (sq_nonneg_direct localSpan).trans (Basic.le_max_left _ _)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {leftLocal rightLocal : Fin faceCount → PrimitiveValues 3}
  {left : CachedSample patch leftLocal} {right : CachedSample patch rightLocal}

/-- The two readings are exactly zero at the common anchor after the second centering. -/
private theorem relative_eq (sample : Samples left right) (vertex : Fin patch.cut.count) :
    (sample.values vertex).sub (sample.values patch.cut.anchor) = sample.values vertex := by
  rw [sample.anchor_eq_zero]
  cases sample.values vertex with
  | mk first last =>
    exact congrArg₂ PrimitivePoint.mk (Purelib.Data.Gaussian.Basic.sub_zero first)
      (Purelib.Data.Gaussian.Basic.sub_zero last)

set_option cleanup.letToHave false in
/-- Both cached bases share a bound from the original source spans and the saved dual amplification.

The source table is centered face by face. Each cut vertex is centered
at the original anchor, and the final bound uses the transformed points
from the same signed word reading.
-/
public theorem paired_magnitudes_of_spans
    (sample : Samples (CachedSample.build patch leftLocal) (CachedSample.build patch rightLocal))
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (reading : prepared.2.2.PrimitiveSample sample.values)
    (dual : DualMagnitude prepared.2.1.2.normal.reduction) {span : Rational}
    (leftPaid : ∀ face first last, coordinateLength (leftLocal face last - leftLocal face first) ≤ span)
    (rightPaid : ∀ face first last, coordinateLength (rightLocal face last - rightLocal face first) ≤ span) :
    let magnitude := pairingMagnitude patch.faceIndices.length span dual.factor
    (∀ face (corner : Fin 3), PrimitivePoint.Bounded
      ⟨leftLocal face corner - leftLocal face 0, rightLocal face corner - rightLocal face 0⟩ magnitude) ∧
    (∀ vertex, PrimitivePoint.Bounded ((sample.values vertex).sub (sample.values patch.cut.anchor)) magnitude) ∧
    (∀ index, PrimitivePoint.Bounded (reading.normalArea.points index) magnitude) := by
  let vertexBound := ((patch.faceIndices.length : Rational) * span) ^ 2
  let scale := dual.factor * (4 * vertexBound)
  have localLe : span ^ 2 ≤ pairingMagnitude patch.faceIndices.length span dual.factor := Basic.le_max_left _ _
  have vertexLe : vertexBound ≤ pairingMagnitude patch.faceIndices.length span dual.factor :=
    (Basic.le_max_left vertexBound scale).trans (Basic.le_max_right _ _)
  have scaleLe : scale ≤ pairingMagnitude patch.faceIndices.length span dual.factor :=
    (Basic.le_max_right vertexBound scale).trans (Basic.le_max_right _ _)
  have localBound (value : Canonical) (paid : coordinateLength value ≤ span) :
      Canonical.normSq value ≤ span ^ 2 :=
    (normSq_eq_canonical value).symm.trans_le
      ((normSq_le_coordinateLength_sq value).trans (pow_le_pow_direct (coordinateLength_nonnegative value) paid 2))
  have vertexPaid (vertex) : PrimitivePoint.Bounded (sample.values vertex) vertexBound := by
    let first := CachedSample.build patch leftLocal
    let last := CachedSample.build patch rightLocal
    let leftValue := first.sewn.values vertex - first.sewn.values patch.cut.anchor
    let rightValue := last.sewn.values vertex - last.sewn.values patch.cut.anchor
    have leftBound := CachedSample.build_relative_normSq_le (patch := patch) (localValues := leftLocal) leftPaid vertex
    have rightBound :=
      CachedSample.build_relative_normSq_le (patch := patch) (localValues := rightLocal) rightPaid vertex
    have scalar : PrimitivePoint.Bounded ⟨leftValue, rightValue⟩ vertexBound :=
      ⟨(normSq_eq_canonical leftValue).symm.trans_le leftBound,
        (normSq_eq_canonical rightValue).symm.trans_le rightBound⟩
    exact (congrArg (fun value => PrimitivePoint.Bounded value vertexBound)
      (sample.values_eq vertex)).mpr scalar
  have generatorPaid := GeneratorBounds.CutBoundaryWord.AreaSample.values_bounded reading.wordArea
    prepared.1.pairing prepared.1.word_eq (fun edge _ => ⟨vertexPaid edge.start, vertexPaid edge.finish⟩)
  intro magnitude
  refine ⟨?_, ?_, ?_⟩
  · intro face corner
    exact ⟨(localBound _ (leftPaid face 0 corner)).trans localLe,
      (localBound _ (rightPaid face 0 corner)).trans localLe⟩
  · intro vertex
    rw [relative_eq]
    exact WordErrors.PrimitivePoint.Bounded.mono (vertexPaid vertex) vertexLe
  · intro index
    have nonnegative : 0 ≤ 4 * vertexBound :=
      mul_nonneg_direct (by decide) (sq_nonneg_direct ((patch.faceIndices.length : Rational) * span))
    exact WordErrors.PrimitivePoint.Bounded.mono
      (NormalFormArea.bounded reading.normalArea dual nonnegative generatorPaid index) scaleLe

end Purelib.Topology.Surface.Sewing.Bilinear.Samples
