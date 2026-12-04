module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Interior
public import Purelib.Geometry.Rational.Plane.Turn.Direction.Fan
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # A geometric uniqueness certificate for original sewn tangent cuts -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane
open Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Plane.Point.RationalMap.Affine (rayPoint)
open Purelib.Topology.Surface.Triangulation (Corner VertexLink)

variable {bankCount vertexCount : Nat} {strips : Fin bankCount → GraphStrip}
  {cuts : Fin bankCount → List Rational} {points : Fin vertexCount → Point Rational}
  {layout : Sewing strips cuts points}

/-- The original strict source triangle images of different face occurrences are disjoint. -/
public abbrev StrictImagesDisjoint (layout : Sewing strips cuts points) :=
  ∀ first last : Corner layout.triangulation, first.face ≠ last.face → ∀ physical : Point Rational,
    StrictSourceImage first physical → StrictSourceImage last physical → False

/-- The normalized original outgoing and backwards rays preserve the actual physical orientation. -/
private theorem physical_proper (first last : Pair Rational 1) (firstNonzero : first ≠ 0) (lastNonzero : last ≠ 0)
    (proper : 0 < Direction.cross (Direction.ofPair first firstNonzero) (Direction.ofPair last lastNonzero)) :
    0 < positionDeterminant ⟨first.re, first.im⟩ ⟨last.re, last.im⟩ := by
  have factors := Arithmetic.mul_pos_direct
    (Field.inv_pos_direct (Pair.l1Norm_pos _ firstNonzero)) (Field.inv_pos_direct (Pair.l1Norm_pos _ lastNonzero))
  have result := proper.trans_eq (Direction.cross_ofPair first last firstNonzero lastNonzero)
  exact Arithmetic.pos_of_mul_pos_right_direct result factors.le

/-- Restoring the positive length of an original outgoing ray preserves its strict determinant. -/
private theorem physical_right (first ray : Pair Rational 1) (nonzero : first ≠ 0)
    (strict : 0 < (Direction.ofPair first nonzero).value.re * ray.im -
      (Direction.ofPair first nonzero).value.im * ray.re) :
    0 < positionDeterminant ⟨first.re, first.im⟩ ⟨ray.re, ray.im⟩ := by
  let normalized := (Direction.ofPair first nonzero).value
  have restored := Direction.ofPair_rescale first nonzero
  have horizontal : first.re = first.l1Norm * normalized.re := congrArg Pair.re restored
  have vertical : first.im = first.l1Norm * normalized.im := congrArg Pair.im restored
  have original : positionDeterminant ⟨first.re, first.im⟩ ⟨ray.re, ray.im⟩ =
      first.l1Norm * (normalized.re * ray.im - normalized.im * ray.re) := by
    dsimp only [positionDeterminant]
    rw [horizontal, vertical]
    ring1
  exact (Arithmetic.mul_pos_direct (Pair.l1Norm_pos _ nonzero) strict).trans_eq original.symm

/-- Restoring the positive length of an original backwards ray preserves its strict determinant. -/
private theorem physical_left (ray last : Pair Rational 1) (nonzero : last ≠ 0)
    (strict : 0 < ray.re * (Direction.ofPair last nonzero).value.im -
      ray.im * (Direction.ofPair last nonzero).value.re) :
    0 < positionDeterminant ⟨ray.re, ray.im⟩ ⟨last.re, last.im⟩ := by
  let normalized := (Direction.ofPair last nonzero).value
  have restored := Direction.ofPair_rescale last nonzero
  have horizontal : last.re = last.l1Norm * normalized.re := congrArg Pair.re restored
  have vertical : last.im = last.l1Norm * normalized.im := congrArg Pair.im restored
  have original : positionDeterminant ⟨ray.re, ray.im⟩ ⟨last.re, last.im⟩ =
      last.l1Norm * (ray.re * normalized.im - ray.im * normalized.re) := by
    dsimp only [positionDeterminant]
    rw [horizontal, vertical]
    ring1
  exact (Arithmetic.mul_pos_direct (Pair.l1Norm_pos _ nonzero) strict).trans_eq original.symm

/-- Overlapping original half-open tangent sectors produce a common actual strict physical interior point.

The exact rational perturbation of the common cut supplies one strict ray.
The minimum of the two finite chart radii selects a single positive step.
Both witnesses retain the original source triangle and map to that same
physical point in the original sewing.
-/
public def sharedInteriorOfCut (jets : EdgeJetBank layout)
    (first last : Corner layout.triangulation) (same : first.vertex = last.vertex)
    (outNonzero : ∀ corner, jets.outgoingVelocity (parameter := (1 : Rational)) corner ≠ 0)
    (backNonzero : ∀ corner, jets.backwardsVelocity (parameter := (1 : Rational)) corner ≠ 0)
    (cut : Direction 1)
    (firstProper : 0 < Direction.cross (Direction.ofPair (jets.outgoingVelocity first) (outNonzero first))
      (Direction.ofPair (jets.backwardsVelocity first) (backNonzero first)))
    (lastProper : 0 < Direction.cross (Direction.ofPair (jets.outgoingVelocity last) (outNonzero last))
      (Direction.ofPair (jets.backwardsVelocity last) (backNonzero last)))
    (firstInside : 0 ≤ Direction.cross (Direction.ofPair (jets.outgoingVelocity first) (outNonzero first)) cut ∧
      0 < Direction.cross cut (Direction.ofPair (jets.backwardsVelocity first) (backNonzero first)))
    (lastInside : 0 ≤ Direction.cross (Direction.ofPair (jets.outgoingVelocity last) (outNonzero last)) cut ∧
      0 < Direction.cross cut (Direction.ofPair (jets.backwardsVelocity last) (backNonzero last))) :
    (physical : Point Rational) × StrictSourceImage first physical × StrictSourceImage last physical := by
  let firstOut := jets.outgoingVelocity (parameter := (1 : Rational)) first
  let firstBack := jets.backwardsVelocity (parameter := (1 : Rational)) first
  let lastOut := jets.outgoingVelocity (parameter := (1 : Rational)) last
  let lastBack := jets.backwardsVelocity (parameter := (1 : Rational)) last
  let strict := Direction.strictOverlap (Direction.ofPair firstOut (outNonzero first))
    (Direction.ofPair firstBack (backNonzero first)) (Direction.ofPair lastOut (outNonzero last))
    (Direction.ofPair lastBack (backNonzero last)) cut firstProper lastProper firstInside lastInside
  let ray : Point Rational := ⟨strict.val.re, strict.val.im⟩
  let firstInterval := strictInteriorRay jets first ray
    (physical_proper firstOut firstBack (outNonzero first) (backNonzero first) firstProper)
    ⟨physical_right firstOut strict.val (outNonzero first) strict.property.1,
      physical_left strict.val firstBack (backNonzero first) strict.property.2.1⟩
  let lastInterval := strictInteriorRay jets last ray
    (physical_proper lastOut lastBack (outNonzero last) (backNonzero last) lastProper)
    ⟨physical_right lastOut strict.val (outNonzero last) strict.property.2.2.1,
      physical_left strict.val lastBack (backNonzero last) strict.property.2.2.2⟩
  let time := min firstInterval.radius lastInterval.radius
  have positive := Basic.lt_min firstInterval.positive lastInterval.positive
  let firstSample := strictInteriorPoint first ray firstInterval time positive (Basic.min_le_left _ _)
  let lastSample := strictInteriorPoint last ray lastInterval time positive (Basic.min_le_right _ _)
  have original := congrArg (fun vertex => rayPoint (points vertex) ray time) same
  exact ⟨rayPoint (points first.vertex) ray time, firstSample, original.symm ▸ lastSample⟩

/-- In an embedded checked sewing, a half-open cut belongs to at most one original sector at the same vertex. -/
public theorem unique_cut_of_disjoint (jets : EdgeJetBank layout) (disjoint : StrictImagesDisjoint layout)
    (first last : Corner layout.triangulation) (same : first.vertex = last.vertex)
    (outNonzero : ∀ corner, jets.outgoingVelocity (parameter := (1 : Rational)) corner ≠ 0)
    (backNonzero : ∀ corner, jets.backwardsVelocity (parameter := (1 : Rational)) corner ≠ 0)
    (cut : Direction 1)
    (firstProper : 0 < Direction.cross (Direction.ofPair (jets.outgoingVelocity first) (outNonzero first))
      (Direction.ofPair (jets.backwardsVelocity first) (backNonzero first)))
    (lastProper : 0 < Direction.cross (Direction.ofPair (jets.outgoingVelocity last) (outNonzero last))
      (Direction.ofPair (jets.backwardsVelocity last) (backNonzero last)))
    (firstInside : 0 ≤ Direction.cross (Direction.ofPair (jets.outgoingVelocity first) (outNonzero first)) cut ∧
      0 < Direction.cross cut (Direction.ofPair (jets.backwardsVelocity first) (backNonzero first)))
    (lastInside : 0 ≤ Direction.cross (Direction.ofPair (jets.outgoingVelocity last) (outNonzero last)) cut ∧
      0 < Direction.cross cut (Direction.ofPair (jets.backwardsVelocity last) (backNonzero last))) :
    first = last := by
  by_cases face : first.face = last.face
  · apply Corner.ext face
    apply Corner.vertex_injective layout.distinctFaces first.face
    have original := congrArg (fun face => layout.triangulation.faces face) face.symm
    change _ = Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces.corner (layout.triangulation.faces first.face)
      last.position
    exact same.trans (congrArg (fun face => Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces.corner face
      last.position) original)
  · let found := sharedInteriorOfCut jets first last same outNonzero backNonzero cut
      firstProper lastProper firstInside lastInside
    exact False.elim (disjoint first last face found.1 found.2.1 found.2.2)

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
