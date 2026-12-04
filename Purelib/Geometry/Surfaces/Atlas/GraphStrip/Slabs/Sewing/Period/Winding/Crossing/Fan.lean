module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Crossing
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Geodesic
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Interior.Fan
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Winding
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Data.Vector.Dependent
import Purelib.Tactic.Ring

/-! # Original boundary corner scans from the retained physical vertex fans -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJetBank

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Path (Sample)
open Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Gaussian.Path.Segment
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → TurnPrepared
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {accepted : prepared.Accepted} (jets : EdgeJetBank layout)
  (index : Fin layout.triangulation.boundary.length)

local notation "surface" => (prepared.manifold accepted)
local notation "orders" => (Purelib.Data.Vector.Basic.vectorOfFn layout.incidence.property.linkOrder)
local notation "exterior" => (jets.exterior prepared accepted)
local notation "link" => (Manifold.links surface (Subtype.val (Manifold.boundaryFinish surface index)))
local notation "incoming" => (Pair.mk (Point.x (BoundaryJets.incomingRay exterior index))
  (Point.y (BoundaryJets.incomingRay exterior index)) : Pair Rational 1)
local notation "outgoing" => (Pair.mk (Point.x (BoundaryJets.outgoingRay exterior index))
  (Point.y (BoundaryJets.outgoingRay exterior index)) : Pair Rational 1)

attribute [local irreducible] Gluing.ofTriangulation in
/-- The incoming boundary scan reads the negated backwards ray of the original link's first corner. -/
private theorem incomingRay_eq : -incoming = jets.backwardsVelocity (link).first := by
  have first := (surface).boundaryFinish_first index
  rw [first]
  unfold BoundaryJets.incomingRay backwardsVelocity
  rw [Corner.previous_next, exterior_get]
  rfl

attribute [local irreducible] Gluing.ofTriangulation in
/-- The outgoing boundary scan reads the forward ray of the original link's final corner. -/
private theorem outgoingRay_eq : outgoing = jets.outgoingVelocity (link).last := by
  rw [(surface).boundaryFinish_last index]
  unfold BoundaryJets.outgoingRay outgoingVelocity
  rw [exterior_get, (exterior).boundary.traversal_forward]
  rfl

/-- The first ray of the original retained connector is nonzero. -/
public theorem exteriorIncoming_ne : incoming ≠ 0 := by
  intro zero
  have negated : -incoming = 0 := by
    rw [zero]
    apply Pair.ext <;> change -(0 : Rational) = 0 <;> ring1
  exact jets.backwardsVelocity_ne (link).first ((incomingRay_eq jets index).symm.trans negated)

/-- The second ray of the original retained connector is nonzero. -/
public theorem exteriorOutgoing_ne : outgoing ≠ 0 :=
  fun zero => jets.outgoingVelocity_ne (link).last ((outgoingRay_eq jets index).symm.trans zero)

/-- Normalization of the original negated ray gives the opposite initial direction. -/
private theorem oppositeValue_of_negatedRay {initial : Direction 1} {ray candidate : Pair Rational 1}
    (nonzero : ray ≠ 0) (negated : -ray = candidate) (initialRead : initial = Direction.ofPair ray nonzero) :
    Direction.normalizedPair candidate = initial.opposite.value := by
  have normalized : Direction.normalizedPair (-ray) = (Direction.ofPair ray nonzero).opposite.value :=
    congrArg Direction.value (Direction.ofPair_neg ray nonzero)
  have opposite := congrArg (fun direction : Direction 1 => direction.opposite.value) initialRead
  exact (congrArg Direction.normalizedPair negated).symm.trans (normalized.trans opposite.symm)

/-- The original affine corner scan reads its own physical link's signed complement.

The initial and terminal scan rays are the exact tangent caches at the
underlying boundary slots, and the link's first and last occurrences
identify those endpoints. The same nonreversal check handles both
positive and negative exterior turns and a straight subdivision.
-/
public theorem nativeCorner_turn
    (disjoint : StrictImagesDisjoint layout)
    (comparison : Comparison ((exterior).nativeCornerEdge index) 1)
    (noReversal : (Direction.ofPair incoming (jets.exteriorIncoming_ne index)).opposite ≠
      Direction.ofPair outgoing (jets.exteriorOutgoing_ne index)) :
    comparison.traversal.turn =
      Lifted.compose (Lifted.halfTurn comparison.traversal.positive)
        (Lifted.sum comparison.traversal.positive
          (sectorTurn comparison.traversal.positive (jets.outgoingDirection jets.outgoingVelocity_ne)
            (jets.backwardsDirection jets.backwardsVelocity_ne))
          (orders ((surface).boundaryStart ((surface).nextBoundary index)).val).corners).inverse := by
  let first : Canonical := ⟨((exterior).incomingRay index).x, ((exterior).incomingRay index).y⟩
  let last : Canonical := ⟨((exterior).outgoingRay index).x, ((exterior).outgoingRay index).y⟩
  have ends := Comparison.raySegment_directions incoming outgoing
    (jets.exteriorIncoming_ne index) (jets.exteriorOutgoing_ne index) comparison
  have outward : jets.outgoingDirection jets.outgoingVelocity_ne (link).last =
      comparison.traversal.terminal.direction := by
    apply Direction.ext
    exact (congrArg Direction.normalizedPair (outgoingRay_eq jets index)).symm.trans
      (congrArg Direction.value ends.2).symm
  have returning : jets.backwardsDirection jets.backwardsVelocity_ne (link).first =
      comparison.traversal.initial.direction.opposite :=
    Direction.ext (oppositeValue_of_negatedRay (jets.exteriorIncoming_ne index)
      (incomingRay_eq jets index) ends.1)
  have nonOpposite : comparison.traversal.initial.direction.opposite ≠ comparison.traversal.terminal.direction :=
    fun equal => noReversal ((congrArg Direction.opposite ends.1).symm.trans (equal.trans ends.2))
  let finish := (surface).boundaryFinish index
  let order := orders finish.val
  let retained : VertexLink layout.incidence.property finish.val order := link
  have read := Preparation.openFan_turn (prepared := prepared) (accepted := accepted)
    (edge := (exterior).nativeCornerEdge index) (vertex := finish.val) (order := order)
    jets jets.outgoingVelocity_ne jets.backwardsVelocity_ne
    disjoint retained finish.property jets.directions_proper
    first last (coordinate_real first last) (coordinate_imaginary first last)
    (coordinate_parameters first last).1 (coordinate_parameters first last).2
    comparison outward returning nonOpposite
  have same : ((surface).boundaryStart ((surface).nextBoundary index)).val = ((surface).boundaryFinish index).val :=
    ((surface).boundaryStart_vertex _).trans (((surface).nextBoundary_endpoints index).trans
      ((surface).boundaryFinish_vertex _).symm)
  rw [same]
  exact read

/-- Positive quotient clearing preserves the original sample direction. -/
private theorem curveSample_direction {curve : RationalCurve}
    (saved : TurnPrepared curve 0 1) (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    {tag : Rational} (sample : Sample saved.edge 1 tag) (same : tag = time)
    (raw : Pair Rational 1) (position : saved.position 1 time = raw) (nonzero : raw ≠ 0) :
    sample.direction = Direction.ofPair raw nonzero := by
  let scale := (curve.denominatorAt time).normSq
  have positive : 0 < scale := saved.scale_positive time defined
  have read : Path.value saved.edge 1 tag = Pair.scale scale raw := by
    rw [same, saved.value_eq 1 time defined, position]
  exact sample.direction_eq.symm.trans
    ((Direction.ext (congrArg Direction.normalizedPair read)).trans
      (Direction.ofPair_scale scale positive raw nonzero))

/-- A native sample reads the same normalized physical tangent on the original clock. -/
private theorem tangentSample_direction {corner : Corner layout.triangulation}
    (jet : EdgeJet layout corner) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    {tag : Rational} (sample : Sample jet.tangentSource.edge 1 tag) (same : tag = time)
    (nonzero : (⟨(jet.first.tangent time).re, (jet.first.tangent time).im⟩ : Pair Rational 1) ≠ 0) :
    sample.direction = Direction.ofPair ⟨(jet.first.tangent time).re, (jet.first.tangent time).im⟩ nonzero := by
  refine curveSample_direction jet.tangentSource time
    (jet.first.tangentCurve_defined time (jet.defined time lower upper)) sample same _ ?_ nonzero
  change (⟨(jet.first.tangentCurve.point time).re, (jet.first.tangentCurve.point time).im⟩ : Pair Rational 1) = _
  rw [jet.first.tangentCurve_point]

/-- The native sides and following original affine corners join at the retained physical rays. -/
public theorem nativeScan_joins
    (scans : ∀ item, Comparison ((exterior).nativeSourceEdge item) 1) :
    (scans (.inl index)).traversal.terminal.direction = (scans (.inr index)).traversal.initial.direction ∧
    (scans (.inr index)).traversal.terminal.direction =
      (scans (.inl ((exterior).boundary.traversal.forward index))).traversal.initial.direction := by
  let first := (exterior).edges.get index
  let last := (exterior).edges.get ((exterior).boundary.traversal.forward index)
  let before : Comparison first.tangentSource.edge 1 := scans (.inl index)
  let after : Comparison last.tangentSource.edge 1 := scans (.inl ((exterior).boundary.traversal.forward index))
  have firstEnd := (Boundary.comparison_unit first.tangentSource before).2
  have lastStart := (Boundary.comparison_unit last.tangentSource after).1
  have corner := Comparison.raySegment_directions incoming outgoing
    (jets.exteriorIncoming_ne index) (jets.exteriorOutgoing_ne index) (scans (.inr index))
  constructor
  · exact (tangentSample_direction first 1 (by decide +kernel) (by decide +kernel)
      before.traversal.terminal firstEnd (jets.exteriorIncoming_ne index)).trans corner.1.symm
  · exact corner.2.trans (tangentSample_direction last 0 (by decide +kernel) (by decide +kernel)
      after.traversal.initial lastStart (jets.exteriorOutgoing_ne index)).symm

/-- The cyclic original native scan word retains the exact lifted component charge. -/
public theorem nativeComponent_lift
    (scans : ∀ item, Comparison ((exterior).nativeSourceEdge item) 1)
    (component : Component (exterior).boundary.traversal) :
    let items := (exterior).calibratedComponentWord component
    let positive : (0 : Rational) < 1 := by decide +kernel
    Lifted.sum positive (fun item => (scans item).traversal.turn) items =
      Lifted.integerTurns positive ((items.map fun item => (scans item).traversal.crossings).foldl Int.add 0) := by
  have read := @BoundaryJets.component_lift_of_joins bankCount vertexCount strips cuts points layout
    identifications prepared accepted exterior (exterior).nativeSourceEdge scans
    (fun index => @EdgeJetBank.nativeScan_joins bankCount vertexCount strips cuts points layout
      identifications prepared accepted jets index scans) component
  exact read

/-- The corner entry in the original metric-free scan table is the complement of its physical fan. -/
public theorem nativeCornerScan_turn
    (disjoint : StrictImagesDisjoint layout)
    (scans : ∀ item, Comparison ((exterior).nativeSourceEdge item) 1)
    (noReversal : (Direction.ofPair incoming (jets.exteriorIncoming_ne index)).opposite ≠
      Direction.ofPair outgoing (jets.exteriorOutgoing_ne index)) :
    let comparison := scans (.inr index)
    comparison.traversal.turn =
      Lifted.compose (Lifted.halfTurn comparison.traversal.positive)
        (Lifted.sum comparison.traversal.positive jets.nativeSector
          (orders ((surface).boundaryStart ((surface).nextBoundary index)).val).corners).inverse := by
  let comparison : Comparison ((exterior).nativeCornerEdge index) 1 := scans (.inr index)
  have read := @EdgeJetBank.nativeCorner_turn bankCount vertexCount strips cuts points layout
    identifications prepared accepted jets index disjoint comparison noReversal
  exact read

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJetBank
