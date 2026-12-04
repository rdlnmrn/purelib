module

public import Purelib.Data.List.Bijection
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.FaceChain
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Budget
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Components
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Resolution
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Component readback along an original implicit face -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.Transition

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.List.Bijection (ListBijection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)
open SectionVolume (ObservationComparison)

namespace FaceChain

variable {box : Box} {leftInput rightInput : SectionInput box} {equation : Sparse Rational 3}
  {left : Prepared leftInput equation} {right : Prepared rightInput equation}
  {proposal : MeshProposal right.flat.source}
  {index : Fin left.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift left index weights} {saved : SecantRanges equation box} {first last : ConvexWeights}
  (chain : FaceChain seed right saved first last)

/-- Locate a sufficiently deep sample of the original face in the independently prepared target mesh.

The cached polynomial reading pays the target's original clearance.
The target keeps the precise fiber and face of that reading.
-/
public def locateSampleRight {target : ConvexWeights} {depth : Nat}
    (sample : (seed.withWeights target).CrossingSample depth) (sufficient : chain.depth ≤ depth) :
    LocatedFace right sample.point :=
  let small := (chain.sampleResidual_abs_lt sample sufficient).trans_le (Basic.min_le_right _ _)
  right.locateNearFace sample.point sample.inside (sample.value_eq ▸ small)

/-- Locate the actual retained chain node in the independently prepared target mesh. -/
public def locateRight (part : Fin (2 ^ chain.depth + 1)) :
    LocatedFace right (chain.sample part).point :=
  chain.locateSampleRight (chain.sample part) (Nat.le_refl _)

/-- Two presented samples with paid weight distance locate in the same checked target component.

Each sample belongs to the same original lifted face. The depths need
only meet the common finite bound. The actual ambient segment is split
in the target's original partition and connects the two observed faces.
-/
public theorem component_eq_of_samples (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence)
    {source target : ConvexWeights} {firstDepth lastDepth : Nat}
    (start : (seed.withWeights source).CrossingSample firstDepth)
    (finish : (seed.withWeights target).CrossingSample lastDepth)
    (locatedStart : LocatedFace right start.point) (locatedFinish : LocatedFace right finish.point)
    (firstSufficient : chain.depth ≤ firstDepth) (lastSufficient : chain.depth ≤ lastDepth)
    (near : weightGap source target ≤ 5 * (1 / 2 : Rational) ^ chain.depth) :
    partition.root locatedStart.index = partition.root locatedFinish.index := by
  let residual := saved.segmentResidual start.inside finish.inside ⟨start.bracket.lowerValue, start.value_eq⟩
  have small := (chain.segmentResidual_lt start finish firstSufficient lastSufficient near).trans_le
    (Basic.min_le_right _ _)
  let compare := ObservationComparison.ofResidual right.sectionsReady right.proper right.clearance
    right.checkedFaces locatedStart.original locatedFinish.original residual small
  exact component_eq_of_covered_segment mesh partition locatedStart locatedFinish compare

/-- Every retained node of an original face chain maps to the same checked target component.

The two endpoint nodes read the supplied original convex tuples. At
each adjacent leg the originally paid segment remains in the same
component of the independently prepared target mesh.
-/
public theorem component_eq (mesh : SectionMesh proposal) (partition : ComponentPartition mesh.manifold.incidence)
    (part : Fin (2 ^ chain.depth + 1)) :
    partition.root (chain.locateRight 0).index = partition.root (chain.locateRight part).index := by
  induction part using Fin.induction with
  | zero => rfl
  | succ part previous =>
    exact previous.trans (chain.component_eq_of_samples mesh partition
      (chain.sample part.castSucc) (chain.sample part.succ) (chain.locateRight part.castSucc)
      (chain.locateRight part.succ) (Nat.le_refl _) (Nat.le_refl _) (chain.adjacentGap part))

/-- Pointwise equal convex tuples fit every finite weight-distance allowance. -/
private theorem weightGap_le_of_eq (source target : ConvexWeights)
    (same : ∀ slot, source.val slot = target.val slot) (depth : Nat) :
    weightGap source target ≤ 5 * (1 / 2 : Rational) ^ depth := by
  have zero : weightGap source target = 0 := by
    rw [weightGap_eq, sumFin_congr (right := fun _ => (0 : Rational))]
    · decide +kernel
    · intro slot
      rw [same slot, sub_self]
      decide +kernel
  rw [zero]
  exact Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.pow_nonneg_direct (by decide +kernel) _)

/-- The component comparison applies to independently refined samples at the supplied endpoint weights.

Intermediate grid nodes are used only in the proof. The readbacks at
the two endpoint samples keep their actual depths and original target
locations.
-/
public theorem component_eq_endpoints (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence) {firstDepth lastDepth : Nat}
    (start : (seed.withWeights first).CrossingSample firstDepth)
    (finish : (seed.withWeights last).CrossingSample lastDepth)
    (locatedStart : LocatedFace right start.point) (locatedFinish : LocatedFace right finish.point)
    (firstSufficient : chain.depth ≤ firstDepth) (lastSufficient : chain.depth ≤ lastDepth) :
    partition.root locatedStart.index = partition.root locatedFinish.index := by
  let final := Fin.last (2 ^ chain.depth)
  have starts := chain.component_eq_of_samples mesh partition start (chain.sample 0)
    locatedStart (chain.locateRight 0) firstSufficient (Nat.le_refl _)
    (weightGap_le_of_eq first (chain.atWeights 0) (fun slot => (chain.atWeights_zero slot).symm) chain.depth)
  have finishes := chain.component_eq_of_samples mesh partition (chain.sample final) finish
    (chain.locateRight final) locatedFinish (Nat.le_refl _) lastSufficient
    (weightGap_le_of_eq (chain.atWeights final) last chain.atWeights_last chain.depth)
  exact starts.trans ((chain.component_eq mesh partition final).trans finishes)

end FaceChain

variable {box : Box} {leftInput rightInput : SectionInput box} {equation : Sparse Rational 3}
  {left : Prepared leftInput equation} {right : Prepared rightInput equation}
  {leftProposal : MeshProposal left.flat.source} {rightProposal : MeshProposal right.flat.source}

/-- Use the first original directed edge midpoint as the reference point of a face. -/
private def referenceWeights : ConvexWeights := midpointWeights 0

/-- Lift the reference point using the original source face. -/
private def referenceLift (left : Prepared leftInput equation) (index : Fin left.flat.faceCount) :
    FaceLift left index referenceWeights.val :=
  left.liftFace index referenceWeights.val referenceWeights.property.1 referenceWeights.property.2

/-- Prepare the common component comparison depth of the given original face. -/
private def referenceChain (left : Prepared leftInput equation) (right : Prepared rightInput equation)
    (saved : SecantRanges equation box) (index : Fin left.flat.faceCount) :
    FaceChain (referenceLift left index) right saved referenceWeights referenceWeights :=
  FaceChain.prepare (referenceLift left index) right saved referenceWeights referenceWeights

/-- Compute a sufficient depth for transporting the component of an original face. -/
public def componentDepth (left : Prepared leftInput equation) (right : Prepared rightInput equation)
    (saved : SecantRanges equation box) (index : Fin left.flat.faceCount) : Nat :=
  (referenceChain left right saved index).depth

/-- Transport a source face to its target component using one original fiber sample.

The source and target are independently prepared from the same original
equation. The result is the target partition's actual component root.
-/
public def componentMap (left : Prepared leftInput equation) (right : Prepared rightInput equation)
    (saved : SecantRanges equation box) {proposal : MeshProposal right.flat.source} (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence) (index : Fin left.flat.faceCount) :
    Fin right.flat.faceCount :=
  let chain := referenceChain left right saved index
  let sample := ((referenceLift left index).withWeights referenceWeights).crossingSample chain.depth
  partition.root (chain.locateSampleRight sample (Nat.le_refl _)).index

/-- Every component map value is an actual selected root in its target. -/
public theorem componentMap_root (saved : SecantRanges equation box) (mesh : SectionMesh rightProposal)
    (partition : ComponentPartition mesh.manifold.incidence) (index : Fin left.flat.faceCount) :
    partition.root (componentMap left right saved mesh partition index) =
      componentMap left right saved mesh partition index :=
  partition.root_root _

/-- Recover the original supplied weight family from its checked face occurrence. -/
private def suppliedWeights {index : Fin left.flat.faceCount} {weights : Fin 3 → Rational}
    (lifted : FaceLift left index weights) : ConvexWeights :=
  ⟨weights, (fun slot => lifted.weights_eq slot ▸ lifted.coordinates.property.1 slot),
    (sumFin_congr fun slot => (lifted.weights_eq slot).symm).trans lifted.coordinates.property.2.1⟩

/-- Two retained samples at a common depth agree if their original linear points agree. -/
private theorem same_sample_point {first last : Fin left.flat.faceCount}
    {firstWeights lastWeights : Fin 3 → Rational}
    {source : FaceLift left first firstWeights} {target : FaceLift left last lastWeights} {depth : Nat}
    (start : source.CrossingSample depth) (finish : target.CrossingSample depth)
    (same : left.linearPosition first firstWeights = left.linearPosition last lastWeights) (axis : Fin 3) :
    start.point axis = finish.point axis :=
  let points := source.sample_eq_of_linearPosition_eq target same depth
  (start.sample_eq axis).trans
    ((congrArg (fun value => spatialCoordinate value axis) points).trans (finish.sample_eq axis).symm)

/-- Any sufficiently deep original sample of the face locates in its transported target component.

The supplied convex point and its exact target location are retained.
The ambient chain through the same source face lets the target select
its own incident cells at every intermediate sample.
-/
public theorem componentMap_eq_of_sample (saved : SecantRanges equation box) (mesh : SectionMesh rightProposal)
    (partition : ComponentPartition mesh.manifold.incidence) {index : Fin left.flat.faceCount}
    {weights : Fin 3 → Rational} {lifted : FaceLift left index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) (found : LocatedFace right sample.point)
    (sufficient : componentDepth left right saved index ≤ depth) :
    componentMap left right saved mesh partition index = partition.root found.index := by
  let seed := referenceLift left index
  let base := referenceChain left right saved index
  let compared := base.withEndpoints referenceWeights (suppliedWeights lifted)
  let first := (seed.withWeights referenceWeights).crossingSample base.depth
  let last := (seed.withWeights (suppliedWeights lifted)).crossingSample depth
  let firstLocation := base.locateSampleRight first (Nat.le_refl _)
  let lastLocation := base.locateSampleRight last sufficient
  have equal : ∀ axis, last.point axis = sample.point axis := same_sample_point last sample rfl
  exact (compared.component_eq_endpoints mesh partition first last firstLocation lastLocation
    (Nat.le_refl _) sufficient).trans
      (component_eq_of_same_point mesh partition lastLocation found equal)

/-- An actual original paired edge preserves the transported target component.

The matched occurrences independently prepare their common physical
midpoint at one sufficient depth, so that both original target
observations are the same ambient point.
-/
public theorem componentMap_eq_of_mate (saved : SecantRanges equation box) (leftMesh : SectionMesh leftProposal)
    (rightMesh : SectionMesh rightProposal) (partition : ComponentPartition rightMesh.manifold.incidence)
    (source target : Corner leftMesh.owner) (matched : leftMesh.manifold.incidence.mate source = some target) :
    componentMap left right saved rightMesh partition source.face =
      componentMap left right saved rightMesh partition target.face := by
  let first := referenceChain left right saved source.face
  let last := referenceChain left right saved target.face
  let depth := max first.depth last.depth
  have firstDepth : first.depth ≤ depth := Purelib.Data.Nat.Order.le_max_left _ _
  have lastDepth : last.depth ≤ depth := Purelib.Data.Nat.Order.le_max_right _ _
  let start := ((referenceLift left source.face).withWeights (midpointWeights source.position)).crossingSample depth
  let finish := ((referenceLift left target.face).withWeights (midpointWeights target.position)).crossingSample depth
  let sourceLocation := first.locateSampleRight start firstDepth
  let targetLocation := last.locateSampleRight finish lastDepth
  have same := same_sample_point start finish (linearPosition_mate_midpoint left leftMesh source target matched)
  exact (componentMap_eq_of_sample saved rightMesh partition start sourceLocation firstDepth).trans
    ((component_eq_of_same_point rightMesh partition sourceLocation targetLocation same).trans
      (componentMap_eq_of_sample saved rightMesh partition finish targetLocation lastDepth).symm)

/-- The target component is independent of the chosen face in the source component. -/
public theorem componentMap_eq_of_root (saved : SecantRanges equation box) (leftMesh : SectionMesh leftProposal)
    (rightMesh : SectionMesh rightProposal) (source : ComponentPartition leftMesh.manifold.incidence)
    (target : ComponentPartition rightMesh.manifold.incidence) (first last : Fin left.flat.faceCount)
    (same : source.root first = source.root last) :
    componentMap left right saved rightMesh target first =
      componentMap left right saved rightMesh target last := by
  let walk := source.connect first last same
  exact walk.preserves (fun face =>
    componentMap left right saved rightMesh target first = componentMap left right saved rightMesh target face)
    (fun start finish matched previous =>
      previous.trans (componentMap_eq_of_mate saved leftMesh rightMesh target start finish matched)) rfl

/-- Two locations of one sufficiently accurate original observation belong to corresponding components.

The cached residual pays the original ambient segment from the observation
to a sample of its source lift. The target can use a different containing
cell, and both of its retained locations still belong to its same component.
-/
public theorem componentMap_eq_of_observation (mesh : SectionMesh rightProposal)
    (partition : ComponentPartition mesh.manifold.incidence) {saved : SecantRanges equation box}
    {requestedGap : Rational} (budget : ReturnBudget right left saved requestedGap) {point : Fin 3 → Rational}
    (source : LocatedFace left point) (target : LocatedFace right point)
    (value : {read : Rational // read = equation.eval point}) (small : ratAbs value.val ≤ budget.residual) :
    componentMap left right saved mesh partition source.index = partition.root target.index := by
  let lift := source.lift
  let floor := max (lift.residualDepth right.clearance.margin) (bracketDepth budget.clockWidth)
  let depth := max floor (componentDepth left right saved source.index)
  have enough : floor ≤ depth := Purelib.Data.Nat.Order.le_max_left _ _
  let sample := lift.crossingSample depth
  have paid := sample.residual_lt right.clearance.positive ((Purelib.Data.Nat.Order.le_max_left _ _).trans enough)
  have width := sample.width_lt budget.clockWidth_pos ((Purelib.Data.Nat.Order.le_max_right _ _).trans enough)
  let located := right.locateNearFace sample.point sample.inside (sample.value_eq ▸ paid)
  have close := budget.sampleGap_le source value small sample width.le
  let residual := saved.segmentResidual target.original.insideBox sample.inside value
  have covered : residual.bound < right.clearance.margin :=
    (residual.bound_eq.trans_le (budget.segmentAllowance_le _ _ _ small close)).trans_lt
      (Field.half_lt_self right.clearance.positive)
  let comparison := ObservationComparison.ofResidual right.sectionsReady right.proper right.clearance
    right.checkedFaces target.original located.original residual covered
  have toSample := componentMap_eq_of_sample saved mesh partition sample located
    (Purelib.Data.Nat.Order.le_max_right _ _)
  exact toSample.trans (component_eq_of_covered_segment mesh partition target located comparison).symm

/-- Every exact original rational zero lies in corresponding components of the two independently prepared meshes. -/
public theorem componentMap_eq_at_zero (saved : SecantRanges equation box) (mesh : SectionMesh rightProposal)
    (partition : ComponentPartition mesh.manifold.incidence) (point : Fin 3 → Rational)
    (inside : box.Contains point) (zero : equation.eval point = 0) :
    componentMap left right saved mesh partition (left.locateFace point inside zero).index =
      partition.root (right.locateFace point inside zero).index := by
  let budget := ReturnBudget.prepare right left saved 1 (by decide +kernel)
  have small : ratAbs (0 : Rational) ≤ budget.residual :=
    (show ratAbs (0 : Rational) = 0 by decide +kernel).trans_le budget.residual_pos.le
  exact componentMap_eq_of_observation mesh partition budget (left.locateFace point inside zero)
    (right.locateFace point inside zero) ⟨0, zero.symm⟩ small

/-- Transporting an original component to the target and back recovers its source root.

The original finite round trip uses sufficient depths for both
directions. Its source segment keeps the actual return in the
starting component, and target transport is constant on the actual
mate walks of either mesh.
-/
public theorem componentMap_roundTrip (saved : SecantRanges equation box) (leftMesh : SectionMesh leftProposal)
    (rightMesh : SectionMesh rightProposal) (source : ComponentPartition leftMesh.manifold.incidence)
    (target : ComponentPartition rightMesh.manifold.incidence) (index : Fin left.flat.faceCount) :
    componentMap right left saved leftMesh source (componentMap left right saved rightMesh target index) =
      source.root index := by
  let budget := ReturnBudget.prepare left right saved 1 (by decide +kernel)
  let trip := budget.roundTripAtLeast leftMesh rightMesh (referenceLift left index)
    (componentDepth left right saved index) (componentDepth right left saved)
  let original := trip.val
  have forwardRead := componentMap_eq_of_sample saved rightMesh target original.forward.sample
    original.forward.target trip.property.1
  have returnRead := componentMap_eq_of_sample saved leftMesh source original.returned.sample
    original.returned.target trip.property.2
  have targetRoot := (componentMap_root saved rightMesh target index).trans forwardRead
  exact (componentMap_eq_of_root saved rightMesh leftMesh target source
    (componentMap left right saved rightMesh target index) original.forward.target.index targetRoot).trans
      (returnRead.trans (original.component_eq source).symm)

/-- The two independently prepared meshes have a bijection of their actual component roots.

Both ordered root lists contain their original mesh face indices.
The maps are the computed finite component transports, and their
inverse laws use the actual source and target segment comparisons.
-/
public def componentRootsBijection (saved : SecantRanges equation box) (leftMesh : SectionMesh leftProposal)
    (rightMesh : SectionMesh rightProposal) (source : ComponentPartition leftMesh.manifold.incidence)
    (target : ComponentPartition rightMesh.manifold.incidence) : ListBijection source.roots target.roots :=
  { forward := componentMap left right saved rightMesh target
    backward := componentMap right left saved leftMesh source
    forward_mem := fun face _ => (target.mem_roots _).mpr (componentMap_root saved rightMesh target face)
    backward_mem := fun face _ => (source.mem_roots _).mpr (componentMap_root saved leftMesh source face)
    backward_forward := fun face member =>
      (componentMap_roundTrip saved leftMesh rightMesh source target face).trans ((source.mem_roots face).mp member)
    forward_backward := fun face member =>
      (componentMap_roundTrip saved rightMesh leftMesh target source face).trans ((target.mem_roots face).mp member) }

/-- Identical original geometry gives the same number of checked components in both accepted meshes. -/
public theorem componentCount_eq (saved : SecantRanges equation box) (leftMesh : SectionMesh leftProposal)
    (rightMesh : SectionMesh rightProposal) (source : ComponentPartition leftMesh.manifold.incidence)
    (target : ComponentPartition rightMesh.manifold.incidence) : source.roots.length = target.roots.length :=
  (componentRootsBijection saved leftMesh rightMesh source target).length_eq source.roots_nodup target.roots_nodup

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.Transition
