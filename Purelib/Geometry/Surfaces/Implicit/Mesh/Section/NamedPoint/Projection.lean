module

public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Fin.Cases
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Geometry.Space.Box.Partition
import Purelib.Geometry.Space.Box.Tetrahedra
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Projection
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Components
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Resolution
import Purelib.Geometry.Surfaces.Implicit.Segment.Residual
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment.Comparison

/-! # Productive projection of a named original point into the checked linear section -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_nonneg quarterRadius_scale_mono quarterRadius_eq_mul_pow)
open Purelib.Data.Fin.Cases (three)
open Purelib.Data.Gaussian.Norm.Basic (normSq_zero)
open Purelib.Data.Gaussian.Norm.Coordinates (re_sub_sq_le_basic_normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)
open FaceLift.Transition (ReturnBudget componentMap)
open SecantRanges (SegmentResidual)
open SectionVolume (ObservationComparison)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}

set_option genInjectivity false in
/-- A named original point projected into the checked linear section of the same mesh.

Each stage locates an actual later sample of the original name. The
located face and weights read the three productive mesh coordinates,
even when successive samples choose different original cells.
-/
public structure PointProjection (mesh : SectionMesh proposal) (partition : ComponentPartition mesh.manifold.incidence)
    (point : PointApproximation box equation) where
  /-- The previously certified stable component of the original point. -/
  component : PointLocation mesh partition point
  /-- The original sample at stage `n` is read at `anchor + n`. -/
  anchor : Nat
  /-- Each projected sample is at or beyond the stable-component floor. -/
  componentDepth : component.depth ≤ anchor
  /-- The exact checked face and weights at each retained original stage. -/
  located : (stage : Nat) → LocatedFace prepared (point.sample (anchor + stage))
  /-- Productive real Cartesian coordinates of the projected point. -/
  coordinates : Fin 3 → GeometricApproximation
  /-- Each coordinate sample is read from the very same actual located face and weights. -/
  coordinates_sample : ∀ axis stage, (coordinates axis).sample stage =
    realPoint (spatialCoordinate (prepared.linearPosition (located stage).index (located stage).coordinates.val) axis)

namespace PointProjection

variable {mesh : SectionMesh proposal} {partition : ComponentPartition mesh.manifold.incidence}
  {point : PointApproximation box equation}

/-- Every displayed projected sample lies on a face in the original point's certified component. -/
public theorem component_eq (projection : PointProjection mesh partition point) (stage : Nat) :
    partition.root projection.component.location.index = partition.root (projection.located stage).index :=
  projection.component.component_eq _ (projection.componentDepth.trans (Nat.le_add_right _ _)) _

/-- The maximum of the three squared original coordinate error scales. -/
private def originalScale (point : PointApproximation box equation) : Rational :=
  max (point.coordinates 0).errorScale (max (point.coordinates 1).errorScale (point.coordinates 2).errorScale)

/-- The common scale bounds the actual scale of every original Cartesian coordinate. -/
private theorem errorScale_le (point : PointApproximation box equation) (axis : Fin 3) :
    (point.coordinates axis).errorScale ≤ originalScale point := by
  rcases three axis with rfl | rfl | rfl
  · exact Basic.le_max_left _ _
  · exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  · exact (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)

/-- A maximum of two readings inherits their common squared bound. -/
private theorem max_sq_le {first last bound : Rational} (left : first ^ 2 ≤ bound)
    (right : last ^ 2 ≤ bound) : max first last ^ 2 ≤ bound := by
  change (if first ≤ last then last else first) ^ 2 ≤ bound
  by_cases ordered : first ≤ last
  · rw [ite_eq_left ordered]
    exact right
  · rw [ite_eq_right ordered]
    exact left

/-- A rationally bounded segment gives a productive movement estimate for its two exact mesh projections. -/
private theorem projectedDistance (saved : SecantRanges equation box) {start finish : Nat}
    (ordered : start ≤ finish) (left : LocatedFace prepared (point.sample start))
    (right : LocatedFace prepared (point.sample finish))
    (residual : SegmentResidual saved (point.sample start) (point.sample finish)
      ⟨point.residual start, point.residual_eq start⟩)
    (paid : residual.bound ≤ prepared.clearance.margin / 2) (axis : Fin 3) :
    (right.original.projectedCoordinate axis - left.original.projectedCoordinate axis) ^ 2 ≤
      quarterRadius (prepared.sections.projectionGapRate prepared.clearance axis ^ 2 * originalScale point) start := by
  let gapAt := fun selected => ratAbs (point.sample finish selected - point.sample start selected)
  let gap := max (gapAt 0) (max (gapAt 1) (gapAt 2))
  have close (selected : Fin 3) : gapAt selected ≤ gap := by
    rcases three selected with rfl | rfl | rfl
    · exact Basic.le_max_left _ _
    · exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
    · exact (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)
  have gapNonneg : 0 ≤ gap := (Arithmetic.abs_nonneg_direct _).trans (close 0)
  have squaredAt (selected : Fin 3) : gapAt selected ^ 2 ≤ quarterRadius (originalScale point) start := by
    let coordinate := point.coordinates selected
    change ratAbs ((coordinate.sample finish).re - (coordinate.sample start).re) ^ 2 ≤ _
    rw [Bounds.Abs.abs_sq_direct]
    exact (re_sub_sq_le_basic_normSq _ _).trans
      ((coordinate.later_close ordered).trans (quarterRadius_scale_mono (errorScale_le point selected) start))
  have squared : gap ^ 2 ≤ quarterRadius (originalScale point) start :=
    max_sq_le (squaredAt 0) (max_sq_le (squaredAt 1) (squaredAt 2))
  let compared := ObservationComparison.ofResidual prepared.sectionsReady prepared.proper prepared.clearance
    prepared.checkedFaces left.original right.original residual
    (paid.trans_lt (Field.half_lt_self prepared.clearance.positive))
  have retained := ObservationComparison.ofResidual_residual prepared.sectionsReady prepared.proper prepared.clearance
    prepared.checkedFaces left.original right.original residual
    (paid.trans_lt (Field.half_lt_self prepared.clearance.positive))
  have comparedPaid : compared.residual.bound ≤ prepared.clearance.margin / 2 := by
    change compared.residual = residual at retained
    rw [retained]
    exact paid
  let rate := prepared.sections.projectionGapRate prepared.clearance axis
  have distance := compared.distance_le_gap prepared.sectionsReady prepared.proper comparedPaid gap gapNonneg close axis
  rw [Bounds.Abs.abs_sub_comm_direct] at distance
  have powered := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) distance 2
  rw [Bounds.Abs.abs_sq_direct, Fraction.Field.mul_pow_direct] at powered
  calc
    _ ≤ rate ^ 2 * gap ^ 2 := powered
    _ ≤ rate ^ 2 * quarterRadius (originalScale point) start :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct squared (Arithmetic.sq_nonneg_direct rate)
    _ = _ := by
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, mul_assoc]

/-- The retained geometric projection stays inside the ambient box of the original surface. -/
private theorem projectedInside {sample : Fin 3 → Rational}
    (located : LocatedFace prepared sample) (axis : Fin 3) :
    (box.axis axis).Contains (located.original.projectedCoordinate axis) :=
  (input.partition.leaf_refines (List.getElem_mem located.original.leaf.isLt)).contains
    ((input.partition.leaves.get located.original.leaf).tetrahedron_contains
      located.original.tetrahedron.index located.original.linearPoint.val) axis

/-- Project the actual later rational samples of a productive original point into its checked mesh.

One finite floor pays the same residual and Cartesian gaps for every
segment joining two sampled stages. The verified projections agree on
shared faces of its exact split; they give a rational geometric error
scale and a uniform bound from the original box.
-/
public def prepare (location : PointLocation mesh partition point) (saved : SecantRanges equation box) :
    PointProjection mesh partition point := by
  let budget := ReturnBudget.prepare prepared prepared saved 1 (by decide +kernel)
  let cutoff := max (point.residualDepth budget.residual) (point.displacementDepth budget.gap)
  let anchor := max location.depth cutoff
  have componentDepth : location.depth ≤ anchor := Purelib.Data.Nat.Order.le_max_left _ _
  have atStage (stage : Nat) : cutoff ≤ anchor + stage :=
    (Purelib.Data.Nat.Order.le_max_right _ _).trans (Nat.le_add_right _ _)
  have small (stage : Nat) : ratAbs (point.residual (anchor + stage)) < budget.residual :=
    point.residual_lt budget.residual_pos ((Purelib.Data.Nat.Order.le_max_left _ _).trans (atStage stage))
  let located (stage : Nat) := prepared.locateNearFace (point.sample (anchor + stage))
    (point.inside (anchor + stage)) (point.residual_eq _ ▸
      location.residual_lt _ (componentDepth.trans (Nat.le_add_right _ _)))
  let coordinates (axis : Fin 3) : GeometricApproximation := by
    let rate := prepared.sections.projectionGapRate prepared.clearance axis
    let extent := (box.axis axis).magnitude
    let errorScale := rate ^ 2 * originalScale point
    have errorNonneg : 0 ≤ errorScale := Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
      ((point.coordinates 0).errorScale_nonneg.trans (errorScale_le point 0))
    refine ⟨fun stage => realPoint ((located stage).original.projectedCoordinate axis), errorScale,
      errorNonneg, ?_, extent ^ 2, Arithmetic.sq_nonneg_direct extent, ?_⟩
    · intro earlier later ordered
      have depthOrder : anchor + earlier ≤ anchor + later := Nat.add_le_add_left ordered anchor
      have close (selected : Fin 3) :
          ratAbs (point.sample (anchor + later) selected - point.sample (anchor + earlier) selected) ≤ budget.gap :=
        (point.displacement_lt budget.gap_pos ((Purelib.Data.Nat.Order.le_max_right _ _).trans (atStage earlier))
          depthOrder selected).le
      let residual := saved.segmentResidual (point.inside (anchor + earlier)) (point.inside (anchor + later))
        ⟨point.residual (anchor + earlier), point.residual_eq (anchor + earlier)⟩
      have paid : residual.bound ≤ prepared.clearance.margin / 2 :=
        residual.bound_eq.trans_le (budget.segmentAllowance_le _ _ _ (small earlier).le close)
      rw [realPoint_sub, normSq_realPoint]
      exact (projectedDistance saved depthOrder (located earlier) (located later) residual paid axis).trans
        (quarterRadius_antitone errorNonneg (Nat.le_add_left _ _))
    · intro stage
      rw [normSq_realPoint, ← Bounds.Abs.abs_sq_direct]
      exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
        (Interval.Bounds.abs_le_magnitude (projectedInside (located stage) axis)) 2
  refine {
    component := location
    anchor := anchor
    componentDepth := componentDepth
    located := located
    coordinates := coordinates
    coordinates_sample := ?_
  }
  intro axis stage
  exact congrArg realPoint ((located stage).linearCoordinate_eq axis).symm

/-- A lift followed by projection recovers its exact physical mesh position at every admitted stage. -/
public theorem linearPosition_ofFaceLift {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
    (lifted : FaceLift prepared face weights) (projection : PointProjection mesh partition (.ofFaceLift lifted))
    (stage : Nat) :
    prepared.linearPosition (projection.located stage).index (projection.located stage).coordinates.val =
      prepared.linearPosition face weights := by
  let point := PointApproximation.ofFaceLift lifted
  let depth := projection.anchor + stage
  let sample := lifted.crossingSample depth
  have admitted : ratAbs (point.residual depth) < prepared.clearance.margin :=
    projection.component.residual_lt depth (projection.componentDepth.trans (Nat.le_add_right _ _))
  exact sample.linearPosition_of_located (projection.located stage) (PointApproximation.ofFaceLift_sample lifted depth)
    (point.residual_eq depth ▸ admitted)

/-- The projected coordinate names of a lifted mesh point are equivalent to its exact original mesh coordinates. -/
public def retraction {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
    (lifted : FaceLift prepared face weights) (projection : PointProjection mesh partition (.ofFaceLift lifted))
    (axis : Fin 3) :
    Equivalent (projection.coordinates axis).toApproximation
      (GeometricApproximation.exact
        (realPoint (spatialCoordinate (prepared.linearPosition face weights) axis))).toApproximation :=
  (projection.coordinates axis).equivalentOfSamplesClose _ 0 le_rfl (fun stage => by
    rw [projection.coordinates_sample axis stage, projection.linearPosition_ofFaceLift lifted stage,
      GeometricApproximation.exact_sample, sub_self, normSq_zero]
    exact quarterRadius_nonneg le_rfl stage)

/-- The productive original point of any lifted mesh face witnesses that very face's component. -/
public theorem component_ofFaceLift {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
    (lifted : FaceLift prepared face weights) (projection : PointProjection mesh partition (.ofFaceLift lifted)) :
    partition.root projection.component.location.index = partition.root face :=
  projection.component.component_ofFaceLift lifted

/-- The two projected names of the same original point select corresponding components under refinement. -/
public theorem componentMap_eq {otherInput : SectionInput box} {other : Prepared otherInput equation}
    {otherProposal : MeshProposal other.flat.source} {otherMesh : SectionMesh otherProposal}
    {otherPartition : ComponentPartition otherMesh.manifold.incidence}
    (first : PointProjection mesh partition point) (last : PointProjection otherMesh otherPartition point)
    (saved : SecantRanges equation box) (firstStage lastStage : Nat) :
    componentMap prepared other saved otherMesh otherPartition (first.located firstStage).index =
      otherPartition.root (last.located lastStage).index := by
  have firstRoot := first.component_eq firstStage
  have lastRoot := last.component_eq lastStage
  exact (FaceLift.Transition.componentMap_eq_of_root saved mesh otherMesh partition otherPartition
    (first.located firstStage).index first.component.location.index firstRoot.symm).trans
    ((first.component.componentMap_eq last.component saved).trans lastRoot)

end PointProjection

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
