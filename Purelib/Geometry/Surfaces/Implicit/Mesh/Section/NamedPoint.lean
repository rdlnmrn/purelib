module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Equation
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Budget
import Purelib.Approximation.Gaussian.Geometric.Cartesian
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Fin.Cases
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Components
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Components
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Resolution
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment.Comparison

open Purelib.Data.Rat.Geometric.QuarterRadius

/-! # Component location for productive points of an original implicit surface -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Fin.Cases (three)
open Purelib.Data.Gaussian.Norm.Coordinates (re_sub_sq_le_basic_normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_re realPoint_sub normSq_realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)

set_option genInjectivity false in
/-- A productive point of the original polynomial equation inside its rational domain.

The three public coordinate streams name the Cartesian point. Their
synchronized real samples lie in the box and evaluate the original
polynomial with the retained decreasing squared residual allowance.
-/
public structure PointApproximation (box : Box) (equation : Sparse Rational 3) where
  /-- Productive Cartesian coordinate streams, read at a shared finite depth. -/
  coordinates : Fin 3 → GeometricApproximation
  /-- Each synchronized original sample lies in the rational box. -/
  inside : ∀ depth, box.Contains (fun axis => ((coordinates axis).sample depth).re)
  /-- The actual original polynomial values at the synchronized samples. -/
  residual : Nat → Rational
  /-- The residual uses the original coordinates with no change of stage. -/
  residual_eq : ∀ depth, residual depth = equation.eval (fun axis => ((coordinates axis).sample depth).re)
  /-- The squared-residual scale of the supplied original readings. -/
  residualScale : Rational
  /-- The residual scale is nonnegative. -/
  residualScale_nonneg : 0 ≤ residualScale
  /-- The original evaluations pay the same decreasing finite allowance at all stages. -/
  residual_bound : ∀ depth, residual depth ^ 2 ≤ quarterRadius residualScale depth

namespace PointApproximation

variable {box : Box} {equation : Sparse Rational 3}

/-- Read the synchronized Cartesian sample of the original point at a finite depth. -/
@[expose] public def sample (point : PointApproximation box equation) (depth : Nat) : Fin 3 → Rational :=
  fun axis => ((point.coordinates axis).sample depth).re

/-- Read the same productive point in an enclosing rational box.

All original coordinate streams, equation values and residual allowances are
retained. Only their containment proof is transported.
-/
public def inBox (point : PointApproximation box equation) {enclosing : Box}
    (included : box.Refines enclosing) : PointApproximation enclosing equation :=
  ⟨point.coordinates, fun depth => included.contains (point.inside depth), point.residual,
    point.residual_eq, point.residualScale, point.residualScale_nonneg, point.residual_bound⟩

/-- A transported point keeps every original finite coordinate at the same depth. -/
public theorem inBox_sample (point : PointApproximation box equation) {enclosing : Box}
    (included : box.Refines enclosing) (depth : Nat) (axis : Fin 3) :
    (point.inBox included).sample depth axis = point.sample depth axis := (rfl)

/-- A transported point keeps every original equation value at the same depth. -/
public theorem inBox_residual (point : PointApproximation box equation) {enclosing : Box}
    (included : box.Refines enclosing) (depth : Nat) :
    (point.inBox included).residual depth = point.residual depth := (rfl)

/-- Read the productive real Cartesian coordinate of an original point in Gaussian rational samples.

The original coordinate controls movement. The original box provides
a uniform bound on the displayed real samples.
-/
@[expose] public def realCoordinate (point : PointApproximation box equation) (axis : Fin 3) :
    GeometricApproximation where
  sample depth := realPoint (point.sample depth axis)
  errorScale := (point.coordinates axis).errorScale
  errorScale_nonneg := (point.coordinates axis).errorScale_nonneg
  later_close := fun {earlier later} ordered => by
    rw [realPoint_sub, normSq_realPoint]
    exact (re_sub_sq_le_basic_normSq ((point.coordinates axis).sample later)
      ((point.coordinates axis).sample earlier)).trans ((point.coordinates axis).later_close ordered)
  centerBound := (box.axis axis).squareBound
  centerBound_nonneg := (Arithmetic.sq_nonneg_direct (box.axis axis).lower).trans
    ((box.axis axis).sq_le_squareBound ⟨Basic.le_refl _, (box.axis axis).valid⟩)
  sample_bounded depth := by
    rw [normSq_realPoint]
    exact (box.axis axis).sq_le_squareBound (point.inside depth axis)

/-- An exact rational root gives constant productive coordinate samples. -/
public def ofExact (coordinates : Fin 3 → Rational) (inside : box.Contains coordinates)
    (zero : equation.eval coordinates = 0) : PointApproximation box equation where
  coordinates axis := GeometricApproximation.exact (realPoint (coordinates axis))
  inside _ := inside
  residual _ := 0
  residual_eq _ := zero.symm
  residualScale := 0
  residualScale_nonneg := le_rfl
  residual_bound depth := by
    have square : (0 : Rational) ^ 2 = 0 := by decide +kernel
    rw [square]
    exact quarterRadius_nonneg le_rfl depth

/-- A checked face lift gives a productive point of the same original equation. -/
public def ofFaceLift {input : SectionInput box} {prepared : SectionInput.Prepared input equation}
    {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
    (lifted : prepared.FaceLift face weights) : PointApproximation box equation where
  coordinates := lifted.coordinateApproximation
  inside depth := by
    intro axis
    change (box.axis axis).Contains ((lifted.coordinateApproximation axis).sample depth).re
    rw [lifted.coordinateApproximation_sample, realPoint_re]
    exact (lifted.crossingSample depth).inside axis
  residual depth := (lifted.equationApproximation.sample depth).re
  residual_eq depth := by rw [lifted.equationApproximation_sample, realPoint_re]
  residualScale := lifted.equationApproximation.centerBound
  residualScale_nonneg := lifted.equationApproximation.centerBound_nonneg
  residual_bound depth := by
    have paid := lifted.equationApproximation_sample_bound depth
    rw [lifted.equationApproximation_sample, normSq_realPoint] at paid
    rw [lifted.equationApproximation_sample, realPoint_re]
    exact paid

/-- The original point named by a lift reads the same retained crossing sample at each coordinate. -/
public theorem ofFaceLift_sample {input : SectionInput box} {prepared : SectionInput.Prepared input equation}
    {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
    (lifted : prepared.FaceLift face weights) (depth : Nat) (axis : Fin 3) :
    (ofFaceLift lifted).sample depth axis = (lifted.crossingSample depth).point axis := by
  change ((lifted.coordinateApproximation axis).sample depth).re = _
  rw [lifted.coordinateApproximation_sample, realPoint_re]

/-- Compute a stage at which the original residual pays a positive requested allowance. -/
public def residualDepth (point : PointApproximation box equation) (limit : Rational) : Nat :=
  firstQuarterBelow point.residualScale 0 (limit ^ 2)

/-- Every later stage pays the same original polynomial residual allowance. -/
public theorem residual_lt (point : PointApproximation box equation) {limit : Rational}
    (positive : 0 < limit) {depth : Nat} (later : point.residualDepth limit ≤ depth) :
    ratAbs (point.residual depth) < limit := by
  have cutoff := firstQuarterBelow_accurate point.residualScale point.residualScale_nonneg 0 (limit ^ 2)
    (Arithmetic.exact_rational_sq_pos positive.ne')
  have paid := (point.residual_bound depth).trans_lt
    ((quarterRadius_antitone point.residualScale_nonneg later).trans_lt cutoff)
  rw [← Bounds.Abs.abs_sq_direct] at paid
  exact Bounds.Square.lt_of_sq_lt_sq_of_nonneg positive.le paid

/-- Compute a common stage for the three original Cartesian displacement bounds. -/
public def displacementDepth (point : PointApproximation box equation) (gap : Rational) : Nat :=
  let stage := fun axis => firstQuarterBelow (point.coordinates axis).errorScale 0 (gap ^ 2)
  max (stage 0) (max (stage 1) (stage 2))

/-- Later samples stay within the requested displacement in each actual coordinate. -/
public theorem displacement_lt (point : PointApproximation box equation) {gap : Rational} (positive : 0 < gap)
    {first last : Nat} (paid : point.displacementDepth gap ≤ first) (later : first ≤ last) (axis : Fin 3) :
    ratAbs (point.sample last axis - point.sample first axis) < gap := by
  let stage := fun selected => firstQuarterBelow (point.coordinates selected).errorScale 0 (gap ^ 2)
  have stage_le : stage axis ≤ point.displacementDepth gap := by
    rcases three axis with rfl | rfl | rfl
    · exact Purelib.Data.Nat.Order.le_max_left _ _
    · exact (Purelib.Data.Nat.Order.le_max_left _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _)
    · exact (Purelib.Data.Nat.Order.le_max_right _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _)
  let coordinate := point.coordinates axis
  have cutoff := firstQuarterBelow_accurate coordinate.errorScale coordinate.errorScale_nonneg 0 (gap ^ 2)
    (Arithmetic.exact_rational_sq_pos positive.ne')
  have movement := (coordinate.later_close later).trans_lt
    ((quarterRadius_antitone coordinate.errorScale_nonneg (stage_le.trans paid)).trans_lt cutoff)
  have squared := (re_sub_sq_le_basic_normSq (coordinate.sample last) (coordinate.sample first)).trans_lt movement
  rw [← Bounds.Abs.abs_sq_direct] at squared
  exact Bounds.Square.lt_of_sq_lt_sq_of_nonneg positive.le squared

end PointApproximation

namespace SectionInput.Prepared

open FaceLift.Transition (ReturnBudget componentMap componentMap_eq_of_observation componentMap_eq_of_root)
open SectionVolume (ObservationComparison)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}

set_option genInjectivity false in
/-- A finite observation of a productive original point and the eventual mesh component it selects.

The selected location is the actual result of the prepared original-face
locator. All later admitted observations identify the same component,
including if their rational samples enter different tetrahedra.
-/
public structure PointLocation (mesh : SectionMesh proposal) (partition : ComponentPartition mesh.manifold.incidence)
    (point : PointApproximation box equation) where
  /-- Selected finite stage paying original residual and displacement. -/
  depth : Nat
  /-- Its actual location in the checked source mesh. -/
  location : LocatedFace prepared (point.sample depth)
  /-- Every later original sample meets the clearance of the prepared source. -/
  residual_lt : ∀ last, depth ≤ last → ratAbs (point.residual last) < prepared.clearance.margin
  /-- Every later original location belongs to the same actual component. -/
  component_eq : ∀ last, depth ≤ last → (found : LocatedFace prepared (point.sample last)) →
    partition.root location.index = partition.root found.index

/-- Locate a productive point in its stable checked mesh component using the original secant allowances.

The chosen finite stage pays both the original residual and original
coordinate gaps. The segment between the chosen and any later sample
fits the same residual clearance throughout its retained cell split.
-/
public def locatePointApproximation (prepared : Prepared input equation) {proposal : MeshProposal prepared.flat.source}
    (mesh : SectionMesh proposal) (partition : ComponentPartition mesh.manifold.incidence)
    (saved : SecantRanges equation box) (point : PointApproximation box equation) :
    PointLocation mesh partition point := by
  let budget := ReturnBudget.prepare prepared prepared saved 1 (by decide +kernel)
  let residualDepth := point.residualDepth budget.residual
  let displacementDepth := point.displacementDepth budget.gap
  let depth := max residualDepth displacementDepth
  have residual_le : residualDepth ≤ depth := Purelib.Data.Nat.Order.le_max_left _ _
  have displacement_le : displacementDepth ≤ depth := Purelib.Data.Nat.Order.le_max_right _ _
  have small (last : Nat) (later : depth ≤ last) : ratAbs (point.residual last) < budget.residual :=
    point.residual_lt budget.residual_pos (residual_le.trans later)
  have admitted (last : Nat) (later : depth ≤ last) : ratAbs (point.residual last) < prepared.clearance.margin :=
    ((small last later).trans_le budget.target_paid).trans (Field.half_lt_self prepared.clearance.positive)
  let found := prepared.locateNearFace (point.sample depth) (point.inside depth)
    (point.residual_eq depth ▸ admitted depth le_rfl)
  refine ⟨depth, found, admitted, ?_⟩
  intro last later other
  have close (axis : Fin 3) : ratAbs (point.sample last axis - point.sample depth axis) ≤ budget.gap :=
    (point.displacement_lt budget.gap_pos displacement_le later axis).le
  let residual := saved.segmentResidual (point.inside depth) (point.inside last)
    ⟨point.residual depth, point.residual_eq depth⟩
  have halfPaid : residual.bound ≤ prepared.clearance.margin / 2 :=
    residual.bound_eq.trans_le (budget.segmentAllowance_le _ _ _ (small depth le_rfl).le close)
  let compared := ObservationComparison.ofResidual prepared.sectionsReady prepared.proper prepared.clearance
    prepared.checkedFaces found.original other.original residual
    (halfPaid.trans_lt (Field.half_lt_self prepared.clearance.positive))
  exact component_eq_of_covered_segment mesh partition found other compared

/-- The actual productive name of a lifted face belongs to that original face's component. -/
public theorem PointLocation.component_ofFaceLift
    {mesh : SectionMesh proposal} {partition : ComponentPartition mesh.manifold.incidence}
    {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
    (lifted : FaceLift prepared face weights) (location : PointLocation mesh partition (.ofFaceLift lifted)) :
    partition.root location.location.index = partition.root face := by
  let point := PointApproximation.ofFaceLift lifted
  let depth := location.depth
  let sample := lifted.crossingSample depth
  have same (axis : Fin 3) : point.sample depth axis = sample.point axis :=
    PointApproximation.ofFaceLift_sample lifted depth axis
  have readback : sample.bracket.lowerValue = point.residual depth :=
    sample.value_eq.trans ((equation.eval_congr _ _ same).symm.trans (point.residual_eq depth).symm)
  have small : ratAbs sample.bracket.lowerValue < prepared.clearance.margin :=
    readback.symm ▸ location.residual_lt depth (Nat.le_refl _)
  let found := prepared.locateNearFace sample.point sample.inside (sample.value_eq ▸ small)
  exact (component_eq_of_same_point mesh partition location.location found same).trans
    (sample.component_eq mesh partition found small).symm

/-- Two actual close tail samples lie in the same checked original mesh component.

The supplied return budget pays the residual along the entire ambient
segment between the retained observations. Each depth belongs to its own
point name and must reach the corresponding finite component location.
-/
public theorem PointLocation.component_eq_of_closeSamples
    {mesh : SectionMesh proposal} {partition : ComponentPartition mesh.manifold.incidence}
    {source target : PointApproximation box equation}
    (first : PointLocation mesh partition source) (last : PointLocation mesh partition target)
    {saved : SecantRanges equation box} {gap : Rational} (budget : ReturnBudget prepared prepared saved gap)
    {earlier later : Nat} (firstDepth : first.depth ≤ earlier) (lastDepth : last.depth ≤ later)
    (small : ratAbs (source.residual earlier) ≤ budget.residual)
    (close : ∀ axis, ratAbs (target.sample later axis - source.sample earlier axis) ≤ budget.gap) :
    partition.root first.location.index = partition.root last.location.index := by
  let start := prepared.locateNearFace (source.sample earlier) (source.inside earlier)
    (source.residual_eq earlier ▸ first.residual_lt earlier firstDepth)
  let finish := prepared.locateNearFace (target.sample later) (target.inside later)
    (target.residual_eq later ▸ last.residual_lt later lastDepth)
  let residual := saved.segmentResidual (source.inside earlier) (target.inside later)
    ⟨source.residual earlier, source.residual_eq earlier⟩
  have halfPaid : residual.bound ≤ prepared.clearance.margin / 2 :=
    residual.bound_eq.trans_le (budget.segmentAllowance_le _ _ _ small close)
  let comparison := ObservationComparison.ofResidual prepared.sectionsReady prepared.proper prepared.clearance
    prepared.checkedFaces start.original finish.original residual
    (halfPaid.trans_lt (Field.half_lt_self prepared.clearance.positive))
  exact (first.component_eq earlier firstDepth start).trans
    ((component_eq_of_covered_segment mesh partition start finish comparison).trans
      (last.component_eq later lastDepth finish).symm)

/-- Equivalent original Cartesian streams select the same component of any checked preparation.

The stage comparisons retain both location floors. A later sample of
each name is placed in its original component, and the secant budget
pays the entire ambient segment joining those two actual observations.
-/
public theorem PointLocation.component_eq_of_coordinateEquivalence
    {mesh : SectionMesh proposal} {partition : ComponentPartition mesh.manifold.incidence}
    {source target : PointApproximation box equation}
    (first : PointLocation mesh partition source) (last : PointLocation mesh partition target)
    (saved : SecantRanges equation box)
    (agree : ∀ axis, Equivalent (source.coordinates axis).toApproximation (target.coordinates axis).toApproximation) :
    partition.root first.location.index = partition.root last.location.index := by
  let budget := ReturnBudget.prepare prepared prepared saved 1 (by decide +kernel)
  let cutoff := source.residualDepth budget.residual
  let firstFloor := max cutoff first.depth
  let paid := GeometricApproximation.compareCartesianStages source.coordinates target.coordinates
    agree budget.gap budget.gap_pos firstFloor last.depth
  let earlier := paid.val.1
  let later := paid.val.2
  have firstDepth : first.depth ≤ earlier :=
    (Purelib.Data.Nat.Order.le_max_right _ _).trans paid.property.1
  have residualDepth : cutoff ≤ earlier :=
    (Purelib.Data.Nat.Order.le_max_left _ _).trans paid.property.1
  have lastDepth : last.depth ≤ later := paid.property.2.1
  exact first.component_eq_of_closeSamples last budget firstDepth lastDepth
    (source.residual_lt budget.residual_pos residualDepth).le (fun axis => (paid.property.2.2 axis).le)

/-- Two independently prepared meshes give corresponding stable locations to the same productive point.

A sufficiently accurate sample of the common original stream can be
located in both meshes. Its cached residual pays the cross-mesh
component comparison. The two location certificates identify those
components with their own original selections.
-/
public theorem PointLocation.componentMap_eq
    {otherInput : SectionInput box} {other : Prepared otherInput equation}
    {otherProposal : MeshProposal other.flat.source}
    {mesh : SectionMesh proposal} {otherMesh : SectionMesh otherProposal}
    {partition : ComponentPartition mesh.manifold.incidence}
    {otherPartition : ComponentPartition otherMesh.manifold.incidence} {point : PointApproximation box equation}
    (first : PointLocation mesh partition point) (last : PointLocation otherMesh otherPartition point)
    (saved : SecantRanges equation box) :
    componentMap prepared other saved otherMesh otherPartition first.location.index =
      otherPartition.root last.location.index := by
  let budget := ReturnBudget.prepare other prepared saved 1 (by decide +kernel)
  let enough := point.residualDepth budget.residual
  let depth := max enough (max first.depth last.depth)
  have enoughDepth : enough ≤ depth := Purelib.Data.Nat.Order.le_max_left _ _
  have firstDepth : first.depth ≤ depth :=
    (Purelib.Data.Nat.Order.le_max_left _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _)
  have lastDepth : last.depth ≤ depth :=
    (Purelib.Data.Nat.Order.le_max_right _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _)
  let observed := point.sample depth
  let cached := point.residual depth
  have firstSmall := first.residual_lt depth firstDepth
  have lastSmall := last.residual_lt depth lastDepth
  let source := prepared.locateNearFace observed (point.inside depth) (point.residual_eq depth ▸ firstSmall)
  let target := other.locateNearFace observed (point.inside depth) (point.residual_eq depth ▸ lastSmall)
  have start := componentMap_eq_of_root saved mesh otherMesh partition otherPartition first.location.index source.index
    (first.component_eq depth firstDepth source)
  have transferred := componentMap_eq_of_observation otherMesh otherPartition budget source target
    ⟨cached, point.residual_eq depth⟩ (point.residual_lt budget.residual_pos enoughDepth).le
  exact start.trans (transferred.trans (last.component_eq depth lastDepth target).symm)

/-- Independent prepared meshes agree on the component of equivalent productive Cartesian coordinates. -/
public theorem PointLocation.componentMap_eq_of_coordinateEquivalence
    {otherInput : SectionInput box} {other : Prepared otherInput equation}
    {otherProposal : MeshProposal other.flat.source}
    {mesh : SectionMesh proposal} {otherMesh : SectionMesh otherProposal}
    {partition : ComponentPartition mesh.manifold.incidence}
    {otherPartition : ComponentPartition otherMesh.manifold.incidence}
    {source target : PointApproximation box equation}
    (first : PointLocation mesh partition source) (last : PointLocation otherMesh otherPartition target)
    (saved : SecantRanges equation box)
    (agree : ∀ axis, Equivalent (source.coordinates axis).toApproximation (target.coordinates axis).toApproximation) :
    componentMap prepared other saved otherMesh otherPartition first.location.index =
      otherPartition.root last.location.index :=
  let transported := other.locatePointApproximation otherMesh otherPartition saved source
  (first.componentMap_eq transported saved).trans (transported.component_eq_of_coordinateEquivalence last saved agree)

end SectionInput.Prepared

end Purelib.Geometry.Surfaces.Implicit
