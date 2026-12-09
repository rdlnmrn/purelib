module
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Path.Face

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.PathAnchorReturn
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Path.Endpoints
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Coherent.Tail
import Purelib.Approximation.Gaussian.Geometric.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Scale
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Components
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Resolution
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Continuity
import Purelib.Tactic.Ring

/-! # The original named endpoint and rational face representative of a collar path -/

namespace Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path.Anchor

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_eq_mul_pow quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Scale (abs_le_halfPower)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_of_nonnegative abs_sq_direct abs_sub_comm_direct)
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)
open SectionInput.Prepared
open FaceLift (ConvexWeights)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : SectionInput.Prepared input equation} {saved : SecantRanges equation box}
  {point : PointApproximation box equation}

/-- The rational projection of the retained original sample determines its actual original face representative. -/
public def representative (anchor : Anchor prepared saved point) : PointApproximation box equation :=
  ofFaceLift (anchor.location Clock.last 0).lift

/-- The representative reads its own fixed original bracket at every depth. -/
public theorem representative_sample (anchor : Anchor prepared saved point) (stage : Nat) (axis : Fin 3) :
    anchor.representative.sample stage axis = ((anchor.location Clock.last 0).lift.crossingSample stage).point axis :=
  ofFaceLift_sample _ stage axis

/-- The original input's residual scale and the retained common root floor pay the initial path endpoint. -/
private def initialRate (prepared : SectionInput.Prepared input equation)
    (point : PointApproximation box equation) (axis : Fin 3) : Rational :=
  (1 + (point.residualScale + 1) / prepared.sections.clockFloor) * (box.axis axis).width

/-- The initial path samples differ from the original later named samples by a dyadic allowance. -/
private theorem initial_gap (anchor : Anchor prepared saved point) (stage : Nat) (axis : Fin 3) :
    ratAbs (point.sample (anchor.depth + stage) axis - (anchor.returnSample Clock.first stage).point axis) ≤
      (1 / 2 : Rational) ^ stage * initialRate prepared point axis := by
  let dyadic := (1 / 2 : Rational) ^ stage
  let depth := anchor.depth + stage
  let residual := (point.residualScale + 1) * dyadic
  let first := anchor.location Clock.first stage
  have original := (point.residual_bound depth).trans
    (quarterRadius_antitone point.residualScale_nonneg (Nat.le_add_left _ _))
  have value : equation.eval (anchor.ambient Clock.first stage) = point.residual depth :=
    (equation.eval_congr _ _ (anchor.ambient_first stage)).trans (point.residual_eq depth).symm
  have small : ratAbs (equation.eval (anchor.ambient Clock.first stage)) ≤ residual := by
    rw [value]
    exact abs_le_halfPower point.residualScale_nonneg stage original
  have bound := first.observationGap_le_halfPower residual small stage (anchor.returnDepth Clock.first stage)
    (anchor.returnDepth_ge Clock.first stage) axis
  change ratAbs (anchor.ambient Clock.first stage axis -
    ((anchor.location Clock.first stage).lift.crossingSample (anchor.returnDepth Clock.first stage)).point axis) ≤ _
      at bound
  rw [← anchor.returnSample_eq Clock.first stage, anchor.ambient_first stage axis] at bound
  exact bound.trans_eq (by
    let clockFloor := prepared.sections.clockFloor
    change (dyadic + residual / clockFloor) * (box.axis axis).width = dyadic * initialRate prepared point axis
    unfold initialRate
    dsimp only [residual, clockFloor]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1)

/-- The final path sample and its fixed original face representative agree within the dyadic bracket allowance. -/
private theorem terminal_gap (anchor : Anchor prepared saved point) (stage : Nat) (axis : Fin 3) :
    ratAbs (anchor.representative.sample stage axis - (anchor.returnSample Clock.last stage).point axis) ≤
      (1 / 2 : Rational) ^ stage * bracketRate prepared axis := by
  let first := (anchor.location Clock.last 0).lift
  let last := (anchor.location Clock.last stage).lift
  let center := (last.crossingSample stage).point axis
  let dyadic := (1 / 2 : Rational) ^ stage
  have close (selected : Fin 3) :
      ratAbs (anchor.ambient Clock.last stage selected - anchor.ambient Clock.last 0 selected) ≤ 0 := by
    rw [anchor.ambient_last stage, anchor.ambient_last 0, sub_self, abs_of_nonnegative (Basic.le_refl _)]
  have equalWidth := anchor.lift_gap Clock.last Clock.last 0 stage 0 (Basic.le_refl _)
    anchor.budget.gap_pos.le close stage axis
  rw [mul_zero, mul_zero, zero_add] at equalWidth
  have refined := (last.crossingSample stage).refinementDistance (anchor.returnSample Clock.last stage)
    (anchor.returnDepth_ge Clock.last stage) axis
  have same := (abs_sub_comm_direct _ _).le.trans refined
  rw [anchor.representative_sample stage axis]
  change ratAbs ((first.crossingSample stage).point axis - (anchor.returnSample Clock.last stage).point axis) ≤ _
  rw [show (first.crossingSample stage).point axis - (anchor.returnSample Clock.last stage).point axis =
      ((first.crossingSample stage).point axis - center) +
        (center - (anchor.returnSample Clock.last stage).point axis) by ring1]
  have both := Arithmetic.add_le_add_direct equalWidth same
  have leTwice : dyadic * (box.axis axis).width ≤ 2 * (dyadic * (box.axis axis).width) := by
    have dyadicNonneg := Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) stage
    have amount := Arithmetic.mul_nonneg_direct dyadicNonneg
      (box.axis axis).width_nonneg
    exact ((one_mul _).symm.le.trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel : (1 : Rational) ≤ 2) amount))
  exact (abs_add_le_direct _ _).trans (both.trans
    ((Arithmetic.add_le_add_direct (Basic.le_refl _) leTwice).trans_eq (by
      rw [bracketRate_eq]
      ring1)))

/-- Productive Cartesian names with a common dyadic sample gap are equivalent at the original coordinate. -/
private def equivalentOfRealGap (first last : GeometricApproximation) (firstRead lastRead : Nat → Rational)
    (first_eq : ∀ stage, first.sample stage = realPoint (firstRead stage))
    (last_eq : ∀ stage, last.sample stage = realPoint (lastRead stage))
    (rate : Rational) (gap : ∀ stage, ratAbs (firstRead stage - lastRead stage) ≤ (1 / 2 : Rational) ^ stage * rate) :
    Equivalent first.toApproximation last.toApproximation :=
  first.equivalentOfSamplesClose last (rate ^ 2) (Arithmetic.sq_nonneg_direct _) (fun stage => by
    rw [first_eq stage, last_eq stage, realPoint_sub, normSq_realPoint, ← abs_sq_direct,
      quarterRadius_eq_mul_pow, ← Dyadic.half_pow_sq stage, ← Fraction.Field.mul_pow_direct]
    exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
      ((gap stage).trans_eq (Fraction.Field.mul_comm _ _)) 2)

/-- The initial endpoint of the actual original level-set path represents the arbitrary supplied point. -/
public def initial_equivalent (anchor : Anchor prepared saved point) (axis : Fin 3) :
    Equivalent (point.realCoordinate axis).toApproximation
      ((anchor.path.point Clock.first).realCoordinate axis).toApproximation := by
  let source := point.realCoordinate axis
  let start := anchor.path.point Clock.first
  let late := source.drop anchor.depth
  have readLate (stage : Nat) : late.sample stage = realPoint (point.sample (anchor.depth + stage) axis) := by
    rw [GeometricApproximation.drop_sample]
    rfl
  let same := equivalentOfRealGap late (start.realCoordinate axis)
    (fun stage => point.sample (anchor.depth + stage) axis)
    (fun stage => (anchor.returnSample Clock.first stage).point axis)
    readLate (fun stage => congrArg realPoint (anchor.path_sample Clock.first stage axis))
    (initialRate prepared point axis) (fun stage => initial_gap anchor stage axis)
  exact (source.drop_equivalent anchor.depth).trans same

/-- The terminal endpoint represents the genuine rationally weighted original face lift from the same anchor. -/
public def terminal_equivalent (anchor : Anchor prepared saved point) (axis : Fin 3) :
    Equivalent (anchor.representative.realCoordinate axis).toApproximation
      ((anchor.path.point Clock.last).realCoordinate axis).toApproximation :=
  equivalentOfRealGap (anchor.representative.realCoordinate axis)
    ((anchor.path.point Clock.last).realCoordinate axis)
    (fun stage => anchor.representative.sample stage axis)
    (fun stage => (anchor.returnSample Clock.last stage).point axis)
    (fun _ => rfl) (fun stage => congrArg realPoint (anchor.path_sample Clock.last stage axis))
    (bracketRate prepared axis) (fun stage => terminal_gap anchor stage axis)

/-- The rational reference face belongs to the arbitrary original point's own certified component. -/
public theorem representative_component {proposal : MeshProposal prepared.flat.source}
    (mesh : SectionMesh proposal) (partition : ComponentPartition mesh.manifold.incidence)
    (anchor : Anchor prepared saved point) (source : PointLocation mesh partition point)
    (later : source.depth ≤ anchor.depth) :
    partition.root source.location.index = partition.root (anchor.location Clock.last 0).index := by
  let start := prepared.locateNearFace (point.sample anchor.depth) (point.inside anchor.depth)
    (point.residual_eq anchor.depth ▸ source.residual_lt anchor.depth later)
  exact (source.component_eq anchor.depth later start).trans
    (component_eq_of_same_point mesh partition start (anchor.location Clock.last 0)
      (fun axis => (anchor.ambient_last 0 axis).symm))

/-- The original level-set path has the exact arbitrary supplied name and the original rational face representative.

The two operational equivalences select the requisite endpoint sample
floors. The original clipped interpolation is unchanged at all interior
clocks.
-/
public def between (anchor : Anchor prepared saved point) : Between point anchor.representative := by
  let first := fun axis => (anchor.initial_equivalent axis).symm
  let last := fun axis => (anchor.terminal_equivalent axis).symm
  let path := anchor.path.withEndpoints point anchor.representative first last
  refine ⟨path, ?_, ?_⟩
  · intro stage axis
    exact congrArg (fun name => name.sample stage axis)
      (anchor.path.withEndpoints_first point anchor.representative first last)
  · intro stage axis
    exact congrArg (fun name => name.sample stage axis)
      (anchor.path.withEndpoints_last point anchor.representative first last)

end Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path.Anchor

namespace Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path

open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)
open SectionInput.Prepared
open FaceLift (ConvexWeights)

variable {box : Box} {input : SectionInput box} {equation : Sparse Purelib.Data.Rat.Fraction.Rational 3}
  {prepared : SectionInput.Prepared input equation}

/-- Build the original level-set path between two arbitrary named points in one checked component.

Each endpoint keeps its own location and exact original productive name.
Two certified collar paths lead to their actual rational face projections.
The retained mesh mate walk then gives an original path between those
reference points through their common root fibers.
-/
public def ofComponent {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence) (saved : SecantRanges equation box)
    {first last : PointApproximation box equation} (source : PointLocation mesh partition first)
    (target : PointLocation mesh partition last)
    (same : partition.root source.location.index = partition.root target.location.index) :
    Between first last := by
  let sourceAnchor := Anchor.prepare prepared saved first source.depth
  let targetAnchor := Anchor.prepare prepared saved last target.depth
  let a := sourceAnchor.val.location Clock.last 0
  let b := targetAnchor.val.location Clock.last 0
  let aWeights : ConvexWeights := ⟨a.coordinates.val, a.coordinates.property.1, a.coordinates.property.2.1⟩
  let bWeights : ConvexWeights := ⟨b.coordinates.val, b.coordinates.property.1, b.coordinates.property.2.1⟩
  have aRoot := sourceAnchor.val.representative_component mesh partition source sourceAnchor.property
  have bRoot := targetAnchor.val.representative_component mesh partition target targetAnchor.property
  let walk := partition.connect a.index b.index (aRoot.symm.trans (same.trans bRoot))
  let transferred := ofWalk prepared mesh walk aWeights bWeights
  have request (depth : Nat) (axis : Fin 3) :
      ((ofFaceLift (prepared.liftFace a.index aWeights.val aWeights.property.1 aWeights.property.2))).sample
        depth axis = sourceAnchor.val.representative.sample depth axis :=
    (ofFaceLift_sample_congr _ a.lift rfl depth axis).trans
      ((ofFaceLift_sample a.lift depth axis).trans (sourceAnchor.val.representative_sample depth axis).symm)
  have finish (depth : Nat) (axis : Fin 3) :
      ((ofFaceLift (prepared.liftFace b.index bWeights.val bWeights.property.1 bWeights.property.2))).sample
        depth axis = targetAnchor.val.representative.sample depth axis :=
    (ofFaceLift_sample_congr _ b.lift rfl depth axis).trans
      ((ofFaceLift_sample b.lift depth axis).trans (targetAnchor.val.representative_sample depth axis).symm)
  let middle : Between sourceAnchor.val.representative targetAnchor.val.representative :=
    ⟨transferred.path, fun depth axis => (transferred.first_eq depth axis).trans (request depth axis),
      fun depth axis => (transferred.last_eq depth axis).trans (finish depth axis)⟩
  exact (sourceAnchor.val.between.join middle).join targetAnchor.val.between.reverse

/-- The checked mesh roots classify original path components of all productive original level-set points.

Equal roots compute a path with the two exact supplied endpoint names.
Any productive original path between those names preserves the root by
the exhaustive finite clock and secant comparison.
-/
public theorem component_eq_iff_between (prepared : SectionInput.Prepared input equation)
    {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence) (saved : SecantRanges equation box)
    (first last : PointApproximation box equation) :
    partition.root (prepared.locatePointApproximation mesh partition saved first).location.index =
      partition.root (prepared.locatePointApproximation mesh partition saved last).location.index ↔
        Nonempty (Between first last) := by
  constructor
  · intro same
    exact ⟨ofComponent mesh partition saved (prepared.locatePointApproximation mesh partition saved first)
      (prepared.locatePointApproximation mesh partition saved last) same⟩
  · rintro ⟨path⟩
    exact path.component_eq prepared mesh partition saved

end Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path
