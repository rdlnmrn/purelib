module

public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Components
public import Purelib.Geometry.Surfaces.Implicit.Segment
public import Purelib.Topology.Surface.Triangulation.Components
import Purelib.Approximation.Gaussian.Geometric.Cartesian
import Purelib.Approximation.Gaussian.Geometric.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Components
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Projection.Separation
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Resolution
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment.Comparison
import Purelib.Tactic.Ring

/-! # Productive coordinate names on an original lifted implicit face -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_re realPoint_im realPoint_sub normSq_realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)
open SectionVolume (ObservationComparison)
open Transition (ReturnBudget componentDepth componentMap componentMap_eq_of_sample)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {face other : Fin prepared.flat.faceCount}
  {weights otherWeights : Fin 3 → Rational}

/-- Read an original Cartesian coordinate on each vertex of the retained tetrahedron. -/
private def axisRead (lifted : FaceLift prepared face weights) (axis : Fin 3) : Fin 4 → Rational :=
  (input.partition.leaves.get (divNat lifted.cell)).tetrahedronCoordinate (modNat lifted.cell) axis

/-- The actual Cartesian coordinate of a lifted implicit point as a geometric approximation.

The affine coordinate uses the original oriented fiber endpoints. Each
stage reads the actual lower clock of the same signed bracket, so the
construction does not choose an exact rational root.
-/
public def coordinateApproximation (lifted : FaceLift prepared face weights)
    (axis : Fin 3) : GeometricApproximation :=
  let first := lifted.fiber.first.affine (lifted.axisRead axis)
  let last := lifted.fiber.last.affine (lifted.axisRead axis)
  (GeometricApproximation.exact (realPoint first)).add
    ((GeometricApproximation.exact (realPoint (last - first))).mul lifted.crossing.clockApproximation)

/-- The coordinate approximation reads exactly the same original crossing sample at every stage. -/
public theorem coordinateApproximation_sample (lifted : FaceLift prepared face weights)
    (axis : Fin 3) (depth : Nat) :
    (lifted.coordinateApproximation axis).sample depth = realPoint ((lifted.crossingSample depth).point axis) := by
  let sample := lifted.crossingSample depth
  let readings := lifted.axisRead axis
  have read : sample.point axis = sample.barycentric.affine readings := sample.point_eq axis
  rw [sample.barycentric_eq, lifted.fiber.atTime_affine] at read
  unfold coordinateApproximation
  rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
    GeometricApproximation.exact_sample, Bracket.clockApproximation_sample, ← sample.bracket_eq]
  apply Basic.ext
  · rw [Basic.add_re, Basic.mul_re]
    simp only [realPoint_re, realPoint_im]
    change _ = sample.point axis
    rw [read]
    ring1
  · rw [Basic.add_im, Basic.mul_im]
    simp only [realPoint_re, realPoint_im]
    ring1

/-- Equal original linear points give equivalent actual Cartesian approximations on each axis. -/
public def coordinateEquivalence (first : FaceLift prepared face weights)
    (last : FaceLift prepared other otherWeights)
    (same : prepared.linearPosition face weights = prepared.linearPosition other otherWeights) (axis : Fin 3) :
    Equivalent (first.coordinateApproximation axis).toApproximation
      (last.coordinateApproximation axis).toApproximation :=
  (first.coordinateApproximation axis).equivalentOfSamplesClose (last.coordinateApproximation axis) 0 le_rfl
    (fun depth => by
      let left := first.crossingSample depth
      let right := last.crossingSample depth
      have spatial := first.sample_eq_of_linearPosition_eq last same depth
      have coordinate : left.point axis = right.point axis :=
        (left.sample_eq axis).trans ((congrArg (fun point => spatialCoordinate point axis) spatial).trans
          (right.sample_eq axis).symm)
      rw [coordinateApproximation_sample, coordinateApproximation_sample]
      change _ ≤ quarterRadius 0 depth
      rw [coordinate, realPoint_sub, sub_self, normSq_realPoint]
      have zero : (0 : Rational) ^ 2 = 0 := by decide +kernel
      exact zero.trans_le (quarterRadius_nonneg le_rfl _))

/-- Synchronize the three original coordinate comparisons at actual finite bracket stages. -/
private def compareCoordinateStages {rightInput : SectionInput box} {right : Prepared rightInput equation}
    {index : Fin right.flat.faceCount} {coordinates : Fin 3 → Rational}
    (first : FaceLift prepared face weights) (last : FaceLift right index coordinates)
    (agree : ∀ axis : Fin 3, Equivalent (first.coordinateApproximation axis).toApproximation
      (last.coordinateApproximation axis).toApproximation)
    (gap : Rational) (positive : 0 < gap) (firstFloor lastFloor : Nat) :
    {stages : Nat × Nat // firstFloor ≤ stages.1 ∧ lastFloor ≤ stages.2 ∧
      ∀ axis : Fin 3, ratAbs ((last.crossingSample stages.2).point axis -
        (first.crossingSample stages.1).point axis) ≤ gap} := by
  let paid := GeometricApproximation.compareCartesianStages first.coordinateApproximation
    last.coordinateApproximation agree gap positive firstFloor lastFloor
  refine ⟨paid.val, paid.property.1, paid.property.2.1, ?_⟩
  intro axis
  have same := paid.property.2.2 axis
  rw [coordinateApproximation_sample, coordinateApproximation_sample, realPoint_re, realPoint_re] at same
  exact same.le

/-- Equivalent Cartesian names identify the same physical linear point of a checked mesh.

The three original comparisons produce a common pair of later bracket
stages. The positive separation of distinct linear positions identifies
the point, including when it has two incident face presentations.
-/
public theorem linearPosition_eq_of_coordinateEquivalence (first : FaceLift prepared face weights)
    (last : FaceLift prepared other otherWeights) (saved : SecantRanges equation box)
    (agree : ∀ axis : Fin 3, Equivalent (first.coordinateApproximation axis).toApproximation
      (last.coordinateApproximation axis).toApproximation) :
    prepared.linearPosition face weights = prepared.linearPosition other otherWeights := by
  apply (first.linearPosition_eq_iff_close_samples last saved).mpr
  intro gap positive firstFloor lastFloor
  let paid := compareCoordinateStages first last agree gap positive firstFloor lastFloor
  exact ⟨paid.val.1, paid.val.2, paid.property⟩

/-- Equivalent original lifted points in independent preparations belong to corresponding components.

The actual coordinate comparisons can refer to nonrational roots. A
shared finite accuracy puts both retained samples in one target
component through the original ambient segment, and each sample
identifies the appropriate original mesh component.
-/
public theorem componentMap_eq_of_coordinateEquivalence
    {rightInput : SectionInput box} {right : Prepared rightInput equation} {index : Fin right.flat.faceCount}
    {coordinates : Fin 3 → Rational} {proposal : MeshProposal right.flat.source}
    (first : FaceLift prepared face weights) (last : FaceLift right index coordinates)
    (saved : SecantRanges equation box) (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence)
    (agree : ∀ axis : Fin 3, Equivalent (first.coordinateApproximation axis).toApproximation
      (last.coordinateApproximation axis).toApproximation) :
    componentMap prepared right saved mesh partition face = partition.root index := by
  let budget := ReturnBudget.prepare right right saved 1 (by decide +kernel)
  let required := componentDepth prepared right saved face
  let firstFloor := max required (first.residualDepth budget.residual)
  let lastFloor := last.residualDepth right.clearance.margin
  let paid := compareCoordinateStages first last agree budget.gap budget.gap_pos firstFloor lastFloor
  let left := first.crossingSample paid.val.1
  let rightSample := last.crossingSample paid.val.2
  have firstResidual :=
    left.residual_lt budget.residual_pos ((Purelib.Data.Nat.Order.le_max_right _ _).trans paid.property.1)
  have firstSmall : ratAbs left.bracket.lowerValue < right.clearance.margin :=
    (firstResidual.trans_le budget.target_paid).trans (Field.half_lt_self right.clearance.positive)
  have lastSmall := rightSample.residual_lt right.clearance.positive paid.property.2.1
  let firstLocation := right.locateNearFace left.point left.inside (left.value_eq ▸ firstSmall)
  let lastLocation := right.locateNearFace rightSample.point rightSample.inside (rightSample.value_eq ▸ lastSmall)
  let residual := saved.segmentResidual left.inside rightSample.inside ⟨left.bracket.lowerValue, left.value_eq⟩
  have halfPaid : residual.bound ≤ right.clearance.margin / 2 :=
    residual.bound_eq.trans_le (budget.segmentAllowance_le _ _ _ firstResidual.le paid.property.2.2)
  let compared := ObservationComparison.ofResidual right.sectionsReady right.proper right.clearance right.checkedFaces
    firstLocation.original lastLocation.original residual
    (halfPaid.trans_lt (Field.half_lt_self right.clearance.positive))
  have selected := componentMap_eq_of_sample saved mesh partition left firstLocation
    ((Purelib.Data.Nat.Order.le_max_left _ _).trans paid.property.1)
  exact selected.trans ((component_eq_of_covered_segment mesh partition firstLocation lastLocation compared).trans
    (rightSample.component_eq mesh partition lastLocation lastSmall).symm)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
