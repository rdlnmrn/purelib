module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Projection
import Purelib.Approximation.Gaussian.Geometric.Cartesian
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.SmallWidth
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Projection
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Resolution
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment.Comparison

/-! # Agreement of projected coordinates for equivalent original point names -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PointProjection

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint_re realPoint_sub normSq_realPoint)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open SmallWidth (shrinkingWidth shrinkingWidth_pos coefficient_mul_shrinkingWidth_sq_lt)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)
open FaceLift.Transition (ReturnBudget)
open SectionVolume (ObservationComparison)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {partition : ComponentPartition mesh.manifold.incidence}
  {source target : PointApproximation box equation}

/-- Compare the two projected names using equivalent channels that read their original Cartesian coordinates. -/
private def coordinateEquivalenceUsing (first : PointProjection mesh partition source)
    (last : PointProjection mesh partition target) (saved : SecantRanges equation box)
    (firstChannels lastChannels : Fin 3 → GeometricApproximation)
    (leftRead : ∀ axis stage, ((firstChannels axis).sample stage).re = source.sample stage axis)
    (rightRead : ∀ axis stage, ((lastChannels axis).sample stage).re = target.sample stage axis)
    (agree : ∀ axis, Equivalent (firstChannels axis).toApproximation (lastChannels axis).toApproximation)
    (axis : Fin 3) :
    Equivalent (first.coordinates axis).toApproximation (last.coordinates axis).toApproximation where
  compare firstStart lastStart tolerance positive := by
    let rate := prepared.sections.projectionGapRate prepared.clearance axis
    let rateSquare := rate ^ 2
    have rateNonneg : 0 ≤ rateSquare := Arithmetic.sq_nonneg_direct _
    let wanted := shrinkingWidth rateSquare tolerance
    let budget := ReturnBudget.prepare prepared prepared saved wanted (shrinkingWidth_pos rateNonneg positive)
    let residualFloor := source.residualDepth budget.residual
    let firstFloor := max (first.anchor + firstStart) residualFloor
    let lastFloor := last.anchor + lastStart
    let tails := GeometricApproximation.compareCartesianTails firstChannels lastChannels
      agree budget.gap budget.gap_pos firstFloor lastFloor
    let start := tails.val.1 - first.anchor
    let finish := tails.val.2 - last.anchor
    have firstPaid : first.anchor + firstStart ≤ tails.val.1 :=
      (Purelib.Data.Nat.Order.le_max_left _ _).trans tails.property.1
    have lastPaid : last.anchor + lastStart ≤ tails.val.2 := tails.property.2.1
    have readFirst : first.anchor + start = tails.val.1 :=
      (Nat.add_comm _ _).trans (Nat.sub_add_cancel ((Nat.le_add_right _ _).trans firstPaid))
    have readLast : last.anchor + finish = tails.val.2 :=
      (Nat.add_comm _ _).trans (Nat.sub_add_cancel ((Nat.le_add_right _ _).trans lastPaid))
    refine ⟨start, finish, Nat.le_of_add_le_add_left (readFirst ▸ firstPaid),
      Nat.le_of_add_le_add_left (readLast ▸ lastPaid), ?_⟩
    intro firstStage lastStage firstLater lastLater
    let firstDepth := first.anchor + firstStage
    let lastDepth := last.anchor + lastStage
    have leftAfter : tails.val.1 ≤ firstDepth := readFirst.symm.trans_le (Nat.add_le_add_left firstLater _)
    have rightAfter : tails.val.2 ≤ lastDepth := readLast.symm.trans_le (Nat.add_le_add_left lastLater _)
    have small := source.residual_lt budget.residual_pos
      ((Purelib.Data.Nat.Order.le_max_right _ _).trans (tails.property.1.trans leftAfter))
    have close (coordinate : Fin 3) :
        ratAbs (target.sample lastDepth coordinate - source.sample firstDepth coordinate) ≤ budget.gap := by
      have distance := tails.property.2.2 leftAfter rightAfter coordinate
      rw [leftRead, rightRead] at distance
      exact distance.le
    let residual := saved.segmentResidual (source.inside firstDepth) (target.inside lastDepth)
      ⟨source.residual firstDepth, source.residual_eq firstDepth⟩
    have paid : residual.bound ≤ prepared.clearance.margin / 2 :=
      residual.bound_eq.trans_le (budget.segmentAllowance_le _ _ _ small.le close)
    have covered := paid.trans_lt (Field.half_lt_self prepared.clearance.positive)
    let left := first.located firstStage
    let right := last.located lastStage
    let comparison := ObservationComparison.ofResidual prepared.sectionsReady prepared.proper prepared.clearance
      prepared.checkedFaces left.original right.original residual covered
    have retained := ObservationComparison.ofResidual_residual prepared.sectionsReady prepared.proper prepared.clearance
      prepared.checkedFaces left.original right.original residual covered
    have halfPaid : comparison.residual.bound ≤ prepared.clearance.margin / 2 := by
      change comparison.residual = residual at retained
      rw [retained]
      exact paid
    have distance := comparison.distance_le_gap prepared.sectionsReady prepared.proper
      halfPaid budget.gap budget.gap_pos.le close axis
    have powered := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) distance 2
    rw [Bounds.Abs.abs_sq_direct, Fraction.Field.mul_pow_direct] at powered
    rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample,
      first.coordinates_sample, last.coordinates_sample, left.linearCoordinate_eq, right.linearCoordinate_eq,
      realPoint_sub, normSq_realPoint]
    exact powered.trans_lt
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.pow_le_pow_direct budget.gap_pos.le budget.gap_le 2)
        rateNonneg).trans_lt (coefficient_mul_shrinkingWidth_sq_lt rateNonneg positive))

/-- Equivalent original Cartesian names give equivalent productive coordinates in the same checked mesh. -/
public def coordinateEquivalence (first : PointProjection mesh partition source)
    (last : PointProjection mesh partition target) (saved : SecantRanges equation box)
    (agree : ∀ axis, Equivalent (source.coordinates axis).toApproximation (target.coordinates axis).toApproximation)
    (axis : Fin 3) :
    Equivalent (first.coordinates axis).toApproximation (last.coordinates axis).toApproximation :=
  coordinateEquivalenceUsing first last saved source.coordinates target.coordinates
    (fun _ _ => rfl) (fun _ _ => rfl) agree axis

/-- Equivalent physical Cartesian coordinates give equivalent productive projections in the same checked mesh.

The comparison uses the real coordinate streams and their exact
readbacks to the corresponding original observations.
-/
public def coordinateEquivalence_of_real (first : PointProjection mesh partition source)
    (last : PointProjection mesh partition target) (saved : SecantRanges equation box)
    (agree : ∀ axis,
      Equivalent (source.realCoordinate axis).toApproximation (target.realCoordinate axis).toApproximation)
    (axis : Fin 3) :
    Equivalent (first.coordinates axis).toApproximation (last.coordinates axis).toApproximation :=
  coordinateEquivalenceUsing first last saved source.realCoordinate target.realCoordinate
    (fun axis stage => realPoint_re (source.sample stage axis))
    (fun axis stage => realPoint_re (target.sample stage axis)) agree axis

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PointProjection
