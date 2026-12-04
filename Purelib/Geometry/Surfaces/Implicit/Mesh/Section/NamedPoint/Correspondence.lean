module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Linear
import Purelib.Approximation.Gaussian.Geometric.Coherent.Tail
import Purelib.Approximation.Gaussian.Geometric.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Scale
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Dyadic
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Continuity
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Clock
import Purelib.Tactic.Ring
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Components
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Projection

/-! # Operational agreement of mesh-point names and their original implicit lifts -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PointLift

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_eq_mul_pow quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Scale (abs_le_halfPower)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {source : LinearPointApproximation prepared}
  {proposal : MeshProposal prepared.flat.source} {mesh : SectionMesh proposal}
  {partition : ComponentPartition mesh.manifold.incidence}

/-- Projecting each lifted observation recovers the corresponding original physical mesh point. -/
public theorem projectedPosition_eq (lift : PointLift source)
    (projection : PointProjection mesh partition lift.point) (stage : Nat) :
    prepared.linearPosition (projection.located stage).index (projection.located stage).coordinates.val =
      prepared.linearPosition (source.presentation (lift.anchor + (projection.anchor + stage))).1
        (source.presentation (lift.anchor + (projection.anchor + stage))).2.val := by
  let depth := projection.anchor + stage
  let sample := lift.reading depth
  have paid : ratAbs (lift.point.residual depth) < prepared.clearance.margin :=
    projection.component.residual_lt depth (projection.componentDepth.trans (Nat.le_add_right _ _))
  exact sample.linearPosition_of_located (projection.located stage) (lift.sample_eq depth)
    (lift.point.residual_eq depth ▸ paid)

/-- Every sufficiently late original mesh presentation belongs to the lifted point's certified component.

The original mesh occurrence may differ from the projection's returned
occurrence. The actual bracket sample and checked shared crossing keys
identify their component in the original mesh.
-/
public theorem projectedComponent_eq (lift : PointLift source)
    (projection : PointProjection mesh partition lift.point) (stage : Nat) :
    partition.root (source.presentation (lift.anchor + (projection.anchor + stage))).1 =
      partition.root projection.component.location.index := by
  let depth := projection.anchor + stage
  let sample := lift.reading depth
  let found := projection.located stage
  have same := lift.sample_eq depth
  have paid := projection.component.residual_lt depth (projection.componentDepth.trans (Nat.le_add_right _ _))
  have readback : sample.bracket.lowerValue = lift.point.residual depth :=
    sample.value_eq.trans ((equation.eval_congr _ _ same).symm.trans (lift.point.residual_eq depth).symm)
  let small := readback.symm ▸ paid
  let original := (sample.locateInSourceCell small).val
  exact (sample.component_eq mesh partition original small).trans
    ((component_eq_of_same_point mesh partition original found (fun axis => (same axis).symm)).trans
      (projection.component_eq stage).symm)

/-- The original productive mesh name agrees with the projection of its actual original-surface lift.

Each projected sample is exact at a displayed later mesh stage. The
two finite construction anchors determine the same coordinate tail,
and the comparison retains the original operational tolerance request.
-/
public def projectAfterLift (lift : PointLift source)
    (projection : PointProjection mesh partition lift.point) (axis : Fin 3) :
    Equivalent (source.coordinates axis).toApproximation (projection.coordinates axis).toApproximation := by
  let offset := lift.anchor + projection.anchor
  let original := source.coordinates axis
  let agreement := original.drop_equivalent offset
  apply agreement.withSamples original.toApproximation (projection.coordinates axis).toApproximation (fun _ => rfl)
  intro stage
  rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample,
    GeometricApproximation.drop_sample, projection.coordinates_sample axis stage, lift.projectedPosition_eq projection]
  change realPoint _ = (source.coordinates axis).sample (offset + stage)
  rw [source.coordinates_sample axis (offset + stage), Nat.add_assoc]

/-- A rational rate from the original residual scale, clock floor and spatial width. -/
private def returnRate (prepared : Prepared input equation) (point : PointApproximation box equation)
    (axis : Fin 3) : Rational :=
  (1 + (point.residualScale + 1) / prepared.sections.clockFloor) * (box.axis axis).width

/-- A projected observation and its lifted sample agree within the same explicit dyadic allowance. -/
private theorem returnDistance {point : PointApproximation box equation}
    (projection : PointProjection mesh partition point) (lift : PointLift projection.linearPoint)
    (stage : Nat) (axis : Fin 3) :
    ratAbs (point.sample (projection.anchor + (lift.anchor + stage)) axis - lift.point.sample stage axis) ≤
      (1 / 2 : Rational) ^ stage * returnRate prepared point axis := by
  let linearStage := lift.anchor + stage
  let originalDepth := projection.anchor + linearStage
  let located := projection.located linearStage
  let recovered := lift.reading stage
  let own := located.lift.crossingSample stage
  have physical : prepared.linearPosition (projection.linearPoint.presentation linearStage).1
      (projection.linearPoint.presentation linearStage).2.val =
      prepared.linearPosition located.index located.coordinates.val := rfl
  have same := (projection.linearPoint.liftAt linearStage).sample_eq_of_linearPosition_eq located.lift physical stage
  have sampleEq : lift.point.sample stage axis = own.point axis :=
    (lift.sample_eq stage axis).trans ((recovered.sample_eq axis).trans
      ((congrArg (fun position => spatialCoordinate position axis) same).trans (own.sample_eq axis).symm))
  let dyadic := (1 / 2 : Rational) ^ stage
  let residual := (point.residualScale + 1) * dyadic
  have depthOrder : stage ≤ originalDepth := (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have paid := (point.residual_bound originalDepth).trans
    (quarterRadius_antitone point.residualScale_nonneg depthOrder)
  have small : ratAbs (equation.eval (point.sample originalDepth)) ≤ residual := by
    have saved : point.residual originalDepth = equation.eval (point.sample originalDepth) :=
      point.residual_eq originalDepth
    rw [← saved]
    exact abs_le_halfPower point.residualScale_nonneg stage paid
  let floor := prepared.sections.clockFloor
  have distance := located.observationGap_le_halfPower residual small stage stage (Nat.le_refl _) axis
  rw [sampleEq]
  exact distance.trans_eq (by
    change (dyadic + residual / floor) * (box.axis axis).width = dyadic * returnRate prepared point axis
    unfold returnRate
    dsimp only [residual, floor]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1)

/-- Lifting the projection of a productive original point recovers its real Cartesian names.

The output uses the original mesh's located faces and signed brackets.
The cached original residual and bracket depth pay the difference from
the same represented original point at a later finite stage.
-/
public def liftAfterProjection {point : PointApproximation box equation}
    (projection : PointProjection mesh partition point) (lift : PointLift projection.linearPoint) (axis : Fin 3) :
    Equivalent (point.realCoordinate axis).toApproximation (lift.point.coordinates axis).toApproximation := by
  let offset := projection.anchor + lift.anchor
  let original := point.realCoordinate axis
  let tail := original.drop offset
  let rate := returnRate prepared point axis
  have compared : Equivalent tail.toApproximation (lift.point.coordinates axis).toApproximation :=
    tail.equivalentOfSamplesClose _ (rate ^ 2) (Arithmetic.sq_nonneg_direct _) (fun stage => by
      rw [GeometricApproximation.drop_sample, lift.coordinates_sample stage axis, Nat.add_assoc]
      change Purelib.Data.Gaussian.Norm.Basic.normSq
        (realPoint (point.sample (projection.anchor + (lift.anchor + stage)) axis) -
          realPoint ((lift.reading stage).point axis)) ≤ _
      rw [realPoint_sub, normSq_realPoint, ← lift.sample_eq stage axis, ← Bounds.Abs.abs_sq_direct,
        quarterRadius_eq_mul_pow, ← Dyadic.half_pow_sq stage, ← Fraction.Field.mul_pow_direct]
      exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
        ((returnDistance projection lift stage axis).trans_eq (Fraction.Field.mul_comm _ _)) 2)
  exact (original.drop_equivalent offset).trans compared

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PointLift
