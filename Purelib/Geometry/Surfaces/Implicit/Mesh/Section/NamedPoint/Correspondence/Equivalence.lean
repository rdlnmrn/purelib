module
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Continuity
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Lift
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Correspondence
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Projection.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Cartesian
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.SmallWidth
import Purelib.Tactic.Ring

/-! # Invariance under equivalent productive mesh-point names -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PointLift

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_re realPoint_sub normSq_realPoint)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_sq_direct abs_sub_comm_direct)
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open SmallWidth (shrinkingWidth shrinkingWidth_pos coefficient_mul_shrinkingWidth_lt
  coefficient_mul_shrinkingWidth_sq_lt)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {source target : LinearPointApproximation prepared}

/-- A requested positive error determines a common finite bracket depth with that dyadic error. -/
private theorem halfPower_lt (gap : Rational) (positive : 0 < gap) :
    (1 / 2 : Rational) ^ firstQuarterBelow 1 0 (gap ^ 2) < gap := by
  let depth := firstQuarterBelow 1 0 (gap ^ 2)
  have paid := firstQuarterBelow_accurate 1 (by decide +kernel) 0 (gap ^ 2)
    (Arithmetic.exact_rational_sq_pos positive.ne')
  rw [quarterRadius_eq_mul_pow, one_mul, ← Dyadic.half_pow_sq] at paid
  exact Bounds.Square.lt_of_sq_lt_sq_of_nonneg positive.le paid

/-- Close original mesh presentations and later bracket depths pay the same rational lift coefficient. -/
private theorem laterSamplesDistance (first : PointLift source) (last : PointLift target)
    (earlier later depth : Nat) (firstPaid : depth ≤ earlier) (lastPaid : depth ≤ later)
    (gap : Rational) (positive : 0 < gap) (dyadic : (1 / 2 : Rational) ^ depth ≤ gap)
    (close : ∀ axis, ratAbs (target.sample (last.anchor + later) axis -
      source.sample (first.anchor + earlier) axis) ≤ gap)
    (small : prepared.sections.affineGapRate * gap ≤ prepared.clearance.margin / 2)
    (axis : Fin 3) :
    ratAbs ((first.reading earlier).point axis - (last.reading later).point axis) ≤
      (prepared.sections.liftGapRate prepared.clearance axis + prepared.sections.liftDepthRate axis +
        2 * (box.axis axis).width) * gap := by
  let sourceFiber := source.liftAt (first.anchor + earlier)
  let targetFiber := target.liftAt (last.anchor + later)
  let sourcePoint := (first.reading earlier).point axis
  let targetPoint := (last.reading later).point axis
  let sourceMid := (sourceFiber.crossingSample depth).point axis
  let targetMid := (targetFiber.crossingSample depth).point axis
  let rate := prepared.sections.liftGapRate prepared.clearance axis
  let error := prepared.sections.liftDepthRate axis
  let width := (box.axis axis).width
  have initial : ratAbs (sourcePoint - sourceMid) ≤ gap * width :=
    ((sourceFiber.crossingSample depth).refinementDistance (first.reading earlier) firstPaid axis).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct dyadic (box.axis axis).width_nonneg)
  have finish : ratAbs (targetMid - targetPoint) ≤ gap * width :=
    (abs_sub_comm_direct _ _).le.trans
      (((targetFiber.crossingSample depth).refinementDistance (last.reading later) lastPaid axis).trans
        (Arithmetic.mul_le_mul_of_nonneg_right_direct dyadic (box.axis axis).width_nonneg))
  have shifted : ratAbs (sourceMid - targetMid) ≤ rate * gap + gap * error :=
    (sourceFiber.sampleDistance targetFiber gap positive.le close small depth axis).trans
      (Arithmetic.add_le_add_direct (Basic.le_refl _)
        (Arithmetic.mul_le_mul_of_nonneg_right_direct dyadic (prepared.sections.liftDepthRate_nonneg axis)))
  change ratAbs (sourcePoint - targetPoint) ≤ (rate + error + 2 * width) * gap
  rw [show sourcePoint - targetPoint =
    (sourcePoint - sourceMid) + ((sourceMid - targetMid) + (targetMid - targetPoint)) by ring1]
  calc
    _ ≤ ratAbs (sourcePoint - sourceMid) + ratAbs ((sourceMid - targetMid) + (targetMid - targetPoint)) :=
      abs_add_le_direct _ _
    _ ≤ gap * width + (rate * gap + gap * error + gap * width) :=
      Arithmetic.add_le_add_direct initial ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct shifted finish))
    _ = _ := by ring1

/-- Equivalent mesh names lift to equivalent original Cartesian names.

A requested squared tolerance computes actual original tail indices
whose samples stay within the same affine collar. A common finite
bracket depth pays their original root samples and every later depth.
-/
public def coordinateEquivalence (first : PointLift source) (last : PointLift target)
    (agree : ∀ axis, Equivalent (source.coordinates axis).toApproximation (target.coordinates axis).toApproximation)
    (axis : Fin 3) :
    Equivalent (first.point.coordinates axis).toApproximation (last.point.coordinates axis).toApproximation where
  compare firstStart lastStart tolerance positive := by
    let rate := prepared.sections.liftGapRate prepared.clearance axis + prepared.sections.liftDepthRate axis +
      2 * (box.axis axis).width
    have rateNonneg : 0 ≤ rate ^ 2 := Arithmetic.sq_nonneg_direct _
    let affine := prepared.sections.affineGapRate
    have affineNonneg := prepared.sections.affineGapRate_nonneg
    have halfPositive := Field.div_pos_direct prepared.clearance.positive (by decide +kernel : (0 : Rational) < 2)
    let safety := shrinkingWidth affine (prepared.clearance.margin / 2)
    let desired := shrinkingWidth (rate ^ 2) tolerance
    let gap := min safety desired
    have gapPositive : 0 < gap := Basic.lt_min (shrinkingWidth_pos affineNonneg halfPositive)
      (shrinkingWidth_pos rateNonneg positive)
    have small : affine * gap ≤ prepared.clearance.margin / 2 :=
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_left _ _) affineNonneg).trans_lt
        (coefficient_mul_shrinkingWidth_lt affineNonneg halfPositive)).le
    let depth := firstQuarterBelow 1 0 (gap ^ 2)
    have dyadic : (1 / 2 : Rational) ^ depth ≤ gap := (halfPower_lt gap gapPositive).le
    let firstFloor := max firstStart depth
    let lastFloor := max lastStart depth
    let tails := GeometricApproximation.compareCartesianTails source.coordinates target.coordinates
      agree gap gapPositive (first.anchor + firstFloor) (last.anchor + lastFloor)
    let earlier := tails.val.1 - first.anchor
    let later := tails.val.2 - last.anchor
    have readFirst : first.anchor + earlier = tails.val.1 :=
      (Nat.add_comm _ _).trans (Nat.sub_add_cancel ((Nat.le_add_right _ _).trans tails.property.1))
    have readLast : last.anchor + later = tails.val.2 :=
      (Nat.add_comm _ _).trans (Nat.sub_add_cancel ((Nat.le_add_right _ _).trans tails.property.2.1))
    have leftPaid : firstFloor ≤ earlier := Nat.le_of_add_le_add_left (readFirst ▸ tails.property.1)
    have rightPaid : lastFloor ≤ later := Nat.le_of_add_le_add_left (readLast ▸ tails.property.2.1)
    refine ⟨earlier, later, (Purelib.Data.Nat.Order.le_max_left _ _).trans leftPaid,
      (Purelib.Data.Nat.Order.le_max_left _ _).trans rightPaid, ?_⟩
    intro leftStage rightStage leftAfter rightAfter
    have leftAdmitted := leftPaid.trans leftAfter
    have rightAdmitted := rightPaid.trans rightAfter
    have leftDepth : depth ≤ leftStage := (Purelib.Data.Nat.Order.le_max_right _ _).trans leftAdmitted
    have rightDepth : depth ≤ rightStage := (Purelib.Data.Nat.Order.le_max_right _ _).trans rightAdmitted
    have leftTail : tails.val.1 ≤ first.anchor + leftStage := readFirst.symm.trans_le
      (Nat.add_le_add_left leftAfter _)
    have rightTail : tails.val.2 ≤ last.anchor + rightStage := readLast.symm.trans_le
      (Nat.add_le_add_left rightAfter _)
    have close (axis : Fin 3) : ratAbs (target.sample (last.anchor + rightStage) axis -
        source.sample (first.anchor + leftStage) axis) ≤ gap := by
      have close := tails.property.2.2 leftTail rightTail axis
      rw [source.coordinates_sample, target.coordinates_sample, realPoint_re, realPoint_re] at close
      exact close.le
    have distance := laterSamplesDistance first last leftStage rightStage depth leftDepth rightDepth gap gapPositive
      dyadic close small axis
    have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) distance 2
    rw [abs_sq_direct, Fraction.Field.mul_pow_direct] at squared
    rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample,
      first.coordinates_sample leftStage axis, last.coordinates_sample rightStage axis, realPoint_sub, normSq_realPoint]
    exact squared.trans_lt ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.pow_le_pow_direct gapPositive.le
      (Basic.min_le_right _ _) 2) rateNonneg).trans_lt (coefficient_mul_shrinkingWidth_sq_lt rateNonneg positive))

/-- Transfer the original point represented by a mesh name to another independently prepared mesh. -/
public def transfer {otherInput : SectionInput box} (lift : PointLift source)
    (other : Prepared otherInput equation) {otherProposal : MeshProposal other.flat.source}
    (otherMesh : SectionMesh otherProposal) (otherPartition : ComponentPartition otherMesh.manifold.incidence)
    (saved : SecantRanges equation box) : PointProjection otherMesh otherPartition lift.point :=
  PointProjection.prepare (other.locatePointApproximation otherMesh otherPartition saved lift.point) saved

/-- Transfer to any independently prepared mesh of the same original equation and back preserves the mesh point.

Both transfers retain the actual source lift and independently
prepared target mesh. The original real coordinate comparison composes
the two operationally inverse constructions.
-/
public def transfer_roundTrip {otherInput : SectionInput box} {other : Prepared otherInput equation}
    {proposal : MeshProposal prepared.flat.source} {otherProposal : MeshProposal other.flat.source}
    {mesh : SectionMesh proposal} {otherMesh : SectionMesh otherProposal}
    {partition : ComponentPartition mesh.manifold.incidence}
    {otherPartition : ComponentPartition otherMesh.manifold.incidence}
    (first : PointLift source) (there : PointProjection otherMesh otherPartition first.point)
    (lifted : PointLift there.linearPoint) (returned : PointProjection mesh partition lifted.point)
    (saved : SecantRanges equation box) (axis : Fin 3) :
    Equivalent (source.coordinates axis).toApproximation (returned.coordinates axis).toApproximation := by
  let origin := first.transfer prepared mesh partition saved
  have same (coordinate : Fin 3) :
      Equivalent (first.point.realCoordinate coordinate).toApproximation
        (lifted.point.realCoordinate coordinate).toApproximation := by
    let original := lifted.liftAfterProjection there coordinate
    apply original.withSamples (first.point.realCoordinate coordinate).toApproximation
      (lifted.point.realCoordinate coordinate).toApproximation (fun _ => rfl)
    intro depth
    rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample,
      lifted.coordinates_sample depth coordinate]
    change realPoint (lifted.point.sample depth coordinate) = _
    rw [lifted.sample_eq depth coordinate]
  exact (first.projectAfterLift origin axis).trans (origin.coordinateEquivalence_of_real returned saved same axis)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PointLift
