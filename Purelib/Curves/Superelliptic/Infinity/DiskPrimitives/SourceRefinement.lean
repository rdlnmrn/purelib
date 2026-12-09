module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PathModel
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Primitive.MovingEndpoints
public import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Coherent models of all directed sides of the retained moving disk faces -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg quarterRadius_eq_mul_pow)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_nonneg_direct add_le_add_direct
  mul_le_mul_of_nonneg_left_direct)
open Purelib.Data.Rat.Fraction.Order (add_nonnegative)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

namespace DiskRimPreparation

variable {retained : ReciprocalPreparation charts rows start}
  {chart : Fin prepared.components.components.length} {disk : Disk component word}
  {rim : Fin word.length → ChartParameter retained chart}

/-- The exact center program uses the original reciprocal chart's own domain certificate. -/
private def centerProgram (retained : ReciprocalPreparation charts rows start)
    (chart : Fin prepared.components.components.length) : ChartParameter retained chart :=
  ⟨GeometricApproximation.exact charts.site.val.center, fun stage =>
    (GeometricApproximation.exact_sample charts.site.val.center stage).symm ▸ (retained.seed chart).center_inside⟩

/-- Select the original center or rim program by the disk's literal signed corner decoder. -/
private def cornerProgram (retained : ReciprocalPreparation charts rows start)
    (chart : Fin prepared.components.components.length) (disk : Disk component word)
    (rim : Fin word.length → ChartParameter retained chart) (face : Fin disk.1.length) (slot : Fin 3) :
    ChartParameter retained chart :=
  disk.cornerAtCount disk.1.length disk.word_length (centerProgram retained chart) rim face slot

/-- The selected program at the original observation clock reads the same saved native corner. -/
private theorem cornerProgram_sample {observationStage modelStage : Nat}
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (face : Fin disk.1.length) (slot : Fin 3) :
    (cornerProgram retained chart disk rim face slot).val.sample observationStage = saved.cornerPoint face slot := by
  let center := charts.site.val.center
  let read := fun program : ChartParameter retained chart => program.val.sample observationStage
  have centerRead : read (centerProgram retained chart) = center :=
    GeometricApproximation.exact_sample center observationStage
  have decoded : read (cornerProgram retained chart disk rim face slot) =
      disk.cornerAtCount disk.1.length disk.word_length (read (centerProgram retained chart))
        (fun index => read (rim index)) face slot :=
    disk.cornerAtCount_map disk.1.length disk.word_length (centerProgram retained chart) rim read face slot
  let point := fun index : Fin word.length => (saved.2.1.val (Fin.cast disk.word_length.symm index)).val
  have pointRead (index : Fin word.length) : read (rim index) = point index := by
    let position := Fin.cast disk.word_length.symm index
    exact ((saved.point_sample_eq position).trans
      (congrArg (fun index => read (rim index)) (Fin.ext rfl))).symm
  let joint : Fin word.length → {pair : Canonical × Canonical // pair.1 = pair.2} :=
    fun index => ⟨(read (rim index), point index), pointRead index⟩
  let centerJoint : {pair : Canonical × Canonical // pair.1 = pair.2} := ⟨(center, center), rfl⟩
  let selected := disk.cornerAtCount disk.1.length disk.word_length centerJoint joint face slot
  have first : selected.val.1 =
      disk.cornerAtCount disk.1.length disk.word_length center (fun index => read (rim index)) face slot :=
    disk.cornerAtCount_map disk.1.length disk.word_length centerJoint joint (fun value => value.val.1) face slot
  have last : selected.val.2 = saved.cornerPoint face slot :=
    (disk.cornerAtCount_map disk.1.length disk.word_length centerJoint joint (fun value => value.val.2) face slot).trans
      (saved.cornerPoint_decode face slot).symm
  rw [centerRead] at decoded
  exact decoded.trans (first.symm.trans (selected.property.trans last))

/-- The original built path model reads the two directed corner programs at the same observation clock. -/
private theorem sourcePathModel_moving_read {observationStage modelStage : Nat}
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (edge : SourceEdge disk.1.length) :
    let value := saved.2.2.1.1.val.primitive.value
    (saved.sourcePathModel edge).integralSample =
      value.eval ((cornerProgram retained chart disk rim edge.source edge.last).val.sample observationStage) -
        value.eval ((cornerProgram retained chart disk rim edge.source edge.first).val.sample observationStage) := by
  intro value
  rw [saved.sourcePathModel_eq edge, saved.pathModelOfMixed_integral,
    saved.cornerProgram_sample edge.source edge.first, saved.cornerProgram_sample edge.source edge.last]

/-- Build a coherent directed source program from the same complete staged disk preparations.

Each stage keeps its original observation and model clocks, its mixed
polynomial and both stored corner coordinates. The chart's existing moving-endpoint rate is proved for the
two original ordered programs selected by the disk's signed decoder.
-/
public def prepareMovingSourceRefinement
    {observationClock modelClock : Nat → Nat} (zero : retained.Mixed chart 0)
    (observationFloor : ∀ stage, stage ≤ observationClock stage)
    (modelFloor : ∀ stage, stage ≤ modelClock stage)
    (observationOrdered : ∀ {earlier later}, earlier ≤ later → observationClock earlier ≤ observationClock later)
    (saved : (stage : Nat) → retained.DiskRimPreparation chart disk rim (observationClock stage) (modelClock stage))
    (edge : SourceEdge disk.1.length) : RefinementProgram := by
  let first := cornerProgram retained chart disk rim edge.source edge.first
  let last := cornerProgram retained chart disk rim edge.source edge.last
  let model := fun stage => (saved stage).sourcePathModel edge
  let scale := retained.movingIncrementScale chart zero first last
  have close {earlier later : Nat} (ordered : earlier ≤ later) :
      normSq ((model later).integralSample - (model earlier).integralSample) ≤ quarterRadius scale earlier := by
    have paid := retained.movingIncrement_close chart zero first last
      (saved earlier).2.2.1.1.val (saved later).2.2.1.1.val
      (modelFloor earlier) (ordered.trans (modelFloor later)) (observationFloor earlier) (observationOrdered ordered)
    have read := congrArg₂ (fun a b : Canonical => normSq (a - b))
      ((saved later).sourcePathModel_moving_read edge) ((saved earlier).sourcePathModel_moving_read edge)
    exact read.trans_le paid
  have atZero : quarterRadius scale 0 = scale := by
    rw [quarterRadius_eq_mul_pow, pow_zero, mul_one]
  have scaleNonnegative : 0 ≤ scale :=
    (normSq_nonneg _).trans ((close (earlier := 0) (later := 0) le_rfl).trans_eq atZero)
  let centerBound := 2 * (scale + normSq (model 0).integralSample)
  refine ⟨model, scale, scaleNonnegative, ?_, ?_, centerBound, ?_, ?_⟩
  · intro stage
    change ((saved stage).sourcePathModel edge).aggregateAllowance ≤ _
    rw [(saved stage).sourcePathModel_eq edge, (saved stage).pathModelOfMixed_allowance]
    exact quarterRadius_nonneg scaleNonnegative _
  · intro earlier later ordered
    exact (normSq_eq_canonical _).symm.trans_le (close ordered)
  · exact mul_nonneg_direct (by decide) (add_nonnegative scaleNonnegative (normSq_nonneg _))
  · intro stage
    have uncentered := normSq_sub_le_via (model stage).integralSample (model 0).integralSample 0
    have left := congrArg normSq (Gaussian.Basic.sub_zero (model stage).integralSample)
    have middle := congrArg normSq (Gaussian.Basic.sub_zero (model 0).integralSample)
    have right := congrArg (fun value => 2 * (normSq
      ((model stage).integralSample - (model 0).integralSample) + value)) middle
    have bound := left.symm.trans_le (uncentered.trans_eq right)
    have movement := (close (Nat.zero_le stage)).trans_eq atZero
    have reference := Rat.Fraction.Order.Basic.le_refl (normSq (model 0).integralSample)
    have total := mul_le_mul_of_nonneg_left_direct (add_le_add_direct movement reference)
      (by decide : (0 : Rational) ≤ 2)

    exact (normSq_eq_canonical _).symm.trans_le (bound.trans total)

/-- Every refinement stage keeps the exact original path model of that saved staged corner table. -/
public theorem prepareMovingSourceRefinement_model
    {observationClock modelClock : Nat → Nat} (zero : retained.Mixed chart 0)
    (observationFloor : ∀ stage, stage ≤ observationClock stage)
    (modelFloor : ∀ stage, stage ≤ modelClock stage)
    (observationOrdered : ∀ {earlier later}, earlier ≤ later → observationClock earlier ≤ observationClock later)
    (saved : (stage : Nat) → retained.DiskRimPreparation chart disk rim (observationClock stage) (modelClock stage))
    (edge : SourceEdge disk.1.length) (stage : Nat) :
    ((prepareMovingSourceRefinement zero observationFloor modelFloor observationOrdered
      saved edge).model stage) = (saved stage).sourcePathModel edge := by
  unfold prepareMovingSourceRefinement
  rfl

/-- The same exact stages read all original corner-table increments, including reversed and radial sides. -/
public theorem prepareMovingSourceRefinement_sample
    {observationClock modelClock : Nat → Nat} (zero : retained.Mixed chart 0)
    (observationFloor : ∀ stage, stage ≤ observationClock stage)
    (modelFloor : ∀ stage, stage ≤ modelClock stage)
    (observationOrdered : ∀ {earlier later}, earlier ≤ later → observationClock earlier ≤ observationClock later)
    (saved : (stage : Nat) → retained.DiskRimPreparation chart disk rim (observationClock stage) (modelClock stage))
    (edge : SourceEdge disk.1.length) (stage : Nat) :
    ((prepareMovingSourceRefinement zero observationFloor modelFloor observationOrdered
      saved edge).model stage).integralSample =
      edge.increment (saved stage).2.2.2.val :=
  (congrArg PathModel.integralSample (prepareMovingSourceRefinement_model
    zero observationFloor modelFloor observationOrdered saved edge stage)).trans
    ((saved stage).sourcePathModel_integral edge)

/-- Each original stage of the moving source program integrates its displayed model exactly. -/
public theorem prepareMovingSourceRefinement_allowance
    {observationClock modelClock : Nat → Nat} (zero : retained.Mixed chart 0)
    (observationFloor : ∀ stage, stage ≤ observationClock stage)
    (modelFloor : ∀ stage, stage ≤ modelClock stage)
    (observationOrdered : ∀ {earlier later}, earlier ≤ later → observationClock earlier ≤ observationClock later)
    (saved : (stage : Nat) → retained.DiskRimPreparation chart disk rim (observationClock stage) (modelClock stage))
    (edge : SourceEdge disk.1.length) (stage : Nat) :
    ((prepareMovingSourceRefinement zero observationFloor modelFloor observationOrdered
      saved edge).model stage).aggregateAllowance = 0 := by
  rw [prepareMovingSourceRefinement_model, (saved stage).sourcePathModel_eq edge,
    (saved stage).pathModelOfMixed_allowance]

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
