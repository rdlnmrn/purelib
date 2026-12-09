module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PathModel
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Primitive.MovingEndpoints
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Tactic.Ring

/-! # Move both original named endpoints of one installed opposite disk rim side -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

namespace DiskRimPreparation

variable {retained : ReciprocalPreparation charts rows start}
  {chart : Fin prepared.components.components.length} {disk : Disk component word}
  {rim : Fin word.length → ChartParameter retained chart}

/-- The signed rim model reads the following and current original rim programs in that order. -/
private theorem rim_pathIntegral_eq_samples {observationStage modelStage : Nat}
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (face : Fin disk.1.length) :
    let position := Fin.cast disk.word_length face
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    let value := saved.2.2.1.1.val.primitive.value
    (saved.sourcePathModel ⟨face, 1, 2⟩).integralSample =
      value.eval ((rim position).val.sample observationStage) -
        value.eval ((rim next).val.sample observationStage) := by
  intros position next value
  let nextFace := Fin.cast disk.word_length.symm next
  let origin := value.eval charts.site.val.center
  have read := saved.face_readings face
  have lastPoint : (saved.2.1.val face).val = (rim position).val.sample observationStage := saved.point_sample_eq face
  have firstPoint : (saved.2.1.val nextFace).val = (rim next).val.sample observationStage :=
    (saved.point_sample_eq nextFace).trans
      (congrArg (fun index => (rim index).val.sample observationStage) (Fin.ext rfl))
  have finish : saved.2.2.2.val face 2 = value.eval ((rim position).val.sample observationStage) - origin :=
    read.2.2.trans ((saved.2.2.1.2.property face).trans (congrArg (fun point => value.eval point - origin) lastPoint))
  have begin : saved.2.2.2.val face 1 = value.eval ((rim next).val.sample observationStage) - origin :=
    read.2.1.trans
      ((saved.2.2.1.2.property nextFace).trans (congrArg (fun point => value.eval point - origin) firstPoint))
  have native := saved.sourcePathModel_integral (⟨face, 1, 2⟩ : SourceEdge disk.1.length)
  change (saved.sourcePathModel ⟨face, 1, 2⟩).integralSample =
    saved.2.2.2.val face 2 - saved.2.2.2.val face 1 at native
  exact native.trans ((congrArg₂ (· - ·) finish begin).trans (by unfold origin; ring1))

/-- The original signed rim-side models have a uniform rate when both installed clocks advance.

The two disk preparations retain the same native rim programs. The signed
side follows corner 1 to corner 2, using their actual model and observation
stages, and its scalar bound is independent of later model coefficients.
-/
public theorem movingRimPath_close (zero : retained.Mixed chart 0)
    {earlierModel laterModel earlierObservation laterObservation stage : Nat}
    (earlier : retained.DiskRimPreparation chart disk rim earlierObservation earlierModel)
    (later : retained.DiskRimPreparation chart disk rim laterObservation laterModel)
    (face : Fin disk.1.length)
    (earlierModelFloor : stage ≤ earlierModel) (laterModelFloor : stage ≤ laterModel)
    (observationFloor : stage ≤ earlierObservation) (observationOrder : earlierObservation ≤ laterObservation) :
    let position := Fin.cast disk.word_length face
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    normSq ((later.sourcePathModel ⟨face, 1, 2⟩).integralSample -
      (earlier.sourcePathModel ⟨face, 1, 2⟩).integralSample) ≤
      quarterRadius (retained.movingIncrementScale chart zero (rim next) (rim position)) stage := by
  intros position next
  have estimate := retained.movingIncrement_close chart zero (rim next) (rim position)
    earlier.2.2.1.1.val later.2.2.1.1.val earlierModelFloor laterModelFloor observationFloor observationOrder
  have reads := congrArg₂ (fun first last : Canonical => normSq (first - last))
    (later.rim_pathIntegral_eq_samples face) (earlier.rim_pathIntegral_eq_samples face)
  exact reads.trans_le estimate

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
