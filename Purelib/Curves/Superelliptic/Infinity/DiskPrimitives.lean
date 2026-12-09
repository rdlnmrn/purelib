module

public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Primitive.Rim
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.CornerValues
import Purelib.Data.Vector.Basic

/-! # Native infinity disk faces evaluated on one retained rim model -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

/-- The original parameter-stage readings, one retained primitive, and cached face corner table.

Each native disk face reads the same centered evaluations at the two
original rim positions. The supplied native programs belong to the one
retained reciprocal chart and keep their independent observation index.
-/
@[expose] public def DiskPrimitives (retained : ReciprocalPreparation charts rows start)
    (chart : Fin prepared.components.components.length) (disk : Disk component word)
    (faceCount : Nat) (faceCount_eq : faceCount = disk.1.length)
    (parameters : Data.Vector (ChartParameter retained chart) faceCount)
    (observationStage modelStage : Nat) : Type :=
  (points : {values : Data.Vector {point : Canonical // (retained.seed chart).domain.Contains point} faceCount //
    ∀ position, values position = (parameters position).read observationStage}) ×
  (rim : retained.DiskRimPrimitives chart modelStage points.val) ×
    {faces : Data.Vector (PrimitiveValues 3) faceCount //
      ∀ face, faces face = disk.cornerValuesAtCount faceCount (faceCount_eq.trans disk.word_length)
        (fun index => rim.2.val (Fin.cast (faceCount_eq.trans disk.word_length).symm index))
        (Fin.cast faceCount_eq face)}

/-- Evaluate every retained rim program and the common primitive once before building the original faces.

The observation-stage inputs, shared centered values and materialized
native face readings are returned as actual caches with their exact
readbacks. No chart, disk or native endpoint program is rebuilt.
-/
public def prepareDiskPrimitives (actual : ComponentCoordinates prepared)
    (retained : ReciprocalPreparation actual rows start)
    (chart : Fin prepared.components.components.length) (disk : Disk component word)
    (faceCount : Nat) (faceCount_eq : faceCount = disk.1.length)
    (parameters : Data.Vector (ChartParameter retained chart) faceCount)
    (observationStage modelStage : Nat) :
    retained.DiskPrimitives chart disk faceCount faceCount_eq parameters observationStage modelStage :=
  let readPoint := fun position : Fin faceCount => (parameters position).read observationStage
  let points := vectorOfFn readPoint
  let rim := prepareDiskRimPrimitives actual retained chart modelStage points
  let values := rim.2.val
  let rimCount_eq := faceCount_eq.trans disk.word_length
  let readRim := fun position : Fin word.length => values (Fin.cast rimCount_eq.symm position)
  let readFace := fun face : Fin faceCount =>
    disk.cornerValuesAtCount faceCount rimCount_eq readRim (Fin.cast faceCount_eq face)
  ⟨⟨points, vectorOfFn_apply readPoint⟩, rim, ⟨vectorOfFn readFace, vectorOfFn_apply readFace⟩⟩

/-- The original rim-start programs and their shared primitive preparation on one retained disk.

The actual disk face count supplies the materialization dimension.
Each bounded word index is the original face index transported through
the stored length equality.
-/
@[expose] public def DiskRimPreparation (retained : ReciprocalPreparation charts rows start)
    (chart : Fin prepared.components.components.length) (disk : Disk component word)
    (rim : Fin word.length → ChartParameter retained chart) (observationStage modelStage : Nat) : Type :=
  let faceCount := disk.1.length
  (parameters : {values : Data.Vector (ChartParameter retained chart) faceCount //
      ∀ face, values face = rim (Fin.cast disk.word_length face)}) ×
    retained.DiskPrimitives chart disk faceCount rfl parameters.val observationStage modelStage

/-- Materialize the original rim programs from the stored face count, then prepare the common disk model. -/
public def prepareDiskFromRimStarts (actual : ComponentCoordinates prepared)
    (retained : ReciprocalPreparation actual rows start)
    (chart : Fin prepared.components.components.length) (disk : Disk component word)
    (rim : Fin word.length → ChartParameter retained chart) (observationStage modelStage : Nat) :
    retained.DiskRimPreparation chart disk rim observationStage modelStage :=
  let faceCount := disk.1.length
  let read := fun face : Fin faceCount => rim (Fin.cast disk.word_length face)
  let parameters := vectorOfFn read
  let prepared := prepareDiskPrimitives actual retained chart disk faceCount rfl parameters observationStage modelStage
  ⟨⟨parameters, vectorOfFn_apply read⟩, prepared⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
