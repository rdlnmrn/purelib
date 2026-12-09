module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
import Purelib.Data.Vector.Basic
import Purelib.Data.Fin.Cyclic.Successor

/-! # Read the center of the saved original infinity disk faces -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Vector.Basic (vectorOfFn vectorOfFn_apply)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

/-- The saved native face table reads zero at the centered infinity vertex. -/
public theorem DiskPrimitives.face_center {retained : ReciprocalPreparation charts rows start}
    {chart : Fin prepared.components.components.length} {disk : Disk component word}
    {faceCount : Nat} {faceCount_eq : faceCount = disk.1.length}
    {parameters : Data.Vector (ChartParameter retained chart) faceCount}
    {observationStage modelStage : Nat}
    (saved : retained.DiskPrimitives chart disk faceCount faceCount_eq parameters observationStage modelStage)
    (face : Fin faceCount) : saved.2.2.val face 0 = 0 := by
  let reading (position : Fin word.length) :=
    saved.2.1.2.val (Fin.cast (faceCount_eq.trans disk.word_length).symm position)
  have read := congrArg (fun values : PrimitiveValues 3 => values 0) (saved.2.2.property face)
  exact read.trans (disk.cornerValuesAtCount_center faceCount (faceCount_eq.trans disk.word_length)
    reading (Fin.cast faceCount_eq face))

/-- Read one cached face through the original rim bank and its unchanged signed corner order.

The rim vector is used by the proof of readback. The face remains a lookup
in the existing table built from the single shared reciprocal primitive.
-/
public theorem DiskPrimitives.face_eq_cornerValues {retained : ReciprocalPreparation charts rows start}
    {chart : Fin prepared.components.components.length} {disk : Disk component word}
    {faceCount : Nat} {faceCount_eq : faceCount = disk.1.length}
    {parameters : Data.Vector (ChartParameter retained chart) faceCount}
    {observationStage modelStage : Nat}
    (saved : retained.DiskPrimitives chart disk faceCount faceCount_eq parameters observationStage modelStage)
    (face : Fin faceCount) :
    let count_eq := faceCount_eq.trans disk.word_length
    let rim := vectorOfFn fun index => saved.2.1.2.val (Fin.cast count_eq.symm index)
    saved.2.2.val face = disk.cornerValues rim (Fin.cast faceCount_eq face) := by
  intro count_eq rim
  let reading := fun index : Fin word.length => saved.2.1.2.val (Fin.cast count_eq.symm index)
  have same := disk.cornerValuesAtCount_congr faceCount count_eq
    (first := fun index => rim index) (last := reading) (vectorOfFn_apply reading) (Fin.cast faceCount_eq face)
  exact (saved.2.2.property face).trans
    (same.symm.trans (disk.cornerValuesAtCount_eq faceCount count_eq rim (Fin.cast faceCount_eq face)))

namespace DiskRimPreparation

variable {retained : ReciprocalPreparation charts rows start}
  {chart : Fin prepared.components.components.length} {disk : Disk component word}
  {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}

set_option cleanup.letToHave false in
/-- The stored rim program has its original signed word index. -/
public theorem rimProgram_eq
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (position : Fin word.length) :
    saved.1.val (Fin.cast disk.word_length.symm position) = rim position := by
  let face : Fin disk.1.length := Fin.cast disk.word_length.symm position
  have read : saved.1.val face = rim (Fin.cast disk.word_length face) := saved.1.property face
  have index : Fin.cast disk.word_length face = position := Fin.ext rfl
  exact read.trans (congrArg rim index)

/-- The exact stored point reads the original bounded rim program at the requested stage. -/
public theorem point_sample_eq
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (index : Fin disk.1.length) :
    (saved.2.1.val index).val = (rim (Fin.cast disk.word_length index)).val.sample observationStage := by
  let parameter := saved.1.val index
  have first := congrArg Subtype.val (saved.2.1.property index)
  have last := congrArg (fun program : ChartParameter retained chart => program.val.sample observationStage)
    (saved.1.property index)
  exact first.trans ((parameter.read_eq observationStage).trans last)

/-- The cached oriented face has its actual centered coordinate readings. -/
public theorem face_readings (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (face : Fin disk.1.length) :
    let position := Fin.cast disk.word_length face
    let next := Fin.cast disk.word_length.symm
      (cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position)
    let values := saved.2.2.1.2.val
    let corners := saved.2.2.2.val face
    corners 0 = 0 ∧ corners 1 = values next ∧ corners 2 = values face := by
  intro position next values corners
  let read := fun index : Fin word.length => values (Fin.cast disk.word_length.symm index)
  let original := vectorOfFn read
  let successor := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
  have full : corners = disk.cornerValues original face := saved.2.face_eq_cornerValues face
  have law := disk.cornerValues_rim original face
  have first : corners 1 = values next :=
    (congrArg (fun values : PrimitiveValues 3 => values 1) full).trans
      (law.1.trans (vectorOfFn_apply read successor))
  have castRead : Fin.cast disk.word_length.symm position = face := Fin.ext rfl
  have last : corners 2 = values face :=
    (congrArg (fun values : PrimitiveValues 3 => values 2) full).trans
      (law.2.trans ((vectorOfFn_apply read position).trans (congrArg (fun face => values face) castRead)))
  exact ⟨saved.2.face_center face, first, last⟩

end DiskRimPreparation

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
