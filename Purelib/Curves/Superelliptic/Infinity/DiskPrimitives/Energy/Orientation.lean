module
public import Purelib.Integration.Energy.AffineTriangle

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PathModel
import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Data.Vector.Basic
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Tactic.Ring

/-! # Signed area at the original cached infinity disk corners -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Vector.Basic (vectorOfFn vectorOfFn_apply)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Integration.Energy.AffineTriangle
  (crossEnergy crossEnergy_pos_of_inversePower_payment)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

namespace DiskRimPreparation

variable {retained : ReciprocalPreparation charts rows start}
  {chart : Fin prepared.components.components.length} {disk : Disk component word}
  {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}

/-- An actual cached disk face reads zero, its original successor start, and its original current start. -/
public theorem cornerPoint_rimSamples (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (face : Fin disk.1.length) :
    let position := Fin.cast disk.word_length face
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    saved.cornerPoint face 0 = 0 ∧
      saved.cornerPoint face 1 = (rim next).val.sample observationStage ∧
      saved.cornerPoint face 2 = (rim position).val.sample observationStage := by
  intro position next
  let read (index : Fin word.length) := (saved.2.1.val (Fin.cast disk.word_length.symm index)).val
  let values := vectorOfFn read
  have center : charts.site.val.center = 0 := (congrArg ObservationNeighborhood.center charts.site.property).trans rfl
  have decode (slot : Fin 3) : saved.cornerPoint face slot =
      disk.cornerValuesAtCount disk.1.length disk.word_length read face slot :=
    (saved.cornerPoint_decode face slot).trans
      ((congrArg (fun point => disk.cornerAtCount disk.1.length disk.word_length point read face slot) center).trans
        (disk.cornerValuesAtCount_get disk.1.length disk.word_length read face slot).symm)
  have table : disk.cornerValuesAtCount disk.1.length disk.word_length read face = disk.cornerValues values face :=
    (disk.cornerValuesAtCount_congr disk.1.length disk.word_length
      (fun index => (vectorOfFn_apply read index).symm) face).trans
      (disk.cornerValuesAtCount_eq disk.1.length disk.word_length values face)
  have sample (index : Fin word.length) : values index = (rim index).val.sample observationStage :=
    (vectorOfFn_apply read index).trans
      ((point_sample_eq saved (Fin.cast disk.word_length.symm index)).trans
        (congrArg (fun index => (rim index).val.sample observationStage) (Fin.ext rfl)))
  have endpoints := disk.cornerValues_rim values face
  exact ⟨(decode 0).trans (disk.cornerValuesAtCount_center disk.1.length disk.word_length read face),
    (decode 1).trans ((congrArg (fun table : PrimitiveValues 3 => table 1) table).trans
      (endpoints.1.trans (sample next))),
    (decode 2).trans ((congrArg (fun table : PrimitiveValues 3 => table 2) table).trans
      (endpoints.2.trans (sample position)))⟩

/-- A paid inverse-power orientation certificate applies to the actual cached face and its original rim order. -/
public theorem cornerArea_pos_of_inversePower_payment
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (face : Fin disk.1.length) {margin : Rational} (positive : 0 < margin) :
    let position := Fin.cast disk.word_length face
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    let degree := curve.infinityBasePower
    let first := (rim position).val.sample observationStage
    let last := (rim next).val.sample observationStage
    let base := (first ^ degree)⁻¹
    let target := (last ^ degree)⁻¹
    let tangent := -(degree : Canonical) * (first ^ (degree + 1))⁻¹
    let remainder := target - base - tangent * (last - first)
    first ≠ 0 → margin ≤ crossEnergy base target → normSq base * normSq remainder / 4 < margin ^ 2 →
    0 < coordinateTriangleArea (saved.cornerPoint face 0) (saved.cornerPoint face 1) (saved.cornerPoint face 2) := by
  intro position next degree first last base target tangent remainder nonzero separated paid
  have orientation := crossEnergy_pos_of_inversePower_payment degree first last nonzero positive separated paid
  have read := saved.cornerPoint_rimSamples face
  have area : coordinateTriangleArea 0 last first = crossEnergy last first := by
    unfold coordinateTriangleArea crossEnergy Gaussian.Basic.conj
    simp only [Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Basic.mul_im,
      Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [read.1, read.2.1, read.2.2]
  exact orientation.trans_eq area.symm

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
