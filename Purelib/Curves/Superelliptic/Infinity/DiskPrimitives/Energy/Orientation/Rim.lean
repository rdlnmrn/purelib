module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Orientation
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PathModel
public import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Tactic.Ring

/-! # Lift actual rim orientation to every saved disk face -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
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

/-- The orientation of the original sampled rim cycles gives the sign of every saved fan face.

The same saved disk supplies the position and true cyclic successor of
each face. The zero chart center and the two cached rim samples give
its measured coordinate triangle area.
-/
public theorem cornerArea_nonnegative_of_rim_orientation
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (oriented : ∀ position : Fin word.length,
      let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
      0 ≤ crossEnergy ((rim next).val.sample observationStage) ((rim position).val.sample observationStage)) :
    ∀ face : Fin disk.1.length,
      0 ≤ coordinateTriangleArea (saved.cornerPoint face 0) (saved.cornerPoint face 1) (saved.cornerPoint face 2) := by
  intro face
  let position := Fin.cast disk.word_length face
  let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
  let first := (rim position).val.sample observationStage
  let following := (rim next).val.sample observationStage
  have read := saved.cornerPoint_rimSamples face
  have area : coordinateTriangleArea 0 following first = crossEnergy following first := by
    unfold coordinateTriangleArea crossEnergy Gaussian.Basic.conj
    simp only [Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Basic.mul_im,
      Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [read.1, read.2.1, read.2.2]
  exact (oriented position).trans_eq area.symm

/-- Signs of the original held endpoint programs orient every face of the same saved disk.

The first readback names the installed program of each original rim
position. The supplied sign pairs that program with the actual cyclic
successor at the same cached observation stage.
-/
public theorem cornerArea_nonnegative_of_installed_program_orientation
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (program : Fin word.length → GeometricApproximation)
    (read : ∀ position, program position = (rim position).val)
    (oriented : ∀ position : Fin word.length,
      let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
      0 < crossEnergy ((program next).sample observationStage) ((program position).sample observationStage)) :
    ∀ face : Fin disk.1.length,
      0 ≤ coordinateTriangleArea (saved.cornerPoint face 0) (saved.cornerPoint face 1) (saved.cornerPoint face 2) := by
  apply saved.cornerArea_nonnegative_of_rim_orientation
  intro position next
  let sample (value : GeometricApproximation) := value.sample observationStage
  have same := congrArg₂ crossEnergy (congrArg sample (read next)) (congrArg sample (read position))
  exact (oriented position).le.trans_eq same

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
