module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PathModel
import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary.Payment
public import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.CornerValues
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Quadratic signed loss of the actual oriented infinity fan -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_left)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)
open Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection
  (coordinateLength coordinateLength_nonnegative normSq_le_coordinateLength_sq)
open Purelib.Integration.Energy
open Purelib.Integration.Energy.Polygon (energyPrimitivePoint)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Integration.Energy.AffineTriangle (primitiveTriangleEnergy triangleEnergy)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Topology.Polygon
open Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

namespace DiskRimPreparation

variable {retained : ReciprocalPreparation charts rows start}
  {chart : Fin prepared.components.components.length} {disk : Disk component word}
  {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}

/-- The squared chords between the consecutive observations of the same original disk rim. -/
public def rimQuadrance (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage) : Rational :=
  let read (position : Fin word.length) := (saved.2.1.val (Fin.cast disk.word_length.symm position)).val
  sumFin fun position : Fin word.length =>
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    normSq (read position - read next)

/-- Read the squared original chords from the original saved ordered face observations. -/
public theorem rimQuadrance_eq_saved
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (positive : 0 < word.length) :
    let read (position : Fin word.length) := (saved.2.1.val (Fin.cast disk.word_length.symm position)).val
    saved.rimQuadrance = sumFin fun position =>
      normSq (read position - read (cyclicSuccessor positive position)) := by
  intro read
  unfold rimQuadrance
  rfl

set_option cleanup.letToHave false in
/-- The squared original chords are paid by the maximum movement times the same total rim length.

Each bounded occurrence compares the same sampled start and cyclic successor
used by the installed primitive and its original movement payment.
-/
public theorem rimQuadrance_le_mul_rimLength
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    {maximum : Rational}
    (paid : ∀ position : Fin word.length,
      let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
      coordinateLength ((rim position).val.sample observationStage - (rim next).val.sample observationStage) ≤
        maximum) :
    saved.rimQuadrance ≤ maximum * saved.rimLength := by
  let next (position : Fin word.length) := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
  let read (position : Fin word.length) := (saved.2.1.val (Fin.cast disk.word_length.symm position)).val
  let sample (position : Fin word.length) := (rim position).val.sample observationStage
  let length (position : Fin word.length) := coordinateLength (sample position - sample (next position))
  have reads (position : Fin word.length) : read position = sample position :=
    (saved.point_sample_eq (Fin.cast disk.word_length.symm position)).trans
      (congrArg sample (Fin.ext rfl))
  have small (position : Fin word.length) : normSq (read position - read (next position)) ≤
      maximum * length position := by
    have exactRead := congrArg₂ (fun left right => normSq (left - right))
      (reads position) (reads (next position))
    have nonnegative : 0 ≤ length position := coordinateLength_nonnegative _
    have scale := Arithmetic.mul_le_mul_of_nonneg_right_direct (paid position) nonnegative
    exact exactRead.trans_le ((normSq_le_coordinateLength_sq _).trans
      ((pow_two (length position)).le.trans scale))
  have total := sumFin_mono (fun position => normSq (read position - read (next position)))
    (fun position => maximum * length position) small
  exact total.trans_eq ((sumFin_mul_left maximum length).trans
    (congrArg (maximum * ·) saved.rimLength_eq_samples.symm))

/-- The centered readings preserve the original two directed primitive increments. -/
private theorem translatedEnergy (first second third center : Canonical) :
    primitiveTriangleEnergy (energyPrimitivePoint (first - center))
      (energyPrimitivePoint (second - center)) (energyPrimitivePoint (third - center)) =
    primitiveTriangleEnergy (energyPrimitivePoint first)
      (energyPrimitivePoint second) (energyPrimitivePoint third) := by
  rw [AffineTriangle.primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy,
    AffineTriangle.primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy]
  exact congrArg₂ AffineTriangle.crossEnergy (by ring1) (by ring1)

set_option cleanup.letToHave false in
/-- The same cached disk faces pay only the quadratic loss of their original signed boundary.

All auxiliary dyadic faces retain the installed disk's orientation.
Interior edges cancel on its actual triangulation. The only residual
uses the original consecutive observed parameters and the held model.
-/
public theorem signedEnergy_lower_of_rim_quadrance
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (ordered : ∀ position : Fin word.length, (word.get position).finish =
      (word.get (cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position)).start)
    (unique : Function.Injective (fun position : Fin word.length => (word.get position).start))
    {span : Rational} (spanNonnegative : 0 ≤ span)
    (diameter : (retained.seed chart).domain.diagonalSq ≤ span ^ 2)
    (oriented : ∀ face : Fin disk.1.length,
      0 ≤ coordinateTriangleArea (saved.cornerPoint face 0) (saved.cornerPoint face 1) (saved.cornerPoint face 2)) :
    let polynomial := saved.2.2.1.1.val.primitive.value
    let box := (retained.seed chart).domain
    show Prop from -(2 * denseLipschitzBound polynomial box * saved.rimQuadrance) ≤ saved.signedEnergy := by
  intro polynomial box
  let primitive := saved.2.2.1.1.val.primitive
  let radiusCenter := charts.site.val.center
  let read (position : Fin word.length) := (saved.2.1.val (Fin.cast disk.word_length.symm position)).val
  let coordinate := disk.vertexReading radiusCenter read
  let mesh := disk.2.val.triangulation
  let includeVertex := Fin.castAdd (n := original) count
  let includeEdge := VertexSewing.OrientedEdge.map includeVertex
  let edge (position : Fin word.length) := includeEdge (word.get position)
  have edgeWord : word.map includeEdge = List.ofFn edge :=
    (congrArg (List.map includeEdge) (List.OfFn.Basic.ofFn_getElem word).symm).trans List.OfFn.Basic.map_ofFn
  have boundary : mesh.boundary = (List.ofFn edge).reverse.map OrientedEdge.reverse :=
    disk.2.property.1.trans (congrArg (fun edges => edges.reverse.map OrientedEdge.reverse) edgeWord)
  have coordRead (face : Fin disk.1.length) (slot : Fin 3) :
      coordinate (corner (mesh.faces face) slot) = saved.cornerPoint face slot :=
    (disk.vertexReading_cornerAtCount ordered unique disk.1.length disk.word_length radiusCenter read face slot).trans
      (saved.cornerPoint_decode face slot).symm
  have startRead (position : Fin word.length) : coordinate (edge position).start = read position :=
    disk.vertexReading_start unique radiusCenter read position
  have finishRead (position : Fin word.length) :
      coordinate (edge position).finish =
        read (cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position) :=
    (congrArg (fun label => coordinate (includeVertex label)) (ordered position)).trans (startRead _)
  have pointInside (position : Fin word.length) : box.Contains (read position) :=
    (saved.2.1.val (Fin.cast disk.word_length.symm position)).property
  have boundaryInside (position : Fin word.length) :
      box.Contains (coordinate (edge position).start) ∧ box.Contains (coordinate (edge position).finish) :=
    ⟨(startRead position).symm ▸ pointInside position, (finishRead position).symm ▸ pointInside _⟩
  have triangle (face : Fin disk.1.length) :
      let native := mesh.faces face
      AffineTriangle.OrientedTriangleSpan box (coordinate native.first) (coordinate native.second)
        (coordinate native.third) span := by
    intro native
    have first : box.Contains (coordinate native.first) := (coordRead face 0).symm ▸ saved.cornerPoint_inside face 0
    have second : box.Contains (coordinate native.second) := (coordRead face 1).symm ▸ saved.cornerPoint_inside face 1
    have third : box.Contains (coordinate native.third) := (coordRead face 2).symm ▸ saved.cornerPoint_inside face 2
    refine ⟨⟨first, (box.normSq_sub_le_diagonalSq second first).trans diameter⟩,
      ⟨second, (box.normSq_sub_le_diagonalSq third second).trans diameter⟩,
      ⟨third, (box.normSq_sub_le_diagonalSq first third).trans diameter⟩, ?_⟩
    change 0 ≤ coordinateTriangleArea (coordinate (corner (mesh.faces face) 0))
      (coordinate (corner (mesh.faces face) 1)) (coordinate (corner (mesh.faces face) 2))
    rw [coordRead face 0, coordRead face 1, coordRead face 2]
    exact oriented face
  have squareRead : sumFin (fun position => normSq (coordinate (edge position).start -
      coordinate (edge position).finish)) = saved.rimQuadrance :=
    sumFin_congr fun position => congrArg₂ (fun left right => normSq (left - right))
      (startRead position) (finishRead position)
  let evalRead := fun vertex => energyPrimitivePoint (polynomial.eval (coordinate vertex))
  have cornerValue (face : Fin disk.1.length) (slot : Fin 3) :
      saved.2.2.2.val face slot = polynomial.eval (coordinate (corner (mesh.faces face) slot)) -
        polynomial.eval radiusCenter :=
    (saved.cornerPoint_value face slot).trans
      (congrArg (fun point => polynomial.eval point - polynomial.eval radiusCenter) (coordRead face slot).symm)
  have exactEnergy (face : Fin disk.1.length) :
      triangleEnergy evalRead (mesh.faces face) =
        primitiveTriangleEnergy (energyPrimitivePoint (saved.2.2.2.val face 0))
          (energyPrimitivePoint (saved.2.2.2.val face 1)) (energyPrimitivePoint (saved.2.2.2.val face 2)) := by
    rw [cornerValue face 0, cornerValue face 1, cornerValue face 2]
    exact (translatedEnergy _ _ _ _).symm
  have lower := AffineTriangle.triangleEnergy_sum_lower_of_boundary_quadrance primitive mesh coordinate edge boundary
    spanNonnegative triangle boundaryInside
  exact (congrArg (fun charge => -(2 * denseLipschitzBound polynomial box * charge)) squareRead).symm.trans_le
    (lower.trans_eq (sumFin_congr exactEnergy))

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
