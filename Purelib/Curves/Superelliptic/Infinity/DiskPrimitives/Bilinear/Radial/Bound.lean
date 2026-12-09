module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
import Purelib.Integration.Path.Dyadic.RadialTriangles.Diameter
public import Purelib.Integration.Path.Dyadic.RadialTriangles
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.PairedTriangle
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Integration.Energy.AffineTriangle.Boundary

/-! # A cubically small paired wedge on each actual radial child -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Rat.Fraction.Order
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound normSq_eval_le_denseEvalNormBound)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation (boxTriangles)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint triangleWedgeArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Integration.Path.Dyadic
open Purelib.Geometry.Rational

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
  {disk : Disk component word} {chart : Fin prepared.components.components.length}

namespace DiskRimPreparation

set_option cleanup.letToHave false in
/-- Both paid disk primitives have a cubic paired-wedge bound on each original radial refinement leaf.

The sector keeps its original successor and current rim points and the
installed center. Both original boxes contain the same refined face.
Their own polynomial and Taylor bounds determine the coefficient,
and the left physical box and retained parameter leaf bound both spans.
-/
public theorem refinedPairedFace_le
    {firstCoefficients lastCoefficients : GaussianVector curve.differentialDimension}
    {firstRows : curve.RowPolynomials firstCoefficients} {lastRows : curve.RowPolynomials lastCoefficients}
    {firstStart lastStart : Nat}
    {firstRetained : ReciprocalPreparation charts firstRows firstStart}
    {lastRetained : ReciprocalPreparation charts lastRows lastStart}
    {firstRim : Fin word.length → ChartParameter firstRetained chart}
    {lastRim : Fin word.length → ChartParameter lastRetained chart}
    {observationStage firstModelStage lastModelStage : Nat}
    (left : firstRetained.DiskRimPreparation chart disk firstRim observationStage firstModelStage)
    (right : lastRetained.DiskRimPreparation chart disk lastRim observationStage lastModelStage)
    (samePrograms : ∀ position, (lastRim position).val = (firstRim position).val)
    {depth : Nat} (parameters : RadialTriangles.Parameters depth) (positive : 0 < word.length)
    (position : Fin word.length) (face : Fin (boxTriangles parameters.mesh.partition.leaves).length) :
    let leftBox := (firstRetained.seed chart).domain
    let rightBox := (lastRetained.seed chart).domain
    let diameter := (2 * leftBox.diagonalSq) * parameters.mesh.partition.leafDiagonalSq
    diameter ≤ 1 →
    let firstMixed := left.2.2.1.1.val
    let lastMixed := right.2.2.1.1.val
    let coefficient := max (denseEvalNormBound firstMixed.polynomial leftBox)
      (denseEvalNormBound lastMixed.polynomial rightBox)
    let remainder := max firstMixed.primitive.remainderBound lastMixed.primitive.remainderBound
    let vertex (position : Fin word.length) := (left.2.1.val (Fin.cast disk.word_length.symm position)).val
    let apex := charts.site.val.center
    let mesh := parameters.mesh.mesh
    let triangle := mesh.triangulation.faces face
    let mapped (index : Fin mesh.vertices.length) :=
      let clock := mesh.coordinate index
      Affine.Triangle.point apex (vertex (cyclicSuccessor positive position)) (vertex position) clock.re clock.im
    let pair (point : Canonical) : PrimitivePoint :=
      ⟨firstMixed.primitive.value.eval point - firstMixed.primitive.value.eval apex,
        lastMixed.primitive.value.eval point - lastMixed.primitive.value.eval apex⟩
    normSq (triangleWedgeArea (pair (mapped triangle.first)) (pair (mapped triangle.second))
      (pair (mapped triangle.third))) ≤ 16 * ((2 * coefficient * remainder + remainder ^ 2) * diameter ^ 3) := by
  intro leftBox rightBox diameter unit firstMixed lastMixed coefficient remainder vertex apex mesh triangle mapped pair
  let current := Fin.cast disk.word_length.symm position
  let next := Fin.cast disk.word_length.symm (cyclicSuccessor positive position)
  have shared (index : Fin disk.1.length) : (right.2.1.val index).val = (left.2.1.val index).val :=
    (point_sample_eq right index).trans
      ((congrArg (fun program => program.sample observationStage)
        (samePrograms (Fin.cast disk.word_length index))).trans (point_sample_eq left index).symm)
  have rightInside (index : Fin disk.1.length) : rightBox.Contains (left.2.1.val index).val :=
    Eq.mp (congrArg rightBox.Contains (shared index)) (right.2.1.val index).property
  let first := (left.2.1.val next).val
  let last := (left.2.1.val current).val
  have leftGeometry := parameters.fanFaceGeometry leftBox apex first last
    (firstRetained.seed chart).center_inside (left.2.1.val next).property (left.2.1.val current).property face
  have rightGeometry := parameters.fanFaceGeometry rightBox apex first last
    (lastRetained.seed chart).center_inside (rightInside next) (rightInside current) face
  have coefficientBound := Basic.max_le
    ((normSq_eval_le_denseEvalNormBound firstMixed.polynomial leftGeometry.1).trans
      (Basic.le_max_left _ _))
    ((normSq_eval_le_denseEvalNormBound lastMixed.polynomial rightGeometry.1).trans
      (Basic.le_max_right _ _))
  have allowance := firstMixed.primitive.pairedTriangleAllowance_le lastMixed.primitive
    (mapped triangle.first) (mapped triangle.second) (mapped triangle.third)
    (coefficient := coefficient) (remainder := remainder)
    (by simpa only [← normSq_eq_canonical] using coefficientBound) le_rfl
    (by simpa only [← normSq_eq_canonical] using leftGeometry.2.2.2.1)
    (by simpa only [← normSq_eq_canonical] using leftGeometry.2.2.2.2) unit
  let plain (point : Canonical) : PrimitivePoint :=
    ⟨firstMixed.primitive.value.eval point, lastMixed.primitive.value.eval point⟩
  have translated := Purelib.Integration.Energy.AffineTriangle.translated_wedge (plain apex)
    (plain (mapped triangle.first)) (plain (mapped triangle.second)) (plain (mapped triangle.third))
  change triangleWedgeArea (pair (mapped triangle.first)) (pair (mapped triangle.second))
    (pair (mapped triangle.third)) = _ at translated
  rw [translated, normSq_eq_canonical]
  exact (firstMixed.primitive.pairedTriangleArea_le lastMixed.primitive
    leftGeometry.1 leftGeometry.2.1 leftGeometry.2.2.1
    rightGeometry.1 rightGeometry.2.1 rightGeometry.2.2.1).trans allowance

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
