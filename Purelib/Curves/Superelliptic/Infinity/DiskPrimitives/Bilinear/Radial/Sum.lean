module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Bilinear.Radial.Bound
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Integration.Path.Dyadic.RadialTriangles
import Purelib.Data.Gaussian.Norm.Sum.Indexed
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Algebra.NatCast
import Purelib.Tactic.Ring

/-! # Quarter-decaying total wedge on the installed disk's radial refinement -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Gaussian.Norm.Basic (normSq)
open Gaussian.Norm.Sum.Indexed (normSq_sumFin_le)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_mul)
open Rat.Fraction.Order
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation (boxTriangles)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint triangleWedgeArea triangleWedgeSum)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Integration.Path.Dyadic
open Purelib.Geometry.Rational

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
  {disk : Disk component word} {chart : Fin prepared.components.components.length}

namespace DiskRimPreparation

/-- Multiplication on the other side preserves the same quarter decay. -/
private theorem mul_quarter (first last : Rat.Fraction.Rational) (depth : Nat) :
    first * quarterRadius last depth = quarterRadius (first * last) depth :=
  (Rat.Fraction.Field.mul_comm _ _).trans
    ((quarterRadius_mul last first depth).trans
      (congrArg (fun scale => quarterRadius scale depth) (Rat.Fraction.Field.mul_comm _ _)))

/-- The exact face count times a quarter-scaled span has the original two-triangle scale. -/
private theorem count_mul_span (depth : Nat) (scale : Rat.Fraction.Rational) :
    ((2 * 4 ^ depth : Nat) : Rat.Fraction.Rational) * quarterRadius scale depth = 2 * scale := by
  rw [Purelib.Algebra.NatCast.mul, Purelib.Algebra.NatCast.pow, quarterRadius]
  have positive : 0 < (4 : Rat.Fraction.Rational) ^ depth := Arithmetic.pow_pos_direct (by decide) _
  calc
    _ = 2 * ((scale / (4 : Rat.Fraction.Rational) ^ depth) * (4 : Rat.Fraction.Rational) ^ depth) := by ring1
    _ = _ := congrArg (fun value : Rat.Fraction.Rational => 2 * value)
      (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne')

set_option cleanup.letToHave false in
/-- The full paired wedge of the actual refined disk fan decays at quarter rate.

The two mixed models, observations and original ordered rim sectors
stay fixed. The exact parameter face count cancels two powers of the
refined diameter, leaving one quarter factor for the entire disk.
-/
public theorem refinedPairedArea_le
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
    {depth : Nat} (parameters : RadialTriangles.Parameters depth) (positive : 0 < word.length) :
    let leftBox := (firstRetained.seed chart).domain
    let rightBox := (lastRetained.seed chart).domain
    let diameter := (2 * leftBox.diagonalSq) * parameters.mesh.partition.leafDiagonalSq
    diameter ≤ 1 →
    let firstMixed := left.2.2.1.1.val
    let lastMixed := right.2.2.1.1.val
    let coefficient := max (denseEvalNormBound firstMixed.polynomial leftBox)
      (denseEvalNormBound lastMixed.polynomial rightBox)
    let remainder := max firstMixed.primitive.remainderBound lastMixed.primitive.remainderBound
    let factor := 16 * (2 * coefficient * remainder + remainder ^ 2)
    let span := (2 * leftBox.diagonalSq) * RadialTriangles.unitBox.diagonalSq
    let vertex (position : Fin word.length) := (left.2.1.val (Fin.cast disk.word_length.symm position)).val
    let apex := charts.site.val.center
    let mesh := parameters.mesh.mesh
    let points (position : Fin word.length) (index : Fin mesh.vertices.length) : PrimitivePoint :=
      let clock := mesh.coordinate index
      let point := Affine.Triangle.point apex (vertex (cyclicSuccessor positive position))
        (vertex position) clock.re clock.im
      ⟨firstMixed.primitive.value.eval point - firstMixed.primitive.value.eval apex,
        lastMixed.primitive.value.eval point - lastMixed.primitive.value.eval apex⟩
    normSq (sumFin (fun position => triangleWedgeSum (points position) mesh.triangulation.faces)) ≤
      (word.length : Rat.Fraction.Rational) ^ 2 * quarterRadius (factor * (2 * span) ^ 2 * span) depth := by
  intro leftBox rightBox diameter unit firstMixed lastMixed coefficient remainder factor span vertex apex mesh points
  let faces := (boxTriangles parameters.mesh.partition.leaves).length
  let whole (position : Fin word.length) := triangleWedgeSum (points position) mesh.triangulation.faces
  let count : Rat.Fraction.Rational := faces
  have quarter : diameter = quarterRadius span depth := by
    change (2 * leftBox.diagonalSq) * parameters.mesh.partition.leafDiagonalSq = _
    rw [parameters.mesh.partition.leafDiagonalSq_eq, parameters.parent_eq]
    exact mul_quarter _ _ depth
  have countRead : count * diameter = 2 * span := by
    change (faces : Rat.Fraction.Rational) * diameter = _
    rw [show faces = 2 * 4 ^ depth from parameters.mesh.faceCount_eq, quarter]
    exact count_mul_span depth span
  have localPayment (position : Fin word.length) :
      normSq (whole position) ≤ quarterRadius (factor * (2 * span) ^ 2 * span) depth := by
    have each (face : Fin faces) :
        let triangle := mesh.triangulation.faces face
        normSq (triangleWedgeArea (points position triangle.first)
          (points position triangle.second) (points position triangle.third)) ≤ factor * diameter ^ 3 := by
      have estimate := left.refinedPairedFace_le right samePrograms parameters positive position face unit
      exact estimate.trans_eq (by unfold factor; ring1)
    have bound : normSq (whole position) ≤ count ^ 2 * (factor * diameter ^ 3) :=
      normSq_sumFin_le _ _ each
    calc
      _ ≤ count ^ 2 * (factor * diameter ^ 3) := bound
      _ = factor * (count * diameter) ^ 2 * diameter := by ring1
      _ = factor * (2 * span) ^ 2 * diameter := by rw [countRead]
      _ = _ := by
        rw [quarter]
        exact mul_quarter _ _ depth
  exact normSq_sumFin_le whole _ localPayment

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
