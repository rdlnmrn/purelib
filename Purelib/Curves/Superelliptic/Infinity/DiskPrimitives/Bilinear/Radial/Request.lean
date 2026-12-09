module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Bilinear.Radial.Sum
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Integration.Path.Dyadic.RadialTriangles
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Select and build one paid radial refinement of the original paired disk wedge -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_mul)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint triangleWedgeSum)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Integration.Path.Dyadic
open Purelib.Geometry.Rational

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
  {disk : Disk component word} {chart : Fin prepared.components.components.length}

namespace DiskRimPreparation

variable
    {firstCoefficients lastCoefficients : GaussianVector curve.differentialDimension}
    {firstRows : curve.RowPolynomials firstCoefficients} {lastRows : curve.RowPolynomials lastCoefficients}
    {firstStart lastStart : Nat}
    {firstRetained : ReciprocalPreparation charts firstRows firstStart}
    {lastRetained : ReciprocalPreparation charts lastRows lastStart}
    {firstRim : Fin word.length → ChartParameter firstRetained chart}
    {lastRim : Fin word.length → ChartParameter lastRetained chart}
    {observationStage firstModelStage lastModelStage : Nat}

/-- One common quarter-radius request for both diameter and paired area on the actual saved disk.

Both scales are read from the two original retained mixed primitives and
the original number of rim sectors, before a new mesh is constructed.
-/
public abbrev RefinedPairedAreaSelection
    (left : firstRetained.DiskRimPreparation chart disk firstRim observationStage firstModelStage)
    (right : lastRetained.DiskRimPreparation chart disk lastRim observationStage lastModelStage)
    (floor : Nat) (target : Rational) : Type :=
  let leftBox := (firstRetained.seed chart).domain
  let rightBox := (lastRetained.seed chart).domain
  let firstMixed := left.2.2.1.1.val
  let lastMixed := right.2.2.1.1.val
  let coefficient := max (denseEvalNormBound firstMixed.polynomial leftBox)
    (denseEvalNormBound lastMixed.polynomial rightBox)
  let remainder := max firstMixed.primitive.remainderBound lastMixed.primitive.remainderBound
  let factor := 16 * (2 * coefficient * remainder + remainder ^ 2)
  let span := (2 * leftBox.diagonalSq) * RadialTriangles.unitBox.diagonalSq
  let baseScale := factor * (2 * span) ^ 2 * span
  let areaScale := (word.length : Rational) ^ 2 * baseScale
  Selection (max span areaScale) floor (min 1 target)

set_option cleanup.letToHave false in
/-- Choose a common finite depth using the actual two primitive scales and original sector count. -/
public def prepareRefinedPairedAreaDepth
    (left : firstRetained.DiskRimPreparation chart disk firstRim observationStage firstModelStage)
    (right : lastRetained.DiskRimPreparation chart disk lastRim observationStage lastModelStage)
    (floor : Nat) (target : Rational) (targetPositive : 0 < target) :
    RefinedPairedAreaSelection left right floor target :=
  let spanNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
      (firstRetained.seed chart).domain.diagonalSq_nonneg) RadialTriangles.unitBox.diagonalSq_nonneg
  Selection.build _ (spanNonnegative.trans (Basic.le_max_left _ _)) floor _
    (Basic.lt_min (by decide : (0 : Rational) < 1) targetPositive)

set_option cleanup.letToHave false in
/-- The actual radial mesh built at the selected depth pays the original paired area request.

This uses both retained reciprocal primitives on the same original rim.
The common search supplies the unit cap and area budget from that exact
data. Neither the rim observations nor either primitive stage is reselected.
-/
public theorem refinedPairedArea_lt_at_selection
    (left : firstRetained.DiskRimPreparation chart disk firstRim observationStage firstModelStage)
    (right : lastRetained.DiskRimPreparation chart disk lastRim observationStage lastModelStage)
    (samePrograms : ∀ position, (lastRim position).val = (firstRim position).val)
    (positive : 0 < word.length) {floor : Nat} {target : Rational}
    (paid : RefinedPairedAreaSelection left right floor target) :
    let parameters := RadialTriangles.Parameters.build paid.stage
    let firstMixed := left.2.2.1.1.val
    let lastMixed := right.2.2.1.1.val
    let vertex (position : Fin word.length) := (left.2.1.val (Fin.cast disk.word_length.symm position)).val
    let apex := charts.site.val.center
    let mesh := parameters.mesh.mesh
    let points (position : Fin word.length) (index : Fin mesh.vertices.length) : PrimitivePoint :=
      let clock := mesh.coordinate index
      let point := Affine.Triangle.point apex (vertex (cyclicSuccessor positive position))
        (vertex position) clock.re clock.im
      ⟨firstMixed.primitive.value.eval point - firstMixed.primitive.value.eval apex,
        lastMixed.primitive.value.eval point - lastMixed.primitive.value.eval apex⟩
    normSq (sumFin (fun position => triangleWedgeSum (points position) mesh.triangulation.faces)) < target := by
  let leftBox := (firstRetained.seed chart).domain
  let rightBox := (lastRetained.seed chart).domain
  let firstMixed := left.2.2.1.1.val
  let lastMixed := right.2.2.1.1.val
  let coefficient := max (denseEvalNormBound firstMixed.polynomial leftBox)
    (denseEvalNormBound lastMixed.polynomial rightBox)
  let remainder := max firstMixed.primitive.remainderBound lastMixed.primitive.remainderBound
  let factor := 16 * (2 * coefficient * remainder + remainder ^ 2)
  let span := (2 * leftBox.diagonalSq) * RadialTriangles.unitBox.diagonalSq
  let baseScale := factor * (2 * span) ^ 2 * span
  let areaScale := (word.length : Rational) ^ 2 * baseScale
  let jointScale := max span areaScale
  let limit := min 1 target
  let depth := paid.stage
  let parameters := RadialTriangles.Parameters.build depth
  have attained : quarterRadius jointScale depth < limit := paid.allowance_eq ▸ paid.accurate
  have below {scale : Rational} (le : scale ≤ jointScale) : quarterRadius scale depth < limit :=
    (Field.divide_mono le (Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 4) depth)).trans_lt attained
  have unitPaid : quarterRadius span depth ≤ 1 :=
    ((below (Basic.le_max_left span areaScale)).trans_le (Basic.min_le_left _ _)).le
  have quarter : (2 * leftBox.diagonalSq) * parameters.mesh.partition.leafDiagonalSq = quarterRadius span depth := by
    rw [parameters.mesh.partition.leafDiagonalSq_eq, parameters.parent_eq]
    exact (Rat.Fraction.Field.mul_comm _ _).trans
      ((quarterRadius_mul _ _ depth).trans
        (congrArg (fun factor => quarterRadius factor depth) (Rat.Fraction.Field.mul_comm _ _)))
  have areaRead : (word.length : Rational) ^ 2 * quarterRadius baseScale depth = quarterRadius areaScale depth :=
    (Rat.Fraction.Field.mul_comm _ _).trans
      ((quarterRadius_mul _ _ depth).trans
        (congrArg (fun factor => quarterRadius factor depth) (Rat.Fraction.Field.mul_comm _ _)))
  have areaPaid := (below (Basic.le_max_right span areaScale)).trans_le (Basic.min_le_right _ _)
  have estimate := left.refinedPairedArea_le right samePrograms parameters positive (quarter.trans_le unitPaid)
  exact estimate.trans_lt (areaRead.trans_lt areaPaid)

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
