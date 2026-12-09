module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Quadrance.Reserve
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Ceiling.Uniform
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # A common quadratic energy reserve on the original installed disk rows -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Rational.Budget
open Purelib.Data
open Fin.Cyclic.Successor (cyclicSuccessor)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Cast.Order (natCast_le_direct)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}

/-- The native total rim-length allowance is nonnegative. -/
private theorem rimLengthCeiling_nonnegative (sheets : Nat) : 0 ≤ (sheets : Rational) * 1024 + 1 :=
  (Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.mul_nonneg_direct (natCast_le_direct (Nat.zero_le sheets)) (by decide +kernel)) (by decide)).le

/-- Select the common chord request before reading a normalized direction's primitive.

The fixed original infinity Models and native rim-length allowance
determine one strict positive request at a supplied energy reserve.
-/
public def prepareUniformDiskEnergyChordMaximum (retained : ReciprocalPreparation charts rows start)
    (modelStage : Nat) (reserve : Rational) (positive : 0 < reserve) :
    {maximum : Rational // 0 < maximum ∧
      2 * retained.uniformStagePrimitiveCeiling modelStage * maximum * ((sheets : Rational) * 1024 + 1) < reserve} := by
  let length := (sheets : Rational) * 1024 + 1
  let weight := 2 * retained.uniformStagePrimitiveCeiling modelStage * length
  let maximum := Weighted.allowance reserve weight
  have nonnegative : 0 ≤ weight := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) (retained.uniformStagePrimitiveCeiling_nonnegative modelStage))
    (rimLengthCeiling_nonnegative sheets)
  refine ⟨maximum, Weighted.allowance_positive positive nonnegative, ?_⟩
  exact (show 2 * retained.uniformStagePrimitiveCeiling modelStage * maximum * length = weight * maximum from by
    dsimp only [weight]
    ring1).trans_lt (Weighted.mul_allowance_lt positive nonnegative)

set_option cleanup.letToHave false in
/-- The same chosen chord request pays the literal original disk bank for every normalized direction.

The weighted ceiling changes no observed rim coordinate or prepared disk
row. The original cyclic observations pay the chord request, and the
retained rim-length bound covers the original sum.
-/
public theorem uniformQuadranceEnergyLoss_sum_lt
    {original count : Nat} {word : Fin count → List (OrientedEdge original)}
    {disk : (row : Fin count) → Disk row (word row)}
    {chart : Fin count → Fin prepared.components.components.length}
    {retained : ReciprocalPreparation charts rows start}
    {rim : (row : Fin count) → Fin (word row).length → ChartParameter retained (chart row)}
    {observationStage modelStage : Nat}
    (saved : DependentVector (fun row => retained.DiskRimPreparation (chart row)
      (disk row) (rim row) observationStage modelStage))
    (bounded : ∀ index, Gaussian.Norm.Basic.normSq (coefficients index) ≤ 2)
    (reserve : Rational) (positive : 0 < reserve)
    (length : sumFin (fun row => (saved.get row).rimLength) ≤ (sheets : Rational) * 1024 + 1) :
    let request := retained.prepareUniformDiskEnergyChordMaximum modelStage reserve positive
    (∀ (row : Fin count) (position : Fin (word row).length),
      let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
      coordinateLength ((rim row position).val.sample observationStage - (rim row next).val.sample observationStage) ≤
        request.val) →
      sumFin (fun row => (saved.get row).quadranceEnergyLoss) < reserve := by
  intro request each
  have stage := retained.stagePrimitiveCeiling_le_uniform bounded modelStage
  have slope := Arithmetic.mul_le_mul_of_nonneg_left_direct stage (by decide : (0 : Rational) ≤ 2)
  have chord := Arithmetic.mul_le_mul_of_nonneg_right_direct slope request.property.1.le
  have uniform := Arithmetic.mul_le_mul_of_nonneg_right_direct chord (rimLengthCeiling_nonnegative sheets)
  exact (quadranceEnergyLoss_sum_le saved request.property.1.le each length).trans_lt
    (uniform.trans_lt request.property.2)

set_option cleanup.letToHave false in
/-- The prepared component family selects the same positive chord request for every coefficient vector.

The original chart input, model stage and supplied reserve stay fixed.
Only the retained row coefficients may vary.
-/
public theorem prepareReciprocals_uniformDiskEnergyChordMaximum_eq
    {otherCoefficients : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials coefficients) (lastRows : curve.RowPolynomials otherCoefficients)
    (charts : ComponentCoordinates prepared) (start modelStage : Nat)
    (reserve : Rational) (positive : 0 < reserve) :
    let first := prepareReciprocals charts firstRows start
    let last := prepareReciprocals charts lastRows start
    (first.prepareUniformDiskEnergyChordMaximum modelStage reserve positive).val =
      (last.prepareUniformDiskEnergyChordMaximum modelStage reserve positive).val := by
  intro first last
  let length := (sheets : Rational) * 1024 + 1
  change Weighted.allowance reserve (2 * first.uniformStagePrimitiveCeiling modelStage * length) =
    Weighted.allowance reserve (2 * last.uniformStagePrimitiveCeiling modelStage * length)
  exact congrArg (fun ceiling => Weighted.allowance reserve (2 * ceiling * length))
    (prepareReciprocals_uniformStagePrimitiveCeiling_eq firstRows lastRows charts start modelStage)

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
