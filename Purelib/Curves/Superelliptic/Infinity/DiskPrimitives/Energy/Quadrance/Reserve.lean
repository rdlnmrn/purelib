module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Quadrance
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Ceiling
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Fixed-radius energy reserves for the retained complete infinity bank -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Cast.Order (natCast_le_direct)
open Rat.Fraction.Field (div_mul_cancel_of_ne mul_comm)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_mul_left)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared} {retained : ReciprocalPreparation charts rows start}

/-- The original disk row's local quadratic charge reads its own held polynomial and native rim. -/
@[expose] public def DiskRimPreparation.quadranceEnergyLoss {original count : Nat} {component : Fin count}
    {word : List (OrientedEdge original)} {chart : Fin prepared.components.components.length}
    {disk : Disk component word} {rim : Fin word.length → ChartParameter retained chart}
    {observationStage modelStage : Nat}
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage) : Rational :=
  2 * saved.primitiveLipschitzBound * saved.rimQuadrance

set_option cleanup.letToHave false in
/-- An oriented installed fan pays its actual quadratic row loss on the same held corners.

The original Model box supplies a uniform scalar span. The original
signed rim and its unique start labels find all three held coordinates,
without requiring an independent geometric span request.
-/
public theorem DiskRimPreparation.signedEnergy_lower_of_quadranceEnergyLoss {original count : Nat}
    {component : Fin count} {word : List (OrientedEdge original)}
    {chart : Fin prepared.components.components.length} {disk : Disk component word}
    {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (ordered : ∀ position : Fin word.length, (word.get position).finish =
      (word.get (cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position)).start)
    (unique : Function.Injective (fun position : Fin word.length => (word.get position).start))
    (oriented : ∀ face : Fin disk.1.length,
      0 ≤ coordinateTriangleArea (saved.cornerPoint face 0) (saved.cornerPoint face 1) (saved.cornerPoint face 2)) :
    -saved.quadranceEnergyLoss ≤ saved.signedEnergy := by
  let box := (retained.seed chart).domain
  let diagonal := box.diagonalSq
  let span := diagonal + 1
  have nonnegative : 0 ≤ diagonal := box.diagonalSq_nonneg
  have positive : 0 ≤ span := add_nonneg nonnegative (by decide)
  have extra : 0 ≤ diagonal ^ 2 + diagonal + 1 :=
    add_nonneg (add_nonneg (Arithmetic.sq_nonneg_direct diagonal) nonnegative) (by decide)
  have enough : diagonal ≤ span ^ 2 := by
    have compared := Arithmetic.add_le_add_direct (Basic.le_refl diagonal) extra
    exact ((_root_.add_zero diagonal).symm.trans_le compared).trans_eq (by dsimp only [span]; ring1)
  exact saved.signedEnergy_lower_of_rim_quadrance ordered unique positive enough oriented

set_option cleanup.letToHave false in
/-- The actual disk family pays its total quadratic charge from the same original observed rim lengths.

The row bounds use only the original paired consecutive observations of
each installed disk. The common polynomial ceiling does not replace any
row model or recompute its cached face or point tables.
-/
public theorem quadranceEnergyLoss_sum_le
    {original count : Nat} {word : Fin count → List (OrientedEdge original)}
    {disk : (row : Fin count) → Disk row (word row)}
    {chart : Fin count → Fin prepared.components.components.length}
    {rim : (row : Fin count) → Fin (word row).length → ChartParameter retained (chart row)}
    {observationStage modelStage : Nat}
    (saved : DependentVector (fun row => retained.DiskRimPreparation (chart row)
      (disk row) (rim row) observationStage modelStage))
    {maximum : Rational} (positive : 0 ≤ maximum)
    (each : ∀ (row : Fin count) (position : Fin (word row).length),
      let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
      coordinateLength ((rim row position).val.sample observationStage - (rim row next).val.sample observationStage) ≤
        maximum)
    (length : sumFin (fun row => (saved.get row).rimLength) ≤ (sheets : Rational) * 1024 + 1) :
    sumFin (fun row => (saved.get row).quadranceEnergyLoss) ≤
      2 * retained.stagePrimitiveCeiling modelStage * maximum * ((sheets : Rational) * 1024 + 1) := by
  let ceiling := retained.stagePrimitiveCeiling modelStage
  let nativeLength (row : Fin count) := (saved.get row).rimLength
  let factor := 2 * ceiling * maximum
  have two : 0 ≤ (2 : Rational) := by decide
  have scale := Arithmetic.mul_nonneg_direct two (retained.stagePrimitiveCeiling_nonnegative modelStage)
  have factorNonnegative := Arithmetic.mul_nonneg_direct scale positive
  have rowPaid (row : Fin count) : (saved.get row).quadranceEnergyLoss ≤ factor * nativeLength row := by
    let held := saved.get row
    have chord := held.rimQuadrance_le_mul_rimLength (each row)
    have slope := Arithmetic.mul_le_mul_of_nonneg_left_direct held.primitiveLipschitzBound_le_stageCeiling two
    have rowLength := Arithmetic.mul_nonneg_direct positive held.rimLength_nonnegative
    have localScale := Arithmetic.mul_nonneg_direct two held.primitiveLipschitzBound_pos.le
    have localPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct chord localScale
    have sharedPaid := Arithmetic.mul_le_mul_of_nonneg_right_direct slope rowLength
    have paid := localPaid.trans sharedPaid
    have association : (2 * ceiling) * (maximum * nativeLength row) = factor * nativeLength row := by
      dsimp only [factor]
      ring1
    exact paid.trans_eq association
  exact ((sumFin_mono _ _ rowPaid).trans_eq (sumFin_mul_left factor nativeLength)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct length factorNonnegative)

/-- Select a common native chord bound with strict room in the supplied disk energy reserve.

The fixed reciprocal model stage supplies its actual coefficient ceiling.
The retained original rim movement bound fixes the other factor. This
selection does not depend on the eventual number of refined rim positions.
-/
public def prepareDiskEnergyChordMaximum (retained : ReciprocalPreparation charts rows start)
    (modelStage : Nat) (reserve : Rational) (positive : 0 < reserve) :
    {maximum : Rational // 0 < maximum ∧
      2 * retained.stagePrimitiveCeiling modelStage * maximum * ((sheets : Rational) * 1024 + 1) < reserve} := by
  let ceiling := retained.stagePrimitiveCeiling modelStage
  let length := (sheets : Rational) * 1024 + 1
  let scale := 2 * ceiling * length
  let maximum := reserve / (scale + 1)
  have countNonneg : 0 ≤ (sheets : Rational) := natCast_le_direct (Nat.zero_le sheets)
  have lengthPositive : 0 < length := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.mul_nonneg_direct countNonneg (by decide +kernel)) (by decide)
  have scaleNonneg : 0 ≤ scale := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) (retained.stagePrimitiveCeiling_nonnegative modelStage)) lengthPositive.le
  have larger : scale < scale + 1 :=
    (_root_.add_zero scale).symm.trans_lt (Arithmetic.add_lt_add_left_direct (by decide) scale)
  have denominatorPositive := scaleNonneg.trans_lt larger
  have maximumPositive : 0 < maximum := Field.div_pos_direct positive denominatorPositive
  have reads : (scale + 1) * maximum = reserve :=
    (mul_comm _ _).trans (div_mul_cancel_of_ne _ _ denominatorPositive.ne')
  refine ⟨maximum, maximumPositive, ?_⟩
  calc
    _ = scale * maximum := by dsimp only [scale]; ring1
    _ < (scale + 1) * maximum := Arithmetic.mul_lt_mul_of_pos_right_direct larger maximumPositive
    _ = reserve := reads

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
