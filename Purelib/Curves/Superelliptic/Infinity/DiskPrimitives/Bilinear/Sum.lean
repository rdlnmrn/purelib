module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Bilinear
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.PairedTriangle
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Fin.Cyclic.Successor

/-! # Paired area over every original face of an installed infinity disk -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Gaussian.Norm.Sum.Indexed (normSq_sumFin_le_count_mul_sumFin)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Rat.Fraction (Rational)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint triangleWedgeArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
  {disk : Disk component word} {chart : Fin prepared.components.components.length}

namespace DiskRimPreparation

set_option cleanup.letToHave false in
/-- The complete disk paired wedge is paid by the sum of its original face allowances.

Both sums traverse the same installed faces once. Each charge keeps the
actual ordered chord and radius and both completed primitive models.
-/
public theorem pairedAreaSum_le {firstCoefficients lastCoefficients : GaussianVector curve.differentialDimension}
    {firstRows : curve.RowPolynomials firstCoefficients} {lastRows : curve.RowPolynomials lastCoefficients}
    {firstStart lastStart : Nat}
    {firstRetained : ReciprocalPreparation charts firstRows firstStart}
    {lastRetained : ReciprocalPreparation charts lastRows lastStart}
    {firstRim : Fin word.length → ChartParameter firstRetained chart}
    {lastRim : Fin word.length → ChartParameter lastRetained chart}
    {observationStage firstModelStage lastModelStage : Nat}
    (left : firstRetained.DiskRimPreparation chart disk firstRim observationStage firstModelStage)
    (right : lastRetained.DiskRimPreparation chart disk lastRim observationStage lastModelStage)
    (samePrograms : ∀ position, (lastRim position).val = (firstRim position).val) :
    let area (face : Fin disk.1.length) :=
      let pair (corner : Fin 3) : PrimitivePoint := ⟨left.2.2.2.val face corner, right.2.2.2.val face corner⟩
      triangleWedgeArea (pair 0) (pair 1) (pair 2)
    let allowance (face : Fin disk.1.length) :=
      let position := Fin.cast disk.word_length face
      let next := Fin.cast disk.word_length.symm
        (cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position)
      left.2.2.1.1.val.primitive.pairedTriangleAllowance right.2.2.1.1.val.primitive
        (left.2.1.val next).val (left.2.1.val face).val charts.site.val.center
    normSq (sumFin area) ≤ (disk.1.length : Rational) * sumFin allowance := by
  intro area allowance
  apply normSq_sumFin_le_count_mul_sumFin area allowance
  intro face
  rw [Gaussian.Norm.Basic.normSq_eq_canonical]
  exact left.pairedFaceArea_le right samePrograms face

end DiskRimPreparation

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
