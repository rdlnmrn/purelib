module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.RimIncrement
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Finite mixed increment from the retained disk rim model -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data
open Fin.Cyclic.Successor (cyclicSuccessor)
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Gaussian.Norm.Bounds (normSq_add_le_two)
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

set_option cleanup.letToHave false in
/-- Bound the sum of an ordinary increment and the installed reverse disk increment.

The observed sum uses the same disk primitive at both current endpoint
stages. The existing named comparisons pay the original two disk corner
readings, preserving their stored observation stage and signed order.
-/
public theorem DiskRimPreparation.rim_plus_increment_lt {retained : ReciprocalPreparation charts rows start}
    {chart : Fin prepared.components.components.length} {disk : Disk component word}
    {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (position : Fin word.length) (first finish : ChartParameter retained chart)
    {firstStart oldFirstStart finishStart oldFinishStart : Nat} {firstTarget finishTarget : Rational}
    (firstPaid : Comparison first.val.toApproximation (rim position).val.toApproximation
      firstStart oldFirstStart firstTarget)
    (sampleStage : Nat) (firstLater : firstPaid.leftIndex ≤ sampleStage)
    (ordinary : Canonical) (wordBound : Rational) :
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    (finishPaid : Comparison finish.val.toApproximation (rim next).val.toApproximation
      finishStart oldFinishStart finishTarget) →
    (finishLater : finishPaid.leftIndex ≤ sampleStage) →
    let face := Fin.cast disk.word_length.symm position
    let value := saved.2.2.1.1.val.primitive.value
    let corners := saved.2.2.2.val face
    let lipschitz := denseLipschitzBound value (retained.seed chart).domain
    let finishError := lipschitz * (2 * (finishTarget + quarterRadius (rim next).val.errorScale observationStage))
    let firstError := lipschitz * (2 * (firstTarget + quarterRadius (rim position).val.errorScale observationStage))
    let observed := value.eval (first.val.sample sampleStage) - value.eval (finish.val.sample sampleStage)
    normSq (observed + ordinary) < wordBound →
    normSq ((corners 2 - corners 1) + ordinary) < 2 * (wordBound + 2 * (finishError + firstError)) := by
  intro next finishPaid finishLater face value corners lipschitz finishError firstError observed wordPaid
  let original := corners 2 - corners 1
  have endpointPaid : normSq (original - observed) ≤ 2 * (finishError + firstError) :=
    saved.rim_increment_gap_endpoints position first finish firstPaid sampleStage firstLater finishPaid finishLater
  have split (a b x : Canonical) : a + x = (b + x) + (a - b) := by ring1
  have sumPaid := (add_lt_add_right_direct wordPaid _).trans_le
    (add_le_add_direct (Rat.Fraction.Order.Basic.le_refl _) endpointPaid)
  exact (congrArg normSq (split original observed ordinary)).trans_lt
    ((normSq_add_le_two _ _).trans_lt (mul_lt_mul_of_pos_left_direct (by decide) sumPaid))

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
