module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
public import Purelib.Geometry.Rational.Affine
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Integration.Polynomial.Gaussian.Pullback.PairedChord
import Purelib.Data.Gaussian.Norm.Weighted
import Purelib.Data.Fin.Cyclic.Successor

/-! # The actual installed disk rim correction loses no factor of the face count -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg)
open Gaussian.Norm.Weighted (normSq_sumFin_weighted)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint edgeArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary (verticalBoundary)
open Purelib.Geometry.Rational

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
  {disk : Disk component word} {chart : Fin prepared.components.components.length}

namespace DiskRimPreparation

set_option cleanup.letToHave false in
/-- The signed sum of coarse-to-refined rim changes is paid by the squared total original chord quadrance.

Both mixed primitives and all sampled endpoints are the same originals as
in the refined fan transport. Weighting each exact correction by its
original chord quadrance avoids a separate growing face-count factor.
-/
public theorem pairedRimCorrectionSum_le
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
    (depth : Nat) (positive : 0 < word.length) :
    let vertex (position : Fin word.length) := (left.2.1.val (Fin.cast disk.word_length.symm position)).val
    let apex := charts.site.val.center
    let first := left.2.2.1.1.val.primitive.value
    let last := right.2.2.1.1.val.primitive.value
    let slope := max (denseLipschitzBound first (firstRetained.seed chart).domain)
      (denseLipschitzBound last (lastRetained.seed chart).domain)
    let value (point : Canonical) : PrimitivePoint :=
      ⟨first.eval point - first.eval apex, last.eval point - last.eval apex⟩
    let sector (position : Fin word.length) (clock : Canonical) :=
      value (Affine.Triangle.point apex (vertex (cyclicSuccessor positive position))
        (vertex position) clock.re clock.im)
    let rim (position : Fin word.length) := verticalBoundary (sector position) depth 0 1 1
    let chord (position : Fin word.length) :=
      edgeArea (value (vertex (cyclicSuccessor positive position))) (value (vertex position))
    let quadrance (position : Fin word.length) :=
      normSq (vertex position - vertex (cyclicSuccessor positive position))
    normSq (sumFin (fun position => chord position - rim position)) ≤
      (4 * slope ^ 2) * (sumFin quadrance) ^ 2 := by
  intro vertex apex first last slope value sector rim chord quadrance
  have shared (index : Fin disk.1.length) : (right.2.1.val index).val = (left.2.1.val index).val :=
    (point_sample_eq right index).trans
      ((congrArg (fun program => program.sample observationStage)
        (samePrograms (Fin.cast disk.word_length index))).trans (point_sample_eq left index).symm)
  let firstPrimitive := left.2.2.1.1.val.primitive
  let lastPrimitive := right.2.2.1.1.val.primitive
  let rightBox := (lastRetained.seed chart).domain
  have rightInside (index : Fin disk.1.length) : rightBox.Contains (left.2.1.val index).val :=
    Eq.mp (congrArg rightBox.Contains (shared index)) (right.2.1.val index).property
  apply normSq_sumFin_weighted _ quadrance (fun position => normSq_nonneg _)
  intro position
  let next := Fin.cast disk.word_length.symm (cyclicSuccessor positive position)
  let current := Fin.cast disk.word_length.symm position
  exact firstPrimitive.pairedRimCorrection_le lastPrimitive apex
    (left.2.1.val next).val (left.2.1.val current).val
    (left.2.1.val next).property (left.2.1.val current).property
    (rightInside next) (rightInside current) depth

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
