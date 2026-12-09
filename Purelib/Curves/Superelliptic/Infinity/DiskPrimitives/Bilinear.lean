module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.PairedTriangle
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-! # Paired primitive areas on the original installed infinity disk -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Basic.Canonical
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

/-- Common original rim programs pay the complete paired wedge of each saved oriented disk face.

The two differential combinations have independent primitive stages and
model domains. They share one native observation stage and the original
three oriented corners. The allowance uses the native chord followed by
the radius in the cyclic order of that face.
-/
public theorem pairedFaceArea_le {firstCoefficients lastCoefficients : GaussianVector curve.differentialDimension}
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
    (face : Fin disk.1.length) :
    let firstPrimitive := left.2.2.1.1.val.primitive
    let lastPrimitive := right.2.2.1.1.val.primitive
    let origin := charts.site.val.center
    let position := Fin.cast disk.word_length face
    let next := Fin.cast disk.word_length.symm
      (cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position)
    let second := (left.2.1.val next).val
    let third := (left.2.1.val face).val
    let pair (corner : Fin 3) : PrimitivePoint := ⟨left.2.2.2.val face corner, right.2.2.2.val face corner⟩
    normSq (triangleWedgeArea (pair 0) (pair 1) (pair 2)) ≤
      firstPrimitive.pairedTriangleAllowance lastPrimitive second third origin := by
  intro firstPrimitive lastPrimitive origin position next second third pair
  have samePoint (index : Fin disk.1.length) : (right.2.1.val index).val = (left.2.1.val index).val :=
    (point_sample_eq right index).trans
      ((congrArg (fun program => program.sample observationStage)
        (samePrograms (Fin.cast disk.word_length index))).trans (point_sample_eq left index).symm)
  have leftRead := left.face_readings face
  have rightRead := right.face_readings face
  let atPoint (point : Canonical) : PrimitivePoint := ⟨firstPrimitive.value.eval point, lastPrimitive.value.eval point⟩
  let centered (point : Canonical) : PrimitivePoint :=
    ⟨firstPrimitive.value.eval point - firstPrimitive.value.eval origin,
      lastPrimitive.value.eval point - lastPrimitive.value.eval origin⟩
  let make (first last : Canonical) : PrimitivePoint := ⟨first, last⟩
  have centerRead : pair 0 = ⟨0, 0⟩ := congrArg₂ make leftRead.1 rightRead.1
  have rightCentered (index : Fin disk.1.length) :
      right.2.2.1.2.val index = lastPrimitive.value.eval (left.2.1.val index).val - lastPrimitive.value.eval origin :=
    (right.2.2.1.2.property index).trans
      (congrArg (fun point => lastPrimitive.value.eval point - lastPrimitive.value.eval origin) (samePoint index))
  have secondRead : pair 1 = centered second := congrArg₂ make
    (leftRead.2.1.trans (left.2.2.1.2.property next)) (rightRead.2.1.trans (rightCentered next))
  have thirdRead : pair 2 = centered third := congrArg₂ make
    (leftRead.2.2.trans (left.2.2.1.2.property face)) (rightRead.2.2.trans (rightCentered face))
  have rightInside (index : Fin disk.1.length) : (lastRetained.seed chart).domain.Contains (left.2.1.val index).val :=
    Eq.mp (congrArg (fun point => (lastRetained.seed chart).domain.Contains point) (samePoint index))
      (right.2.1.val index).property
  have estimate := firstPrimitive.pairedTriangleArea_le lastPrimitive
    (left.2.1.val next).property (left.2.1.val face).property (firstRetained.seed chart).center_inside
    (rightInside next) (rightInside face) (lastRetained.seed chart).center_inside
  rw [centerRead, secondRead, thirdRead]
  have shift : triangleWedgeArea ⟨0, 0⟩ (centered second) (centered third) =
      triangleWedgeArea (atPoint second) (atPoint third) (atPoint origin) := by
    unfold triangleWedgeArea
    dsimp only [centered, atPoint]
    ring1
  rw [shift]
  exact estimate

end DiskRimPreparation

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
