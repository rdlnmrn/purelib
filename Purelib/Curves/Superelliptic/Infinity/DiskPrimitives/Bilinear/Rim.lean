module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Tactic.Ring

/-! # Exact paired wedge readback on the native infinity disk rim -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_cast sumFin_congr)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint edgeArea triangleWedgeArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
  {disk : Disk component word} {chart : Fin prepared.components.components.length}

namespace DiskRimPreparation

/-- A triangle centered at zero contributes exactly its remaining directed edge. -/
private theorem centered_wedge (first last : PrimitivePoint) :
    triangleWedgeArea ⟨0, 0⟩ first last = edgeArea first last := by
  unfold triangleWedgeArea edgeArea
  ring1

set_option cleanup.letToHave false in
/-- The actual paired face sum is the oppositely directed chord sum on its original observed rim.

The first corner of each installed face is its own centered apex. The
remaining corners are the original next and current rim values, in that
order. Each pair retains the two independently paid primitive models.
-/
public theorem pairedAreaSum_eq_rim {firstCoefficients lastCoefficients : GaussianVector curve.differentialDimension}
    {firstRows : curve.RowPolynomials firstCoefficients} {lastRows : curve.RowPolynomials lastCoefficients}
    {firstStart lastStart : Nat}
    {firstRetained : ReciprocalPreparation charts firstRows firstStart}
    {lastRetained : ReciprocalPreparation charts lastRows lastStart}
    {firstRim : Fin word.length → ChartParameter firstRetained chart}
    {lastRim : Fin word.length → ChartParameter lastRetained chart}
    {observationStage firstModelStage lastModelStage : Nat}
    (left : firstRetained.DiskRimPreparation chart disk firstRim observationStage firstModelStage)
    (right : lastRetained.DiskRimPreparation chart disk lastRim observationStage lastModelStage) :
    let area (face : Fin disk.1.length) :=
      let pair (corner : Fin 3) : PrimitivePoint := ⟨left.2.2.2.val face corner, right.2.2.2.val face corner⟩
      triangleWedgeArea (pair 0) (pair 1) (pair 2)
    let values (position : Fin word.length) : PrimitivePoint :=
      let face := Fin.cast disk.word_length.symm position
      ⟨left.2.2.1.2.val face, right.2.2.1.2.val face⟩
    sumFin area =
      sumFin (fun position =>
        let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
        edgeArea (values next) (values position)) := by
  intro area values
  let step := fun position : Fin word.length =>
    cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
  let rim (position : Fin word.length) := edgeArea (values (step position)) (values position)
  refine (sumFin_congr (left := area) (right := fun face => rim (Fin.cast disk.word_length face)) ?_).trans
    (sumFin_cast disk.word_length rim)
  intro face
  let position := Fin.cast disk.word_length face
  let pair (corner : Fin 3) : PrimitivePoint := ⟨left.2.2.2.val face corner, right.2.2.2.val face corner⟩
  have castRead : Fin.cast disk.word_length.symm position = face := Fin.ext rfl
  have first := left.face_readings face
  have last := right.face_readings face
  have zeroRead : pair 0 = ⟨0, 0⟩ := congrArg₂ PrimitivePoint.mk first.1 last.1
  have nextRead : pair 1 = values (step position) := congrArg₂ PrimitivePoint.mk first.2.1 last.2.1
  have currentRead : pair 2 = values position := (congrArg₂ PrimitivePoint.mk first.2.2 last.2.2).trans
    (congrArg (fun face : Fin disk.1.length =>
      (⟨left.2.2.1.2.val face, right.2.2.1.2.val face⟩ : PrimitivePoint)) castRead.symm)
  exact (congrArg₂ (fun apex (rim : PrimitivePoint × PrimitivePoint) => triangleWedgeArea apex rim.1 rim.2)
    zeroRead (congrArg₂ Prod.mk nextRead currentRead)).trans (centered_wedge _ _)

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
