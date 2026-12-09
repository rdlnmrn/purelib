module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Bilinear.Rim
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
import Purelib.Integration.Path.Dyadic.RadialTriangles.PairedRim
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
public import Purelib.Integration.Path.Dyadic.RadialTriangles
import Purelib.Tactic.Ring

/-! # Transfer the original paired disk wedge through the retained radial mesh -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_sub)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint edgeArea triangleWedgeArea triangleWedgeSum)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Integration.Path.Dyadic
open Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary (verticalBoundary)
open Purelib.Geometry.Rational

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
  {disk : Disk component word} {chart : Fin prepared.components.components.length}

namespace DiskRimPreparation

set_option cleanup.letToHave false in
/-- The original paired disk wedge is the refined fan wedge plus the actual change along its rim.

Both models and the rim observations remain fixed. Each radial sector
uses the same retained dyadic parameter mesh and the original ordered
corners. The only correction is the coarse edge minus its refined
peripheral reading at each original signed rim occurrence.
-/
public theorem pairedAreaSum_eq_radial_with_rim_correction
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
    let area (face : Fin disk.1.length) :=
      let pair (corner : Fin 3) : PrimitivePoint := ⟨left.2.2.2.val face corner, right.2.2.2.val face corner⟩
      triangleWedgeArea (pair 0) (pair 1) (pair 2)
    let vertex (position : Fin word.length) := (left.2.1.val (Fin.cast disk.word_length.symm position)).val
    let apex := charts.site.val.center
    let first := left.2.2.1.1.val.primitive.value
    let last := right.2.2.1.1.val.primitive.value
    let value (point : Canonical) : PrimitivePoint :=
      ⟨first.eval point - first.eval apex, last.eval point - last.eval apex⟩
    let sector (position : Fin word.length) (clock : Canonical) :=
      value (Affine.Triangle.point apex (vertex (cyclicSuccessor positive position))
        (vertex position) clock.re clock.im)
    let mesh := parameters.mesh.mesh
    let fine (position : Fin word.length) :=
      triangleWedgeSum (fun index => sector position (mesh.coordinate index)) mesh.triangulation.faces
    let rim (position : Fin word.length) := verticalBoundary (sector position) depth 0 1 1
    let chord (position : Fin word.length) :=
      edgeArea (value (vertex (cyclicSuccessor positive position))) (value (vertex position))
    sumFin area = sumFin fine + sumFin (fun position => chord position - rim position) := by
  intro area vertex apex first last value sector mesh fine rim chord
  have shared (index : Fin disk.1.length) : (right.2.1.val index).val = (left.2.1.val index).val :=
    (point_sample_eq right index).trans
      ((congrArg (fun program => program.sample observationStage)
        (samePrograms (Fin.cast disk.word_length index))).trans (point_sample_eq left index).symm)
  let observed (position : Fin word.length) : PrimitivePoint :=
    let face := Fin.cast disk.word_length.symm position
    ⟨left.2.2.1.2.val face, right.2.2.1.2.val face⟩
  have values (position : Fin word.length) : observed position = value (vertex position) := by
    let index := Fin.cast disk.word_length.symm position
    have rightRead := (right.2.2.1.2.property index).trans
      (congrArg (fun point => last.eval point - last.eval apex) (shared index))
    exact congrArg₂ PrimitivePoint.mk (left.2.2.1.2.property index) rightRead
  have coarse : sumFin area = sumFin chord :=
    (left.pairedAreaSum_eq_rim right).trans
      (sumFin_congr fun position =>
        congrArg₂ edgeArea (values (cyclicSuccessor positive position)) (values position))
  have refined : sumFin fine = sumFin rim :=
    parameters.fanWedgeSum_eq_rim apex vertex positive value
  rw [coarse, refined, sumFin_sub]
  ring1

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
