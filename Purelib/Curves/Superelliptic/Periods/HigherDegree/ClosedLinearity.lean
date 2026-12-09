module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.CornerLinearity
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Linearity
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Topology.Surface.DiskClosure
import Purelib.Topology.Surface.DiskClosure.Periods.Sources

/-! # Closed-surface corner linearity and infinity-disk bank increment linearity -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk DiskClosure)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid.ComponentPoint (ChartParameter)

/-- Pure topological combination of ordinary, cap, and disk corner-increment linearity on a closed surface. -/
public theorem closedCorner_increment_linear
    {vertices finiteVertices sourceCount capCount diskCount g : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    (finite : FamilyPreparation surface embed selected remaining capCount triangles)
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    (c : GaussianVector g)
    (ordV : Fin sourceCount → PrimitiveValues 3)
    (capV : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (diskV : (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (ordB : Fin g → Fin sourceCount → PrimitiveValues 3)
    (capB : Fin g → (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (diskB : Fin g → (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (hOrd : ∀ f a b, ordV f b - ordV f a = sumFin fun j => c j * (ordB j f b - ordB j f a))
    (hCap : ∀ r f a b, capV r f b - capV r f a = sumFin fun j => c j * (capB j r f b - capB j r f a))
    (hDisk : ∀ r f a b, diskV r f b - diskV r f a = sumFin fun j => c j * (diskB j r f b - diskB j r f a))
    (face : Fin closed.2.val.attachment.triangles.length) (first last : Fin 3) :
    let comb := closed.2.val.cornerValues (finite.cornerValues ordV capV) diskV
    let basis j := closed.2.val.cornerValues (finite.cornerValues (ordB j) (capB j)) (diskB j)
    comb face last - comb face first = sumFin fun j => c j * (basis j face last - basis j face first) := by
  intro comb basis
  let edge : SourceEdge closed.2.val.attachment.triangles.length := ⟨face, first, last⟩
  change edge.increment comb = sumFin fun j => c j * edge.increment (basis j)
  have hLeft := closed.2.val.readSource_increment (finite.cornerValues ordV capV) diskV edge
  have hRight (j : Fin g) := closed.2.val.readSource_increment (finite.cornerValues (ordB j) (capB j)) (diskB j) edge
  rw [hLeft]
  cases hRead : (closed.2.val.readSource edge).val with
  | inl finEdge =>
    dsimp only
    have hFL := finite.readSource_increment ordV capV finEdge
    have hFR (j : Fin g) := finite.readSource_increment (ordB j) (capB j) finEdge
    rw [hFL]
    cases hFRead : (finite.readSource finEdge).val with
    | inl ordEdge =>
      dsimp only
      refine (hOrd ordEdge.source ordEdge.first ordEdge.last).trans (Algebra.FiniteSum.Fin.sumFin_congr fun j => ?_)
      congr 1
      have h1 := hRight j
      rw [hRead] at h1
      have h2 := hFR j
      rw [hFRead] at h2
      exact (h1.trans h2).symm
    | inr capEdge =>
      dsimp only
      refine (hCap capEdge.1 capEdge.2.source capEdge.2.first capEdge.2.last).trans
        (Algebra.FiniteSum.Fin.sumFin_congr fun j => ?_)
      congr 1
      have h1 := hRight j
      rw [hRead] at h1
      have h2 := hFR j
      rw [hFRead] at h2
      exact (h1.trans h2).symm
  | inr diskEdge =>
    dsimp only
    refine (hDisk diskEdge.1 diskEdge.2.source diskEdge.2.first diskEdge.2.last).trans
      (Algebra.FiniteSum.Fin.sumFin_congr fun j => ?_)
    congr 1
    have h1 := hRight j
    rw [hRead] at h1
    exact h1.symm

/-- Corner-increment linearity of a prepared infinity disk bank over the standard holomorphic basis. -/
public theorem diskBank_increment_linear {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {coeffs : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coeffs)
    {origVert diskCount : Nat} {words : Fin diskCount → List (OrientedEdge origVert)}
    (disks : (row : Fin diskCount) → Disk row (words row))
    (chart : Fin diskCount → Fin products.components.components.length)
    (rim : (row : Fin diskCount) → Fin (words row).length →
      ChartParameter (prepareReciprocals charts rows 3) (chart row))
    (basisRim : (j : Fin curve.differentialDimension) → (row : Fin diskCount) → Fin (words row).length →
      ChartParameter (prepareReciprocals charts (basisRows curve j) 3) (chart row))
    (sameRim : ∀ j row pos, (basisRim j row pos).val = (rim row pos).val)
    {obsStage modelStage : Nat}
    (diskBank : DependentVector fun row =>
      (prepareReciprocals charts rows 3).DiskRimPreparation (chart row) (disks row) (rim row) obsStage modelStage)
    (basisDiskBank : (j : Fin curve.differentialDimension) → DependentVector fun row =>
      (prepareReciprocals charts (basisRows curve j) 3).DiskRimPreparation (chart row) (disks row)
        (basisRim j row) obsStage modelStage)
    (row : Fin diskCount) (face : Fin (disks row).1.length) (first last : Fin 3) :
    (diskBank.get row).2.2.2.val face last - (diskBank.get row).2.2.2.val face first =
      sumFin fun j : Fin curve.differentialDimension =>
        coeffs j * (((basisDiskBank j).get row).2.2.2.val face last -
          ((basisDiskBank j).get row).2.2.2.val face first) := by
  have hSameInv (j : Fin curve.differentialDimension) :
      (diskBank.get row).2.2.1.1.val.model.value = ((basisDiskBank j).get row).2.2.1.1.val.model.value := by
    have h1 := congrArg (fun m => m.value) (diskBank.get row).2.2.1.1.val.1.property
    have h2 := congrArg (fun m => m.value) ((basisDiskBank j).get row).2.2.1.1.val.1.property
    exact h1.trans ((prepareReciprocals_model_geometry_eq rows (basisRows curve j) charts 3
      modelStage (chart row)).2.trans h2.symm)
  exact diskCorner_increment_linear (sameRim · row) (diskBank.get row) (fun j => (basisDiskBank j).get row)
    hSameInv face first last

end Purelib.Curves.Superelliptic.Periods.HigherDegree
