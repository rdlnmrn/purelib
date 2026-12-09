module

public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut.Reserve
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.Topology.Surface.Boundary.BoundaryContactSources
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.Energy
public import Purelib.Topology.Surface.DiskClosure.Periods.Sources
public import Purelib.Topology.Surface.Sewing.SewingConnected
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals

/-! # Bundled proof structures separating contact and energy obligations from `HigherDegree` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation (cornerEnergy)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath (ChartSourceFamily)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
  (closedEnergyReserve)

section

variable {vertices finiteVertices sourceCount capCount diskCount g : Nat}
  {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
  {selected remaining : List (List (OrientedEdge vertices))}
  {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
  (finite : FamilyPreparation surface embed selected remaining capCount triangles)
  {words : Fin diskCount → List (OrientedEdge finiteVertices)}
  (closed : DiskClosure finite.attachment.indexed.triangulation words)

/-- Bundled internal-contact and exposed-boundary mismatch proofs on the closed cut. -/
public structure RegionContactProofs
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    {pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}
    (ordSources : Fin g → ChartSourceFamily sourceCount)
    (capSources : Fin g → (row : Fin capCount) → ChartSourceFamily (triangles row).length)
    (diskSources : Fin g → (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length)
    (bank : ContactBank polygon.patch.assembly)
    (contacts : BoundaryContactBank polygon.patch.cut pairing) : Prop where
  /-- Total internal-contact mismatch bound for each basis differential. -/
  basisMismatch : ∀ stage (j : Fin g),
    bank.totalMismatch
      (closed.2.val.cornerValues
        (finite.cornerValues ((ordSources j).1 stage) (fun r => (capSources j r).1 stage))
        (fun r => (diskSources j r).1 stage)) ≤
      quarterRadius 1 stage
  /-- Per-contact exposed-boundary mismatch bound for each basis differential. -/
  basisExposed : ∀ stage (j : Fin g) (index : Fin pairing.pairs.length),
    (contacts.entries.get index).contact.mismatch
      (closed.2.val.cornerValues
        (finite.cornerValues ((ordSources j).1 stage) (fun r => (capSources j r).1 stage))
        (fun r => (diskSources j r).1 stage)) ≤
      quarterRadius 1 stage

/-- Bundled linearity and coercivity energy reserve proofs across ordinary, cap, and disk regions. -/
public structure RegionEnergyProofs
    (ordSources : Fin g → ChartSourceFamily sourceCount)
    (capSources : Fin g → (row : Fin capCount) → ChartSourceFamily (triangles row).length)
    (diskSources : Fin g → (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length)
    (ordFloor : Rational)
    (ordComb : Nat → GaussianVector g → Fin sourceCount → PrimitiveValues 3)
    (capComb : Nat → GaussianVector g → (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (diskComb : Nat → GaussianVector g → (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (capLoss : Fin capCount → Rational)
    (diskLoss : Nat → GaussianVector g → Fin diskCount → Rational) : Prop where
  /-- Linearity of ordinary corner increments. -/
  ordLinear : ∀ stage (c : GaussianVector g) f a b,
    ordComb stage c f b - ordComb stage c f a =
      sumFin fun j => c j * ((ordSources j).1 stage f b - (ordSources j).1 stage f a)
  /-- Linearity of cap corner increments. -/
  capLinear : ∀ stage (c : GaussianVector g) r f a b,
    capComb stage c r f b - capComb stage c r f a =
      sumFin fun j => c j * ((capSources j r).1 stage f b - (capSources j r).1 stage f a)
  /-- Linearity of infinity-disk corner increments. -/
  diskLinear : ∀ stage (c : GaussianVector g) r f a b,
    diskComb stage c r f b - diskComb stage c r f a =
      sumFin fun j => c j * ((diskSources j r).1 stage f b - (diskSources j r).1 stage f a)
  /-- Uniform ordinary signed-energy floor. -/
  hOrdPaid : ∀ stage (c : GaussianVector g), NonzeroGaussianVector c → (∀ j, normSq (c j) ≤ 2) →
    1 ≤ LinearAlgebra.Gaussian.Norm.vector c → ordFloor ≤ sumFin fun face => cornerEnergy (ordComb stage c face)
  /-- Uniform per-row cap energy loss payment. -/
  hCapPaid : ∀ stage (c : GaussianVector g), (∀ j, normSq (c j) ≤ 2) →
    ∀ row, -capLoss row ≤ sumFin fun face => cornerEnergy (capComb stage c row face)
  /-- Total cap energy loss lies within the closed energy reserve. -/
  hCapSum : sumFin capLoss ≤ closedEnergyReserve ordFloor
  /-- Uniform per-disk energy loss payment. -/
  hDiskPaid : ∀ stage (c : GaussianVector g), (∀ j, normSq (c j) ≤ 2) →
    ∀ row, -diskLoss stage c row ≤ sumFin fun face => cornerEnergy (diskComb stage c row face)
  /-- Total infinity-disk energy loss lies within the closed energy reserve. -/
  hDiskSum : ∀ stage (c : GaussianVector g), (∀ j, normSq (c j) ≤ 2) →
    sumFin (diskLoss stage c) ≤ closedEnergyReserve ordFloor

end

end Purelib.Curves.Superelliptic.Periods.HigherDegree
