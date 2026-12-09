module

import Purelib.Topology.Surface.DiskClosure.ContactRates
public import Purelib.Topology.Surface.DiskClosure.Extend.Contacts
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveRefinement
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Vector.Basic

/-! # Contact rates using the actual staged reciprocal disk cache -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data
open Fin.Cyclic.Successor (cyclicSuccessor)
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation EdgeReordering triangleEdgeOccurrences)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk DiskClosure)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (ContactBank SourceContact)
open SewnPrimitiveRefinement (ContactRates)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {actual : ComponentCoordinates products} {retained : ReciprocalPreparation actual rows start}
  {original faceCount count : Nat} {surface : Triangulation original faceCount}
  {words : Fin count → List (OrientedEdge original)}

/-- The original disk stages pay their contact class on the supplied closed assembly.

Each pair of native disk sides uses the same shared centered model
and saved rim readings at that stage. The exterior comparisons are
indexed by the identical corner family stored in the rate bank.
-/
public def prepareDiskContactRates (closed : DiskClosure surface words)
    {indices : List (Fin closed.2.val.attachment.triangles.length)}
    {boundary : List (OrientedEdge (original + count))}
    {patch : CutPatch closed.2.val.attachment.indexed.triangulation.faces indices boundary}
    {assembly : CutPatch.Assembly closed.2.val.attachment.indexed.triangulation.faces patch}
    (bank : ContactBank assembly)
    (frame : EdgeReordering surface.boundary (List.ofFn words).flatten)
    (noReverse : ∀ edge ∈ surface.boundary, edge.reverse ∉ triangleEdgeOccurrences surface.faces)
    (cyclic : ∀ (row : Fin count) (index : Fin (words row).length), ((words row).get index).finish =
      ((words row).get (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start)
    (unique : ∀ row, Function.Injective (fun index : Fin (words row).length => ((words row).get index).start))
    (chart : Fin count → Fin products.components.components.length)
    (rim : (row : Fin count) → Fin (words row).length → ChartParameter retained (chart row))
    {observationClock modelClock : Nat → Nat}
    (disks : (stage : Nat) → DependentVector (fun row => retained.DiskRimPreparation (chart row)
      (closed.1.get row) (rim row) (observationClock stage) (modelClock stage)))
    (finiteValues : Nat → Fin faceCount → PrimitiveValues 3)
    (finite : Rational) (finiteNonnegative : 0 ≤ finite)
    (mixed : SourceContact closed.2.val.attachment.indexed.triangulation.faces → Rational)
    (mixedNonnegative : ∀ contact ∈ bank.entries, 0 ≤ mixed contact) :
    let diskValues := fun stage row face => ((disks stage).get row).2.2.2.val face
    let localValues := fun stage => closed.2.val.cornerValues (finiteValues stage) (diskValues stage)
    (∀ contact ∈ bank.entries,
      ∀ (left : contact.left.source.val < faceCount) (right : contact.right.source.val < faceCount) stage,
        (closed.finiteContactPreimage contact left right).mismatch (finiteValues stage) ≤ quarterRadius finite stage) →
    (∀ contact ∈ bank.entries,
      (contact.left.source.val < faceCount ∧ faceCount ≤ contact.right.source.val) ∨
        (contact.right.source.val < faceCount ∧ faceCount ≤ contact.left.source.val) →
      ∀ stage, contact.mismatch (localValues stage) ≤ quarterRadius (mixed contact) stage) →
    ContactRates bank localValues := by
  intro diskValues localValues finitePaid mixedPaid
  let rimValues (stage : Nat) (row : Fin count) : Data.Vector Canonical (words row).length :=
    vectorOfFn fun index => ((disks stage).get row).2.2.1.2.val (Fin.cast (closed.1.get row).word_length.symm index)
  have read (stage : Nat) (row : Fin count) (face : Fin (closed.1.get row).1.length) :
      diskValues stage row face = Disk.cornerValues (closed.1.get row) (rimValues stage row) face :=
    DiskPrimitives.face_eq_cornerValues ((disks stage).get row).2 face
  exact closed.prepareContactRates bank frame noReverse cyclic unique rimValues finiteValues diskValues read
    finite finiteNonnegative mixed mixedNonnegative finitePaid mixedPaid

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
