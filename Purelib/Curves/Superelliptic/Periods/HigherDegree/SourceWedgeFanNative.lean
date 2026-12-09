module

public import Purelib.Curves.Superelliptic.Branches.Caps
public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource
public import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources
import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.MixedLocation
import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Preparation
import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Readback

/-! # Pure-geometry native source extraction for ordinary–cap outer-fan contacts -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (AttachmentPreparation locateMixedOuterContact MixedOuterLocation
    outerSourcesAt_ordinary_eq prepareOuterSourcesAt)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar (SeparatedBalancedPreparation)
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (PreparedCapAt)

attribute [local irreducible]
  FamilyPreparation.attachSource
  SeparatedBalancedPreparation.localPreparation
  PreparedCapAt.triangles
  PreparedCapAt.indexed
  PreparedCapAt.interior
  PreparedCapAt.subdivisionTail
  PreparedCapAt.annularIndex

set_option cleanup.letToHave false in
/-- Closed statement for pure-geometry extraction of native ordinary and cap sources of a mixed outer-fan contact. -/
@[expose] public def attached_outerFan_native_sourcesStatement : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : ChartDomains original}
    {preparedMeshes : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : preparedMeshes.VertexPreparation}
    {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin preparedMeshes.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
    {fine : collars.Refinement}
    {fineRealized : preparedMeshes.VertexPreparation ⟨preparedMeshes.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    (attached : AttachmentPreparation fineRealized caps),
    Coordinates fine.2.val →
    ∀ (finContact : SourceContact attached.family.attachment.indexed.faces),
    finContact.left.source.val < attached.assembly.count →
    attached.assembly.count ≤ finContact.right.source.val →
    (finContact.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) finContact.left.first ∧
      finContact.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) finContact.right.first) →
    ∃ (capFamily : Fin caps.counts.count)
      (index : Fin (collars.2.2.get
        (Fin.cast caps.counts.count_eq capFamily)).geometry.collar.count)
      (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)),
      let hole := Fin.cast caps.counts.count_eq capFamily
      let cap := caps.get hole
      finContact.left = attached.family.attachSource
        ((collars.2.2.get hole).outerFanHostSource cap index fan attached.assembly) ∧
      finContact.right = attached.family.embedSource
        (.inr ⟨capFamily, ⟨cap.annularIndex index fan.castSucc, 0, 1⟩⟩)

set_option cleanup.letToHave false in
/-- Pure-geometry extraction of the native ordinary and cap sources of a mixed outer-fan contact
(zero `FixedSlopeFrame`/`LeafModels`/`FixedSlopeTables` binders). -/
public theorem attached_outerFan_native_sources : attached_outerFan_native_sourcesStatement :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ fineRealized caps} attached ordinaryCoordinates finContact
    hOrdSide hCapSide hOrdCyc =>
    let located := locateMixedOuterContact attached finContact hOrdSide hCapSide hOrdCyc
    let capFamily := located.1
    let pos := located.2.2.val.val
    let index := pos.1
    let fan := pos.2
    let outerSrcs := prepareOuterSourcesAt fineRealized caps attached.assembly attached.family capFamily index fan
    have hRight : finContact.right = outerSrcs.1.val :=
      (MixedOuterLocation.right_eq_capSource located).trans outerSrcs.1.property.1.symm
    have hLeft : finContact.left = outerSrcs.2.val :=
      outerSourcesAt_ordinary_eq attached ordinaryCoordinates capFamily index fan outerSrcs finContact
        hOrdSide hOrdCyc.1 hRight
    ⟨capFamily, index, fan, hLeft.trans outerSrcs.2.property.1, MixedOuterLocation.right_eq_capSource located⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
