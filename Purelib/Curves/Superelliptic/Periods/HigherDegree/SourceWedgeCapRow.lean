module

import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Rows.Contacts
import Purelib.Curves.Superelliptic.Periods.HigherDegree.CapWedge
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeFaces
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.Row
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContactPreimage

/-! # Native cap-contact source extraction and per-row dyadic defect bounds -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (AttachmentPreparation FixedSlopeTables rowIndexed rowTriangles)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar (SeparatedBalancedPreparation)
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery PreparedCapAt)

attribute [local irreducible]
  FamilyPreparation.embedSource
  SeparatedBalancedPreparation.localPreparation
  PreparedCapAt.triangles
  PreparedCapAt.indexed
  PreparedCapAt.rowContact
  FaceQuery
  FaceQuery.CornerBank
  FaceQuery.chartParameter
  Caps.get
  FixedSlopeTables.get

set_option cleanup.letToHave false in
/-- Closed statement for pure-geometry extraction of a native cap contact from an attached cap–cap contact. -/
@[expose] public def attached_capContact_native_sourcesStatement : Prop :=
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
    (attached : AttachmentPreparation fineRealized caps)
    (finC : SourceContact attached.family.attachment.indexed.faces),
    attached.assembly.count ≤ finC.left.source.val →
    attached.assembly.count ≤ finC.right.source.val →
    (finC.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) finC.left.first ∧
      finC.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) finC.right.first) →
    ∃ (row : Fin caps.counts.count)
      (actual : SourceContact (caps.get (Fin.cast caps.counts.count_eq row)).indexed.faces),
      finC.left = attached.family.embedSource (.inr ⟨row, actual.left⟩) ∧
      finC.right = attached.family.embedSource (.inr ⟨row, actual.right⟩) ∧
      actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first ∧
      actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first

set_option cleanup.letToHave false in
/-- Pure-geometry extraction of a native cap contact from an attached cap–cap contact
(zero `FixedSlopeFrame`/`FixedSlopeTables`/`capRefDepth` binders). -/
public theorem attached_capContact_native_sources : attached_capContact_native_sourcesStatement :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ fineRealized caps} attached finC hOL hOR hCyc =>
    have hSameRow := Caps.capRows_eq_of_contact attached finC hOL hOR
    let row := (attached.family.readAppendedSource finC.left hOL).val.1
    let capPre := attached.family.capContactPreimage (rowIndexed fineRealized caps) finC hOL hOR hSameRow
    have hCapCyc := attached.family.capContactPreimage_cyclic (rowIndexed fineRealized caps)
      finC hOL hOR hSameRow hCyc
    ⟨row, capPre.val, capPre.property.1.symm, capPre.property.2.symm, hCapCyc.1, hCapCyc.2⟩

set_option cleanup.letToHave false in
/-- Closed statement that every native cap–cap contact defect obeys `≤ target` via opaque `dyadicDefectOf`. -/
@[expose] public def capRowContact_dyadicDefect_leStatement : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {preparedMeshes : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : preparedMeshes.VertexPreparation}
    {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin preparedMeshes.faces.holes.length → Box}
    {collars : Collars (domains := frame.domains) realized collarStart collarRequest squareAt}
    {fine : collars.Refinement}
    {fineRealized : preparedMeshes.VertexPreparation ⟨preparedMeshes.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {capSample capDepth : Nat}
    (leftTbl : FixedSlopeTables frame caps firstRows capSample capDepth)
    (rightTbl : FixedSlopeTables frame caps lastRows capSample capDepth)
    (target : Rational) (targetPos : 0 < target) (d : Nat),
    capRefDepth frame firstRows lastRows target targetPos ≤ capDepth →
    capFaceAndRowDepth frame firstRows lastRows target targetPos ≤ d →
    (∀ (hole : Fin preparedMeshes.faces.holes.length)
      (index : Fin (collars.2.2.get hole).geometry.collar.count),
      let G := (collars.2.2.get hole).geometry
      let cap := caps.get hole
      let bank := leftTbl.1.get hole
      let rc := PreparedCapAt.rowContact G cap index
      let first := FaceQuery.chartParameter G cap
        (FaceQuery.CornerBank.queries G cap bank rc.left.source rc.left.last) capSample
      let last := FaceQuery.chartParameter G cap
        (FaceQuery.CornerBank.queries G cap bank rc.right.source rc.right.first) capSample
      normSq (first - last) ≤ (capRowGapTarget frame firstRows lastRows target targetPos
        (preparedMeshes.faces.holes[hole.val]'hole.isLt).index).val) →
    ∀ (row : Fin caps.counts.count)
      (actual : SourceContact (caps.get (Fin.cast caps.counts.count_eq row)).indexed.faces),
      actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first →
      actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first →
      let capRead (r : Fin caps.counts.count) (_ : Fin (rowTriangles fineRealized caps r).length)
          (w : Canonical) : PrimitivePoint :=
        let hole := Fin.cast caps.counts.count_eq r
        ⟨(leftTbl.get hole).2.primitive.value.eval w, (rightTbl.get hole).2.primitive.value.eval w⟩
      let capPt (r : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps r).length) (s : Fin 3) :
          Canonical :=
        let hole := Fin.cast caps.counts.count_eq r
        FaceQuery.chartParameter (collars.2.2.get hole).geometry (caps.get hole)
          (FaceQuery.CornerBank.queries (collars.2.2.get hole).geometry (caps.get hole) (leftTbl.1.get hole) face s)
          capSample
      normSq (dyadicDefectOf (capRead row) (capPt row) d actual.left +
        dyadicDefectOf (capRead row) (capPt row) d actual.right) ≤ target

set_option cleanup.letToHave false in
/-- Every native cap–cap contact defect obeys `≤ target` via opaque `dyadicDefectOf`
(zero `AttachmentPreparation`/`readAppendedSource` binders). -/
public theorem capRowContact_dyadicDefect_le : capRowContact_dyadicDefect_leStatement :=
  fun {_ _ _ _ _} frame {_ _ _ _ _ collars _ fineRealized caps} {_ _} firstRows lastRows
    {capSample _} leftTbl rightTbl target targetPos d hCapMod hCapD hCapRowGap
    row actual hLeftCyc hRightCyc =>
    let hole := Fin.cast caps.counts.count_eq row
    let capRead (r : Fin caps.counts.count) (_ : Fin (rowTriangles fineRealized caps r).length)
        (w : Canonical) : PrimitivePoint :=
      let h := Fin.cast caps.counts.count_eq r
      ⟨(leftTbl.get h).2.primitive.value.eval w, (rightTbl.get h).2.primitive.value.eval w⟩
    let capPt (r : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps r).length) (s : Fin 3) :
        Canonical :=
      let h := Fin.cast caps.counts.count_eq r
      FaceQuery.chartParameter (collars.2.2.get h).geometry (caps.get h)
        (FaceQuery.CornerBank.queries (collars.2.2.get h).geometry (caps.get h) (leftTbl.1.get h) face s)
        capSample
    normSq_add_le_of_eq
      (dyadicDefectOf_eq (capRead row) (capPt row) d actual.left)
      (dyadicDefectOf_eq (capRead row) (capPt row) d actual.right)
      (capContact_defect_le frame caps firstRows lastRows target targetPos leftTbl rightTbl
        hCapMod d hCapD hole (hCapRowGap hole) actual hLeftCyc hRightCyc)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
