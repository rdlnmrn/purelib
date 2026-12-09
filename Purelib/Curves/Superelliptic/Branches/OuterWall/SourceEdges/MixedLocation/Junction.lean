module

public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Geometry.Rational.Affine.Triangle.Parameters
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.SourceEdges

/-! # Locate an exact point on the original mixed ordinary and branch-cap side -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- The base point on the original signed ordinary side before branch-cap attachment. -/
public abbrev outerOrdinaryPoint (attached : AttachmentPreparation fineRealized caps)
    (native : SourceEdge attached.assembly.count) (time : Rational) : Canonical :=
  let edge := native.project attached.assembly.triangulation.faces
  let base := fineRealized.vertices.coordinate
  Affine.line (base edge.start) (base edge.finish - base edge.start) time

/-- The original ordinary clock of a retained contact, with its exact base point. -/
public abbrev MixedOuterClock (attached : AttachmentPreparation fineRealized caps)
    (contact : SourceContact attached.family.attachment.indexed.triangulation.faces)
    (native : {source : SourceEdge attached.assembly.count // attached.family.attachSource source = contact.left})
    (point : Canonical) : Type :=
  {time : Rational // (0 ≤ time ∧ time ≤ 1) ∧ outerOrdinaryPoint (caps := caps) attached native.val time = point}

set_option cleanup.letToHave false in
/-- Locate an exact unit clock on the retained ordinary side of the given contact.

The result reads the actual ordinary prefix and keeps its ordered
corners. An unsuccessful result excludes all unit clocks on that
same original edge at the supplied point.
-/
public def locateMixedOuterClock (attached : AttachmentPreparation fineRealized caps)
    (contact : SourceContact attached.family.attachment.indexed.triangulation.faces)
    (ordinary : contact.left.source.val < attached.assembly.count) (point : Canonical) :
    (native : {source : SourceEdge attached.assembly.count // attached.family.attachSource source = contact.left}) ×
      PSum (MixedOuterClock (caps := caps) attached contact native point)
        (¬∃ time : Rational, (0 ≤ time ∧ time ≤ 1) ∧
          outerOrdinaryPoint (caps := caps) attached native.val time = point) :=
  let native := attached.family.ordinaryPreimage contact.left ordinary
  let edge := native.val.project attached.assembly.triangulation.faces
  let base := fineRealized.vertices.coordinate
  ⟨native, Affine.Triangle.locateSide (base edge.start) (base edge.finish) point⟩

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
