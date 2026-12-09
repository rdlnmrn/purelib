module

import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Contact
public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.AtRow
import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Opposite
import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.HostIndex
import Purelib.Data.Fin.Cyclic.Successor

/-! # The ordinary source of a mixed contact at its located outer fan -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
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
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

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

set_option cleanup.letToHave false in
/-- The matching cap side fixes the actual ordinary source at the paid outer fan.

The positive ordinary side retains the same original face index and both
ordered corners of the original host selected at that fan.
-/
public theorem outerSourcesAt_ordinary_eq (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates)
    (capFamily : Fin caps.counts.count)
    (index : let hole := Fin.cast caps.counts.count_eq capFamily
      Fin (saved.2.2.get hole).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    ∀ (sources : OuterSourcesAt fineRealized caps attached.assembly family capFamily index fan)
      (contact : SourceContact family.attachment.indexed.faces)
      (_ordinary : contact.left.source.val < attached.assembly.count)
      (_order : contact.left.last = cyclicSuccessor (by decide) contact.left.first)
      (_right : contact.right = sources.1.val),
      contact.left = sources.2.val := by
  intro family sources contact ordinary order right
  have opposite := outerSourcesAt_opposite fineRealized caps attached.assembly family capFamily index fan sources
  have native := outerSourcesAt_host_index fineRealized caps attached.assembly family capFamily index fan sources
  let selected : SourceContact family.attachment.indexed.faces := ⟨sources.2.val, sources.1.val, opposite⟩
  exact outerContact_ordinary_eq attached coordinates contact selected ordinary native.1 order native.2 right

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
