module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.AtRow
import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource.Cyclic
import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.SourceEdges.Contact
import Purelib.Curves.Superelliptic.Branches.Attachment.Coordinates.OuterWall
import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Contact

/-! # The ordinary source of a mixed contact at its located outer fan -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps

/-- The stored ordinary source readbacks preserve the native index bound and cyclic order. -/
private theorem ordinary_source_index
    {original target sourceFaceCount count : Nat}
    {source : Stokes.Triangulation original sourceFaceCount} {vertex : Fin original → Fin target}
    {selected remaining : List (List (Stokes.OrientedEdge original))}
    {triangles : Fin count → List (Stokes.OrientedTriangle target)}
    (family : FamilyPreparation source vertex selected remaining count triangles)
    (host : SourceEdge sourceFaceCount)
    (ordinary : {edge : SourceEdge family.attachment.triangles.length //
      edge = family.attachSource host ∧ family.OrdinarySourceReadbacks host edge})
    (order : host.last = cyclicSuccessor (by decide) host.first) :
    let edge := ordinary.val
    edge.source.val < sourceFaceCount ∧ edge.last = cyclicSuccessor (by decide) edge.first := by
  intro edge
  let readbacks := ordinary.property.2
  exact
    let first : edge.first = host.first := Fin.ext readbacks.2.1
    let last : edge.last = host.last := Fin.ext readbacks.2.2
    ⟨readbacks.1.symm ▸ family.sourceIndex_lt host.source,
      last.trans (order.trans (congrArg (cyclicSuccessor (by decide)) first.symm))⟩

set_option cleanup.letToHave false in
/-- The original ordinary source of the selected outer fan lies in the ordinary prefix and keeps its native order. -/
public theorem outerSourcesAt_host_index
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
    {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    (family : FamilyPreparation assembly.triangulation (Fin.castAdd caps.counts.total)
      selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (capFamily : Fin caps.counts.count)
    (index : let hole := Fin.cast caps.counts.count_eq capFamily
      Fin (saved.2.2.get hole).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1))
    (sources : @OuterSourcesAt sheets DegreeShape curve neighborhoods higher original domains prepared realized
      start requested squareAt saved fine fineRealized selected remaining caps assembly family capFamily index fan) :
    let edge : SourceEdge family.attachment.triangles.length := sources.2.val
    edge.source.val < assembly.count ∧ edge.last = cyclicSuccessor (by decide) edge.first :=
  let hole := Fin.cast caps.counts.count_eq capFamily
  let row := saved.2.2.get hole
  let cap := caps.get hole
  ordinary_source_index family _ sources.2
    (@Exteriors.HoleBoundary.CollarPreparation.outerFanHostSource_cyclic
      sheets DegreeShape curve neighborhoods higher original domains prepared.faces prepared.frames prepared.edges
      prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2 realized.vertices
      realized.identified (saved.2.1.get hole) fine.1 fine.2.val fineRealized.sewn.1 fineRealized.sewn.2
      fineRealized.vertices start requested (squareAt hole) fineRealized.identified caps.counts.count caps.counts.sizes
      caps.counts.total caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) row
      (caps.counts.size_eq hole).symm cap index fan fineRealized.meshes assembly)

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps

/-- The original outer cap and ordinary source project to opposite signed edges. -/
public theorem outerSourcesAt_opposite
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
    {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    (family : FamilyPreparation assembly.triangulation (Fin.castAdd caps.counts.total)
      selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (capFamily : Fin caps.counts.count)
    (index : let hole := Fin.cast caps.counts.count_eq capFamily
      Fin (saved.2.2.get hole).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1))
    (sources : OuterSourcesAt fineRealized caps assembly family capFamily index fan) :
    family.OppositeSources sources.1.val sources.2.val := by
  have native := (outer_wall_projection fineRealized caps assembly family capFamily index fan).1
  exact Eq.mpr (congrArg₂ family.OppositeSources sources.1.property.1 sources.2.property.1) native

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end

section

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

end
