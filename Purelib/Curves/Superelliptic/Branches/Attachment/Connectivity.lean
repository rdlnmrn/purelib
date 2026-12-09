module

public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Topology.Mesh.DualWalks
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Connectivity
import Purelib.Topology.Mesh.DualWalks.Map
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Original ordinary and cap paths inside the finite attachment -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- Transport an actual ordinary dual walk to its exact prefix positions in the saved cap attachment. -/
public def sourceDual (attached : AttachmentPreparation fineRealized caps)
    {first last : Fin attached.assembly.count} (walk : DualWalk attached.assembly.triangulation.faces first last) :
    let family := attached.family
    let index := FamilyPreparation.sourceIndex attached.assembly.count caps.counts.count family
    DualWalk family.attachment.indexed.triangulation.faces (index first) (index last) := by
  let family := attached.family
  let index := FamilyPreparation.sourceIndex attached.assembly.count caps.counts.count family
  let target := family.attachment.indexed.triangulation
  let embed : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
    Fin.castAdd caps.counts.total
  have read (source : Fin attached.assembly.count) :
      target.faces (index source) =
        VertexSewing.OrientedTriangle.map embed (attached.assembly.triangulation.faces source) :=
    (family.attachment.indexed.triangulation_faces (index source)).trans
      (FamilyPreparation.source_face attached.assembly.count caps.counts.count family
        (rowIndexed fineRealized caps) source)
  exact walk.map target.faces embed index read

/-- Connect any two faces of the same saved cap at their actual attachment positions.

The cap keeps its original global labels and local Indexed walk.
The attached family index changes only the bounded face occurrences.
-/
public theorem capDual (attached : AttachmentPreparation fineRealized caps) (capFamily : Fin caps.counts.count)
    (first last : Fin (rowTriangles fineRealized caps capFamily).length) :
    let family := attached.family
    let index := fun native : Fin (rowTriangles fineRealized caps capFamily).length =>
      FamilyPreparation.capIndex attached.assembly.count caps.counts.count family capFamily
        (Fin.cast (family.size_eq capFamily).symm native)
    Nonempty (DualWalk family.attachment.indexed.triangulation.faces (index first) (index last)) := by
  let family := attached.family
  let target := family.attachment.indexed.triangulation
  let indexed := rowIndexed fineRealized caps capFamily
  let hole := Fin.cast caps.counts.count_eq capFamily
  let row := saved.2.2.get hole
  let index (native : Fin (rowTriangles fineRealized caps capFamily).length) :=
    FamilyPreparation.capIndex attached.assembly.count caps.counts.count family capFamily
      (Fin.cast (family.size_eq capFamily).symm native)
  have read (native : Fin (rowTriangles fineRealized caps capFamily).length) :
      target.faces (index native) = VertexSewing.OrientedTriangle.map id (indexed.triangulation.faces native) := by
    let packed := Fin.cast (family.size_eq capFamily).symm native
    have localRead : Fin.cast (family.size_eq capFamily) packed = native := Fin.ext rfl
    have original := (family.attachment.indexed.triangulation_faces (index native)).trans
      ((FamilyPreparation.cap_face attached.assembly.count caps.counts.count family
        (rowIndexed fineRealized caps) capFamily packed).trans
        ((congrArg indexed.faces localRead).trans (indexed.triangulation_faces native).symm))
    exact original
  obtain ⟨walk⟩ := PreparedCapAt.paths_between
    (path := row.geometry.retainedPath)
    (polygon := row.geometry.polygon)
    (collar := row.geometry.collar) (caps.get hole) first last
  exact ⟨walk.map target.faces id index read⟩

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
