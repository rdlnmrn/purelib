module

public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Polygon.Stokes

/-! # Original finite contacts of the retained closed cut -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (sourceContacts)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- Changing the saved forest index keeps its same sole patch. -/
private theorem singlePolygon_cast_patch {vertices faces : Nat}
    {table : Fin faces → OrientedTriangle vertices}
    {first last : SewingForest table} (same : first = last)
    (single : SewingConnected.SewingForest.SinglePolygon first) :
    (same ▸ single : SewingConnected.SewingForest.SinglePolygon last).patch = single.patch := by
  cases same
  rfl

/-- Every saved closed contact between two finite faces comes from the original finite cut.

The recovered contact is an original assembly occurrence. Its two
ordered corners are mapped by the same embedding used in the closed cut.
-/
public theorem prepareClosedCut_finiteContact_iff (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest) :
    let whole := perimeter.prepareClosedCut closed coordinates finite
    let count := attached.1.val.family.attachment.triangles.length
    ∀ contact ∈ sourceContacts whole.2.patch.assembly,
      (contact.left.source.val < count ∧ contact.right.source.val < count) ↔
        ∃ native ∈ sourceContacts finite.patch.assembly, closed.embedContact native = contact := by
  intro whole count contact member
  have same : whole.1 = closed.extendForest finite :=
    perimeter.prepareClosedCut_forest_eq closed coordinates finite
  let retained : SewingConnected.SewingForest.SinglePolygon (closed.extendForest finite) := same ▸ whole.2
  have patch := singlePolygon_cast_patch same whole.2
  have kept : contact ∈ sourceContacts retained.patch.assembly :=
    Eq.mpr (congrArg (fun patch => contact ∈ sourceContacts patch.assembly) patch) member
  exact closed.finiteContact_iff_extendForest finite retained contact kept

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
