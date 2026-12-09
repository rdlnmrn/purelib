module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
public import Purelib.Topology.Polygon.Stokes.ActiveVertices.Compact
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Curves.Superelliptic.Branches.Punctures.Neighbors
import Purelib.Data.Rat.Fraction
import Purelib.RootIsolation.Power.Mesh
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Geometry.Rational.Box.Basic

/-! # Active vertex incidence for the original fine frame and capped frame -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}

variable {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- Select a fine face from the retained ordinary neighbor of the first original branch hole.

The neighbor comes from the saved collar preparation. Its actual fine
triangle bank is nonempty by the leaf and sheet counts, so its first
triangle supplies an anchor without any additional geometric evidence.
-/
def anchorFace (attached : FrameAttachment fineRealized caps) : Fin attached.1.val.assembly.count :=
  let cell := saved.1.firstBottom.val
  let mesh := fine.2.val.mesh cell
  have positive : 0 < mesh.triangles.length :=
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 4))
      (Nat.mul_pos (by decide : 0 < 2) neighborhoods.sheetsPositive)).trans_eq mesh.triangleCount.symm
  attached.1.val.assembly.encode cell ⟨0, positive⟩

/-- Compact the exact original fine triangulation and capped triangulation to their used vertex labels.

An original fine face supplies both anchors through the original cap
attachment's inclusion. Each original face order, boundary word and internal
edge list is retained by the compact incidence and its active labels.
-/
def prepareActiveIncidence (attached : FrameAttachment fineRealized caps)
    (anchor : Fin attached.1.val.assembly.count) :
    let host := attached.1.val.assembly.triangulation
    let family := attached.1.val.family
    let capped := family.attachment.indexed.triangulation
    let included := FamilyPreparation.sourceIndex attached.1.val.assembly.count caps.counts.count family anchor
    (hostLabels : host.ActiveVertices) ×
    (cappedLabels : capped.ActiveVertices) ×
    {value : Triangulation hostLabels.labels.length _ // value = hostLabels.compact anchor} ×
    {value : Triangulation cappedLabels.labels.length _ // value = cappedLabels.compact included} :=
  let host := attached.1.val.assembly.triangulation
  let family := attached.1.val.family
  let capped := family.attachment.indexed.triangulation
  let included := FamilyPreparation.sourceIndex attached.1.val.assembly.count caps.counts.count family anchor
  let hostLabels := host.enumerateActiveVertices
  let cappedLabels := capped.enumerateActiveVertices
  ⟨hostLabels, cappedLabels, ⟨hostLabels.compact anchor, rfl⟩, ⟨cappedLabels.compact included, rfl⟩⟩

/-- Inclusion carries every actual fine host vertex to an actual face of the capped triangulation.

The witness keeps that original face and directed side in the attached
source-face prefix. It therefore relates the two actual active label censuses.
-/
theorem active_host_included (attached : FrameAttachment fineRealized caps) :
    let host := attached.1.val.assembly.triangulation
    let family := attached.1.val.family
    let capped := family.attachment.indexed.triangulation
    ∀ (hostLabels : host.ActiveVertices) (cappedLabels : capped.ActiveVertices)
      (vertex : Fin fineRealized.vertices.count), vertex ∈ hostLabels.labels →
        Fin.castAdd caps.counts.total vertex ∈ cappedLabels.labels :=
  let assembly := attached.1.val.assembly
  let family := attached.1.val.family
  let capped := family.attachment.indexed.triangulation
  fun hostLabels cappedLabels vertex used => by
    obtain ⟨face, side, reads⟩ := (hostLabels.mem_iff vertex).mp used
    let index := FamilyPreparation.sourceIndex assembly.count caps.counts.count family face
    let includeVertex : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
      Fin.castAdd caps.counts.total
    let original := assembly.triangulation.faces face
    have includedFace : capped.faces index = VertexSewing.OrientedTriangle.map includeVertex original :=
      (family.attachment.indexed.triangulation_faces index).trans
        (FamilyPreparation.source_face assembly.count caps.counts.count family (rowIndexed fineRealized caps) face)
    have starts : ((VertexSewing.OrientedTriangle.map includeVertex original).edge side).start =
        includeVertex (original.edge side).start := by
      unfold OrientedTriangle.edge VertexSewing.OrientedTriangle.map
      split
      · rfl
      · split <;> rfl
    exact (cappedLabels.mem_iff _).mpr ⟨index, side,
      (congrArg (fun triangle => (triangle.edge side).start) includedFace).trans
        (starts.trans (congrArg includeVertex reads))⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
