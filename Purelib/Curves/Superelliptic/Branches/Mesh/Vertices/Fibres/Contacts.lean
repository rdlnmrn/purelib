module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices.Fibres
import Purelib.Curves.Superelliptic.Branches.Punctures.Location
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Corners
public import Purelib.Polynomial.Geometry.Grid.CellContacts
public import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.Data.List.Deduplicate

/-!
# The same complete sheet fibre in every incident regular cell

The retained grid separates identical cells, shared full sides, and shared
corners. Shared sides use an original dyadic subedge reaching the displayed
point and reuse its actual comparison in the common vertex identification.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid.ClearGrid (Cell)
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.RootIsolation

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices

variable {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined}

/-- Both endpoint fibres agree after reversing an original occurrence. -/
private def OppositeFibres (identified : sewing.Vertices vertices) (first last : exteriors.Occurrence)
    (vertex : Fin vertices.count) : Prop :=
  (vertex ∈ identified.pointFibre first.face first.key.1 (first.entry.1.signedFirstMember first.entry.2) ↔
    vertex ∈ identified.pointFibre last.face last.key.2 (last.entry.1.signedLastMember last.entry.2)) ∧
  (vertex ∈ identified.pointFibre first.face first.key.2 (first.entry.1.signedLastMember first.entry.2) ↔
    vertex ∈ identified.pointFibre last.face last.key.1 (last.entry.1.signedFirstMember last.entry.2))

/-- Find the same stored seam for two opposite original occurrences in either cell order. -/
private theorem oppositeFibres (identified : sewing.Vertices vertices) (first last : exteriors.Occurrence)
    (opposite : last.key = first.key.swap) (vertex : Fin vertices.count) :
    OppositeFibres identified first last vertex := by
  let pairing := Candidate.ofOpposite first last opposite
  let found := sewing.locate pairing.val
  have stored : OppositeFibres identified pairing.val.first pairing.val.last vertex :=
    Eq.ndrec (motive := fun candidate : exteriors.Candidate =>
      OppositeFibres identified candidate.first candidate.last vertex)
      (identified.pointFibre_seam_iff found.val vertex) found.property
  rcases pairing.property with ⟨firstSame, lastSame⟩ | ⟨firstSame, lastSame⟩
  · exact Eq.ndrec (motive := fun source => OppositeFibres identified source last vertex)
      (Eq.ndrec (motive := fun target => OppositeFibres identified pairing.val.first target vertex)
        stored lastSame) firstSame
  · have backwards : OppositeFibres identified last first vertex :=
      Eq.ndrec (motive := fun source => OppositeFibres identified source first vertex)
        (Eq.ndrec (motive := fun target => OppositeFibres identified pairing.val.first target vertex)
          stored lastSame) firstSame
    exact ⟨backwards.2.symm, backwards.1.symm⟩

/-- At a displayed side, a retained leaf corner belongs to an endpoint of the actual signed side word. -/
public theorem sideEndpoint {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    (cell : Cell polynomial ambient) (depth : Nat) (point : Canonical) (side : GridSide)
    (member : point ∈ PreparedBoxPartitions.cornerPoints depth cell.box) (onSide : cell.OnSide point side) :
    ∃ edge ∈ side.edges depth cell.box, edge.1 = point ∨ edge.2 = point := by
  have sources := PreparedBoxBoundary.cornerPoint_endpoints depth cell.box point member
  cases side with
  | bottom =>
      obtain ⟨edge, retained, endpoint⟩ := sources.1
      exact ⟨edge, Eq.ndrec (motive := fun height =>
        edge ∈ PreparedBoxBoundary.horizontalEdges depth cell.box.xLower cell.box.xUpper height)
        retained onSide, endpoint⟩
  | right =>
      obtain ⟨edge, retained, endpoint⟩ := sources.2
      exact ⟨edge, Eq.ndrec (motive := fun vertical =>
        edge ∈ PreparedBoxBoundary.verticalEdges depth vertical cell.box.yLower cell.box.yUpper)
        retained onSide, endpoint⟩
  | top =>
      obtain ⟨edge, retained, endpoint⟩ := sources.1
      have selected := Eq.ndrec (motive := fun height =>
        edge ∈ PreparedBoxBoundary.horizontalEdges depth cell.box.xLower cell.box.xUpper height) retained onSide
      exact ⟨edge.swap, (PreparedBoxBoundary.mem_reverseEdges _ edge).mpr selected, endpoint.elim Or.inr Or.inl⟩
  | left =>
      obtain ⟨edge, retained, endpoint⟩ := sources.2
      have selected := Eq.ndrec (motive := fun vertical =>
        edge ∈ PreparedBoxBoundary.verticalEdges depth vertical cell.box.yLower cell.box.yUpper) retained onSide
      exact ⟨edge.swap, (PreparedBoxBoundary.mem_reverseEdges _ edge).mpr selected, endpoint.elim Or.inr Or.inl⟩

/-- Reverse endpoint readings certify an actual matched pair of box sides. -/
public theorem matches_of_endpoints (side : GridSide) (first last : Box)
    (opposite : side.opposite.start last = side.finish first ∧ side.opposite.finish last = side.start first) :
    side.Matches first last := by
  cases side with
  | bottom => exact ⟨(congrArg Canonical.re opposite.2).symm, (congrArg Canonical.re opposite.1).symm,
      (congrArg Canonical.im opposite.1).symm⟩
  | right => exact ⟨(congrArg Canonical.im opposite.2).symm, (congrArg Canonical.im opposite.1).symm,
      (congrArg Canonical.re opposite.1).symm⟩
  | top => exact ⟨(congrArg Canonical.re opposite.1).symm, (congrArg Canonical.re opposite.2).symm,
      (congrArg Canonical.im opposite.1).symm⟩
  | left => exact ⟨(congrArg Canonical.im opposite.1).symm, (congrArg Canonical.im opposite.2).symm,
      (congrArg Canonical.re opposite.1).symm⟩

/-- A retained original local coordinate occurs in the original uniform dyadic leaf corner list. -/
public theorem coordinate_corner (refined : Refinement cells chosenDepth) (face : Fin faces.regulars.length)
    (point : Canonical) (member : point ∈ (refined.mesh face).vertices.coordinates) :
    point ∈ PreparedBoxPartitions.cornerPoints chosenDepth (faces.regularAt face).cell.box := by
  let original := (refined.mesh face).vertices
  let budget := (cells.get face).budget.withDepthFloor (cells.get face).comparison.floor
    |>.withDepthFloor chosenDepth
  have retained : point ∈ PreparedBoxPartitions.cornerPoints budget.depth (faces.regularAt face).cell.box :=
    (List.Deduplicate.mem_deduplicateCandidates point _).mp (original.coordinates_eq ▸ member)
  exact Eq.ndrec (motive := fun depth =>
    point ∈ PreparedBoxPartitions.cornerPoints depth (faces.regularAt face).cell.box)
    retained (refined.depth_eq face)

/-- The two original side fibres agree at a retained original fine coordinate on that side. -/
private theorem pointFibre_onSide_iff (identified : sewing.Vertices vertices)
    (first last : Fin faces.regulars.length) (point : Canonical)
    (firstMember : point ∈ (refined.mesh first).vertices.coordinates)
    (lastMember : point ∈ (refined.mesh last).vertices.coordinates)
    (side : GridSide) (onSide : (faces.regularAt first).cell.OnSide point side)
    (matching : side.Matches (faces.regularAt first).cell.box (faces.regularAt last).cell.box)
    (vertex : Fin vertices.count) :
    vertex ∈ identified.pointFibre first point firstMember ↔
      vertex ∈ identified.pointFibre last point lastMember := by
  let firstCell := (faces.regularAt first).cell
  have corners := coordinate_corner refined first point firstMember
  obtain ⟨edge, selected, atPoint⟩ := sideEndpoint firstCell chosenDepth point side corners onSide
  let source := Occurrence.atKey exteriors first edge (side.edges_mem_boundary chosenDepth firstCell.box selected)
  let target := Occurrence.atKey exteriors last edge.swap (side.opposite_mem_boundary chosenDepth matching selected)
  have opposite : target.val.key = source.val.key.swap :=
    target.property.2.trans (congrArg Prod.swap source.property.2).symm
  have common := oppositeFibres identified source.val target.val opposite vertex
  rcases atPoint with initial | final
  · have firstPoint := (congrArg Prod.fst source.property.2).trans initial
    have lastPoint := (congrArg Prod.snd target.property.2).trans initial
    have firstEq := identified.pointFibre_congr source.property.1 firstPoint
      (source.val.entry.1.signedFirstMember source.val.entry.2) firstMember
    have lastEq := identified.pointFibre_congr target.property.1 lastPoint
      (target.val.entry.1.signedLastMember target.val.entry.2) lastMember
    exact Eq.ndrec (motive := fun labels => vertex ∈ labels ↔ vertex ∈ identified.pointFibre last point lastMember)
      (Eq.ndrec (motive := fun labels =>
        vertex ∈ identified.pointFibre source.val.face source.val.key.1
          (source.val.entry.1.signedFirstMember source.val.entry.2) ↔ vertex ∈ labels)
        common.1 lastEq) firstEq
  · have firstPoint := (congrArg Prod.snd source.property.2).trans final
    have lastPoint := (congrArg Prod.fst target.property.2).trans final
    have firstEq := identified.pointFibre_congr source.property.1 firstPoint
      (source.val.entry.1.signedLastMember source.val.entry.2) firstMember
    have lastEq := identified.pointFibre_congr target.property.1 lastPoint
      (target.val.entry.1.signedFirstMember target.val.entry.2) lastMember
    exact Eq.ndrec (motive := fun labels => vertex ∈ labels ↔ vertex ∈ identified.pointFibre last point lastMember)
      (Eq.ndrec (motive := fun labels =>
        vertex ∈ identified.pointFibre source.val.face source.val.key.2
          (source.val.entry.1.signedLastMember source.val.entry.2) ↔ vertex ∈ labels)
        common.2 lastEq) firstEq

/-- Recover the two actual corner selectors of an original retained cell corner. -/
private theorem originalCorner (refined : Refinement cells chosenDepth) (face : Fin faces.regulars.length)
    (point : Canonical) (corner : (faces.regularAt face).cell.IsCorner point) :
    ∃ owner : refined.Corner, owner.face = face ∧ owner.point = point := by
  rcases corner with ⟨x, y⟩
  rcases x with left | right <;> rcases y with bottom | top
  · exact ⟨⟨face, false, false⟩, rfl, Canonical.ext left bottom⟩
  · exact ⟨⟨face, false, true⟩, rfl, Canonical.ext left top⟩
  · exact ⟨⟨face, true, false⟩, rfl, Canonical.ext right bottom⟩
  · exact ⟨⟨face, true, true⟩, rfl, Canonical.ext right top⟩

/-- The two original corner fibres agree at a common original base coordinate. -/
private theorem pointFibre_onCorner_iff (identified : sewing.Vertices vertices)
    (first last : Fin faces.regulars.length) (point : Canonical)
    (firstMember : point ∈ (refined.mesh first).vertices.coordinates)
    (lastMember : point ∈ (refined.mesh last).vertices.coordinates)
    (firstCorner : (faces.regularAt first).cell.IsCorner point)
    (lastCorner : (faces.regularAt last).cell.IsCorner point) (vertex : Fin vertices.count) :
    vertex ∈ identified.pointFibre first point firstMember ↔
      vertex ∈ identified.pointFibre last point lastMember := by
  obtain ⟨firstOwner, firstFace, firstPoint⟩ := originalCorner refined first point firstCorner
  obtain ⟨lastOwner, lastFace, lastPoint⟩ := originalCorner refined last point lastCorner
  have same := identified.pointFibre_corner_iff firstOwner lastOwner (firstPoint.trans lastPoint.symm) vertex
  have firstEq := identified.pointFibre_congr firstFace firstPoint firstOwner.member firstMember
  have lastEq := identified.pointFibre_congr lastFace lastPoint lastOwner.member lastMember
  exact Eq.ndrec (motive := fun leftLabels =>
    vertex ∈ leftLabels ↔ vertex ∈ identified.pointFibre last point lastMember)
    (Eq.ndrec (motive := fun rightLabels =>
      vertex ∈ identified.pointFibre firstOwner.face firstOwner.point firstOwner.member ↔ vertex ∈ rightLabels)
      same lastEq) firstEq

/-- Every incident regular cell gives precisely the same common sheet fibre over a retained coordinate.

Same-cell contacts preserve the original bounded index. True side contacts
use the actual signed dyadic occurrence and its stored opposite seam.
Corner contacts use the original grid-sheet corner identifications.
-/
public theorem pointFibre_contact_iff (identified : sewing.Vertices vertices)
    (first last : Fin faces.regulars.length) (point : Canonical)
    (firstMember : point ∈ (refined.mesh first).vertices.coordinates)
    (lastMember : point ∈ (refined.mesh last).vertices.coordinates) (vertex : Fin vertices.count) :
    vertex ∈ identified.pointFibre first point firstMember ↔
      vertex ∈ identified.pointFibre last point lastMember := by
  let firstCell := (faces.regularAt first).cell
  let lastCell := (faces.regularAt last).cell
  let firstInside := ((refined.mesh first).vertices.cachedAt point firstMember).1
  let lastInside := ((refined.mesh last).vertices.cachedAt point lastMember).1
  let contact := Cell.contactAt firstCell lastCell (faces.regularAt first).member (faces.regularAt last).member
    point firstInside lastInside
  have side (chosen : GridSide) (onSide : firstCell.OnSide point chosen)
      (ends : chosen.opposite.start lastCell.box = chosen.finish firstCell.box ∧
        chosen.opposite.finish lastCell.box = chosen.start firstCell.box) :
      vertex ∈ identified.pointFibre first point firstMember ↔
        vertex ∈ identified.pointFibre last point lastMember :=
    pointFibre_onSide_iff identified first last point firstMember lastMember chosen onSide
      (matches_of_endpoints chosen firstCell.box lastCell.box ends) vertex
  cases horizontal : contact.1.val with
  | none =>
      cases vertical : contact.2.val with
      | none =>
          have sameCell : firstCell = lastCell := by
            have selected : contact.sides = none := by
              change (match contact.1.val, contact.2.val with
                | some false, _ => some (.right, .left)
                | some true, _ => some (.left, .right)
                | none, some false => some (.top, .bottom)
                | none, some true => some (.bottom, .top)
                | none, none => none) = (none : Option (GridSide × GridSide))
              rewrite [horizontal, vertical]
              rfl
            have same := contact.sides_spec
            rewrite [selected] at same
            exact same
          have sameFace := faces.position_eq_of_cell first last sameCell
          have equal := identified.pointFibre_congr sameFace rfl firstMember lastMember
          exact ⟨fun member => equal ▸ member, fun member => equal.symm ▸ member⟩
      | some direction =>
          cases direction with
          | false => exact side .top (contact.2.forward vertical).1.symm (contact.top_bottom horizontal vertical)
          | true => exact side .bottom (contact.2.backward vertical).1.symm (contact.bottom_top horizontal vertical)
  | some leftRight =>
      cases vertical : contact.2.val with
      | none =>
          cases leftRight with
          | false => exact side .right (contact.1.forward horizontal).1.symm (contact.right_left horizontal vertical)
          | true => exact side .left (contact.1.backward horizontal).1.symm (contact.left_right horizontal vertical)
      | some upDown =>
          have corners := contact.corners leftRight upDown horizontal vertical
          exact pointFibre_onCorner_iff identified first last point firstMember lastMember corners.1 corners.2 vertex

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
