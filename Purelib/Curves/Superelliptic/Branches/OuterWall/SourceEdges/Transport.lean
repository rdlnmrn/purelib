module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Canonical

/-! The original attached source indices at an outer cap edge and its ordinary side. -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)

variable {original target sourceFaceCount count : Nat}
  {source : Stokes.Triangulation original sourceFaceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (Stokes.OrientedEdge original))}
  {triangles : Fin count → List (Stokes.OrientedTriangle target)}

/-- Pass the two same stored canonical source receipts to their consumer. -/
def withOuterSources
    (family : FamilyPreparation source vertex selected remaining count triangles)
    (row : Fin count) (face : Fin (triangles row).length) (native : SourceEdge sourceFaceCount)
    (sources : family.OuterSources row face native) {Result : Type}
    (finish : family.CapSourceReadbacks row face sources.1.val →
      family.OrdinarySourceReadbacks native sources.2.val → Result) : Result :=
  finish sources.1.property.2 sources.2.property.2

/-- Attach the two selected positions using their saved exact bounded identities. -/
def prepareOuterSourcesFromPositions
    (family : FamilyPreparation source vertex selected remaining count triangles)
    (row : Fin count) {face : Fin (triangles row).length} {native : SourceEdge sourceFaceCount}
    (positions : {value : Fin (triangles row).length // value = face} ×
      {value : SourceEdge sourceFaceCount // value = native}) : family.OuterSources row face native :=
  let prepared := family.prepareOuterSources row positions.1.val positions.2.val
  Eq.mp (congrArg₂ (family.OuterSources row) positions.1.property positions.2.property) prepared

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

end
