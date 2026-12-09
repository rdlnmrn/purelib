module

public import Purelib.Curves.Superelliptic.Branches.Closure.OrdinaryFaces.Lifts
import Purelib.Curves.Superelliptic.Branches.Closure.OrdinaryFaces.Projection
import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation.DirectedSides
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
import Purelib.RootIsolation.Power.MeshCoords
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic

/-! # Ordered planar sides of the original compact sheet lifts -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Polygon.Stokes
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}
  {perimeter : attached.Perimeter}

/-- A lifted compact face recovers the same base half on each ordered side.

The compact triangle first expands to the original ordinary triangle
under both label inclusions. Its original endpoints then read the
directed side of the saved leaf rectangle at the supplied half and side.
-/
public theorem compactLiftedFace_side (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val) (cell : Fin prepared.faces.regulars.length)
    (leaf : Fin (coordinates.get cell).count) (half : Fin 2) (sheet : Fin sheets) (side : Fin 3) :
    let mesh := fine.2.val.mesh cell
    let localCoordinates := coordinates.get cell
    let index := attached.1.val.assembly.encode cell (Mesh.Coordinates.encode mesh localCoordinates ⟨leaf, sheet, half⟩)
    let ordinary := attached.1.val.assembly.triangulation.faces index
    let compact := (compactClosure closed).faces (compactLiftedFace closed coordinates cell leaf half sheet)
    let box := (Mesh.Coordinates.leaf mesh localCoordinates leaf).1.val
    compact.map closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.original =
        ((ordinary.map (Fin.castAdd caps.counts.total)).map (Fin.castAdd perimeter.decomposition.components.length)) ∧
      (fineRealized.vertices.coordinate (ordinary.edge side).start,
        fineRealized.vertices.coordinate (ordinary.edge side).finish) =
          PreparedBoxTriangulation.directedSide box half side :=
  ⟨compactOrdinaryFace_project closed _,
    attached.1.val.assembly.leaf_edge_coordinates coordinates cell leaf sheet half side⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
