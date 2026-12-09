module

public import Purelib.Curves.Superelliptic.Branches.Attachment
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition.HoleCoordinates
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.VertexIncidence.Ambient

/-! # Original branch-box coordinates of shared cap corners -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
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

/-- A shared corner of a saved mapped cap lies in that same original branch box. -/
public theorem shared_corner_inside (family : Fin caps.counts.count)
    (face : Fin (rowTriangles fineRealized caps family).length) (side : Fin 3)
    (ambient : Fin fineRealized.vertices.count)
    (reading : (((rowIndexed fineRealized caps family).triangulation.faces face).edge side).start =
      Fin.castAdd caps.counts.total ambient) :
    let hole := Fin.cast caps.counts.count_eq family
    (prepared.faces.holes[hole.val]'hole.isLt).cell.box.Contains (fineRealized.vertices.coordinate ambient) := by
  let hole := Fin.cast caps.counts.count_eq family
  let geometry := (saved.2.2.get hole).geometry
  let boundary := caps.boundaries.get hole
  obtain ⟨edge, member, position⟩ := PreparedCapAt.shared_face_corner_on_holeBoundary
    (path := geometry.retainedPath) (polygon := geometry.polygon)
    (collar := geometry.collar) (caps.get hole) boundary face side ambient reading
  have inside := boundary.indexedEdge_inside fineRealized.identified edge member
  cases position with
  | inl first => exact (congrArg fineRealized.vertices.coordinate first) ▸ inside.1
  | inr last => exact (congrArg fineRealized.vertices.coordinate last) ▸ inside.2

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
