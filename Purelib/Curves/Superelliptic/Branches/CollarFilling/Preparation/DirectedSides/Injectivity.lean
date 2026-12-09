module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.DirectedSides
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
import Purelib.Topology.Polygon.Stokes.Occurrences.Injectivity

/-! # Uniqueness of directed sides in the original cap -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- Equal positive directed sides identify the original indexed cap face and side.

Uniqueness refers to the same global vertex labels retained by the native
cap boundary and the supplied finer hole boundary.
-/
public theorem face_edge_indices_eq
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (boundary : fineExteriors.HoleBoundary neighbors hole)
    (first last : Fin cap.triangles.length) (firstSide lastSide : Fin 3)
    (same : (cap.indexed.faces first).edge firstSide = (cap.indexed.faces last).edge lastSide) :
    first = last ∧ firstSide = lastSide := by
  let indexed := cap.indexed
  have firstRead := congrArg (fun triangle => triangle.edge firstSide) (indexed.triangulation_faces first)
  have lastRead := congrArg (fun triangle => triangle.edge lastSide) (indexed.triangulation_faces last)
  exact Stokes.edge_indices_eq_of_nodup indexed.triangulation.faces (cap.edgeOccurrences_nodup boundary)
    first last firstSide lastSide (firstRead.trans (same.trans lastRead.symm))

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
