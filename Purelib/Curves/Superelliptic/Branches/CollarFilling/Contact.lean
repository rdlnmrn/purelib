module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Boundary
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Boundary.Endpoints
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Data.Vector.Basic

/-! # Exact stationarity at the inner filling’s oppositely directed contacts -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge SourceContact)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary (TriangleEdgeOwner)
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.InnerFilling

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {square : Purelib.Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

set_option cleanup.letToHave false in
/-- Opposite original filling occurrences have equal stationary readings at reversed corners. -/
public theorem facePoint_contact {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    {labels : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar labels)
    (contact : SourceContact filled.val.1.val.faces) :
    let read (edge : SourceEdge (collar.count - 3 + 1)) (cornerIndex : Fin 3) :=
      let clocks := SourceEdge.cornerClocks cornerIndex cornerIndex 0
      facePoint polygon collar filled edge.source clocks.1 clocks.2
    read contact.right contact.right.first = read contact.left contact.left.last ∧
      read contact.right contact.right.last = read contact.left contact.left.first := by
  have rightFirst := facePoint_corner polygon collar filled contact.right.source contact.right.first
  have rightLast := facePoint_corner polygon collar filled contact.right.source contact.right.last
  have leftFirst := facePoint_corner polygon collar filled contact.left.source contact.left.first
  have leftLast := facePoint_corner polygon collar filled contact.left.source contact.left.last
  have start := congrArg (fun edge => collar.inner edge.start) contact.opposite
  have finish := congrArg (fun edge => collar.inner edge.finish) contact.opposite
  exact ⟨rightFirst.trans (start.trans leftLast.symm),
    rightLast.trans (finish.trans leftFirst.symm)⟩

end ParameterPath.Polygon.Collar.InnerFilling
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
