module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Boundary
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Data.Vector.Basic

/-! # The stationary corners of a retained inner boundary host -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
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
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

set_option cleanup.letToHave false in
/-- The stationary affine query reads the original corner of its retained filling face. -/
public theorem facePoint_corner {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    {labels : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar labels) (face : Fin (collar.count - 3 + 1)) (cornerIndex : Fin 3) :
    let clocks := SourceEdge.cornerClocks cornerIndex cornerIndex 0
    facePoint polygon collar filled face clocks.1 clocks.2 =
      collar.inner (corner (filled.val.1.val.faces face) cornerIndex) := by
  intro clocks
  let triangle := filled.val.1.val.faces face
  let value (index : Fin 3) := collar.inner (corner triangle index)
  let values : PrimitiveValues 3 := vectorOfFn value
  have first : values 0 = collar.inner triangle.first := vectorOfFn_apply value 0
  have middle : values 1 = collar.inner triangle.second := vectorOfFn_apply value 1
  have last : values 2 = collar.inner triangle.third := vectorOfFn_apply value 2
  have stationary := (SourceEdge.cornerClocks_span cornerIndex cornerIndex values 0).trans
    (Affine.line_zero _ _)
  have same : Affine.Triangle.point (collar.inner triangle.first) (collar.inner triangle.second)
      (collar.inner triangle.third) clocks.1 clocks.2 = values cornerIndex := by
    rw [← first, ← middle, ← last]
    exact stationary
  exact (facePoint_eq polygon collar filled face clocks.1 clocks.2).trans
    (same.trans (vectorOfFn_apply value cornerIndex))

namespace BoundaryPreparation

variable {path : ParameterPath overlaps requested} {polygon : Polygon path}
  {directions : polygon.CornerDirections} {collar : Collar polygon directions}
  {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
  {filled : InnerFilling polygon collar values} {index : Fin polygon.joinedReadings.length}

set_option cleanup.letToHave false in
/-- The two original stationary corner readings equal the saved host's directed endpoint values. -/
public theorem facePoint_endpoints (prepared : BoundaryPreparation polygon collar filled index) :
    let read (cornerIndex : Fin 3) :=
      let clocks := SourceEdge.cornerClocks cornerIndex cornerIndex 0
      facePoint polygon collar filled prepared.face clocks.1 clocks.2
    read prepared.2.val.first = edgePoint polygon collar filled prepared.face prepared.2.val.first 0 ∧
      read prepared.2.val.last = edgePoint polygon collar filled prepared.face prepared.2.val.first 1 := by
  intro read
  let triangle := filled.val.1.val.faces prepared.face
  let first := prepared.2.val.first
  let last := prepared.2.val.last
  let edge := triangle.edge first
  have start := (congrArg (fun face => corner face first) prepared.face_read).symm.trans prepared.2.val.start_eq
  have finish := (congrArg (fun face => corner face last) prepared.face_read).symm.trans prepared.2.val.finish_eq
  have startEdge := start.trans (congrArg Stokes.OrientedEdge.start prepared.face_edge).symm
  have finishEdge := finish.trans (congrArg Stokes.OrientedEdge.finish prepared.face_edge).symm
  have firstRead := (edgePoint_eq polygon collar filled prepared.face first 0).trans
    (Affine.line_zero (collar.inner edge.start) _)
  have lastRead := (edgePoint_eq polygon collar filled prepared.face first 1).trans
    (Affine.line_one (collar.inner edge.start) (collar.inner edge.finish))
  exact ⟨(facePoint_corner polygon collar filled prepared.face first).trans
      ((congrArg collar.inner startEdge).trans firstRead.symm),
    (facePoint_corner polygon collar filled prepared.face last).trans
      ((congrArg collar.inner finishEdge).trans lastRead.symm)⟩

end BoundaryPreparation
end ParameterPath.Polygon.Collar.InnerFilling
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
