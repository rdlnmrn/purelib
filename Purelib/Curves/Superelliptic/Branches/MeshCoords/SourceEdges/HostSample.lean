module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Geometry.Rational.Affine
import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts

/-! The signed sample of an ordinary query at the original host occurrence. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data.Rat
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Geometry.Rational

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement

namespace Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable (refined : Refinement cells chosenDepth) {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- Read an ordinary source query at the host it actually retains.

The source readback identifies the same face and both ordered corners.
The query then reads the original host span at its existing signed clock.
-/
theorem sourceOfHost_input_sample_of_source {retained : Coordinates refined}
    {assembly : Incidence meshes} {cell : Fin faces.regulars.length}
    {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge)
    {native : SourceEdge assembly.count}
    (same : native = sourceOfHost refined assembly cell host)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (query : SourceQuery refined retained assembly native time unit) (stage : Nat) :
    let coordinates := (refined.mesh cell).vertices.coordinate
    query.get.input.sample stage =
      Affine.line (coordinates host.edge.start) (coordinates host.edge.finish - coordinates host.edge.start) time := by
  subst native
  exact sourceOfHost_input_sample refined (retained := retained) (assembly := assembly)
    (cell := cell) (edge := edge) (host := host) (time := time) (unit := unit) query stage

end Coordinates

end PuncturedFaces.CellMeshes.Refinement

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
