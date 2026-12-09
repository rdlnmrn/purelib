module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges

/-! # Transport the same ordinary query through signed source and clock equalities -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.RootIsolation
open Power.Frame.Preparation.Region.Budget

variable {chosenDepth sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement

namespace Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence sizeAt)

variable (refined : Refinement cells chosenDepth) {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

namespace SourceQuery

variable {retained : Coordinates refined} {assembly : Incidence meshes}
  {first last : SourceEdge assembly.count} {time later : Rational}
  {unit : 0 ≤ time ∧ time ≤ 1} {laterUnit : 0 ≤ later ∧ later ≤ 1}

/-- Transport the same query through its exact native source and signed clock identities.

The already prepared ordinary input and root programs are preserved.
The transport changes only their displayed dependent indices and never
calls the query factory again.
-/
public def transport (query : SourceQuery refined retained assembly first time unit)
    (sourceRead : first = last) (clockRead : time = later) :
    {actual : SourceQuery refined retained assembly last later laterUnit //
      actual.get.input = query.get.input ∧ actual.get.geometric = query.get.geometric} := by
  cases sourceRead
  cases clockRead
  exact ⟨query, rfl, rfl⟩

end SourceQuery
end Coordinates
end PuncturedFaces.CellMeshes.Refinement
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
