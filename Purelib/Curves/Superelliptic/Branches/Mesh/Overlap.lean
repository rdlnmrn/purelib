module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Overlap
public import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic

/-!
# Original common vertex programs in their branch charts

Each overlap consumes the common bank's actual cached root program and
its same original occurrence. Its base point is that same retained vertex
coordinate, and the cached-value identity preserves execution reuse.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.VertexBank

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed (ChartDomains)

variable {chosenDepth : Nat}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  (domains : ChartDomains original)
  {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : Refinement cells chosenDepth}

/-- An original common vertex's branch overlap retaining its identical cached root program.

The actual vertex bank, original vertex index and selected branch remain
indices. This exact view retains the existing branch overlap and certifies
literal reuse of the common bank's complete original root-program value.
-/
abbrev BranchOverlap (vertices : VertexBank refined) (branch : Fin curve.polynomial.natDegree)
    (vertex : Fin vertices.count) (inside : (domains.val.bank.cell branch).box.Contains (vertices.coordinate vertex))
    (start : Nat) : Type 1 :=
  { overlap : ChartDomains.Overlap domains branch (vertices.coordinate vertex) inside
      ((vertices.occurrence vertex).value (vertices.nonzero vertex))
      (GeometricApproximation.ofNamed (vertices.value vertex).name) start //
    overlap.originalValue = vertices.value vertex }

namespace BranchOverlap

/-- Construct both branch-image comparisons using the actual common vertex's original stored root program.

The original occurrence supplies its power equation. The complete cached
value is passed to the branch constructor directly, and its retained-value
identity supplies the same-bank execution-reuse certificate.
-/
def ofVertex (vertices : VertexBank refined) (branch : Fin curve.polynomial.natDegree)
    (vertex : Fin vertices.count) (inside : (domains.val.bank.cell branch).box.Contains (vertices.coordinate vertex))
    (start : Nat) : BranchOverlap domains vertices branch vertex inside start :=
  ChartDomains.Overlap.ofValue domains branch (vertices.coordinate vertex) inside
    (vertices.nonzero vertex) (vertices.occurrence vertex) (vertices.value vertex)
    (vertices.value_eq_occurrence vertex) start

variable {domains} {vertices : VertexBank refined} {branch : Fin curve.polynomial.natDegree}
  {vertex : Fin vertices.count} {inside : (domains.val.bank.cell branch).box.Contains (vertices.coordinate vertex)}
  {start : Nat}

/-- The actual branch y channel agrees with the same common vertex's retained complete root program. -/
def parameter (prepared : BranchOverlap domains vertices branch vertex inside start) :
    NamedEquivalent prepared.val.coordinate.image.2.name (vertices.value vertex).name :=
  prepared.val.parameter.transport rfl (congrArg CoherentNamed.name prepared.property)

end BranchOverlap

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.VertexBank
