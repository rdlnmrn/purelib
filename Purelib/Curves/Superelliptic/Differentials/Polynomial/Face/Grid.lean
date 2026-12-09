module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Face
public import Purelib.Curves.Superelliptic.Branches.Punctures.Neighbors
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
import Purelib.Curves.Superelliptic.Branches.Mesh

/-!
# A nonzero face probe selected from the original ordinary mesh bank

The first saved branch hole supplies its original bottom ordinary neighbor.
That same bounded occurrence selects the actual refined mesh and inverse
bank. The differential row preparation consumes those retained values and
constructs its own proper-face point and every original sheet query.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (BranchGrid)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open Purelib.Geometry.Rational (Box)
open Purelib.RootIsolation.Power.Frame.Preparation

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
  {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {bank : BranchGrid neighborhoods higher} {faces : PuncturedFaces bank}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {chosenDepth : Nat}

/-- The same stored ordinary neighbor and its actual retained nonzero face evaluation.

The complete original neighbor certificate is retained with its identity in
the supplied bank. Its original face occurrence determines the unchanged
mesh, clearance, budget and inverse cache; none is supplied independently.
-/
@[expose] def GridEvaluation (rows : curve.RowPolynomials coefficients)
    (nonzero : NonzeroGaussianVector coefficients) (neighbors : faces.HoleNeighborBank)
    (refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth)
    (coordinates : refined.Coordinates) : Type 2 :=
  (neighbor : {actual : faces.HoleNeighbor ⟨0, faces.holes_positive⟩ .bottom //
    actual = neighbors.firstBottom}) ×
    FaceEvaluation rows nonzero _ (refined.mesh neighbor.val.val) (coordinates.get neighbor.val.val)

/-- Evaluate on the original mesh using the supplied value of its same actual ambient. -/
private def evaluateWithAmbient (curve : Curve degree.value DegreeShape)
    (coefficients : GaussianVector curve.differentialDimension) (rows : curve.RowPolynomials coefficients)
    (nonzero : NonzeroGaussianVector coefficients) (ambient : Box) {gridAmbient : Box}
    (ambient_eq : ambient = gridAmbient)
    (cell : Geometry.Grid.ClearGrid.Cell curve.polynomial gridAmbient)
    (clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box)
    (budget : Region.Budget cell clearance degree) (mesh : Region.Budget.Mesh budget)
    (coordinates : Region.Budget.Mesh.Coordinates mesh) : FaceEvaluation rows nonzero budget mesh coordinates :=
  let evaluate := Eq.ndrec
    (motive := fun actual => ∀ (cell : Geometry.Grid.ClearGrid.Cell curve.polynomial actual)
      (clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box)
      (budget : Region.Budget cell clearance degree) (mesh : Region.Budget.Mesh budget)
      (coordinates : Region.Budget.Mesh.Coordinates mesh), FaceEvaluation rows nonzero budget mesh coordinates)
    (fun cell clearance budget mesh coordinates =>
      findFaceEvaluation curve coefficients rows nonzero (baseAmbient := ambient)
        (cell := cell) (clearance := clearance) budget mesh coordinates) ambient_eq
  evaluate cell clearance budget mesh coordinates

/-- Select an ordinary cell internally and prepare all sheet probes on its same saved refined mesh.

The original neighbor, cell preparation, refined mesh and inverse bank are
read once as actual values. The supplied ambient retains the same actual grid
identity. One existing face constructor computes the nonzero point
and raw polynomial from the supplied original row cache.
-/
def findGridEvaluation (curve : Curve degree.value DegreeShape)
    (coefficients : GaussianVector curve.differentialDimension) (rows : curve.RowPolynomials coefficients)
    (nonzero : NonzeroGaussianVector coefficients) {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
    (ambient : Box) (ambient_eq : ambient = bank.ambient) {faces : PuncturedFaces bank}
    (neighbors : faces.HoleNeighborBank)
    {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
    {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {chosenDepth : Nat}
    (refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth) (coordinates : refined.Coordinates) :
    GridEvaluation rows nonzero neighbors refined coordinates :=
  let neighbor := neighbors.firstBottom
  let position := neighbor.val
  let cell := cells.get position
  let budget := (cell.budget.withDepthFloor cell.comparison.floor).withDepthFloor chosenDepth
  let mesh := refined.mesh position
  let inverse := coordinates.get position
  let original := faces.regularAt position
  let evaluation := evaluateWithAmbient curve coefficients rows nonzero ambient ambient_eq
    original.cell original.clearance budget mesh inverse
  ⟨⟨neighbor, rfl⟩, evaluation⟩

namespace GridEvaluation

variable {neighbors : faces.HoleNeighborBank}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth} {coordinates : refined.Coordinates}

/-- Read the actual original bottom-neighbor certificate selected from the saved bank. -/
@[expose] def neighbor (prepared : GridEvaluation rows nonzero neighbors refined coordinates) :
    faces.HoleNeighbor ⟨0, faces.holes_positive⟩ .bottom := prepared.1.val

/-- The complete selected neighbor is the same original saved bank entry. -/
theorem neighbor_eq (prepared : GridEvaluation rows nonzero neighbors refined coordinates) :
    prepared.neighbor = neighbors.firstBottom := prepared.1.property

/-- Read the bounded occurrence in the same original ordinary-face cache. -/
@[expose] def position (prepared : GridEvaluation rows nonzero neighbors refined coordinates) :
    Fin faces.regulars.length := prepared.neighbor.val

/-- Read the same retained nonzero point, raw polynomial and full original sheet-query vector. -/
@[expose] def evaluation (prepared : GridEvaluation rows nonzero neighbors refined coordinates) :
    FaceEvaluation rows nonzero _ (refined.mesh prepared.position) (coordinates.get prepared.position) := prepared.2

end GridEvaluation

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
