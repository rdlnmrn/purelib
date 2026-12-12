module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel
public import Purelib.Roots.Power.MeshCoords.LeafContacts.Queries
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Roots.Power.MeshCoords.InverseModel.Leaf
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Dependent

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-!
# Shared internal contacts of the actual ordinary leaf banks

Every original ordinary cell retains the side decomposition of its own
actual mesh depth. The two selected sides of each internal contact
keep their original move, leaf query and sheet transport.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Roots.Power.Grid.FrameBank bank.grid degree}
  {edges : Roots.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

/-- The actual internal seam preparations for every original retained ordinary cell. -/
@[expose] def InternalContacts (coordinates : Coordinates refined) : Type 3 :=
  DependentVector fun face : Fin faces.regulars.length =>
    Mesh.Coordinates.LeafSewing (coordinates.get face) (refined.moves face)

/-- Construct the internal leaf contacts once from every original cell's saved mesh and coordinate bank. -/
def prepareInternalContacts (cells : faces.CellMeshes edges) (refined : Refinement cells chosenDepth)
    (coordinates : Coordinates refined) : coordinates.InternalContacts :=
  DependentVector.ofFn (size := faces.regulars.length) fun face =>
    let original := cells.get face
    let budget := original.budget.withDepthFloor original.comparison.floor |>.withDepthFloor chosenDepth
    Mesh.Coordinates.LeafSewing.ofBank budget (refined.mesh face) (coordinates.get face) (refined.moves face)

/-- The already prepared original contact bank at its bounded ordinary-cell index. -/
@[expose] def InternalContacts.get {coordinates : Coordinates refined}
    (retained : coordinates.InternalContacts) (face : Fin faces.regulars.length) :
    Mesh.Coordinates.LeafSewing (coordinates.get face) (refined.moves face) :=
  DependentVector.get retained face

namespace InternalContacts

variable {coordinates : Coordinates refined} (contacts : coordinates.InternalContacts)
  (face : Fin faces.regulars.length) (index : Fin (contacts.get face).geometry.pairs.length)
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rat.Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : InverseSources cells savedPolynomial constants ceiling} {current start : Nat}

/-- Read the earlier leaf's actual retained Model at the selected original incoming sheet. -/
@[expose] def firstModel (models : LeafModels coordinates sources current start) (sheet : Fin degree.value) :=
  let position := ((contacts.get face).get index).2.firstPosition sheet
  ((models.get face).get position.1).get position.2.1

/-- Read the later leaf's actual retained Model at its independently transported sheet. -/
@[expose] def lastModel (models : LeafModels coordinates sources current start) (sheet : Fin degree.value) :=
  let position := ((contacts.get face).get index).2.lastPosition sheet
  ((models.get face).get position.1).get position.2.1

/-- The earlier and later face queries both lie in their actual saved whole-leaf Model domains.

The same retained depth pays both leaves in the original cell. The
last query and Model use the sheet transported by the actual seam.
-/
theorem inside (models : LeafModels coordinates sources current start) (ordered : sources.depth ≤ chosenDepth)
    (sheet : Fin degree.value) {time : Rat.Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (queries : ((contacts.get face).get index).2.QueriesAt sheet time unit) :
    (contacts.firstModel face index models sheet).2.val.aligned.domain.2.val.Contains
        (queries.firstQuery.input.sample 0) ∧
      (contacts.lastModel face index models sheet).2.val.aligned.domain.2.val.Contains
        (queries.lastQuery.input.sample 0) :=
  let saved := sources.get face
  let first := contacts.firstModel face index models sheet
  let last := contacts.lastModel face index models sheet
  have budget_eq :
      ((cells.get face).budget.withDepthFloor (cells.get face).comparison.floor |>.withDepthFloor chosenDepth) =
        saved.1.val.withDepthFloor chosenDepth :=
    congrArg (fun value => value.withDepthFloor chosenDepth) saved.1.property.symm
  have later := (sources.selection_le_depth face).trans ordered
  ⟨Mesh.Coordinates.QueryAt.whole_leaf_inside saved.2.2 first.2.val
      (first.2.property.trans_eq first.2.val.radius_eq) budget_eq later _ (queries.firstQuery.input_inside 0),
    Mesh.Coordinates.QueryAt.whole_leaf_inside saved.2.2 last.2.val
      (last.2.property.trans_eq last.2.val.radius_eq) budget_eq later _ (queries.lastQuery.input_inside 0)⟩

end InternalContacts

end PuncturedFaces.CellMeshes.Refinement.Coordinates

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
