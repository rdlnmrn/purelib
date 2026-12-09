module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Corners
public import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
public import Purelib.RootIsolation.Power.Grid.EdgeBank.Frame
public import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
public import Purelib.RootIsolation.Power.Mesh.Exterior.Words
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.RootIsolation.Power.Grid.EdgeBank.Cell
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Data.Fin.Bijection.Path
import Purelib.Polynomial.Geometry.Grid.Walks.Refinement.Paths
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Topology.Chain.PathBoundary

/-! An original ordinary-cell side retains its same grid connection and
corner classifications through the actual uniform fine lookup word.
Negative sides reverse the full word and its original sheet action. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {chosenDepth : Nat} {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace Side

/-- The original corner at the oriented start of one retained cell side. -/
@[expose] def startCorner (refined : Refinement cells chosenDepth)
    (face : Fin faces.regulars.length) (side : GridSide) : refined.Corner :=
  ⟨face, (match side with | .bottom | .left => false | .right | .top => true),
    (match side with | .bottom | .right => false | .top | .left => true)⟩

/-- The original corner at the oriented finish of the same retained side. -/
@[expose] def finishCorner (refined : Refinement cells chosenDepth)
    (face : Fin faces.regulars.length) (side : GridSide) : refined.Corner :=
  ⟨face, (match side with | .bottom | .right => true | .top | .left => false),
    (match side with | .bottom | .left => false | .right | .top => true)⟩

/-- The retained start corner reads the side's identical original coordinate. -/
theorem startCorner_point (refined : Refinement cells chosenDepth)
    (face : Fin faces.regulars.length) (side : GridSide) :
    (startCorner refined face side).point = side.start (faces.regularAt face).cell.box := by
  cases side <;> rfl

/-- The retained finish corner reads the side's identical original coordinate. -/
theorem finishCorner_point (refined : Refinement cells chosenDepth)
    (face : Fin faces.regulars.length) (side : GridSide) :
    (finishCorner refined face side).point = side.finish (faces.regularAt face).cell.box := by
  cases side <;> rfl

/-- Read the same original side connection in its actual positive boundary orientation.

Bottom and right use the retained increasing connection. Top and left
read its inverse, preserving the original connection and both endpoint
frame owners rather than constructing another continuation.
-/
@[expose] def matching (_refined : Refinement cells chosenDepth)
    (face : Fin faces.regulars.length) (side : GridSide) : Fin.Bijection degree.value degree.value :=
  edges.sideMatching (faces.regularAt face).cell (faces.regularAt face).member side

/-- The actual fine side word transports precisely the original grid label through its saved corners.

The positive cases use the original refined-side comparisons. Negative
cases reverse every signed lookup occurrence and use the same original
inverse comparisons, including the endpoint classification maps.
-/
theorem matching_word (refined : Refinement cells chosenDepth)
    (face : Fin faces.regulars.length) (side : GridSide) (sheet : Fin degree.value) :
    (Fin.Bijection.along
      (fun key => EdgeBank.lookup key.1 key.2 (refined.moves face).entries)
      (side.edges chosenDepth (faces.regularAt face).cell.box)).forward
        ((startCorner refined face side).label sheet) =
      (finishCorner refined face side).label ((matching refined face side).forward sheet) := by
  let box := (faces.regularAt face).cell.box
  cases side with
  | bottom =>
      exact ((refined.moves face).along_horizontal chosenDepth box.xLower box.xUpper box.yLower _).trans
        (refined.horizontal_comparison face false sheet)
  | right =>
      exact ((refined.moves face).along_vertical chosenDepth box.xUpper box.yLower box.yUpper _).trans
        (refined.vertical_comparison face true sheet)
  | top =>
      let step := fun key : PreparedBoxBoundary.Edge =>
        EdgeBank.lookup key.1 key.2 (refined.moves face).entries
      let word := PreparedBoxBoundary.horizontalEdges chosenDepth box.xLower box.xUpper box.yUpper
      let fine := Transport.horizontalSubdivision (refined.moves face).horizontal chosenDepth
        box.xLower box.xUpper box.yUpper
      have reversed := Fin.Bijection.along_reverse_map step Prod.swap word
        (fun key _included label =>
          EdgeBank.lookup_opposite key.1 key.2 (refined.moves face).entries label)
        ((startCorner refined face .top).label sheet)
      have same : Fin.Bijection.Same (Fin.Bijection.along step word) fine :=
        fun label => (refined.moves face).along_horizontal chosenDepth box.xLower box.xUpper box.yUpper label
      exact reversed.trans ((Fin.Bijection.Basic.reverse_same same _).trans
        (refined.horizontal_inverse_comparison face true sheet))
  | left =>
      let step := fun key : PreparedBoxBoundary.Edge =>
        EdgeBank.lookup key.1 key.2 (refined.moves face).entries
      let word := PreparedBoxBoundary.verticalEdges chosenDepth box.xLower box.yLower box.yUpper
      let fine := Transport.verticalSubdivision (refined.moves face).vertical chosenDepth
        box.xLower box.yLower box.yUpper
      have reversed := Fin.Bijection.along_reverse_map step Prod.swap word
        (fun key _included label =>
          EdgeBank.lookup_opposite key.1 key.2 (refined.moves face).entries label)
        ((startCorner refined face .left).label sheet)
      have same : Fin.Bijection.Same (Fin.Bijection.along step word) fine :=
        fun label => (refined.moves face).along_vertical chosenDepth box.xLower box.yLower box.yUpper label
      exact reversed.trans ((Fin.Bijection.Basic.reverse_same same _).trans
        (refined.vertical_inverse_comparison face false sheet))

/-- A supplied actual lifted side word joins its same two saved corners at the original grid labels.

The input retains the original located signed entries and lifted edge
cache. Its endpoint proof uses the actual fine sheet fold, then the
original corner comparisons identify that fold with the coarse action.
-/
theorem endpoints (refined : Refinement cells chosenDepth)
    {exteriors : Exteriors refined}
    (face : Fin faces.regulars.length) (side : GridSide) (sheet : Fin degree.value)
    (word : EdgeBank.Exterior.LiftedWord (exteriors.get face)
      (side.edges chosenDepth (faces.regularAt face).cell.box)
      ((startCorner refined face side).label sheet)) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish word.edges
      ((startCorner refined face side).index sheet)
      ((finishCorner refined face side).index ((matching refined face side).forward sheet)) := by
  let first := startCorner refined face side
  let last := finishCorner refined face side
  have path := ((side.edges_endpoints chosenDepth (faces.regularAt face).cell.box).castStart
    (startCorner_point refined face side).symm).castFinish (finishCorner_point refined face side).symm
  have actual := word.endpoints first.point last.point first.member last.member path
  have finish := congrArg ((refined.mesh face).vertices.index last.point last.member)
    (matching_word refined face side sheet)
  exact actual.castFinish finish

end Side

end PuncturedFaces.CellMeshes.Refinement

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
