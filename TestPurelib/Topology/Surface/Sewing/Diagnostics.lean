module
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Winding.Polygon.Coordinate.Homotopy
import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets
import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets.Exterior
import Purelib.Polynomial.Winding.Polygon.Coordinate.Ray.Word
import Purelib.Polynomial.Winding.Polygon.Coordinate.HalfPlane
import Purelib.Polynomial.Winding.Polygon.Coordinate.Arcs
import Purelib.Geometry.Rational.Polygon.Boundary.Offsets
import Purelib.Geometry.Rational.Polygon.Collar.Interpolation
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Linear
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Polynomial.Winding.Polygon.Triangle
import Purelib.Polynomial.Winding.Polygon.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Winding.Polygon.Erase
import Purelib.Polynomial.Winding.Polygon.Arcs
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Remove
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Reversal
import Purelib.Geometry.Rational.Polygon.Ear.Winding
import Purelib.Geometry.Rational.Polygon.Ear.Existence
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Tactic.Ring

import Purelib.Data.List.Permutation
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.Family
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Data.Vector.Remove
import Purelib.Geometry.Rational.Polygon.Ear
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Ear.Triangulation
import Purelib.Geometry.Rational.Polygon.Ear.Filling
import Purelib.Geometry.Rational.Polygon.Ear.Filling.Geometry
import Purelib.Geometry.Rational.Polygon.Ear.Filling.Intersections
import Purelib.Geometry.Rational.Triangulation
import Purelib.Geometry.Rational.Polygon.Ear.Diagonal
import Purelib.Geometry.Rational.Polygon.Ear.Diagonal.Winding
import Purelib.Geometry.Rational.Polygon.Ear.Arc
import Purelib.Geometry.Rational.Polygon.Boundary.Arc
import Purelib.Topology.Polygon.Stokes.VertexWord.Arc
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Geometry.Rational.Polygon.Ear.Winding.Exterior
import Purelib.Geometry.Rational.Polygon.Ear.Winding.Orientation
import Purelib.Geometry.Rational.Polygon.Ear.Corner.Exposed
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Topology.Surface.Sewing.PolygonSewing
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Sewing.SewingForest
import Purelib.Topology.Mesh.Replay.DualReplay

open Purelib

open Purelib.Data.List

open Purelib.Topology.Mesh.Replay
open Purelib.Topology.Mesh

open Purelib.Topology.Mesh.Replay.DualReplay

open Purelib.Topology.Polygon

open Purelib.Topology.Surface.Sewing

open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes

open Purelib.Topology.Surface.Sewing.SewingForest
open _root_.Purelib.Topology.Surface.Sewing renaming SewingForest -> SewingForest

open Purelib.Topology.Surface.Sewing.SewingTree
open _root_.Purelib.Topology.Surface.Sewing renaming SewingTree -> SewingTree

@[expose] public section

/-!
Exact regressions for evidence-bearing sewing and dual-path invalidity.
The checks inspect failure variants and cached locations, not only acceptance
bits. Negative permutation and position proofs are consumed directly.
-/

namespace TestPurelib.Topology.Surface.Sewing.Diagnostics

open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin

open Purelib.Topology.Polygon.Stokes (OrientedTriangle)

/-- The two oriented triangles forming the sewing regression patch. -/
private def faces (index : Fin 2) : Stokes.OrientedTriangle 4 :=
  if index.val = 0 then ⟨0, 1, 2⟩ else ⟨0, 2, 3⟩

/-- Extract the retained invalidity evidence from a certified failed result. -/
private def rejected {Error Value : Type} (result : Except Error Value) (failed : result.isOk = false) : Error := by
  cases result with
  | error invalid => exact invalid
  | ok value => cases failed

/-- Test the evidence of a failed result, returning false for success. -/
private def rejectsWith {Error Value : Type} (result : Except Error Value) (test : Error → Bool) : Bool :=
  match result with
  | .error invalid => test invalid
  | .ok _ => false

/-- The rejected boundary position supplies its out-of-bounds inequality. -/
example : (faces 0).boundary.length ≤ 3 :=
  (rejected (BoundarySplit.checkAt (faces 0).boundary 3) (by decide)).outOfBounds

/-- The accepted boundary split retains the requested prefix length. -/
example : ((BoundarySplit.checkAt (faces 0).boundary 2).toOption.get (by decide)).split.before.length = 2 :=
  ((BoundarySplit.checkAt (faces 0).boundary 2).toOption.get (by decide)).position_eq

/-- Duplicate entries produce direct evidence that the lists are not permutations. -/
example : ¬ List.Perm ([0, 0] : List Nat) [0, 1] :=
  (rejected (Permutation.certify ([0, 0] : List Nat) [0, 1]) (by decide)).notPerm

/-- Different list lengths produce direct non-permutation evidence. -/
example : ¬ List.Perm ([0] : List Nat) [0, 1] :=
  (rejected (Permutation.certify ([0] : List Nat) [0, 1]) (by decide)).notPerm

/-- Permutation rejection retains the unmatched final entry. -/
example : rejectsWith (Permutation.certify ([0, 0] : List Nat) [0, 1])
    (fun invalid => match invalid with
      | .matched _ _ _ remaining _ (.missing _ _ _ _) => remaining == [1]
      | _ => false) = true := by decide

/-- The first triangle as an unsown certified patch. -/
private def first := SewnPatch.triangle faces 0
/-- The second triangle as an unsown certified patch. -/
private def second := SewnPatch.triangle faces 1

/-- Sewing rejects an out-of-bounds position in the first patch. -/
example : rejectsWith (SewingTree.SewnPatch.checkSew first second 3 0)
    (fun invalid => match invalid with | .firstPosition _ => true | _ => false) = true := by decide

/-- A second-position rejection retains the valid first split. -/
example : rejectsWith (SewingTree.SewnPatch.checkSew first second 2 3)
    (fun invalid => match invalid with
      | .secondPosition cached _ => cached.split.before.length == 2
      | _ => false) = true := by decide

/-- Orientation rejection retains both selected edge endpoints. -/
example : rejectsWith (SewingTree.SewnPatch.checkSew first second 0 0)
    (fun invalid => match invalid with
      | .orientation cachedFirst cachedSecond _ =>
          cachedFirst.split.edge.start.val == 0 && cachedSecond.split.edge.finish.val == 2
      | _ => false) = true := by decide

/-- The two-leaf sewing tree with incompatible selected edge orientations. -/
private def badTree : Topology.Surface.Sewing.SewingTree 2 := .join (.leaf 0) (.leaf 1) 0 0
/-- The two-leaf sewing tree joining the oppositely oriented common edge. -/
private def goodTree : Topology.Surface.Sewing.SewingTree 2 := .join (.leaf 0) (.leaf 1) 2 0

/-- Successful replay preserves the exact original sewing tree. -/
example : ((SewingTree.SewnPatch.replay faces goodTree).toOption.get (by decide)).patch.tree =
  goodTree :=
  ((SewingTree.SewnPatch.replay faces goodTree).toOption.get (by decide)).tree_eq

/-- A failed left subtree is reported at node path [0]. -/
example : (rejected (SewingTree.SewnPatch.replay faces (.join badTree (.leaf 0) 0
  0)) (by decide)).nodePath = [0] := by decide
/-- A failed right subtree is reported at node path [1]. -/
example : (rejected (SewingTree.SewnPatch.replay faces (.join (.leaf 0) badTree 0
  0)) (by decide)).nodePath = [1] := by decide

/-- Forest replay failure retains its successful prefix and failed node path. -/
example : rejectsWith (SewingForest.checkTrees faces [.leaf 0, badTree])
    (fun invalid => match invalid with
      | .replay report => report.before.length == 1 && report.after.isEmpty && report.invalid.nodePath.isEmpty
      | _ => false) = true := by decide

/-- Incomplete face coverage retains the single checked patch. -/
example : rejectsWith (SewingForest.checkTrees faces [.leaf 0])
    (fun invalid => match invalid with | .coverage checked _ => checked.patches.length == 1 | _ => false) = true := by
      decide

/-- Duplicated face coverage retains all three checked patches. -/
example : rejectsWith (SewingForest.checkTrees faces [.leaf 0, .leaf 1, .leaf 0])
    (fun invalid => match invalid with | .coverage checked _ => checked.patches.length == 3 | _ => false) = true := by
      decide

/-- A nonmaximal forest retains its two separate checked patches. -/
example : rejectsWith (SewingForest.checkTrees faces [.leaf 0, .leaf 1])
    (fun invalid => match invalid with | .nonmaximal checked _ => checked.patches.length == 2 | _ => false) = true := by
      decide

/-- Dual replay rejects an invalid first edge position. -/
example : rejectsWith (DualWalk.replay faces 0 1 [⟨1, 3, 0⟩])
    (fun invalid => match invalid with | .firstPosition .. => true | _ => false) = true := by decide

/-- Dual replay rejects an invalid next position while retaining the first split. -/
example : rejectsWith (DualWalk.replay faces 0 1 [⟨1, 2, 3⟩])
    (fun invalid => match invalid with
      | .nextPosition _ _ cached _ => cached.split.before.length == 2
      | _ => false) = true := by decide

/-- Dual replay rejects inconsistent edge orientation. -/
example : rejectsWith (DualWalk.replay faces 0 1 [⟨1, 0, 0⟩])
    (fun invalid => match invalid with | .orientation .. => true | _ => false) = true := by decide

/-- A terminal endpoint mismatch is reported at offset one. -/
example : (rejected (DualWalk.replay faces 0 0 [⟨1, 2, 0⟩]) (by decide)).offset = 1 := by decide

/-- The terminal endpoint mismatch retains the preceding successful dual step. -/
example : rejectsWith (DualWalk.replay faces 0 0 [⟨1, 2, 0⟩])
    (fun invalid => match invalid with | .tail _ _ _ _ _ (.endpoint _) => true | _ => false) = true := by decide

/-- Empty dual paths to both faces, including the unreachable second face. -/
private def badPaths : Data.Vector (List (DualReplay.DualStep 2)) 2 :=
  .cons [] (.cons [] .nil)

/-- The failed dual connection identifies the second face. -/
example : (rejected (DualConnection.checkPaths faces 0 badPaths) (by
  decide)).index.val = 1 := by decide
/-- The failed dual connection retains the checked first face as its exact prefix. -/
example : ((rejected (DualConnection.checkPaths faces 0 badPaths) (by
  decide)).checkedPrefix.map
    (fun checked => checked.1.val)) = [0] := by decide

section

open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat

/-- The retained first triangle of a concave five-corner polygon. -/
private def concaveBase : Triangulation 5 1 := Triangulation.triangle ⟨0, 1, 3⟩

/-- The original boundary occurrence that admits the next concave-polygon corner. -/
private def concaveFirstSplit : BoundarySplit concaveBase.boundary :=
  ⟨[⟨0, 1⟩], ⟨1, 3⟩, [⟨3, 0⟩], by
    rewrite [concaveBase, Triangulation.triangle_boundary]
    rfl⟩

/-- The retained two-face filling before the final concave-polygon corner is restored. -/
private def concaveFirst : Triangulation 5 2 := concaveBase.insertCorner concaveFirstSplit 2

/-- The final original edge occurrence is selected without changing the preceding three sides. -/
private def concaveLastSplit : BoundarySplit concaveFirst.boundary :=
  ⟨[⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩], ⟨3, 0⟩, [], by
    rewrite [concaveFirst, Triangulation.insertCorner_boundary]
    rfl⟩

/-- Three retained triangles fill the displayed concave polygon in its original vertex bank. -/
private def concaveMesh : Triangulation 5 3 := concaveFirst.insertCorner concaveLastSplit 4

/-- Both insertions preserve the exact anchored five-edge boundary order. -/
private theorem concave_boundary :
    concaveMesh.boundary = [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨3, 4⟩, ⟨4, 0⟩] := by
  rewrite [concaveMesh, Triangulation.insertCorner_boundary]
  rfl

/-- The two selected original diagonals remain in their exact newest-first internal order. -/
private theorem concave_internal : concaveMesh.internalEdges = [⟨3, 0⟩, ⟨1, 3⟩] := by
  have first := Triangulation.insertCorner_internalEdges concaveFirst concaveLastSplit 4
  have last := Triangulation.insertCorner_internalEdges concaveBase concaveFirstSplit 2
  have base := Triangulation.triangle_internalEdges (⟨0, 1, 3⟩ : OrientedTriangle 5)
  exact first.trans (congrArg (List.cons concaveLastSplit.edge)
    (last.trans (congrArg (List.cons concaveFirstSplit.edge) base)))

/-- Actual retained faces read the two added ears followed by the unchanged original triangle. -/
private theorem concave_faces : concaveMesh.faces 0 = ⟨0, 3, 4⟩ ∧
    concaveMesh.faces 1 = ⟨3, 1, 2⟩ ∧ concaveMesh.faces 2 = ⟨0, 1, 3⟩ :=
  ⟨Triangulation.insertCorner_zero _ _ _,
    (Triangulation.insertCorner_succ _ _ _ (0 : Fin 2)).trans
      (Triangulation.insertCorner_zero _ _ _),
    (Triangulation.insertCorner_succ _ _ _ (1 : Fin 2)).trans
      ((Triangulation.insertCorner_succ _ _ _ (0 : Fin 1)).trans
        (Triangulation.triangle_faces _ _))⟩

/-- The same five indexed coordinates include an inward corner at the original index three. -/
private def concaveCoordinates (index : Fin 5) : Canonical :=
  if index.val = 0 then ⟨0, 0⟩ else if index.val = 1 then ⟨3, 0⟩ else
    if index.val = 2 then ⟨3, 3⟩ else if index.val = 3 then ⟨1, 1⟩ else ⟨0, 3⟩

/-- Every actual face in the concave filling has strictly positive coordinate determinant. -/
private theorem concave_positive (index : Fin 3) :
    let face := concaveMesh.faces index
    let first := concaveCoordinates face.first
    let second := concaveCoordinates face.second
    let third := concaveCoordinates face.third
    (0 : Fraction.Rational) <
      (second.re - first.re) * (third.im - first.im) - (second.im - first.im) * (third.re - first.re) := by
  have cases : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide
  rcases cases index with rfl | rfl | rfl
  · rewrite [concave_faces.1]
    decide
  · rewrite [concave_faces.2.1]
    decide
  · rewrite [concave_faces.2.2]
    decide

/-- A naive first-vertex fan has a zero-area triangle in the same concave polygon. -/
private theorem concave_fan_degenerate :
    (concaveCoordinates 2).re * (concaveCoordinates 3).im -
      (concaveCoordinates 2).im * (concaveCoordinates 3).re = 0 := by decide

/-- The original middle boundary corner of the four-vertex fixture lies on a straight side. -/
private def collinearCoordinates (index : Fin 4) : Canonical :=
  if index.val = 0 then ⟨0, 0⟩ else if index.val = 1 then ⟨2, 0⟩ else
    if index.val = 2 then ⟨4, 0⟩ else ⟨0, 4⟩

/-- The first retained triangle includes the original straight-side corner. -/
private def collinearBase : Triangulation 4 1 := Triangulation.triangle ⟨0, 1, 3⟩

/-- Reinsertion selects the diagonal from the retained straight-side corner. -/
private def collinearSplit : BoundarySplit collinearBase.boundary :=
  ⟨[⟨0, 1⟩], ⟨1, 3⟩, [⟨3, 0⟩], by
    rewrite [collinearBase, Triangulation.triangle_boundary]
    rfl⟩

/-- Two positive triangles retain every original boundary vertex, including the straight-side corner. -/
private def collinearMesh : Triangulation 4 2 := collinearBase.insertCorner collinearSplit 2

/-- The original four-edge boundary remains in its exact anchored order. -/
private theorem collinear_boundary : collinearMesh.boundary = [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨3, 0⟩] := by
  rewrite [collinearMesh, Triangulation.insertCorner_boundary]
  rfl

/-- Both retained faces keep their original bounded coordinate triples. -/
private theorem collinear_faces : collinearMesh.faces 0 = ⟨3, 1, 2⟩ ∧ collinearMesh.faces 1 = ⟨0, 1, 3⟩ :=
  ⟨Triangulation.insertCorner_zero _ _ _,
    (Triangulation.insertCorner_succ _ _ _ (0 : Fin 1)).trans (Triangulation.triangle_faces _ _)⟩

/-- The filling has positive actual face areas despite its consecutive collinear boundary vertices. -/
private theorem collinear_positive (index : Fin 2) :
    let face := collinearMesh.faces index
    let first := collinearCoordinates face.first
    let second := collinearCoordinates face.second
    let third := collinearCoordinates face.third
    (0 : Fraction.Rational) <
      (second.re - first.re) * (third.im - first.im) - (second.im - first.im) * (third.re - first.re) := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  · rewrite [collinear_faces.1]
    decide
  · rewrite [collinear_faces.2]
    decide

/-- Consecutive original vertices on the straight boundary side have exactly zero determinant. -/
private theorem collinear_boundary_turn :
    (collinearCoordinates 1).re * (collinearCoordinates 2).im -
      (collinearCoordinates 1).im * (collinearCoordinates 2).re = 0 := by decide

open Purelib.Geometry.Rational.Polygon
open Purelib.Data.Vector (DependentVector)

/-- Read only the actual selected bounded position from a cached geometric search. -/
private def selectedPosition {count active : Nat} {coordinates : Fin count → Canonical}
    {vertices : Data.Vector (Fin count) active}
    (result : (entries : Ear.Attempts coordinates vertices) × DependentVector.Selection entries) : Option Nat :=
  match result.2 with
  | .inl selected => some selected.1.val
  | .inr _ => none

/-- Read the original blocking occurrence retained by a rejected positive corner. -/
private def blockedVertex {count active : Nat} {coordinates : Fin count → Canonical}
    {vertices : Data.Vector (Fin count) active} {position : Fin active}
    (result : PSum (Ear.Candidate coordinates vertices position) (Ear.Obstruction coordinates vertices position)) :
    Option Nat :=
  match result with
  | .inr (.vertex _ _ blocked) => some blocked.1.val
  | _ => none

/-- Read the actual nonpositive determinant retained by an orientation rejection. -/
private def rejectedArea {count active : Nat} {coordinates : Fin count → Canonical}
    {vertices : Data.Vector (Fin count) active} {position : Fin active}
    (result : PSum (Ear.Candidate coordinates vertices position) (Ear.Obstruction coordinates vertices position)) :
    Option Fraction.Rational :=
  match result with
  | .inr (.orientation corner _) => some corner.area
  | _ => none

/-- All original concave-polygon labels remain in their same active order. -/
private def concaveWord : Data.Vector (Fin 5) 5 := Data.Vector.Basic.vectorOfFn fun index => index

/-- Compute candidate certificates from the original concave coordinates and retained word without a supplied ear. -/
private def concaveEarSearch := Ear.search 5 concaveCoordinates concaveWord

/-- The actual finite scan skips the blocked first two corners and selects original occurrence two. -/
private theorem concave_ear_selected : selectedPosition concaveEarSearch = some 2 := by decide

/-- The first rejected corner retains the original interior obstruction at occurrence three. -/
private theorem concave_first_obstruction : blockedVertex (concaveEarSearch.1.get 0) = some 3 := by decide

/-- The second rejected corner also retains occurrence three, including its closed-side contact. -/
private theorem concave_second_obstruction : blockedVertex (concaveEarSearch.1.get 1) = some 3 := by decide

/-- All original straight-side polygon labels retain their same active order. -/
private def collinearWord : Data.Vector (Fin 4) 4 := Data.Vector.Basic.vectorOfFn fun index => index

/-- Compute the full original straight-side polygon's candidate bank from its retained coordinates. -/
private def collinearEarSearch := Ear.search 4 collinearCoordinates collinearWord

/-- A positive original corner is selected despite the separate consecutive collinear occurrence. -/
private theorem collinear_ear_selected : selectedPosition collinearEarSearch = some 0 := by decide

/-- The collinear middle occurrence retains its actual zero-area orientation obstruction. -/
private theorem collinear_orientation_obstruction : rejectedArea (collinearEarSearch.1.get 1) = some 0 := by decide

/-- The original straight-side labels alone form a three-occurrence active word in the same four-vertex bank. -/
private def straightWord : Data.Vector (Fin 4) 3 := .cons 0 (.cons 1 (.cons 2 .nil))

/-- Exhaust the same finite criterion on the retained straight-side subword without replacing its coordinate owner. -/
private def straightEarSearch := Ear.search 3 collinearCoordinates straightWord

/-- The degenerate active word returns finite exhaustion, while its full original polygon above has a candidate. -/
private theorem straight_ear_exhausted : selectedPosition straightEarSearch = none := by decide

/-- Every original position in the exhausted subword retains its computed zero-area rejection. -/
private theorem straight_obstructions (index : Fin 3) : rejectedArea (straightEarSearch.1.get index) = some 0 := by
  have cases : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide
  rcases cases index with rfl | rfl | rfl <;> decide

open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Read inverse affine parameters directly from the same retained corner area and blocking-point side caches. -/
private def blockingParameters {count active : Nat} {coordinates : Fin count → Canonical}
    {vertices : Data.Vector (Fin count) active} {position : Fin active}
    (result : PSum (Ear.Candidate coordinates vertices position) (Ear.Obstruction coordinates vertices position)) :
    Option (Fraction.Rational × Fraction.Rational) :=
  match result with
  | .inr (.vertex corner _ blocked) =>
      some (Triangle.parameters
        corner.area blocked.2.val.val.1 blocked.2.val.val.2.2)
  | _ => none

/-- The original interior blocking point has its exact two unit parameters from the actual stored readings. -/
private theorem concave_first_blocking_parameters :
    blockingParameters (concaveEarSearch.1.get 0) = some (2 / 3, 1 / 2) := by decide

/-- A blocked point on a closed side retains the endpoint value of its inner parameter. -/
private theorem concave_second_blocking_parameters :
    blockingParameters (concaveEarSearch.1.get 1) = some (1 / 3, 1) := by decide

/-- A translated positive triangle retains its original exact rational vertices. -/
private def inverseTriangle : CoordinateTriangle :=
  ⟨⟨2, 3⟩, ⟨6, 3⟩, ⟨2, 7⟩⟩

/-- Read both affine inverse parameters from this same triangle's actual point-side scalars. -/
private def inverseParameters (point : Canonical) : Fraction.Rational × Fraction.Rational :=
  Triangle.parameters (Triangle.determinant inverseTriangle.first inverseTriangle.second inverseTriangle.third)
    (Triangle.determinant inverseTriangle.first inverseTriangle.second point)
    (Triangle.determinant inverseTriangle.third inverseTriangle.first point)

/-- The first vertex has canonical zero parameters despite its vanishing combined side weight. -/
private theorem inverse_first_parameters : inverseParameters inverseTriangle.first = (0, 0) := by decide

/-- The opposite closed side has unit outer parameter and the exact retained side midpoint. -/
private theorem inverse_opposite_side_parameters : inverseParameters ⟨4, 5⟩ = (1, 1 / 2) := by decide

/-- A strict interior point has the same exact two parameters after translation and scaling. -/
private theorem inverse_interior_parameters : inverseParameters ⟨3, 4⟩ = (1 / 2, 1 / 2) := by decide

/-- Keep the actual selected original bounded position; the fallback is used only for a rejected finite test fixture. -/
private def acceptedPosition {count active : Nat} {coordinates : Fin count → Canonical}
    {vertices : Data.Vector (Fin count) active} (fallback : Fin active)
    (result : (entries : Ear.Attempts coordinates vertices) × DependentVector.Selection entries) : Fin active :=
  match result.2 with
  | .inl selected => selected.1
  | .inr _ => fallback

/-- The first computed concave corner retains its original bounded occurrence. -/
private def concaveFirstCut : Fin 5 := acceptedPosition 0 concaveEarSearch

/-- Delete that actual occurrence without renumbering any original vertex label. -/
private def concaveReducedWord := Data.Vector.Remove.erase concaveWord concaveFirstCut

/-- The reduced original word computes its own next complete corner-attempt bank. -/
private def concaveReducedSearch := Ear.search 4 concaveCoordinates concaveReducedWord

/-- The next selected corner belongs to the same reduced word and original coordinate bank. -/
private def concaveSecondCut : Fin 4 := acceptedPosition 0 concaveReducedSearch

/-- The second actual scan selects the retained reduced occurrence one. -/
private theorem concave_reduced_selected : selectedPosition concaveReducedSearch = some 1 := by decide

/-- Two computed deletions retain three original concave-polygon labels in their same cyclic order. -/
private def concaveTerminalWord := Data.Vector.Remove.erase concaveReducedWord concaveSecondCut

/-- The terminal face uses exactly those three remaining original labels. -/
private def concaveTerminalMesh : Triangulation 5 1 :=
  Triangulation.triangle ⟨concaveTerminalWord 0, concaveTerminalWord 1, concaveTerminalWord 2⟩

/-- Reconstruct the second actual clipped corner using its computed chord, with no supplied boundary split. -/
private def concaveReducedMesh : Triangulation 5 2 :=
  Stokes.VertexWord.reinsert concaveReducedWord concaveSecondCut concaveTerminalMesh
    (Stokes.VertexWord.boundary_three concaveTerminalWord)

/-- Reconstruct the first actual clipped corner in the same original concave-polygon vertex bank. -/
private def concaveComputedMesh : Triangulation 5 3 :=
  Stokes.VertexWord.reinsert concaveWord concaveFirstCut concaveReducedMesh
    (Stokes.VertexWord.reinsert_boundary concaveReducedWord concaveSecondCut concaveTerminalMesh _)

/-- The actual two-step reconstruction retains the complete original anchored five-edge boundary. -/
private theorem concave_computed_boundary :
    concaveComputedMesh.boundary = [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨3, 4⟩, ⟨4, 0⟩] := by
  exact (Stokes.VertexWord.reinsert_boundary concaveWord concaveFirstCut concaveReducedMesh
    (Stokes.VertexWord.reinsert_boundary concaveReducedWord concaveSecondCut concaveTerminalMesh
      (Stokes.VertexWord.boundary_three concaveTerminalWord))).trans rfl

/-- Every computed face has positive signed area at its same original retained coordinates. -/
private theorem concave_computed_positive (index : Fin 3) :
    0 < Triangle.determinant (concaveCoordinates (concaveComputedMesh.faces index).first)
      (concaveCoordinates (concaveComputedMesh.faces index).second)
      (concaveCoordinates (concaveComputedMesh.faces index).third) := by
  have cases : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide
  rcases cases index with rfl | rfl | rfl <;> decide

/-- The straight-side polygon's selected anchor retains its actual original bounded position. -/
private def collinearCut : Fin 4 := acceptedPosition 0 collinearEarSearch

/-- Deleting the selected anchor keeps the same remaining original labels and changes only the cycle's start. -/
private def collinearTerminalWord := Data.Vector.Remove.erase collinearWord collinearCut

/-- The terminal straight-side face retains its three surviving original labels. -/
private def collinearTerminalMesh : Triangulation 4 1 :=
  Triangulation.triangle ⟨collinearTerminalWord 0, collinearTerminalWord 1, collinearTerminalWord 2⟩

/-- Computed anchor reinsertion restores the original cycle through its final clipped chord. -/
private def collinearComputedMesh : Triangulation 4 2 :=
  Stokes.VertexWord.reinsert collinearWord collinearCut collinearTerminalMesh
    (Stokes.VertexWord.boundary_three collinearTerminalWord)

/-- Anchor deletion and reinsertion recover the original anchored boundary rather than its cyclic rotation. -/
private theorem collinear_computed_boundary :
    collinearComputedMesh.boundary = [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨3, 0⟩] := by
  exact (Stokes.VertexWord.reinsert_boundary collinearWord collinearCut collinearTerminalMesh
    (Stokes.VertexWord.boundary_three collinearTerminalWord)).trans rfl

/-- Both computed faces retain positive areas while the original straight-side boundary corner survives. -/
private theorem collinear_computed_positive (index : Fin 2) :
    0 < Triangle.determinant (collinearCoordinates (collinearComputedMesh.faces index).first)
      (collinearCoordinates (collinearComputedMesh.faces index).second)
      (collinearCoordinates (collinearComputedMesh.faces index).third) := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl <;> decide

/-- Extract the exact original selected candidate cache after a finite search has actually succeeded. -/
private def acceptedCandidate {count active : Nat} {coordinates : Fin count → Canonical}
    {vertices : Data.Vector (Fin count) active} (fallback : Fin active)
    (result : (entries : Ear.Attempts coordinates vertices) × DependentVector.Selection entries)
    (success : selectedPosition result ≠ none) :
    Ear.Candidate coordinates vertices (acceptedPosition fallback result) := by
  rcases result with ⟨entries, selected⟩
  cases selected with
  | inl selected => exact selected.2.val
  | inr rejected => exact (success rfl).elim

/-- Both actual concave corner caches preserve every reconstructed face's orientation through the original mesh chain.

The only closed scalar check is the terminal triangle. Both inserted-face
orientations use their original selected candidate areas and the general
reconstruction law, without a supplied new-face orientation certificate.
-/
private theorem concave_candidate_positive (index : Fin 3) :
    0 < Triangle.determinant (concaveCoordinates (concaveComputedMesh.faces index).first)
      (concaveCoordinates (concaveComputedMesh.faces index).second)
      (concaveCoordinates (concaveComputedMesh.faces index).third) := by
  let first := acceptedCandidate 0 concaveEarSearch (by
    rewrite [concave_ear_selected]
    intro same
    cases same)
  let second := acceptedCandidate 0 concaveReducedSearch (by
    rewrite [concave_reduced_selected]
    intro same
    cases same)
  have terminal : ∀ index, 0 < Triangle.determinant (concaveCoordinates (concaveTerminalMesh.faces index).first)
      (concaveCoordinates (concaveTerminalMesh.faces index).second)
      (concaveCoordinates (concaveTerminalMesh.faces index).third) := by
    intro index
    have single : ∀ index : Fin 1, index = 0 := by decide
    cases single index
    decide
  have reduced := second.reinsert_positive concaveTerminalMesh
    (Stokes.VertexWord.boundary_three concaveTerminalWord) terminal
  exact first.reinsert_positive concaveReducedMesh
    (Stokes.VertexWord.reinsert_boundary concaveReducedWord concaveSecondCut concaveTerminalMesh _) reduced index

/-- The actual selected anchor's cache proves positive reconstruction despite the original collinear boundary corner.

The inserted face reads the same original cached area. The surviving face
uses only the terminal triangle, with the same four-vertex coordinate owner
and original three retained labels.
-/
private theorem collinear_candidate_positive (index : Fin 2) :
    0 < Triangle.determinant (collinearCoordinates (collinearComputedMesh.faces index).first)
      (collinearCoordinates (collinearComputedMesh.faces index).second)
      (collinearCoordinates (collinearComputedMesh.faces index).third) := by
  let selected := acceptedCandidate 0 collinearEarSearch (by
    rewrite [collinear_ear_selected]
    intro same
    cases same)
  have terminal : ∀ index, 0 < Triangle.determinant (collinearCoordinates (collinearTerminalMesh.faces index).first)
      (collinearCoordinates (collinearTerminalMesh.faces index).second)
      (collinearCoordinates (collinearTerminalMesh.faces index).third) := by
    intro index
    have single : ∀ index : Fin 1, index = 0 := by decide
    cases single index
    decide
  exact selected.reinsert_positive collinearTerminalMesh (Stokes.VertexWord.boundary_three collinearTerminalWord)
    terminal index

/-- Read only success, actual clipping depth and the stopped unspent budget from a retained filling outcome. -/
private def fillingSummary {count remaining : Nat} {coordinates : Fin count → Canonical}
    {vertices : Data.Vector (Fin count) (remaining + 3)} (result : Ear.Filling.Result coordinates vertices) :
    Bool × Nat × Nat :=
  match result with
  | .inl success => (true, success.2.depth, 0)
  | .inr stopped => (false, stopped.depth, stopped.unspent)

/-- Read the ordered original labels actually deleted along the same retained execution. -/
private def cutLabels {count : Nat} {coordinates : Fin count → Canonical} : {remaining : Nat} →
    {vertices : Data.Vector (Fin count) (remaining + 3)} →
      {result : Option (Ear.Filling.Certificate coordinates vertices)} →
        Ear.Filling.Trace coordinates vertices result → List Nat
  | _, _, _, .exhausted _ _ _ _ _ => []
  | _, _, _, .terminal _ _ _ _ _ _ => []
  | _, _, _, .reinsert _ step _ child _ _ => (step.vertices step.selected.1).val :: cutLabels child
  | _, _, _, .halted _ step child => (step.vertices step.selected.1).val :: cutLabels child

/-- Read the actual ordered cuts from either typed filling outcome without replaying its search. -/
private def fillingCuts {count remaining : Nat} {coordinates : Fin count → Canonical}
    {vertices : Data.Vector (Fin count) (remaining + 3)} (result : Ear.Filling.Result coordinates vertices) :
    List Nat :=
  match result with
  | .inl success => cutLabels success.2
  | .inr stopped => cutLabels stopped

/-- Read the exact original boundary stored by a successful finite filling. -/
private def fillingBoundary {count remaining : Nat} {coordinates : Fin count → Canonical}
    {vertices : Data.Vector (Fin count) (remaining + 3)} (result : Ear.Filling.Result coordinates vertices) :
    Option (List (Stokes.OrientedEdge count)) :=
  match result with
  | .inl success => some success.1.val.boundary
  | .inr _ => none

/-- The original concave root bank is reused while the recursive worker prepares only its genuinely new child words. -/
private def concaveFilling := Ear.Filling.fromPrepared 2 concaveCoordinates concaveWord ⟨concaveEarSearch, rfl⟩

/-- The same original concave word fills successfully after its actual two deletions. -/
private theorem concave_filling_summary : fillingSummary concaveFilling = (true, 2, 0) := by decide

/-- The generic worker retains the actual original deleted labels in their execution order. -/
private theorem concave_filling_cuts : fillingCuts concaveFilling = [2, 1] := by decide

/-- The generic recursive output stores the exact original anchored concave boundary. -/
private theorem concave_filling_boundary : fillingBoundary concaveFilling =
    some [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨3, 4⟩, ⟨4, 0⟩] := by decide

/-- The original straight-side root search also enters the same worker without a new classification. -/
private def collinearFilling := Ear.Filling.fromPrepared 1 collinearCoordinates collinearWord ⟨collinearEarSearch, rfl⟩

/-- Generic anchor deletion returns a positive two-face certificate with one retained cut. -/
private theorem collinear_filling_summary : fillingSummary collinearFilling = (true, 1, 0) := by decide

/-- The original anchor label is retained as the actual deleted occurrence. -/
private theorem collinear_filling_cuts : fillingCuts collinearFilling = [0] := by decide

/-- The generic anchor reconstruction restores the original boundary, including its collinear occurrence. -/
private theorem collinear_filling_boundary : fillingBoundary collinearFilling =
    some [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨3, 0⟩] := by decide

/-- The existing degenerate three-label word retains its original complete exhausted search. -/
private def straightFilling := Ear.Filling.fromPrepared 0 collinearCoordinates straightWord ⟨straightEarSearch, rfl⟩

/-- A rejected terminal word retains finite exhaustion without inventing a successful mesh. -/
private theorem straight_filling_summary : fillingSummary straightFilling = (false, 0, 0) := by decide

/-- A crossing original quadrilateral has a positive first candidate followed by a negative terminal triangle. -/
private def crossingCoordinates (index : Fin 4) : Canonical :=
  if index.val = 0 then ⟨0, 0⟩ else if index.val = 1 then ⟨3, 0⟩ else
    if index.val = 2 then ⟨0, 3⟩ else ⟨4, 4⟩

/-- The automatic entry point computes this original request's banks and preserves its actual halted history. -/
private def crossingFilling := Ear.Filling.prepare 1 crossingCoordinates collinearWord

/-- Child exhaustion retains the actual preceding accepted deletion and complete finite budget accounting. -/
private theorem crossing_filling_summary : fillingSummary crossingFilling = (false, 1, 0) := by decide

/-- The halted attempt retains its original selected anchor label. -/
private theorem crossing_filling_cuts : fillingCuts crossingFilling = [0] := by decide

/-- Read the original first three labels of the same actual word where the finite worker stopped. -/
private def stoppedLabels {count : Nat} {coordinates : Fin count → Canonical} : {remaining : Nat} →
    {vertices : Data.Vector (Fin count) (remaining + 3)} →
      Ear.Filling.Inconclusive coordinates vertices → Nat × Nat × Nat
  | _, _, .exhausted _ vertices _ _ _ => ((vertices 0).val, (vertices 1).val, (vertices 2).val)
  | _, _, .halted _ _ child => stoppedLabels child

/-- Read the actual cached nonpositive area of the first obstruction at the retained stopping word. -/
private def stoppedArea {count : Nat} {coordinates : Fin count → Canonical} : {remaining : Nat} →
    {vertices : Data.Vector (Fin count) (remaining + 3)} → Ear.Filling.Inconclusive coordinates vertices →
      Option Fraction.Rational
  | _, _, .exhausted _ _ _ rejections _ =>
      match rejections.val.get 0 with
      | .orientation corner _ => some corner.area
      | .vertex _ _ _ => none
  | _, _, .halted _ _ child => stoppedArea child

/-- Read only the actual finite stopping observations from an inconclusive outcome. -/
private def fillingStop {count remaining : Nat} {coordinates : Fin count → Canonical}
    {vertices : Data.Vector (Fin count) (remaining + 3)} (result : Ear.Filling.Result coordinates vertices) :
    Option ((Nat × Nat × Nat) × Option Fraction.Rational) :=
  match result with
  | .inl _ => none
  | .inr stopped => some (stoppedLabels stopped, stoppedArea stopped)

/-- The child failure retains the exact surviving original labels and their actual cached negative area. -/
private theorem crossing_filling_stop : fillingStop crossingFilling = some ((1, 2, 3), some (-15)) := by decide

/-- The root failure retains its same original degenerate labels and cached zero-area obstruction. -/
private theorem straight_filling_stop : fillingStop straightFilling = some ((0, 1, 2), some 0) := by decide

/-- A transverse segment crosses the original sloping triangle side at an interior parameter.

Both endpoints are outside the retained triangle. Its horizontal trace
cannot meet the horizontal first side, so the general crossing witness
must lie on the original middle side.
-/
private theorem transverse_triangle_crossing :
    ∃ time sideTime : Fraction.Rational, (0 < time ∧ time < 1) ∧ (0 ≤ sideTime ∧ sideTime ≤ 1) ∧
      line (concaveCoordinates 1) (concaveCoordinates 4 - concaveCoordinates 1) sideTime =
        line (⟨-1, 1⟩ : Canonical) (⟨4, 1⟩ - ⟨-1, 1⟩) time := by
  have sourceOutside := Triangle.not_contains_of_negative_side
    (concaveCoordinates 0) (concaveCoordinates 1) (concaveCoordinates 4) ⟨-1, 1⟩ (by decide) 2 (by decide)
  have finishOutside := Triangle.not_contains_of_negative_side
    (concaveCoordinates 0) (concaveCoordinates 1) (concaveCoordinates 4) ⟨4, 1⟩ (by decide) 1 (by decide)
  obtain ⟨time, interior, crossings⟩ := Triangle.segment_meets_first_or_middleSide
    (concaveCoordinates 0) (concaveCoordinates 1) (concaveCoordinates 4) ⟨-1, 1⟩ ⟨4, 1⟩ (by decide)
    sourceOutside finishOutside (time := 1 / 5) (by decide)
    (Triangle.contains_of_determinants_nonnegative _ _ _ _ (by decide) (by decide) (by decide) (by decide))
  rcases crossings with ⟨sideTime, unit, same⟩ | ⟨sideTime, unit, same⟩
  · have firstHeight : (line (concaveCoordinates 0) (concaveCoordinates 1 - concaveCoordinates 0) sideTime).im =
        (0 : Fraction.Rational) := by
      simp only [-eq_self, -iff_self, line, Basic.add_im, Basic.mul_im,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im, Basic.sub_re, Basic.sub_im]
      change (0 : Fraction.Rational) + (sideTime * (0 - 0) + 0 * (3 - 0)) = 0
      ring1
    have secondHeight : (line (⟨-1, 1⟩ : Canonical) (⟨4, 1⟩ - ⟨-1, 1⟩) time).im =
        (1 : Fraction.Rational) := by
      simp only [-eq_self, -iff_self, line, Basic.add_im, Basic.mul_im,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im, Basic.sub_re, Basic.sub_im]
      ring1
    exact False.elim ((by decide : (0 : Fraction.Rational) ≠ 1)
      ((firstHeight.symm.trans (congrArg (fun value : Canonical => value.im) same)).trans secondHeight))
  · exact ⟨time, sideTime, interior, unit, same⟩

/-- A segment on the closing side's supporting line still meets an original incident side in its interior.

The supplied diagonal meeting is the original first vertex. The strict
returned parameter excludes both outside endpoints even in this collinear
and vertex-contact case.
-/
private theorem collinear_triangle_crossing :
    ∃ time : Fraction.Rational, (0 < time ∧ time < 1) ∧
      ((∃ sideTime : Fraction.Rational, (0 ≤ sideTime ∧ sideTime ≤ 1) ∧
          line (concaveCoordinates 0) (concaveCoordinates 1 - concaveCoordinates 0) sideTime =
            line (⟨0, -1⟩ : Canonical) (⟨0, 4⟩ - ⟨0, -1⟩) time) ∨
        (∃ sideTime : Fraction.Rational, (0 ≤ sideTime ∧ sideTime ≤ 1) ∧
          line (concaveCoordinates 1) (concaveCoordinates 4 - concaveCoordinates 1) sideTime =
            line (⟨0, -1⟩ : Canonical) (⟨0, 4⟩ - ⟨0, -1⟩) time)) := by
  exact Triangle.segment_meets_first_or_middleSide
    (concaveCoordinates 0) (concaveCoordinates 1) (concaveCoordinates 4) ⟨0, -1⟩ ⟨0, 4⟩ (by decide)
    (Triangle.not_contains_of_negative_side _ _ _ _ (by decide) 0 (by decide))
    (Triangle.not_contains_of_negative_side _ _ _ _ (by decide) 1 (by decide))
    (time := 1 / 5) (by decide)
    (Triangle.contains_of_determinants_nonnegative _ _ _ _ (by decide) (by decide) (by decide) (by decide))

/-- A segment starting at a protected diagonal vertex still has a strictly interior old-side crossing. -/
private theorem protected_source_triangle_crossing :
    ∃ time : Fraction.Rational, (0 < time ∧ time < 1) ∧
      ((∃ sideTime : Fraction.Rational, (0 ≤ sideTime ∧ sideTime ≤ 1) ∧
          line (concaveCoordinates 0) (concaveCoordinates 1 - concaveCoordinates 0) sideTime =
            line (concaveCoordinates 0) (⟨0, 4⟩ - concaveCoordinates 0) time) ∨
        (∃ sideTime : Fraction.Rational, (0 ≤ sideTime ∧ sideTime ≤ 1) ∧
          line (concaveCoordinates 1) (concaveCoordinates 4 - concaveCoordinates 1) sideTime =
            line (concaveCoordinates 0) (⟨0, 4⟩ - concaveCoordinates 0) time)) := by
  have outside := Triangle.not_contains_of_negative_side
    (concaveCoordinates 0) (concaveCoordinates 1) (concaveCoordinates 4) ⟨0, 4⟩ (by decide) 1 (by decide)
  exact Triangle.segment_meets_first_or_middleSide_of_endpoints
    (concaveCoordinates 0) (concaveCoordinates 1) (concaveCoordinates 4) (concaveCoordinates 0) ⟨0, 4⟩ (by decide)
    (.inr (.inl rfl)) (.inl outside) (.inr outside)
    (time := 1 / 4) (by decide)
    (Triangle.contains_of_determinants_nonnegative _ _ _ _ (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

/-- A segment ending at the other protected vertex retains a strict crossing before that endpoint. -/
private theorem protected_finish_triangle_crossing :
    ∃ time : Fraction.Rational, (0 < time ∧ time < 1) ∧
      ((∃ sideTime : Fraction.Rational, (0 ≤ sideTime ∧ sideTime ≤ 1) ∧
          line (concaveCoordinates 0) (concaveCoordinates 1 - concaveCoordinates 0) sideTime =
            line (⟨0, -1⟩ : Canonical) (concaveCoordinates 4 - ⟨0, -1⟩) time) ∨
        (∃ sideTime : Fraction.Rational, (0 ≤ sideTime ∧ sideTime ≤ 1) ∧
          line (concaveCoordinates 1) (concaveCoordinates 4 - concaveCoordinates 1) sideTime =
            line (⟨0, -1⟩ : Canonical) (concaveCoordinates 4 - ⟨0, -1⟩) time)) := by
  have outside := Triangle.not_contains_of_negative_side
    (concaveCoordinates 0) (concaveCoordinates 1) (concaveCoordinates 4) ⟨0, -1⟩ (by decide) 0 (by decide)
  exact Triangle.segment_meets_first_or_middleSide_of_endpoints
    (concaveCoordinates 0) (concaveCoordinates 1) (concaveCoordinates 4) ⟨0, -1⟩ (concaveCoordinates 4) (by decide)
    (.inl outside) (.inr (.inr rfl)) (.inl outside)
    (time := 1 / 2) (by decide)
    (Triangle.contains_of_determinants_nonnegative _ _ _ _ (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide)

/-- A segment crossing the strict triangle interior needs no meeting with the closing diagonal.

The vertical segment stays at real coordinate one while the closing
side stays at zero. Its retained interior point nevertheless supplies
the original first-or-middle-side crossing through the generalized law.
-/
private theorem interior_triangle_crossing :
    (∃ time : Fraction.Rational, (0 < time ∧ time < 1) ∧
      ((∃ sideTime : Fraction.Rational, (0 ≤ sideTime ∧ sideTime ≤ 1) ∧
          line (concaveCoordinates 0) (concaveCoordinates 1 - concaveCoordinates 0) sideTime =
            line (⟨1, -1⟩ : Canonical) (⟨1, 4⟩ - ⟨1, -1⟩) time) ∨
        (∃ sideTime : Fraction.Rational, (0 ≤ sideTime ∧ sideTime ≤ 1) ∧
          line (concaveCoordinates 1) (concaveCoordinates 4 - concaveCoordinates 1) sideTime =
            line (⟨1, -1⟩ : Canonical) (⟨1, 4⟩ - ⟨1, -1⟩) time))) ∧
      (∀ time sideTime : Fraction.Rational,
        line (⟨1, -1⟩ : Canonical) (⟨1, 4⟩ - ⟨1, -1⟩) time ≠
          line (concaveCoordinates 0) (concaveCoordinates 4 - concaveCoordinates 0) sideTime) := by
  constructor
  · exact Triangle.segment_meets_first_or_middleSide
      (concaveCoordinates 0) (concaveCoordinates 1) (concaveCoordinates 4) ⟨1, -1⟩ ⟨1, 4⟩ (by decide)
      (Triangle.not_contains_of_negative_side _ _ _ _ (by decide) 0 (by decide))
      (Triangle.not_contains_of_negative_side _ _ _ _ (by decide) 1 (by decide))
      (time := 2 / 5) (by decide)
      (Triangle.contains_of_determinants_nonnegative _ _ _ _ (by decide) (by decide) (by decide) (by decide))
  · intro time sideTime same
    have reading := congrArg (fun point : Canonical => point.re) same
    simp only [-eq_self, -iff_self, line, Basic.add_re, Basic.mul_re, Cast.ofCoordinate_re,
      Cast.ofCoordinate_im, Basic.sub_re, Basic.sub_im] at reading
    change (1 : Fraction.Rational) + (time * (1 - 1) - 0 * (4 - (-1))) =
      0 + (sideTime * (0 - 0) - 0 * (3 - 0)) at reading
    have impossible : (1 : Fraction.Rational) = 0 :=
      (show (1 : Fraction.Rational) = 1 + (time * (1 - 1) - 0 * (4 - (-1))) by ring1).trans
        (reading.trans (by ring1))
    exact (by decide : (1 : Fraction.Rational) ≠ 0) impossible

/-- The actual selected concave ear excludes the interior of the original preceding nonincident edge.

The same computed candidate and embedded source word supply the whole
filled-triangle barrier. Either permitted contact would force the given
strict segment parameter to be zero or one.
-/
private theorem concave_boundary_avoids_selected_ear
    (embedded : Boundary.Embedded (by decide) (fun index => concaveCoordinates (concaveWord index)))
    {time : Fraction.Rational} (interior : 0 < time ∧ time < 1) :
    let selected := acceptedCandidate 0 concaveEarSearch (by
      rewrite [concave_ear_selected]
      intro same
      cases same)
    ¬Triangle.Contains selected.corner.triangle.first selected.corner.triangle.second selected.corner.triangle.third
      (Boundary.point (by decide) (fun index => concaveCoordinates (concaveWord index)) 0 time) := by
  let selected := acceptedCandidate 0 concaveEarSearch (by
    rewrite [concave_ear_selected]
    intro same
    cases same)
  change ¬Triangle.Contains selected.corner.triangle.first selected.corner.triangle.second
    selected.corner.triangle.third _
  intro member
  have contact := (selected.triangle_boundary_meeting (by decide) embedded 0 (by decide) (by decide)
    ⟨interior.1.1, interior.2.1⟩).mp member
  rcases contact with first | last
  · exact interior.2.ne first.2
  · exact interior.1.ne' last.2

/-- The computed concave deletion retains its replacement chord with the original affine parameter. -/
private theorem concave_reduced_chord (time : Fraction.Rational) :
    Boundary.point (by decide) (fun index => concaveCoordinates (concaveReducedWord index)) 1 time =
      line (concaveCoordinates 1) (concaveCoordinates 3 - concaveCoordinates 1) time := by
  let selected := acceptedCandidate 0 concaveEarSearch (by
    rewrite [concave_ear_selected]
    intro same
    cases same)
  have reading := selected.corner.erase_boundary_point (by decide) 1 time
  have previous : Data.Fin.Remove.restoreFinIndex (acceptedPosition 0 concaveEarSearch) 1 =
      Predecessor.cyclicPredecessor (by decide) (acceptedPosition 0 concaveEarSearch) := by decide
  rewrite [ite_eq_left previous, selected.corner.first_eq, selected.corner.third_eq] at reading
  exact reading

/-- Deleting the actual anchor keeps the wrapping replacement chord on the same original two coordinates. -/
private theorem collinear_reduced_chord (time : Fraction.Rational) :
    Boundary.point (by decide) (fun index => collinearCoordinates (collinearTerminalWord index)) 2 time =
      line (collinearCoordinates 3) (collinearCoordinates 1 - collinearCoordinates 3) time := by
  let selected := acceptedCandidate 0 collinearEarSearch (by
    rewrite [collinear_ear_selected]
    intro same
    cases same)
  have reading := selected.corner.erase_boundary_point (by decide) 2 time
  have previous : Data.Fin.Remove.restoreFinIndex (acceptedPosition 0 collinearEarSearch) 2 =
      Predecessor.cyclicPredecessor (by decide) (acceptedPosition 0 collinearEarSearch) := by decide
  rewrite [ite_eq_left previous, selected.corner.first_eq, selected.corner.third_eq] at reading
  exact reading

/-- The same two selected concave caches transport original embeddedness through both actual retained deletions. -/
private theorem concave_clipping_embedded
    (embedded : Boundary.Embedded (by decide) (fun index => concaveCoordinates (concaveWord index))) :
    Boundary.Embedded (by decide) (fun index => concaveCoordinates (concaveTerminalWord index)) := by
  let first := acceptedCandidate 0 concaveEarSearch (by
    rewrite [concave_ear_selected]
    intro same
    cases same)
  let second := acceptedCandidate 0 concaveReducedSearch (by
    rewrite [concave_reduced_selected]
    intro same
    cases same)
  exact second.erase_embedded (by decide) (by decide) (first.erase_embedded (by decide) (by decide) embedded)

/-- Deleting the actual selected anchor preserves embeddedness of the same original collinear-boundary coordinates. -/
private theorem collinear_clipping_embedded
    (embedded : Boundary.Embedded (by decide) (fun index => collinearCoordinates (collinearWord index))) :
    Boundary.Embedded (by decide) (fun index => collinearCoordinates (collinearTerminalWord index)) := by
  let selected := acceptedCandidate 0 collinearEarSearch (by
    rewrite [collinear_ear_selected]
    intro same
    cases same)
  exact selected.erase_embedded (by decide) (by decide) embedded

open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)

/-- The counterclockwise rectangle has the origin strictly inside its first positive corner triangle. -/
private def windingCoordinates (index : Fin 4) : Canonical :=
  if index.val = 0 then ⟨3, 1⟩ else if index.val = 1 then ⟨-3, 1⟩ else
    if index.val = 2 then ⟨-3, -2⟩ else ⟨3, -2⟩

/-- The rectangle retains its four original labels in counterclockwise order. -/
private def windingWord : Data.Vector (Fin 4) 4 := Data.Vector.Basic.vectorOfFn fun index => index

/-- The original finite producer computes the rectangle's complete candidate bank once. -/
private def windingSearch := Ear.search 4 windingCoordinates windingWord

/-- The actual finite scan selects the first positive empty corner containing the origin. -/
private theorem winding_selected : selectedPosition windingSearch = some 0 := by decide

/-- The cut follows the retained original selected occurrence. -/
private def windingCut : Fin 4 := acceptedPosition 0 windingSearch

/-- The same actual cut is the rectangle's anchor occurrence. -/
private theorem winding_cut_zero : windingCut = 0 := by decide

/-- Deleting the selected original anchor retains the same three surviving rectangle labels. -/
private def windingReducedWord := Data.Vector.Remove.erase windingWord windingCut

/-- The removed triangle is the same corner cache selected by the original finite producer. -/
private def windingCorner := (acceptedCandidate 0 windingSearch (by
  rewrite [winding_selected]
  intro same
  cases same)).corner

/-- Read the coordinate winding along the original anchored boundary occurrences. -/
private def coordinateBoundaryWinding {size : Nat} (vertices : Data.Vector (Fin 4) (size + 1)) : Int :=
  ((Stokes.VertexWord.boundary vertices).map fun edge =>
    (Path.Segment.segment coordinatePolynomial (windingCoordinates edge.start)
      (windingCoordinates edge.finish)).doubledWinding).sum

/-- The original rectangle has one positive circuit about the origin. -/
private theorem winding_parent : coordinateBoundaryWinding windingWord = 4 := by decide

/-- The actual clipped word has winding zero because the selected removed triangle contains the origin. -/
private theorem winding_child : coordinateBoundaryWinding windingReducedWord = 0 := by
  rewrite [windingReducedWord, winding_cut_zero]
  decide

/-- The same selected corner accounts for the complete lost winding through its cached scalar readbacks.

The original positive circuit belongs to the removed triangle. The child
retains winding zero, so a fixed-origin winding-four invariant would reject
this valid selected ear deletion.
-/
private theorem winding_removed :
    (Path.Segment.segment coordinatePolynomial windingCorner.triangle.first
        windingCorner.triangle.second).doubledWinding +
      (Path.Segment.segment coordinatePolynomial windingCorner.triangle.second
        windingCorner.triangle.third).doubledWinding +
      (Path.Segment.segment coordinatePolynomial windingCorner.triangle.third
        windingCorner.triangle.first).doubledWinding = 4 := by
  have accounting := windingCorner.winding_erase coordinatePolynomial
  change coordinateBoundaryWinding windingWord = coordinateBoundaryWinding windingReducedWord + _ at accounting
  rewrite [winding_parent, winding_child, Data.Int.Arithmetic.zero_add] at accounting
  exact accounting.symm

open Purelib.Polynomial.Winding.Polygon.Basic (edgeSum_eq_cyclicSum edgeSum_arcs)

/-- The actual rectangle's cyclic table reads the same positive circuit as its retained anchored boundary. -/
private theorem winding_parent_cyclic :
    (List.ofFn fun index : Fin 4 =>
      (Path.Segment.segment coordinatePolynomial (windingCoordinates (windingWord index))
        (windingCoordinates (windingWord (Successor.cyclicSuccessor (by decide) index)))).doubledWinding).sum = 4 :=
  (edgeSum_eq_cyclicSum coordinatePolynomial windingCoordinates (by decide) windingWord).symm.trans winding_parent

/-- The same selected deletion has cyclic winding zero on its actual retained child word. -/
private theorem winding_child_cyclic :
    (List.ofFn fun index : Fin 3 =>
      (Path.Segment.segment coordinatePolynomial (windingCoordinates (windingReducedWord index))
        (windingCoordinates
          (windingReducedWord (Successor.cyclicSuccessor (by decide) index)))).doubledWinding).sum = 0 :=
  (edgeSum_eq_cyclicSum coordinatePolynomial windingCoordinates (by decide) windingReducedWord).symm.trans
    winding_child

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- The actual two-cut concave filling preserves every polynomial winding on its original retained face table. -/
private theorem concave_filling_winding (polynomial : CoefficientPolynomial) :
    match concaveFilling with
    | .inl success =>
        (List.ofFn fun index : Fin 3 =>
          (Path.Segment.segment polynomial (concaveCoordinates (success.1.val.faces index).first)
            (concaveCoordinates (success.1.val.faces index).second)).doubledWinding +
          (Path.Segment.segment polynomial (concaveCoordinates (success.1.val.faces index).second)
            (concaveCoordinates (success.1.val.faces index).third)).doubledWinding +
          (Path.Segment.segment polynomial (concaveCoordinates (success.1.val.faces index).third)
            (concaveCoordinates (success.1.val.faces index).first)).doubledWinding).sum =
          ((Stokes.VertexWord.boundary concaveWord).map fun edge =>
            (Path.Segment.segment polynomial (concaveCoordinates edge.start)
              (concaveCoordinates edge.finish)).doubledWinding).sum
    | .inr _ => False := by
  generalize actual : concaveFilling = result
  cases result with
  | inl success => exact success.1.winding_sum polynomial
  | inr stopped =>
      have summary := concave_filling_summary
      rewrite [actual] at summary
      have impossible := congrArg (fun value : Bool × Nat × Nat => value.1) summary
      cases impossible

/-- The actual rectangle filling retains total winding four although its child boundary has winding zero.

The same original search bank supplies the worker. Its successful retained
face table accounts for the original positive circuit, while the earlier
child-zero regression prevents assuming that each deletion preserves it.
-/
private theorem winding_filling_total :
    match Ear.Filling.fromPrepared 1 windingCoordinates windingWord ⟨windingSearch, rfl⟩ with
    | .inl success =>
        (List.ofFn fun index : Fin 2 =>
          (Path.Segment.segment coordinatePolynomial (windingCoordinates (success.1.val.faces index).first)
            (windingCoordinates (success.1.val.faces index).second)).doubledWinding +
          (Path.Segment.segment coordinatePolynomial (windingCoordinates (success.1.val.faces index).second)
            (windingCoordinates (success.1.val.faces index).third)).doubledWinding +
          (Path.Segment.segment coordinatePolynomial (windingCoordinates (success.1.val.faces index).third)
            (windingCoordinates (success.1.val.faces index).first)).doubledWinding).sum = 4
    | .inr _ => False := by
  generalize actual : Ear.Filling.fromPrepared 1 windingCoordinates windingWord ⟨windingSearch, rfl⟩ = result
  cases result with
  | inl success => exact (success.1.winding_sum coordinatePolynomial).trans winding_parent
  | inr stopped =>
      have summary : fillingSummary
          (Ear.Filling.fromPrepared 1 windingCoordinates windingWord ⟨windingSearch, rfl⟩) = (true, 1, 0) := by decide
      rewrite [actual] at summary
      have impossible := congrArg (fun value : Bool × Nat × Nat => value.1) summary
      cases impossible

open Purelib.Polynomial.Winding.Polygon

/-- The actual rectangle's sloping replacement chord has its signed index from the retained endpoint table. -/
private theorem winding_sloping_chord :
    (Path.Segment.segment coordinatePolynomial (windingCoordinates 3) (windingCoordinates 1)).doubledWinding = -2 := by
  have formula := Coordinate.segment_winding_of_nonzero_real_slope
    (windingCoordinates 3) (windingCoordinates 1) (by decide) (by decide)
  exact formula.trans (by decide)

/-- A sloping segment starting on the real axis retains its one-sided endpoint contribution. -/
private theorem winding_sloping_axis_contact :
    (Path.Segment.segment coordinatePolynomial (⟨2, 0⟩ : Canonical) ⟨-2, 3⟩).doubledWinding = 1 := by
  have formula := Coordinate.segment_winding_of_nonzero_real_slope
    (⟨2, 0⟩ : Canonical) ⟨-2, 3⟩ (by decide) (by decide)
  exact formula.trans (by decide)

/-- The original vertical rectangle side and its stationary reading use the same constant-real formula. -/
private theorem winding_vertical_and_stationary :
    (Path.Segment.segment coordinatePolynomial (windingCoordinates 1) (windingCoordinates 2)).doubledWinding = 2 ∧
      (Path.Segment.segment coordinatePolynomial (windingCoordinates 1) (windingCoordinates 1)).doubledWinding = 0 := by
  constructor
  · have formula := Coordinate.segment_winding_of_constant_real
      (windingCoordinates 1) (windingCoordinates 2) (by decide) (by decide)
    exact formula.trans (by decide)
  · have formula := Coordinate.segment_winding_of_constant_real
      (windingCoordinates 1) (windingCoordinates 1) rfl (by decide)
    exact formula.trans (by decide)

/-- The original sloping chord and its reverse read opposite signed endpoint jumps from their actual orientation. -/
private theorem winding_chord_orientation :
    (Path.Segment.segment coordinatePolynomial (windingCoordinates 3) (windingCoordinates 1)).doubledWinding = -2 ∧
      (Path.Segment.segment coordinatePolynomial (windingCoordinates 1) (windingCoordinates 3)).doubledWinding = 2 := by
  constructor
  · have formula := Coordinate.segment_winding_of_nonzero_cross
      (windingCoordinates 3) (windingCoordinates 1) (by decide)
    exact formula.trans (by decide)
  · have formula := Coordinate.segment_winding_of_nonzero_cross
      (windingCoordinates 1) (windingCoordinates 3) (by decide)
    exact formula.trans (by decide)

/-- The same retained removed ear has winding four directly from its original strict side readings. -/
private theorem winding_removed_geometric :
    (Path.Segment.segment coordinatePolynomial windingCorner.triangle.first
        windingCorner.triangle.second).doubledWinding +
      (Path.Segment.segment coordinatePolynomial windingCorner.triangle.second
        windingCorner.triangle.third).doubledWinding +
      (Path.Segment.segment coordinatePolynomial windingCorner.triangle.third
        windingCorner.triangle.first).doubledWinding = 4 := by
  have first := windingCorner.first_eq
  have second := windingCorner.second_eq
  have third := windingCorner.third_eq
  change windingCorner.triangle.first = windingCoordinates 3 at first
  change windingCorner.triangle.second = windingCoordinates 0 at second
  change windingCorner.triangle.third = windingCoordinates 1 at third
  apply Coordinate.triangle_winding_four
  · rewrite [first, second]
    decide
  · rewrite [second, third]
    decide
  · rewrite [third, first]
    decide

/-- Interior triangle winding retains coordinate-axis vertices and a zero first imaginary coordinate. -/
private theorem winding_triangle_axis_vertices :
    (Path.Segment.segment coordinatePolynomial (⟨2, 0⟩ : Canonical) ⟨0, 2⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨0, 2⟩ : Canonical) ⟨-1, -1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨-1, -1⟩ : Canonical) ⟨2, 0⟩).doubledWinding = 4 :=
  Coordinate.triangle_winding_four _ _ _ (by decide) (by decide) (by decide)

/-- The actual retained child word has winding zero from its original positive triangle's geometric exclusion. -/
private theorem winding_child_geometric : coordinateBoundaryWinding windingReducedWord = 0 := by
  have outside := Triangle.not_contains_of_negative_side
    (windingCoordinates 1) (windingCoordinates 2) (windingCoordinates 3) 0 (by decide) 2 (by decide)
  have geometric := Coordinate.triangle_winding_zero_of_outside
    (windingCoordinates 1) (windingCoordinates 2) (windingCoordinates 3) outside
  rewrite [windingReducedWord, winding_cut_zero]
  change (Path.Segment.segment coordinatePolynomial (windingCoordinates 1) (windingCoordinates 2)).doubledWinding +
    ((Path.Segment.segment coordinatePolynomial (windingCoordinates 2) (windingCoordinates 3)).doubledWinding +
      ((Path.Segment.segment coordinatePolynomial (windingCoordinates 3) (windingCoordinates 1)).doubledWinding +
        0)) = 0
  calc
    _ = (Path.Segment.segment coordinatePolynomial (windingCoordinates 1) (windingCoordinates 2)).doubledWinding +
        (Path.Segment.segment coordinatePolynomial (windingCoordinates 2) (windingCoordinates 3)).doubledWinding +
        (Path.Segment.segment coordinatePolynomial (windingCoordinates 3) (windingCoordinates 1)).doubledWinding := by
      ring1
    _ = 0 := geometric

/-- Reversing the original outside child triangle retains zero through the two-negative-side case. -/
private theorem winding_child_reverse_geometric :
    (Path.Segment.segment coordinatePolynomial (windingCoordinates 1) (windingCoordinates 3)).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (windingCoordinates 3) (windingCoordinates 2)).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (windingCoordinates 2) (windingCoordinates 1)).doubledWinding = 0 := by
  have classification := Coordinate.triangle_winding_of_nonzero_sides
    (windingCoordinates 1) (windingCoordinates 3) (windingCoordinates 2) (by decide) (by decide) (by decide)
  exact classification.trans (by decide)

/-- Reversing the axis-vertex interior triangle has winding minus four through its original negative side readings. -/
private theorem winding_triangle_reverse :
    (Path.Segment.segment coordinatePolynomial (⟨2, 0⟩ : Canonical) ⟨-1, -1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨-1, -1⟩ : Canonical) ⟨0, 2⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨0, 2⟩ : Canonical) ⟨2, 0⟩).doubledWinding = -4 := by
  have classification := Coordinate.triangle_winding_of_nonzero_sides
    (⟨2, 0⟩ : Canonical) ⟨-1, -1⟩ ⟨0, 2⟩ (by decide) (by decide) (by decide)
  exact classification.trans (by decide)

/-- The same axis-vertex classification constructs original triangle membership without a supplied witness. -/
private theorem winding_triangle_membership :
    Triangle.Contains (⟨2, 0⟩ : Canonical) ⟨0, 2⟩ ⟨-1, -1⟩ 0 := by
  have classification := Coordinate.triangle_winding_classification 0
    (⟨2, 0⟩ : Canonical) ⟨0, 2⟩ ⟨-1, -1⟩ (by decide) (by decide) (by decide) (by decide)
  have zeroPolynomial : Translated.translatedCoordinate (0 : Canonical) = coordinatePolynomial := rfl
  rewrite [zeroPolynomial] at classification
  rcases classification with inside | outside
  · exact inside.1
  · have impossible : (4 : Int) = 0 := winding_triangle_axis_vertices.symm.trans outside.2
    exact ((by decide : (4 : Int) ≠ 0) impossible).elim

/-- A common zero endpoint retains its two-sign principal contribution instead of being cancelled.

The original real and imaginary linear tables are negatives. Their lower
endpoint is the common zero, so the exact original index is minus two.
This case is excluded by the nonzero endpoints of the radial-zero law.
-/
private theorem winding_radial_zero_endpoint :
    CauchyIndex.Basic.Sturm.cauchyIndex2 (⟨[1, 0]⟩ : CoordinatePolynomial)
      (⟨[-1, 0]⟩ : CoordinatePolynomial) 0 1 = -2 := by
  have formula := CauchyIndex.Linear.index_of_zero_remainder
    (realSlope := 1) (realOrigin := 0) (imagSlope := -1) (imagOrigin := 0)
    (by decide) (by decide) 0 1
  exact formula.trans (by decide)

/-- A sloping radial edge outside the origin has zero original index. -/
private theorem winding_radial_sloping :
    (Path.Segment.segment coordinatePolynomial (⟨1, 1⟩ : Canonical) ⟨2, 2⟩).doubledWinding = 0 :=
  Coordinate.segment_winding_of_zero_cross _ _ (by decide) (by decide) (by decide)

/-- Opposite nonzero radial endpoints retain zero original index without cancelling the pair. -/
private theorem winding_radial_reversing :
    (Path.Segment.segment coordinatePolynomial (⟨1, 1⟩ : Canonical) ⟨-1, -1⟩).doubledWinding = 0 :=
  Coordinate.segment_winding_of_zero_cross _ _ (by decide) (by decide) (by decide)

/-- A horizontal radial edge retains its zero imaginary coordinate and zero original index. -/
private theorem winding_radial_horizontal :
    (Path.Segment.segment coordinatePolynomial (⟨1, 0⟩ : Canonical) ⟨-2, 0⟩).doubledWinding = 0 :=
  Coordinate.segment_winding_of_zero_cross _ _ (by decide) (by decide) (by decide)

/-- A vertical radial edge uses the identically zero real numerator branch. -/
private theorem winding_radial_vertical :
    (Path.Segment.segment coordinatePolynomial (⟨0, 1⟩ : Canonical) ⟨0, -2⟩).doubledWinding = 0 :=
  Coordinate.segment_winding_of_zero_cross _ _ (by decide) (by decide) (by decide)

/-- A stationary nonzero radial edge uses the nonzero constant real branch. -/
private theorem winding_radial_stationary :
    (Path.Segment.segment coordinatePolynomial (⟨1, -1⟩ : Canonical) ⟨1, -1⟩).doubledWinding = 0 :=
  Coordinate.segment_winding_of_zero_cross _ _ (by decide) (by decide) (by decide)

/-- An outside origin on the first supporting line has zero triangle winding. -/
private theorem winding_outside_zero_first :
    (Path.Segment.segment coordinatePolynomial (⟨1, 0⟩ : Canonical) ⟨2, 0⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨2, 0⟩ : Canonical) ⟨1, 1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨1, 1⟩ : Canonical) ⟨1, 0⟩).doubledWinding = 0 :=
  Coordinate.triangle_winding_zero_of_outside _ _ _
    (Triangle.not_contains_of_negative_side (⟨1, 0⟩ : Canonical) ⟨2, 0⟩ ⟨1, 1⟩ 0 (by decide) 2 (by decide))

/-- The opposite radial sign pattern also has zero outside triangle winding. -/
private theorem winding_outside_zero_first_negative :
    (Path.Segment.segment coordinatePolynomial (⟨-2, 0⟩ : Canonical) ⟨-1, 0⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨-1, 0⟩ : Canonical) ⟨-2, 1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨-2, 1⟩ : Canonical) ⟨-2, 0⟩).doubledWinding = 0 :=
  Coordinate.triangle_winding_zero_of_outside _ _ _
    (Triangle.not_contains_of_negative_side (⟨-2, 0⟩ : Canonical) ⟨-1, 0⟩ ⟨-2, 1⟩ 0 (by decide) 1 (by decide))

/-- Cyclic transport covers an outside origin on the middle supporting line. -/
private theorem winding_outside_zero_middle :
    (Path.Segment.segment coordinatePolynomial (⟨1, 1⟩ : Canonical) ⟨1, 0⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨1, 0⟩ : Canonical) ⟨2, 0⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨2, 0⟩ : Canonical) ⟨1, 1⟩).doubledWinding = 0 :=
  Coordinate.triangle_winding_zero_of_outside _ _ _
    (Triangle.not_contains_of_negative_side (⟨1, 1⟩ : Canonical) ⟨1, 0⟩ ⟨2, 0⟩ 0 (by decide) 0 (by decide))

/-- Cyclic transport covers an outside origin on the closing supporting line. -/
private theorem winding_outside_zero_last :
    (Path.Segment.segment coordinatePolynomial (⟨2, 0⟩ : Canonical) ⟨1, 1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨1, 1⟩ : Canonical) ⟨1, 0⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨1, 0⟩ : Canonical) ⟨2, 0⟩).doubledWinding = 0 :=
  Coordinate.triangle_winding_zero_of_outside _ _ _
    (Triangle.not_contains_of_negative_side (⟨2, 0⟩ : Canonical) ⟨1, 1⟩ ⟨1, 0⟩ 0 (by decide) 1 (by decide))

/-- The origin inside a horizontal side retains triangle winding two. -/
private theorem winding_boundary_horizontal :
    (Path.Segment.segment coordinatePolynomial (⟨1, 0⟩ : Canonical) ⟨-1, 0⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨-1, 0⟩ : Canonical) ⟨0, -1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨0, -1⟩ : Canonical) ⟨1, 0⟩).doubledWinding = 2 :=
  Coordinate.triangle_winding_two _ _ _ (by decide) (by decide) (by decide)

/-- The origin inside a vertical side retains triangle winding two. -/
private theorem winding_boundary_vertical :
    (Path.Segment.segment coordinatePolynomial (⟨0, 1⟩ : Canonical) ⟨0, -1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨0, -1⟩ : Canonical) ⟨1, 0⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨1, 0⟩ : Canonical) ⟨0, 1⟩).doubledWinding = 2 :=
  Coordinate.triangle_winding_two _ _ _ (by decide) (by decide) (by decide)

/-- Opposite nonzero imaginary endpoints give triangle winding two on a sloping side. -/
private theorem winding_boundary_sloping :
    (Path.Segment.segment coordinatePolynomial (⟨1, 1⟩ : Canonical) ⟨-1, -1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨-1, -1⟩ : Canonical) ⟨1, -1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨1, -1⟩ : Canonical) ⟨1, 1⟩).doubledWinding = 2 :=
  Coordinate.triangle_winding_two _ _ _ (by decide) (by decide) (by decide)

/-- An origin vertex between the positive axes retains its original zero principal winding. -/
private theorem winding_vertex_axes_zero :
    (Path.Segment.segment coordinatePolynomial 0 (⟨1, 0⟩ : Canonical)).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨1, 0⟩ : Canonical) ⟨0, 1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨0, 1⟩ : Canonical) 0).doubledWinding = 0 := by
  have first := Coordinate.segment_winding_from_zero (⟨1, 0⟩ : Canonical)
  have middle := Coordinate.segment_winding_of_nonzero_cross (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ (by decide)
  have last := Coordinate.segment_winding_to_zero (⟨0, 1⟩ : Canonical)
  rewrite [first, middle, last]
  decide

/-- An origin vertex with zero incoming real coordinate retains winding two. -/
private theorem winding_vertex_axes_two :
    (Path.Segment.segment coordinatePolynomial 0 (⟨0, 1⟩ : Canonical)).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨0, 1⟩ : Canonical) ⟨-1, 0⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨-1, 0⟩ : Canonical) 0).doubledWinding = 2 := by
  have first := Coordinate.segment_winding_from_zero (⟨0, 1⟩ : Canonical)
  have middle := Coordinate.segment_winding_of_nonzero_cross (⟨0, 1⟩ : Canonical) ⟨-1, 0⟩ (by decide)
  have last := Coordinate.segment_winding_to_zero (⟨-1, 0⟩ : Canonical)
  rewrite [first, middle, last]
  decide

/-- Two lower-half-plane endpoints retain winding two at the origin vertex. -/
private theorem winding_vertex_lower_two :
    (Path.Segment.segment coordinatePolynomial 0 (⟨-1, -1⟩ : Canonical)).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨-1, -1⟩ : Canonical) ⟨1, -1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨1, -1⟩ : Canonical) 0).doubledWinding = 2 := by
  have first := Coordinate.segment_winding_from_zero (⟨-1, -1⟩ : Canonical)
  have middle := Coordinate.segment_winding_of_nonzero_cross (⟨-1, -1⟩ : Canonical) ⟨1, -1⟩ (by decide)
  have last := Coordinate.segment_winding_to_zero (⟨1, -1⟩ : Canonical)
  rewrite [first, middle, last]
  decide

/-- The two nonzero-real principal contributions cancel to zero at a left-facing origin vertex. -/
private theorem winding_vertex_left_zero :
    (Path.Segment.segment coordinatePolynomial 0 (⟨-1, 1⟩ : Canonical)).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨-1, 1⟩ : Canonical) ⟨-1, -1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨-1, -1⟩ : Canonical) 0).doubledWinding = 0 := by
  have first := Coordinate.segment_winding_from_zero (⟨-1, 1⟩ : Canonical)
  have middle := Coordinate.segment_winding_of_nonzero_cross (⟨-1, 1⟩ : Canonical) ⟨-1, -1⟩ (by decide)
  have last := Coordinate.segment_winding_to_zero (⟨-1, -1⟩ : Canonical)
  rewrite [first, middle, last]
  decide

/-- The actual retained concave filling constructs nonnegative winding at every queried point. -/
private theorem concave_filling_nonnegative (center : Canonical) :
    match concaveFilling with
    | .inl _ => 0 ≤ ((Stokes.VertexWord.boundary concaveWord).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate center) (concaveCoordinates edge.start)
          (concaveCoordinates edge.finish)).doubledWinding).sum
    | .inr _ => False := by
  generalize actual : concaveFilling = result
  cases result with
  | inl success => exact success.1.winding_nonnegative center
  | inr stopped =>
      have summary := concave_filling_summary
      rewrite [actual] at summary
      have impossible := congrArg (fun value : Bool × Nat × Nat => value.1) summary
      cases impossible

/-- The actual retained collinear filling constructs nonnegative winding at every queried point. -/
private theorem collinear_filling_nonnegative (center : Canonical) :
    match collinearFilling with
    | .inl _ => 0 ≤ ((Stokes.VertexWord.boundary collinearWord).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate center) (collinearCoordinates edge.start)
          (collinearCoordinates edge.finish)).doubledWinding).sum
    | .inr _ => False := by
  generalize actual : collinearFilling = result
  cases result with
  | inl success => exact success.1.winding_nonnegative center
  | inr stopped =>
      have summary := collinear_filling_summary
      rewrite [actual] at summary
      have impossible := congrArg (fun value : Bool × Nat × Nat => value.1) summary
      cases impossible

/-- Translating a stationary original edge at its query retains zero index. -/
private theorem point_winding_stationary :
    (Path.Segment.segment (Translated.translatedCoordinate (⟨3, 2⟩ : Canonical))
      ⟨3, 2⟩ ⟨3, 2⟩).doubledWinding = 0 :=
  (Coordinate.segment_winding_translated (⟨3, 2⟩ : Canonical) ⟨3, 2⟩ ⟨3, 2⟩).trans
    (Coordinate.coordinate_segment_self_doubledWinding _)

/-- A nonzero query at the original first endpoint retains the minus-two principal contribution. -/
private theorem point_winding_common_endpoint :
    (Path.Segment.segment (Translated.translatedCoordinate (⟨3, 2⟩ : Canonical))
      ⟨3, 2⟩ ⟨4, 1⟩).doubledWinding = -2 := by
  have reading := Coordinate.segment_winding_translated (⟨3, 2⟩ : Canonical) ⟨3, 2⟩ ⟨4, 1⟩
  rewrite [(show (⟨3, 2⟩ : Canonical) - ⟨3, 2⟩ = 0 by decide),
    (show (⟨4, 1⟩ : Canonical) - ⟨3, 2⟩ = ⟨1, -1⟩ by decide)] at reading
  exact reading.trans ((Coordinate.segment_winding_from_zero (⟨1, -1⟩ : Canonical)).trans (by decide))

/-- A nonzero interior query reads winding four on the exact same original retained child word.

The old origin query reads zero. The new query uses Z minus that query on
the same original coordinate bank and anchored child word, without another
filling, vertex bank or supplied membership witness.
-/
private theorem point_winding_child_interior :
    ((Stokes.VertexWord.boundary windingReducedWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (⟨-1, -1⟩ : Canonical))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 4 := by
  have classification := Coordinate.triangle_winding_classification (⟨-1, -1⟩ : Canonical)
    (windingCoordinates 1) (windingCoordinates 2) (windingCoordinates 3)
    (by decide) (by decide) (by decide) (by decide)
  have member := Triangle.contains_of_determinants_nonnegative
    (windingCoordinates 1) (windingCoordinates 2) (windingCoordinates 3) (⟨-1, -1⟩ : Canonical)
    (by decide) (by decide) (by decide) (by decide)
  have geometric :
      (Path.Segment.segment (Translated.translatedCoordinate (⟨-1, -1⟩ : Canonical))
        (windingCoordinates 1) (windingCoordinates 2)).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate (⟨-1, -1⟩ : Canonical))
        (windingCoordinates 2) (windingCoordinates 3)).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate (⟨-1, -1⟩ : Canonical))
        (windingCoordinates 3) (windingCoordinates 1)).doubledWinding = 4 := by
    rcases classification with inside | outside
    · exact inside.2
    · exact (outside.1 member).elim
  rewrite [windingReducedWord, winding_cut_zero]
  change (Path.Segment.segment (Translated.translatedCoordinate (⟨-1, -1⟩ : Canonical))
      (windingCoordinates 1) (windingCoordinates 2)).doubledWinding +
    ((Path.Segment.segment (Translated.translatedCoordinate (⟨-1, -1⟩ : Canonical))
      (windingCoordinates 2) (windingCoordinates 3)).doubledWinding +
      ((Path.Segment.segment (Translated.translatedCoordinate (⟨-1, -1⟩ : Canonical))
        (windingCoordinates 3) (windingCoordinates 1)).doubledWinding + 0)) = 4
  calc
    _ = (Path.Segment.segment (Translated.translatedCoordinate (⟨-1, -1⟩ : Canonical))
        (windingCoordinates 1) (windingCoordinates 2)).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate (⟨-1, -1⟩ : Canonical))
        (windingCoordinates 2) (windingCoordinates 3)).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate (⟨-1, -1⟩ : Canonical))
        (windingCoordinates 3) (windingCoordinates 1)).doubledWinding := by ring1
    _ = 4 := geometric

/-- A nonzero boundary query on the original child triangle retains winding two. -/
private theorem point_winding_child_edge :
    (Path.Segment.segment (Translated.translatedCoordinate (⟨-3, 0⟩ : Canonical))
      (windingCoordinates 1) (windingCoordinates 2)).doubledWinding +
    (Path.Segment.segment (Translated.translatedCoordinate (⟨-3, 0⟩ : Canonical))
      (windingCoordinates 2) (windingCoordinates 3)).doubledWinding +
    (Path.Segment.segment (Translated.translatedCoordinate (⟨-3, 0⟩ : Canonical))
      (windingCoordinates 3) (windingCoordinates 1)).doubledWinding = 2 := by
  have reading := Coordinate.triangle_winding_translated (⟨-3, 0⟩ : Canonical)
    (windingCoordinates 1) (windingCoordinates 2) (windingCoordinates 3)
  exact reading.trans (Coordinate.triangle_winding_two _ _ _ (by decide) (by decide) (by decide))

/-- A nonzero outside query constructs winding zero on the original retained child triangle. -/
private theorem point_winding_child_outside :
    (Path.Segment.segment (Translated.translatedCoordinate (⟨-4, 0⟩ : Canonical))
      (windingCoordinates 1) (windingCoordinates 2)).doubledWinding +
    (Path.Segment.segment (Translated.translatedCoordinate (⟨-4, 0⟩ : Canonical))
      (windingCoordinates 2) (windingCoordinates 3)).doubledWinding +
    (Path.Segment.segment (Translated.translatedCoordinate (⟨-4, 0⟩ : Canonical))
      (windingCoordinates 3) (windingCoordinates 1)).doubledWinding = 0 := by
  have classification := Coordinate.triangle_winding_classification (⟨-4, 0⟩ : Canonical)
    (windingCoordinates 1) (windingCoordinates 2) (windingCoordinates 3)
    (by decide) (by decide) (by decide) (by decide)
  have outside := Triangle.not_contains_of_negative_side
    (windingCoordinates 1) (windingCoordinates 2) (windingCoordinates 3) (⟨-4, 0⟩ : Canonical)
    (by decide) 0 (by decide)
  rcases classification with inside | excluded
  · exact (outside inside.1).elim
  · exact excluded.2

/-- A query at the original first child vertex retains the principal triangle winding two. -/
private theorem point_winding_child_first_vertex :
    (Path.Segment.segment (Translated.translatedCoordinate (windingCoordinates 1))
      (windingCoordinates 1) (windingCoordinates 2)).doubledWinding +
    (Path.Segment.segment (Translated.translatedCoordinate (windingCoordinates 1))
      (windingCoordinates 2) (windingCoordinates 3)).doubledWinding +
    (Path.Segment.segment (Translated.translatedCoordinate (windingCoordinates 1))
      (windingCoordinates 3) (windingCoordinates 1)).doubledWinding = 2 := by
  have reading := Coordinate.triangle_winding_translated (windingCoordinates 1)
    (windingCoordinates 1) (windingCoordinates 2) (windingCoordinates 3)
  rewrite [(show windingCoordinates 1 - windingCoordinates 1 = 0 by decide),
    (show windingCoordinates 2 - windingCoordinates 1 = (⟨0, -3⟩ : Canonical) by decide),
    (show windingCoordinates 3 - windingCoordinates 1 = (⟨6, -3⟩ : Canonical) by decide)] at reading
  have middle := Coordinate.segment_winding_of_nonzero_cross (⟨0, -3⟩ : Canonical) ⟨6, -3⟩ (by decide)
  have scalar :
      (Path.Segment.segment coordinatePolynomial 0 (⟨0, -3⟩ : Canonical)).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨0, -3⟩ : Canonical) ⟨6, -3⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨6, -3⟩ : Canonical) 0).doubledWinding = 2 := by
    rewrite [Coordinate.segment_winding_from_zero, middle, Coordinate.segment_winding_to_zero]
    decide
  exact reading.trans scalar

/-- A query at the original closing child vertex retains its zero principal triangle winding. -/
private theorem point_winding_child_last_vertex :
    (Path.Segment.segment (Translated.translatedCoordinate (windingCoordinates 3))
      (windingCoordinates 1) (windingCoordinates 2)).doubledWinding +
    (Path.Segment.segment (Translated.translatedCoordinate (windingCoordinates 3))
      (windingCoordinates 2) (windingCoordinates 3)).doubledWinding +
    (Path.Segment.segment (Translated.translatedCoordinate (windingCoordinates 3))
      (windingCoordinates 3) (windingCoordinates 1)).doubledWinding = 0 := by
  have reading := Coordinate.triangle_winding_translated (windingCoordinates 3)
    (windingCoordinates 1) (windingCoordinates 2) (windingCoordinates 3)
  rewrite [(show windingCoordinates 1 - windingCoordinates 3 = (⟨-6, 3⟩ : Canonical) by decide),
    (show windingCoordinates 2 - windingCoordinates 3 = (⟨-6, 0⟩ : Canonical) by decide),
    (show windingCoordinates 3 - windingCoordinates 3 = 0 by decide)] at reading
  have first := Coordinate.segment_winding_of_nonzero_cross (⟨-6, 3⟩ : Canonical) ⟨-6, 0⟩ (by decide)
  have scalar :
      (Path.Segment.segment coordinatePolynomial (⟨-6, 3⟩ : Canonical) ⟨-6, 0⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨-6, 0⟩ : Canonical) 0).doubledWinding +
      (Path.Segment.segment coordinatePolynomial 0 (⟨-6, 3⟩ : Canonical)).doubledWinding = 0 := by
    rewrite [first, Coordinate.segment_winding_to_zero, Coordinate.segment_winding_from_zero]
    decide
  exact reading.trans scalar

/-- Three nonzero collinear vertices retain zero winding even across an interior common zero. -/
private theorem winding_collinear_crossing :
    (Path.Segment.segment coordinatePolynomial (⟨-2, 0⟩ : Canonical) ⟨1, 0⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨1, 0⟩ : Canonical) ⟨3, 0⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨3, 0⟩ : Canonical) ⟨-2, 0⟩).doubledWinding = 0 :=
  Coordinate.triangle_winding_zero_of_collinear _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- A repeated collinear first edge cancels with the same original remaining reversed edges. -/
private theorem winding_collinear_repeated :
    (Path.Segment.segment coordinatePolynomial (⟨1, 1⟩ : Canonical) ⟨1, 1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨1, 1⟩ : Canonical) ⟨3, 3⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨3, 3⟩ : Canonical) ⟨1, 1⟩).doubledWinding = 0 :=
  Coordinate.triangle_winding_zero_of_collinear _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- The original outside child also has zero winding through the generalized negative-orientation law. -/
private theorem winding_outside_negative_orientation :
    (Path.Segment.segment coordinatePolynomial (windingCoordinates 1) (windingCoordinates 3)).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (windingCoordinates 3) (windingCoordinates 2)).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (windingCoordinates 2) (windingCoordinates 1)).doubledWinding = 0 := by
  have outside := Triangle.not_contains_of_negative_side
    (windingCoordinates 1) (windingCoordinates 2) (windingCoordinates 3) 0 (by decide) 2 (by decide)
  apply Coordinate.triangle_winding_zero_of_outside
  intro member
  exact outside ((Triangle.contains_reverse_iff _ _ _ _).mp member)

/-- An outside query of a degenerate triangle has zero winding without an orientation hypothesis. -/
private theorem winding_outside_degenerate :
    (Path.Segment.segment coordinatePolynomial (⟨1, 1⟩ : Canonical) ⟨2, 1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨2, 1⟩ : Canonical) ⟨3, 1⟩).doubledWinding +
      (Path.Segment.segment coordinatePolynomial (⟨3, 1⟩ : Canonical) ⟨1, 1⟩).doubledWinding = 0 := by
  apply Coordinate.triangle_winding_zero_of_outside
  rintro ⟨outer, inner, _, _, same⟩
  have reading : (Triangle.point (⟨1, 1⟩ : Canonical) ⟨2, 1⟩ ⟨3, 1⟩ outer inner).im = 1 := by
    simp only [-eq_self, -iff_self, Triangle.point, line, Data.Gaussian.Basic.add_im,
      Data.Gaussian.Basic.mul_im, Data.Gaussian.Basic.sub_re, Data.Gaussian.Basic.sub_im,
      Data.Gaussian.Cast.ofCoordinate_re, Data.Gaussian.Cast.ofCoordinate_im]
    ring1
  have impossible : (1 : Fraction.Rational) = 0 := reading.symm.trans (congrArg Canonical.im same)
  exact (by decide : (1 : Fraction.Rational) ≠ 0) impossible

/-- A long parallel query move uses degenerate swept triangles and retains the same original edge index. -/
private theorem winding_query_parallel :
    (Path.Segment.segment (Translated.translatedCoordinate (⟨4, 2⟩ : Canonical))
      ⟨-1, 0⟩ ⟨1, 0⟩).doubledWinding =
    (Path.Segment.segment (Translated.translatedCoordinate (⟨-4, 2⟩ : Canonical))
      ⟨-1, 0⟩ ⟨1, 0⟩).doubledWinding := by
  have disjoint : ∀ sourceTime queryTime : Fraction.Rational,
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → (0 ≤ queryTime ∧ queryTime ≤ 1) →
      line (⟨-1, 0⟩ : Canonical) (⟨1, 0⟩ - ⟨-1, 0⟩) sourceTime ≠
        line (⟨-4, 2⟩ : Canonical) (⟨4, 2⟩ - ⟨-4, 2⟩) queryTime := by
    intro sourceTime queryTime _ _ same
    have source := Segment.line_im_of_eq (⟨-1, 0⟩ : Canonical) ⟨1, 0⟩ (by rfl) sourceTime
    have query := Segment.line_im_of_eq (⟨-4, 2⟩ : Canonical) ⟨4, 2⟩ (by rfl) queryTime
    have impossible : (0 : Fraction.Rational) = 2 := source.symm.trans ((congrArg Canonical.im same).trans query)
    exact (by decide : (0 : Fraction.Rational) ≠ 2) impossible
  have comparison := Coordinate.segment_winding_query_difference
    (⟨-1, 0⟩ : Canonical) ⟨1, 0⟩ ⟨-4, 2⟩ ⟨4, 2⟩ disjoint
  have finish := Coordinate.segment_winding_of_nonzero_cross
    ((⟨1, 0⟩ : Canonical) - ⟨-4, 2⟩) ((⟨1, 0⟩ : Canonical) - ⟨4, 2⟩) (by decide)
  have start := Coordinate.segment_winding_of_nonzero_cross
    ((⟨-1, 0⟩ : Canonical) - ⟨-4, 2⟩) ((⟨-1, 0⟩ : Canonical) - ⟨4, 2⟩) (by decide)
  have finishZero := finish.trans (by decide : _ = (0 : Int))
  have startZero := start.trans (by decide : _ = (0 : Int))
  rewrite [finishZero, startZero] at comparison
  exact comparison.trans (by ring1)

/-- A reversed transverse query move retains two equal nonzero connector corrections. -/
private theorem winding_query_transverse :
    (Path.Segment.segment (Translated.translatedCoordinate (⟨3, 2⟩ : Canonical))
      ⟨-1, 0⟩ ⟨1, 0⟩).doubledWinding =
    (Path.Segment.segment (Translated.translatedCoordinate (⟨3, -2⟩ : Canonical))
      ⟨-1, 0⟩ ⟨1, 0⟩).doubledWinding := by
  have disjoint : ∀ sourceTime queryTime : Fraction.Rational,
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → (0 ≤ queryTime ∧ queryTime ≤ 1) →
      line (⟨-1, 0⟩ : Canonical) (⟨1, 0⟩ - ⟨-1, 0⟩) sourceTime ≠
        line (⟨3, -2⟩ : Canonical) (⟨3, 2⟩ - ⟨3, -2⟩) queryTime := by
    intro sourceTime queryTime sourceUnit _ same
    have query := Segment.line_re_of_eq (⟨3, -2⟩ : Canonical) ⟨3, 2⟩ (by rfl) queryTime
    have source : (line (⟨-1, 0⟩ : Canonical) (⟨1, 0⟩ - ⟨-1, 0⟩) sourceTime).re = -1 + 2 * sourceTime := by
      simp only [-eq_self, -iff_self, line, Data.Gaussian.Basic.add_re, Data.Gaussian.Basic.mul_re,
        Data.Gaussian.Basic.sub_re, Data.Gaussian.Basic.sub_im,
        Data.Gaussian.Cast.ofCoordinate_re, Data.Gaussian.Cast.ofCoordinate_im]
      ring1
    have scalar : -1 + 2 * sourceTime = (3 : Fraction.Rational) :=
      source.symm.trans ((congrArg Canonical.re same).trans query)
    have scaled := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct sourceUnit.2
      (by decide : (0 : Fraction.Rational) ≤ 2)
    have shifted := Fraction.Order.Arithmetic.add_le_add_right_direct scaled (-1)
    have bound : -1 + 2 * sourceTime ≤ (1 : Fraction.Rational) :=
      (show -1 + 2 * sourceTime = 2 * sourceTime + (-1) by ring1).trans_le (shifted.trans_eq (by ring1))
    exact (by decide : ¬((3 : Fraction.Rational) ≤ 1)) (scalar.symm.trans_le bound)
  have comparison := Coordinate.segment_winding_query_difference
    (⟨-1, 0⟩ : Canonical) ⟨1, 0⟩ ⟨3, -2⟩ ⟨3, 2⟩ disjoint
  have finish := Coordinate.segment_winding_of_nonzero_cross
    ((⟨1, 0⟩ : Canonical) - ⟨3, -2⟩) ((⟨1, 0⟩ : Canonical) - ⟨3, 2⟩) (by decide)
  have start := Coordinate.segment_winding_of_nonzero_cross
    ((⟨-1, 0⟩ : Canonical) - ⟨3, -2⟩) ((⟨-1, 0⟩ : Canonical) - ⟨3, 2⟩) (by decide)
  have finishTwo := finish.trans (by decide : _ = (2 : Int))
  have startTwo := start.trans (by decide : _ = (2 : Int))
  rewrite [finishTwo, startTwo] at comparison
  exact comparison.trans (by ring1)

/-- A stationary original edge has the same index throughout a disjoint nonstationary query move. -/
private theorem winding_query_stationary_source :
    (Path.Segment.segment (Translated.translatedCoordinate (⟨2, 1⟩ : Canonical)) 0 0).doubledWinding =
      (Path.Segment.segment (Translated.translatedCoordinate (⟨-2, 1⟩ : Canonical)) 0 0).doubledWinding := by
  have disjoint : ∀ sourceTime queryTime : Fraction.Rational,
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → (0 ≤ queryTime ∧ queryTime ≤ 1) →
      line (0 : Canonical) (0 - 0) sourceTime ≠
        line (⟨-2, 1⟩ : Canonical) (⟨2, 1⟩ - ⟨-2, 1⟩) queryTime := by
    intro sourceTime queryTime _ _ same
    have source := Segment.line_im_of_eq (0 : Canonical) 0 (by rfl) sourceTime
    have query := Segment.line_im_of_eq (⟨-2, 1⟩ : Canonical) ⟨2, 1⟩ (by rfl) queryTime
    have impossible : (0 : Fraction.Rational) = 1 := source.symm.trans ((congrArg Canonical.im same).trans query)
    exact (by decide : (0 : Fraction.Rational) ≠ 1) impossible
  exact (Coordinate.segment_winding_query_difference (0 : Canonical) 0 ⟨-2, 1⟩ ⟨2, 1⟩ disjoint).trans (by ring1)

/-- Every actual rectangle clip cache keeps its original child winding along an interior removed-ear query move.

The retained word and selected occurrence supply scalar corner readbacks.
The stored reduced-word identity transports the new all-input comparison
back to the original child word, whose origin winding is already zero.
No child success or additional winding certificate is assumed.
-/
private theorem winding_retained_clip_queries (step : Ear.Filling.Clip windingCoordinates 0)
    (word : step.vertices = windingWord) (selected : step.selected.1 = 0)
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (step.vertices index))) :
    ((Stokes.VertexWord.boundary windingReducedWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (⟨2, 0⟩ : Canonical))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 := by
  have wordRead (index : Fin 4) : windingCoordinates (step.vertices index) = windingCoordinates (windingWord index) :=
    congrArg (fun values : Data.Vector (Fin 4) 4 => windingCoordinates (values index)) word
  have firstIndex : Predecessor.cyclicPredecessor (by decide) step.selected.1 = (3 : Fin 4) := by
    rewrite [selected]
    rfl
  have thirdIndex : Successor.cyclicSuccessor (by decide) step.selected.1 = (1 : Fin 4) := by
    rewrite [selected]
    rfl
  have firstRead : step.selected.2.val.corner.triangle.first = windingCoordinates 3 :=
    step.selected.2.val.corner.first_eq.trans ((wordRead _).trans
      (congrArg (fun index : Fin 4 => windingCoordinates (windingWord index)) firstIndex))
  have secondRead : step.selected.2.val.corner.triangle.second = windingCoordinates 0 :=
    step.selected.2.val.corner.second_eq.trans ((wordRead _).trans
      (congrArg (fun index : Fin 4 => windingCoordinates (windingWord index)) selected))
  have thirdRead : step.selected.2.val.corner.triangle.third = windingCoordinates 1 :=
    step.selected.2.val.corner.third_eq.trans ((wordRead _).trans
      (congrArg (fun index : Fin 4 => windingCoordinates (windingWord index)) thirdIndex))
  have firstSides : let triangle := step.selected.2.val.corner.triangle
      0 < Triangle.determinant triangle.first triangle.second 0 ∧
        0 < Triangle.determinant triangle.second triangle.third 0 ∧
          0 < Triangle.determinant triangle.third triangle.first 0 := by
    dsimp only
    rewrite [firstRead, secondRead, thirdRead]
    decide
  have lastSides : let triangle := step.selected.2.val.corner.triangle
      0 < Triangle.determinant triangle.first triangle.second (⟨2, 0⟩ : Canonical) ∧
        0 < Triangle.determinant triangle.second triangle.third (⟨2, 0⟩ : Canonical) ∧
          0 < Triangle.determinant triangle.third triangle.first (⟨2, 0⟩ : Canonical) := by
    dsimp only
    rewrite [firstRead, secondRead, thirdRead]
    decide
  have comparison := step.reduced_winding_queries embedded 0 ⟨2, 0⟩
    ⟨firstSides.1.1, firstSides.2.1.1, firstSides.2.2⟩ ⟨lastSides.1.1, lastSides.2.1.1, lastSides.2.2⟩
  have reduced : step.reduced = windingReducedWord := by
    calc
      _ = Data.Vector.Remove.erase step.vertices step.selected.1 := step.reduced_eq
      _ = Data.Vector.Remove.erase windingWord (0 : Fin 4) :=
        congrArg₂ (fun values : Data.Vector (Fin 4) 4 => fun index : Fin 4 => Data.Vector.Remove.erase values index)
          word selected
      _ = windingReducedWord := by rewrite [windingReducedWord, winding_cut_zero]; rfl
  rewrite [reduced] at comparison
  have zeroPolynomial : Translated.translatedCoordinate (0 : Canonical) = coordinatePolynomial := rfl
  rewrite [zeroPolynomial] at comparison
  change _ = coordinateBoundaryWinding windingReducedWord at comparison
  exact comparison.trans winding_child

/-- The stationary two-to-zero query computes its original exact quadrance without a nonzero edge direction. -/
private theorem clearance_stationary_exact :
    (Segment.separationFromPoint (⟨2, 0⟩ : Canonical) ⟨2, 0⟩ 0 (by
      intro time _unit
      have fixed : line (⟨2, 0⟩ : Canonical) (⟨2, 0⟩ - ⟨2, 0⟩) time = ⟨2, 0⟩ := by
        unfold line
        ring1
      rewrite [fixed]
      decide)).val = 4 := by
  rewrite [Segment.separationFromPoint_self]
  decide

/-- The same single-point cyclic boundary computes and retains its positive unit query floor. -/
private def stationaryQueryClearance : Boundary.Clearance (by decide) (fun _ : Fin 1 => (⟨2, 0⟩ : Canonical)) 0 :=
  Boundary.clearance (by decide) (fun _ => ⟨2, 0⟩) 0 (by
    intro edge time _unit
    have fixed : Boundary.point (by decide) (fun _ : Fin 1 => (⟨2, 0⟩ : Canonical)) edge time = ⟨2, 0⟩ := by
      unfold Boundary.point line
      ring1
    rewrite [fixed]
    decide)

/-- The computed singleton boundary floor reads its retained minimum rather than unfolding a whole certificate. -/
private theorem clearance_singleton_exact : stationaryQueryClearance.val = 1 := by
  unfold stationaryQueryClearance
  rewrite [Boundary.clearance_singleton]
  decide

/-- Every query in the computed singleton neighborhood preserves its exact zero winding. -/
private theorem winding_stationary_neighborhood (query : Canonical)
    (close : Norm.Basic.normSq query < 1) :
    (List.ofFn fun _ : Fin 1 => (Path.Segment.segment (Translated.translatedCoordinate query)
      (⟨2, 0⟩ : Canonical) (⟨2, 0⟩ : Canonical)).doubledWinding).sum = 0 := by
  have paid : Norm.Basic.normSq (query - 0) < stationaryQueryClearance.val := by
    rewrite [Basic.sub_zero, clearance_singleton_exact]
    exact close
  have compared := Coordinate.cyclicSum_eq_of_nearby (by decide) (fun _ : Fin 1 => (⟨2, 0⟩ : Canonical))
    0 query stationaryQueryClearance paid
  have initial : (List.ofFn fun _ : Fin 1 => (Path.Segment.segment (Translated.translatedCoordinate 0)
      (⟨2, 0⟩ : Canonical) (⟨2, 0⟩ : Canonical)).doubledWinding).sum = 0 := by
    change (Path.Segment.segment coordinatePolynomial (⟨2, 0⟩ : Canonical) ⟨2, 0⟩).doubledWinding + 0 = 0
    rewrite [Coordinate.coordinate_segment_self_doubledWinding]
    rfl
  exact compared.trans initial

/-- A backtracking horizontal boundary computes a query floor despite its repeated cyclic traversal. -/
private def backtrackQueryClearance : Boundary.Clearance (by decide)
    (fun index : Fin 2 => if index.val = 0 then (⟨-2, 1⟩ : Canonical) else ⟨2, 1⟩) 0 := by
  let coordinates := fun index : Fin 2 => if index.val = 0 then (⟨-2, 1⟩ : Canonical) else ⟨2, 1⟩
  have height (index : Fin 2) : (coordinates index).im = 1 := by
    dsimp only [coordinates]
    split <;> rfl
  apply Boundary.clearance
  intro edge time _unit same
  have reading := Segment.line_im_of_eq (coordinates edge)
    (coordinates (Successor.cyclicSuccessor (by decide) edge))
    ((height edge).trans (height _).symm) time
  have scalar := congrArg Canonical.im same
  change (Boundary.point (by decide) coordinates edge time).im = 0 at scalar
  exact (by decide : (1 : Fraction.Rational) ≠ 0) (((height edge).symm.trans reading.symm).trans scalar)

/-- The retained backtracking bank's common floor bounds the actual midpoint quadrance by one. -/
private theorem clearance_backtrack_midpoint : 0 < backtrackQueryClearance.val ∧ backtrackQueryClearance.val ≤ 1 := by
  refine ⟨backtrackQueryClearance.property.1, ?_⟩
  have lower := backtrackQueryClearance.property.2 0 (1 / 2) (by decide) rfl
  have midpoint : Boundary.point (by decide)
      (fun index : Fin 2 => if index.val = 0 then (⟨-2, 1⟩ : Canonical) else ⟨2, 1⟩) 0 (1 / 2) = ⟨0, 1⟩ := by decide
  rewrite [midpoint] at lower
  exact lower

/-- The clipped rectangle reads zero at its deleted original vertex, including both incident-side zeros. -/
private theorem winding_retained_corner_zero (step : Ear.Filling.Clip windingCoordinates 0)
    (word : step.vertices = windingWord) (selected : step.selected.1 = 0)
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (step.vertices index))) :
    ((Stokes.VertexWord.boundary step.reduced).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate step.selected.2.val.corner.triangle.second)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 := by
  have wordRead (index : Fin 4) : windingCoordinates (step.vertices index) = windingCoordinates (windingWord index) :=
    congrArg (fun values : Data.Vector (Fin 4) 4 => windingCoordinates (values index)) word
  have firstIndex : Predecessor.cyclicPredecessor (by decide) step.selected.1 = (3 : Fin 4) := by
    rewrite [selected]
    rfl
  have thirdIndex : Successor.cyclicSuccessor (by decide) step.selected.1 = (1 : Fin 4) := by
    rewrite [selected]
    rfl
  have firstRead : step.selected.2.val.corner.triangle.first = windingCoordinates 3 :=
    step.selected.2.val.corner.first_eq.trans ((wordRead _).trans
      (congrArg (fun index : Fin 4 => windingCoordinates (windingWord index)) firstIndex))
  have secondRead : step.selected.2.val.corner.triangle.second = windingCoordinates 0 :=
    step.selected.2.val.corner.second_eq.trans ((wordRead _).trans
      (congrArg (fun index : Fin 4 => windingCoordinates (windingWord index)) selected))
  have thirdRead : step.selected.2.val.corner.triangle.third = windingCoordinates 1 :=
    step.selected.2.val.corner.third_eq.trans ((wordRead _).trans
      (congrArg (fun index : Fin 4 => windingCoordinates (windingWord index)) thirdIndex))
  have sides : let triangle := step.selected.2.val.corner.triangle
      0 ≤ Triangle.determinant triangle.first triangle.second 0 ∧
        0 ≤ Triangle.determinant triangle.second triangle.third 0 ∧
          0 < Triangle.determinant triangle.third triangle.first 0 := by
    dsimp only
    rewrite [firstRead, secondRead, thirdRead]
    decide
  have compared := step.reduced_winding_at_corner embedded 0 sides
  have reduced : step.reduced = windingReducedWord := by
    calc
      _ = Data.Vector.Remove.erase step.vertices step.selected.1 := step.reduced_eq
      _ = Data.Vector.Remove.erase windingWord (0 : Fin 4) :=
        congrArg₂ (fun values : Data.Vector (Fin 4) 4 => fun index : Fin 4 => Data.Vector.Remove.erase values index)
          word selected
      _ = windingReducedWord := by rewrite [windingReducedWord, winding_cut_zero]; rfl
  have original : ((Stokes.VertexWord.boundary step.reduced).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (0 : Canonical))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 := by
    rewrite [reduced]
    change coordinateBoundaryWinding windingReducedWord = 0
    exact winding_child
  exact compared.symm.trans original

/-- The retained corner clearance preserves zero winding for every paid query, even outside the removed ear. -/
private theorem winding_retained_corner_neighborhood (step : Ear.Filling.Clip windingCoordinates 0)
    (word : step.vertices = windingWord) (selected : step.selected.1 = 0)
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (step.vertices index)))
    (query : Canonical)
    (close : Norm.Basic.normSq (query - step.selected.2.val.corner.triangle.second) <
      (step.cornerClearance embedded).val) :
    ((Stokes.VertexWord.boundary step.reduced).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 := by
  exact (step.reduced_winding_near_corner (step.cornerClearance embedded) query close).trans
    (winding_retained_corner_zero step word selected embedded)

/-- A horizontal midpoint crossing retains opposite nonzero endpoint connectors and equal open-edge indices. -/
private theorem winding_crossing_horizontal :
    (Path.Segment.segment (Translated.translatedCoordinate (⟨0, 1⟩ : Canonical))
      (⟨-1, 0⟩ : Canonical) ⟨1, 0⟩).doubledWinding =
      (Path.Segment.segment (Translated.translatedCoordinate (⟨0, -1⟩ : Canonical))
        (⟨-1, 0⟩ : Canonical) ⟨1, 0⟩).doubledWinding := by
  have compared := Coordinate.segment_winding_query_crossing_difference
    (⟨-1, 0⟩ : Canonical) ⟨1, 0⟩ ⟨0, -1⟩ ⟨0, 1⟩ (1 / 2) (by decide) (by decide) (by decide)
  have lastConnector : (Path.Segment.segment coordinatePolynomial
      ((⟨1, 0⟩ : Canonical) - ⟨0, -1⟩) (⟨1, 0⟩ - ⟨0, 1⟩)).doubledWinding = -2 := by decide
  have firstConnector : (Path.Segment.segment coordinatePolynomial
      ((⟨-1, 0⟩ : Canonical) - ⟨0, -1⟩) (⟨-1, 0⟩ - ⟨0, 1⟩)).doubledWinding = 2 := by decide
  rewrite [lastConnector, firstConnector] at compared
  exact compared.trans (by ring1)

/-- A vertical midpoint crossing retains zero endpoint corrections and an open-edge index change of four. -/
private theorem winding_crossing_vertical :
    (Path.Segment.segment (Translated.translatedCoordinate (⟨-1, 0⟩ : Canonical))
      (⟨0, -1⟩ : Canonical) ⟨0, 1⟩).doubledWinding =
      (Path.Segment.segment (Translated.translatedCoordinate (⟨1, 0⟩ : Canonical))
        (⟨0, -1⟩ : Canonical) ⟨0, 1⟩).doubledWinding + 4 := by
  have compared := Coordinate.segment_winding_query_crossing_difference
    (⟨0, -1⟩ : Canonical) ⟨0, 1⟩ ⟨1, 0⟩ ⟨-1, 0⟩ (1 / 2) (by decide) (by decide) (by decide)
  have lastConnector : (Path.Segment.segment coordinatePolynomial
      ((⟨0, 1⟩ : Canonical) - ⟨1, 0⟩) (⟨0, 1⟩ - ⟨-1, 0⟩)).doubledWinding = 0 := by decide
  have firstConnector : (Path.Segment.segment coordinatePolynomial
      ((⟨0, -1⟩ : Canonical) - ⟨1, 0⟩) (⟨0, -1⟩ - ⟨-1, 0⟩)).doubledWinding = 0 := by decide
  rewrite [lastConnector, firstConnector] at compared
  exact compared.trans (by ring1)

/-- A translated sloping midpoint crossing retains both endpoint principal contributions. -/
private theorem winding_crossing_sloping :
    (Path.Segment.segment (Translated.translatedCoordinate (⟨1, 3⟩ : Canonical))
      (⟨1, 1⟩ : Canonical) ⟨3, 3⟩).doubledWinding =
      (Path.Segment.segment (Translated.translatedCoordinate (⟨3, 1⟩ : Canonical))
        (⟨1, 1⟩ : Canonical) ⟨3, 3⟩).doubledWinding + 2 := by
  have compared := Coordinate.segment_winding_query_crossing_difference
    (⟨1, 1⟩ : Canonical) ⟨3, 3⟩ ⟨3, 1⟩ ⟨1, 3⟩ (1 / 2) (by decide) (by decide) (by decide)
  have lastConnector : (Path.Segment.segment coordinatePolynomial
      ((⟨3, 3⟩ : Canonical) - ⟨3, 1⟩) (⟨3, 3⟩ - ⟨1, 3⟩)).doubledWinding = -1 := by decide
  have firstConnector : (Path.Segment.segment coordinatePolynomial
      ((⟨1, 1⟩ : Canonical) - ⟨3, 1⟩) (⟨1, 1⟩ - ⟨1, 3⟩)).doubledWinding = 1 := by decide
  rewrite [lastConnector, firstConnector] at compared
  exact compared.trans (by ring1)

/-- The original rectangle's other three edges miss the displayed query move through its top-edge midpoint. -/
private theorem winding_crossing_rectangle_disjoint (edge : Fin 4) (different : edge ≠ 0)
    (sourceTime queryTime : Fraction.Rational) (_sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1)
    (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    Boundary.point (by decide) windingCoordinates edge sourceTime ≠
      line (⟨0, 2⟩ : Canonical) (0 - ⟨0, 2⟩) queryTime := by
  intro same
  have queryRe : (line (⟨0, 2⟩ : Canonical) (0 - ⟨0, 2⟩) queryTime).re = 0 :=
    Segment.line_re_of_eq _ _ (by decide) queryTime
  by_cases firstSide : edge = 1
  · subst edge
    have sourceRe : (Boundary.point (by decide) windingCoordinates (1 : Fin 4) sourceTime).re = -3 :=
      Segment.line_re_of_eq _ _ (by decide) sourceTime
    exact (by decide : (-3 : Fraction.Rational) ≠ 0)
      ((sourceRe.symm.trans (congrArg Canonical.re same)).trans queryRe)
  · by_cases bottom : edge = 2
    · subst edge
      have sourceIm : (Boundary.point (by decide) windingCoordinates (2 : Fin 4) sourceTime).im = -2 :=
        Segment.line_im_of_eq _ _ (by decide) sourceTime
      have queryReading : (line (⟨0, 2⟩ : Canonical) (0 - ⟨0, 2⟩) queryTime).im = 2 * (1 - queryTime) := by
        simp only [-eq_self, -iff_self, line, Basic.add_im, Basic.mul_im, Basic.sub_re, Basic.sub_im,
          Basic.zero_re, Basic.zero_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
        ring1
      have nonnegative := (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide : (0 : Fraction.Rational) ≤ 2)
        (Fraction.Order.Arithmetic.sub_nonneg_direct queryUnit.2)).trans_eq queryReading.symm
      have actual := sourceIm.symm.trans (congrArg Canonical.im same)
      exact (by decide : (-2 : Fraction.Rational) < 0).not_ge (nonnegative.trans_eq actual.symm)
    · have lastSide : edge = 3 := by
        apply Fin.ext
        have bound := edge.isLt
        have nonzero : edge.val ≠ 0 := fun same => different (Fin.ext same)
        have notFirst : edge.val ≠ 1 := fun same => firstSide (Fin.ext same)
        have notSecond : edge.val ≠ 2 := fun same => bottom (Fin.ext same)
        omega0
      subst edge
      have sourceRe : (Boundary.point (by decide) windingCoordinates (3 : Fin 4) sourceTime).re = 3 :=
        Segment.line_re_of_eq _ _ (by decide) sourceTime
      exact (by decide : (3 : Fraction.Rational) ≠ 0)
        ((sourceRe.symm.trans (congrArg Canonical.re same)).trans queryRe)

/-- Crossing the original rectangle's top edge changes its complete cyclic winding from zero to four. -/
private theorem winding_crossing_rectangle :
    (List.ofFn fun edge : Fin 4 => (Path.Segment.segment (Translated.translatedCoordinate (0 : Canonical))
      (windingCoordinates edge)
      (windingCoordinates (Successor.cyclicSuccessor (by decide) edge))).doubledWinding).sum = 4 := by
  have compared := Coordinate.cyclicSum_query_crossing_difference (by decide) windingCoordinates
    (0 : Fin 4) (1 / 2) (by decide) ⟨0, 2⟩ 0 (by decide) (by decide) winding_crossing_rectangle_disjoint
  have outside : (List.ofFn fun edge : Fin 4 =>
      (Path.Segment.segment (Translated.translatedCoordinate (⟨0, 2⟩ : Canonical))
        (windingCoordinates edge)
        (windingCoordinates (Successor.cyclicSuccessor (by decide) edge))).doubledWinding).sum = 0 := by decide
  rewrite [outside] at compared
  exact compared

/-- The original horizontal segment computes four exact query coordinates from its retained unit allowance. -/
private theorem crossing_queries_horizontal_coordinates :
    let queries := Segment.crossingQueries (0 : Canonical) ⟨2, 0⟩ (1 / 2) 1 (by decide) (by decide) (by decide)
    queries.val.1.re = 1 ∧ queries.val.1.im = -(1 / 3) ∧
      queries.val.2.re = 1 ∧ queries.val.2.im = 1 / 3 := by
  have read := Segment.crossingQueries_read (0 : Canonical) ⟨2, 0⟩ (1 / 2) 1 (by decide) (by decide) (by decide)
  exact ⟨(congrArg (fun values : Canonical × Canonical => values.1.re) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.1.im) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.2.re) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.2.im) read).trans (by decide)⟩

/-- The translated sloping segment computes its original midpoint and shared normal width in all four coordinates. -/
private theorem crossing_queries_sloping_coordinates :
    let queries := Segment.crossingQueries (⟨1, 1⟩ : Canonical) ⟨3, 3⟩ (1 / 2) 1 (by decide) (by decide) (by decide)
    queries.val.1.re = 11 / 5 ∧ queries.val.1.im = 9 / 5 ∧
      queries.val.2.re = 9 / 5 ∧ queries.val.2.im = 11 / 5 := by
  have read := Segment.crossingQueries_read (⟨1, 1⟩ : Canonical) ⟨3, 3⟩ (1 / 2) 1 (by decide) (by decide) (by decide)
  exact ⟨(congrArg (fun values : Canonical × Canonical => values.1.re) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.1.im) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.2.re) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.2.im) read).trans (by decide)⟩

/-- The original rectangle computes its isolated crossing and winding difference without supplied queries. -/
private theorem winding_computed_rectangle_crossing (embedded : Boundary.Embedded (by decide) windingCoordinates) :
    let prepared := embedded.edgeClearance (0 : Fin 4) (1 / 2) (by decide)
    let queries := embedded.crossingQueries 0 (1 / 2) (by decide) prepared
    (List.ofFn fun edge : Fin 4 => (Path.Segment.segment (Translated.translatedCoordinate queries.val.2)
      (windingCoordinates edge)
      (windingCoordinates (Successor.cyclicSuccessor (by decide) edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin 4 => (Path.Segment.segment (Translated.translatedCoordinate queries.val.1)
        (windingCoordinates edge)
        (windingCoordinates (Successor.cyclicSuccessor (by decide) edge))).doubledWinding).sum + 4 :=
  Coordinate.cyclicSum_computed_crossing (by decide) windingCoordinates embedded 0 (1 / 2) (by decide)

/-- The actual original rectangle word consumes its computed crossing caches on the same anchored boundary. -/
private theorem winding_computed_word_crossing
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index))) :
    let prepared := embedded.edgeClearance (0 : Fin 4) (1 / 2) (by decide)
    let queries := embedded.crossingQueries 0 (1 / 2) (by decide) prepared
    ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate queries.val.2)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum =
      ((Stokes.VertexWord.boundary windingWord).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate queries.val.1)
          (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum + 4 :=
  Coordinate.vertexWordSum_computed_crossing windingWord windingCoordinates embedded 0 (1 / 2) (by decide)

/-- The original horizontal segment retains exact paid query coordinates away from its midpoint. -/
private theorem crossing_queries_horizontal_early :
    let queries := Segment.crossingQueries (0 : Canonical) ⟨2, 0⟩ (1 / 4) 1 (by decide) (by decide) (by decide)
    queries.val.1.re = 1 / 2 ∧ queries.val.1.im = -(1 / 3) ∧
      queries.val.2.re = 1 / 2 ∧ queries.val.2.im = 1 / 3 := by
  have read := Segment.crossingQueries_read (0 : Canonical) ⟨2, 0⟩ (1 / 4) 1 (by decide) (by decide) (by decide)
  exact ⟨(congrArg (fun values : Canonical × Canonical => values.1.re) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.1.im) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.2.re) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.2.im) read).trans (by decide)⟩

/-- The original horizontal segment retains exact paid query coordinates away from its midpoint. -/
private theorem crossing_queries_horizontal_late :
    let queries := Segment.crossingQueries (0 : Canonical) ⟨2, 0⟩ (3 / 4) 1 (by decide) (by decide) (by decide)
    queries.val.1.re = 3 / 2 ∧ queries.val.1.im = -(1 / 3) ∧
      queries.val.2.re = 3 / 2 ∧ queries.val.2.im = 1 / 3 := by
  have read := Segment.crossingQueries_read (0 : Canonical) ⟨2, 0⟩ (3 / 4) 1 (by decide) (by decide) (by decide)
  exact ⟨(congrArg (fun values : Canonical × Canonical => values.1.re) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.1.im) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.2.re) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.2.im) read).trans (by decide)⟩

/-- The original sloping segment retains all four query coordinates at its first-quarter point. -/
private theorem crossing_queries_sloping_early :
    let queries := Segment.crossingQueries (⟨1, 1⟩ : Canonical) ⟨3, 3⟩ (1 / 4) 1 (by decide) (by decide) (by decide)
    queries.val.1.re = 17 / 10 ∧ queries.val.1.im = 13 / 10 ∧
      queries.val.2.re = 13 / 10 ∧ queries.val.2.im = 17 / 10 := by
  have read := Segment.crossingQueries_read (⟨1, 1⟩ : Canonical) ⟨3, 3⟩ (1 / 4) 1 (by decide) (by decide) (by decide)
  exact ⟨(congrArg (fun values : Canonical × Canonical => values.1.re) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.1.im) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.2.re) read).trans (by decide),
    (congrArg (fun values : Canonical × Canonical => values.2.im) read).trans (by decide)⟩

/-- An off-midpoint vertical crossing retains zero endpoint corrections and exact winding increase four. -/
private theorem winding_crossing_vertical_early :
    (Path.Segment.segment (Translated.translatedCoordinate (⟨-1, -(1 / 2)⟩ : Canonical))
      (⟨0, -1⟩ : Canonical) ⟨0, 1⟩).doubledWinding =
      (Path.Segment.segment (Translated.translatedCoordinate (⟨1, -(1 / 2)⟩ : Canonical))
        (⟨0, -1⟩ : Canonical) ⟨0, 1⟩).doubledWinding + 4 := by
  have compared := Coordinate.segment_winding_query_crossing_difference
    (⟨0, -1⟩ : Canonical) ⟨0, 1⟩ ⟨1, -(1 / 2)⟩ ⟨-1, -(1 / 2)⟩ (1 / 4) (by decide) (by decide) (by decide)
  have lastConnector : (Path.Segment.segment coordinatePolynomial
      ((⟨0, 1⟩ : Canonical) - ⟨1, -(1 / 2)⟩) (⟨0, 1⟩ - ⟨-1, -(1 / 2)⟩)).doubledWinding = 0 := by decide
  have firstConnector : (Path.Segment.segment coordinatePolynomial
      ((⟨0, -1⟩ : Canonical) - ⟨1, -(1 / 2)⟩) (⟨0, -1⟩ - ⟨-1, -(1 / 2)⟩)).doubledWinding = 0 := by decide
  rewrite [lastConnector, firstConnector] at compared
  exact compared.trans (by ring1)

/-- An off-midpoint vertical crossing retains zero endpoint corrections and exact winding increase four. -/
private theorem winding_crossing_vertical_late :
    (Path.Segment.segment (Translated.translatedCoordinate (⟨-1, 1 / 2⟩ : Canonical))
      (⟨0, -1⟩ : Canonical) ⟨0, 1⟩).doubledWinding =
      (Path.Segment.segment (Translated.translatedCoordinate (⟨1, 1 / 2⟩ : Canonical))
        (⟨0, -1⟩ : Canonical) ⟨0, 1⟩).doubledWinding + 4 := by
  have compared := Coordinate.segment_winding_query_crossing_difference
    (⟨0, -1⟩ : Canonical) ⟨0, 1⟩ ⟨1, 1 / 2⟩ ⟨-1, 1 / 2⟩ (3 / 4) (by decide) (by decide) (by decide)
  have lastConnector : (Path.Segment.segment coordinatePolynomial
      ((⟨0, 1⟩ : Canonical) - ⟨1, 1 / 2⟩) (⟨0, 1⟩ - ⟨-1, 1 / 2⟩)).doubledWinding = 0 := by decide
  have firstConnector : (Path.Segment.segment coordinatePolynomial
      ((⟨0, -1⟩ : Canonical) - ⟨1, 1 / 2⟩) (⟨0, -1⟩ - ⟨-1, 1 / 2⟩)).doubledWinding = 0 := by decide
  rewrite [lastConnector, firstConnector] at compared
  exact compared.trans (by ring1)

/-- The original anchored rectangle word computes an isolated crossing at its late interior parameter. -/
private theorem winding_computed_word_crossing_late
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index))) :
    let prepared := embedded.edgeClearance (0 : Fin 4) (3 / 4) (by decide)
    let queries := embedded.crossingQueries 0 (3 / 4) (by decide) prepared
    ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate queries.val.2)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum =
      ((Stokes.VertexWord.boundary windingWord).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate queries.val.1)
          (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum + 4 :=
  Coordinate.vertexWordSum_computed_crossing windingWord windingCoordinates embedded 0 (3 / 4) (by decide)

section

open Purelib.Data
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.List.Minimum (positiveMinimum)

/-- The original rectangle's vertex zero has unit clearance from its two nonincident closed edges.

The left edge has real displacement minus six and the bottom edge has
imaginary displacement minus three. Their other coordinate squares are
nonnegative at every original edge parameter.
-/
private def windingVertexFloor : Boundary.Clearance (by decide)
    (fun index => windingCoordinates (windingWord index)) (windingCoordinates (windingWord 0))
    (fun edge => decide (edge ≠ 0 ∧ Successor.cyclicSuccessor (by decide) edge ≠ 0)) := by
  refine ⟨1, by decide, ?_⟩
  intro edge time _unit kept
  have read (index : Fin 4) : windingCoordinates (windingWord index) = windingCoordinates index :=
    congrArg windingCoordinates (Data.Vector.Basic.vectorOfFn_apply (fun index : Fin 4 => index) index)
  unfold Boundary.point
  dsimp only
  rewrite [read edge, read (Successor.cyclicSuccessor (by decide) edge), read 0]
  change 1 ≤ Norm.Basic.normSq (Boundary.point (by decide) windingCoordinates edge time - windingCoordinates 0)
  have nonincident := of_decide_eq_true kept
  have notLast : edge ≠ 3 := by
    intro same
    subst edge
    exact nonincident.2 (by decide)
  by_cases left : edge = 1
  · subst edge
    have reading : (Boundary.point (by decide) windingCoordinates 1 time).re = -3 :=
      Segment.line_re_of_eq _ _ (by decide) time
    have real : (Boundary.point (by decide) windingCoordinates 1 time - windingCoordinates 0).re = -6 := by
      rewrite [Gaussian.Basic.sub_re, reading]
      decide
    have nonnegative := Arithmetic.sq_nonneg_direct
      (Boundary.point (by decide) windingCoordinates 1 time - windingCoordinates 0).im
    calc
      1 ≤ (-6 : Fraction.Rational) ^ 2 := by decide
      _ = (-6 : Fraction.Rational) ^ 2 + 0 := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) nonnegative
      _ = _ := by unfold Norm.Basic.normSq; rewrite [real]; rfl
  · have bottom : edge = 2 := by
      apply Fin.ext
      have bound := edge.isLt
      have nonzero : edge.val ≠ 0 := fun same => nonincident.1 (Fin.ext same)
      have notLeft : edge.val ≠ 1 := fun same => left (Fin.ext same)
      have notRight : edge.val ≠ 3 := fun same => notLast (Fin.ext same)
      omega0
    subst edge
    have reading : (Boundary.point (by decide) windingCoordinates 2 time).im = -2 :=
      Segment.line_im_of_eq _ _ (by decide) time
    have imaginary : (Boundary.point (by decide) windingCoordinates 2 time - windingCoordinates 0).im = -3 := by
      rewrite [Gaussian.Basic.sub_im, reading]
      decide
    have nonnegative := Arithmetic.sq_nonneg_direct
      (Boundary.point (by decide) windingCoordinates 2 time - windingCoordinates 0).re
    calc
      1 ≤ (-3 : Fraction.Rational) ^ 2 := by decide
      _ = 0 + (-3 : Fraction.Rational) ^ 2 := by ring1
      _ ≤ _ := Arithmetic.add_le_add_right_direct nonnegative _
      _ = _ := by unfold Norm.Basic.normSq; rewrite [imaginary]; rfl

/-- The retained fixture's scalar allowance is one without reducing its quantified distance certificate. -/
private theorem windingVertexFloor_read : windingVertexFloor.val = 1 := rfl

/-- Two paid queries to the left of both incident edges retain winding four on the original anchored word. -/
private theorem winding_vertex_left_sector :
    ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (⟨11 / 4, 3 / 4⟩ : Canonical))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 4 := by
  have compared := Coordinate.vertexWordSum_eq_of_vertex_sides windingWord windingCoordinates 0
    (⟨5 / 2, 1 / 2⟩ : Canonical) ⟨11 / 4, 3 / 4⟩ windingVertexFloor
    (by rewrite [windingVertexFloor_read]; decide) (by rewrite [windingVertexFloor_read]; decide)
    (by decide) (by decide)
  have initial : ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (⟨5 / 2, 1 / 2⟩ : Canonical))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 4 := by decide
  exact compared.trans initial

/-- Two paid queries to the right of both incident edges retain winding zero on the original anchored word. -/
private theorem winding_vertex_right_sector :
    ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (⟨13 / 4, 5 / 4⟩ : Canonical))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 := by
  have compared := Coordinate.vertexWordSum_eq_of_vertex_sides windingWord windingCoordinates 0
    (⟨7 / 2, 3 / 2⟩ : Canonical) ⟨13 / 4, 5 / 4⟩ windingVertexFloor
    (by rewrite [windingVertexFloor_read]; decide) (by rewrite [windingVertexFloor_read]; decide)
    (by decide) (by decide)
  have initial : ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (⟨7 / 2, 3 / 2⟩ : Canonical))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 := by decide
  exact compared.trans initial

/-- Opposite incident-edge signs remain a distinct sector with winding zero on the same original word. -/
private theorem winding_vertex_mixed_sector :
    ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (⟨13 / 4, 3 / 4⟩ : Canonical))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 := by
  have compared := Coordinate.vertexWordSum_eq_of_vertex_sides windingWord windingCoordinates 0
    (⟨7 / 2, 1 / 2⟩ : Canonical) ⟨13 / 4, 3 / 4⟩ windingVertexFloor
    (by rewrite [windingVertexFloor_read]; decide) (by rewrite [windingVertexFloor_read]; decide)
    (by decide) (by decide)
  have initial : ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (⟨7 / 2, 1 / 2⟩ : Canonical))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 := by decide
  exact compared.trans initial

/-- Left-sector chords at the original reflex corner miss both incident supporting lines at every source parameter. -/
private theorem concave_vertex_left_chord (sourceTime queryTime : Fraction.Rational)
    (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    line (concaveCoordinates 2) (concaveCoordinates 3 - concaveCoordinates 2) sourceTime ≠
        line (⟨1, 3 / 4⟩ : Canonical) (⟨7 / 8, 3 / 4⟩ - ⟨1, 3 / 4⟩) queryTime ∧
      line (concaveCoordinates 3) (concaveCoordinates 4 - concaveCoordinates 3) sourceTime ≠
        line (⟨1, 3 / 4⟩ : Canonical) (⟨7 / 8, 3 / 4⟩ - ⟨1, 3 / 4⟩) queryTime :=
  ⟨(show Triangle.SameSide (concaveCoordinates 2) (concaveCoordinates 3)
      (⟨1, 3 / 4⟩ : Canonical) ⟨7 / 8, 3 / 4⟩ by decide).disjoint sourceTime queryTime queryUnit,
    (show Triangle.SameSide (concaveCoordinates 3) (concaveCoordinates 4)
      (⟨1, 3 / 4⟩ : Canonical) ⟨7 / 8, 3 / 4⟩ by decide).disjoint sourceTime queryTime queryUnit⟩

/-- Right-sector chords at the original reflex corner also miss both incident lines with the original parameters. -/
private theorem concave_vertex_right_chord (sourceTime queryTime : Fraction.Rational)
    (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    line (concaveCoordinates 2) (concaveCoordinates 3 - concaveCoordinates 2) sourceTime ≠
        line (⟨1, 5 / 4⟩ : Canonical) (⟨9 / 8, 5 / 4⟩ - ⟨1, 5 / 4⟩) queryTime ∧
      line (concaveCoordinates 3) (concaveCoordinates 4 - concaveCoordinates 3) sourceTime ≠
        line (⟨1, 5 / 4⟩ : Canonical) (⟨9 / 8, 5 / 4⟩ - ⟨1, 5 / 4⟩) queryTime :=
  ⟨(show Triangle.SameSide (concaveCoordinates 2) (concaveCoordinates 3)
      (⟨1, 5 / 4⟩ : Canonical) ⟨9 / 8, 5 / 4⟩ by decide).disjoint sourceTime queryTime queryUnit,
    (show Triangle.SameSide (concaveCoordinates 3) (concaveCoordinates 4)
      (⟨1, 5 / 4⟩ : Canonical) ⟨9 / 8, 5 / 4⟩ by decide).disjoint sourceTime queryTime queryUnit⟩

/-- The common forward direction of the original rectangle corner has both original projections positive. -/
private def windingCornerDirectionOne : Segment.ForwardDirection
    (windingCoordinates 3) (windingCoordinates 0) (windingCoordinates 1) :=
  ⟨⟨-1, 1⟩, by decide, by decide⟩

/-- A different direction at that same original rectangle corner retains both positive projections. -/
private def windingCornerDirectionTwo : Segment.ForwardDirection
    (windingCoordinates 3) (windingCoordinates 0) (windingCoordinates 1) :=
  ⟨⟨-2, 1⟩, by decide, by decide⟩

/-- The first computed pair consumes the original stored vertex floor and common direction. -/
private def windingCornerQueriesOne := windingVertexFloor.cornerQueries (vertex := 0) windingCornerDirectionOne

/-- The second computed pair consumes that same stored floor with a different original common direction. -/
private def windingCornerQueriesTwo := windingVertexFloor.cornerQueries (vertex := 0) windingCornerDirectionTwo

/-- A straight corner computes the two half-unit offsets with opposite strict incident readings. -/
private theorem straight_corner_query_coordinates :
    let direction : Segment.ForwardDirection (⟨-1, 0⟩ : Canonical) 0 ⟨1, 0⟩ :=
      ⟨⟨1, 0⟩, by decide, by decide⟩
    let queries := Collar.cornerQueries direction 1 (by decide)
    queries.val.1.re = 0 ∧ queries.val.1.im = -(1 / 2) ∧
      queries.val.2.re = 0 ∧ queries.val.2.im = 1 / 2 := by
  dsimp only
  rewrite [Collar.cornerQueries_read]
  dsimp only
  simp only [-eq_self, -iff_self, Collar.point_read, Collar.displacementRequest_read,
    Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]
  decide

/-- The original reflex corner computes opposite vertical offsets from its retained common forward direction. -/
private theorem concave_corner_query_coordinates :
    let direction : Segment.ForwardDirection (concaveCoordinates 2) (concaveCoordinates 3)
      (concaveCoordinates 4) := ⟨⟨-2, 0⟩, by decide, by decide⟩
    let queries := Collar.cornerQueries direction 1 (by decide)
    queries.val.1.re = 1 ∧ queries.val.1.im = 7 / 5 ∧
      queries.val.2.re = 1 ∧ queries.val.2.im = 3 / 5 := by
  dsimp only
  rewrite [Collar.cornerQueries_read]
  dsimp only
  simp only [-eq_self, -iff_self, Collar.point_read, Collar.displacementRequest_read,
    Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]
  decide

/-- The first retained rectangle query pair reads the expected four exact rational coordinates. -/
private theorem winding_corner_query_coordinates :
    windingCornerQueriesOne.val.1.re = 10 / 3 ∧ windingCornerQueriesOne.val.1.im = 4 / 3 ∧
      windingCornerQueriesOne.val.2.re = 8 / 3 ∧ windingCornerQueriesOne.val.2.im = 2 / 3 := by
  have reading : windingCornerQueriesOne.val =
      (Collar.point (windingCoordinates 0) windingCornerDirectionOne.val
        (Collar.displacementRequest windingCornerDirectionOne.val windingVertexFloor.val),
       Collar.point (windingCoordinates 0) (-windingCornerDirectionOne.val)
        (Collar.displacementRequest windingCornerDirectionOne.val windingVertexFloor.val)) :=
    Boundary.Clearance.cornerQueries_read (vertex := 0) windingVertexFloor windingCornerDirectionOne
  rewrite [reading, windingVertexFloor_read]
  simp only [-eq_self, -iff_self, Collar.point_read, Collar.displacementRequest_read,
    windingCornerDirectionOne, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]
  decide

/-- The second pair keeps the original floor and changes only the displayed direction and corresponding offsets. -/
private theorem winding_corner_query_coordinates_two :
    windingCornerQueriesTwo.val.1.re = 19 / 6 ∧ windingCornerQueriesTwo.val.1.im = 4 / 3 ∧
      windingCornerQueriesTwo.val.2.re = 17 / 6 ∧ windingCornerQueriesTwo.val.2.im = 2 / 3 := by
  have reading : windingCornerQueriesTwo.val =
      (Collar.point (windingCoordinates 0) windingCornerDirectionTwo.val
        (Collar.displacementRequest windingCornerDirectionTwo.val windingVertexFloor.val),
       Collar.point (windingCoordinates 0) (-windingCornerDirectionTwo.val)
        (Collar.displacementRequest windingCornerDirectionTwo.val windingVertexFloor.val)) :=
    Boundary.Clearance.cornerQueries_read (vertex := 0) windingVertexFloor windingCornerDirectionTwo
  rewrite [reading, windingVertexFloor_read]
  simp only [-eq_self, -iff_self, Collar.point_read, Collar.displacementRequest_read,
    windingCornerDirectionTwo, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]
  decide

/-- The same original corner and unit floor retain a direct reference pair with known winding on both sides. -/
private def windingReferenceCornerQueries : Collar.CornerQueries
    (windingCoordinates (windingWord (Predecessor.cyclicPredecessor (by decide) 0)))
    (windingCoordinates (windingWord 0))
    (windingCoordinates (windingWord (Successor.cyclicSuccessor (by decide) 0))) windingVertexFloor.val := by
  refine ⟨(⟨7 / 2, 3 / 2⟩, ⟨5 / 2, 1 / 2⟩), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · rewrite [windingVertexFloor_read]
    decide
  · rewrite [windingVertexFloor_read]
    decide

/-- Two actual computed query pairs have the same left and right winding on the original anchored rectangle. -/
private theorem winding_computed_corner_pairs :
    (((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate windingCornerQueriesTwo.val.2)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum =
      ((Stokes.VertexWord.boundary windingWord).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate windingCornerQueriesOne.val.2)
          (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum) ∧
    (((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate windingCornerQueriesTwo.val.1)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum =
      ((Stokes.VertexWord.boundary windingWord).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate windingCornerQueriesOne.val.1)
          (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum) :=
  Coordinate.vertexWordSum_cornerQueries_eq windingWord windingCoordinates 0 windingVertexFloor
    windingCornerQueriesOne windingCornerQueriesTwo

/-- The second computed pair retains winding four on the left and zero on the right of the original rectangle. -/
private theorem winding_computed_corner_readings :
    ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate windingCornerQueriesTwo.val.2)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 4 ∧
    ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate windingCornerQueriesTwo.val.1)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 := by
  have reference := Coordinate.vertexWordSum_cornerQueries_eq windingWord windingCoordinates 0 windingVertexFloor
    windingReferenceCornerQueries windingCornerQueriesOne
  have leftReading : ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate windingReferenceCornerQueries.val.2)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 4 := by decide
  have rightReading : ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate windingReferenceCornerQueries.val.1)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 := by decide
  exact ⟨winding_computed_corner_pairs.1.trans (reference.1.trans leftReading),
    winding_computed_corner_pairs.2.trans (reference.2.trans rightReading)⟩

/-- The original rectangle's next corner retains a common direction for its incoming left and outgoing down edges. -/
private def windingNextCornerDirection : Segment.ForwardDirection
    (windingCoordinates 0) (windingCoordinates 1) (windingCoordinates 2) :=
  ⟨⟨-1, -1⟩, by decide, by decide⟩

/-- The original concave edge's source corner retains its original incoming and outgoing projections. -/
private def concaveEdgeFirstDirection : Segment.ForwardDirection
    (concaveCoordinates 1) (concaveCoordinates 2) (concaveCoordinates 3) :=
  ⟨⟨-2, 1⟩, by decide, by decide⟩

/-- The original reflex target corner retains the same forward direction on both incident edges. -/
private def concaveEdgeLastDirection : Segment.ForwardDirection
    (concaveCoordinates 2) (concaveCoordinates 3) (concaveCoordinates 4) :=
  ⟨⟨-2, 0⟩, by decide, by decide⟩

/-- Original and reversed requests agree for the rectangle and for the unequal reflex-edge projections. -/
private theorem retained_edge_request_values :
    Collar.edgeRequest (windingCoordinates 0) (windingCoordinates 1)
      windingCornerDirectionOne.val windingNextCornerDirection.val = 1 ∧
    Collar.edgeRequest (windingCoordinates 1) (windingCoordinates 0)
      (-windingNextCornerDirection.val) (-windingCornerDirectionOne.val) = 1 ∧
    Collar.edgeRequest (concaveCoordinates 2) (concaveCoordinates 3)
      concaveEdgeFirstDirection.val concaveEdgeLastDirection.val = 1 / 3 ∧
    Collar.edgeRequest (concaveCoordinates 3) (concaveCoordinates 2)
      (-concaveEdgeLastDirection.val) (-concaveEdgeFirstDirection.val) = 1 / 3 := by
  have rectangle : Collar.edgeRequest (windingCoordinates 0) (windingCoordinates 1)
      windingCornerDirectionOne.val windingNextCornerDirection.val = 1 := by
    rewrite [Collar.edgeRequest_read]
    decide
  have concave : Collar.edgeRequest (concaveCoordinates 2) (concaveCoordinates 3)
      concaveEdgeFirstDirection.val concaveEdgeLastDirection.val = 1 / 3 := by
    rewrite [Collar.edgeRequest_read]
    decide
  exact ⟨rectangle, (Collar.edgeRequest_reverse_neg _ _ _ _).trans rectangle,
    concave, (Collar.edgeRequest_reverse_neg _ _ _ _).trans concave⟩

/-- Both original rectangle offset chords miss both neighboring closed edges at all independent unit parameters. -/
private theorem winding_edge_offset_neighbors (sourceTime queryTime : Fraction.Rational)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    let firstRight := Collar.point (windingCoordinates 0) windingCornerDirectionOne.val (1 / 4)
    let lastRight := Collar.point (windingCoordinates 1) windingNextCornerDirection.val (1 / 4)
    let firstLeft := Collar.point (windingCoordinates 0) (-windingCornerDirectionOne.val) (1 / 4)
    let lastLeft := Collar.point (windingCoordinates 1) (-windingNextCornerDirection.val) (1 / 4)
    (line (windingCoordinates 3) (windingCoordinates 0 - windingCoordinates 3) sourceTime ≠
      line firstRight (lastRight - firstRight) queryTime) ∧
    (line (windingCoordinates 1) (windingCoordinates 2 - windingCoordinates 1) sourceTime ≠
      line firstRight (lastRight - firstRight) queryTime) ∧
    (line (windingCoordinates 3) (windingCoordinates 0 - windingCoordinates 3) sourceTime ≠
      line firstLeft (lastLeft - firstLeft) queryTime) ∧
    (line (windingCoordinates 1) (windingCoordinates 2 - windingCoordinates 1) sourceTime ≠
      line firstLeft (lastLeft - firstLeft) queryTime) :=
  Collar.offset_chord_disjoint_neighbors windingCornerDirectionOne windingNextCornerDirection
    (width := 1 / 4) (by decide) (by rewrite [retained_edge_request_values.1]; decide)
    sourceTime queryTime sourceUnit queryUnit

/-- Both offset chords along the original reflex edge retain complete clearance from both closed neighbors. -/
private theorem concave_edge_offset_neighbors (sourceTime queryTime : Fraction.Rational)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :
    let firstRight := Collar.point (concaveCoordinates 2) concaveEdgeFirstDirection.val (1 / 8)
    let lastRight := Collar.point (concaveCoordinates 3) concaveEdgeLastDirection.val (1 / 8)
    let firstLeft := Collar.point (concaveCoordinates 2) (-concaveEdgeFirstDirection.val) (1 / 8)
    let lastLeft := Collar.point (concaveCoordinates 3) (-concaveEdgeLastDirection.val) (1 / 8)
    (line (concaveCoordinates 1) (concaveCoordinates 2 - concaveCoordinates 1) sourceTime ≠
      line firstRight (lastRight - firstRight) queryTime) ∧
    (line (concaveCoordinates 3) (concaveCoordinates 4 - concaveCoordinates 3) sourceTime ≠
      line firstRight (lastRight - firstRight) queryTime) ∧
    (line (concaveCoordinates 1) (concaveCoordinates 2 - concaveCoordinates 1) sourceTime ≠
      line firstLeft (lastLeft - firstLeft) queryTime) ∧
    (line (concaveCoordinates 3) (concaveCoordinates 4 - concaveCoordinates 3) sourceTime ≠
      line firstLeft (lastLeft - firstLeft) queryTime) :=
  Collar.offset_chord_disjoint_neighbors concaveEdgeFirstDirection concaveEdgeLastDirection
    (width := 1 / 8) (by decide) (by rewrite [retained_edge_request_values.2.2.1]; decide)
    sourceTime queryTime sourceUnit queryUnit

/-- The right rectangle chord meets the extended incoming line beyond its endpoint, preserving the closed-edge scope.

The source parameter is strictly above one, whereas the query parameter
lies inside its chord. Supporting-line disjointness would therefore be
false for this same original geometry and paid width.
-/
private theorem winding_edge_offset_extended_contact :
    (1 : Fraction.Rational) < 13 / 12 ∧
    (0 ≤ (1 / 26 : Fraction.Rational) ∧ (1 / 26 : Fraction.Rational) ≤ 1) ∧
    line (windingCoordinates 3) (windingCoordinates 0 - windingCoordinates 3) (13 / 12) =
      line (Collar.point (windingCoordinates 0) windingCornerDirectionOne.val (1 / 4))
        (Collar.point (windingCoordinates 1) windingNextCornerDirection.val (1 / 4) -
          Collar.point (windingCoordinates 0) windingCornerDirectionOne.val (1 / 4)) (1 / 26) := by
  refine ⟨by decide, by decide, ?_⟩
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Collar.point_read, line, windingCornerDirectionOne,
      windingNextCornerDirection, Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re,
      Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> decide

/-- Every original top-to-bottom rectangle reading has squared separation at least one. -/
private theorem winding_horizontal_pair_floor (firstTime lastTime : Fraction.Rational) :
    1 ≤ Norm.Basic.normSq (Boundary.point (by decide) windingCoordinates 0 firstTime -
      Boundary.point (by decide) windingCoordinates 2 lastTime) := by
  have firstRead : (Boundary.point (by decide) windingCoordinates 0 firstTime).im = 1 :=
    Segment.line_im_of_eq _ _ (by decide) firstTime
  have lastRead : (Boundary.point (by decide) windingCoordinates 2 lastTime).im = -2 :=
    Segment.line_im_of_eq _ _ (by decide) lastTime
  have difference : (Boundary.point (by decide) windingCoordinates 0 firstTime -
      Boundary.point (by decide) windingCoordinates 2 lastTime).im = 3 := by
    rewrite [Gaussian.Basic.sub_im, firstRead, lastRead]
    decide
  have nonnegative := Arithmetic.sq_nonneg_direct
    (Boundary.point (by decide) windingCoordinates 0 firstTime -
      Boundary.point (by decide) windingCoordinates 2 lastTime).re
  calc
    1 ≤ (3 : Fraction.Rational) ^ 2 := by decide
    _ = 0 + (3 : Fraction.Rational) ^ 2 := by ring1
    _ ≤ _ := Arithmetic.add_le_add_right_direct nonnegative _
    _ = _ := by unfold Norm.Basic.normSq; rewrite [difference]; rfl

/-- Every original left-to-right rectangle reading has squared separation at least one. -/
private theorem winding_vertical_pair_floor (firstTime lastTime : Fraction.Rational) :
    1 ≤ Norm.Basic.normSq (Boundary.point (by decide) windingCoordinates 1 firstTime -
      Boundary.point (by decide) windingCoordinates 3 lastTime) := by
  have firstRead : (Boundary.point (by decide) windingCoordinates 1 firstTime).re = -3 :=
    Segment.line_re_of_eq _ _ (by decide) firstTime
  have lastRead : (Boundary.point (by decide) windingCoordinates 3 lastTime).re = 3 :=
    Segment.line_re_of_eq _ _ (by decide) lastTime
  have difference : (Boundary.point (by decide) windingCoordinates 1 firstTime -
      Boundary.point (by decide) windingCoordinates 3 lastTime).re = -6 := by
    rewrite [Gaussian.Basic.sub_re, firstRead, lastRead]
    decide
  have nonnegative := Arithmetic.sq_nonneg_direct
    (Boundary.point (by decide) windingCoordinates 1 firstTime -
      Boundary.point (by decide) windingCoordinates 3 lastTime).im
  calc
    1 ≤ (-6 : Fraction.Rational) ^ 2 := by decide
    _ = (-6 : Fraction.Rational) ^ 2 + 0 := by ring1
    _ ≤ _ := Arithmetic.add_le_add_direct (Basic.le_refl _) nonnegative
    _ = _ := by unfold Norm.Basic.normSq; rewrite [difference]; rfl

/-- One retained unit floor pays every original nonneighboring rectangle pair at independent unit parameters. -/
private theorem winding_nonneighbor_floor : Boundary.NonneighborBound (by decide) windingCoordinates 1 := by
  intro first last nonneighbors firstTime lastTime _firstUnit _lastUnit
  have opposite : last.val = (first.val + 2) % 4 := by
    have firstBound := first.isLt
    have lastBound := last.isLt
    have different : first.val ≠ last.val := fun same => nonneighbors.1 (Fin.ext same)
    have notNext : (first.val + 1) % 4 ≠ last.val := fun same => nonneighbors.2.1
      (Fin.ext ((Successor.cyclicSuccessor_val (by decide) first).trans same))
    have notPrevious : (last.val + 1) % 4 ≠ first.val := fun same => nonneighbors.2.2
      (Fin.ext ((Successor.cyclicSuccessor_val (by decide) last).trans same))
    omega0
  by_cases zero : first = 0
  · subst first
    have target : last = 2 := Fin.ext (opposite.trans (by decide))
    subst last
    exact winding_horizontal_pair_floor firstTime lastTime
  · by_cases one : first = 1
    · subst first
      have target : last = 3 := Fin.ext (opposite.trans (by decide))
      subst last
      exact winding_vertical_pair_floor firstTime lastTime
    · by_cases two : first = 2
      · subst first
        have target : last = 0 := Fin.ext (opposite.trans (by decide))
        subst last
        exact (winding_horizontal_pair_floor lastTime firstTime).trans_eq (Norm.Bounds.normSq_sub_symm _ _)
      · have three : first = 3 := by
          apply Fin.ext
          have bound := first.isLt
          have notZero : first.val ≠ 0 := fun same => zero (Fin.ext same)
          have notOne : first.val ≠ 1 := fun same => one (Fin.ext same)
          have notTwo : first.val ≠ 2 := fun same => two (Fin.ext same)
          omega0
        subst first
        have target : last = 1 := Fin.ext (opposite.trans (by decide))
        subst last
        exact (winding_vertical_pair_floor lastTime firstTime).trans_eq (Norm.Bounds.normSq_sub_symm _ _)

/-- The same original unit floor transports through the retained word's pointwise coordinate readings. -/
private theorem winding_word_nonneighbor_floor : Boundary.NonneighborBound (by decide)
    (fun index => windingCoordinates (windingWord index)) 1 := by
  have wordRead (index : Fin 4) : windingCoordinates (windingWord index) = windingCoordinates index :=
    congrArg windingCoordinates (Data.Vector.Basic.vectorOfFn_apply (fun index : Fin 4 => index) index)
  have pointRead (edge : Fin 4) (time : Fraction.Rational) :
      Boundary.point (by decide) (fun index => windingCoordinates (windingWord index)) edge time =
        Boundary.point (by decide) windingCoordinates edge time := by
    unfold Boundary.point
    dsimp only
    rewrite [wordRead edge, wordRead (Successor.cyclicSuccessor (by decide) edge)]
    rfl
  intro first last nonneighbors firstTime lastTime firstUnit lastUnit
  rewrite [pointRead first firstTime, pointRead last lastTime]
  exact winding_nonneighbor_floor first last nonneighbors firstTime lastTime firstUnit lastUnit

/-- Four retained original rectangle directions are materialized once under the exact anchored-word coordinate view. -/
private def windingOffsetDirections : DependentVector (fun vertex : Fin 4 => Segment.ForwardDirection
    (windingCoordinates (windingWord (Predecessor.cyclicPredecessor (by decide) vertex)))
    (windingCoordinates (windingWord vertex))
    (windingCoordinates (windingWord (Successor.cyclicSuccessor (by decide) vertex)))) :=
  .cons ⟨⟨-1, 1⟩, by decide, by decide⟩
    (.cons ⟨⟨-1, -1⟩, by decide, by decide⟩
      (.cons ⟨⟨1, -1⟩, by decide, by decide⟩ (.cons ⟨⟨1, 1⟩, by decide, by decide⟩ .nil)))

/-- The common width consumes the same stored directions, original word and unit nonneighbor floor. -/
private def windingOffsetWidth := Collar.widthRequest (by decide)
  (fun index => windingCoordinates (windingWord index)) (fun index => (windingOffsetDirections.get index).val) 1

/-- The original four vertex and edge requests give exact common width one third. -/
private theorem windingOffsetWidth_read : windingOffsetWidth = 1 / 3 := by
  unfold windingOffsetWidth
  rewrite [Collar.widthRequest_read]
  change positiveMinimum
    [min (Collar.displacementRequest ⟨-1, 1⟩ 1)
      (Collar.edgeRequest (windingCoordinates 0) (windingCoordinates 1) ⟨-1, 1⟩ ⟨-1, -1⟩),
    min (Collar.displacementRequest ⟨-1, -1⟩ 1)
      (Collar.edgeRequest (windingCoordinates 1) (windingCoordinates 2) ⟨-1, -1⟩ ⟨1, -1⟩),
    min (Collar.displacementRequest ⟨1, -1⟩ 1)
      (Collar.edgeRequest (windingCoordinates 2) (windingCoordinates 3) ⟨1, -1⟩ ⟨1, 1⟩),
    min (Collar.displacementRequest ⟨1, 1⟩ 1)
      (Collar.edgeRequest (windingCoordinates 3) (windingCoordinates 0) ⟨1, 1⟩ ⟨-1, 1⟩)] = 1 / 3
  simp only [-eq_self, -iff_self, Collar.displacementRequest_read, Collar.edgeRequest_read]
  decide

/-- Every original anchored rectangle vertex has right winding zero and left winding four at the same computed width. -/
private theorem winding_offset_cycle_readings (vertex : Fin 4) :
    ((Stokes.VertexWord.boundary windingWord).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (windingCoordinates (windingWord vertex))
        (windingOffsetDirections.get vertex).val windingOffsetWidth))
      (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 ∧
    ((Stokes.VertexWord.boundary windingWord).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (windingCoordinates (windingWord vertex))
        (-(windingOffsetDirections.get vertex).val) windingOffsetWidth))
      (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 4 := by
  have compared := Coordinate.vertexWordSum_offsets_eq windingWord windingCoordinates
    (fun index => windingOffsetDirections.get index) 1 (by decide) winding_word_nonneighbor_floor 0 vertex
  have initialRight : ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (windingCoordinates (windingWord 0)) (windingOffsetDirections.get 0).val windingOffsetWidth))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 := by
    rewrite [windingOffsetWidth_read, Collar.point_read]
    decide
  have initialLeft : ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (windingCoordinates (windingWord 0)) (-(windingOffsetDirections.get 0).val) windingOffsetWidth))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 4 := by
    rewrite [windingOffsetWidth_read, Collar.point_read]
    decide
  exact ⟨compared.1.trans initialRight, compared.2.trans initialLeft⟩

/-- Every original rectangle vertex preserves both complete side windings between any two positive paid widths. -/
private theorem winding_offset_widths_eq {firstWidth lastWidth : Fraction.Rational}
    (firstPositive : 0 < firstWidth) (lastPositive : 0 < lastWidth)
    (firstPaid : firstWidth ≤ windingOffsetWidth) (lastPaid : lastWidth ≤ windingOffsetWidth) (vertex : Fin 4) :
    (((Stokes.VertexWord.boundary windingWord).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (windingCoordinates (windingWord vertex)) (windingOffsetDirections.get vertex).val lastWidth))
      (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum =
      ((Stokes.VertexWord.boundary windingWord).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (windingCoordinates (windingWord vertex)) (windingOffsetDirections.get vertex).val firstWidth))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum) ∧
    (((Stokes.VertexWord.boundary windingWord).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (windingCoordinates (windingWord vertex)) (-(windingOffsetDirections.get vertex).val) lastWidth))
      (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum =
      ((Stokes.VertexWord.boundary windingWord).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (windingCoordinates (windingWord vertex)) (-(windingOffsetDirections.get vertex).val) firstWidth))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum) :=
  Coordinate.vertexWordSum_offset_widths_eq windingWord windingCoordinates
    (fun index => windingOffsetDirections.get index) 1 (by decide) winding_word_nonneighbor_floor
    firstPositive lastPositive firstPaid lastPaid vertex

/-- The same stored rectangle word has right winding zero and left winding four at every smaller positive width. -/
private theorem winding_offset_paid_readings {width : Fraction.Rational} (positive : 0 < width)
    (paid : width ≤ windingOffsetWidth) (vertex : Fin 4) :
    ((Stokes.VertexWord.boundary windingWord).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (windingCoordinates (windingWord vertex)) (windingOffsetDirections.get vertex).val width))
      (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 ∧
    ((Stokes.VertexWord.boundary windingWord).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (windingCoordinates (windingWord vertex)) (-(windingOffsetDirections.get vertex).val) width))
      (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 4 := by
  have originalPositive : 0 < windingOffsetWidth := by
    rewrite [windingOffsetWidth_read]
    decide
  have compared := winding_offset_widths_eq originalPositive positive (Basic.le_refl _) paid vertex
  have readings := winding_offset_cycle_readings vertex
  exact ⟨compared.1.trans readings.1, compared.2.trans readings.2⟩

/-- The embedded original rectangle word consumes the uniform four-unit side difference at any paid positive width. -/
private theorem winding_offset_side_difference
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index)))
    {width : Fraction.Rational} (positive : 0 < width) (paid : width ≤ windingOffsetWidth) (vertex : Fin 4) :
    ((Stokes.VertexWord.boundary windingWord).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (windingCoordinates (windingWord vertex)) (-(windingOffsetDirections.get vertex).val) width))
      (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum =
      ((Stokes.VertexWord.boundary windingWord).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (windingCoordinates (windingWord vertex)) (windingOffsetDirections.get vertex).val width))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum + 4 :=
  Coordinate.vertexWordSum_offset_sides_difference windingWord windingCoordinates embedded
    (fun index => windingOffsetDirections.get index) 1 (by decide) winding_word_nonneighbor_floor positive paid vertex

/-- Opposite midpoint offsets meet the selected original edge, so that edge cannot enter the other-edge exclusion. -/
private theorem winding_offset_selected_contact (width : Fraction.Rational) :
    let first := windingCoordinates (windingWord 0)
    let last := windingCoordinates (windingWord 1)
    let firstDirection := (windingOffsetDirections.get 0).val
    let lastDirection := (windingOffsetDirections.get 1).val
    let right := line (Collar.point first firstDirection width)
      (Collar.point last lastDirection width - Collar.point first firstDirection width) (1 / 2)
    let left := line (Collar.point first (-firstDirection) width)
      (Collar.point last (-lastDirection) width - Collar.point first (-firstDirection) width) (1 / 2)
    line right (left - right) (1 / 2) = line first (last - first) (1 / 2) := by
  dsimp only
  rewrite [Collar.point_line, Collar.point_line_neg, Collar.point_neg_direction, Collar.point_line_width]
  have half : (1 / 2 : Fraction.Rational) * (-2) = -1 := by decide
  have zero : width + (1 / 2) * (-width - width) = 0 := by
    calc
      _ = width * (1 + (1 / 2) * (-2)) := by ring1
      _ = 0 := by
        rewrite [half]
        ring1
  rewrite [zero, Collar.point_zero]
  rfl

/-- Every query to the right of the rectangle has zero winding, with its imaginary coordinate unrestricted. -/
private theorem winding_exterior_real (query : Canonical) (right : (3 : Fraction.Rational) < query.re) :
    ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 := by
  have bound : ∀ index, (windingCoordinates (windingWord index)).re ≤ 3 := by decide
  apply Coordinate.vertexWordSum_eq_zero_of_real_lt windingWord windingCoordinates query
  intro index
  exact ⟨Basic.le_trans _ _ _ (bound index) right.1,
    fun reverse => right.2 (Basic.le_trans _ _ _ reverse (bound index))⟩

/-- The embedded rectangle consumes the two oriented side alternatives at every positive paid width. -/
private theorem winding_offset_side_pairs
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index)))
    {width : Fraction.Rational} (positive : 0 < width) (paid : width ≤ windingOffsetWidth) (vertex : Fin 4) :
    let total (query : Canonical) : Int := ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum
    let right := total (Collar.point (windingCoordinates (windingWord vertex))
      (windingOffsetDirections.get vertex).val width)
    let left := total (Collar.point (windingCoordinates (windingWord vertex))
      (-(windingOffsetDirections.get vertex).val) width)
    (right = 0 ∧ left = 4) ∨ (right = -4 ∧ left = 0) :=
  Coordinate.vertexWordSum_offset_side_pairs windingWord windingCoordinates embedded
    (fun index => windingOffsetDirections.get index) 1 (by decide) winding_word_nonneighbor_floor positive paid vertex

/-- Anchored reversal exchanges the two original queries and exhibits the necessary clockwise alternative. -/
private theorem winding_clockwise_offset_pair :
    let values := Data.Vector.Basic.vectorOfFn (fun index : Fin 4 => windingWord (Reversal.index (by decide) index))
    let total (query : Canonical) : Int := ((Stokes.VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum
    total (Collar.point (windingCoordinates (windingWord 0))
      (-(windingOffsetDirections.get 0).val) windingOffsetWidth) = -4 ∧
    total (Collar.point (windingCoordinates (windingWord 0))
      (windingOffsetDirections.get 0).val windingOffsetWidth) = 0 := by
  dsimp only
  rewrite [windingOffsetWidth_read, Collar.point_read, Collar.point_read]
  decide

/-- Every closed original rectangle edge avoids the origin by its retained constant nonzero coordinate. -/
private theorem winding_origin_off (edge : Fin 4) (time : Fraction.Rational)
    (_unit : 0 ≤ time ∧ time ≤ 1) :
    Boundary.point (by decide) (fun index => windingCoordinates (windingWord index)) edge time ≠ 0 := by
  let coordinates := fun index => windingCoordinates (windingWord index)
  have fixed : ∀ edge : Fin 4,
      ((coordinates edge).re = (coordinates (Successor.cyclicSuccessor (by decide) edge)).re ∧
        (coordinates edge).re ≠ 0) ∨
      ((coordinates edge).im = (coordinates (Successor.cyclicSuccessor (by decide) edge)).im ∧
        (coordinates edge).im ≠ 0) := by decide
  intro same
  rcases fixed edge with realFixed | imaginaryFixed
  · have reading := Segment.line_re_of_eq (coordinates edge)
      (coordinates (Successor.cyclicSuccessor (by decide) edge)) realFixed.1 time
    exact realFixed.2 (reading.symm.trans (congrArg (fun point : Canonical => point.re) same))
  · have reading := Segment.line_im_of_eq (coordinates edge)
      (coordinates (Successor.cyclicSuccessor (by decide) edge)) imaginaryFixed.1 time
    exact imaginaryFixed.2 (reading.symm.trans (congrArg (fun point : Canonical => point.im) same))

/-- The rectangle's original winding-four reference fixes its positive side pair without computed side readings. -/
private theorem winding_positive_side_pair
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index)))
    (vertex : Fin 4) :
    let total (query : Canonical) : Int := ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum
    total (Collar.point (windingCoordinates (windingWord vertex))
      (windingOffsetDirections.get vertex).val windingOffsetWidth) = 0 ∧
    total (Collar.point (windingCoordinates (windingWord vertex))
      (-(windingOffsetDirections.get vertex).val) windingOffsetWidth) = 4 :=
  Coordinate.vertexWordSum_positive_side_pair windingWord windingCoordinates embedded
    (fun index => windingOffsetDirections.get index) 1 (by decide) winding_word_nonneighbor_floor
    0 winding_origin_off (by decide) vertex

/-- Every off-boundary rectangle query has zero or four winding, including arbitrary rational query coordinates. -/
private theorem winding_arbitrary_query
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index)))
    (query : Canonical)
    (off : ∀ (edge : Fin 4) (time : Fraction.Rational), (0 ≤ time ∧ time ≤ 1) →
      Boundary.point (by decide) (fun index => windingCoordinates (windingWord index)) edge time ≠ query) :
    let total (point : Canonical) : Int := ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate point)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum
    total query = 0 ∨ total query = 4 :=
  Coordinate.vertexWordSum_query_eq_zero_or_four windingWord windingCoordinates embedded
    (fun index => windingOffsetDirections.get index) 1 (by decide) winding_word_nonneighbor_floor
    0 winding_origin_off (by decide) query off

/-- Extract the original accepted payload and its branch identity from a retained successful search. -/
private def acceptedSelection {count active : Nat} {coordinates : Fin count → Canonical}
    {vertices : Data.Vector (Fin count) active} (prepared : Ear.Filling.Prepared coordinates vertices)
    (success : selectedPosition prepared.val ≠ none) :
    {selected : Ear.Filling.Selected prepared // prepared.val.2 = .inl selected} := by
  cases decision : prepared.val.2 with
  | inl selected => exact ⟨selected, rfl⟩
  | inr rejected =>
    have missing : selectedPosition prepared.val = none := by
      unfold selectedPosition
      rewrite [decision]
      rfl
    exact (success missing).elim

/-- The clipping step retains the same original rectangle search, selected payload and computed deletion. -/
private def windingClip : Ear.Filling.Clip windingCoordinates 0 :=
  let prepared : Ear.Filling.Prepared windingCoordinates windingWord := ⟨windingSearch, rfl⟩
  let selected := acceptedSelection prepared (by
    rewrite [winding_selected]
    intro same
    cases same)
  Ear.Filling.Clip.ofPrepared 0 windingCoordinates windingWord prepared selected.val selected.property

/-- The actual selected rectangle clip derives child winding zero at its removed corner internally. -/
private theorem winding_clip_corner_zero
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index))) :
    ((Stokes.VertexWord.boundary windingClip.reduced).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate windingClip.selected.2.val.corner.triangle.second)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 :=
  windingClip.reduced_winding_at_corner_eq_zero embedded 0 winding_origin_off (by decide)

/-- The same actual clip constructs a fresh positive child reference although the old origin loses winding four. -/
private theorem winding_clip_fresh_reference
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index))) :
    ∃ query : Canonical,
      (∀ (edge : Fin 3) (time : Fraction.Rational), (0 ≤ time ∧ time ≤ 1) →
        Boundary.point (by decide) (fun index => windingCoordinates (windingClip.reduced index)) edge time ≠ query) ∧
      ((Stokes.VertexWord.boundary windingClip.reduced).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate query)
          (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 4 :=
  windingClip.reduced_positive embedded 0 winding_origin_off (by decide)

/-- The original rectangle has a positive exposed corner without supplied directions or a separation floor. -/
private theorem winding_positive_exposed_corner
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index))) :
    ∃ position : Fin 4, 0 < (Ear.Corner.ofVertices 4 windingCoordinates windingWord position).area :=
  Ear.Corner.exists_positive windingCoordinates windingWord embedded 0 winding_origin_off (by decide)

/-- Extract the original successful mesh and trace with their exact identity to the retained outcome. -/
private def acceptedFilling {count remaining : Nat} {coordinates : Fin count → Canonical}
    {vertices : Data.Vector (Fin count) (remaining + 3)} (result : Ear.Filling.Result coordinates vertices)
    (successful : (fillingSummary result).1 = true) :
    {retained : Ear.Filling.Success coordinates vertices // result = .inl retained} := by
  cases result with
  | inl retained => exact ⟨retained, rfl⟩
  | inr stopped => cases successful

/-- The original filling worker runs once on the exact child word retained by the rectangle clip. -/
private def windingChildResult := Ear.Filling.prepare 0 windingCoordinates windingClip.reduced

/-- The same retained child outcome is successful without a supplied triangulation certificate. -/
private theorem winding_child_result_successful : (fillingSummary windingChildResult).1 = true := by decide

/-- Read the original child certificate from its actual successful outcome without rebuilding the mesh. -/
private def windingChildFilled := (acceptedFilling windingChildResult winding_child_result_successful).val.1

/-- Every actual child face contributes zero at all admissible queries of the original removed rectangle ear. -/
private theorem winding_clip_child_face_zero
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index)))
    (query : Canonical)
    (sides : let triangle := windingClip.selected.2.val.corner.triangle
      0 ≤ Triangle.determinant triangle.first triangle.second query ∧
        0 ≤ Triangle.determinant triangle.second triangle.third query ∧
          0 < Triangle.determinant triangle.third triangle.first query) (face : Fin 1) :
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (windingCoordinates (windingChildFilled.val.faces face).first)
      (windingCoordinates (windingChildFilled.val.faces face).second)).doubledWinding +
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (windingCoordinates (windingChildFilled.val.faces face).second)
      (windingCoordinates (windingChildFilled.val.faces face).third)).doubledWinding +
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (windingCoordinates (windingChildFilled.val.faces face).third)
      (windingCoordinates (windingChildFilled.val.faces face).first)).doubledWinding = 0 :=
  windingClip.reduced_face_winding_eq_zero_in_ear embedded 0 winding_origin_off (by decide)
    windingChildFilled query sides face

/-- Every actual closed child face excludes the original removed ear above its closing chord. -/
private theorem winding_clip_closed_child_face_excludes_ear
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index)))
    (query : Canonical)
    (sides : let triangle := windingClip.selected.2.val.corner.triangle
      0 ≤ Triangle.determinant triangle.first triangle.second query ∧
        0 ≤ Triangle.determinant triangle.second triangle.third query ∧
          0 < Triangle.determinant triangle.third triangle.first query) (face : Fin 1) :
    ¬Triangle.Contains (windingCoordinates (windingChildFilled.val.faces face).first)
      (windingCoordinates (windingChildFilled.val.faces face).second)
      (windingCoordinates (windingChildFilled.val.faces face).third) query :=
  windingClip.reduced_face_excludes_ear embedded 0 winding_origin_off (by decide)
    windingChildFilled query sides face

/-- The actual removed rectangle corner belongs to no closed face of its retained child filling. -/
private theorem winding_clip_removed_corner_not_in_child
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index)))
    (face : Fin 1) :
    ¬Triangle.Contains (windingCoordinates (windingChildFilled.val.faces face).first)
      (windingCoordinates (windingChildFilled.val.faces face).second)
      (windingCoordinates (windingChildFilled.val.faces face).third)
      windingClip.selected.2.val.corner.triangle.second := by
  apply winding_clip_closed_child_face_excludes_ear embedded _ _ face
  let triangle := windingClip.selected.2.val.corner.triangle
  have positive : 0 < Triangle.determinant triangle.first triangle.second triangle.third :=
    windingClip.selected.2.val.positive.trans_eq windingClip.selected.2.val.corner.area_eq
  refine ⟨?_, ?_, positive.trans_eq (Triangle.determinant_rotate _ _ _).symm⟩
  · have zero : Triangle.determinant triangle.first triangle.second triangle.second = 0 := by
      unfold Triangle.determinant
      ring1
    exact (Fraction.Order.Basic.le_refl 0).trans_eq zero.symm
  · have zero : Triangle.determinant triangle.second triangle.third triangle.second = 0 := by
      unfold Triangle.determinant
      ring1
    exact (Fraction.Order.Basic.le_refl 0).trans_eq zero.symm

/-- Actual closed child faces can meet the original removed rectangle ear only on its retained closing chord. -/
private theorem winding_clip_child_face_meets_ear_on_chord
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index)))
    (face : Fin 1) (query : Canonical)
    (earMember : let triangle := windingClip.selected.2.val.corner.triangle
      Triangle.Contains triangle.first triangle.second triangle.third query)
    (childMember : Triangle.Contains (windingCoordinates (windingChildFilled.val.faces face).first)
      (windingCoordinates (windingChildFilled.val.faces face).second)
      (windingCoordinates (windingChildFilled.val.faces face).third) query) :
    ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧
      line windingClip.selected.2.val.corner.triangle.first
        (windingClip.selected.2.val.corner.triangle.third - windingClip.selected.2.val.corner.triangle.first)
        time = query :=
  windingClip.reduced_face_ear_meeting embedded 0 winding_origin_off (by decide)
    windingChildFilled face query earMember childMember

/-- Reinsert the original rectangle ear once around the same actual successful child cache. -/
private def windingReinserted := Ear.Filling.reinsert windingClip
  (acceptedFilling windingChildResult winding_child_result_successful).val

/-- Every face of the actual reconstructed rectangle retains three positions in its original active word. -/
private theorem winding_reinserted_face_supported (face : Fin 2) :
    ∃ first second third : Fin 4, windingReinserted.1.val.faces face =
      ⟨windingWord first, windingWord second, windingWord third⟩ :=
  windingReinserted.2.face_vertices_supported face

/-- Original rectangle vertices belong to its actual reconstructed faces exactly at their indexed corners. -/
private theorem winding_reinserted_vertex_in_face_iff
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index)))
    (face : Fin 2) (position : Fin 4) :
    Triangle.Contains (windingCoordinates (windingReinserted.1.val.faces face).first)
      (windingCoordinates (windingReinserted.1.val.faces face).second)
      (windingCoordinates (windingReinserted.1.val.faces face).third)
      (windingCoordinates (windingWord position)) ↔
    CornerWalks.OrientedTriangle.ContainsVertex (windingReinserted.1.val.faces face) (windingWord position) :=
  windingReinserted.2.vertex_in_face_iff embedded 0 winding_origin_off (by decide) face position

/-- Retain one original successor orbit for both complementary rectangle boundary arcs. -/
private def windingArcsOrbit := Bijection.Orbit.ofPermutation (Successor.bijection (by decide : 0 < 4)) (0 : Fin 4)

/-- The same retained rectangle orbit has the original four bounded positions. -/
private theorem winding_arcs_orbit_length : windingArcsOrbit.labels.length = 4 :=
  windingArcsOrbit.length_eq_of_singleCycle (Successor.bijection_isSingleCycle (by decide))

/-- Select the opposite original rectangle position using its retained orbit length readback. -/
private def windingArcsCut : Fin windingArcsOrbit.labels.length :=
  ⟨2, Eq.mpr (congrArg (fun length => 2 < length) winding_arcs_orbit_length) (by decide)⟩

/-- The actual cached cut reads the original opposite rectangle position. -/
private theorem winding_arcs_cut_read : windingArcsOrbit.get windingArcsCut = 2 :=
  (windingArcsOrbit.get_eq windingArcsCut).trans (by decide)

/-- Materialize the first rectangle arc from the same original word and retained orbit. -/
private def windingArcTo := Stokes.VertexWord.arcTo (by decide) windingWord windingArcsOrbit windingArcsCut

/-- Materialize the complementary rectangle arc from the same retained original orbit. -/
private def windingArcFrom := Stokes.VertexWord.arcFrom (by decide) windingWord windingArcsOrbit windingArcsCut

/-- The first actual rectangle arc retains its original base and opposite endpoint labels. -/
private theorem winding_arc_to_endpoints :
    windingArcTo ⟨0, Nat.zero_lt_succ windingArcsCut.val⟩ = windingWord 0 ∧
      windingArcTo (Fin.last windingArcsCut.val) = windingWord 2 :=
  ⟨Stokes.VertexWord.arcTo_first (by decide) windingWord windingArcsOrbit windingArcsCut,
    (Stokes.VertexWord.arcTo_last (by decide) windingWord windingArcsOrbit windingArcsCut).trans
      (congrArg (fun index => windingWord index) winding_arcs_cut_read)⟩

/-- The complementary actual rectangle arc retains the same opposite endpoint and original closing base. -/
private theorem winding_arc_from_endpoints :
    windingArcFrom ⟨0, Nat.zero_lt_succ (windingArcsOrbit.labels.length - windingArcsCut.val)⟩ = windingWord 2 ∧
      windingArcFrom (Fin.last (windingArcsOrbit.labels.length - windingArcsCut.val)) = windingWord 0 :=
  ⟨(Stokes.VertexWord.arcFrom_first (by decide) windingWord windingArcsOrbit windingArcsCut).trans
      (congrArg (fun index => windingWord index) winding_arcs_cut_read),
    Stokes.VertexWord.arcFrom_last (by decide) windingWord windingArcsOrbit windingArcsCut⟩

/-- Both actual rectangle arcs have at least three vertices and strictly fewer vertices than the parent. -/
private theorem winding_arc_counts :
    3 ≤ windingArcsCut.val + 1 ∧ 3 ≤ windingArcsOrbit.labels.length - windingArcsCut.val + 1 ∧
      windingArcsCut.val + 1 < 4 ∧ windingArcsOrbit.labels.length - windingArcsCut.val + 1 < 4 := by
  apply Stokes.VertexWord.arc_counts (by decide) windingArcsOrbit windingArcsCut
  · rewrite [winding_arcs_cut_read]
    decide
  · rewrite [winding_arcs_cut_read]
    decide
  · rewrite [winding_arcs_cut_read]
    decide

/-- Every ordinary first-arc edge reads the same original rectangle edge at its retained parameter. -/
private theorem winding_arc_to_points (edge : Fin windingArcsCut.val) (time : Fraction.Rational) :
    Boundary.point (Nat.zero_lt_succ windingArcsCut.val)
      (fun index => windingCoordinates (windingArcTo index)) edge.castSucc time =
        Boundary.point (by decide) (fun index => windingCoordinates (windingWord index))
          (windingArcsOrbit.get ⟨edge.val, Nat.lt_trans edge.isLt windingArcsCut.isLt⟩) time :=
  Boundary.point_arcTo (by decide) windingCoordinates windingWord windingArcsOrbit windingArcsCut edge time

/-- Every ordinary complementary-arc edge preserves its original rectangle edge, including the old return. -/
private theorem winding_arc_from_points
    (edge : Fin (windingArcsOrbit.labels.length - windingArcsCut.val)) (time : Fraction.Rational) :
    Boundary.point (Nat.zero_lt_succ (windingArcsOrbit.labels.length - windingArcsCut.val))
      (fun index => windingCoordinates (windingArcFrom index)) edge.castSucc time =
        Boundary.point (by decide) (fun index => windingCoordinates (windingWord index))
          (windingArcsOrbit.get ⟨windingArcsCut.val + edge.val,
            (Nat.add_lt_add_left edge.isLt windingArcsCut.val).trans_eq
              (Nat.add_sub_of_le (Nat.le_of_lt windingArcsCut.isLt))⟩) time :=
  Boundary.point_arcFrom (by decide) windingCoordinates windingWord windingArcsOrbit windingArcsCut edge time

/-- The first actual rectangle arc closes on its retained opposite-to-base chord. -/
private theorem winding_arc_to_closing (time : Fraction.Rational) :
    Boundary.point (Nat.zero_lt_succ windingArcsCut.val)
      (fun index => windingCoordinates (windingArcTo index)) (Fin.last windingArcsCut.val) time =
        line (windingCoordinates (windingWord (windingArcsOrbit.get windingArcsCut)))
          (windingCoordinates (windingWord 0) -
            windingCoordinates (windingWord (windingArcsOrbit.get windingArcsCut))) time :=
  Boundary.point_arcTo_last (by decide) windingCoordinates windingWord windingArcsOrbit windingArcsCut time

/-- The complementary actual rectangle arc closes on the same original chord in the opposite direction. -/
private theorem winding_arc_from_closing (time : Fraction.Rational) :
    Boundary.point (Nat.zero_lt_succ (windingArcsOrbit.labels.length - windingArcsCut.val))
      (fun index => windingCoordinates (windingArcFrom index))
      (Fin.last (windingArcsOrbit.labels.length - windingArcsCut.val)) time =
        line (windingCoordinates (windingWord 0))
          (windingCoordinates (windingWord (windingArcsOrbit.get windingArcsCut)) -
            windingCoordinates (windingWord 0)) time :=
  Boundary.point_arcFrom_last (by decide) windingCoordinates windingWord windingArcsOrbit windingArcsCut time

/-- Extract the same positive corner and blocker from an actual retained vertex rejection. -/
private def retainedVertexRejection {count active expected : Nat} {coordinates : Fin count → Canonical}
    {vertices : Data.Vector (Fin count) active} {position : Fin active}
    (result : PSum (Ear.Candidate coordinates vertices position) (Ear.Obstruction coordinates vertices position))
    (found : blockedVertex result = some expected) :
    (corner : {corner : Ear.Corner coordinates vertices position // 0 < corner.area}) ×
      {blocked : (index : Fin active) × Ear.VertexFailure corner.val index //
        result = .inr (.vertex corner.val corner.property blocked)} := by
  cases result with
  | inl candidate => cases found
  | inr obstruction =>
      cases obstruction with
      | orientation corner nonpositive => cases found
      | vertex corner positive blocked => exact ⟨⟨corner, positive⟩, ⟨blocked, rfl⟩⟩

/-- Retain the original second rejected concave corner and its actual blocker without another point scan. -/
private def concaveRejected := retainedVertexRejection (concaveEarSearch.1.get 1) concave_second_obstruction

/-- The actual concave rejection supplies a maximal original blocker with a boundary-disjoint open diagonal. -/
private theorem concave_maximal_blocker_diagonal
    (embedded : Boundary.Embedded (by decide) (fun index => concaveCoordinates (concaveWord index))) :
    let corner := concaveRejected.1.val
    ∃ selected, ∃ _ : Ear.VertexFailure corner selected,
      (∀ index, Ear.VertexFailure corner index →
        Triangle.determinant corner.triangle.third corner.triangle.first (concaveCoordinates (concaveWord index)) ≤
          Triangle.determinant corner.triangle.third corner.triangle.first
            (concaveCoordinates (concaveWord selected))) ∧
        ∀ (edge : Fin 5) (edgeTime diagonalTime : Fraction.Rational),
          (0 ≤ edgeTime ∧ edgeTime ≤ 1) → (0 < diagonalTime ∧ diagonalTime < 1) →
            Boundary.point (by decide) (fun index => concaveCoordinates (concaveWord index)) edge edgeTime ≠
              line corner.triangle.second (concaveCoordinates (concaveWord selected) - corner.triangle.second)
                diagonalTime := by
  let corner := concaveRejected.1.val
  obtain ⟨selected, blocked, maximal⟩ := corner.exists_maximal_blocker
    concaveRejected.2.val.1 concaveRejected.2.val.2
  refine ⟨selected, blocked, maximal, ?_⟩
  intro edge edgeTime diagonalTime edgeUnit diagonalInterior
  exact corner.maximal_blocker_diagonal_no_interior_meeting concaveRejected.1.property embedded
    selected blocked maximal edge edgeUnit diagonalInterior

/-- The retained rectangle chord's open interior misses every original closed boundary edge. -/
private theorem winding_arc_diagonal_apart (edge : Fin 4) (edgeTime chordTime : Fraction.Rational)
    (_edgeUnit : 0 ≤ edgeTime ∧ edgeTime ≤ 1) (chordInterior : 0 < chordTime ∧ chordTime < 1) :
    Boundary.point (by decide) (fun index => windingCoordinates (windingWord index)) edge edgeTime ≠
      line (windingCoordinates (windingWord 0))
        (windingCoordinates (windingWord (windingArcsOrbit.get windingArcsCut)) -
          windingCoordinates (windingWord 0)) chordTime := by
  intro same
  rewrite [winding_arcs_cut_read] at same
  let first := windingCoordinates (windingWord edge)
  let last := windingCoordinates (windingWord (Successor.cyclicSuccessor (by decide) edge))
  let start := windingCoordinates (windingWord 0)
  let finish := windingCoordinates (windingWord 2)
  have endpointReadings : ∀ edge : Fin 4,
      let first := windingCoordinates (windingWord edge)
      let last := windingCoordinates (windingWord (Successor.cyclicSuccessor (by decide) edge))
      (Triangle.determinant first last start = 0 ∧ 0 < Triangle.determinant first last finish) ∨
        (0 < Triangle.determinant first last start ∧ Triangle.determinant first last finish = 0) := by decide
  have diagonalPositive : 0 < Triangle.determinant first last (line start (finish - start) chordTime) := by
    have reading := Triangle.determinant_line first last start finish chordTime
    rcases endpointReadings edge with starts | finishes
    · rewrite [starts.1] at reading
      exact (Arithmetic.mul_pos_direct chordInterior.1 starts.2).trans_eq (reading.trans (by ring1)).symm
    · rewrite [finishes.2] at reading
      exact (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct chordInterior.2) finishes.1).trans_eq
        (reading.trans (by ring1)).symm
  have boundaryZero : Triangle.determinant first last
      (Boundary.point (by decide) (fun index => windingCoordinates (windingWord index)) edge edgeTime) = 0 := by
    change Triangle.determinant first last (line first (last - first) edgeTime) = 0
    rewrite [Triangle.determinant_line]
    unfold Triangle.determinant
    ring1
  exact diagonalPositive.ne' ((congrArg (Triangle.determinant first last) same).symm.trans boundaryZero)

/-- Both actual retained rectangle arc words inherit embeddedness from their original boundary. -/
private theorem winding_arcs_embedded
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index))) :
    Boundary.Embedded (Nat.zero_lt_succ windingArcsCut.val)
        (fun index => windingCoordinates (windingArcTo index)) ∧
      Boundary.Embedded (Nat.zero_lt_succ (windingArcsOrbit.labels.length - windingArcsCut.val))
        (fun index => windingCoordinates (windingArcFrom index)) :=
  Boundary.Embedded.arcs (by decide) windingCoordinates windingWord embedded windingArcsOrbit windingArcsCut
    winding_arc_diagonal_apart

/-- The two actual retained rectangle arcs add to the original winding at every rational Gaussian query. -/
private theorem winding_arcs_winding_sum (query : Canonical) :
    ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum =
      ((Stokes.VertexWord.boundary windingArcTo).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate query)
          (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum +
        ((Stokes.VertexWord.boundary windingArcFrom).map fun edge =>
          (Path.Segment.segment (Translated.translatedCoordinate query)
            (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum :=
  edgeSum_arcs (Translated.translatedCoordinate query) windingCoordinates
    (by decide) windingWord windingArcsOrbit windingArcsCut

/-- The original rectangle's retained open diagonal has winding four at its exact midpoint. -/
private theorem winding_arc_midpoint_four :
    ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate
        (line (windingCoordinates (windingWord 0))
          (windingCoordinates (windingWord (windingArcsOrbit.get windingArcsCut)) -
            windingCoordinates (windingWord 0)) (1 / 2)))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 4 := by
  have endpoint := congrArg (fun index => windingCoordinates (windingWord index)) winding_arcs_cut_read
  have pointRead := congrArg (fun finish =>
    line (windingCoordinates (windingWord 0)) (finish - windingCoordinates (windingWord 0)) (1 / 2)) endpoint
  have totalRead := congrArg (fun query => ((Stokes.VertexWord.boundary windingWord).map fun edge =>
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum) pointRead
  exact totalRead.trans (by decide)

/-- Both actual rectangle arc words construct their own off-boundary winding-four queries. -/
private theorem winding_arcs_positive_references
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index))) :
    (∃ query : Canonical,
      (∀ (edge : Fin (windingArcsCut.val + 1)) (parameter : Fraction.Rational),
        (0 ≤ parameter ∧ parameter ≤ 1) → Boundary.point (Nat.zero_lt_succ windingArcsCut.val)
          (fun index => windingCoordinates (windingArcTo index)) edge parameter ≠ query) ∧
      ((Stokes.VertexWord.boundary windingArcTo).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate query)
          (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 4) ∧
    (∃ query : Canonical,
      (∀ (edge : Fin (windingArcsOrbit.labels.length - windingArcsCut.val + 1)) (parameter : Fraction.Rational),
        (0 ≤ parameter ∧ parameter ≤ 1) →
          Boundary.point (Nat.zero_lt_succ (windingArcsOrbit.labels.length - windingArcsCut.val))
            (fun index => windingCoordinates (windingArcFrom index)) edge parameter ≠ query) ∧
      ((Stokes.VertexWord.boundary windingArcFrom).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate query)
          (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 4) :=
  Coordinate.vertexWordSum_arcs_positive windingWord windingCoordinates embedded windingArcsOrbit windingArcsCut
    winding_arc_diagonal_apart (1 / 2) (by decide) winding_arc_midpoint_four

/-- Each retained rectangle arc excludes the opposite original interior vertex of the other arc.

The two scalar iteration readbacks locate the original vertices in the
same stored orbit. Endpoint-only contact of its retained arc position maps
then supplies the original-position exclusions for the geometric laws.
-/
private theorem winding_arcs_opposite_vertices_off
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index))) :
    (∀ (edge : Fin (windingArcsCut.val + 1)) (parameter : Fraction.Rational),
      (0 ≤ parameter ∧ parameter ≤ 1) → Boundary.point (Nat.zero_lt_succ windingArcsCut.val)
        (fun index => windingCoordinates (windingArcTo index)) edge parameter ≠ windingCoordinates (windingWord 3)) ∧
      (∀ (edge : Fin (windingArcsOrbit.labels.length - windingArcsCut.val + 1)) (parameter : Fraction.Rational),
        (0 ≤ parameter ∧ parameter ≤ 1) →
          Boundary.point (Nat.zero_lt_succ (windingArcsOrbit.labels.length - windingArcsCut.val))
            (fun index => windingCoordinates (windingArcFrom index)) edge parameter ≠
              windingCoordinates (windingWord 1)) := by
  have cutValue : windingArcsCut.val = 2 := rfl
  have suffixLength : windingArcsOrbit.labels.length - windingArcsCut.val = 2 := by
    exact (congrArg₂ Nat.sub winding_arcs_orbit_length cutValue).trans (by decide : 4 - 2 = 2)
  let toTip : Fin (windingArcsCut.val + 1) := ⟨1, by change 1 < 2 + 1; decide⟩
  let fromTip : Fin (windingArcsOrbit.labels.length - windingArcsCut.val + 1) :=
    ⟨1, by rewrite [suffixLength]; decide⟩
  have toRead : windingArcsOrbit.get
      ⟨toTip.val, Nat.lt_of_lt_of_le toTip.isLt (Nat.succ_le_of_lt windingArcsCut.isLt)⟩ = 1 := by
    rewrite [windingArcsOrbit.get_eq]
    change Bijection.iterateForward (Successor.bijection (by decide : 0 < 4)) 1 (0 : Fin 4) = 1
    decide
  have fromRead : Stokes.VertexWord.arcPosition (by decide) windingArcsOrbit windingArcsOrbit.labels.length rfl
      ⟨windingArcsCut.val + fromTip.val, by
        change 2 + 1 < windingArcsOrbit.labels.length + 1
        rewrite [winding_arcs_orbit_length]
        decide⟩ = 3 := by
    rewrite [Stokes.VertexWord.arcPosition_eq_iterate]
    change Bijection.iterateForward (Successor.bijection (by decide : 0 < 4)) 3 (0 : Fin 4) = 3
    decide
  constructor
  · apply Boundary.Embedded.vertex_off_arcTo (by decide) windingCoordinates windingWord embedded
      windingArcsOrbit windingArcsCut winding_arc_diagonal_apart 3
    intro index same
    have contact := Stokes.VertexWord.arc_positions_meeting (by decide) windingArcsOrbit windingArcsCut
      index fromTip (same.trans fromRead.symm)
    rcases contact with atCut | atBase
    · have impossible : (1 : Nat) = 0 := atCut.2
      exact (by decide : (1 : Nat) ≠ 0) impossible
    · have impossible : (1 : Nat) = 2 := atBase.2.trans suffixLength
      exact (by decide : (1 : Nat) ≠ 2) impossible
  · apply Boundary.Embedded.vertex_off_arcFrom (by decide) windingCoordinates windingWord embedded
      windingArcsOrbit windingArcsCut winding_arc_diagonal_apart 1
    intro index same
    have contact := Stokes.VertexWord.arc_positions_meeting (by decide) windingArcsOrbit windingArcsCut
      toTip index (toRead.trans same.symm)
    rcases contact with atCut | atBase
    · have impossible : (1 : Nat) = 2 := atCut.1.trans cutValue
      exact (by decide : (1 : Nat) ≠ 2) impossible
    · have impossible : (1 : Nat) = 0 := atBase.1
      exact (by decide : (1 : Nat) ≠ 0) impossible

/-- The retained rectangle arcs have zero winding at their excluded opposite original vertices.

The same original chord midpoint supplies the positive parent reference.
The production zero law consumes each actual arc's full closed-edge
exclusion, with no supplied child winding or side classification.
-/
private theorem winding_arcs_opposite_vertices_zero
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index))) :
    ((Stokes.VertexWord.boundary windingArcTo).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (windingCoordinates (windingWord 3)))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 ∧
      ((Stokes.VertexWord.boundary windingArcFrom).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate (windingCoordinates (windingWord 1)))
          (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 0 := by
  have off := winding_arcs_opposite_vertices_off embedded
  have toZero := Coordinate.vertexWordSum_arcs_zero_at_original_vertex windingWord windingCoordinates embedded
    windingArcsOrbit windingArcsCut winding_arc_diagonal_apart (1 / 2) (by decide) winding_arc_midpoint_four 3
  have fromZero := Coordinate.vertexWordSum_arcs_zero_at_original_vertex windingWord windingCoordinates embedded
    windingArcsOrbit windingArcsCut winding_arc_diagonal_apart (1 / 2) (by decide) winding_arc_midpoint_four 1
  exact ⟨toZero.1 off.1, fromZero.2 off.2⟩

/-- An accepted ear at the first rectangle arc's interior tip identifies the original parent's retained row one.

The supplied child payload belongs to the existing retained arc word.
The lift consumes the same original parent search cache, orbit, splitting
chord and positive midpoint without another candidate producer.
-/
private theorem winding_arc_to_selected_parent
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index)))
    (candidate : Ear.Candidate windingCoordinates windingArcTo
      ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) winding_arc_counts.1⟩) :
    ∃ selected : Ear.Filling.Selected
      (⟨windingSearch, rfl⟩ : Ear.Filling.Prepared windingCoordinates windingWord), selected.1 = 1 := by
  let prepared : Ear.Filling.Prepared windingCoordinates windingWord := ⟨windingSearch, rfl⟩
  let tip : Fin (windingArcsCut.val + 1) :=
    ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) winding_arc_counts.1⟩
  have tipPositive : 0 < tip.val := by change 0 < 1; decide
  have tipBefore : tip.val < windingArcsCut.val :=
    Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_of_succ_le_succ winding_arc_counts.1)
  obtain ⟨selected, same⟩ := Ear.Candidate.selected_of_arcTo windingWord windingCoordinates embedded prepared
    windingArcsOrbit windingArcsCut winding_arc_diagonal_apart (1 / 2) (by decide) winding_arc_midpoint_four
    tip tipPositive tipBefore candidate
  have positionRead : windingArcsOrbit.get
      ⟨tip.val, Nat.lt_of_lt_of_le tip.isLt (Nat.succ_le_of_lt windingArcsCut.isLt)⟩ = 1 := by
    rewrite [windingArcsOrbit.get_eq]
    change Bijection.iterateForward (Successor.bijection (by decide : 0 < 4)) 1 (0 : Fin 4) = 1
    decide
  exact ⟨selected, same.trans positionRead⟩

/-- An accepted complementary-arc ear identifies the original rectangle parent's retained row three.

The same parent search cache receives the complementary lift. Its closed
original position reads three by the retained orbit iteration law, while
the supplied child candidate and both arc words remain unchanged.
-/
private theorem winding_arc_from_selected_parent
    (embedded : Boundary.Embedded (by decide) (fun index => windingCoordinates (windingWord index)))
    (candidate : Ear.Candidate windingCoordinates windingArcFrom
      ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) winding_arc_counts.2.1⟩) :
    ∃ selected : Ear.Filling.Selected
      (⟨windingSearch, rfl⟩ : Ear.Filling.Prepared windingCoordinates windingWord), selected.1 = 3 := by
  let prepared : Ear.Filling.Prepared windingCoordinates windingWord := ⟨windingSearch, rfl⟩
  let tip : Fin (windingArcsOrbit.labels.length - windingArcsCut.val + 1) :=
    ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) winding_arc_counts.2.1⟩
  have tipPositive : 0 < tip.val := by change 0 < 1; decide
  have tipBefore : tip.val < windingArcsOrbit.labels.length - windingArcsCut.val :=
    Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_of_succ_le_succ winding_arc_counts.2.1)
  obtain ⟨selected, same⟩ := Ear.Candidate.selected_of_arcFrom windingWord windingCoordinates embedded prepared
    windingArcsOrbit windingArcsCut winding_arc_diagonal_apart (1 / 2) (by decide) winding_arc_midpoint_four
    tip tipPositive tipBefore candidate
  have positionRead : Stokes.VertexWord.arcPosition (by decide) windingArcsOrbit windingArcsOrbit.labels.length rfl
      ⟨windingArcsCut.val + tip.val, by
        change 2 + 1 < windingArcsOrbit.labels.length + 1
        rewrite [winding_arcs_orbit_length]
        decide⟩ = 3 := by
    rewrite [Stokes.VertexWord.arcPosition_eq_iterate]
    change Bijection.iterateForward (Successor.bijection (by decide : 0 < 4)) 3 (0 : Fin 4) = 3
    decide
  exact ⟨selected, same.trans positionRead⟩

/-- Retain one original successor orbit based at the actual concave rejected corner. -/
private def concaveSplitOrbit := Bijection.Orbit.ofPermutation (Successor.bijection (by decide : 0 < 5)) (1 : Fin 5)

/-- The concave word's original rational query has winding four. -/
private theorem concave_reference_four :
    ((Stokes.VertexWord.boundary concaveWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (⟨1, 1 / 2⟩ : Canonical))
        (concaveCoordinates edge.start) (concaveCoordinates edge.finish)).doubledWinding).sum = 4 := by decide

/-- Every original concave boundary supporting line avoids the same retained reference query. -/
private theorem concave_reference_off (edge : Fin 5) (parameter : Fraction.Rational)
    (_unit : 0 ≤ parameter ∧ parameter ≤ 1) :
    Boundary.point (by decide) (fun index => concaveCoordinates (concaveWord index)) edge parameter ≠
      (⟨1, 1 / 2⟩ : Canonical) := by
  let coordinates := fun index => concaveCoordinates (concaveWord index)
  let next := Successor.cyclicSuccessor (by decide : 0 < 5) edge
  have separated : ∀ edge : Fin 5, Triangle.determinant (coordinates edge)
      (coordinates (Successor.cyclicSuccessor (by decide) edge)) (⟨1, 1 / 2⟩ : Canonical) ≠ 0 := by decide
  intro same
  have zero : Triangle.determinant (coordinates edge) (coordinates next)
      (Boundary.point (by decide) coordinates edge parameter) = 0 := by
    change Triangle.determinant (coordinates edge) (coordinates next)
      (line (coordinates edge) (coordinates next - coordinates edge) parameter) = 0
    rewrite [Triangle.determinant_line]
    unfold Triangle.determinant
    ring1
  exact separated edge ((congrArg (Triangle.determinant (coordinates edge) (coordinates next)) same).symm.trans zero)

/-- The actual concave rejection constructs two smaller embedded positive words from one retained original orbit. -/
private theorem concave_rejection_positive_arcs
    (embedded : Boundary.Embedded (by decide) (fun index => concaveCoordinates (concaveWord index))) :
    ∃ cut : Fin concaveSplitOrbit.labels.length,
      let toWord := Stokes.VertexWord.arcTo (by decide) concaveWord concaveSplitOrbit cut
      let fromWord := Stokes.VertexWord.arcFrom (by decide) concaveWord concaveSplitOrbit cut
      (3 ≤ cut.val + 1 ∧ 3 ≤ concaveSplitOrbit.labels.length - cut.val + 1 ∧
        cut.val + 1 < 5 ∧ concaveSplitOrbit.labels.length - cut.val + 1 < 5) ∧
      Boundary.Embedded (Nat.zero_lt_succ cut.val) (fun index => concaveCoordinates (toWord index)) ∧
      Boundary.Embedded (Nat.zero_lt_succ (concaveSplitOrbit.labels.length - cut.val))
        (fun index => concaveCoordinates (fromWord index)) ∧
      (∃ query : Canonical,
        (∀ (edge : Fin (cut.val + 1)) (time : Fraction.Rational),
          (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ cut.val)
            (fun index => concaveCoordinates (toWord index)) edge time ≠ query) ∧
        ((Stokes.VertexWord.boundary toWord).map fun edge =>
          (Path.Segment.segment (Translated.translatedCoordinate query)
            (concaveCoordinates edge.start) (concaveCoordinates edge.finish)).doubledWinding).sum = 4) ∧
      (∃ query : Canonical,
        (∀ (edge : Fin (concaveSplitOrbit.labels.length - cut.val + 1)) (time : Fraction.Rational),
          (0 ≤ time ∧ time ≤ 1) →
            Boundary.point (Nat.zero_lt_succ (concaveSplitOrbit.labels.length - cut.val))
              (fun index => concaveCoordinates (fromWord index)) edge time ≠ query) ∧
        ((Stokes.VertexWord.boundary fromWord).map fun edge =>
          (Path.Segment.segment (Translated.translatedCoordinate query)
            (concaveCoordinates edge.start) (concaveCoordinates edge.finish)).doubledWinding).sum = 4) := by
  obtain ⟨cut, _blocked, _maximal, counts, toEmbedded, fromEmbedded, toPositive, fromPositive⟩ :=
    concaveRejected.1.val.exists_positive_arcs concaveRejected.1.property embedded (⟨1, 1 / 2⟩ : Canonical)
      concave_reference_off concave_reference_four concaveRejected.2.val.1 concaveRejected.2.val.2 concaveSplitOrbit
  exact ⟨cut, counts, toEmbedded, fromEmbedded, toPositive, fromPositive⟩

/-- The retained rectangle candidate gives winding four at a second strict ear query.

Only its original corner's scalar coordinate readbacks enter the closed
side checks. The original reference fixes the parent word's orientation.
-/
private theorem winding_candidate_strict_query
    (embedded : Boundary.Embedded (by decide)
      (fun index => windingCoordinates (windingWord index))) :
    ((Stokes.VertexWord.boundary windingWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (⟨2, 0⟩ : Canonical))
        (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum = 4 := by
  let candidate := acceptedCandidate 0 windingSearch (by
    rewrite [winding_selected]
    intro same
    cases same)
  have first := candidate.corner.first_eq
  have second := candidate.corner.second_eq
  have third := candidate.corner.third_eq
  change candidate.corner.triangle.first = windingCoordinates 3 at first
  change candidate.corner.triangle.second = windingCoordinates 0 at second
  change candidate.corner.triangle.third = windingCoordinates 1 at third
  have sides : 0 < Triangle.determinant candidate.corner.triangle.first
        candidate.corner.triangle.second (⟨2, 0⟩ : Canonical) ∧
      0 < Triangle.determinant candidate.corner.triangle.second
        candidate.corner.triangle.third (⟨2, 0⟩ : Canonical) ∧
      0 < Triangle.determinant candidate.corner.triangle.third
        candidate.corner.triangle.first (⟨2, 0⟩ : Canonical) := by
    rewrite [first, second, third]
    decide
  exact candidate.winding_eq_four_of_strict_sides (by decide) embedded 0 winding_origin_off
    (by decide) ⟨2, 0⟩ sides

/-- The retained concave candidate gives the original word winding four at a strict ear point.

The three original bounded coordinate readbacks identify the accepted
triangle without reducing its proof-bearing candidate record.
-/
private theorem concave_candidate_strict_query
    (embedded : Boundary.Embedded (by decide)
      (fun index => concaveCoordinates (concaveWord index))) :
    ((Stokes.VertexWord.boundary concaveWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (⟨5 / 2, 1⟩ : Canonical))
        (concaveCoordinates edge.start) (concaveCoordinates edge.finish)).doubledWinding).sum = 4 := by
  let candidate := acceptedCandidate 0 concaveEarSearch (by
    rewrite [concave_ear_selected]
    intro same
    cases same)
  have first := candidate.corner.first_eq
  have second := candidate.corner.second_eq
  have third := candidate.corner.third_eq
  change candidate.corner.triangle.first = concaveCoordinates 1 at first
  change candidate.corner.triangle.second = concaveCoordinates 2 at second
  change candidate.corner.triangle.third = concaveCoordinates 3 at third
  have sides : 0 < Triangle.determinant candidate.corner.triangle.first
        candidate.corner.triangle.second (⟨5 / 2, 1⟩ : Canonical) ∧
      0 < Triangle.determinant candidate.corner.triangle.second
        candidate.corner.triangle.third (⟨5 / 2, 1⟩ : Canonical) ∧
      0 < Triangle.determinant candidate.corner.triangle.third
        candidate.corner.triangle.first (⟨5 / 2, 1⟩ : Canonical) := by
    rewrite [first, second, third]
    decide
  exact candidate.winding_eq_four_of_strict_sides (by decide) embedded ⟨1, 1 / 2⟩
    concave_reference_off concave_reference_four ⟨5 / 2, 1⟩ sides

/-- Every off-boundary zero-winding query avoids the retained concave candidate's closed ear.

The accepted payload comes from the original complete search. No selected
clipping step or successful filling certificate is needed for exclusion.
-/
private theorem concave_candidate_excludes_zero
    (embedded : Boundary.Embedded (by decide)
      (fun index => concaveCoordinates (concaveWord index)))
    (query : Canonical)
    (off : ∀ (edge : Fin 5) (time : Fraction.Rational), (0 ≤ time ∧ time ≤ 1) →
      Boundary.point (by decide) (fun index => concaveCoordinates (concaveWord index))
        edge time ≠ query)
    (zero : ((Stokes.VertexWord.boundary concaveWord).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (concaveCoordinates edge.start) (concaveCoordinates edge.finish)).doubledWinding).sum = 0) :
    let candidate := acceptedCandidate 0 concaveEarSearch (by
      rewrite [concave_ear_selected]
      intro same
      cases same)
    ¬Triangle.Contains candidate.corner.triangle.first candidate.corner.triangle.second
      candidate.corner.triangle.third query := by
  let candidate := acceptedCandidate 0 concaveEarSearch (by
    rewrite [concave_ear_selected]
    intro same
    cases same)
  exact candidate.not_contains_of_winding_zero (by decide) embedded ⟨1, 1 / 2⟩
    concave_reference_off concave_reference_four query off zero

/-- The existing successful rectangle child retains a terminal candidate with all strict-query laws.

The actual terminal trace supplies the same accepted payload. Its
three-vertex winding proof uses no new candidate search or producer.
-/
private theorem winding_terminal_candidate_strict_queries
    (embedded : Boundary.Embedded (by decide)
      (fun index => windingCoordinates (windingWord index))) :
    ∃ position : Fin 3,
      ∃ candidate : Ear.Candidate windingCoordinates windingClip.reduced position,
        ∀ query : Canonical,
          (0 < Triangle.determinant candidate.corner.triangle.first
              candidate.corner.triangle.second query ∧
            0 < Triangle.determinant candidate.corner.triangle.second
              candidate.corner.triangle.third query ∧
            0 < Triangle.determinant candidate.corner.triangle.third
              candidate.corner.triangle.first query) →
          ((Stokes.VertexWord.boundary windingClip.reduced).map fun edge =>
            (Path.Segment.segment (Translated.translatedCoordinate query)
              (windingCoordinates edge.start) (windingCoordinates edge.finish)).doubledWinding).sum =
                4 := by
  obtain ⟨reference, referenceOff, known⟩ := winding_clip_fresh_reference embedded
  have childEmbedded := windingClip.reduced_embedded embedded
  let retained := (acceptedFilling windingChildResult winding_child_result_successful).val
  cases retained.2 with
  | terminal vertices prepared selected decision filled readback =>
    exact ⟨selected.1, selected.2.val, fun query sides =>
      selected.2.val.winding_eq_four_of_strict_sides (by decide) childEmbedded reference
        referenceOff known query sides⟩

/-- Every original rectangle edge has an actual retained accepted ear away from both endpoints.

The original complete search is the prepared value. Its independent
origin clearance and winding-four reading supply the positive reference.
-/
private theorem winding_prepared_protected_edges
    (embedded : Boundary.Embedded (by decide)
      (fun index => windingCoordinates (windingWord index))) (edge : Fin 4) :
    let prepared : Ear.Filling.Prepared windingCoordinates windingWord := ⟨windingSearch, rfl⟩
    ∃ selected : Ear.Filling.Selected prepared,
      selected.1 ≠ edge ∧ selected.1 ≠ Successor.cyclicSuccessor (by decide) edge := by
  let prepared : Ear.Filling.Prepared windingCoordinates windingWord := ⟨windingSearch, rfl⟩
  exact prepared.exists_selected_away_from_edge (by decide) embedded 0 winding_origin_off
    winding_parent edge

/-- Every original concave edge has an actual accepted ear outside its two protected occurrences.

The same retained search includes its original rejected corner rows.
The existing off-boundary winding-four reference certifies every edge
without a supplied ear, child word or filling certificate.
-/
private theorem concave_prepared_protected_edges
    (embedded : Boundary.Embedded (by decide)
      (fun index => concaveCoordinates (concaveWord index))) (edge : Fin 5) :
    let prepared : Ear.Filling.Prepared concaveCoordinates concaveWord := ⟨concaveEarSearch, rfl⟩
    ∃ selected : Ear.Filling.Selected prepared,
      selected.1 ≠ edge ∧ selected.1 ≠ Successor.cyclicSuccessor (by decide) edge := by
  let prepared : Ear.Filling.Prepared concaveCoordinates concaveWord := ⟨concaveEarSearch, rfl⟩
  exact prepared.exists_selected_away_from_edge (by decide) embedded ⟨1, 1 / 2⟩
    concave_reference_off concave_reference_four edge

section

open Purelib.Geometry.Rational

/-- Both original reconstructed rectangle faces retain their complete indexed contact classification.

The same successful reinsertion trace supplies every face, corner and
opposite-edge occurrence. Its independent original origin reference
fixes the geometric hypotheses without another filling run.
-/
private theorem winding_reinserted_face_intersections
    (embedded : Boundary.Embedded (by decide)
      (fun index => windingCoordinates (windingWord index))) :
    Triangulation.FaceIntersections windingCoordinates windingReinserted.1.val :=
  windingReinserted.2.face_intersections embedded 0 winding_origin_off winding_parent

/-- Every unit point of the actual reconstructed rectangle diagonal has its original opposite-edge contact.

The same retained erased-word chord occurs in its actual child face.
Reinsertion reads its reverse on the new face, using the complementary
parameter while preserving the original common point and both face indices.
-/
private theorem winding_reinserted_diagonal_contacts
    (embedded : Boundary.Embedded (by decide)
      (fun index => windingCoordinates (windingWord index)))
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    let chord := (Stokes.VertexWord.eraseSplit windingClip.vertices windingClip.selected.1).edge
    Triangulation.FaceContact windingCoordinates windingReinserted.1.val 0 1
      (line (windingCoordinates chord.start)
        (windingCoordinates chord.finish - windingCoordinates chord.start) time) := by
  let child := (acceptedFilling windingChildResult winding_child_result_successful).val
  let chord := (Stokes.VertexWord.eraseSplit windingClip.vertices windingClip.selected.1).edge
  have boundaryRead := child.1.property.1.trans
    (congrArg Stokes.VertexWord.boundary windingClip.reduced_eq)
  have newRead := Stokes.VertexWord.reinsert_zero windingClip.vertices windingClip.selected.1
    child.1.val boundaryRead
  have oldRead := Stokes.VertexWord.reinsert_succ windingClip.vertices windingClip.selected.1
    child.1.val boundaryRead (0 : Fin 1)
  have boundary : chord ∈ child.1.val.boundary :=
    Eq.mpr (congrArg (fun edges => chord ∈ edges) boundaryRead)
      (Stokes.VertexWord.eraseSplit windingClip.vertices windingClip.selected.1).edge_mem
  obtain ⟨face, side, sideRead⟩ := child.1.val.boundary_edge_occurs chord boundary
  have onlyFace : ∀ face : Fin 1, face = 0 := by decide
  rewrite [onlyFace face] at sideRead
  have childEdge := (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr ⟨side, sideRead⟩
  have oldEdge : chord ∈ (windingReinserted.1.val.faces 1).boundary :=
    Eq.mpr (congrArg (fun triangle : Stokes.OrientedTriangle 4 => chord ∈ triangle.boundary) oldRead) childEdge
  have newEdge : chord.reverse ∈ (windingReinserted.1.val.faces 0).boundary :=
    Eq.mpr (congrArg (fun triangle : Stokes.OrientedTriangle 4 => chord.reverse ∈ triangle.boundary) newRead)
      List.mem_cons_self
  have complementUnit : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct unit.2,
      (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
  have newMember := Triangulation.face_contains_edge windingCoordinates
    windingReinserted.1.val 0 chord.reverse newEdge complementUnit
  have newPoint := Segment.line_reverse
    (windingCoordinates chord.start) (windingCoordinates chord.finish) time
  have oldMember := Triangulation.face_contains_edge windingCoordinates
    windingReinserted.1.val 1 chord oldEdge unit
  exact (winding_reinserted_face_intersections embedded 0 1 _).mp
    ⟨Eq.mp (congrArg (Triangulation.FaceContains windingCoordinates
      windingReinserted.1.val 0) newPoint) newMember, oldMember⟩

/-- The actual two-cut concave filling retains complete indexed contacts for all of its original faces.

The retained original worker outcome supplies its own successful trace.
The existing off-boundary winding-four reference applies to that same
word, including its two distinct inserted ears and terminal face.
-/
private theorem concave_filling_face_intersections
    (embedded : Boundary.Embedded (by decide)
      (fun index => concaveCoordinates (concaveWord index))) :
    match concaveFilling with
    | .inl success =>
      Triangulation.FaceIntersections concaveCoordinates success.1.val
    | .inr _ => False := by
  generalize actual : concaveFilling = result
  cases result with
  | inl success =>
    exact success.2.face_intersections embedded ⟨1, 1 / 2⟩
      concave_reference_off concave_reference_four
  | inr stopped =>
    have summary := concave_filling_summary
    rewrite [actual] at summary
    have impossible := congrArg (fun value : Bool × Nat × Nat => value.1) summary
    cases impossible


end

end

end

end TestPurelib.Topology.Surface.Sewing.Diagnostics
