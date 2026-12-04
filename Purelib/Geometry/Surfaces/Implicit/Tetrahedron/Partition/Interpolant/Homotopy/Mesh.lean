module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Homotopy.Inventory
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Proposal
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Matching
import Purelib.Data.List.OfFn.Basic
/-! # Closed section meshes at actual off-event times -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.AtTime

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {initial terminal : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation initial} {target : SectionVolume equation terminal}
  {shared : CommonRefinement initial terminal} {saved : Samples source target shared} {time : Rational}

set_option genInjectivity false in
/-- Assemble the original sampled cut or retain the first original zero vertex.

The flattened source keeps each original common tetrahedron and its
cyclic local faces. Its typed mesh preparation keeps the checked keys,
gluing and vertex links, or the specific original obstruction.
-/
public inductive MeshCheck (sample : AtTime saved time) (proper : box.Proper)
  /-- The actual nonzero sample bank and its original closed-mesh preparation. -/
  | prepared (nonzero : ∀ vertex, sample.values.get vertex ≠ 0)
      (bank : sample.Inventory) (built : bank = sample.inventory proper nonzero)
      (flat : SectionInventory.Flattened bank)
      (result : MeshProposal.Preparation (MeshProposal.ofSource flat.source))
  /-- An original ambient vertex had exact zero value at the requested time. -/
  | zero (vertex : Fin saved.ambient.proposal.count) (exactZero : sample.values.get vertex = 0)

/-- Use the existing ordered flattening and closed-mesh check on a successful original strict-sign sample. -/
public def checkMesh (sample : AtTime saved time) (proper : box.Proper) : MeshCheck sample proper :=
  match sample.inspect proper with
  | .zero vertex exactZero => .zero vertex exactZero
  | .ready nonzero bank built =>
    let flat := SectionInventory.flatten bank
    .prepared nonzero bank built flat (MeshProposal.prepareSource flat.source)

section Comparison

variable {earlier later : Rational} {first : AtTime saved earlier} {last : AtTime saved later}
  {proper : box.Proper}
  {leftStrict : ∀ vertex, first.values.get vertex ≠ 0} {rightStrict : ∀ vertex, last.values.get vertex ≠ 0}
  {leftBank : first.Inventory} {rightBank : last.Inventory}
  {leftFlat : SectionInventory.Flattened leftBank} {rightFlat : SectionInventory.Flattened rightBank}
  (leftBuilt : leftBank = first.inventory proper leftStrict)
  (rightBuilt : rightBank = last.inventory proper rightStrict)
  (stable : ∀ vertex, saved.signAt earlier vertex = saved.signAt later vertex)
include leftBuilt rightBuilt stable

/-- The ordered key words of both actual flattened sources agree under the original stable signs. -/
public theorem meshKeys_eq : leftFlat.keyWord = rightFlat.keyWord := by
  rw [leftFlat.keyWord_eq, rightFlat.keyWord_eq]
  apply congrArg List.flatten
  refine OfFn.Basic.ofFn_congr ?_
  intro cell
  have same := first.keyWord_eq_of_same_signs last proper leftStrict rightStrict stable cell
  rw [← leftBuilt, ← rightBuilt] at same
  exact same

/-- The same original ordered key word gives the two sections the same number of original faces. -/
public theorem meshFaceCount_eq : leftFlat.faceCount = rightFlat.faceCount := by
  have keys := meshKeys_eq (leftFlat := leftFlat) (rightFlat := rightFlat) leftBuilt rightBuilt stable
  exact leftFlat.keyWord_length.symm.trans ((congrArg List.length keys).trans rightFlat.keyWord_length)

variable (left : SectionMesh (MeshProposal.ofSource leftFlat.source))
  (right : SectionMesh (MeshProposal.ofSource rightFlat.source))

/-- The same-phase signed samples produce matching original cyclic endpoint keys.

Both original tagged meshes are retained. The vertex positions can
differ along their original ambient edges while the source keys agree.
-/
public theorem meshKeyedCorners (faces : leftFlat.faceCount = rightFlat.faceCount)
    (corner : Corner left.owner) : left.KeyedCorner right faces corner := by
  let latter := Fin.cast faces corner.face
  have same := meshKeys_eq (leftFlat := leftFlat) (rightFlat := rightFlat) leftBuilt rightBuilt stable
  have slots := getElem_congr same (show corner.face.val = latter.val from rfl)
    (leftFlat.keyWord_length.symm ▸ corner.face.isLt)
  unfold SectionMesh.KeyedCorner
  exact (leftFlat.keyWord_source corner.face corner.position).symm.trans
    ((congrArg (fun row => row corner.position) slots).trans (rightFlat.keyWord_source latter corner.position))

/-- Independently admitted meshes at two times with stable original nonzero signs have equal Euler counts.

The same original ordered face keys give both directions of the vertex
bijection. Each mesh's checked closed incidence supplies its own edge count.
-/
public theorem meshEuler_eq :
    left.euler = right.euler := by
  let faces := meshFaceCount_eq (leftFlat := leftFlat) (rightFlat := rightFlat) leftBuilt rightBuilt stable
  exact left.euler_eq_of_keyedCorners right faces
    (meshKeyedCorners leftBuilt rightBuilt stable left right faces)

end Comparison

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.AtTime
