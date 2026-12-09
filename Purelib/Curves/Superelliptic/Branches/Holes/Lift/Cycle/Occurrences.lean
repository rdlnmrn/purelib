module

public import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Vertices
import Purelib.Curves.Superelliptic.Branches.Holes.Monodromy
import Purelib.Data.Fin.Bijection.Search
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
import Purelib.Data.List.Flatten

/-! An original complete branch packet retains every inward occurrence at
every incoming sheet exactly once. Its actual cached source labels give
the finite permutation; no new packet or continuation path is produced. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Fin.Product
open Purelib.Polynomial

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edgeBank : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edgeBank}
  {refined : Refinement cells} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {boundary : exteriors.HoleBoundary neighbors hole} {continuations : boundary.Continuations identified}
  {lifted : continuations.Lift} {base : Fin degree.value}

/-- The same actual packet position is determined by its original inward occurrence and incoming sheet. -/
public theorem source_labels_injective (cycle : lifted.Cycle base) :
    Function.Injective (fun index : Fin cycle.edges.length =>
      ((cycle.source index).position, (cycle.source index).sheet)) := by
  intro first last same
  exact cycle.source_index_eq (congrArg Prod.fst same) (congrArg Prod.snd same)

/-- Every original occurrence and incoming sheet has one actual retained source in the complete branch packet.

Original source-label injectivity and the original complete-length law
supply an injective endomap of the same finite carrier. The owned bounded
preimage proof retains a real packet index, without using family membership
as a substitute for multiplicity or selecting any new path data.
-/
public theorem source_labels_complete (cycle : lifted.Cycle base)
    (position : Fin boundary.keys.length) (sheet : Fin degree.value) :
    ∃ index : Fin cycle.edges.length,
      (cycle.source index).position = position ∧ (cycle.source index).sheet = sheet := by
  let cardinal := cycle.complete_length
  let code := fun index : Fin cycle.edges.length =>
    Code.encode (cycle.source index).position (cycle.source index).sheet
  let map := fun index : Fin cycle.edges.length => Fin.cast cardinal.symm (code index)
  have injective : Function.Injective map := by
    intro first last same
    have codes : code first = code last := by
      apply Fin.ext
      exact congrArg (fun index : Fin cycle.edges.length => index.val) same
    have positions : (cycle.source first).position = (cycle.source last).position :=
      (Code.first_encode degree.positive _ _).symm.trans
        ((congrArg (Code.first degree.positive) codes).trans (Code.first_encode degree.positive _ _))
    have sheets : (cycle.source first).sheet = (cycle.source last).sheet :=
      (Code.second_encode degree.positive _ _).symm.trans
        ((congrArg (Code.second degree.positive) codes).trans (Code.second_encode degree.positive _ _))
    exact cycle.source_index_eq positions sheets
  refine Exists.elim (Fin.Bijection.fin_surjective_of_injective map injective
    (Fin.cast cardinal.symm (Code.encode position sheet))) ?_
  intro index selected
  have codes : code index = Code.encode position sheet := by
    apply Fin.ext
    exact congrArg (fun current : Fin cycle.edges.length => current.val) selected
  exact ⟨index,
    (Code.first_encode degree.positive _ _).symm.trans
      ((congrArg (Code.first degree.positive) codes).trans (Code.first_encode degree.positive _ _)),
    (Code.second_encode degree.positive _ _).symm.trans
      ((congrArg (Code.second degree.positive) codes).trans (Code.second_encode degree.positive _ _))⟩

/-- The original packet source labels are a permutation of the complete occurrence-by-sheet table.

Both words retain every signed occurrence and every incoming sheet once.
The target is ordered by original hole position and then original sheet;
the source keeps its original return-orbit traversal order.
-/
public theorem source_labels_permutation (cycle : lifted.Cycle base) :
    List.Perm
      (List.ofFn (fun index : Fin cycle.edges.length =>
        ((cycle.source index).position, (cycle.source index).sheet)))
      (List.ofFn (fun position : Fin boundary.keys.length =>
        List.ofFn (fun sheet : Fin degree.value => (position, sheet)))).flatten := by
  have unique := OfFn.Nodup.nodup_ofFn_of_injective (cycle.source_labels_injective)
  have rows : ∀ position : Fin boundary.keys.length,
      (List.ofFn (fun sheet : Fin degree.value => (position, sheet))).Nodup := by
    intro position
    exact OfFn.Nodup.nodup_ofFn_of_injective (fun _first _last same => congrArg Prod.snd same)
  have disjoint : ∀ first last : Fin boundary.keys.length, first ≠ last →
      ∀ left ∈ List.ofFn (fun sheet : Fin degree.value => (first, sheet)),
      ∀ right ∈ List.ofFn (fun sheet : Fin degree.value => (last, sheet)), left ≠ right := by
    intro first last different left leftMember right rightMember same
    refine Exists.elim (OfFn.Basic.mem_ofFn.mp leftMember) ?_
    intro firstSheet firstRead
    refine Exists.elim (OfFn.Basic.mem_ofFn.mp rightMember) ?_
    intro lastSheet lastRead
    exact different (congrArg Prod.fst (firstRead.trans (same.trans lastRead.symm)))
  have targetUnique := OfFn.Nodup.nodup_flatten_ofFn
    (fun position : Fin boundary.keys.length => List.ofFn (fun sheet : Fin degree.value => (position, sheet)))
    rows disjoint
  apply Permutation.of_nodup_mem_iff unique targetUnique
  intro value
  constructor
  · intro _member
    exact mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨value.1, rfl⟩)
      (OfFn.Basic.mem_ofFn.mpr ⟨value.2, rfl⟩)
  · intro _member
    refine Exists.elim (cycle.source_labels_complete value.1 value.2) ?_
    intro index selected
    exact OfFn.Basic.mem_ofFn.mpr ⟨index, Prod.ext selected.1 selected.2⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
