module

public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.DirectedSides
public import Purelib.Topology.Mesh.CornerWalks
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Topology.Polygon.Stokes.Occurrences

/-! # The original radial corner walks at a retained disk center -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk

open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor cyclicSuccessor_of_lt)
open Purelib.Topology.Mesh.DualWalks (DualWalk)
open Purelib.Topology.Mesh.CornerWalks
open Purelib.Topology.Polygon.Stokes

variable {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

/-- A walk in the original indexed fan that follows only radial sides through its own appended center. -/
private abbrev CenterWalk (disk : Disk component word) (first last : Fin disk.1.length) :=
  {path : DualWalk disk.2.val.triangulation.faces first last //
    DualWalk.AtVertex (Fin.natAdd original component) path}

/-- Opposite radial sides of consecutive native faces cross at the original center.

The given meeting relates the native rim target of the first face to the native
rim start of the next. The retained walk uses the opening side of the first
face and the closing side of the next face.
-/
private def radialStep (disk : Disk component word) (first next : Fin disk.1.length)
    (joined : (disk.rimAt first).finish = (disk.rimAt next).start) :
    CenterWalk disk first next := by
  let edge : OrientedEdge (original + count) :=
    ⟨Fin.natAdd original component, Fin.castAdd count (disk.rimAt first).finish⟩
  have firstSide : edge ∈ (disk.2.val.triangulation.faces first).boundary :=
    (OrientedTriangle.boundary_mem_iff _ _).mpr ⟨0, disk.first_radial first⟩
  have nextSide : edge.reverse ∈ (disk.2.val.triangulation.faces next).boundary :=
    (OrientedTriangle.boundary_mem_iff _ _).mpr ⟨2, (disk.closing_radial next).trans
      (congrArg (fun point => (⟨Fin.castAdd count point, Fin.natAdd original component⟩ :
        OrientedEdge (original + count))) joined.symm)⟩
  exact ⟨.cons edge firstSide nextSide (.nil _), Or.inl rfl, trivial⟩

/-- Increasing native positions retain every consecutive radial seam between them. -/
private theorem increasing_paths (disk : Disk component word) (first : Fin disk.1.length)
    (steps : ∀ (index : Fin disk.1.length) (below : index.val + 1 < disk.1.length),
      CenterWalk disk index ⟨index.val + 1, below⟩) :
    ∀ (target : Nat) (bound : target < disk.1.length), first.val ≤ target →
      Nonempty (CenterWalk disk first ⟨target, bound⟩)
  | 0, bound, before =>
      have same : first = ⟨0, bound⟩ := Fin.ext (Nat.eq_zero_of_le_zero before)
      ⟨same ▸ ⟨.nil first, trivial⟩⟩
  | target + 1, bound, before => by
      by_cases same : first.val = target + 1
      · have position : first = ⟨target + 1, bound⟩ := Fin.ext same
        exact ⟨position ▸ ⟨.nil first, trivial⟩⟩
      · have preceding : first.val ≤ target := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne before same)
        let previous : Fin disk.1.length := ⟨target, Nat.lt_trans (Nat.lt_succ_self _) bound⟩
        obtain ⟨path⟩ := increasing_paths disk first steps target previous.isLt preceding
        let next := steps previous bound
        exact ⟨⟨path.val.append next.val, path.property.append next.property⟩⟩

/-- Any two original faces of the retained disk meet by a corner walk through its actual center.

Each directed seam comes from the same cyclic rim meeting. Native face order
gives the path from the earlier to the later position. Reversal handles the
opposite order and retains every signed step and its center incidence.
-/
public theorem center_paths (disk : Disk component word)
    (cyclic : ∀ index : Fin word.length, (word.get index).finish =
      (word.get (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start)
    (first last : Fin disk.1.length) :
    Nonempty {path : DualWalk disk.2.val.triangulation.faces first last //
      DualWalk.AtVertex (Fin.natAdd original component) path} := by
  have step (index : Fin disk.1.length) (below : index.val + 1 < disk.1.length) :
      CenterWalk disk index ⟨index.val + 1, below⟩ := by
    let native := Fin.cast disk.word_length index
    let after : Fin disk.1.length := ⟨index.val + 1, below⟩
    have after_eq : cyclicSuccessor ((Nat.zero_le native.val).trans_lt native.isLt) native =
        Fin.cast disk.word_length after :=
      cyclicSuccessor_of_lt _ native (below.trans_eq disk.word_length)
    exact radialStep disk index after ((cyclic native).trans
      (congrArg (fun position => (word.get position).start) after_eq))
  rcases Nat.le_total first.val last.val with before | after
  · exact increasing_paths disk first step last.val last.isLt before
  · obtain ⟨path⟩ := increasing_paths disk last step first.val first.isLt after
    exact ⟨⟨path.val.reverse, path.property.reverse⟩⟩

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk
