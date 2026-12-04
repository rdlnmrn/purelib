module

public import Purelib.Topology.Chain.PathBoundary
public import Purelib.Data.Fin.Bijection.Orbit
public import Purelib.Data.Fin.Bijection.Decomposition
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Tactic.QuotientFreeOmega

/-! # Exact path endpoints under a finite cycle and its listed expansions -/

public section

namespace Purelib.Topology.Chain.PathBoundary

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection (Orbit Component)
open Purelib.Data.List

/-- The retained orbit rows give a closed chronological path of original component slots. -/
theorem componentPath {count : Nat} {permutation : Bijection count count}
    (component : Component permutation) :
    PathEndpoints id permutation.forward component.nodes component.start component.start := by
  let orbit := component.orbit
  let steps := orbit.length - 1
  have positive := orbit.positive
  have length : steps + 1 = orbit.length := by
    dsimp only [steps]
    omega0
  let row (index : Fin (steps + 1)) := orbit.node (Fin.cast length index)
  have rows : List.ofFn row = List.ofFn orbit.node :=
    OfFn.Basic.ofFn_congr_size length row orbit.node (fun _ _ equal => congrArg orbit.node (Fin.ext equal))
  have original : List.ofFn orbit.node = component.nodes :=
    (OfFn.Basic.ofFn_congr orbit.node_eq).trans orbit.nodes_eq.symm
  have adjacent (index : Fin steps) : permutation.forward (row index.castSucc) = row index.succ := by
    let earlier := Fin.cast length index.castSucc
    let later := Fin.cast length index.succ
    have following : earlier.val + 1 < orbit.length := later.isLt
    have next : orbit.nextIndex earlier = later := by
      unfold Orbit.nextIndex
      rw [dite_eq_left following]
      rfl
    exact (orbit.node_nextIndex earlier).symm.trans (congrArg orbit.node next)
  have start : row 0 = component.start := orbit.node_zero
  have finish : permutation.forward (row (Fin.last steps)) = component.start := by
    let last := Fin.cast length (Fin.last steps)
    have final : ¬ last.val + 1 < orbit.length := by
      change ¬ steps + 1 < orbit.length
      rw [length]
      exact Nat.lt_irrefl _
    have next : orbit.nextIndex last = ⟨0, orbit.positive⟩ := by
      unfold Orbit.nextIndex
      rw [dite_eq_right final]
    exact ((orbit.node_nextIndex last).symm.trans (congrArg orbit.node next)).trans orbit.node_zero
  have path := PathBoundary.pathEndpoints_ofFn id permutation.forward row adjacent
  rw [rows, original] at path
  exact (path.castStart start).castFinish finish

/-- Replace each original occurrence by an exact path between the same mapped endpoints. -/
theorem PathEndpoints.flatMap {Vertex Label ImageVertex ImageLabel : Type}
    {first last : Label → Vertex} {imageFirst imageLast : ImageLabel → ImageVertex}
    {word : List Label} {start finish : Vertex}
    (path : PathEndpoints first last word start finish)
    (point : Vertex → ImageVertex) (expand : Label → List ImageLabel)
    (localPath : ∀ label,
      PathEndpoints imageFirst imageLast (expand label) (point (first label)) (point (last label))) :
    PathEndpoints imageFirst imageLast (word.flatMap expand) (point start) (point finish) := by
  induction path with
  | nil => exact .nil _
  | @cons label _ _ _ retained => exact (localPath label).append retained

/-- The directed path balances its two endpoint occurrence lists with its original outer endpoints. -/
theorem PathEndpoints.endpointPerm {Vertex Label : Type} {first last : Label → Vertex}
    {word : List Label} {start finish : Vertex} (path : PathEndpoints first last word start finish) :
    List.Perm (start :: word.map last) (finish :: word.map first) := by
  induction path with
  | nil => exact List.Perm.cons _ .nil
  | @cons label remaining finish tail maintained =>
    change List.Perm (first label :: last label :: remaining.map last)
      (finish :: first label :: remaining.map first)
    exact (maintained.cons (first label)).trans (List.Perm.swap _ _ _)

/-- A closed path has the same counted initial and terminal occurrences. -/
theorem PathEndpoints.closed_endpointPerm {Vertex Label : Type} {first last : Label → Vertex}
    {word : List Label} {vertex : Vertex} (path : PathEndpoints first last word vertex vertex) :
    List.Perm (word.map first) (word.map last) :=
  (Permutation.cons_inv path.endpointPerm).symm

/-- Pointwise endpoint identity transfers the same directed path to its retained endpoint readings. -/
theorem PathEndpoints.congrEdges {Vertex Label : Type} {leftFirst leftLast rightFirst rightLast : Label → Vertex}
    {word : List Label} {start finish : Vertex} (path : PathEndpoints leftFirst leftLast word start finish)
    (first : ∀ label, leftFirst label = rightFirst label) (last : ∀ label, leftLast label = rightLast label) :
    PathEndpoints rightFirst rightLast word start finish := by
  induction path with
  | nil => exact .nil _
  | @cons label remaining finish tail retained =>
    exact (PathEndpoints.cons (retained.castStart (last label))).castStart (first label).symm

end Purelib.Topology.Chain.PathBoundary

end
