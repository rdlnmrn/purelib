module

public import Purelib.Data.Vector.Basic
public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Membership

/-! A finite vertex identification retains every original bounded index.
Each step redirects the current second representative to the current first
representative, materializing the resulting map and relation certificates.
Later steps preserve every identification already established. -/

public section

namespace Purelib.Topology.Surface.Sewing.VertexSewing.Identification

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)

universe u

variable {count : Nat} {relation : Fin count → Fin count → Type u}

/-- Redirect precisely the displayed second representative to the original first representative. -/
@[expose] def identify (first last : Fin count) (index : Fin count) : Fin count :=
  if index = last then first else index

/-- The original first representative survives its same identification. -/
theorem identify_first (first last : Fin count) : identify first last first = first := by
  by_cases same : first = last
  · rewrite [identify, ite_eq_left same]
    rfl
  · rewrite [identify, ite_eq_right same]
    rfl

/-- The original second representative maps to the displayed first representative. -/
theorem identify_last (first last : Fin count) : identify first last last = first := by
  rewrite [identify, ite_eq_left rfl]
  rfl

/-- Two original vertices and an actual relation witness specifying their identification. -/
@[expose] def Pair (relation : Fin count → Fin count → Type u) : Type u :=
  (vertices : Fin count × Fin count) × relation vertices.1 vertices.2

namespace Pair

/-- Read the original first vertex of the retained relation witness. -/
@[expose] def first (pair : Pair relation) := pair.1.1

/-- Read the original second vertex of that same retained relation witness. -/
@[expose] def last (pair : Pair relation) := pair.1.2

/-- Read the actual original relation witness without reconstructing it. -/
@[expose] def agreement (pair : Pair relation) : relation pair.first pair.last := pair.2

end Pair

/-- A materialized vertex map and one retained relation certificate from each original vertex to its image.

Both vectors keep the same original finite range. Certificates follow the
stored target values, so no function equality or abstract representative
selection is required to recover the actual map.
-/
@[expose] def State (relation : Fin count → Fin count → Type u) : Type (u + 1) :=
  (vertices : Data.Vector (Fin count) count) × DependentVector fun index => relation index (vertices index)

namespace State

/-- Read the same stored finite vertex map. -/
@[expose] def vertices (state : State relation) : Data.Vector (Fin count) count := state.1

/-- Read the retained image of one original bounded vertex. -/
@[expose] def target (state : State relation) (index : Fin count) : Fin count := state.vertices index

/-- Read the same retained relation witness from an original vertex to its actual current image. -/
@[expose] def agreement (state : State relation) (index : Fin count) : relation index (state.target index) :=
  state.2.get index

/-- Materialize the identity map and its original reflexive relation certificates. -/
def identity (reflexive : ∀ index, relation index index) : State relation :=
  let vertices := Data.Vector.Basic.vectorOfFn fun index : Fin count => index
  let certificates := DependentVector.ofFn fun index =>
    Eq.ndrec (motive := fun target => relation index target) (reflexive index)
      (Data.Vector.Basic.vectorOfFn_apply (fun index : Fin count => index) index).symm
  ⟨vertices, certificates⟩

/-- A redirected current vertex keeps its actual relation to the resulting representative. -/
private def identify_agreement (reflexive : ∀ index, relation index index)
    (first last : Fin count) (linked : relation last first) (index : Fin count) :
    relation index (identify first last index) := by
  unfold identify
  by_cases same : index = last
  · rewrite [ite_eq_left same]
    exact same.symm ▸ linked
  · rewrite [ite_eq_right same]
    exact reflexive index

/-- Identify one certified original pair using its current representatives and retain every resulting relation.

The current representative agreement is composed once outside the entry
producer. The new vertex table and certificate vector then consume the same
stored old images and relation witnesses without rebuilding the input state.
-/
def join (reflexive : ∀ index, relation index index)
    (symmetric : ∀ {first last}, relation first last → relation last first)
    (transitive : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (state : State relation) (pair : Pair relation) : State relation :=
  let first := state.target pair.first
  let last := state.target pair.last
  let linked := transitive (symmetric (state.agreement pair.last))
    (transitive (symmetric pair.agreement) (state.agreement pair.first))
  let vertices := state.vertices.map (identify first last)
  let certificates := DependentVector.ofFn fun index =>
    Eq.ndrec (motive := fun target => relation index target)
      (transitive (state.agreement index)
        (identify_agreement reflexive first last linked (state.target index)))
      (Data.Vector.Basic.map_apply (identify first last) state.vertices index).symm
  ⟨vertices, certificates⟩

/-- One identification reads the original stored image and redirects only its displayed current representative. -/
theorem join_target (reflexive : ∀ index, relation index index)
    (symmetric : ∀ {first last}, relation first last → relation last first)
    (transitive : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (state : State relation) (pair : Pair relation) (index : Fin count) :
    (join reflexive symmetric transitive state pair).target index =
      identify (state.target pair.first) (state.target pair.last) (state.target index) :=
  Data.Vector.Basic.map_apply _ _ index

/-- Both original endpoints of a joined pair have literally equal resulting images. -/
theorem join_pair (reflexive : ∀ index, relation index index)
    (symmetric : ∀ {first last}, relation first last → relation last first)
    (transitive : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (state : State relation) (pair : Pair relation) :
    (join reflexive symmetric transitive state pair).target pair.first =
      (join reflexive symmetric transitive state pair).target pair.last := by
  rewrite [join_target, join_target, identify_first, identify_last]
  rfl

/-- Process the original certified identification list in its retained order. -/
def along (reflexive : ∀ index, relation index index)
    (symmetric : ∀ {first last}, relation first last → relation last first)
    (transitive : ∀ {first middle last}, relation first middle → relation middle last → relation first last) :
    State relation → List (Pair relation) → State relation
  | state, [] => state
  | state, pair :: remaining => along reflexive symmetric transitive
      (join reflexive symmetric transitive state pair) remaining

/-- Every equality of original current images survives all later retained identifications. -/
theorem along_preserves (reflexive : ∀ index, relation index index)
    (symmetric : ∀ {first last}, relation first last → relation last first)
    (transitive : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (pairs : List (Pair relation)) (state : State relation) (first last : Fin count)
    (same : state.target first = state.target last) :
    (along reflexive symmetric transitive state pairs).target first =
      (along reflexive symmetric transitive state pairs).target last := by
  induction pairs generalizing state with
  | nil => exact same
  | cons pair remaining previous =>
      apply previous
      exact (join_target _ _ _ state pair first).trans
        ((congrArg (identify (state.target pair.first) (state.target pair.last)) same).trans
          (join_target _ _ _ state pair last).symm)

/-- Every retained original pair has literally equal images after the complete identification list. -/
theorem along_pair (reflexive : ∀ index, relation index index)
    (symmetric : ∀ {first last}, relation first last → relation last first)
    (transitive : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (pairs : List (Pair relation)) (state : State relation) (pair : Pair relation) (member : pair ∈ pairs) :
    (along reflexive symmetric transitive state pairs).target pair.first =
      (along reflexive symmetric transitive state pairs).target pair.last := by
  induction pairs generalizing state with
  | nil => exact (List.not_mem_nil member).elim
  | cons head remaining previous =>
      rcases Membership.mem_cons.mp member with same | included
      · subst pair
        exact along_preserves _ _ _ remaining _ _ _ (join_pair _ _ _ state head)
      · exact previous _ included

end State

end Purelib.Topology.Surface.Sewing.VertexSewing.Identification
