module

public import Purelib.Data.Fin.Bijection.Decomposition.Complete
public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Search
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.Flatten.Index

/-!
# Original component positions of every retained label

The complete original decomposition selects one actual component occurrence
and its original bounded position for each label. A materialized vector
retains those selections. Its component map is constant under the same
original bijection, with no reconstructed orbits or duplicate enumeration.
-/

public section

namespace Purelib.Data.Fin.Bijection.CompleteDecomposition

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Vector

variable {count : Nat} {matching : Bijection count count}

/-- An original component occurrence and bounded position in that same stored orbit. -/
abbrev Position (decomposition : matching.CompleteDecomposition) :=
  (component : Fin decomposition.components.length) ×
    Fin (decomposition.components[component.val]'component.isLt).2.labels.length

/-- Read the original label at one actual retained component position. -/
@[expose] def read (decomposition : matching.CompleteDecomposition) (position : decomposition.Position) : Fin count :=
  (decomposition.components[position.1.val]'position.1.isLt).2.get position.2

/-- Equal original label readings identify both the component occurrence and its stored local position. -/
theorem read_injective (decomposition : matching.CompleteDecomposition) : Function.Injective decomposition.read := by
  intro first last same
  have firstMember := (decomposition.components[first.1.val]'first.1.isLt).2.get_mem first.2
  have lastMember : decomposition.read first ∈
      (decomposition.components[last.1.val]'last.1.isLt).2.labels :=
    Eq.mp (congrArg (fun label : Fin count => label ∈
      (decomposition.components[last.1.val]'last.1.isLt).2.labels) same.symm)
        ((decomposition.components[last.1.val]'last.1.isLt).2.get_mem last.2)
  have unique := (congrArg (fun values : List (Fin count) => values.Nodup)
    decomposition.labels_eq).mp decomposition.labels_nodup
  have componentSame := Flatten.index_eq_of_common_member decomposition.components
    (fun component => component.2.labels) unique first.1 last.1 (decomposition.read first) firstMember lastMember
  rcases first with ⟨first, firstPosition⟩
  rcases last with ⟨last, lastPosition⟩
  change first = last at componentSame
  cases componentSame
  have positionSame := Nodup.getElem_index_injective
    (decomposition.components[first.val]'first.isLt).2.labels_nodup firstPosition.isLt lastPosition.isLt same
  exact congrArg (fun position : Fin (decomposition.components[first.val]'first.isLt).2.labels.length =>
    (⟨first, position⟩ : decomposition.Position)) (Fin.ext positionSame)

/-- Find the original component and position of one label in the complete saved decomposition.

Two finite searches consume the supplied component list and its selected
orbit word. Their membership proofs refer to those exact original caches;
the bijection and its orbits are not followed or constructed again.
-/
def locate (decomposition : matching.CompleteDecomposition) (label : Fin count) :
    {position : decomposition.Position // decomposition.read position = label} :=
  let labelEq := @instBEqOfDecidableEq (Fin count) (instDecidableEqFin count)
  let labelEqLaw := @instLawfulBEq (Fin count) (instDecidableEqFin count)
  letI : DecidablePred (fun (component : (base : Fin count) × matching.Orbit base) =>
      label ∈ component.2.labels) := fun component =>
    @Membership.decidableMem (Fin count) labelEq labelEqLaw label component.2.labels
  let component := Search.selectIndex
    (fun (component : (base : Fin count) × matching.Orbit base) => label ∈ component.2.labels)
    decomposition.components (decomposition.component_contains label)
  let orbit := (decomposition.components[component.val.val]'component.val.isLt).2
  let entry := Search.selectIndex (fun value : Fin count => value = label) orbit.labels
    ⟨label, component.property, rfl⟩
  ⟨⟨component.val, entry.val⟩, entry.property⟩

/-- One cached original component position and exact reading for every original label. -/
abbrev Positions (decomposition : matching.CompleteDecomposition) :=
  DependentVector (fun label : Fin count =>
    {position : decomposition.Position // decomposition.read position = label})

/-- Materialize the original component lookup once before any endpoint or vertex queries. -/
def preparePositions (decomposition : matching.CompleteDecomposition) : decomposition.Positions :=
  DependentVector.ofFn decomposition.locate

namespace Positions

variable {decomposition : matching.CompleteDecomposition}

/-- Read the same stored component position without searching labels or rebuilding an orbit. -/
@[expose] def get (positions : decomposition.Positions) (label : Fin count) : decomposition.Position :=
  (DependentVector.get positions label).val

/-- The stored position reads exactly the same original label. -/
theorem read_get (positions : decomposition.Positions) (label : Fin count) :
    decomposition.read (positions.get label) = label := (DependentVector.get positions label).property

/-- The original bijection advances the cached position to the same orbit's exact cyclic successor. -/
theorem get_forward (positions : decomposition.Positions) (label : Fin count) :
    let position := positions.get label
    let orbit := (decomposition.components[position.1.val]'position.1.isLt).2
    positions.get (matching.forward label) =
      ⟨position.1, Fin.Cyclic.Successor.cyclicSuccessor orbit.labels_positive position.2⟩ := by
  dsimp only
  apply decomposition.read_injective
  let position := positions.get label
  let orbit := (decomposition.components[position.1.val]'position.1.isLt).2
  exact (positions.read_get (matching.forward label)).trans
    ((congrArg matching.forward (positions.read_get label)).symm.trans (orbit.successor position.2))

/-- Membership in an actual retained orbit identifies the cached original component occurrence. -/
theorem component_eq_of_mem (positions : decomposition.Positions) (label : Fin count)
    (component : Fin decomposition.components.length)
    (member : label ∈ (decomposition.components[component.val]'component.isLt).2.labels) :
    (positions.get label).1 = component := by
  let position := positions.get label
  have retained : label ∈ (decomposition.components[position.1.val]'position.1.isLt).2.labels :=
    Eq.mp (congrArg (fun value : Fin count => value ∈
      (decomposition.components[position.1.val]'position.1.isLt).2.labels) (positions.read_get label))
        ((decomposition.components[position.1.val]'position.1.isLt).2.get_mem position.2)
  have unique := (congrArg (fun values : List (Fin count) => values.Nodup)
    decomposition.labels_eq).mp decomposition.labels_nodup
  exact Flatten.index_eq_of_common_member decomposition.components
    (fun component => component.2.labels) unique position.1 component label retained member

/-- The original bijection preserves the cached component of every original label.

Its saved orbit successor supplies membership of the next label in the
same actual orbit. Uniqueness of the original complete concatenation
then identifies the retained component occurrences.
-/
theorem component_forward (positions : decomposition.Positions) (label : Fin count) :
    (positions.get (matching.forward label)).1 = (positions.get label).1 := by
  let position := positions.get label
  let orbit := (decomposition.components[position.1.val]'position.1.isLt).2
  have successor : orbit.get (Fin.Cyclic.Successor.cyclicSuccessor orbit.labels_positive position.2) =
      matching.forward label :=
    (orbit.successor position.2).symm.trans (congrArg matching.forward (positions.read_get label))
  have member : matching.forward label ∈ orbit.labels :=
    orbit.mem_iff.mpr ⟨Fin.Cyclic.Successor.cyclicSuccessor orbit.labels_positive position.2, successor⟩
  exact positions.component_eq_of_mem (matching.forward label) position.1 member

/-- The original inverse bijection preserves the same cached component occurrence. -/
theorem component_backward (positions : decomposition.Positions) (label : Fin count) :
    (positions.get (matching.backward label)).1 = (positions.get label).1 :=
  (positions.component_forward (matching.backward label)).symm.trans
    (congrArg (fun actual : Fin count => (positions.get actual).1) (matching.forward_backward label))

end Positions

end Purelib.Data.Fin.Bijection.CompleteDecomposition
