module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Port
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Membership
import Purelib.Data.List.Deduplicate
import Purelib.Data.List.Filter
import Purelib.Data.List.FilterMap
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup

/-! # Route the original finite port occurrences to their physical section interfaces -/

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra

open Purelib.Data.Fin.Check (Unique)
open Purelib.Data.List
open Purelib.Data.List.Deduplicate
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.List.OfFn.Nodup (nodup_ofFn_of_injective)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space.Tetrahedron.CommonFace (DirectedPort PortBank)

variable {box : Box} {partition : Partition box}

set_option genInjectivity false in
/-- Every original port retains its exact ownership inspection against the admitted input partition. -/
public structure PortRouting (faces : CheckedFaces partition) (ports : List (PortOccurrence partition)) where
  /-- One ownership inspection per original input occurrence. -/
  claims : DependentVector (fun index : Fin ports.length => Unique ((ports.get index).Eligible faces))
  /-- The stored owner test reads the same original indexed occurrence and checked faces. -/
  claims_eq : ∀ index, claims.get index = (ports.get index).inspect faces

namespace PortRouting

variable {faces : CheckedFaces partition} {ports : List (PortOccurrence partition)}

/-- Materialize the exact ownership outcomes in their original occurrence order. -/
public def inspect (faces : CheckedFaces partition) (ports : List (PortOccurrence partition)) :
    PortRouting faces ports :=
  ⟨DependentVector.ofFn (fun index => (ports.get index).inspect faces), DependentVector.ofFn_get _⟩

/-- A unique owned port names exactly its physical packed-cell pair.

Absent and ambiguous outcomes remain in the ownership bank at their
original port indices.
-/
public def interfaceOf (routing : PortRouting faces ports) (index : Fin ports.length) :
    Option (CellPair partition) :=
  match routing.claims.get index with
  | .one opposite _ _ => some (orderedPair (ports.get index).cell opposite)
  | .absent _ | .many .. => none

/-- A routed pair retains its strict physical order and the original cell of the port. -/
public theorem interfaceOf_cells (routing : PortRouting faces ports) (index : Fin ports.length)
    (pair : CellPair partition) (found : routing.interfaceOf index = some pair) :
    pair.1.val < pair.2.val ∧ ((ports.get index).cell = pair.1 ∨ (ports.get index).cell = pair.2) := by
  unfold interfaceOf at found
  cases decision : routing.claims.get index with
  | absent _ => rw [decision] at found; exact nomatch found
  | many => rw [decision] at found; exact nomatch found
  | one other eligible _ =>
    rw [decision] at found
    have same : orderedPair (ports.get index).cell other = pair := Option.some.inj found
    have distinct : (ports.get index).cell ≠ other := eligible.1
    cases same
    refine ⟨orderedPair_strict distinct, ?_⟩
    rcases orderedPair_reads (ports.get index).cell other with forward | reverse
    · exact .inl (congrArg Prod.fst forward.symm)
    · exact .inr (congrArg Prod.snd reverse.symm)

/-- Enumerate only actual owned physical pairs, in the order of their first original port. -/
public def interfaces (routing : PortRouting faces ports) : List (CellPair partition) :=
  firstOccurrences ((List.ofFn routing.interfaceOf).filterMap id)

/-- The schedule lists each owned physical pair only once. -/
public theorem interfaces_unique (routing : PortRouting faces ports) : routing.interfaces.Nodup :=
  firstOccurrences_nodup _

/-- A scheduled interface is exactly an interface of an original uniquely owned occurrence. -/
public theorem mem_interfaces (routing : PortRouting faces ports) (pair : CellPair partition) :
    pair ∈ routing.interfaces ↔ ∃ index : Fin ports.length, routing.interfaceOf index = some pair := by
  unfold interfaces
  constructor
  · intro present
    have listed := (mem_firstOccurrences pair _).mp present
    obtain ⟨candidate, appears, selected⟩ := Purelib.Data.List.FilterMap.mem_filterMap.mp listed
    obtain ⟨index, read⟩ := mem_ofFn.mp appears
    exact ⟨index, read.trans selected⟩
  · rintro ⟨index, read⟩
    apply (mem_firstOccurrences pair _).mpr
    apply Purelib.Data.List.FilterMap.mem_filterMap.mpr
    exact ⟨routing.interfaceOf index, mem_ofFn.mpr ⟨index, rfl⟩, read⟩

/-- Read the indexed original ports assigned to the selected side of this physical interface. -/
public def side (routing : PortRouting faces ports) (pair : CellPair partition) (last : Bool) :
    List (Fin ports.length) :=
  (List.ofFn id).filter fun index => decide (routing.interfaceOf index = some pair ∧
    (ports.get index).cell = if last then pair.2 else pair.1)

/-- Group membership is exactly the original verified owner and the actual producing cell. -/
public theorem mem_side (routing : PortRouting faces ports) (pair : CellPair partition) (last : Bool)
    (index : Fin ports.length) :
    index ∈ routing.side pair last ↔ routing.interfaceOf index = some pair ∧
      (ports.get index).cell = (if last then pair.2 else pair.1) := by
  unfold side
  constructor
  · intro present
    exact of_decide_eq_true (Purelib.Data.List.Filter.mem_filter.mp present).2
  · intro owned
    exact Purelib.Data.List.Filter.mem_filter.mpr ⟨mem_ofFn.mpr ⟨index, rfl⟩, decide_eq_true owned⟩

/-- A scheduled side lists each original port index at most once. -/
public theorem side_unique (routing : PortRouting faces ports) (pair : CellPair partition) (last : Bool) :
    (routing.side pair last).Nodup :=
  Purelib.Data.List.Filter.pairwise_filter _ (nodup_ofFn_of_injective (fun _ _ same => same))

/-- Every uniquely owned original port appears in a scheduled side of its physical interface. -/
public theorem owned_covered (routing : PortRouting faces ports) (index : Fin ports.length)
    (pair : CellPair partition) (assigned : routing.interfaceOf index = some pair) :
    pair ∈ routing.interfaces ∧ (index ∈ routing.side pair false ∨ index ∈ routing.side pair true) := by
  refine ⟨(routing.mem_interfaces pair).mpr ⟨index, assigned⟩, ?_⟩
  rcases (routing.interfaceOf_cells index pair assigned).2 with first | last
  · exact .inl ((routing.mem_side pair false index).mpr ⟨assigned, first⟩)
  · exact .inr ((routing.mem_side pair true index).mpr ⟨assigned, last⟩)

/-- An original occurrence cannot belong to different scheduled physical interfaces or different sides. -/
public theorem ownership_unique (routing : PortRouting faces ports) {index : Fin ports.length}
    {first last : CellPair partition} {firstSide lastSide : Bool}
    (source : index ∈ routing.side first firstSide) (target : index ∈ routing.side last lastSide) :
    first = last ∧ firstSide = lastSide := by
  have owned := (routing.mem_side first firstSide index).mp source
  have other := (routing.mem_side last lastSide index).mp target
  have same := Option.some.inj (owned.1.symm.trans other.1)
  refine ⟨same, ?_⟩
  cases same
  have proper := (routing.interfaceOf_cells index first owned.1).1
  cases firstSide <;> cases lastSide
  · rfl
  · exact (Nat.ne_of_lt proper (congrArg Fin.val (owned.2.symm.trans other.2))).elim
  · exact (Nat.ne_of_lt proper (congrArg Fin.val (other.2.symm.trans owned.2))).elim
  · rfl

/-- Read the actual retained port data of one scheduled original side. -/
public def directed (routing : PortRouting faces ports) (pair : CellPair partition) (last : Bool) :
    List DirectedPort :=
  (routing.side pair last).map fun index => (ports.get index).port

/-- A local bank index reads the exact input occurrence, even when several ports have equal weights. -/
public def original (routing : PortRouting faces ports) (pair : CellPair partition) (last : Bool)
    (index : Fin (routing.directed pair last).length) : Fin ports.length :=
  (routing.side pair last).get
    ⟨index.val, by
      have length : (routing.directed pair last).length = (routing.side pair last).length :=
        Map.length_map (fun slot => (ports.get slot).port) (routing.side pair last)
      exact (congrArg (fun limit => index.val < limit) length) ▸ index.isLt⟩

/-- The local bank row reads its original port from the original input list. -/
public theorem directed_get (routing : PortRouting faces ports) (pair : CellPair partition) (last : Bool)
    (row : Fin (routing.directed pair last).length) :
    (routing.directed pair last).get row = (ports.get (routing.original pair last row)).port := by
  unfold directed original
  exact Map.getElem_map _ _ _ _ _

/-- Local bank indices come only from their exact scheduled original side. -/
public theorem original_mem (routing : PortRouting faces ports) (pair : CellPair partition) (last : Bool)
    (row : Fin (routing.directed pair last).length) : routing.original pair last row ∈ routing.side pair last := by
  unfold original
  exact List.getElem_mem _

/-- A retained original occurrence has only one local row on its scheduled side. -/
public theorem original_injective (routing : PortRouting faces ports) (pair : CellPair partition) (last : Bool) :
    Function.Injective (routing.original pair last) := by
  intro first second same
  unfold original at same
  exact Fin.ext (Purelib.Data.List.Nodup.getElem_index_injective (routing.side_unique pair last) _ _ same)

/-- Every retained original side index is present in the actual local bank. -/
public theorem exists_original (routing : PortRouting faces ports) (pair : CellPair partition) (last : Bool)
    (index : Fin ports.length) (present : index ∈ routing.side pair last) :
    ∃ row : Fin (routing.directed pair last).length, routing.original pair last row = index := by
  obtain ⟨slot, bounded, reads⟩ := Purelib.Data.List.Membership.getElem_of_mem present
  have length : (routing.directed pair last).length = (routing.side pair last).length :=
        Map.length_map (fun slot => (ports.get slot).port) (routing.side pair last)
  exact ⟨⟨slot, (congrArg (fun limit => slot < limit) length).symm ▸ bounded⟩, reads⟩

set_option genInjectivity false in
/-- One scheduled interface retains the original geometric bank and the reciprocal search over it. -/
public structure InterfaceAssembly (routing : PortRouting faces ports) (pair : CellPair partition)
    (labels : Index partition → Fin 4 → Bool) where
  /-- The bank reads exactly the original occurrences of the two sides of this physical interface. -/
  bank : PortBank (faces pair.1 pair.2) (routing.directed pair false) (routing.directed pair true)
    (labels pair.1) (labels pair.2)
  /-- Both original directions use that same checked bank. -/
  assembly : bank.Assembly

/-- Build the exact bank once for this physical interface. -/
private def assembleOne (routing : PortRouting faces ports) (labels : Index partition → Fin 4 → Bool)
    (pair : CellPair partition) : InterfaceAssembly routing pair labels :=
  let bank := PortBank.build (faces pair.1 pair.2) (routing.directed pair false)
    (routing.directed pair true) (labels pair.1) (labels pair.2)
  ⟨bank, bank.assemble⟩

/-- Assemble every scheduled physical pair once, retaining the original pair as the result index. -/
public def assemble (routing : PortRouting faces ports) (labels : Index partition → Fin 4 → Bool) :
    List (Σ pair : CellPair partition, InterfaceAssembly routing pair labels) :=
  routing.interfaces.map fun pair => ⟨pair, routing.assembleOne labels pair⟩

/-- The assembled results retain the whole unique interface schedule in its original order. -/
public theorem assemble_keys (routing : PortRouting faces ports) (labels : Index partition → Fin 4 → Bool) :
    (routing.assemble labels).map Sigma.fst = routing.interfaces := by
  exact Map.map_sigma_fst (routing.assembleOne labels) routing.interfaces

/-- No two assembled banks carry the same original physical interface key. -/
public theorem assemble_keys_unique (routing : PortRouting faces ports) (labels : Index partition → Fin 4 → Bool) :
    ((routing.assemble labels).map Sigma.fst).Nodup :=
  (routing.assemble_keys labels).symm ▸ routing.interfaces_unique

/-- An owned original port is present at an original bank and a local row of that bank.

The assembled interface index reads the canonical key. The local row
reads the exact original occurrence through the retained side list.
-/
public theorem assemble_covers (routing : PortRouting faces ports) (labels : Index partition → Fin 4 → Bool)
    (index : Fin ports.length) (pair : CellPair partition) (assigned : routing.interfaceOf index = some pair) :
    ∃ group : Fin (routing.assemble labels).length,
      ((routing.assemble labels).get group).1 = pair ∧
        ∃ last : Bool, ∃ row : Fin (routing.directed pair last).length,
          routing.original pair last row = index := by
  have covered := routing.owned_covered index pair assigned
  have keyed : pair ∈ (routing.assemble labels).map Sigma.fst :=
    (routing.assemble_keys labels).symm ▸ covered.1
  obtain ⟨slot, bounded, reads⟩ := Purelib.Data.List.Membership.getElem_of_mem keyed
  have length : ((routing.assemble labels).map Sigma.fst).length = (routing.assemble labels).length :=
    Map.length_map Sigma.fst (routing.assemble labels)
  have group := (congrArg (fun limit => slot < limit) length) ▸ bounded
  refine ⟨⟨slot, group⟩,
    (Map.getElem_map Sigma.fst _ slot group bounded).symm.trans reads, ?_⟩
  rcases covered.2 with first | last
  · exact ⟨false, routing.exists_original pair false index first⟩
  · exact ⟨true, routing.exists_original pair true index last⟩

end PortRouting

end Purelib.Geometry.Space.Box.Partition.Tetrahedra
