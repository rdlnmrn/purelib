module
meta import Purelib.Elab.ConstructiveInjectivity

-- Exposed vector types and builders retain this direct successor evidence.
public import Purelib.Data.Nat.Order

/-!
# Materialized finite dependent vectors

Each entry keeps its own type and is computed once by `ofFn`. Lookup follows
the stored spine and finite index directly; neither choice nor function
extensionality is used to recover a dependent entry.
-/

namespace Purelib.Data.Vector

open scoped Purelib.Data.Nat

public section

universe u v

set_option genInjectivity false in
/-- A finite stored spine whose entries retain their index-dependent types.

Each constructor keeps the original family and dimension. The head has the
family's zero-index type and the tail keeps the successor-index family. -/
inductive DependentVector : {size : Nat} → (Fin size → Type u) → Type (u + 1) where
  /-- The empty dependent vector over the original empty family. -/ | nil {family : Fin 0 → Type u} : DependentVector
    family
  /-- Retain the original zero-index entry and the tail with its successor-shifted family. -/ | cons {size : Nat}
    {family : Fin (size + 1) → Type u}
      (head : family 0) (tail : DependentVector (fun index => family index.succ)) : DependentVector family

constructive_injectivity DependentVector

namespace DependentVector

/-- Read a dependent entry by following its retained finite index.

Lookup traverses the stored spine directly and returns the original family's
type at that index, without reconstructing an entry. -/
@[expose] def get : {size : Nat} → {family : Fin size → Type u} → DependentVector family → (index : Fin size) → family
  index
  | _, _, .nil, index => Fin.elim0 index
  | _, _, .cons head _, ⟨0, _⟩ => head
  | _, _, .cons _ tail, ⟨index + 1, bound⟩ => tail.get ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Store each entry of a finite dependent lookup exactly once.

The original family and dimension are retained in the resulting spine. Each
recursive tail materializes the successor-index entries of that family. -/
@[expose] def ofFn : {size : Nat} → {family : Fin size → Type u} → ((index : Fin size) → family index) → DependentVector
  family
  | 0, _, _ => .nil
  | _ + 1, _, entries => .cons (entries 0) (ofFn fun index => entries index.succ)

/-- Materialize checked entries once in increasing index order through a monadic reader.

Each actual returned entry identifies its complete original producer value.
The continuation receives the same stored spine and its whole defining
identity, without raising the reader's entry universe or rerunning a producer.
-/
def ofFnM {m : Type u → Type v} [Monad m] {α : Type u} :
    {size : Nat} → {family : Fin size → Type u} → (entries : (index : Fin size) → family index) →
    ((index : Fin size) → m {entry : family index // entry = entries index}) →
    ({stored : DependentVector family // stored = ofFn entries} → m α) → m α
  | 0, _, _, _, use => use ⟨.nil, rfl⟩
  | _ + 1, _, entries, load, use => do
      let first ← load 0
      ofFnM (fun index => entries index.succ) (fun index => load index.succ) fun remaining =>
        use ⟨.cons first.val remaining.val,
          (congrArg (fun entry => DependentVector.cons entry remaining.val) first.property).trans
            (congrArg (fun tail => DependentVector.cons (entries 0) tail) remaining.property)⟩

/-- Reading a materialized dependent vector recovers its original entry. -/
theorem ofFn_get {size : Nat} {family : Fin size → Type u} (entries : (index : Fin size) → family index) (index : Fin
  size) :
    (ofFn entries).get index = entries index := by
  induction size with
  | zero => exact Fin.elim0 index
  | succ size ih =>
      rcases index with ⟨index, bound⟩
      cases index with
      | zero => rfl
      | succ index =>
          exact ih (fun index => entries index.succ)
            ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Read an entry from a stored vector equal to a materialized family. -/
theorem get_of_eq_ofFn {size : Nat} {family : Fin size → Type u}
    (entries : (index : Fin size) → family index) (stored : DependentVector family)
    (same : stored = ofFn entries) (index : Fin size) : stored.get index = entries index :=
  (congrArg (fun values : DependentVector family => values.get index) same).trans
    (ofFn_get entries index)

/-- Pointwise equal retained constructors give the same whole materialized dependent vector.

Structural recursion compares each actual head and the original shifted
tail. It requires no equality between functions or reconstruction of an
entry from a proposition.
-/
theorem ofFn_congr : ∀ {size : Nat} {family : Fin size → Type u}
    (first second : (index : Fin size) → family index),
    (∀ index, first index = second index) → ofFn first = ofFn second
  | 0, _, _first, _second, _equal => rfl
  | size + 1, family, first, second, equal =>
      (congrArg (fun head : family 0 =>
        (DependentVector.cons head (ofFn fun index => first index.succ) : DependentVector family)) (equal 0)).trans
        (congrArg (fun tail : DependentVector (fun index : Fin size => family index.succ) =>
          (DependentVector.cons (second 0) tail : DependentVector family))
          (ofFn_congr (fun index => first index.succ) (fun index => second index.succ)
            (fun index => equal index.succ)))

/-- Transform each retained dependent entry once, preserving its original index and value in the result type.

Structural recursion consumes the original stored spine. Each output type
may depend on the same input payload, and each transformation receives
that actual payload before the original tail is traversed.
-/
@[expose] def mapValues : {size : Nat} → {family : Fin size → Type u} →
    (entries : DependentVector family) →
    {target : (index : Fin size) → family index → Type v} →
    ((index : Fin size) → (entry : family index) → target index entry) →
    DependentVector (fun index => target index (entries.get index))
  | _, _, .nil, _, _ => .nil
  | _ + 1, _, .cons head tail, target, transform =>
      .cons (transform 0 head)
        (mapValues tail (target := fun index entry => target index.succ entry)
          (fun index entry => transform index.succ entry))

/-- Reading a transformed entry recovers the transformation of the same retained input entry. -/
theorem mapValues_get : ∀ {size : Nat} {family : Fin size → Type u}
    (entries : DependentVector family)
    {target : (index : Fin size) → family index → Type v}
    (transform : (index : Fin size) → (entry : family index) → target index entry) (index : Fin size),
    (entries.mapValues transform).get index = transform index (entries.get index)
  | _, _, .nil, _, _, index => Fin.elim0 index
  | _, _, .cons _ _, _, _, ⟨0, _⟩ => rfl
  | _, _, .cons _ tail, _, transform, ⟨index + 1, bound⟩ =>
      mapValues_get tail (fun position entry => transform position.succ entry)
        ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- A selected original left entry or every original right entry, each with its exact stored-value identity.

The source vector remains the parent of every bounded lookup. Success
retains the selected payload itself; exhaustion retains all right payloads
in their original order with pointwise identities to the same source spine.
-/
abbrev Selection {size : Nat} {left : Fin size → Type u} {right : Fin size → Type v}
    (entries : DependentVector (fun index => PSum (left index) (right index))) :=
  PSum ((index : Fin size) × {value : left index // entries.get index = .inl value})
    {values : DependentVector right // ∀ index, entries.get index = .inr (values.get index)}

/-- Select the first retained left entry or retain every original right payload after finite exhaustion.

Structural recursion consumes the existing stored spine. No producer or
lookup is rerun to construct a selected payload; both branches retain exact
pointwise identities to their original parent entries.
-/
@[expose] def selectLeft : {size : Nat} → {left : Fin size → Type u} → {right : Fin size → Type v} →
    (entries : DependentVector (fun index => PSum (left index) (right index))) → Selection entries
  | _, _, _, .nil => .inr ⟨.nil, fun index => Fin.elim0 index⟩
  | _, _, _, .cons (.inl value) _ => .inl ⟨0, value, rfl⟩
  | _, _, _, .cons (.inr rejected) tail =>
      match tail.selectLeft with
      | .inl selected => .inl ⟨selected.1.succ, selected.2.val, selected.2.property⟩
      | .inr remaining => .inr ⟨.cons rejected remaining.val,
          fun index => Fin.cases rfl (fun position => remaining.property position) index⟩

/-- Fold the maximum natural weight over retained dependent entries.

The weight reads both the original index and its already stored entry. The empty
vector contributes zero; the computation never rebuilds an entry. -/
@[expose] def maximum : {size : Nat} → {family : Fin size → Type u} →
    ((index : Fin size) → family index → Nat) → DependentVector family → Nat
  | _, _, _, .nil => 0
  | _, _, weight, .cons head tail => max (weight 0 head) (tail.maximum fun index => weight index.succ)

/-- Every retained entry's scalar requirement is bounded by the stored maximum.

The bound follows the same spine and finite index as lookup, retaining the
weight's dependent entry type at every step. -/
theorem get_le_maximum : ∀ {size : Nat} {family : Fin size → Type u}
    (weight : (index : Fin size) → family index → Nat) (entries : DependentVector family) (index : Fin size),
    weight index (entries.get index) ≤ entries.maximum weight
  | _, _, _, .nil, index => Fin.elim0 index
  | _, _, _, .cons _ _, ⟨0, _⟩ => Nat.Order.le_max_left _ _
  | _, _, weight, .cons _ tail, ⟨index + 1, bound⟩ =>
      Nat.le_trans (get_le_maximum (fun index => weight index.succ) tail ⟨index, Nat.lt_of_succ_lt_succ bound⟩)
        (Nat.Order.le_max_right _ _)

/-- A common scalar ceiling bounds the maximum of retained dependent entries.

Each original entry is bounded at its retained finite index. The proof follows
only that vector's stored spine and combines the head and tail bounds. -/
theorem maximum_le {size : Nat} {family : Fin size → Type u}
    (entries : DependentVector family)
    (weight : (position : Fin size) → family position → Nat) (ceiling : Nat)
    (bounded : ∀ position, weight position (entries.get position) ≤ ceiling) :
    entries.maximum weight ≤ ceiling := by
  induction entries with
  | nil => exact Nat.zero_le _
  | cons head tail ih =>
    exact Nat.Order.max_le (bounded 0)
      (ih (fun position => weight position.succ) (fun position => bounded position.succ))

/-- Equal pointwise weights give the same maximum of retained dependent entries.

The vectors keep their original dimension and potentially different entry
families. Each vector's maximum bounds the other's equal pointwise weights,
and scalar antisymmetry identifies the two retained maxima. -/
theorem maximum_eq {size : Nat} {firstFamily : Fin size → Type u} {lastFamily : Fin size → Type v}
    (first : DependentVector firstFamily) (last : DependentVector lastFamily)
    (firstWeight : (position : Fin size) → firstFamily position → Nat)
    (lastWeight : (position : Fin size) → lastFamily position → Nat)
    (same : ∀ position, firstWeight position (first.get position) = lastWeight position (last.get position)) :
    first.maximum firstWeight = last.maximum lastWeight := by
  exact Nat.le_antisymm
    (maximum_le first firstWeight (last.maximum lastWeight)
      (fun position => (same position).symm ▸ get_le_maximum lastWeight last position))
    (maximum_le last lastWeight (first.maximum firstWeight)
      (fun position => same position ▸ get_le_maximum firstWeight first position))

/-- The maximum natural weight of a materialized three-index dependent bank.

The outer vector retains each row, each row retains its cells, and each cell
retains its original third-index entries. Three existing maximum folds use
exactly those stored spines and the supplied scalar weight.
-/
@[expose] def maximum3 {n m k : Nat} {family : Fin n → Fin m → Fin k → Type u}
    (weight : ∀ a b c, family a b c → Nat)
    (entries : DependentVector (fun a => DependentVector (fun b => DependentVector (family a b)))) : Nat :=
  entries.maximum (fun a rows => rows.maximum (fun b cells => cells.maximum (weight a b)))

/-- Each retained three-index entry has weight bounded by the bank maximum.

The original three indices select the same stored entry at every level.
Successive existing entry bounds compare its weight with the cell, row and
outer maxima without enumerating or recomputing any entry.
-/
theorem entry_le_maximum3 {n m k : Nat} {family : Fin n → Fin m → Fin k → Type u}
    (weight : ∀ a b c, family a b c → Nat)
    (entries : DependentVector (fun a => DependentVector (fun b => DependentVector (family a b))))
    (a : Fin n) (b : Fin m) (c : Fin k) :
    weight a b c (((entries.get a).get b).get c) ≤ maximum3 weight entries :=
  Nat.le_trans (get_le_maximum (weight a b) ((entries.get a).get b) c)
    (Nat.le_trans
      (get_le_maximum
        (fun b (cells : DependentVector (family a b)) => cells.maximum (weight a b)) (entries.get a) b)
      (get_le_maximum
        (fun a (rows : DependentVector (fun b => DependentVector (family a b))) =>
          rows.maximum (fun b cells => cells.maximum (weight a b))) entries a))

end DependentVector
end

end Purelib.Data.Vector

public section

namespace Purelib.Data.Vector.DependentVector

universe u

/-- Transport only the original dependent spine's exact dimension, retaining every stored entry.

The supplied equality changes the index carrier through its same Fin cast.
Equality elimination returns the original vector itself; no family entry,
length, constructor or source geometry is evaluated by this transport.
-/
@[expose] def cast {size targetSize : Nat} {family : Fin targetSize → Type u} (equal : size = targetSize)
    (entries : DependentVector (fun index : Fin size => family (Fin.cast equal index))) :
    DependentVector family := by
  cases equal
  exact entries

/-- A transported original dependent spine reads the same retained entry at its exact cast index. -/
theorem cast_get {size targetSize : Nat} {family : Fin targetSize → Type u} (equal : size = targetSize)
    (entries : DependentVector (fun index : Fin size => family (Fin.cast equal index))) (index : Fin size) :
    (entries.cast equal).get (Fin.cast equal index) = entries.get index := by
  cases equal
  rfl

end Purelib.Data.Vector.DependentVector

public section

namespace Purelib.Data.Vector.DependentVector

universe u v

/-- Transform each stored dependent entry once at its original finite index.

The callback receives the actual entry and its exact source readback. That
erased equality supports index-dependent target families while the
structural map retains the original ordered spine and dimension.
-/
def map : {size : Nat} → {source : Fin size → Type u} → {target : Fin size → Type v} →
    (entries : DependentVector source) →
    ((index : Fin size) → (entry : source index) → entry = entries.get index → target index) →
      DependentVector target
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons head tail, transform =>
      .cons (transform ⟨0, Nat.zero_lt_succ _⟩ head rfl)
        (map tail (fun index => transform index.succ))

/-- A structurally mapped entry is exactly the supplied transformation of its original stored entry. -/
theorem map_get : ∀ {size : Nat} {source : Fin size → Type u} {target : Fin size → Type v}
    (entries : DependentVector source)
    (transform : (index : Fin size) → (entry : source index) → entry = entries.get index → target index)
    (index : Fin size), (entries.map transform).get index = transform index (entries.get index) rfl
  | _, _, _, .nil, _, index => Fin.elim0 index
  | _, _, _, .cons _ _, _, ⟨0, _⟩ => rfl
  | _, _, _, .cons _ tail, transform, ⟨index + 1, bound⟩ =>
      map_get tail (fun index => transform index.succ) ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Pointwise equal entries identify two stored dependent spines over the same original family.

Structural induction compares the actual retained head and tail values.
The family and dimension stay fixed; no equality of functions or families,
entry enumeration or replacement data is required.
-/
theorem ext {size : Nat} {family : Fin size → Type u}
    (first last : DependentVector family)
    (same : ∀ index, first.get index = last.get index) : first = last := by
  induction first with
  | nil =>
    cases last
    rfl
  | cons head tail ih =>
    cases last with
    | cons otherHead otherTail =>
      have headEqual : head = otherHead := same ⟨0, Nat.zero_lt_succ _⟩
      have tailEqual : tail = otherTail := ih otherTail (fun index => same index.succ)
      cases headEqual
      cases tailEqual
      rfl

/-- Transport each retained dependent entry through its exact scalar type equality and true size cast.

The original structural map builds a typed spine and returns every same
stored payload through an erased scalar cast. The final dimension cast
preserves its actual finite position. No equality of family functions or
heterogeneous equality of whole spines is assumed or asserted.
-/
def castEntries {size target : Nat} {oldFamily : Fin size → Type u} {newFamily : Fin target → Type u}
    (dimension : size = target) (values : DependentVector oldFamily)
    (retained : ∀ index, oldFamily index = newFamily (Fin.cast dimension index)) :
    DependentVector newFamily :=
  (values.map (fun index entry _ => _root_.cast (retained index) entry)).cast dimension

/-- Read the same complete original entry at the true inverse-cast finite position after typed spine transport. -/
theorem castEntries_get {size target : Nat} {oldFamily : Fin size → Type u} {newFamily : Fin target → Type u}
    (dimension : size = target) (values : DependentVector oldFamily)
    (retained : ∀ index, oldFamily index = newFamily (Fin.cast dimension index)) (index : Fin target) :
    HEq ((castEntries dimension values retained).get index) (values.get (Fin.cast dimension.symm index)) := by
  cases dimension
  dsimp only [castEntries]
  have first := cast_get rfl
    (values.map (fun index entry _ => _root_.cast (retained index) entry)) index
  have last := map_get values (fun index entry _ => _root_.cast (retained index) entry) index
  exact (heq_of_eq first).trans ((heq_of_eq last).trans (cast_heq _ _))

end Purelib.Data.Vector.DependentVector
