module

public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Data.Vector.Basic
import Purelib.Data.Fin.Bijection.Search

/-!
# Retained values of finite bijections

One checked source/target pair supplies both forward and backward cache hits.
Other queries use the original maps. Pointwise readbacks preserve the complete
bijection without identifying functions by extensionality.
-/

public section

namespace Purelib.Data.Fin.Bijection

/-- Cache both directions of one checked value of the original finite bijection.

The supplied target is the original forward image of the supplied source.
Both maps return those retained indices at that pair and use the original maps
elsewhere. Their pointwise readbacks transport the two original inverse laws.
-/
@[expose] def cache {sourceCount targetCount : Nat}
    (original : Bijection sourceCount targetCount) (source : Fin sourceCount)
    (target : Fin targetCount) (same : target = original.forward source) :
    Bijection sourceCount targetCount :=
  let forward := fun index => if index = source then target else original.forward index
  let backward := fun index => if index = target then source else original.backward index
  have forwardEq (index : Fin sourceCount) : forward index = original.forward index := by
    change (if index = source then target else original.forward index) = original.forward index
    by_cases equal : index = source
    · cases equal
      exact (ite_eq_left rfl).trans same
    · exact ite_eq_right equal
  have backwardEq (index : Fin targetCount) : backward index = original.backward index := by
    change (if index = target then source else original.backward index) = original.backward index
    by_cases equal : index = target
    · cases equal
      have inverse : original.backward target = source :=
        (congrArg original.backward same).trans (original.backward_forward source)
      exact (ite_eq_left rfl).trans inverse.symm
    · exact ite_eq_right equal
  { forward := forward
    backward := backward
    backward_forward := fun index =>
      (backwardEq (forward index)).trans
        ((congrArg original.backward (forwardEq index)).trans (original.backward_forward index))
    forward_backward := fun index =>
      (forwardEq (backward index)).trans
        ((congrArg original.forward (backwardEq index)).trans (original.forward_backward index)) }

/-- Every cached forward reading equals the original forward reading at that same index. -/
theorem cache_forward {sourceCount targetCount : Nat}
    (original : Bijection sourceCount targetCount) (source : Fin sourceCount)
    (target : Fin targetCount) (same : target = original.forward source) (index : Fin sourceCount) :
    (original.cache source target same).forward index = original.forward index := by
  change (if index = source then target else original.forward index) = original.forward index
  by_cases equal : index = source
  · cases equal
    exact (ite_eq_left rfl).trans same
  · exact ite_eq_right equal

/-- Every cached backward reading equals the original backward reading at that same index. -/
theorem cache_backward {sourceCount targetCount : Nat}
    (original : Bijection sourceCount targetCount) (source : Fin sourceCount)
    (target : Fin targetCount) (same : target = original.forward source) (index : Fin targetCount) :
    (original.cache source target same).backward index = original.backward index := by
  change (if index = target then source else original.backward index) = original.backward index
  by_cases equal : index = target
  · cases equal
    have inverse : original.backward target = source :=
      (congrArg original.backward same).trans (original.backward_forward source)
    exact (ite_eq_left rfl).trans inverse.symm
  · exact ite_eq_right equal

/-- The retained source query reads the supplied target without evaluating the original forward map. -/
theorem cache_forward_source {sourceCount targetCount : Nat}
    (original : Bijection sourceCount targetCount) (source : Fin sourceCount)
    (target : Fin targetCount) (same : target = original.forward source) :
    (original.cache source target same).forward source = target := by
  change (if source = source then target else original.forward source) = target
  exact ite_eq_left rfl

/-- The retained target query reads the supplied source without evaluating the original backward map. -/
theorem cache_backward_target {sourceCount targetCount : Nat}
    (original : Bijection sourceCount targetCount) (source : Fin sourceCount)
    (target : Fin targetCount) (same : target = original.forward source) :
    (original.cache source target same).backward target = source := by
  change (if target = target then source else original.backward target) = source
  exact ite_eq_left rfl

/-- Caching a checked pair preserves the complete original finite matching pointwise. -/
theorem cache_same {sourceCount targetCount : Nat}
    (original : Bijection sourceCount targetCount) (source : Fin sourceCount)
    (target : Fin targetCount) (same : target = original.forward source) :
    Same (original.cache source target same) original :=
  cache_forward original source target same

/-- The complete stored forward and backward values of the same finite bijection.

Both vectors retain their original source and target bounds. Each entry
carries a pointwise readback to the supplied bijection, so the two maps
can be recovered from the vectors without identifying functions.
-/
@[expose] def Values {sourceCount targetCount : Nat}
    (original : Bijection sourceCount targetCount) : Type :=
  (_forward : {entries : Data.Vector (Fin targetCount) sourceCount //
    ∀ index, entries index = original.forward index}) ×
  {entries : Data.Vector (Fin sourceCount) targetCount //
    ∀ index, entries index = original.backward index}

/-- Materialize both directions of the supplied finite bijection once.

The original maps are passed as values to the two bounded vector
constructions. Later reads use those stored numerical indices; a backward
map implemented by finite search is evaluated only during this preparation.
-/
def prepareValues {sourceCount targetCount : Nat}
    (original : Bijection sourceCount targetCount) : Values original :=
  let forward := Vector.Basic.vectorOfFn (n := sourceCount) original.forward
  let backward := Vector.Basic.vectorOfFn (n := targetCount) original.backward
  ⟨⟨forward, Vector.Basic.vectorOfFn_apply original.forward⟩,
    ⟨backward, Vector.Basic.vectorOfFn_apply original.backward⟩⟩

namespace Values

variable {sourceCount targetCount : Nat} {original : Bijection sourceCount targetCount}

/-- Read the complete stored source-to-target index vector. -/
@[expose] def forward (values : Values original) : Data.Vector (Fin targetCount) sourceCount := values.1.val

/-- Read the complete stored target-to-source index vector. -/
@[expose] def backward (values : Values original) : Data.Vector (Fin sourceCount) targetCount := values.2.val

/-- Every saved forward entry reads the same original forward index. -/
theorem forward_eq (values : Values original) (index : Fin sourceCount) :
    values.forward index = original.forward index := values.1.property index

/-- Every saved backward entry reads the same original backward index. -/
theorem backward_eq (values : Values original) (index : Fin targetCount) :
    values.backward index = original.backward index := values.2.property index

/-- Recover a finite bijection whose two maps read only the supplied vectors.

The original inverse laws are transported through the saved pointwise
readbacks. Neither original numerical map is used by the returned maps.
-/
@[expose] def toBijection (original : Bijection sourceCount targetCount)
    (values : Values original) : Bijection sourceCount targetCount :=
  { forward := fun index => values.forward index
    backward := fun index => values.backward index
    backward_forward := fun index =>
      (values.backward_eq (values.forward index)).trans
        ((congrArg original.backward (values.forward_eq index)).trans (original.backward_forward index))
    forward_backward := fun index =>
      (values.forward_eq (values.backward index)).trans
        ((congrArg original.forward (values.backward_eq index)).trans (original.forward_backward index)) }

/-- The vector-backed forward map reads the retained forward vector. -/
theorem toBijection_forward (original : Bijection sourceCount targetCount)
    (values : Values original) (index : Fin sourceCount) :
    (values.toBijection original).forward index = values.forward index := rfl

/-- The vector-backed backward map reads the retained backward vector. -/
theorem toBijection_backward (original : Bijection sourceCount targetCount)
    (values : Values original) (index : Fin targetCount) :
    (values.toBijection original).backward index = values.backward index := rfl

end Values

/-- Complete an injective finite map using the same reference bijection and cache both directions.

The reference bijection identifies each target with its original source,
without equating the two finite counts. Its backward indices are stored
once before the induced target endomap is inverted by bounded search.
The returned original bijection, both numerical vectors and pointwise
forward readbacks retain that actual construction.
-/
def prepareInjectiveValues {sourceCount targetCount : Nat}
    (reference : Bijection sourceCount targetCount) (map : Fin sourceCount → Fin targetCount)
    (injective : Function.Injective map) :
    (original : Bijection sourceCount targetCount) ×
      {_values : Values original // ∀ index, original.forward index = map index} := by
  let inverseReference : {entries : Data.Vector (Fin sourceCount) targetCount //
      ∀ index, entries index = reference.backward index} :=
    ⟨Vector.Basic.vectorOfFn (n := targetCount) reference.backward,
      Vector.Basic.vectorOfFn_apply reference.backward⟩
  let moved : Fin targetCount → Fin targetCount := fun index => map (inverseReference.val index)
  have movedInjective : Function.Injective moved := by
    intro first last same
    have sourceEqual : reference.backward first = reference.backward last :=
      (inverseReference.property first).symm.trans
        ((injective same).trans (inverseReference.property last))
    exact (reference.forward_backward first).symm.trans
      ((congrArg reference.forward sourceEqual).trans (reference.forward_backward last))
  let permutation := ofInjectiveEndomap moved movedInjective
  let original : Bijection sourceCount targetCount :=
    { forward := map
      backward := fun index => inverseReference.val (permutation.backward index)
      backward_forward := by
        intro index
        have atSource : moved (reference.forward index) = map index :=
          congrArg map ((inverseReference.property (reference.forward index)).trans
            (reference.backward_forward index))
        have inverseIndex : permutation.backward (map index) = reference.forward index :=
          (congrArg permutation.backward atSource).symm.trans
            (permutation.backward_forward (reference.forward index))
        exact (congrArg (fun position => inverseReference.val position) inverseIndex).trans
          ((inverseReference.property (reference.forward index)).trans (reference.backward_forward index))
      forward_backward := fun index => permutation.forward_backward index }
  exact ⟨original, ⟨prepareValues original, fun _ => rfl⟩⟩

end Purelib.Data.Fin.Bijection

end
