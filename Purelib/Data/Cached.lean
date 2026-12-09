module

/-! # Cached values with defining specification equalities

A nominal two-field record pairing one retained executable value with the
equality identifying it with its specification expression. Storing a single
`Cached spec` field replaces paired `(x : α)` and `(x_eq : x = spec)` fields
while preserving exact cache reuse and avoiding nested `Subtype` wrappers.
-/

public section

namespace Purelib.Data

universe u v

set_option genInjectivity false in
/-- One retained executable value paired with its defining specification equality. -/
structure Cached {α : Type u} (spec : α) : Type u where
  /-- The retained executable value, evaluated once. -/
  value : α
  /-- Exact identity linking the retained value to its specification expression. -/
  eq : value = spec

namespace Cached

/-- Retain an already-evaluated specification expression by reflexivity. -/
@[expose, noinline] def of {α : Type u} (spec : α) : Cached spec :=
  ⟨spec, rfl⟩

/-- Retain a supplied value together with its explicit specification equality. -/
@[expose] def ofEq {α : Type u} {spec : α} (value : α) (eq : value = spec) : Cached spec :=
  ⟨value, eq⟩

/-- Apply a function to a retained cached value while preserving its specification equality. -/
@[expose] def map {α : Type u} {β : Type v} {spec : α} (f : α → β) (cached : Cached spec) : Cached (f spec) :=
  ⟨f cached.value, congrArg f cached.eq⟩

/-- Transport a retained cached value across a specification equality without re-evaluating it. -/
@[expose] def cast {α : Type u} {spec₁ spec₂ : α} (cached : Cached spec₁) (h : spec₁ = spec₂) : Cached spec₂ :=
  ⟨cached.value, cached.eq.trans h⟩

/-- Reading `Cached.of` returns the supplied specification value. -/
theorem of_value {α : Type u} (spec : α) : (of spec).value = spec := rfl

/-- Reading `Cached.map` applies the function directly to the retained value. -/
theorem map_value {α : Type u} {β : Type v} {spec : α} (f : α → β) (cached : Cached spec) :
    (cached.map f).value = f cached.value := rfl

/-- Transporting a cached value preserves its retained runtime value unchanged. -/
theorem cast_value {α : Type u} {spec₁ spec₂ : α} (cached : Cached spec₁) (h : spec₁ = spec₂) :
    (cached.cast h).value = cached.value := rfl

end Cached

end Purelib.Data
