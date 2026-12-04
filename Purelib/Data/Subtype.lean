module

/-! # Retained subtype values with their defining equality

The original value is supplied once. Its subtype records the same value
and reflexive equality without invoking a producer or rebuilding data.
-/

public section

namespace Purelib.Data.Subtype

universe u

/-- Retain one supplied value with its exact reflexive equality certificate. -/
@[expose, noinline] def withEq {α : Type u} (value : α) : { retained : α // retained = value } :=
  ⟨value, rfl⟩

/-- The retained subtype is the complete original value and its defining equality. -/
theorem withEq_eq {α : Type u} (value : α) : withEq value = ⟨value, rfl⟩ := rfl

/-- Reading the certified subtype returns the same supplied value. -/
theorem withEq_val {α : Type u} (value : α) : (withEq value).val = value := rfl

end Purelib.Data.Subtype
