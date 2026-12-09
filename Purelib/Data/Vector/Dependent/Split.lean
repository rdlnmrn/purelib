module

public import Purelib.Data.Vector.Dependent

/-! # Split an original dependent vector of paired entries -/

namespace Purelib.Data.Vector.DependentVector

universe u v

/-- Split each original dependent entry into its first and second fields.

The second vector is indexed by the actual first fields in the returned
first vector. The structural traversal consumes every original pair once
and preserves its original bounded position.
-/
@[expose] public def unzip : {size : Nat} → {First : Fin size → Type u} →
    {Second : (index : Fin size) → First index → Type v} →
    DependentVector (fun index => (first : First index) × Second index first) →
    (first : DependentVector First) × DependentVector (fun index => Second index (first.get index))
  | _, _, _, .nil => ⟨.nil, .nil⟩
  | _ + 1, _, _, .cons head tail =>
    let rest := unzip tail
    ⟨.cons head.1 rest.1, .cons head.2 rest.2⟩

/-- The first output retains the first field of each original paired entry. -/
public theorem unzip_first : ∀ {size : Nat} {First : Fin size → Type u}
    {Second : (index : Fin size) → First index → Type v}
    (entries : DependentVector (fun index => (first : First index) × Second index first))
    (index : Fin size), entries.unzip.1.get index = (entries.get index).1
  | _, _, _, .nil, index => Fin.elim0 index
  | _, _, _, .cons _ _, ⟨0, _⟩ => rfl
  | _, _, _, .cons _ tail, ⟨index + 1, bound⟩ =>
    unzip_first tail ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- The second output retains the second field at the same original paired position. -/
public theorem unzip_second : ∀ {size : Nat} {First : Fin size → Type u}
    {Second : (index : Fin size) → First index → Type v}
    (entries : DependentVector (fun index => (first : First index) × Second index first))
    (index : Fin size), HEq (entries.unzip.2.get index) (entries.get index).2
  | _, _, _, .nil, index => Fin.elim0 index
  | _, _, _, .cons _ _, ⟨0, _⟩ => HEq.rfl
  | _, _, _, .cons _ tail, ⟨index + 1, bound⟩ =>
    unzip_second tail ⟨index, Nat.lt_of_succ_lt_succ bound⟩

end Purelib.Data.Vector.DependentVector
