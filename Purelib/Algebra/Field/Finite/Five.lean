module

public import Purelib.Algebra.Field.Finite.Prime

/-!
# An executable five-element field

This small concrete model complements `FieldEleven`. In `F₅`, the element `2`
squares to `-1`, so it exhibits the null directions used in Chapter 5. The field
operations and inverse table are finite data derived via
`Purelib.Algebra.Field.Finite.Prime`.
-/

namespace Purelib.Algebra.Field.Finite.Five

open Purelib.Algebra
open Purelib.Algebra.Field

@[expose] public section

/-- The executable residue carrier with 5 elements.

The abbreviation retains the core finite type `Fin 5` and its bounded natural representatives. -/
abbrev Element := Fin 5

/-- The modulus 5 is nonzero. -/
instance instNeZeroFive : NeZero 5 := ⟨fun equal => Nat.noConfusion equal⟩

/-- The zero residue in the 5-element carrier. -/
instance instZero : Zero Element := ⟨⟨0, by decide⟩⟩

/-- The unit residue in the 5-element carrier. -/
instance instOne : One Element := ⟨⟨1, by decide⟩⟩

/-- Compute the total reciprocal by exchanging residues two and three.

Zero, one and four retain their input residue; two and three exchange places, so every nonzero residue maps to its
multiplicative inverse. -/
def inverse (value : Element) : Element :=
  if value.val == 2 then 3 else if value.val == 3 then 2 else value

/-- Use the displayed finite reciprocal table as total inversion. -/
instance instInv : Inv Element := ⟨inverse⟩

/-- Divide residues by multiplying by the displayed total reciprocal. -/
instance instDiv : Div Element := ⟨fun left right => left * right⁻¹⟩

/-- Equip the 5-element carrier with its checked commutative-ring laws. -/
instance instCommRing : CommRing Element := Modular.Fin.finCommRing 5

/-- Equip the 5-element carrier with its executable explicit-field structure. -/
instance instExplicitField : ExplicitField Element :=
  Prime.explicitFieldOfInverse 5 inverse (by decide) rfl (by decide)

/-- The zero and unit residues are distinct modulo 5. -/
instance instNontrivial : Nontrivial Element := Prime.nontrivialOfZeroNeOne 5 (by decide)

/-- The natural cast of 5 vanishes in the 5-element field. -/
theorem five_eq_zero : (5 : Element) = 0 := Prime.modulus_cast_eq_zero 5

/-- Every nonzero residue modulo 5 multiplied by its displayed inverse gives one. -/
theorem mul_inverse (value : Element) (nonzero : value ≠ 0) :
    value * value⁻¹ = 1 :=
  ExplicitField.mul_inv_cancel value nonzero

/-- Every nonzero residue in the five-element field has square one or four. -/
theorem square_eq_one_or_four_of_nonzero
    (value : Element) (nonzero : value ≠ 0) :
    value ^ 2 = 1 ∨ value ^ 2 = 4 := by
  decide +revert

end

end Purelib.Algebra.Field.Finite.Five
