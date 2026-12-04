module

public import Purelib.Algebra.Field.Finite.Prime

/-!
# An executable seven-element field

The `Fin 7` carrier retains modular addition, multiplication and negation via
`Purelib.Algebra.Field.Finite.Prime` with its total reciprocal table.
-/

namespace Purelib.Algebra.Field.Finite.Seven

open Purelib.Algebra
open Purelib.Algebra.Field

public section

/-- The executable residue carrier with 7 elements.

The abbreviation retains the core finite type `Fin 7` and its bounded natural representatives. -/
abbrev Element := Fin 7

/-- The modulus 7 is nonzero. -/
instance instNeZeroSeven : NeZero 7 := ⟨fun equal => Nat.noConfusion equal⟩

/-- The zero residue in the 7-element carrier. -/
instance instZero : Zero Element := ⟨⟨0, by decide⟩⟩

/-- The unit residue in the 7-element carrier. -/
instance instOne : One Element := ⟨⟨1, by decide⟩⟩

/-- Compute the total reciprocal on residues modulo 7. -/
@[expose] def inverse (value : Element) : Element :=
  if value.val == 2 then 4 else
  if value.val == 3 then 5 else
  if value.val == 4 then 2 else
  if value.val == 5 then 3 else value

/-- Use the displayed finite reciprocal table as total inversion. -/
instance instInv : Inv Element := ⟨inverse⟩

/-- Divide residues by multiplying by the displayed total reciprocal. -/
instance instDiv : Div Element := ⟨fun left right => left * right⁻¹⟩

/-- Equip the 7-element carrier with its checked commutative-ring laws. -/
instance instCommRing : CommRing Element := Modular.Fin.finCommRing 7

/-- Equip the 7-element carrier with its executable explicit-field structure. -/
instance instExplicitField : ExplicitField Element :=
  Prime.explicitFieldOfInverse 7 inverse (by decide) rfl (by decide)

/-- The zero and unit residues are distinct modulo 7. -/
instance instNontrivial : Nontrivial Element := Prime.nontrivialOfZeroNeOne 7 (by decide)

/-- The natural cast of 7 vanishes in the 7-element field. -/
theorem seven_eq_zero : (7 : Element) = 0 := Prime.modulus_cast_eq_zero 7

/-- Every nonzero residue modulo 7 multiplied by its displayed inverse gives one. -/
theorem mul_inverse (value : Element) (nonzero : value ≠ 0) :
    value * value⁻¹ = 1 :=
  ExplicitField.mul_inv_cancel value nonzero

end

end Purelib.Algebra.Field.Finite.Seven
