module

public import Purelib.Algebra.Field.Finite.Prime

/-!
# An executable eleven-element field

The `Fin 11` carrier retains modular addition, multiplication and negation via
`Purelib.Algebra.Field.Finite.Prime` with its total reciprocal table.
-/

namespace Purelib.Algebra.Field.Finite.Eleven

open Purelib.Algebra
open Purelib.Algebra.Field

public section

/-- The executable residue carrier with 11 elements.

The abbreviation retains the core finite type `Fin 11` and its bounded natural representatives. -/
abbrev Element := Fin 11

/-- The modulus 11 is nonzero. -/
instance instNeZeroEleven : NeZero 11 := ⟨fun equal => Nat.noConfusion equal⟩

/-- The zero residue in the 11-element carrier. -/
instance instZero : Zero Element := ⟨⟨0, by decide⟩⟩

/-- The unit residue in the 11-element carrier. -/
instance instOne : One Element := ⟨⟨1, by decide⟩⟩

/-- Compute the total reciprocal on residues modulo 11. -/
@[expose] def inverse (value : Element) : Element :=
  if value.val == 2 then 6 else
  if value.val == 3 then 4 else
  if value.val == 4 then 3 else
  if value.val == 5 then 9 else
  if value.val == 6 then 2 else
  if value.val == 7 then 8 else
  if value.val == 8 then 7 else
  if value.val == 9 then 5 else value

/-- Use the displayed finite reciprocal table as total inversion. -/
instance instInv : Inv Element := ⟨inverse⟩

/-- Divide residues by multiplying by the displayed total reciprocal. -/
instance instDiv : Div Element := ⟨fun left right => left * right⁻¹⟩

/-- Equip the 11-element carrier with its checked commutative-ring laws. -/
instance instCommRing : CommRing Element := Modular.Fin.finCommRing 11

/-- Equip the 11-element carrier with its executable explicit-field structure. -/
instance instExplicitField : ExplicitField Element :=
  Prime.explicitFieldOfInverse 11 inverse (by decide) rfl (by decide)

/-- The zero and unit residues are distinct modulo 11. -/
instance instNontrivial : Nontrivial Element := Prime.nontrivialOfZeroNeOne 11 (by decide)

/-- The natural cast of 11 vanishes in the 11-element field. -/
theorem eleven_eq_zero : (11 : Element) = 0 := Prime.modulus_cast_eq_zero 11

/-- Every nonzero residue modulo 11 multiplied by its displayed inverse gives one. -/
theorem mul_inverse (value : Element) (nonzero : value ≠ 0) :
    value * value⁻¹ = 1 :=
  ExplicitField.mul_inv_cancel value nonzero

end

end Purelib.Algebra.Field.Finite.Eleven
