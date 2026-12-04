module

public import Purelib.Algebra.Field.Finite.Prime

/-!
# An executable thirteen-element field

The `Fin 13` carrier retains modular addition, multiplication and negation via
`Purelib.Algebra.Field.Finite.Prime` with its total reciprocal table.
-/

namespace Purelib.Algebra.Field.Finite.Thirteen

open Purelib.Algebra
open Purelib.Algebra.Field

public section

/-- The executable residue carrier with 13 elements.

The abbreviation retains the core finite type `Fin 13` and its bounded natural representatives. -/
abbrev Element := Fin 13

/-- The modulus 13 is nonzero. -/
instance instNeZeroThirteen : NeZero 13 := ⟨fun equal => Nat.noConfusion equal⟩

/-- The zero residue in the 13-element carrier. -/
instance instZero : Zero Element := ⟨⟨0, by decide⟩⟩

/-- The unit residue in the 13-element carrier. -/
instance instOne : One Element := ⟨⟨1, by decide⟩⟩

/-- Compute the total reciprocal on residues modulo 13. -/
@[expose] def inverse (value : Element) : Element :=
  if value.val == 2 then 7 else
  if value.val == 3 then 9 else
  if value.val == 4 then 10 else
  if value.val == 5 then 8 else
  if value.val == 6 then 11 else
  if value.val == 7 then 2 else
  if value.val == 8 then 5 else
  if value.val == 9 then 3 else
  if value.val == 10 then 4 else
  if value.val == 11 then 6 else value

/-- Use the displayed finite reciprocal table as total inversion. -/
instance instInv : Inv Element := ⟨inverse⟩

/-- Divide residues by multiplying by the displayed total reciprocal. -/
instance instDiv : Div Element := ⟨fun left right => left * right⁻¹⟩

/-- Equip the 13-element carrier with its checked commutative-ring laws. -/
instance instCommRing : CommRing Element := Modular.Fin.finCommRing 13

/-- Equip the 13-element carrier with its executable explicit-field structure. -/
instance instExplicitField : ExplicitField Element :=
  Prime.explicitFieldOfInverse 13 inverse (by decide) rfl (by decide)

/-- The zero and unit residues are distinct modulo 13. -/
instance instNontrivial : Nontrivial Element := Prime.nontrivialOfZeroNeOne 13 (by decide)

/-- The natural cast of 13 vanishes in the 13-element field. -/
theorem thirteen_eq_zero : (13 : Element) = 0 := Prime.modulus_cast_eq_zero 13

/-- Every nonzero residue modulo 13 multiplied by its displayed inverse gives one. -/
theorem mul_inverse (value : Element) (nonzero : value ≠ 0) :
    value * value⁻¹ = 1 :=
  ExplicitField.mul_inv_cancel value nonzero

end

end Purelib.Algebra.Field.Finite.Thirteen
