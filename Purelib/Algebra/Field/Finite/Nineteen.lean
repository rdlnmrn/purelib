module

public import Purelib.Algebra.Field.Finite.Prime

/-!
# An executable nineteen-element field

The `Fin 19` carrier retains modular addition, multiplication and negation via
`Purelib.Algebra.Field.Finite.Prime` with its total reciprocal table.
-/

namespace Purelib.Algebra.Field.Finite.Nineteen

open Purelib.Algebra
open Purelib.Algebra.Field

public section

/-- The executable residue carrier with 19 elements.

The abbreviation retains the core finite type `Fin 19` and its bounded natural representatives. -/
abbrev Element := Fin 19

/-- The modulus 19 is nonzero. -/
instance instNeZeroNineteen : NeZero 19 := ⟨fun equal => Nat.noConfusion equal⟩

/-- The zero residue in the 19-element carrier. -/
instance instZero : Zero Element := ⟨⟨0, by decide⟩⟩

/-- The unit residue in the 19-element carrier. -/
instance instOne : One Element := ⟨⟨1, by decide⟩⟩

/-- Compute the total reciprocal on residues modulo 19. -/
@[expose] def inverse (value : Element) : Element :=
  if value.val == 0 then 0 else
  if value.val == 1 then 1 else
  if value.val == 2 then 10 else
  if value.val == 3 then 13 else
  if value.val == 4 then 5 else
  if value.val == 5 then 4 else
  if value.val == 6 then 16 else
  if value.val == 7 then 11 else
  if value.val == 8 then 12 else
  if value.val == 9 then 17 else
  if value.val == 10 then 2 else
  if value.val == 11 then 7 else
  if value.val == 12 then 8 else
  if value.val == 13 then 3 else
  if value.val == 14 then 15 else
  if value.val == 15 then 14 else
  if value.val == 16 then 6 else
  if value.val == 17 then 9 else
  if value.val == 18 then 18 else
  0

/-- Use the displayed finite reciprocal table as total inversion. -/
instance instInv : Inv Element := ⟨inverse⟩

/-- Divide residues by multiplying by the displayed total reciprocal. -/
instance instDiv : Div Element := ⟨fun left right => left * right⁻¹⟩

/-- Equip the 19-element carrier with its checked commutative-ring laws. -/
instance instCommRing : CommRing Element := Modular.Fin.finCommRing 19

/-- Equip the 19-element carrier with its executable explicit-field structure. -/
instance instExplicitField : ExplicitField Element :=
  Prime.explicitFieldOfInverse 19 inverse (by decide) rfl (by decide)

/-- The zero and unit residues are distinct modulo 19. -/
instance instNontrivial : Nontrivial Element := Prime.nontrivialOfZeroNeOne 19 (by decide)

/-- The natural cast of 19 vanishes in the 19-element field. -/
theorem nineteen_eq_zero : (19 : Element) = 0 := Prime.modulus_cast_eq_zero 19

/-- Every nonzero residue modulo 19 multiplied by its displayed inverse gives one. -/
theorem mul_inverse (value : Element) (nonzero : value ≠ 0) :
    value * value⁻¹ = 1 :=
  ExplicitField.mul_inv_cancel value nonzero

end

end Purelib.Algebra.Field.Finite.Nineteen
