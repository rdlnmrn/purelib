module

public import Purelib.Algebra.Field.Finite.Prime

/-!
# An executable three-element field

The `Fin 3` carrier retains modular addition, multiplication and negation via
`Purelib.Algebra.Field.Finite.Prime` with its total reciprocal table.
-/

namespace Purelib.Algebra.Field.Finite.Three

open Purelib.Algebra
open Purelib.Algebra.Field

public section

/-- The executable residue carrier with 3 elements.

The abbreviation retains the core finite type `Fin 3` and its bounded natural representatives. -/
abbrev Element := Fin 3

/-- The modulus three is nonzero. -/
instance instNeZeroThree : NeZero 3 := ⟨fun equal => Nat.noConfusion equal⟩

/-- The zero residue in the 3-element carrier. -/
instance instZero : Zero Element := ⟨⟨0, by decide⟩⟩

/-- The unit residue in the 3-element carrier. -/
instance instOne : One Element := ⟨⟨1, by decide⟩⟩

/-- Compute the total reciprocal by retaining each residue.

Both nonzero residues in the three-entry table are their own multiplicative inverses, and zero is retained. -/
@[expose] def inverse (value : Element) : Element := value

/-- Use the displayed finite reciprocal table as total inversion. -/
instance instInv : Inv Element := ⟨inverse⟩

/-- Divide residues by multiplying by the displayed total reciprocal. -/
instance instDiv : Div Element := ⟨fun left right => left * right⁻¹⟩

/-- Equip the 3-element carrier with its checked commutative-ring laws. -/
instance instCommRing : CommRing Element := Modular.Fin.finCommRing 3

/-- Equip the 3-element carrier with its executable explicit-field structure. -/
instance instExplicitField : ExplicitField Element :=
  Prime.explicitFieldOfInverse 3 inverse (by decide) rfl (by decide)

/-- The zero and unit residues are distinct modulo 3. -/
instance instNontrivial : Nontrivial Element := Prime.nontrivialOfZeroNeOne 3 (by decide)

/-- The natural cast of 3 vanishes in the 3-element field. -/
theorem three_eq_zero : (3 : Element) = 0 := Prime.modulus_cast_eq_zero 3

/-- A sum of two squares vanishes in the three-element field exactly when both inputs vanish.

Finite checking rules out cancellation between two nonzero squares. -/
theorem sum_squares_eq_zero_iff (first second : Element) :
    first ^ 2 + second ^ 2 = 0 ↔ first = 0 ∧ second = 0 := by
  decide +revert

/-- Every nonzero residue in the three-element field has square one. -/
theorem square_eq_one_of_nonzero (value : Element) (nonzero : value ≠ 0) :
    value ^ 2 = 1 := by
  decide +revert

end

end Purelib.Algebra.Field.Finite.Three
