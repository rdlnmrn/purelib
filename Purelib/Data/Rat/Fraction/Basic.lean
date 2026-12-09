module
public import Purelib.Data.Rat.Fraction

open Purelib.Data.Rat

@[expose] public section

namespace Purelib.Data.Rat.Fraction.Basic

/-- The canonical quotient-free rational carrier, retained as an exact reducible alias. -/
abbrev Rational := Purelib.Data.Rat.Fraction.Rational

/-! ## Canonical finite representatives -/

/-- The canonical rational carrier itself, with its retained reduced numerator and denominator. -/
abbrev ReducedFraction := Fraction.Rational

/-- View a canonical rational as its identical reduced working record. -/
def ofRational (source : Fraction.Rational) : ReducedFraction :=
  source

/-- Read the reduced record already retained by a canonical rational. -/
def representative (value : Fraction.Rational) : ReducedFraction
  := value

/-- Rebuild a rational from its already retained canonical representative. -/
def canonical (value : Fraction.Rational) : Fraction.Rational :=
  representative value

/-- Rebuilding the retained canonical representative leaves the rational unchanged. -/
theorem canonical_eq (value : Fraction.Rational) : canonical value
  = value := rfl

/-- Read a reduced working record as the identical canonical rational value. -/
def value (fraction : ReducedFraction) : Fraction.Rational :=
  fraction

/-- Reading the value of a rational's reduced record returns that rational. -/
theorem value_ofRational (source : Fraction.Rational) :
    value (ofRational source) = source := rfl

end Purelib.Data.Rat.Fraction.Basic

end
