module

public import Purelib.NumberTheory.Approximation.Hurwitz.CCL.Word
import Purelib.Geometry.Rational.Box.Neighborhood
import Purelib.Data.Rat.Rounding.Floor.Bounds
import Purelib.Data.Rat.Rounding.Nearest
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.GaussianInt.Nearest
import Purelib.Data.GaussianInt.Embedding
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Finite acquisition of stable Hurwitz words around their original reference fraction -/

public section
namespace Purelib.NumberTheory.Approximation.Hurwitz.CCL

open Purelib.Data
open Purelib.Geometry
open Purelib.Geometry.Rational.Box
open Purelib.Data.ComplexContinuedFraction.Hurwitz
open Purelib.Data.GaussianInt.Division.Nearest
open Purelib.Data.GaussianInt.Nearest (nearest)
open Purelib.Data.Rat

/-- The coordinate rounding square of a Gaussian integer before half-integer ties are assigned. -/
@[expose] def digitBox (d : GaussianInt) : Rational.Box :=
  Square.Centered.Affine.centeredSquare (GaussianInt.toGaussian d) (1 / 2) (by decide)

private theorem rounds_to_iff {x : Fraction.Rational} {n : Int} :
    Rounding.Nearest.nearestCoordinate x = n ↔
      Fraction.Cast.fromInt n - 1 / 2 ≤ x ∧ x < Fraction.Cast.fromInt n + 1 / 2 := by
  constructor
  · intro eq
    have hLow : Fraction.Cast.fromInt n ≤ x + 1 / 2 := by
      rw [← eq, ← Fraction.Cast.intCast_eq_fromInt]; exact Rounding.Floor.intCast_floor_le (x + 1 / 2)
    have hHigh : x + 1 / 2 < Fraction.Cast.fromInt (n + 1) := by
      rw [← eq, ← Fraction.Cast.intCast_eq_fromInt]; exact Rounding.Floor.lt_intCast_floor_add_one (x + 1 / 2)
    refine ⟨(Fraction.Order.Arithmetic.sub_le_sub_right_direct hLow (1 / 2)).trans_eq (by ring1), ?_⟩
    rw [← Fraction.Cast.add_fromInt] at hHigh
    have hStep := Fraction.Order.Arithmetic.add_lt_add_right_direct hHigh (-(1 / 2 : Fraction.Rational))
    exact (show x = (x + 1 / 2) + -(1 / 2) by ring1).trans_lt
      (hStep.trans_eq (by
        change Fraction.Cast.fromInt n + (1 : Fraction.Rational) + -(1 / 2) = Fraction.Cast.fromInt n + 1 / 2
        rw [add_assoc, show (1 : Fraction.Rational) + -(1 / 2) = 1 / 2 by decide]))
  · rintro ⟨low, high⟩
    apply Rounding.Floor.Bounds.floor_eq_of_bounds
    · exact (by ring1 : Fraction.Cast.fromInt n = (Fraction.Cast.fromInt n - 1 / 2) + 1 / 2).trans_le
        (Fraction.Order.Arithmetic.add_le_add_right_direct low _)
    · refine (Fraction.Order.Arithmetic.add_lt_add_right_direct high _).trans_eq ?_
      rw [← Fraction.Cast.add_fromInt]
      change (Fraction.Cast.fromInt n + 1 / 2) + 1 / 2 = Fraction.Cast.fromInt n + 1
      rw [add_assoc, show (1 / 2 + 1 / 2 : Fraction.Rational) = 1 by decide]

/-- Exact half-open rounding-square characterization of the nearest Gaussian integer. -/
theorem nearest_iff {z : Gaussian.Basic.Canonical} {d : GaussianInt} :
    nearest z = d ↔
      (Fraction.Cast.fromInt d.re - 1 / 2 ≤ z.re ∧ z.re < Fraction.Cast.fromInt d.re + 1 / 2) ∧
      (Fraction.Cast.fromInt d.im - 1 / 2 ≤ z.im ∧ z.im < Fraction.Cast.fromInt d.im + 1 / 2) := by
  constructor
  · intro h
    exact ⟨rounds_to_iff.mp (congrArg GaussianInt.re h), rounds_to_iff.mp (congrArg GaussianInt.im h)⟩
  · rintro ⟨hre, him⟩
    exact GaussianInt.ext (rounds_to_iff.mpr hre) (rounds_to_iff.mpr him)

/-- All strictly interior points of the digit square have its exact nearest Gaussian integer. -/
theorem nearest_of_strict {z : Gaussian.Basic.Canonical} {d : GaussianInt} (inside : (digitBox d).StrictContains z) :
    nearest z = d :=
  nearest_iff.mpr ⟨⟨inside.1.le, inside.2.1⟩, ⟨inside.2.2.1.le, inside.2.2.2⟩⟩

/-- A closed smaller box retains the original digit at every corner, with the reference strictly inside. -/
private def digitGuard (f : GaussianInt.Fraction) (inside : (digitBox (digit f)).StrictContains f.value) :
    { box : Rational.Box // box.StrictContains f.value ∧
      nearest box.anchor = nearest (Bounds.oppositeCorner box) } := by
  let selected := Neighborhood.innerBox _ _ inside 1 (by decide)
  have strict := Neighborhood.innerBox_strictInterior inside (by decide : (0 : Fraction.Rational) < 1)
  have interior {z : Gaussian.Basic.Canonical} (inBox : selected.Contains z) : (digitBox (digit f)).StrictContains z :=
    ⟨strict.left.trans_le inBox.1, inBox.2.1.trans_lt strict.right,
      strict.bottom.trans_le inBox.2.2.1, inBox.2.2.2.trans_lt strict.top⟩
  exact ⟨selected, Neighborhood.innerBox_strictContains_center inside (by decide : (0 : Fraction.Rational) < 1),
    (nearest_of_strict (interior selected.contains_anchor)).trans (nearest_of_strict (interior
      (show selected.Contains (Bounds.oppositeCorner selected) from
        ⟨selected.x_valid, le_rfl, selected.y_valid, le_rfl⟩))).symm⟩

/-- A stopped finite request retains the exact quotient where its two-sided rounding or continuation test failed.

The natural index counts the requested digits after the first. Each successor constructor records
the original successful transition to the quotient where the rest of the request stopped. -/
inductive WordStop : GaussianInt.Fraction → Nat → Type where
  /-- The reference lies on a rounding boundary at the next requested digit. -/
  | boundary {f : GaussianInt.Fraction} {more : Nat}
      (failed : ¬ (digitBox (digit f)).StrictContains f.value) : WordStop f more
  /-- The exact fraction terminates before the remaining requested digits. -/
  | terminal {f : GaussianInt.Fraction} {more : Nat} (stops : remainder f = 0) : WordStop f (more + 1)
  /-- The retained nonterminal quotient led to a later stopping reason. -/
  | next {f : GaussianInt.Fraction} {more : Nat} (continues : remainder f ≠ 0)
      (reason : WordStop (Step.next f continues) more) :
    WordStop f (more + 1)

constructive_injectivity WordStop

/-- A finite ordered word of the requested length with its uniform source neighbourhood. -/
structure PreparedWord (f : GaussianInt.Fraction) (count : Nat) where
  /-- The actual ordered Hurwitz digits. -/
  digits : List GaussianInt
  /-- The original encoder shares all these digits throughout the retained region. -/
  region : WordRegion f digits
  /-- The computed word contains exactly the requested number of digits. -/
  length_eq : digits.length = count

constructive_injectivity PreparedWord

/-- Compute a common first digit and the requested number of successors throughout a positive neighbourhood.

Success retains the ordered digits, their exact count and a region certified against the original encoder.
At a tie or early termination the result records the finite path to the failed test. -/
def prepareWord (more : Nat) (f : GaussianInt.Fraction) : PreparedWord f (more + 1) ⊕ WordStop f more := by
  let box := digitBox (digit f)
  letI : Decidable (box.StrictContains f.value) := by unfold Rational.Box.StrictContains; infer_instance
  if inside : box.StrictContains f.value then
    let guard := digitGuard f inside
    match more with
    | 0 => exact .inl ⟨[digit f], WordRegion.single f guard.val guard.property.1 guard.property.2, rfl⟩
    | more + 1 =>
      if stop : remainder f = 0 then exact .inr (.terminal stop)
      else
        match prepareWord more (Step.next f stop) with
        | .inr reason => exact .inr (.next stop reason)
        | .inl tail =>
          exact .inl ⟨digit f :: tail.digits, tail.region.prepend stop guard.val guard.property.1 guard.property.2,
            congrArg Nat.succ tail.length_eq⟩
  else exact .inr (.boundary inside)
termination_by structural more

end Purelib.NumberTheory.Approximation.Hurwitz.CCL
end
