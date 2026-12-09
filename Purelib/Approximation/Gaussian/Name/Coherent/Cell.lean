module

import Purelib.Approximation.Gaussian.Enclosure.Ball.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.UnitDisk
public import Purelib.Approximation.Gaussian.Name.Coherent.Difference
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Process.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib

open Purelib.Approximation.Gaussian.Name.Coherent

open Purelib.Data.Rat

section
@[expose] public section

/-!
# Finite geometry for transporting and selecting logarithm branches

An anchored complex logarithm is local data.  This file supplies the missing
geometric constructors around that data.

* `SafeOverlapExtension` rechecks one chart's rational denominator and
  reduced-disk inequalities on a second coherent name and records an actual
  rational point admitted by both finite enclosures.  The original factor,
  correction process, and correction certificate can then be transported.
* `LocalExpInjectivity` is a displayed finite cell, membership certificates
  for two particular coherent names, and the local exponential-injectivity
  rule for that pair.  It is deliberately local and never chooses a global
  logarithm branch.
* `SelectedLogarithm.ofOverlap` combines those two pieces of finite data.  It
  constructs an anchored chart over the computed exponential and derives the
  zero-alignment certificate required for `log (exp x) = x`.

The local complex-log congruence proved first is quantitative: it compares
finite reduced-argument samples with the existing rational sensitivity bound
and finite truncation bounds.  No completed logarithm or limiting argument is
introduced.
-/

namespace Purelib.Approximation.Gaussian.Name.Coherent

/-! ## Finite local selection of the preimage of an exponential -/

/-- A displayed rational disk used only as a finite local cell. -/
structure Cell where
  /-- The Gaussian rational center of the displayed cell. -/ center : Data.Gaussian.Basic.Canonical
  /-- The rational squared radius of the displayed cell. -/ radiusSq : Fraction.Rational
  /-- The cell has strictly positive squared radius. -/ radiusSq_positive : 0 < radiusSq
  /-- The cell's squared radius is at most one. -/ radiusSq_le_one : radiusSq ≤ 1

constructive_injectivity Cell

namespace Cell.mk

end Cell.mk

namespace Cell

/-- View the original positive small cell as the existing rational enclosure ball.

The exact original center and squared radius are retained. The extra cell
radius guards remain on the source cell; the enclosure adds no new region. -/
def enclosure (cell : Cell) : Enclosure.Ball :=
  ⟨cell.center, cell.radiusSq, Fraction.Order.Arithmetic.le_of_lt_direct cell.radiusSq_positive⟩

/-- The enclosure view reads the same original center and squared radius literally. -/
theorem enclosure_data (cell : Cell) : cell.enclosure.center = cell.center ∧
    cell.enclosure.radiusSq = cell.radiusSq := ⟨rfl, rfl⟩

/-- The current finite enclosure of one coherent name lies in the displayed cell. -/
structure CellMember (cell :
  Cell) (value : CoherentNamed) : Prop where
  /-- Every candidate possible at the retained name state lies in the displayed cell. -/ possible_near : ∀ {candidate :
    Data.Gaussian.Basic.Canonical},
    value.name.process.Possible value.name.state candidate →
      Data.Gaussian.Norm.Basic.normSq (candidate - cell.center) ≤ cell.radiusSq

namespace CellMember

open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Order

/-- Bound the actual sum process in a retained cell from both original cells and the squared two-term payment.

The target center is the exact sum of the two supplied centers. Every
possible sum reading retains its original left and right witnesses, so the
bound covers the complete original process rather than selected samples.
-/
theorem add {leftCell rightCell : Cell} {left right : CoherentNamed}
    (leftMember : CellMember leftCell left) (rightMember : CellMember rightCell right)
    (cell : Cell) (center : cell.center = leftCell.center + rightCell.center)
    (payment : 2 * (leftCell.radiusSq + rightCell.radiusSq) ≤ cell.radiusSq) :
    CellMember cell (CoherentNamed.add left right) where
  possible_near possible := by
    rcases possible with ⟨leftValue, rightValue, leftPossible, rightPossible, valueEq⟩
    rw [valueEq, center]
    have difference : leftValue + rightValue - (leftCell.center + rightCell.center) =
        (leftValue - leftCell.center) + (rightValue - rightCell.center) := by
      apply Basic.ext <;> simp only [Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im] <;> ring1
    rw [difference]
    exact ((Norm.Bounds.normSq_add_le_two _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (leftMember.possible_near leftPossible)
          (rightMember.possible_near rightPossible)) (by decide))).trans payment

/-- Every actual difference of two names in one retained cell has quadrance at most four times its squared radius.

The original difference process supplies its two operand readings and their
negation identity. Both original membership certificates bound those same
readings through the retained center.
-/
theorem difference_normSq_le {cell : Cell} {left right : CoherentNamed}
    (leftMember : CellMember cell left) (rightMember : CellMember cell right)
    {candidate : Basic.Canonical}
    (possible : (Difference.difference left right).name.process.Possible
      (Difference.difference left right).name.state candidate) :
    Norm.Basic.normSq candidate ≤ 4 * cell.radiusSq := by
  rcases possible with ⟨rightCandidate, negativeLeft, rightPossible, negativePossible, valueEq⟩
  rcases negativePossible with ⟨leftCandidate, leftPossible, negativeEq⟩
  have candidateEq : candidate = rightCandidate - leftCandidate :=
    valueEq.trans ((congrArg (fun value => rightCandidate + value) negativeEq).trans
      (Basic.sub_eq_add_neg _ _).symm)
  rw [candidateEq]
  calc
    Norm.Basic.normSq (rightCandidate - leftCandidate) ≤
        2 * (Norm.Basic.normSq (rightCandidate - cell.center) +
          Norm.Basic.normSq (cell.center - leftCandidate)) :=
      Norm.Bounds.normSq_sub_le_via _ _ _
    _ ≤ 2 * (cell.radiusSq + cell.radiusSq) := by
      apply Arithmetic.mul_le_mul_of_nonneg_left_direct
      · apply Arithmetic.add_le_add_direct (rightMember.possible_near rightPossible)
        rw [Norm.Bounds.normSq_sub_symm]
        exact leftMember.possible_near leftPossible
      · decide
    _ = 4 * cell.radiusSq := by ring1

/-- Two names in a common cell of squared radius at most one quarter have unit-disk difference. -/
theorem difference_unitDisk {cell : Cell} {left right : CoherentNamed} (leftMember : CellMember cell left)
    (rightMember : CellMember cell right) (radius : cell.radiusSq ≤ 1 / 4) :
    Gaussian.Name.UnitDisk (Difference.difference left right).name where
  possible_unit possible := (leftMember.difference_normSq_le rightMember possible).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct radius (by decide : (0 : Fraction.Rational) ≤ 4)).trans_eq
      (by decide +kernel))

end CellMember

end Cell

end Purelib.Approximation.Gaussian.Name.Coherent

end
