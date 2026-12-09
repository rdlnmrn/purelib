module

import Purelib.Approximation.Gaussian.Exponential.Horner.Separation
import Purelib.Approximation.Gaussian.Exponential.Horner.Zero
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Approximation.Gaussian.Exponential.LocalInjectivity
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Congruence
import Purelib.Approximation.Gaussian.Logarithm.Chart.Selection

/-!
# Original local exponential separation

An actual imaginary boundary point stays separated from the unit output at
every finite Horner depth. A reflected zero request keeps the original
output comparison's two independently supplied starting indices.
-/

namespace TestPurelib.Approximation.Gaussian.Exponential.LocalSeparation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)

/-- The retained original imaginary input lies on the unit-disk boundary. -/
private def point : Canonical := ⟨0, 1⟩

/-- Every actual original finite exponential sample stays a positive distance from the unit output. -/
theorem original_nonzero_samples (depth : Nat) :
    (1 / 4 : Rational) ≤ normSq (Horner.Sample.sample point depth - 1) := by
  have inverse := Horner.sample_normSq_le_four_sub_one (point := point) (by decide) depth
  change (1 : Rational) / 4 ≤ _
  apply (Order.Field.div_le_iff_pos (show (0 : Rational) < 4 by decide)).mpr
  exact inverse.trans_eq (Field.mul_comm 4 _)

/-- The factor four is attained at the negative real boundary in the quadratic truncation. -/
example : normSq (-1 : Canonical) = 4 * normSq (Horner.Sample.sample (-1) 1 - 1) := by decide +kernel

/-- The same retained nonzero input's original exponential approximation cannot admit a unit comparison. -/
theorem original_not_unit (equivalent : Equivalent
    (Horner.Sequence.approximation point (by decide)) Constant.oneApproximation) : False := by
  exact (by decide : point ≠ 0) (Horner.zero_of_approximation_unit (by decide) equivalent)

/-- Retain the original zero-input exponential comparison before reflecting its request. -/
private def unit := Horner.Zero.exp_zero_equivalent_one

/-- Reflect the original exact-zero input and its actual original exponential sample channel. -/
private def reflected := Horner.reflect_unit (Constant.constantApproximation 0)
  Horner.Zero.expZeroApproximation (fun index => index)
  (fun _ => show normSq (0 : Canonical) ≤ 1 by decide) (fun _ => rfl) unit

/-- The actual reflected request preserves its original two different starting indices. -/
theorem original_request_indices :
    (reflected.compare 7 11 (1 / 16) (by decide)).leftIndex = 7 ∧
      (reflected.compare 7 11 (1 / 16) (by decide)).rightIndex = 11 := by
  have retained := Horner.reflect_unit_indices (Constant.constantApproximation 0) Horner.Zero.expZeroApproximation
    (fun index => index) (fun _ => show normSq (0 : Canonical) ≤ 1 by decide) (fun _ => rfl)
    unit 7 11 (1 / 16) (by decide)
  change ((reflected.compare 7 11 (1 / 16) (by decide)).leftIndex,
    (reflected.compare 7 11 (1 / 16) (by decide)).rightIndex) = (7, 11) at retained
  exact ⟨congrArg Prod.fst retained, congrArg Prod.snd retained⟩

/-- Retain the original coherent exact input of the actual total exponential program. -/
private def input := CoherentNamed.Coherence.exact point

/-- The original total automatic exponential of this same nonzero small input cannot admit a unit comparison. -/
theorem original_total_not_unit
    (equivalent : NamedEquivalent (Progressive.Range.Name.named input.name) (Named.exact 1)) : False := by
  have zero := LocalInjectivity.zero_of_unit input (by
    constructor
    intro candidate possible
    change candidate = point at possible
    rw [possible]
    decide) equivalent
  have same := zero.constant_samples_eq point 0
    (Name.Exact.exactNamedSample point) (Name.Exact.exactNamedSample 0)
  exact (by decide : point ≠ 0) same

/-- Retain an original rational local cell centered at exact zero. -/
private def cell : Cell := ⟨0, 1, by decide, by decide⟩

/-- The original zero process is admitted by that same retained local cell. -/
private theorem zero_member : Cell.CellMember cell
    (CoherentNamed.Coherence.exact 0) := by
  constructor
  intro candidate possible
  change candidate = 0 at possible
  rw [possible]
  decide

/-- The original local certificate computes its identification rule from the proved finite separation theorem. -/
private def injectivity := LocalInjectivity.LocalExpInjectivity.ofCellZero
  (CoherentNamed.Coherence.exact 0) cell rfl zero_member

/-- The constructed original certificate supplies the actual operational zero identification. -/
def original_constructed_identification := injectivity.identify
  (NamedEquivalent.refl _)

/-- Retain a nonzero-centered original cell outside the zero-reflection input disk. -/
private def nonzeroCell : Cell := ⟨⟨2, 1⟩, 1 / 4, by decide, by decide⟩

/-- Retain the original exact center as one member of that cell. -/
private def nonzeroInput := CoherentNamed.Coherence.exact nonzeroCell.center

/-- The original exact center process lies in the retained nonzero-centered cell. -/
private theorem nonzero_member : Cell.CellMember nonzeroCell nonzeroInput := by
  constructor
  intro candidate possible
  change candidate = nonzeroCell.center at possible
  rw [possible]
  decide

/-- Retain the original addition process with its two original operand states. -/
private def addedInput := CoherentNamed.add nonzeroInput (CoherentNamed.Coherence.exact 0)

/-- The original addition-process candidates lie in the same retained cell. -/
private theorem added_member : Cell.CellMember nonzeroCell addedInput := by
  constructor
  rintro candidate ⟨left, right, leftPossible, rightPossible, valueEq⟩
  change left = nonzeroCell.center at leftPossible
  change right = 0 at rightPossible
  rw [valueEq, leftPossible, rightPossible]
  decide

/-- The actual two distinct process constructions supply a derived local identification rule. -/
def original_pair_identification : NamedEquivalent nonzeroInput.name addedInput.name :=
  (LocalInjectivity.LocalExpInjectivity.ofCell nonzeroInput addedInput nonzeroCell (by decide)
    nonzero_member added_member).identify
      (Progressive.Range.Congruence.automaticExp_respects nonzeroInput addedInput
        (Purelib.Approximation.Gaussian.Arithmetic.Add.coherentAdd_zero_right nonzeroInput).symm)

/-- Retain an unequal original exact point in the same nonzero-centered cell. -/
private def displacedPoint : Canonical := ⟨5 / 2, 1⟩

/-- The unequal original exact process still satisfies the same finite cell membership. -/
private theorem displaced_member : Cell.CellMember nonzeroCell
    (CoherentNamed.Coherence.exact displacedPoint) := by
  constructor
  intro candidate possible
  change candidate = displacedPoint at possible
  rw [possible]
  decide

/-- Distinct retained inputs in this arbitrary-centered small cell cannot have equivalent actual exponentials. -/
theorem original_pair_not_equal (exponentials : NamedEquivalent
    (Progressive.Range.Name.named nonzeroInput.name)
    (Progressive.Range.Name.named (CoherentNamed.Coherence.exact displacedPoint).name)) : False := by
  have identified := (LocalInjectivity.LocalExpInjectivity.ofCell nonzeroInput
    (CoherentNamed.Coherence.exact displacedPoint) nonzeroCell (by decide)
    nonzero_member displaced_member).identify exponentials
  have equal := identified.constant_samples_eq nonzeroCell.center displacedPoint
    (Name.Exact.exactNamedSample nonzeroCell.center) (Name.Exact.exactNamedSample displacedPoint)
  exact (by decide : nonzeroCell.center ≠ displacedPoint) equal

open Purelib.Approximation.Gaussian.Logarithm.Chart

/-- An actual supplied source branch is selected by its retained cell memberships, with no assumed injectivity field. -/
def original_source_selection (input : CoherentNamed)
    (branch : Anchored.AnchoredChart (Progressive.Range.Coherent.exp input.name))
    (cell : Cell) (radius : cell.radiusSq ≤ 1 / 4)
    (outputMember : Cell.CellMember cell branch.output) (inputMember : Cell.CellMember cell input) :=
  Selection.SelectedLogarithm.ofCell input branch cell radius outputMember inputMember

/-- The same original source branch is retained by the constructed selection. -/
theorem original_source_retained (input : CoherentNamed)
    (branch : Anchored.AnchoredChart (Progressive.Range.Coherent.exp input.name))
    (cell : Cell) (radius : cell.radiusSq ≤ 1 / 4)
    (outputMember : Cell.CellMember cell branch.output) (inputMember : Cell.CellMember cell input) :
    (original_source_selection input branch cell radius outputMember inputMember).branch = branch :=
  Selection.SelectedLogarithm.ofCell_branch input branch cell radius outputMember inputMember

end TestPurelib.Approximation.Gaussian.Exponential.LocalSeparation
