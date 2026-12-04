module

public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
public import Purelib.Geometry.Projective.Chordal.Affine
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Quantitative separation certificates for distinct orbit coordinates

Each positive separation certificate retains its directed strict real-order
witness and the paid sampling floors derived from its gap. Absolute coordinate
gaps, squared-error semantic allowances and bounded-chart projective chordal
accuracies remain distinct, with proved conversions between them.
-/

public section
namespace Purelib.Dynamics.Interval

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Projective.Chordal
open Purelib.Geometry.Projective.Line (Proj)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

set_option genInjectivity false in
/-- An owned positive rational separation between two real orbit coordinates.

The directed strict order retains the actual comparison states and positive
absolute coordinate gap. Paid sampling floors expose at least half that gap
at the original named sampling programs, while keeping the squared-error
allowance separate from the linear gap and projective chordal accuracy.
-/
structure OrbitSeparation (first second : CoherentNamed) where
  /-- The actual directed strict real-coordinate comparison between the two channels. -/
  order : Strict first second ⊕ Strict second first
  /-- The paid sampling requests and original sample floors exposing this exact strict gap. -/
  paid : match order with
    | .inl forward => Strict.PaidReadings forward
    | .inr reverse => Strict.PaidReadings reverse
  /-- The paid sampling certificate is constructed directly from the retained strict order. -/
  paid_eq : match order, paid with
    | .inl forward, readings => readings = Strict.paidReadings forward
    | .inr reverse, readings => readings = Strict.paidReadings reverse

constructive_injectivity OrbitSeparation

namespace OrbitSeparation

/-- Construct an owned orbit separation from a forward strict order. -/
def ofForward {first second : CoherentNamed} (strict : Strict first second) :
    OrbitSeparation first second :=
  ⟨.inl strict, Strict.paidReadings strict, rfl⟩

/-- Construct an owned orbit separation from a reverse strict order. -/
def ofReverse {first second : CoherentNamed} (strict : Strict second first) :
    OrbitSeparation first second :=
  ⟨.inr strict, Strict.paidReadings strict, rfl⟩

/-- The positive absolute real-coordinate gap of the retained separation. -/
@[expose] def gap {first second : CoherentNamed} (separation : OrbitSeparation first second) : Rational :=
  match separation.order with
  | .inl forward => forward.gap
  | .inr reverse => reverse.gap

/-- The displayed absolute coordinate gap is strictly positive. -/
theorem gap_positive {first second : CoherentNamed} (separation : OrbitSeparation first second) :
    0 < separation.gap := by
  cases h : separation.order with
  | inl forward =>
    change 0 < (match separation.order with | .inl s => s.gap | .inr s => s.gap)
    rw [h]
    exact forward.positive
  | inr reverse =>
    change 0 < (match separation.order with | .inl s => s.gap | .inr s => s.gap)
    rw [h]
    exact reverse.positive

/-- The squared-error semantic allowance corresponding to one quarter of the absolute gap. -/
@[expose] def squaredAllowance {first second : CoherentNamed} (separation : OrbitSeparation first second) :
    Rational :=
  Strict.samplingBudget separation.gap

/-- The derived squared-error semantic allowance is strictly positive. -/
theorem squaredAllowance_positive {first second : CoherentNamed} (separation : OrbitSeparation first second) :
    0 < separation.squaredAllowance :=
  Strict.samplingBudget_positive separation.gap_positive

/-- The projective squared-chordal tolerance sufficient to bound affine real error by `gap / 4` on `normSq ≤ bound`. -/
@[expose] def projectiveAccuracy {first second : CoherentNamed} (separation : OrbitSeparation first second)
    (normBound : Rational) : Rational :=
  (separation.gap / 4) ^ 2 / (1 + normBound) ^ 2

/-- For any nonnegative squared-norm bound, the derived projective chordal tolerance is positive. -/
theorem projectiveAccuracy_positive {first second : CoherentNamed} (separation : OrbitSeparation first second)
    {normBound : Rational} (nonnegative : 0 ≤ normBound) :
    0 < separation.projectiveAccuracy normBound := by
  have quarterPos : 0 < separation.gap / 4 := Bounds.Quarter.quarter_pos separation.gap_positive
  have numPos : 0 < (separation.gap / 4) ^ 2 := Arithmetic.pow_pos_direct quarterPos 2
  have denomBasePos : (0 : Rational) < 1 + normBound := add_pos_of_pos_of_nonneg (by decide) nonnegative
  have denomPos : 0 < (1 + normBound) ^ 2 := Arithmetic.pow_pos_direct denomBasePos 2
  exact Field.div_pos_direct numPos denomPos

/-- The separated channels cannot be operationally equivalent. -/
theorem distinct {first second : CoherentNamed} (separation : OrbitSeparation first second) :
    ¬ Nonempty (NamedEquivalent first.name second.name) := by
  intro equivalent
  cases equivalent with
  | intro same =>
    cases h : separation.order with
    | inl forward => exact ((forward.replaceFirst same).2.val).false_of_self
    | inr reverse => exact ((reverse.replaceSecond same).2.val).false_of_self

/-- A bounded-chart projective chordal tolerance converts to a linear real-coordinate bound of `gap / 4`. -/
theorem affine_re_close_of_projective {first second : CoherentNamed} (separation : OrbitSeparation first second)
    {normBound : Rational} (nonnegative : 0 ≤ normBound)
    {observed candidate : Canonical}
    (observedNorm : Basic.normSq observed ≤ normBound)
    (candidateNorm : Basic.normSq candidate ≤ normBound)
    (chordalBound : Basic.chordalSq (Proj.affine observed) (Proj.affine candidate) ≤
      separation.projectiveAccuracy normBound) :
    -(separation.gap / 4) ≤ observed.re - candidate.re ∧
      observed.re - candidate.re ≤ separation.gap / 4 := by
  have denomBasePos : (0 : Rational) < 1 + normBound := add_pos_of_pos_of_nonneg (by decide) nonnegative
  have denomPos : 0 < (1 + normBound) ^ 2 := Arithmetic.pow_pos_direct denomBasePos 2
  have accuracyNonneg : 0 ≤ separation.projectiveAccuracy normBound :=
    (separation.projectiveAccuracy_positive nonnegative).le
  have normBoundSub := Affine.normSq_sub_le_of_chordalSq_le nonnegative accuracyNonneg
    observedNorm candidateNorm chordalBound
  have cancel : (1 + normBound) ^ 2 * separation.projectiveAccuracy normBound = (separation.gap / 4) ^ 2 := by
    unfold projectiveAccuracy
    calc
      (1 + normBound) ^ 2 * ((separation.gap / 4) ^ 2 / (1 + normBound) ^ 2) =
          ((separation.gap / 4) ^ 2 / (1 + normBound) ^ 2) * (1 + normBound) ^ 2 := by ring1
      _ = (separation.gap / 4) ^ 2 := Fraction.Field.div_mul_cancel_of_ne _ _ denomPos.ne'
  have reSq : (observed.re - candidate.re) ^ 2 ≤ (separation.gap / 4) ^ 2 :=
    (Coordinates.re_sub_sq_le_basic_normSq observed candidate).trans (normBoundSub.trans_eq cancel)
  exact Bounds.Square.signed_bounds_of_sq_le_sq (Bounds.Quarter.quarter_pos separation.gap_positive).le reSq

/-- Two affine readings within the derived projective accuracy of retained strict-order candidates
expose at least half the gap. -/
theorem projective_readings_separated {first second : CoherentNamed} (strict : Strict first second)
    {normBound : Rational} (nonnegative : 0 ≤ normBound)
    {firstCandidate secondCandidate firstObserved secondObserved : Canonical}
    (firstPossible : first.name.process.Possible strict.firstState firstCandidate)
    (secondPossible : second.name.process.Possible strict.secondState secondCandidate)
    (firstCandNorm : Basic.normSq firstCandidate ≤ normBound)
    (secondCandNorm : Basic.normSq secondCandidate ≤ normBound)
    (firstObsNorm : Basic.normSq firstObserved ≤ normBound)
    (secondObsNorm : Basic.normSq secondObserved ≤ normBound)
    (firstChordal : Basic.chordalSq (Proj.affine firstObserved) (Proj.affine firstCandidate) ≤
      (ofForward strict).projectiveAccuracy normBound)
    (secondChordal : Basic.chordalSq (Proj.affine secondObserved) (Proj.affine secondCandidate) ≤
      (ofForward strict).projectiveAccuracy normBound) :
    strict.gap / 2 ≤ secondObserved.re - firstObserved.re := by
  have firstClose :=
    (ofForward strict).affine_re_close_of_projective nonnegative firstObsNorm firstCandNorm firstChordal
  have secondClose :=
    (ofForward strict).affine_re_close_of_projective nonnegative secondObsNorm secondCandNorm secondChordal
  have originalGap := strict.lower firstPossible secondPossible
  have combined := Arithmetic.add_le_add_direct
    (Arithmetic.sub_le_sub_direct originalGap firstClose.2) secondClose.1
  have halves : strict.gap / 2 + strict.gap / 2 = strict.gap := by
    calc
      _ = (strict.gap / 2) * 2 := by ring1
      _ = strict.gap := Bounds.Quarter.half_mul_two strict.gap
  calc
    strict.gap / 2 = (strict.gap / 2 + strict.gap / 2) - strict.gap / 2 := by ring1
    _ = strict.gap - strict.gap / 2 := by rw [halves]
    _ = strict.gap - (strict.gap / 4 + strict.gap / 4) := by rw [Bounds.Quarter.two_quarters]
    _ = (strict.gap - strict.gap / 4) + -(strict.gap / 4) := by ring1
    _ ≤ _ := combined
    _ = secondObserved.re - firstObserved.re := by ring1

end OrbitSeparation

end Purelib.Dynamics.Interval
end
