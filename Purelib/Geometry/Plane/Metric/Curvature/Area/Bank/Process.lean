module

public import Purelib.Approximation.Gaussian.Process.Bound
import Purelib.Approximation.Gaussian.Process.Coherence.Basic
import Purelib.Approximation.Gaussian.Equivalence

import Purelib.Geometry.Plane.Metric.Curvature.Area.Bank
public import Purelib.Geometry.Plane.Metric.Curvature.Area.Integral
public import Purelib.Integration.Cell.Process
public import Purelib.Approximation.Rational.Request.Common
public import Purelib.Data.Function.Iterate
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Append
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius

/-!
# Saved physical curvature-area refinement states

The original finite bank is retained with its physical domain, common bracket
stage and genuine stage payment. A successor constructs actual original child
caches, derives their coefficient comparisons and preserves that same domain.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Bank

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Rational
open Purelib.Approximation.Rational.Request
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Integration
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)

variable {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials}
    {factor : Rational} {nonnegative : 0 ≤ factor}

/-- True physical-domain, common-stage and mesh-relative bracket-payment conditions for one original sample. -/
@[expose] def Conditions (root : Box) (allowance : Rational) (stage : Nat) (sample : Sample expressions) : Prop :=
  sample.box.Refines root ∧ sample.stage = stage ∧ allowance / ((sample.stage + 1 : Nat) : Rational) ≤ sample.span

/-- An exact retained bank with its actual common bracket stage and whole-cell domain/payment evidence. -/
@[expose] def On (root : Box) (allowance : Rational) : Type :=
  (stage : Nat) × {bank : Bank expressions factor nonnegative //
    ∀ sample ∈ bank.samples, Conditions root allowance stage sample}

namespace On

/-- Read the actual shared finite bracket stage. -/
@[expose] def stage {root : Box} {allowance : Rational} (saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance) : Nat := saved.1

/-- Read the same original finite bank and all its physical/numeric/whole-observation caches. -/
@[expose] def bank {root : Box} {allowance : Rational} (saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance) : Bank expressions factor nonnegative := saved.2.val

/-- Every retained original sample has its genuine physical domain, common stage and actual stage payment. -/
theorem conditions {root : Box} {allowance : Rational} (saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance) (sample : Sample expressions)
    (member : sample ∈ saved.bank.samples) : Conditions root allowance saved.stage sample :=
  saved.2.property sample member

/-- Read the actual common rational bracket allowance at the same retained physical stage.

The allowance remains the original On index and the stage is the stored
original scalar. No physical sample or numerical bracket is reconstructed.
-/
@[expose] def stageAllowance {root : Box} {allowance : Rational}
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance) :
    Rational := allowance / ((saved.stage + 1 : Nat) : Rational)

/-- A genuine positive allowance gives a positive common floor at every original finite physical stage. -/
theorem stageAllowance_positive {root : Box} {allowance : Rational}
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (positive : 0 < allowance) : 0 < saved.stageAllowance :=
  Fraction.Order.Field.div_pos_direct positive
    (Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos saved.stage))

/-- The same retained bank conditions bound every original sample span below by the common stage allowance. -/
theorem stageAllowance_le_span {root : Box} {allowance : Rational}
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (sample : Sample expressions) (member : sample ∈ saved.bank.samples) : saved.stageAllowance ≤ sample.span := by
  have actual := (saved.conditions sample member).2.2
  rewrite [(saved.conditions sample member).2.1] at actual
  exact actual

/-- Adopt the exact supplied original bank and stage with their true physical and numerical certificates. -/
@[expose] def ofBank (root : Box) (allowance : Rational) (stage : Nat) (bank : Bank expressions factor nonnegative)
    (conditions : ∀ sample ∈ bank.samples, Conditions root allowance stage sample) :
    On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance :=
  ⟨stage, ⟨bank, conditions⟩⟩

/-- Compute a finite bracket stage paying the same nonnegative allowance against a positive physical span. -/
def bracketStage (allowance span : Rational) : Nat :=
  Rounding.Floor.ceilNat (allowance / span)

/-- The computed finite stage pays its original reciprocal bracket allowance.

The rational ceiling is applied to the actual allowance-to-span ratio.
The positive successor denominator provides the genuine finite payment;
no existing stage or output accuracy is presumed.
-/
theorem bracketStage_paid (allowance span : Rational) (nonnegative : 0 ≤ allowance) (positive : 0 < span) :
    allowance / ((bracketStage allowance span + 1 : Nat) : Rational) ≤ span := by
  have ceiling := Rounding.Floor.le_natCast_ceilNat_of_nonneg
    (Fraction.Order.Field.div_nonneg_direct nonnegative positive.le)
  have count : (Rounding.Floor.ceilNat (allowance / span) : Rational) ≤
      ((bracketStage allowance span + 1 : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.le_succ _)
  have crossed := (Fraction.Order.Field.div_le_iff_pos positive).mp (ceiling.trans count)
  apply (Fraction.Order.Field.div_le_iff_pos
    (Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos (bracketStage allowance span)))).mpr
  exact crossed.trans_eq (by ring1)

/-- Construct a compatible original physical bank from the supplied numeric sample.

An already paid sample is retained unchanged. Otherwise only its missing
bracket and signed reading are constructed at the actual ceiling stage.
The point, complete Values chain, coordinate weight and span remain the
original caches. The new factor determines its own actual whole enclosure.
-/
def ofSample (root : Box) (allowance : Rational) (allowanceNonnegative : 0 ≤ allowance)
    (sample : Sample expressions) (positive : 0 < sample.span) (within : sample.box.Refines root) :
    On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance := by
  if paid : allowance / ((sample.stage + 1 : Nat) : Rational) ≤ sample.span then
    exact ofBank root allowance sample.stage (Bank.ofSamples factor nonnegative [sample]) (by
      intro actual member
      rewrite [(Bank.ofSamples_original factor nonnegative [sample]).1] at member
      cases Purelib.Data.List.Membership.mem_singleton.mp member
      exact ⟨within, rfl, paid⟩)
  else
    let stage := bracketStage allowance sample.span
    let bracket := SquareRootBracket.KernelApproximation.sqrtBracket (target sample.values) stage
    let actual := sample.withBracket stage bracket
    exact ofBank root allowance stage (Bank.ofSamples factor nonnegative [actual]) (by
      intro saved member
      rewrite [(Bank.ofSamples_original factor nonnegative [actual]).1] at member
      cases Purelib.Data.List.Membership.mem_singleton.mp member
      exact ⟨within, rfl, bracketStage_paid allowance sample.span allowanceNonnegative positive⟩)

/-- The compatible-bank constructor keeps an already paid original sample literally. -/
theorem ofSample_paid (root : Box) (allowance : Rational) (allowanceNonnegative : 0 ≤ allowance)
    (sample : Sample expressions) (positive : 0 < sample.span) (within : sample.box.Refines root)
    (paid : allowance / ((sample.stage + 1 : Nat) : Rational) ≤ sample.span) :
    (ofSample (factor := factor) (nonnegative := nonnegative)
      root allowance allowanceNonnegative sample positive within).bank.samples = [sample] := by
  dsimp only [ofSample]
  rewrite [dite_eq_left paid]
  exact (Bank.ofSamples_original factor nonnegative [sample]).1

/-- The genuinely missing bracket uses the computed stage and retains the same original numeric chain. -/
theorem ofSample_unpaid (root : Box) (allowance : Rational) (allowanceNonnegative : 0 ≤ allowance)
    (sample : Sample expressions) (positive : 0 < sample.span) (within : sample.box.Refines root)
    (unpaid : ¬ allowance / ((sample.stage + 1 : Nat) : Rational) ≤ sample.span) :
    let stage := bracketStage allowance sample.span
    let bracket := SquareRootBracket.KernelApproximation.sqrtBracket (target sample.values) stage
    (ofSample (factor := factor) (nonnegative := nonnegative)
      root allowance allowanceNonnegative sample positive within).bank.samples =
        [sample.withBracket stage bracket] := by
  dsimp only [ofSample]
  rewrite [dite_eq_right unpaid]
  exact (Bank.ofSamples_original factor nonnegative
    [sample.withBracket (bracketStage allowance sample.span)
      (SquareRootBracket.KernelApproximation.sqrtBracket (target sample.values)
        (bracketStage allowance sample.span))]).1

/-- The compatible constructor retains exactly the same original singleton physical box in either bracket branch. -/
theorem ofSample_boxes (root : Box) (allowance : Rational) (allowanceNonnegative : 0 ≤ allowance)
    (sample : Sample expressions) (positive : 0 < sample.span) (within : sample.box.Refines root) :
    (ofSample (factor := factor) (nonnegative := nonnegative)
      root allowance allowanceNonnegative sample positive within).bank.samples.map Sample.box = [sample.box] := by
  if paid : allowance / ((sample.stage + 1 : Nat) : Rational) ≤ sample.span then
    rewrite [ofSample_paid root allowance allowanceNonnegative sample positive within paid]
    rfl
  else
    rewrite [ofSample_unpaid root allowance allowanceNonnegative sample positive within paid]
    rfl

/-- The compatible constructor preserves the original physical span in either actual bracket-payment branch. -/
theorem ofSample_span (root : Box) (allowance : Rational) (allowanceNonnegative : 0 ≤ allowance)
    (sample : Sample expressions) (positive : 0 < sample.span) (within : sample.box.Refines root) :
    ∀ actual ∈ (ofSample (factor := factor) (nonnegative := nonnegative)
      root allowance allowanceNonnegative sample positive within).bank.samples, actual.span = sample.span := by
  intro actual member
  if paid : allowance / ((sample.stage + 1 : Nat) : Rational) ≤ sample.span then
    rewrite [ofSample_paid root allowance allowanceNonnegative sample positive within paid] at member
    cases Purelib.Data.List.Membership.mem_singleton.mp member
    rfl
  else
    rewrite [ofSample_unpaid root allowance allowanceNonnegative sample positive within paid] at member
    cases Purelib.Data.List.Membership.mem_singleton.mp member
    rfl

/-- The compatible bank's actual whole width uses the same original weight, span and radius factor.

The paid branch keeps the original sample, while the unpaid branch changes
only its missing bracket and signed center. Both original cell widths thus
have this same exact physical expression, independently of the root stage.
-/
theorem ofSample_width (root : Box) (allowance : Rational) (allowanceNonnegative : 0 ≤ allowance)
    (sample : Sample expressions) (positive : 0 < sample.span) (within : sample.box.Refines root) :
    (ofSample (factor := factor) (nonnegative := nonnegative)
      root allowance allowanceNonnegative sample positive within).bank.bound.width =
        sample.weight * (2 * (factor * sample.span)) := by
  rewrite [Bank.bound_original, integralBound_width, Bank.cells_original]
  if paid : allowance / ((sample.stage + 1 : Nat) : Rational) ≤ sample.span then
    rewrite [ofSample_paid root allowance allowanceNonnegative sample positive within paid,
      Bank.cellsOf_oscillation_cons]
    change sample.weight * (2 * (factor * sample.span)) + 0 = _
    ring1
  else
    rewrite [ofSample_unpaid root allowance allowanceNonnegative sample positive within paid,
      Bank.cellsOf_oscillation_cons]
    change sample.weight * (2 * (factor * sample.span)) + 0 = _
    ring1

/-- Local quantitative metric certificates for the original physical quarter children.

The inputs concern actual determinants, Gaussian curvatures and independently
retained bracket stages through `Sample.Variation`. No desired cell refinement,
reading discrepancy, integral or global source relation is accepted.
-/
@[expose] def LocalBounds (root : Box) (allowance factor : Rational) : Prop :=
  ∀ parent child : Sample expressions, ∀ xHigh yHigh : Bool,
    parent.box.Refines root → child.box = PreparedBoxPartitions.child parent.box xHigh yHigh →
    allowance / ((parent.stage + 1 : Nat) : Rational) ≤ parent.span →
    allowance / ((child.stage + 1 : Nat) : Rational) ≤ child.span → parent.Variation child factor

/-- Doubling the original bracket denominator halves its actual finite residual allowance. -/
private theorem next_stage_payment (allowance : Rational) (stage : Nat) :
    allowance / ((2 * stage + 1 + 1 : Nat) : Rational) =
      (allowance / ((stage + 1 : Nat) : Rational)) / 2 := by
  rewrite [show 2 * stage + 1 + 1 = 2 * (stage + 1) by omega0, Fraction.Cast.natCast_mul_direct]
  change allowance / (2 * ((stage + 1 : Nat) : Rational)) = _
  simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  ring1

/-- Construct the next genuine physical bank from the supplied state and local coefficient certificates.

The next bracket stage is computed once for the whole bank. Each actual old
sample supplies its original point and numeric chain to the first child; the
other three child chains are computed once. Both new whole observations are
built once, and every local integration split follows from the true metric
bounds and physical area conservation.
-/
def next (root : Box) (allowance : Rational)
    (admitted : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (bounds : LocalBounds (expressions := expressions) root allowance factor)
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance) :
    On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance := by
  let newStage := 2 * saved.stage + 1
  let childAdmission : ∀ parent ∈ saved.bank.samples, ∀ xHigh yHigh : Bool, metric.Admitted
      ⟨(PreparedBoxPartitions.child parent.box xHigh yHigh).xLower,
        (PreparedBoxPartitions.child parent.box xHigh yHigh).yLower⟩ := by
    intro parent member xHigh yHigh
    let box := PreparedBoxPartitions.child parent.box xHigh yHigh
    have inside : box.Contains ⟨box.xLower, box.yLower⟩ := ⟨le_rfl, box.x_valid, le_rfl, box.y_valid⟩
    exact admitted _ (((PreparedBoxPartitions.child_refines parent.box xHigh yHigh).trans
      (saved.conditions parent member).1).contains inside)
  let children := Children.ofSamples newStage saved.bank.samples childAdmission
  have certificate := Children.ofSamples_certified factor newStage saved.bank.samples childAdmission
    (Conditions root allowance newStage) (by
      intro parent member current stages xHigh yHigh
      let child := current.get xHigh yHigh
      have parentFacts := saved.conditions parent member
      have childBox : child.box = PreparedBoxPartitions.child parent.box xHigh yHigh :=
        current.box_original xHigh yHigh
      have childWithin : child.box.Refines root := by
        rewrite [childBox]
        exact (PreparedBoxPartitions.child_refines parent.box xHigh yHigh).trans parentFacts.1
      have childPaid : allowance / ((child.stage + 1 : Nat) : Rational) ≤ child.span := by
        rewrite [stages xHigh yHigh, show newStage = 2 * saved.stage + 1 from rfl, next_stage_payment]
        have parentPaid := parentFacts.2.2
        rewrite [parentFacts.2.1] at parentPaid
        have divided := Fraction.Order.Field.divide_mono parentPaid (show (0 : Rational) < 2 by decide)
        exact divided.trans_eq (current.span_eq xHigh yHigh).symm
      exact ⟨bounds parent child xHigh yHigh parentFacts.1 childBox parentFacts.2.2 childPaid,
        childWithin, stages xHigh yHigh, childPaid⟩)
  let refined := refine saved.bank children certificate.1
  exact ofBank root allowance newStage refined.val.2 (by
    rewrite [(refine_original saved.bank children certificate.1).2]
    exact children.all_samples (Conditions root allowance newStage) certificate.2)

/-- The actual successor bank genuinely refines the same original saved frontier. -/
theorem next_refines (root : Box) (allowance : Rational)
    (admitted : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (bounds : LocalBounds (expressions := expressions) root allowance factor)
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance) :
    IntegrationFrontierRefines (next root allowance admitted bounds saved).bank.cells saved.bank.cells := by
  dsimp only [next, ofBank, bank]
  exact refine_refines _ _ _

/-- The original physical successor retains twice the old bracket stage plus one. -/
theorem next_stage (root : Box) (allowance : Rational)
    (admitted : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (bounds : LocalBounds (expressions := expressions) root allowance factor)
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance) :
    (next root allowance admitted bounds saved).stage = 2 * saved.stage + 1 := by
  have retained : (next root allowance admitted bounds saved).stage = 2 * saved.stage + 1 := rfl
  exact retained.trans (Eq.refl _)

/-- The actual successor's saved whole bound has exactly half the original saved width. -/
theorem next_width (root : Box) (allowance : Rational)
    (admitted : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (bounds : LocalBounds (expressions := expressions) root allowance factor)
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance) :
    (next root allowance admitted bounds saved).bank.bound.width = saved.bank.bound.width / 2 := by
  dsimp only [next, ofBank, bank]
  exact refine_width _ _ _

/-- The actual successor's retained sample boxes follow the same original per-parent quarter traversal. -/
theorem next_boxes (root : Box) (allowance : Rational)
    (admitted : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (bounds : LocalBounds (expressions := expressions) root allowance factor)
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance) :
    (next root allowance admitted bounds saved).bank.samples.map Sample.box =
      (saved.bank.samples.map Sample.box).flatMap (PreparedBoxPartitions.cells 1) := by
  dsimp only [next, ofBank, bank]
  rewrite (config := {transparency := .default}) [(Bank.refine_original _ _ _).2]
  exact Children.boxes _

/-- The actual successor's original physical child boxes preserve the whole polynomial moment exactly. -/
theorem next_moment_partition (root : Box) (allowance : Rational)
    (admitted : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (bounds : LocalBounds (expressions := expressions) root allowance factor)
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (polynomial : Sparse Rational 2) :
    coordinateSum (saved.bank.samples.map (fun sample => Sparse.rectangleIntegral sample.box polynomial)) =
      coordinateSum ((next root allowance admitted bounds saved).bank.samples.map
        (fun sample => Sparse.rectangleIntegral sample.box polynomial)) := by
  dsimp only [next, ofBank, bank]
  exact Bank.refine_moment_partition _ _ _ polynomial

/-- Every actual successor occurrence has half the common span of its same original parent bank. -/
theorem next_span_uniform (root : Box) (allowance : Rational)
    (admitted : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (bounds : LocalBounds (expressions := expressions) root allowance factor)
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (span : Rational) (uniform : ∀ sample ∈ saved.bank.samples, sample.span = span) :
    ∀ sample ∈ (next root allowance admitted bounds saved).bank.samples, sample.span = span / 2 := by
  dsimp only [next, ofBank, bank]
  rewrite (config := {transparency := .default}) [(Bank.refine_original _ _ _).2]
  exact Children.all_samples _ _ (Children.span_uniform span _ uniform)

/-- The same actual four-child successor has four times the retained ordered sample occurrences. -/
theorem next_length (root : Box) (allowance : Rational)
    (admitted : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (bounds : LocalBounds (expressions := expressions) root allowance factor)
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance) :
    (next root allowance admitted bounds saved).bank.samples.length = 4 * saved.bank.samples.length := by
  dsimp only [next, ofBank, bank]
  rewrite (config := {transparency := .default}) [(Bank.refine_original _ _ _).2]
  exact Children.samples_length _

section Requests

variable {root : Box} {allowance : Rational}
    (admitted : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (bounds : LocalBounds (expressions := expressions) root allowance factor)

/-- Apply the original physical-bank successor a supplied finite number of times from the retained current state. -/
@[expose] def refine (count : Nat) (saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance) :
    On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance :=
  Function.iterateMap (next root allowance admitted bounds) count saved

/-- Two finite successor runs compose through the exact already retained intermediate state. -/
theorem refine_add (first second : Nat) (saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance) :
    refine admitted bounds (first + second) saved =
      refine admitted bounds second (refine admitted bounds first saved) := by
  induction first generalizing saved with
  | zero =>
      rewrite [Nat.zero_add]
      rfl
  | succ first hypothesis =>
      rewrite [Nat.succ_add]
      exact hypothesis (next root allowance admitted bounds saved)

/-- The same retained bracket denominator pays the original half-power allowance after each physical refinement.

This reads the actual stage saved by the original successor, independently
of any program-stage selection. The original root allowance and supplied
bank remain unchanged, including for zero steps.
-/
theorem refine_stage_allowance (count : Nat) (saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance) :
    allowance / (((refine admitted bounds count saved).stage + 1 : Nat) : Rational) =
      (allowance / ((saved.stage + 1 : Nat) : Rational)) * (2 : Rational)⁻¹ ^ count := by
  induction count generalizing saved with
  | zero =>
      change allowance / ((saved.stage + 1 : Nat) : Rational) = _ * 1
      exact (Fraction.Field.mul_one_direct _).symm
  | succ count hypothesis =>
      change allowance / (((refine admitted bounds count
        (next root allowance admitted bounds saved)).stage + 1 : Nat) : Rational) = _
      rewrite [hypothesis]
      change (allowance / ((2 * saved.stage + 1 + 1 : Nat) : Rational)) * _ = _
      rewrite [next_stage_payment, pow_succ]
      have scalar (value power : Rational) : (value / 2) * power = value * (power * (2 : Rational)⁻¹) := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      exact scalar _ _

/-- Every finite saved-bank successor run genuinely refines its actual input frontier. -/
theorem refine_refines (count : Nat) (saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance) :
    IntegrationFrontierRefines (refine admitted bounds count saved).bank.cells saved.bank.cells := by
  induction count generalizing saved with
  | zero => exact .refl _
  | succ count hypothesis =>
      exact (hypothesis (next root allowance admitted bounds saved)).trans
        (next_refines root allowance admitted bounds saved)

/-- Every finite original saved-bank run retains the exact ordered dyadic boxes of its actual starting samples.

The equation follows the actual successor child payloads and the original
finite cover composition law. It preserves the source list, repetitions
and occurrence order, without constructing a new mesh or replaying caches.
-/
theorem refine_boxes (count : Nat) (saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance) :
    (refine admitted bounds count saved).bank.samples.map Sample.box =
      (saved.bank.samples.map Sample.box).flatMap (PreparedBoxPartitions.cells count) := by
  induction count generalizing saved with
  | zero =>
      have same (values : List Box) : values = values.flatMap (PreparedBoxPartitions.cells 0) := by
        induction values with
        | nil => rfl
        | cons head rest hypothesis => exact congrArg (List.cons head) hypothesis
      exact same _
  | succ count hypothesis =>
      change (refine admitted bounds count (next root allowance admitted bounds saved)).bank.samples.map Sample.box = _
      rewrite [hypothesis, next_boxes, Flatten.flatMap_assoc_direct]
      apply Flatten.flatMap_congr_direct
      intro box _member
      have original := (PreparedBoxPartitions.cells_add 1 count box).symm
      rewrite [Nat.one_add] at original
      exact original

/-- Every actual finite saved-bank refinement preserves the original whole polynomial moment. -/
theorem refine_moment_partition (count : Nat) (saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance) (polynomial : Sparse Rational 2) :
    coordinateSum (saved.bank.samples.map (fun sample => Sparse.rectangleIntegral sample.box polynomial)) =
      coordinateSum ((refine admitted bounds count saved).bank.samples.map
        (fun sample => Sparse.rectangleIntegral sample.box polynomial)) := by
  induction count generalizing saved with
  | zero => rfl
  | succ count hypothesis =>
      exact (next_moment_partition root allowance admitted bounds saved polynomial).trans
        (hypothesis (next root allowance admitted bounds saved))

/-- An actual finite refinement of a one-box physical bank retains the same whole polynomial moment.

The supplied moment heads and whole fold belong to the actual terminal
bank. Its original refinement equation and the initial ordered box list
derive the global moment without rebuilding either observations or cells.
-/
theorem moment_whole_of_refine (count : Nat) (first last : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance)
    (original : last = refine admitted bounds count first)
    (boxes : first.bank.samples.map Sample.box = [root])
    (polynomial : Sparse Rational 2) (moments : Bank.Moments last.bank polynomial) :
    moments.whole = Sparse.rectangleIntegral root polynomial := by
  have partition := refine_moment_partition admitted bounds count first polynomial
  have terminal := congrArg (fun state : On (expressions := expressions)
      (factor := factor) (nonnegative := nonnegative) root allowance =>
    coordinateSum (state.bank.samples.map
      (fun sample => Sparse.rectangleIntegral sample.box polynomial))) original.symm
  have rootList : first.bank.samples.map (fun sample => Sparse.rectangleIntegral sample.box polynomial) =
      [Sparse.rectangleIntegral root polynomial] :=
    (Map.map_map (fun box : Box => Sparse.rectangleIntegral box polynomial)
      Sample.box first.bank.samples).symm.trans
      (congrArg (List.map (fun box : Box => Sparse.rectangleIntegral box polynomial)) boxes)
  have initial := congrArg coordinateSum rootList
  have singleton : coordinateSum [Sparse.rectangleIntegral root polynomial] =
      Sparse.rectangleIntegral root polynomial := by
    change Sparse.rectangleIntegral root polynomial + 0 = _
    ring1
  have reading := moments.original.2.trans (congrArg coordinateSum moments.readings_original)
  exact reading.trans ((partition.trans terminal).symm.trans (initial.trans singleton))

/-- Every retained physical sample has the exact common half-power span of the original supplied bank. -/
theorem refine_span_uniform (count : Nat) (saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance)
    (span : Rational) (uniform : ∀ sample ∈ saved.bank.samples, sample.span = span) :
    ∀ sample ∈ (refine admitted bounds count saved).bank.samples,
      sample.span = span * (2 : Rational)⁻¹ ^ count := by
  induction count generalizing saved span with
  | zero =>
      intro sample member
      rewrite [pow_zero]
      exact (uniform sample member).trans (by ring1)
  | succ count hypothesis =>
      intro sample member
      have actual := hypothesis (next root allowance admitted bounds saved) (span / 2)
        (next_span_uniform root allowance admitted bounds saved span uniform) sample member
      rewrite [pow_succ]
      exact actual.trans (by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1)

/-- A finite original successor run retains exactly its actual four-power ordered physical sample inventory. -/
theorem refine_length (count : Nat) (saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance) :
    (refine admitted bounds count saved).bank.samples.length = 4 ^ count * saved.bank.samples.length := by
  induction count generalizing saved with
  | zero =>
      rewrite [pow_zero]
      change saved.bank.samples.length = 1 * saved.bank.samples.length
      exact (Nat.one_mul _).symm
  | succ count hypothesis =>
      change (refine admitted bounds count (next root allowance admitted bounds saved)).bank.samples.length = _
      rewrite [hypothesis, next_length, pow_succ]
      exact (Nat.mul_assoc _ _ _).symm

/-- The exact finite mesh width is the original saved width times the corresponding half power. -/
theorem refine_width (count : Nat) (saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance) :
    (refine admitted bounds count saved).bank.bound.width = saved.bank.bound.width * (2 : Rational)⁻¹ ^ count := by
  induction count generalizing saved with
  | zero =>
      rewrite [pow_zero]
      change saved.bank.bound.width = saved.bank.bound.width * 1
      ring1
  | succ count hypothesis =>
      change (refine admitted bounds count (next root allowance admitted bounds saved)).bank.bound.width = _
      rewrite [hypothesis, next_width, pow_succ]
      have scalar (width power : Rational) : (width / 2) * power = width * (power * (2 : Rational)⁻¹) := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      exact scalar _ _

/-- Two genuine physical quarterings per stage give the original executable quarter-radius rate. -/
theorem refine_quarter_width (count : Nat) (saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance) :
    (refine admitted bounds (2 * count) saved).bank.bound.width =
      quarterRadius saved.bank.bound.width count := by
  rewrite [refine_width, quarterRadius_eq_mul_pow, pow_mul,
    show ((2 : Rational)⁻¹) ^ 2 = (1 / 4 : Rational) by decide]
  rfl

/-- Squaring the same physical half-width schedule gives the original geometric quarter-radius rate. -/
theorem refine_width_sq (count : Nat) (saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance) :
    (refine admitted bounds count saved).bank.bound.width ^ 2 =
      quarterRadius (saved.bank.bound.width ^ 2) count := by
  have square (first last : Rational) : (first * last) ^ 2 = first ^ 2 * last ^ 2 := by ring1
  rewrite [refine_width, square, quarterRadius_eq_mul_pow]
  have power : ((2 : Rational)⁻¹ ^ count) ^ 2 = ((2 : Rational)⁻¹ ^ 2) ^ count := by
    rewrite [← pow_mul, ← pow_mul, Nat.mul_comm count 2]
    rfl
  rewrite [power, show ((2 : Rational)⁻¹) ^ 2 = (1 / 4 : Rational) by decide]
  rfl

/-- Actual paid polynomial moments on ordered physical stages obey the original geometric squared-distance rate.

Both original banks retain genuine finite refinement provenance from the
same initial bank. Each polynomial and its supplied original moment heads
and whole fold has its own whole-cell residual payment. The ancestor's true
width, rather than an assumed integral or sample coherence, derives the rate.
-/
theorem moment_later_close (initial first last : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance)
    (earlier later : Nat) (ordered : earlier ≤ later)
    (first_original : first = refine admitted bounds earlier initial)
    (last_original : last = refine admitted bounds later initial)
    (firstPolynomial lastPolynomial : Sparse Rational 2)
    (firstMoments : Bank.Moments first.bank firstPolynomial)
    (lastMoments : Bank.Moments last.bank lastPolynomial)
    (firstPaid : Bank.MomentResiduals first.bank firstPolynomial)
    (lastPaid : Bank.MomentResiduals last.bank lastPolynomial) :
    (lastMoments.whole - firstMoments.whole) ^ 2 ≤
      quarterRadius (initial.bank.bound.width ^ 2) earlier := by
  have descendant : last = refine admitted bounds (later - earlier) first := by
    rewrite [last_original, first_original, ← refine_add, Nat.add_sub_of_le ordered]
    rfl
  have lastRefines : IntegrationFrontierRefines last.bank.cells first.bank.cells := by
    rewrite [descendant]
    exact refine_refines admitted bounds (later - earlier) first
  have readings := Bank.moment_difference_le first.bank first.bank last.bank (.refl _) lastRefines
    firstPolynomial lastPolynomial firstMoments.readings lastMoments.readings
    firstMoments.original.1 lastMoments.original.1 firstMoments.whole lastMoments.whole
    firstMoments.original.2 lastMoments.original.2 firstPaid lastPaid
  have lower : -first.bank.bound.width ≤ lastMoments.whole - firstMoments.whole :=
    (Arithmetic.neg_le_neg_direct readings.1).trans_eq (by ring1)
  have square := Bounds.Square.sq_le_sq_of_bounds lower readings.2
  have rate := congrArg (fun saved : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance => saved.bank.bound.width ^ 2) first_original
  exact square.trans_eq (rate.trans (refine_width_sq admitted bounds earlier initial))

/-- An actual retained current state with finite constructor provenance from the same original initial bank.

The existential count is proof data. Runtime readers project the supplied
current state directly; they never replay the initial bank or rebuild its
metric or observations to materialize a current state.
-/
@[expose] def Reachable (initial : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance) : Type :=
  {saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance //
    ∃ count : Nat, saved = refine admitted bounds count initial}

namespace Reachable

/-- Every retained reachable one-box bank has the same exact original polynomial moment.

The finite refinement witness is proof data. The supplied original moment
heads and whole fold are read directly; neither the initial bank nor any
intermediate sample or observation cache is reconstructed.
-/
theorem moment_whole (initial : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance)
    (boxes : initial.bank.samples.map Sample.box = [root])
    (saved : Reachable admitted bounds initial) (polynomial : Sparse Rational 2)
    (moments : Bank.Moments saved.val.bank polynomial) :
    moments.whole = Sparse.rectangleIntegral root polynomial := by
  obtain ⟨count, original⟩ := saved.property
  exact moment_whole_of_refine admitted bounds count initial saved.val original boxes polynomial moments

/-- Genuine root and regional refinement provenance preserves one common polynomial moment in the same cut order.

The regions are the actual original dyadic box word. Each independent
physical process retains its own metric factor, allowance, initial sample
and later state. Exact moment additivity follows from that geometric word
and the original finite refinement laws, without equating process stages,
physical readings, model counts or productive outputs.
-/
theorem moment_partition {count depth : Nat}
    (initial : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (boxes : initial.bank.samples.map Sample.box = [root])
    (saved : Reachable admitted bounds initial)
    (regions : Fin count → Box)
    (regionsOriginal : List.ofFn regions = PreparedBoxPartitions.cells depth root)
    (factors allowances : Fin count → Rational) (factorsNonnegative : ∀ index, 0 ≤ factors index)
    (admissions : ∀ index, ∀ point : Point Rational,
      (regions index).Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (certificates : ∀ index, LocalBounds (expressions := expressions)
      (regions index) (allowances index) (factors index))
    (initials : ∀ index, On (expressions := expressions) (factor := factors index)
      (nonnegative := factorsNonnegative index) (regions index) (allowances index))
    (initialBoxes : ∀ index, (initials index).bank.samples.map Sample.box = [regions index])
    (states : ∀ index, Reachable (admissions index) (certificates index) (initials index))
    (polynomial : Sparse Rational 2) (whole : Bank.Moments saved.val.bank polynomial)
    (parts : ∀ index, Bank.Moments (states index).val.bank polynomial) :
    whole.whole = Purelib.Algebra.FiniteSum.Fin.sumFin (fun index => (parts index).whole) := by
  let value := fun box : Box => Sparse.rectangleIntegral box polynomial
  have initialMap : initial.bank.samples.map (fun sample => value sample.box) = [value root] :=
    (Map.map_map value Sample.box initial.bank.samples).symm.trans
      (congrArg (List.map value) boxes)
  have first : coordinateSum (initial.bank.samples.map (fun sample => value sample.box)) = value root :=
    (congrArg coordinateSum initialMap).trans (by
      change value root + 0 = value root
      ring1)
  have terminalBoxes := refine_boxes admitted bounds depth initial
  have terminalWord : (refine admitted bounds depth initial).bank.samples.map Sample.box =
      PreparedBoxPartitions.cells depth root := by
    exact terminalBoxes.trans (by
      rewrite [boxes]
      change PreparedBoxPartitions.cells depth root ++ [] = _
      exact Purelib.Data.List.Append.append_nil _)
  have terminalMap : (refine admitted bounds depth initial).bank.samples.map (fun sample => value sample.box) =
      (PreparedBoxPartitions.cells depth root).map value :=
    (Map.map_map value Sample.box (refine admitted bounds depth initial).bank.samples).symm.trans
      (congrArg (List.map value) terminalWord)
  have partition : value root = coordinateSum ((PreparedBoxPartitions.cells depth root).map value) :=
    first.symm.trans ((refine_moment_partition admitted bounds depth initial polynomial).trans
      (congrArg coordinateSum terminalMap))
  have reading := moment_whole admitted bounds initial boxes saved polynomial whole
  have leaves := Purelib.Algebra.FiniteSum.Rational.Squares.coordinateSum_map_ofFn regions value
  have pieces := Purelib.Algebra.FiniteSum.Fin.sumFin_congr (fun index =>
    (moment_whole (admissions index) (certificates index) (initials index)
      (initialBoxes index) (states index) polynomial (parts index)).symm)
  exact reading.trans (partition.trans
    ((congrArg (fun word : List Box => coordinateSum (word.map value)) regionsOriginal.symm).trans
      (leaves.trans pieces)))

/-- Every actual reachable sample retains its original span-to-whole-width ratio.

The same original refinement halves both quantities. The retained finite
constructor witness is used only to prove the scalar identity; it is never
selected as runtime data, and no current state, sample or bound is replayed.
The initial sample word may be any genuinely uniform physical frontier.
-/
theorem span_width (initial : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance)
    (saved : Reachable admitted bounds initial) (span : Rational)
    (uniform : ∀ sample ∈ initial.bank.samples, sample.span = span)
    (sample : Sample expressions) (member : sample ∈ saved.val.bank.samples) :
    sample.span * initial.bank.bound.width = span * saved.val.bank.bound.width := by
  obtain ⟨count, original⟩ := saved.property
  have actualMember : sample ∈ (refine admitted bounds count initial).bank.samples := by
    rewrite [← original]
    exact member
  have actualSpan := refine_span_uniform admitted bounds count initial span uniform sample actualMember
  have actualWidth := (congrArg (fun state : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance => state.bank.bound.width) original).trans
      (refine_width admitted bounds count initial)
  have scalar (first width contraction : Rational) :
      (first * contraction) * width = first * (width * contraction) := by ring1
  exact (congrArg (fun value : Rational => value * initial.bank.bound.width) actualSpan).trans
    ((scalar span initial.bank.bound.width _).trans
      (congrArg (fun value : Rational => span * value) actualWidth.symm))

/-- An actual saved width payment bounds every retained physical sample span at its genuine original scale.

The original initial width and uniform span are positive. The current
state's own whole bound supplies the payment, independently of any stored
proof witness for its finite refinement count or any program-stage index.
-/
theorem span_lt_of_width (initial : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance)
    (saved : Reachable admitted bounds initial) (span : Rational)
    (uniform : ∀ sample ∈ initial.bank.samples, sample.span = span)
    (spanPositive : 0 < span) (widthPositive : 0 < initial.bank.bound.width)
    (target : Rational) (paid : saved.val.bank.bound.width < target)
    (sample : Sample expressions) (member : sample ∈ saved.val.bank.samples) :
    sample.span < span * target / initial.bank.bound.width :=
  (Field.lt_div_iff_pos widthPositive).mpr
    ((span_width admitted bounds initial saved span uniform sample member).trans_lt
      (Arithmetic.mul_lt_mul_of_pos_left_direct spanPositive paid))

/-- Two actual reachable physical frontiers have comparable retained whole bounds.

Both states come from the same original deterministic finite refinement.
Their erased count witnesses are used only in this proof of interval
refinement; no witness is selected as data and neither state is replayed.
-/
theorem bound_comparable (initial : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance)
    (first last : Reachable admitted bounds initial) :
    Interval.Refines first.val.bank.bound last.val.bank.bound ∨
      Interval.Refines last.val.bank.bound first.val.bank.bound := by
  obtain ⟨firstCount, firstOriginal⟩ := first.property
  obtain ⟨lastCount, lastOriginal⟩ := last.property
  rcases Nat.le_total firstCount lastCount with ordered | ordered
  · have descendant : last.val = refine admitted bounds (lastCount - firstCount) first.val := by
      rewrite [lastOriginal, firstOriginal, ← refine_add, Nat.add_sub_of_le ordered]
      rfl
    have actual : IntegrationFrontierRefines last.val.bank.cells first.val.bank.cells := by
      rewrite [descendant]
      exact refine_refines admitted bounds _ _
    exact Or.inr (Bank.bound_refines actual)
  · have descendant : first.val = refine admitted bounds (firstCount - lastCount) last.val := by
      rewrite [firstOriginal, lastOriginal, ← refine_add, Nat.add_sub_of_le ordered]
      rfl
    have actual : IntegrationFrontierRefines first.val.bank.cells last.val.bank.cells := by
      rewrite [descendant]
      exact refine_refines admitted bounds _ _
    exact Or.inl (Bank.bound_refines actual)

/-- Actual readings in two reachable physical intervals have their squared discrepancy paid by the saved widths.

Finite constructor provenance derives comparability. The wider original
bound contains both readings; its true diameter bounds their difference,
without a common output, desired comparison or completed value premise.
-/
theorem difference_sq_le_widths (initial : On (expressions := expressions)
    (factor := factor) (nonnegative := nonnegative) root allowance)
    (first last : Reachable admitted bounds initial) (a b : Rational)
    (firstInside : first.val.bank.bound.Contains a) (lastInside : last.val.bank.bound.Contains b) :
    (a - b) ^ 2 ≤ first.val.bank.bound.width ^ 2 + last.val.bank.bound.width ^ 2 := by
  rcases bound_comparable admitted bounds initial first last with firstRefines | lastRefines
  · have pair := Interval.pairwise_difference_le (firstRefines.contains firstInside) lastInside
    have lower : -last.val.bank.bound.width ≤ a - b :=
      (Arithmetic.neg_le_neg_direct pair.2).trans_eq (by ring1)
    have distance := Bounds.Square.sq_le_sq_of_bounds lower pair.1
    exact distance.trans
      ((show last.val.bank.bound.width ^ 2 = 0 + last.val.bank.bound.width ^ 2 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct first.val.bank.bound.width) (Basic.le_refl _)))
  · have pair := Interval.pairwise_difference_le firstInside (lastRefines.contains lastInside)
    have lower : -first.val.bank.bound.width ≤ a - b :=
      (Arithmetic.neg_le_neg_direct pair.2).trans_eq (by ring1)
    have distance := Bounds.Square.sq_le_sq_of_bounds lower pair.1
    exact distance.trans
      ((show first.val.bank.bound.width ^ 2 = first.val.bank.bound.width ^ 2 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct last.val.bank.bound.width)))

section PartitionComparison

open Purelib.Algebra

/-- Independent signed physical readings on an actual box partition obey their retained moment-width bound.

All moments use the same supplied polynomial and genuine reachable root
and child banks. The true cut word derives exact moment additivity. Each
signed reading belongs to its own independent reachable sampler interval;
finite Cauchy and the actual saved widths then pay the complete difference.
No comparison, output equality or common process/model stage is supplied.
-/
theorem moment_partition_difference_sq_le {count depth : Nat}
    (initial : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (boxes : initial.bank.samples.map Sample.box = [root])
    (saved : Reachable admitted bounds initial)
    (regions : Fin count → Box)
    (regionsOriginal : List.ofFn regions = PreparedBoxPartitions.cells depth root)
    (factors allowances : Fin count → Rational) (factorsNonnegative : ∀ index, 0 ≤ factors index)
    (admissions : ∀ index, ∀ point : Point Rational,
      (regions index).Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (certificates : ∀ index, LocalBounds (expressions := expressions)
      (regions index) (allowances index) (factors index))
    (initials : ∀ index, On (expressions := expressions) (factor := factors index)
      (nonnegative := factorsNonnegative index) (regions index) (allowances index))
    (initialBoxes : ∀ index, (initials index).bank.samples.map Sample.box = [regions index])
    (states : ∀ index, Reachable (admissions index) (certificates index) (initials index))
    (polynomial : Sparse Rational 2) (whole : Bank.Moments saved.val.bank polynomial)
    (parts : ∀ index, Bank.Moments (states index).val.bank polynomial)
    (wholeResiduals : MomentResiduals saved.val.bank polynomial)
    (partResiduals : ∀ index, MomentResiduals (states index).val.bank polynomial)
    (rootSample : Reachable admitted bounds initial)
    (partSamples : ∀ index, Reachable (admissions index) (certificates index) (initials index))
    (rootValue : Rational) (partValues : Fin count → Rational)
    (rootInside : rootSample.val.bank.bound.neg.Contains rootValue)
    (partsInside : ∀ index, (partSamples index).val.bank.bound.neg.Contains (partValues index)) :
    (FiniteSum.Fin.sumFin partValues - rootValue) ^ 2 ≤ ((count + 1 : Nat) : Rational) *
      (saved.val.bank.bound.width ^ 2 + rootSample.val.bank.bound.width ^ 2 +
        FiniteSum.Fin.sumFin (fun index =>
          (states index).val.bank.bound.width ^ 2 + (partSamples index).val.bank.bound.width ^ 2)) := by
  let differences := fun index : Fin count => partValues index - (parts index).whole
  let budgets := fun index : Fin count =>
    (states index).val.bank.bound.width ^ 2 + (partSamples index).val.bank.bound.width ^ 2
  let rootBudget := saved.val.bank.bound.width ^ 2 + rootSample.val.bank.bound.width ^ 2
  have rootPaid : (whole.whole - rootValue) ^ 2 ≤ rootBudget := by
    have firstInside := Interval.neg_contains_iff.mp (whole.bounds wholeResiduals)
    have lastInside := Interval.neg_contains_iff.mp rootInside
    have paid := difference_sq_le_widths admitted bounds initial saved rootSample
      (-whole.whole) (-rootValue) firstInside lastInside
    exact (show (whole.whole - rootValue) ^ 2 = (-whole.whole - -rootValue) ^ 2 by ring1).trans_le paid
  have partsPaid (index : Fin count) : differences index ^ 2 ≤ budgets index := by
    have firstInside := Interval.neg_contains_iff.mp ((parts index).bounds (partResiduals index))
    have lastInside := Interval.neg_contains_iff.mp (partsInside index)
    have paid := difference_sq_le_widths (admissions index) (certificates index) (initials index)
      (states index) (partSamples index) (-(parts index).whole) (-(partValues index)) firstInside lastInside
    exact (show differences index ^ 2 = (-(parts index).whole - -(partValues index)) ^ 2 by
      dsimp only [differences]
      ring1).trans_le paid
  have energyBound : ∀ {size : Nat} (values limits : Fin size → Rational),
      (∀ index, values index ^ 2 ≤ limits index) →
      FiniteSum.Rational.Squares.coordinateSquareSum (List.ofFn values) ≤ FiniteSum.Fin.sumFin limits := by
    intro size
    induction size with
    | zero =>
        intro values limits paid
        rewrite [List.ofFn_zero]
        exact Basic.le_refl (0 : Rational)
    | succ size previous =>
        intro values limits paid
        rewrite [OfFn.Basic.ofFn_succ, FiniteSum.Fin.sumFin_succ]
        change values 0 ^ 2 + FiniteSum.Rational.Squares.coordinateSquareSum
          (List.ofFn fun index : Fin size => values index.succ) ≤
            limits 0 + FiniteSum.Fin.sumFin (fun index : Fin size => limits index.succ)
        exact Arithmetic.add_le_add_direct (paid 0)
          (previous (fun index => values index.succ) (fun index => limits index.succ)
            (fun index => paid index.succ))
  let errors := (whole.whole - rootValue) :: List.ofFn differences
  have energy : FiniteSum.Rational.Squares.coordinateSquareSum errors ≤
      rootBudget + FiniteSum.Fin.sumFin budgets :=
    Arithmetic.add_le_add_direct rootPaid (energyBound differences budgets partsPaid)
  have tail : coordinateSum (List.ofFn differences) = FiniteSum.Fin.sumFin differences := by
    have mapped : (List.ofFn (fun index : Fin count => index)).map differences = List.ofFn differences :=
      OfFn.Basic.map_ofFn
    exact (congrArg coordinateSum mapped.symm).trans
      (FiniteSum.Rational.Squares.coordinateSum_map_ofFn (fun index : Fin count => index) differences)
  have partition := moment_partition admitted bounds initial boxes saved regions regionsOriginal
    factors allowances factorsNonnegative admissions certificates initials initialBoxes states polynomial whole parts
  have original : coordinateSum errors = FiniteSum.Fin.sumFin partValues - rootValue := by
    change whole.whole - rootValue + coordinateSum (List.ofFn differences) = _
    rewrite [tail]
    change whole.whole - rootValue +
      FiniteSum.Fin.sumFin (fun index => partValues index - (parts index).whole) = _
    rewrite [FiniteSum.Fin.sumFin_sub, ← partition]
    ring1
  have length : errors.length = count + 1 := by
    change (List.ofFn differences).length + 1 = count + 1
    rewrite [OfFn.Basic.length_ofFn]
    rfl
  have cauchy := FiniteSum.Rational.Squares.coordinateSum_sq_le errors
  rewrite [length] at cauchy
  have positive : (0 : Rational) ≤ ((count + 1 : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  exact (congrArg (fun value : Rational => value ^ 2) original.symm).trans_le
    (cauchy.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct energy positive))

open Purelib.Approximation (BoundProcess)
open Purelib.Approximation.Gaussian (Process)
open Purelib.Approximation.Gaussian.Sequence (ApproximationData)
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Data.Gaussian

/-- Requested independent physical processes compare through their same retained partition moments and saved fold.

The original request equations derive each chosen width payment. Actual
Gaussian sampler requests derive all-later signed interval membership and
width bounds. The finite partition moment law pays their whole difference;
only the displayed scalar allocation depends on the number of regions.
The supplied fold equations are its exact real-axis sample readbacks, and
no physical-process relation, common output or model-stage equality is an input.
-/
def moment_partition_comparison {count depth : Nat}
    (initial : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (boxes : initial.bank.samples.map Sample.box = [root])
    (saved : Reachable admitted bounds initial)
    (regions : Fin count → Box)
    (regionsOriginal : List.ofFn regions = PreparedBoxPartitions.cells depth root)
    (factors allowances : Fin count → Rational) (factorsNonnegative : ∀ index, 0 ≤ factors index)
    (admissions : ∀ index, ∀ point : Point Rational,
      (regions index).Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (certificates : ∀ index, LocalBounds (expressions := expressions)
      (regions index) (allowances index) (factors index))
    (initials : ∀ index, On (expressions := expressions) (factor := factors index)
      (nonnegative := factorsNonnegative index) (regions index) (allowances index))
    (initialBoxes : ∀ index, (initials index).bank.samples.map Sample.box = [regions index])
    (states : ∀ index, Reachable (admissions index) (certificates index) (initials index))
    (polynomial : Sparse Rational 2) (whole : Bank.Moments saved.val.bank polynomial)
    (parts : ∀ index, Bank.Moments (states index).val.bank polynomial)
    (wholeResiduals : MomentResiduals saved.val.bank polynomial)
    (partResiduals : ∀ index, MomentResiduals (states index).val.bank polynomial)
    (rootProcess : BoundProcess)
    (rootStates : rootProcess.State → Reachable admitted bounds initial)
    (rootOriginal : ∀ state, rootProcess.bound state = (rootStates state).val.bank.bound.neg)
    (partProcesses : Fin count → BoundProcess)
    (partStates : ∀ index, (partProcesses index).State →
      Reachable (admissions index) (certificates index) (initials index))
    (partsOriginal : ∀ index state,
      (partProcesses index).bound state = (partStates index state).val.bank.bound.neg)
    (target budget : Rational) (budgetPositive : 0 < budget)
    (payment : ((count + 1 : Nat) : Rational) *
      (((count + 1 : Nat) : Rational) * (budget + budget)) < target)
    (rootChoice : {state : rootProcess.State //
      state = rootProcess.toGaussian.refine rootProcess.initial budget budgetPositive})
    (partChoices : ∀ index, {state : (partProcesses index).State //
      state = (partProcesses index).toGaussian.refine (partProcesses index).initial budget budgetPositive})
    (rootChosen : saved = rootStates rootChoice.val)
    (partsChosen : ∀ index, states index = partStates index (partChoices index).val)
    (fold : ApproximationData)
    (foldReal : ∀ stage, (fold.sample stage).re = FiniteSum.Fin.sumFin (fun index =>
      ((Sampling.approximation ⟨(partProcesses index).toGaussian, (partProcesses index).initial⟩).sample stage).re))
    (foldImaginary : ∀ stage, (fold.sample stage).im = 0)
    (partStart rootStart : Nat) : Comparison fold
      (Sampling.approximation ⟨rootProcess.toGaussian, rootProcess.initial⟩) partStart rootStart target := by
  let partIndex := Search.firstQuarterBelow 1 partStart budget
  let rootIndex := Search.firstQuarterBelow 1 rootStart budget
  have countNonnegative : (0 : Rational) ≤ ((count + 1 : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have sumBound : ∀ {size : Nat} (values : Fin size → Rational) (limit : Rational),
      (∀ index, values index ≤ limit) → FiniteSum.Fin.sumFin values ≤ (size : Rational) * limit := by
    intro size
    induction size with
    | zero =>
        intro values limit paid
        change (0 : Rational) ≤ (0 : Rational) * limit
        exact (show (0 : Rational) = 0 * limit by ring1).le
    | succ size previous =>
        intro values limit paid
        rewrite [FiniteSum.Fin.sumFin_succ, Fraction.Cast.natCast_add_direct]
        exact (Arithmetic.add_le_add_direct (paid 0)
          (previous (fun index => values index.succ) limit (fun index => paid index.succ))).trans_eq
            (by change limit + (size : Rational) * limit = ((size : Rational) + 1) * limit; ring1)
  have rootPaid : saved.val.bank.bound.width ^ 2 < budget := by
    have paid := rootProcess.toGaussian.accurate rootProcess.initial budget budgetPositive
    rewrite [← rootChoice.property] at paid
    change (rootProcess.bound rootChoice.val).width ^ 2 < budget at paid
    rewrite [rootOriginal, Interval.neg_width] at paid
    rewrite [rootChosen]
    exact paid
  have partsPaid (index : Fin count) : (states index).val.bank.bound.width ^ 2 < budget := by
    have paid := (partProcesses index).toGaussian.accurate (partProcesses index).initial budget budgetPositive
    rewrite [← (partChoices index).property] at paid
    change ((partProcesses index).bound (partChoices index).val).width ^ 2 < budget at paid
    rewrite [partsOriginal, Interval.neg_width] at paid
    rewrite [partsChosen index]
    exact paid
  have rootSamplePaid : (rootStates (Process.Sampling.stateAt
      rootProcess.toGaussian rootProcess.initial rootIndex)).val.bank.bound.width ^ 2 < budget := by
    have paid := Process.Sampling.stateAt_accurate rootProcess.toGaussian rootProcess.initial rootIndex
    change (rootProcess.bound (Process.Sampling.stateAt
      rootProcess.toGaussian rootProcess.initial rootIndex)).width ^ 2 < quarterRadius 1 rootIndex at paid
    rewrite (config := {transparency := .default}) [rootOriginal _, Interval.neg_width] at paid
    exact paid.trans (Search.firstQuarterBelow_accurate 1 (by decide) rootStart budget budgetPositive)
  have partsSamplePaid (index : Fin count) : (partStates index (Process.Sampling.stateAt
      (partProcesses index).toGaussian (partProcesses index).initial partIndex)).val.bank.bound.width ^ 2 <
        budget := by
    have paid := Process.Sampling.stateAt_accurate
      (partProcesses index).toGaussian (partProcesses index).initial partIndex
    change ((partProcesses index).bound (Process.Sampling.stateAt
      (partProcesses index).toGaussian (partProcesses index).initial partIndex)).width ^ 2 <
        quarterRadius 1 partIndex at paid
    rewrite (config := {transparency := .default}) [partsOriginal index _, Interval.neg_width] at paid
    exact paid.trans (Search.firstQuarterBelow_accurate 1 (by decide) partStart budget budgetPositive)
  refine ⟨partIndex, rootIndex, Search.firstQuarterBelow_ge _ _ _, Search.firstQuarterBelow_ge _ _ _, ?_⟩
  intro partLater rootLater partOrder rootOrder
  let rootSample := rootStates (Process.Sampling.stateAt rootProcess.toGaussian rootProcess.initial rootIndex)
  let partSamples := fun index => partStates index (Process.Sampling.stateAt
    (partProcesses index).toGaussian (partProcesses index).initial partIndex)
  let rootValue := ((Sampling.approximation ⟨rootProcess.toGaussian, rootProcess.initial⟩).sample rootLater).re
  let partValues := fun index : Fin count => ((Sampling.approximation
    ⟨(partProcesses index).toGaussian, (partProcesses index).initial⟩).sample partLater).re
  have rootCoordinates := rootProcess.toGaussian_possible_coordinates
    (Process.Sampling.stateAt rootProcess.toGaussian rootProcess.initial rootIndex)
    (Process.Sampling.witnessAt rootProcess.toGaussian rootProcess.initial rootLater)
    (Process.Sampling.witnessAt_later_possible rootProcess.toGaussian rootProcess.initial rootOrder)
  have rootInside : rootSample.val.bank.bound.neg.Contains rootValue := by
    rewrite (config := {transparency := .default}) [rootOriginal _] at rootCoordinates
    exact rootCoordinates.1
  have partsInside (index : Fin count) : (partSamples index).val.bank.bound.neg.Contains (partValues index) := by
    have coordinates := (partProcesses index).toGaussian_possible_coordinates
      (Process.Sampling.stateAt (partProcesses index).toGaussian (partProcesses index).initial partIndex)
      (Process.Sampling.witnessAt (partProcesses index).toGaussian (partProcesses index).initial partLater)
      (Process.Sampling.witnessAt_later_possible
        (partProcesses index).toGaussian (partProcesses index).initial partOrder)
    rewrite (config := {transparency := .default}) [partsOriginal index _] at coordinates
    exact coordinates.1
  have scalar := moment_partition_difference_sq_le admitted bounds initial boxes saved regions regionsOriginal
    factors allowances factorsNonnegative admissions certificates initials initialBoxes states polynomial whole parts
    wholeResiduals partResiduals rootSample partSamples rootValue partValues rootInside partsInside
  have rootWidth := Arithmetic.add_lt_add_direct rootPaid rootSamplePaid
  have partWidths (index : Fin count) := Arithmetic.add_lt_add_direct (partsPaid index) (partsSamplePaid index)
  have energy := Arithmetic.add_le_add_direct rootWidth.le
    (sumBound (fun index => (states index).val.bank.bound.width ^ 2 +
      (partSamples index).val.bank.bound.width ^ 2) (budget + budget) (fun index => (partWidths index).le))
  have total := Arithmetic.mul_le_mul_of_nonneg_left_direct energy countNonnegative
  have countOriginal : (count : Rational) + 1 = ((count + 1 : Nat) : Rational) :=
    (Fraction.Cast.natCast_add_direct count 1).symm
  have allocation : ((count + 1 : Nat) : Rational) *
      (budget + budget + (count : Rational) * (budget + budget)) =
      ((count + 1 : Nat) : Rational) * (((count + 1 : Nat) : Rational) * (budget + budget)) := by
    rewrite [← countOriginal]
    ring1
  have paid := scalar.trans (total.trans_eq allocation)
  have rootImaginary : ((Sampling.approximation
      ⟨rootProcess.toGaussian, rootProcess.initial⟩).sample rootLater).im = 0 := rootCoordinates.2
  have original : Norm.Basic.normSq (fold.sample partLater -
      (Sampling.approximation ⟨rootProcess.toGaussian, rootProcess.initial⟩).sample rootLater) =
        (FiniteSum.Fin.sumFin partValues - rootValue) ^ 2 := by
    change (_ - _) ^ 2 + (_ - _) ^ 2 = _
    rewrite [foldReal, foldImaginary, rootImaginary]
    ring1
  exact original.trans_lt (paid.trans_lt payment)

end PartitionComparison

end Reachable

variable (initial : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)

set_option genInjectivity false in
/-- The original finite search, exact physical step count and both retained states of one paid request.

The actual search retains its quotient, ceiling, fuel, returned stage and
allowance. Only the defining constructor equations connect its original
input and output states; no desired error, integral or source relation is a
field of this record.
-/
structure Request (saved : Reachable admitted bounds initial) (epsilon : Rational) : Type where
  /-- The same actual original bounded-search cache. -/
  selection : Geometric.Search.Selection saved.val.bank.bound.width 0 epsilon
  /-- The retained actual finite number of physical quarterings. -/
  steps : Nat
  /-- The retained count is exactly twice the actual original selected search stage. -/
  steps_original : steps = 2 * selection.stage
  /-- The exact original input state retained by the request. -/
  first : Reachable admitted bounds initial
  /-- The retained original input is the supplied state itself. -/
  first_original : first = saved
  /-- The already constructed output state and all of its original physical and whole-observation caches. -/
  last : Reachable admitted bounds initial
  /-- The retained output is the actual finite successor run from that same supplied input state. -/
  last_original : last.val = refine admitted bounds steps saved.val

namespace Request

variable {admitted bounds initial} {saved : Reachable admitted bounds initial} {epsilon : Rational}

/-- Build a paid finite request from the supplied current bank, retaining its original search and both state caches. -/
def build (admitted : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (bounds : LocalBounds (expressions := expressions) root allowance factor)
    (initial : On (expressions := expressions) (factor := factor)
      (nonnegative := nonnegative) root allowance)
    (saved : Reachable admitted bounds initial) (epsilon : Rational) (positive : 0 < epsilon) :
    Request admitted bounds initial saved epsilon :=
  let selection := Geometric.Search.Selection.build saved.val.bank.bound.width saved.val.bank.bound.width_nonneg
    0 epsilon positive
  let steps := 2 * selection.stage
  let current := refine admitted bounds steps saved.val
  let terminal : Reachable admitted bounds initial := ⟨current, by
    obtain ⟨count, original⟩ := saved.property
    refine ⟨count + steps, ?_⟩
    rewrite [refine_add, ← original]
    rfl⟩
  ⟨selection, steps, rfl, saved, rfl, terminal, rfl⟩

/-- The retained request count determines the actual ordered physical sample inventory, including multiplicities. -/
theorem samples_length (request : Request admitted bounds initial saved epsilon) :
    request.last.val.bank.samples.length = 4 ^ request.steps * saved.val.bank.samples.length := by
  rewrite [request.last_original]
  exact refine_length admitted bounds request.steps saved.val

/-- The retained request output has the exact ordered dyadic box inventory of its same saved input samples. -/
theorem boxes (request : Request admitted bounds initial saved epsilon) :
    request.last.val.bank.samples.map Sample.box =
      (saved.val.bank.samples.map Sample.box).flatMap (PreparedBoxPartitions.cells request.steps) := by
  rewrite [request.last_original]
  exact refine_boxes admitted bounds request.steps saved.val

/-- A genuine retained dyadic input inventory determines the same paid request's exact total-depth word.

The supplied input equation concerns its actual saved physical samples.
The original request's retained step count then composes the same ordered
quarter traversal, without identifying a program stage or rebuilding boxes.
-/
theorem boxes_of_cells (request : Request admitted bounds initial saved epsilon)
    (depth : Nat) (original : saved.val.bank.samples.map Sample.box = PreparedBoxPartitions.cells depth root) :
    request.last.val.bank.samples.map Sample.box = PreparedBoxPartitions.cells (depth + request.steps) root := by
  have words := congrArg (fun boxes : List Box => boxes.flatMap (PreparedBoxPartitions.cells request.steps)) original
  exact request.boxes.trans (words.trans (PreparedBoxPartitions.cells_add depth request.steps root).symm)

/-- The actual paid request internally derives refinement of its same original input frontier. -/
theorem refines (request : Request admitted bounds initial saved epsilon) :
    IntegrationFrontierRefines request.last.val.bank.cells request.first.val.bank.cells := by
  rewrite [request.first_original, request.last_original]
  exact refine_refines admitted bounds request.steps saved.val

/-- The actual retained paid frontier preserves the original physical coordinate-area weight. -/
theorem weight_conserved (request : Request admitted bounds initial saved epsilon) :
    integrationWeight request.last.val.bank.cells = integrationWeight saved.val.bank.cells := by
  have derived := request.refines.weight_conserved
  rewrite [request.first_original] at derived
  exact derived

/-- The output bank's actual whole width is precisely the same retained original search allowance. -/
theorem width (request : Request admitted bounds initial saved epsilon) :
    request.last.val.bank.bound.width = request.selection.allowance := by
  rewrite [request.last_original, request.steps_original, refine_quarter_width, request.selection.allowance_eq]
  rfl

/-- The same paid original search certifies the actual constructed bank's requested strict width bound. -/
theorem accurate (request : Request admitted bounds initial saved epsilon) :
    request.last.val.bank.bound.width < epsilon := request.width.trans_lt request.selection.accurate

/-- Every returned physical sample has the exact mesh span at the original request's retained search stage.

The actual request step count is twice its own selected stage. Its original
finite refinement and the supplied original uniform span derive this
quarter-radius reading; no program-stage index or bank is reconstructed.
-/
theorem span (request : Request admitted bounds initial saved epsilon) (originalSpan : Rational)
    (uniform : ∀ sample ∈ saved.val.bank.samples, sample.span = originalSpan)
    (sample : Sample expressions) (member : sample ∈ request.last.val.bank.samples) :
    sample.span = quarterRadius originalSpan request.selection.stage := by
  rewrite [request.last_original] at member
  have actual := refine_span_uniform admitted bounds request.steps saved.val originalSpan uniform sample member
  rewrite [request.steps_original, pow_mul,
    show ((2 : Rational)⁻¹) ^ 2 = (1 / 4 : Rational) by decide] at actual
  rewrite [quarterRadius_eq_mul_pow]
  exact actual

/-- The original common decay transfers actual width accuracy to the displayed physical span allowance. -/
private theorem span_allowance_accurate (request : Request admitted bounds initial saved epsilon)
    (originalSpan : Rational) (spanPositive : 0 < originalSpan)
    (widthPositive : 0 < saved.val.bank.bound.width) :
    quarterRadius originalSpan request.selection.stage <
      originalSpan * epsilon / saved.val.bank.bound.width := by
  have width := request.width.trans request.selection.allowance_eq
  have cross : quarterRadius originalSpan request.selection.stage * saved.val.bank.bound.width =
      originalSpan * request.last.val.bank.bound.width := by
    rewrite [width, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    have scalar (first last power : Rational) : (first * power) * last = first * (last * power) := by ring1
    exact scalar _ _ _
  apply (Fraction.Order.Field.lt_div_iff_pos widthPositive).mpr
  exact cross.trans_lt (Arithmetic.mul_lt_mul_of_pos_left_direct spanPositive request.accurate)

/-- The same retained width request pays each physical span with its genuine original span-to-width ratio.

The original input width and common span are positive physical quantities.
Their exact common quarter decay transfers the actual request accuracy to
the returned sample; this supplies no density, source or program payment.
-/
theorem span_accurate (request : Request admitted bounds initial saved epsilon) (originalSpan : Rational)
    (uniform : ∀ sample ∈ saved.val.bank.samples, sample.span = originalSpan)
    (spanPositive : 0 < originalSpan) (widthPositive : 0 < saved.val.bank.bound.width)
    (sample : Sample expressions) (member : sample ∈ request.last.val.bank.samples) :
    sample.span < originalSpan * epsilon / saved.val.bank.bound.width :=
  (request.span originalSpan uniform sample member).trans_lt
    (span_allowance_accurate request originalSpan spanPositive widthPositive)

/-- Every genuine later finite descendant keeps the same paid physical span bound.

The supplied later bank has its actual original successor provenance from
the retained request output. Its true uniform half-power decay and the
original request accuracy derive this bound; the count is not a model or
program-stage index, and no bank or sample cache is reconstructed.
-/
theorem later_span_accurate (request : Request admitted bounds initial saved epsilon) (originalSpan : Rational)
    (uniform : ∀ sample ∈ saved.val.bank.samples, sample.span = originalSpan)
    (spanPositive : 0 < originalSpan) (widthPositive : 0 < saved.val.bank.bound.width)
    (later : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (count : Nat) (original : later = refine admitted bounds count request.last.val)
    (sample : Sample expressions) (member : sample ∈ later.bank.samples) :
    sample.span < originalSpan * epsilon / saved.val.bank.bound.width := by
  rewrite [original] at member
  have reading := refine_span_uniform admitted bounds count request.last.val
    (quarterRadius originalSpan request.selection.stage)
    (fun actual occurs => request.span originalSpan uniform actual occurs) sample member
  have power := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ (2 : Rational)⁻¹)
    (by decide : (2 : Rational)⁻¹ ≤ 1) count
  rewrite [one_pow] at power
  have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct power
    (quarterRadius_nonneg spanPositive.le request.selection.stage)
  rewrite [Fraction.Field.mul_one_direct] at bound
  exact reading.trans_lt (bound.trans_lt (span_allowance_accurate request originalSpan spanPositive widthPositive))

/-- Both actual future finite refinements of the paid bank have signed readings within the same requested tolerance.

The two supplied future states keep their original metrics, points, brackets
and whole observations. Only their exact finite-constructor provenance is
required; genuine frontier refinement, containment and the paid error bound
are derived from the actual bank operations.
-/
theorem later_difference_lt (request : Request admitted bounds initial saved epsilon)
    (first last : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (firstSteps lastSteps : Nat)
    (first_original : first = refine admitted bounds firstSteps request.last.val)
    (last_original : last = refine admitted bounds lastSteps request.last.val) :
    first.bank.signed - last.bank.signed < epsilon ∧ last.bank.signed - first.bank.signed < epsilon := by
  have firstRefines : IntegrationFrontierRefines first.bank.cells request.last.val.bank.cells := by
    rewrite [first_original]
    exact refine_refines admitted bounds firstSteps request.last.val
  have lastRefines : IntegrationFrontierRefines last.bank.cells request.last.val.bank.cells := by
    rewrite [last_original]
    exact refine_refines admitted bounds lastSteps request.last.val
  have difference := Bank.signed_difference_le request.last.val.bank first.bank last.bank firstRefines lastRefines
  exact ⟨difference.1.trans_lt request.accurate, difference.2.trans_lt request.accurate⟩

/-- Two independently paid actual future polynomial moments meet the same retained physical-mesh request.

Each source/model polynomial retains its own observations and genuine local
residual payments. Both actual later frontiers keep finite constructor
provenance from the same paid bank; the original enclosures and request then
derive the strict two-sided comparison, without an assumed common integral.
-/
theorem later_moment_difference_lt (request : Request admitted bounds initial saved epsilon)
    (first last : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (firstSteps lastSteps : Nat)
    (first_original : first = refine admitted bounds firstSteps request.last.val)
    (last_original : last = refine admitted bounds lastSteps request.last.val)
    (firstPolynomial lastPolynomial : Sparse Rational 2) (firstReadings lastReadings : List Rational)
    (firstWhole lastWhole : Rational)
    (firstReadbacks : Bank.MomentReadbacks first.bank firstPolynomial firstReadings firstWhole)
    (lastReadbacks : Bank.MomentReadbacks last.bank lastPolynomial lastReadings lastWhole)
    (firstPaid : Bank.MomentResiduals first.bank firstPolynomial)
    (lastPaid : Bank.MomentResiduals last.bank lastPolynomial) :
    firstWhole - lastWhole < epsilon ∧ lastWhole - firstWhole < epsilon := by
  have firstRefines : IntegrationFrontierRefines first.bank.cells request.last.val.bank.cells := by
    rewrite [first_original]
    exact refine_refines admitted bounds firstSteps request.last.val
  have lastRefines : IntegrationFrontierRefines last.bank.cells request.last.val.bank.cells := by
    rewrite [last_original]
    exact refine_refines admitted bounds lastSteps request.last.val
  have difference := Bank.moment_difference_le request.last.val.bank first.bank last.bank firstRefines lastRefines
    firstPolynomial lastPolynomial firstReadings lastReadings firstReadbacks.1 lastReadbacks.1 firstWhole lastWhole
    firstReadbacks.2 lastReadbacks.2 firstPaid lastPaid
  exact ⟨difference.1.trans_lt request.accurate, difference.2.trans_lt request.accurate⟩

end Request

/-- The original finite integration process on retained physical banks with actual local metric certificates.

Every request starts from the supplied saved state and uses the original
bounded quarter-radius selection. True coefficient/stage payments derive
frontier refinement and exact geometric width decay. Reachability stores only
finite constructor provenance; it supplies no limiting integral or assumed
source, curvature or transport relation.
-/
@[expose] def process : IntegrationProcess (Sample expressions) where
  State := Reachable admitted bounds initial
  frontier saved := saved.val.bank.cells
  initial := ⟨initial, 0, rfl⟩
  request saved epsilon positive := (Request.build admitted bounds initial saved epsilon positive).last
  request_refines saved epsilon positive := by
    have derived := (Request.build admitted bounds initial saved epsilon positive).refines
    rewrite [(Request.build admitted bounds initial saved epsilon positive).first_original] at derived
    exact derived
  accurate saved epsilon positive := by
    have width := (Request.build admitted bounds initial saved epsilon positive).accurate
    rewrite [((Request.build admitted bounds initial saved epsilon positive).last.val.bank).bound_original,
      integralBound_width] at width
    exact width
  refinesInitial saved := by
    obtain ⟨count, original⟩ := saved.property
    change IntegrationFrontierRefines saved.val.bank.cells initial.bank.cells
    rewrite [original]
    exact refine_refines admitted bounds count initial

/-- The original process reads the same bank frontier and invokes the same retained request producer. -/
theorem process_original (saved : Reachable admitted bounds initial) (epsilon : Rational) (positive : 0 < epsilon) :
    let actual := process admitted bounds initial
    actual.frontier saved = saved.val.bank.cells ∧ actual.initial.val = initial ∧
      actual.request saved epsilon positive = (Request.build admitted bounds initial saved epsilon positive).last :=
  ⟨rfl, rfl, rfl⟩

end Requests

/-- Compute one positive joint moment target from the actual saved physical bank's common span floor.

The original common-target operation pays both the squared quarter-span
required for model/exterior errors and the linear span required for the
Newton density residual. The common floor is read once; no physical bank,
request history, source stage or program is constructed or identified.
-/
@[expose] def momentTarget {root : Box} {allowance : Rational}
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance) :
    Rational :=
  let span := saved.stageAllowance
  Common.commonTarget ((span / 4) ^ 2) span

/-- A genuine positive physical allowance makes the same joint moment target positive. -/
theorem momentTarget_positive {root : Box} {allowance : Rational}
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (positive : 0 < allowance) : 0 < saved.momentTarget :=
  Common.commonTarget_pos
    (Arithmetic.pow_pos_direct (Fraction.Order.Field.div_pos_direct
      (saved.stageAllowance_positive positive) (by decide)) 2) (saved.stageAllowance_positive positive)

/-- The same joint target pays both genuine residual quantities on every original physical sample.

Actual bank conditions put the saved common floor below each retained
sample span. Scalar monotonicity then derives both payments without a
unit-box upper bound, model-index substitution or requested accuracy premise.
-/
theorem momentTarget_paid {root : Box} {allowance : Rational}
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (positive : 0 < allowance) (sample : Sample expressions) (member : sample ∈ saved.bank.samples) :
    saved.momentTarget < (sample.span / 4) ^ 2 ∧ saved.momentTarget < sample.span := by
  have floorPositive := saved.stageAllowance_positive positive
  have quarterPositive := Fraction.Order.Field.div_pos_direct floorPositive (by decide : (0 : Rational) < 4)
  have squarePositive := Arithmetic.pow_pos_direct quarterPositive 2
  have floor := saved.stageAllowance_le_span sample member
  have square := Arithmetic.pow_le_pow_direct quarterPositive.le
    (Fraction.Order.Field.divide_mono floor (by decide : (0 : Rational) < 4)) 2
  exact ⟨(Common.commonTarget_lt_left squarePositive floorPositive).trans_le
    square, (Common.commonTarget_lt_right squarePositive floorPositive).trans_le
      floor⟩

/-- An actual original bounded selection at the same joint target pays every later stage on the saved physical bank.

The selected source or Newton index remains its original independent
index. Its true all-later radius law composes with the two physical span
payments; no request-scale payment or equality of stage indices is assumed.
-/
theorem momentSelection_paid {root : Box} {allowance scale : Rational} {start stage : Nat}
    (saved : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (positive : 0 < allowance) (selection : Geometric.Search.Selection scale start saved.momentTarget)
    (later : selection.stage ≤ stage) (sample : Sample expressions) (member : sample ∈ saved.bank.samples) :
    quarterRadius scale stage < (sample.span / 4) ^ 2 ∧
      quarterRadius scale stage < sample.span := by
  have paid := saved.momentTarget_paid positive sample member
  have accurate := selection.later_accurate later
  exact ⟨accurate.trans paid.1, accurate.trans paid.2⟩

namespace Reachable

open Purelib.Approximation (BoundProcess)
open Purelib.Approximation.Gaussian.Process.Coherence.Basic (Coherent)
open Purelib.Data.Gaussian

/-- Genuine reachable physical interval caches make their signed Gaussian realization finitely coherent.

Every original process state reads the negation of its same admitted
reachable bank bound. Finite refinement provenance compares any two such
bounds; the original Gaussian request and ball supply the allowance and
accuracy. The state, bound and request functions are retained, with no
completed value, common reading or desired coherence premise.
-/
def neg_coherent_ofBounds {root : Box} {allowance : Rational}
    (admitted : ∀ point : Point Rational, root.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
    (bounds : LocalBounds (expressions := expressions) root allowance factor)
    (initial : On (expressions := expressions) (factor := factor) (nonnegative := nonnegative) root allowance)
    (process : BoundProcess) (states : process.State → Reachable admitted bounds initial)
    (original : ∀ state, process.bound state = (states state).val.bank.bound.neg) :
    Coherent process.toGaussian where
  allowance state := (process.bound state).width ^ 2
  allowance_nonneg state := Arithmetic.sq_nonneg_direct _
  ball_radius_le state := Basic.le_refl _
  possible_close := by
    intro first last a b firstPossible lastPossible
    have firstCoordinates := process.toGaussian_possible_coordinates first a firstPossible
    have lastCoordinates := process.toGaussian_possible_coordinates last b lastPossible
    have firstInside := firstCoordinates.1
    have lastInside := lastCoordinates.1
    rewrite [original first] at firstInside
    rewrite [original last] at lastInside
    have difference := difference_sq_le_widths admitted bounds initial (states first) (states last) (-a.re) (-b.re)
      (Interval.neg_contains_iff.mp firstInside) (Interval.neg_contains_iff.mp lastInside)
    have widths : (states first).val.bank.bound.width ^ 2 + (states last).val.bank.bound.width ^ 2 =
        (process.bound first).width ^ 2 + (process.bound last).width ^ 2 := by
      rewrite [original first, original last, Interval.neg_width, Interval.neg_width]
      rfl
    have scalar : Norm.Basic.normSq (a - b) = (-a.re - -b.re) ^ 2 := by
      change (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 = _
      rewrite [firstCoordinates.2, lastCoordinates.2]
      ring1
    have nonnegative := (show (0 : Rational) = 0 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (process.bound first).width)
        (Arithmetic.sq_nonneg_direct (process.bound last).width))
    have factorPaid := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (by decide : (1 : Rational) ≤ 4) nonnegative
    exact (scalar.trans_le (difference.trans_eq widths)).trans
      ((show (process.bound first).width ^ 2 + (process.bound last).width ^ 2 =
        1 * ((process.bound first).width ^ 2 + (process.bound last).width ^ 2) by ring1).trans_le factorPaid)
  accuracyRequest target := target
  accuracyRequest_pos positive := positive
  refine_accurate state target positive request requestPositive requestSmall :=
    (process.toGaussian.accurate state request requestPositive).trans requestSmall

end Reachable

end On

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Bank
