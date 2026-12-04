module
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Measure.Distribution.Basic
import Purelib.Measure.Distribution.Conditioning.Mean
import Purelib.Measure.Distribution.Expectation
public import Purelib.Measure.Distribution.Maximal.FirstCrossing
public import Purelib.Measure.Distribution.Partition.Cellwise
import Purelib.Measure.Distribution.Partition.ConditionalExpectation
import Purelib.Measure.Distribution.Partition.Positive
import Purelib.Measure.Distribution.Partition.Refinement
import Purelib.Measure.Distribution.Partition.Refinement.Cellwise
import Purelib.Measure.Event.Family
import Purelib.Measure.Event.FirstCrossing
import Purelib.Measure.Filtration.Basic
public import Purelib.Measure.Filtration.ConditionalExpectation
public import Purelib.Measure.Filtration.Martingale.Basic
import Purelib.Measure.Weighted.Event
import Purelib.Measure.Weighted.Integral
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction
import Purelib.Measure.Event.RationalOrder
import Purelib.Measure.Distribution.Partition.Projection
import Purelib.Measure.Weighted.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Mathlib.Order.Basic

section
public section

/-!
# Finite first-crossing maximal inequality

A displayed list of rational observables has explicit first-crossing events
at every positive threshold.  These events are disjoint.  If each crossing
value transfers its restricted integral to one nonnegative terminal
observable, finite subadditivity and disjoint additivity give the sharp
Doob-style L1 maximal inequality.  The transfer property is explicit data;
there is no unbounded time, stopping-time space, or optional-limit theorem.
-/

namespace Purelib.Measure

open Purelib Purelib.Data.Rat
open Fraction.Order

namespace Filtration

/-- Certify first-crossing transfer and finest-partition cellwise survival for the exact conditional-expectation list.

Both clauses retain the same filtration, terminal observable, initial active event and threshold used to compute its
first-crossing events. -/
structure CanonicalCrossingCertificate {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    (filtration : Measure.Filtration distribution finest)
    (terminal : α → Fraction.Rational) (active : α → Bool)
    (threshold : Fraction.Rational) : Prop where
  /-- The exact terminal observable transfers expectations from the retained first-crossing events of the original
    conditional-expectation list. -/ transfer : distribution.CrossingTransferFrom active threshold terminal
    (filtration.conditionalExpectationValues terminal)
  /-- The indicator of the exact surviving event is cellwise on the original finest partition. -/ survivingCellwise :
    finest.IsCellwiseObservable
    (Distribution.indicator
      (survivingEventFrom active threshold
        (filtration.conditionalExpectationValues terminal)))

/-- Construct the exact crossing certificate from a cellwise initial active indicator. -/
theorem canonicalCrossingCertificate {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    (filtration : Measure.Filtration distribution finest)
    (terminal : α → Fraction.Rational) (active : α → Bool)
    (threshold : Fraction.Rational)
    (activeCellwise : filtration.coarsest.IsCellwiseObservable
      (Distribution.indicator active)) :
    CanonicalCrossingCertificate filtration terminal active threshold := by
  induction filtration generalizing active with
  | base partition =>
      rcases activeCellwise with ⟨activeCellwise⟩
      let projected := partition.conditionalExpectation terminal
      let projectedCellwise :=
        partition.conditionalExpectation_cellwise terminal
      let aboveCellwise := projectedCellwise.indicatorAtLeast threshold
      let crossingCellwise :=
        activeCellwise.indicatorIntersection aboveCellwise
      let remainingCellwise := activeCellwise.indicatorIntersection
        aboveCellwise.indicatorComplement
      refine { transfer := ?_, survivingCellwise := ?_ }
      · change distribution.eventIntegral
            (intersectionEvent active
              (Measure.atLeastEvent threshold projected)) projected ≤
          distribution.eventIntegral
            (intersectionEvent active
              (Measure.atLeastEvent threshold projected)) terminal ∧ True
        constructor
        · exact
            (distribution
              |>.eventIntegral_conditionalExpectation_of_indicator_cellwise
                partition terminal
                (intersectionEvent active
                  (Measure.atLeastEvent threshold projected))
                crossingCellwise).le
        · trivial
      · exact ⟨remainingCellwise⟩
  | @extend coarse earlier fine refinement inductionHypothesis =>
      let past := inductionHypothesis active activeCellwise
      let pastValues := earlier.conditionalExpectationValues terminal
      let laterActive := survivingEventFrom active threshold pastValues
      have laterActiveCellwiseExists : fine.IsCellwiseObservable
          (Distribution.indicator laterActive) :=
        refinement.liftsCellwiseObservables past.survivingCellwise
      rcases laterActiveCellwiseExists with ⟨laterActiveCellwise⟩
      let projected := fine.conditionalExpectation terminal
      let projectedCellwise := fine.conditionalExpectation_cellwise terminal
      let aboveCellwise := projectedCellwise.indicatorAtLeast threshold
      let crossingCellwise :=
        laterActiveCellwise.indicatorIntersection aboveCellwise
      let remainingCellwise := laterActiveCellwise.indicatorIntersection
        aboveCellwise.indicatorComplement
      have lastTransfer : distribution.CrossingTransferFrom laterActive
          threshold terminal [projected] := by
        constructor
        · exact
            (distribution
              |>.eventIntegral_conditionalExpectation_of_indicator_cellwise
                fine terminal
                (intersectionEvent laterActive
                  (Measure.atLeastEvent threshold projected))
                crossingCellwise).le
        · trivial
      have appended : distribution.CrossingTransferFrom active threshold
          terminal (pastValues ++ [projected]) :=
        distribution.crossingTransferFrom_append active threshold terminal
          pastValues [projected] past.transfer lastTransfer
      refine { transfer := ?_, survivingCellwise := ?_ }
      · rw [conditionalExpectationValues_extend]
        exact appended
      · rw [conditionalExpectationValues_extend,
          survivingEventFrom_append]
        exact ⟨remainingCellwise⟩

/-- Construct first-crossing transfer for the canonical conditional-expectation list starting with every item active. -/
theorem canonicalCrossingTransfer {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    (filtration : Measure.Filtration distribution finest)
    (terminal : α → Fraction.Rational) (threshold : Fraction.Rational) :
    distribution.CrossingTransferFrom (fun _ => true) threshold terminal
      (filtration.conditionalExpectationValues terminal) :=
    (filtration.canonicalCrossingCertificate terminal
    (fun _ => true) threshold
    ⟨PositiveEventPartition.CellwiseObservable.indicatorTrue
      filtration.coarsest⟩).transfer

/-- A positive threshold times its maximal-event probability is at most the terminal observable's expectation.

The terminal observable must be nonnegative on every original atom. -/
theorem conditionalExpectation_l1_maximal {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    (filtration : Measure.Filtration distribution finest)
    (terminal : α → Fraction.Rational) (threshold : Fraction.Rational)
    (positive : 0 < threshold)
    (terminalNonnegative : ∀ atom, atom ∈ distribution.atoms →
      0 ≤ terminal atom.item) :
    threshold * distribution.probability
        (unionEvents
          ((filtration.conditionalExpectationValues terminal).map
            (Measure.atLeastEvent threshold))) ≤
      distribution.expectation terminal :=
  distribution.firstCrossing_l1_maximal threshold positive
    (filtration.conditionalExpectationValues terminal) terminal
    terminalNonnegative
    (filtration.canonicalCrossingTransfer terminal threshold)

/-- Restricted Doob L1 bound for the canonical conditional-expectation list: threshold times crossing probability
is bounded by the terminal integral restricted to the crossing event. -/
theorem conditionalExpectation_restricted_l1_maximal {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    (filtration : Measure.Filtration distribution finest)
    (terminal : α → Fraction.Rational) (threshold : Fraction.Rational) :
    threshold * distribution.probability
        (unionEvents
          ((filtration.conditionalExpectationValues terminal).map
            (Measure.atLeastEvent threshold))) ≤
      distribution.eventIntegral
        (unionEvents
          ((filtration.conditionalExpectationValues terminal).map
            (Measure.atLeastEvent threshold)))
        terminal :=
  distribution.firstCrossing_restricted_l1 threshold
    (filtration.conditionalExpectationValues terminal) terminal
    (filtration.canonicalCrossingTransfer terminal threshold)

/-- Pointwise rational absolute value of an observable, defined as the maximum of the value and its negation. -/
@[expose] def absObservable {α : Type} (value : α → Fraction.Rational) :
    α → Fraction.Rational :=
  fun item => max (value item) (-value item)

/-- Pointwise absolute value of any observable is nonnegative everywhere. -/
theorem absObservable_nonneg {α : Type} (value : α → Fraction.Rational) (item : α) :
    0 ≤ absObservable value item := by
  unfold absObservable
  cases Basic.le_total 0 (value item) with
  | inl hNonneg => exact hNonneg.trans (Basic.le_max_left _ _)
  | inr hNonpos =>
      have hNegNonneg : 0 ≤ -value item := by
        calc
          (0 : Fraction.Rational) = -(0 : Fraction.Rational) := by decide
          _ ≤ -value item := Arithmetic.neg_le_neg_direct hNonpos
      exact hNegNonneg.trans (Basic.le_max_right _ _)

/-- Squaring the pointwise absolute value recovers the exact square of the original observable. -/
theorem absObservable_sq {α : Type} (value : α → Fraction.Rational) (item : α) :
    absObservable value item ^ 2 = value item ^ 2 := by
  unfold absObservable
  cases Basic.le_total 0 (value item) with
  | inl hNonneg =>
      have hNegLe : -value item ≤ value item := by
        have hNegNonpos : -value item ≤ 0 := by
          calc
            -value item ≤ -(0 : Fraction.Rational) :=
              Arithmetic.neg_le_neg_direct hNonneg
            _ = 0 := by decide
        exact hNegNonpos.trans hNonneg
      rw [Basic.max_eq_left hNegLe]
  | inr hNonpos =>
      have hLeNeg : value item ≤ -value item := by
        have hNegNonneg : 0 ≤ -value item := by
          calc
            (0 : Fraction.Rational) = -(0 : Fraction.Rational) := by decide
            _ ≤ -value item := Arithmetic.neg_le_neg_direct hNonpos
        exact hNonpos.trans hNegNonneg
      rw [Basic.max_eq_right hLeNeg]
      ring1

private theorem eventIntegral_split_by_event {α : Type}
    (distribution : Measure.Distribution α)
    (base split : α → Bool) (value : α → Fraction.Rational) :
    distribution.eventIntegral base value =
      distribution.eventIntegral (intersectionEvent base split) value +
        distribution.eventIntegral (intersectionEvent base (complementEvent split)) value := by
  unfold Distribution.eventIntegral
  rw [← distribution.expectation_add]
  apply distribution.expectation_congr
  intro item
  cases hBase : base item <;> cases hSplit : split item <;>
    simp only [-eq_self, -iff_self, Distribution.indicator, intersectionEvent,
      complementEvent, hBase, hSplit, Bool.and_true, Bool.and_false,
      Bool.not_true, Bool.not_false] <;> ring1

private theorem eventIntegral_abs_conditionalExpectation_le {α : Type}
    {distribution : Measure.Distribution α}
    (partition : Measure.PositiveEventPartition distribution)
    (terminal : α → Fraction.Rational) (event : α → Bool)
    (eventCellwise : partition.CellwiseObservable (Distribution.indicator event)) :
    distribution.eventIntegral event
        (absObservable (partition.conditionalExpectation terminal)) ≤
      distribution.eventIntegral event (absObservable terminal) := by
  let projected := partition.conditionalExpectation terminal
  let projectedCellwise := partition.conditionalExpectation_cellwise terminal
  let nonnegEvent := Measure.atLeastEvent 0 projected
  let nonnegCellwise := projectedCellwise.indicatorAtLeast 0
  let posPart := intersectionEvent event nonnegEvent
  let negPart := intersectionEvent event (complementEvent nonnegEvent)
  let posCellwise := eventCellwise.indicatorIntersection nonnegCellwise
  let negCellwise := eventCellwise.indicatorIntersection nonnegCellwise.indicatorComplement
  have posBound :
      distribution.eventIntegral posPart (absObservable projected) ≤
        distribution.eventIntegral posPart (absObservable terminal) := by
    have eqProj :
        distribution.eventIntegral posPart (absObservable projected) =
          distribution.eventIntegral posPart projected := by
      unfold Distribution.eventIntegral
      apply distribution.expectation_congr
      intro item
      cases hPos : posPart item
      · simp only [-eq_self, -iff_self, Distribution.indicator, hPos, zero_mul]; rfl
      · have hNonneg : 0 ≤ projected item := by
          cases hEv : event item
          · simp only [-eq_self, -iff_self, posPart, intersectionEvent, hEv, Bool.false_and] at hPos
            exact Bool.noConfusion hPos
          · have hDec : nonnegEvent item = true := by
              simpa only [-eq_self, -iff_self, posPart, intersectionEvent, hEv, Bool.true_and] using hPos
            exact of_decide_eq_true hDec
        have hNegLe : -projected item ≤ projected item := by
          have hNegNonpos : -projected item ≤ 0 := by
            calc
              -projected item ≤ -(0 : Fraction.Rational) :=
                Arithmetic.neg_le_neg_direct hNonneg
              _ = 0 := by decide
          exact hNegNonpos.trans hNonneg
        have hAbs : absObservable projected item = projected item :=
          Basic.max_eq_left hNegLe
        rw [hAbs]
    rw [eqProj,
      distribution.eventIntegral_conditionalExpectation_of_indicator_cellwise
        partition terminal posPart posCellwise]
    exact distribution.eventIntegral_mono_on_event posPart terminal (absObservable terminal)
      (fun atom _ _ => Basic.le_max_left _ _)
  have negBound :
      distribution.eventIntegral negPart (absObservable projected) ≤
        distribution.eventIntegral negPart (absObservable terminal) := by
    have eqNegProj :
        distribution.eventIntegral negPart (absObservable projected) =
          distribution.eventIntegral negPart (fun item => -projected item) := by
      unfold Distribution.eventIntegral
      apply distribution.expectation_congr
      intro item
      cases hNeg : negPart item
      · simp only [-eq_self, -iff_self, Distribution.indicator, hNeg, zero_mul]; rfl
      · have hNonpos : projected item ≤ 0 := by
          cases hEv : event item
          · simp only [-eq_self, -iff_self, negPart, intersectionEvent, hEv, Bool.false_and] at hNeg
            exact Bool.noConfusion hNeg
          · have hDec : complementEvent nonnegEvent item = true := by
              simpa only [-eq_self, -iff_self, negPart, intersectionEvent, hEv, Bool.true_and] using hNeg
            cases hNonnegBool : nonnegEvent item
            · exact (Basic.le_total 0 (projected item)).resolve_left
                (of_decide_eq_false hNonnegBool)
            · simp only [-eq_self, -iff_self, complementEvent, hNonnegBool, Bool.not_true] at hDec
              exact Bool.noConfusion hDec
        have hLeNeg : projected item ≤ -projected item := by
          have hNegNonneg : 0 ≤ -projected item := by
            calc
              (0 : Fraction.Rational) = -(0 : Fraction.Rational) := by decide
              _ ≤ -projected item := Arithmetic.neg_le_neg_direct hNonpos
          exact hNonpos.trans hNegNonneg
        have hAbs : absObservable projected item = -projected item :=
          Basic.max_eq_right hLeNeg
        rw [hAbs]
    have negProjEq :
        distribution.eventIntegral negPart (fun item => -projected item) =
          distribution.eventIntegral negPart (fun item => -terminal item) := by
      have hLeft :
          distribution.eventIntegral negPart (fun item => -projected item) =
            (-1 : Fraction.Rational) * distribution.eventIntegral negPart projected := by
        rw [← distribution.eventIntegral_scale negPart (-1) projected]
        exact distribution.eventIntegral_congr negPart _ _ (fun item => by ring1)
      have hRight :
          distribution.eventIntegral negPart (fun item => -terminal item) =
            (-1 : Fraction.Rational) * distribution.eventIntegral negPart terminal := by
        rw [← distribution.eventIntegral_scale negPart (-1) terminal]
        exact distribution.eventIntegral_congr negPart _ _ (fun item => by ring1)
      rw [hLeft, hRight,
        distribution.eventIntegral_conditionalExpectation_of_indicator_cellwise
          partition terminal negPart negCellwise]
    rw [eqNegProj, negProjEq]
    exact distribution.eventIntegral_mono_on_event negPart
      (fun item => -terminal item) (absObservable terminal)
      (fun atom _ _ => Basic.le_max_right _ _)
  rw [eventIntegral_split_by_event distribution event nonnegEvent (absObservable projected),
    eventIntegral_split_by_event distribution event nonnegEvent (absObservable terminal)]
  exact add_le_add posBound negBound

/-- Certify first-crossing transfer and finest-partition cellwise survival for the pointwise absolute values of the
canonical conditional-expectation list. -/
structure CanonicalAbsCrossingCertificate {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    (filtration : Measure.Filtration distribution finest)
    (terminal : α → Fraction.Rational) (active : α → Bool)
    (threshold : Fraction.Rational) : Prop where
  /-- The pointwise absolute terminal observable dominates each first-crossing restricted integral. -/
  transfer : distribution.CrossingTransferFrom active threshold (absObservable terminal)
    ((filtration.conditionalExpectationValues terminal).map absObservable)
  /-- The surviving event indicator remains cellwise on the finest partition. -/
  survivingCellwise :
    finest.IsCellwiseObservable
      (Distribution.indicator
        (survivingEventFrom active threshold
          ((filtration.conditionalExpectationValues terminal).map absObservable)))

/-- Construct the absolute-value crossing certificate from a cellwise initial active indicator. -/
theorem canonicalAbsCrossingCertificate {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    (filtration : Measure.Filtration distribution finest)
    (terminal : α → Fraction.Rational) (active : α → Bool)
    (threshold : Fraction.Rational)
    (activeCellwise : filtration.coarsest.IsCellwiseObservable
      (Distribution.indicator active)) :
    CanonicalAbsCrossingCertificate filtration terminal active threshold := by
  induction filtration generalizing active with
  | base partition =>
      rcases activeCellwise with ⟨activeCellwise⟩
      let projected := partition.conditionalExpectation terminal
      let absProjectedCellwise :=
        (partition.conditionalExpectation_cellwise terminal).map (fun x => max x (-x))
      let aboveCellwise := absProjectedCellwise.indicatorAtLeast threshold
      let crossingCellwise := activeCellwise.indicatorIntersection aboveCellwise
      let remainingCellwise := activeCellwise.indicatorIntersection aboveCellwise.indicatorComplement
      refine { transfer := ?_, survivingCellwise := ?_ }
      · change distribution.eventIntegral
            (intersectionEvent active (Measure.atLeastEvent threshold (absObservable projected)))
            (absObservable projected) ≤
          distribution.eventIntegral
            (intersectionEvent active (Measure.atLeastEvent threshold (absObservable projected)))
            (absObservable terminal) ∧ True
        exact ⟨eventIntegral_abs_conditionalExpectation_le partition terminal _ crossingCellwise, trivial⟩
      · exact ⟨remainingCellwise⟩
  | @extend coarse earlier fine refinement ih =>
      let past := ih active activeCellwise
      let pastValues := (earlier.conditionalExpectationValues terminal).map absObservable
      let laterActive := survivingEventFrom active threshold pastValues
      rcases refinement.liftsCellwiseObservables past.survivingCellwise with ⟨laterActiveCellwise⟩
      let projected := fine.conditionalExpectation terminal
      let absProjectedCellwise :=
        (fine.conditionalExpectation_cellwise terminal).map (fun x => max x (-x))
      let aboveCellwise := absProjectedCellwise.indicatorAtLeast threshold
      let crossingCellwise := laterActiveCellwise.indicatorIntersection aboveCellwise
      let remainingCellwise :=
        laterActiveCellwise.indicatorIntersection aboveCellwise.indicatorComplement
      have lastTransfer : distribution.CrossingTransferFrom laterActive threshold
          (absObservable terminal) [absObservable projected] :=
        ⟨eventIntegral_abs_conditionalExpectation_le fine terminal _ crossingCellwise, trivial⟩
      have appended := distribution.crossingTransferFrom_append active threshold
        (absObservable terminal) pastValues [absObservable projected] past.transfer lastTransfer
      refine { transfer := ?_, survivingCellwise := ?_ }
      · rw [conditionalExpectationValues_extend, Purelib.Data.List.Map.map_append]
        exact appended
      · rw [conditionalExpectationValues_extend, Purelib.Data.List.Map.map_append, survivingEventFrom_append]
        exact ⟨remainingCellwise⟩

/-- Construct absolute-value first-crossing transfer for the canonical conditional-expectation list. -/
theorem canonicalAbsCrossingTransfer {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    (filtration : Measure.Filtration distribution finest)
    (terminal : α → Fraction.Rational) (threshold : Fraction.Rational) :
    distribution.CrossingTransferFrom (fun _ => true) threshold (absObservable terminal)
      ((filtration.conditionalExpectationValues terminal).map absObservable) :=
  (filtration.canonicalAbsCrossingCertificate terminal (fun _ => true) threshold
    ⟨PositiveEventPartition.CellwiseObservable.indicatorTrue filtration.coarsest⟩).transfer

/-- Restricted Doob L1 bound for the pointwise absolute values of any conditional-expectation martingale. -/
theorem conditionalExpectation_abs_restricted_l1_maximal {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    (filtration : Measure.Filtration distribution finest)
    (terminal : α → Fraction.Rational) (threshold : Fraction.Rational) :
    threshold * distribution.probability
        (unionEvents
          (((filtration.conditionalExpectationValues terminal).map absObservable).map
            (Measure.atLeastEvent threshold))) ≤
      distribution.eventIntegral
        (unionEvents
          (((filtration.conditionalExpectationValues terminal).map absObservable).map
            (Measure.atLeastEvent threshold)))
        (absObservable terminal) :=
  distribution.firstCrossing_restricted_l1 threshold
    ((filtration.conditionalExpectationValues terminal).map absObservable)
    (absObservable terminal)
    (filtration.canonicalAbsCrossingTransfer terminal threshold)

/-- Weak Doob L1 bound for the pointwise absolute values of any conditional-expectation martingale, with no
nonnegativity hypothesis on the terminal observable. -/
theorem conditionalExpectation_abs_l1_maximal {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    (filtration : Measure.Filtration distribution finest)
    (terminal : α → Fraction.Rational) (threshold : Fraction.Rational)
    (positive : 0 < threshold) :
    threshold * distribution.probability
        (unionEvents
          (((filtration.conditionalExpectationValues terminal).map absObservable).map
            (Measure.atLeastEvent threshold))) ≤
      distribution.expectation (absObservable terminal) :=
  distribution.firstCrossing_l1_maximal threshold positive
    ((filtration.conditionalExpectationValues terminal).map absObservable)
    (absObservable terminal)
    (fun atom _ => absObservable_nonneg terminal atom.item)
    (filtration.canonicalAbsCrossingTransfer terminal threshold)

namespace Martingale

private inductive PointwiseListEq {α : Type} :
    List (α → Fraction.Rational) → List (α → Fraction.Rational) → Prop
  | nil : PointwiseListEq [] []
  | cons {f g : α → Fraction.Rational} {fs gs : List (α → Fraction.Rational)} :
      (∀ item, f item = g item) → PointwiseListEq fs gs → PointwiseListEq (f :: fs) (g :: gs)

private theorem pointwiseListEq_append {α : Type} :
    ∀ {l1 r1 l2 r2 : List (α → Fraction.Rational)},
      PointwiseListEq l1 r1 → PointwiseListEq l2 r2 →
      PointwiseListEq (l1 ++ l2) (r1 ++ r2)
  | [], [], _, _, .nil, h2 => h2
  | _ :: _, _ :: _, _, _, .cons hHead hTail, h2 =>
      .cons hHead (pointwiseListEq_append hTail h2)

private theorem pointwiseListEq_map_abs {α : Type} :
    ∀ {l r : List (α → Fraction.Rational)},
      PointwiseListEq l r →
      PointwiseListEq (l.map absObservable) (r.map absObservable)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hHead hTail =>
      .cons (fun item => by unfold absObservable; rw [hHead item]) (pointwiseListEq_map_abs hTail)

private theorem crossingTransferFrom_of_pointwise {α : Type}
    (distribution : Measure.Distribution α)
    (threshold : Fraction.Rational) (terminal : α → Fraction.Rational) :
    ∀ {l r : List (α → Fraction.Rational)} {active1 active2 : α → Bool},
      (∀ item, active1 item = active2 item) →
      PointwiseListEq l r →
      distribution.CrossingTransferFrom active1 threshold terminal l →
      distribution.CrossingTransferFrom active2 threshold terminal r
  | [], [], _, _, _, .nil, _ => trivial
  | f :: fs, g :: gs, active1, active2, hAct, .cons hHead hTail, ⟨hTransfer, hRest⟩ => by
      have hEvEq : ∀ item,
          intersectionEvent active1 (Measure.atLeastEvent threshold f) item =
            intersectionEvent active2 (Measure.atLeastEvent threshold g) item := by
        intro item
        simp only [-eq_self, -iff_self, intersectionEvent, Measure.atLeastEvent,
          hAct item, hHead item]; rfl
      have hNextAct : ∀ item,
          intersectionEvent active1 (complementEvent (Measure.atLeastEvent threshold f)) item =
            intersectionEvent active2 (complementEvent (Measure.atLeastEvent threshold g)) item := by
        intro item
        simp only [-eq_self, -iff_self, intersectionEvent, complementEvent,
          Measure.atLeastEvent, hAct item, hHead item]; rfl
      have hLeftEq :
          distribution.eventIntegral
              (intersectionEvent active1 (Measure.atLeastEvent threshold f)) f =
            distribution.eventIntegral
              (intersectionEvent active2 (Measure.atLeastEvent threshold g)) g := by
        unfold Distribution.eventIntegral
        exact distribution.expectation_congr _ _ (fun item => by
          unfold Distribution.indicator
          rw [hEvEq item, hHead item])
      have hRightEq :
          distribution.eventIntegral
              (intersectionEvent active1 (Measure.atLeastEvent threshold f)) terminal =
            distribution.eventIntegral
              (intersectionEvent active2 (Measure.atLeastEvent threshold g)) terminal := by
        unfold Distribution.eventIntegral
        exact distribution.expectation_congr _ _ (fun item => by
          unfold Distribution.indicator
          rw [hEvEq item])
      refine ⟨?_, crossingTransferFrom_of_pointwise distribution threshold terminal
        hNextAct hTail hRest⟩
      rw [← hLeftEq, ← hRightEq]
      exact hTransfer

private theorem values_pointwise_of_terminal_step {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    {filtration : Measure.Filtration distribution finest}
    {terminalValue : α → Fraction.Rational}
    (martingale : Martingale distribution filtration terminalValue) :
    ∀ (upper : α → Fraction.Rational),
      (∀ item, finest.conditionalExpectation upper item = terminalValue item) →
      PointwiseListEq (filtration.conditionalExpectationValues upper) martingale.values := by
  induction martingale with
  | base partition value =>
      intro upper hStep
      exact .cons hStep .nil
  | @extend coarse earlier coarseValue past fine refinement fineValue step ih =>
      intro upper hStep
      have hCoarseStep : ∀ item, coarse.conditionalExpectation upper item = coarseValue item := by
        intro item
        calc
          coarse.conditionalExpectation upper item =
              coarse.conditionalExpectation (fine.conditionalExpectation upper) item :=
            (refinement.conditionalExpectation_tower upper item).symm
          _ = coarse.conditionalExpectation fineValue item :=
            coarse.conditionalExpectation_congr _ _ hStep item
          _ = coarseValue item := step item
      rw [conditionalExpectationValues_extend]
      exact pointwiseListEq_append (ih upper hCoarseStep) (.cons hStep .nil)

/-- Every finite martingale satisfies first-crossing integral transfer directly to its terminal observable. -/
theorem crossingTransfer {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    {filtration : Measure.Filtration distribution finest}
    {terminalValue : α → Fraction.Rational}
    (martingale : Martingale distribution filtration terminalValue)
    (threshold : Fraction.Rational) :
    distribution.CrossingTransferFrom (fun _ => true) threshold terminalValue martingale.values := by
  cases martingale with
  | base partition value =>
      exact ⟨le_rfl, trivial⟩
  | @extend coarse earlier coarseValue past fine refinement _ step =>
      have hPastEq : PointwiseListEq
          (earlier.conditionalExpectationValues terminalValue) past.values :=
        past.values_pointwise_of_terminal_step terminalValue step
      have hPastTransfer :
          distribution.CrossingTransferFrom (fun _ => true) threshold terminalValue past.values :=
        crossingTransferFrom_of_pointwise distribution threshold terminalValue
          (fun _ => rfl) hPastEq (earlier.canonicalCrossingTransfer terminalValue threshold)
      exact distribution.crossingTransferFrom_append (fun _ => true) threshold terminalValue
        past.values [terminalValue] hPastTransfer ⟨le_rfl, trivial⟩

/-- Every finite martingale satisfies absolute-value first-crossing integral transfer to its absolute terminal
observable. -/
theorem absCrossingTransfer {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    {filtration : Measure.Filtration distribution finest}
    {terminalValue : α → Fraction.Rational}
    (martingale : Martingale distribution filtration terminalValue)
    (threshold : Fraction.Rational) :
    distribution.CrossingTransferFrom (fun _ => true) threshold (absObservable terminalValue)
      (martingale.values.map absObservable) := by
  cases martingale with
  | base partition value =>
      exact ⟨le_rfl, trivial⟩
  | @extend coarse earlier coarseValue past fine refinement _ step =>
      have hPastEq : PointwiseListEq
          ((earlier.conditionalExpectationValues terminalValue).map absObservable)
          (past.values.map absObservable) :=
        pointwiseListEq_map_abs (past.values_pointwise_of_terminal_step terminalValue step)
      have hPastTransfer :
          distribution.CrossingTransferFrom (fun _ => true) threshold (absObservable terminalValue)
            (past.values.map absObservable) :=
        crossingTransferFrom_of_pointwise distribution threshold (absObservable terminalValue)
          (fun _ => rfl) hPastEq (earlier.canonicalAbsCrossingTransfer terminalValue threshold)
      change distribution.CrossingTransferFrom (fun _ => true) threshold (absObservable terminalValue)
        ((past.values ++ [terminalValue]).map absObservable)
      rw [Purelib.Data.List.Map.map_append]
      exact distribution.crossingTransferFrom_append (fun _ => true) threshold
        (absObservable terminalValue) (past.values.map absObservable) [absObservable terminalValue]
        hPastTransfer ⟨le_rfl, trivial⟩

/-- Restricted Doob L1 maximal inequality for any finite martingale. -/
theorem restricted_l1_maximal {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    {filtration : Measure.Filtration distribution finest}
    {terminalValue : α → Fraction.Rational}
    (martingale : Martingale distribution filtration terminalValue)
    (threshold : Fraction.Rational) :
    threshold * distribution.probability
        (unionEvents (martingale.values.map (Measure.atLeastEvent threshold))) ≤
      distribution.eventIntegral
        (unionEvents (martingale.values.map (Measure.atLeastEvent threshold)))
        terminalValue :=
  distribution.firstCrossing_restricted_l1 threshold martingale.values terminalValue
    (martingale.crossingTransfer threshold)

/-- Weak Doob L1 maximal inequality for any finite martingale with nonnegative terminal observable. -/
theorem l1_maximal {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    {filtration : Measure.Filtration distribution finest}
    {terminalValue : α → Fraction.Rational}
    (martingale : Martingale distribution filtration terminalValue)
    (threshold : Fraction.Rational) (positive : 0 < threshold)
    (terminalNonnegative : ∀ atom, atom ∈ distribution.atoms → 0 ≤ terminalValue atom.item) :
    threshold * distribution.probability
        (unionEvents (martingale.values.map (Measure.atLeastEvent threshold))) ≤
      distribution.expectation terminalValue :=
  distribution.firstCrossing_l1_maximal threshold positive martingale.values terminalValue
    terminalNonnegative (martingale.crossingTransfer threshold)

/-- Restricted Doob L1 maximal inequality for the pointwise absolute values of any finite martingale. -/
theorem abs_restricted_l1_maximal {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    {filtration : Measure.Filtration distribution finest}
    {terminalValue : α → Fraction.Rational}
    (martingale : Martingale distribution filtration terminalValue)
    (threshold : Fraction.Rational) :
    threshold * distribution.probability
        (unionEvents
          ((martingale.values.map absObservable).map (Measure.atLeastEvent threshold))) ≤
      distribution.eventIntegral
        (unionEvents
          ((martingale.values.map absObservable).map (Measure.atLeastEvent threshold)))
        (absObservable terminalValue) :=
  distribution.firstCrossing_restricted_l1 threshold
    (martingale.values.map absObservable) (absObservable terminalValue)
    (martingale.absCrossingTransfer threshold)

/-- Weak Doob L1 maximal inequality for the pointwise absolute values of any finite martingale, with no sign
assumption on the terminal observable. -/
theorem abs_l1_maximal {α : Type}
    {distribution : Measure.Distribution α}
    {finest : Measure.PositiveEventPartition distribution}
    {filtration : Measure.Filtration distribution finest}
    {terminalValue : α → Fraction.Rational}
    (martingale : Martingale distribution filtration terminalValue)
    (threshold : Fraction.Rational) (positive : 0 < threshold) :
    threshold * distribution.probability
        (unionEvents
          ((martingale.values.map absObservable).map (Measure.atLeastEvent threshold))) ≤
      distribution.expectation (absObservable terminalValue) :=
  distribution.firstCrossing_l1_maximal threshold positive
    (martingale.values.map absObservable) (absObservable terminalValue)
    (fun atom _ => absObservable_nonneg terminalValue atom.item)
    (martingale.absCrossingTransfer threshold)

end Martingale

end Filtration

end Purelib.Measure

end
