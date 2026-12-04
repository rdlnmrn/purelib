module

public import Purelib.Geometry.Plane.Metric.Curvature.Area.Sample
public import Purelib.Geometry.Plane.Metric.Curvature.Area.Refinement
import Purelib.Data.List.Membership
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Retained finite curvature-area banks

An exact dependent tuple retains the original ordered physical samples,
integration cells, signed weighted sum and whole two-sided enclosure. Cache
adoption, construction and geometric refinement are separate operations.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Integration
open Purelib.Data.List
open Purelib.Geometry.Rectangle.Partition

variable {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials}

namespace Sample

/-- Genuine local metric, bracket and radius payments for two actual retained physical samples.

The witnesses are scalar bounds on the original determinant and Gaussian
curvature, with each actual bracket stage paid separately. The last inequality
pays the child's radius and center displacement inside the parent's radius;
no cell, output, integral or refinement equality is an input.
-/
@[expose] def Variation (parent child : Sample expressions) (factor : Rational) : Prop :=
  ∃ floor determinantVariation rootRadius curvatureVariation rootBound curvatureBound distanceRadius : Rational,
    0 ≤ distanceRadius ∧
      Area.Variation (parentScale := parent.stage) parent.values child.values child.bracket floor
        determinantVariation rootRadius curvatureVariation rootBound curvatureBound distanceRadius ∧
      distanceRadius + factor * child.span ≤ factor * parent.span

/-- Genuine coefficient and stage payments place both actual child-cell endpoints in the original parent range. -/
theorem cell_refines (parent child : Sample expressions) (factor : Rational) (nonnegative : 0 ≤ factor)
    (variation : parent.Variation child factor) :
    (parent.cell (factor * parent.span)
      (Arithmetic.mul_nonneg_direct nonnegative parent.span_nonnegative)).lower ≤
      (child.cell (factor * child.span)
        (Arithmetic.mul_nonneg_direct nonnegative child.span_nonnegative)).lower ∧
    (child.cell (factor * child.span) (Arithmetic.mul_nonneg_direct nonnegative child.span_nonnegative)).upper ≤
      (parent.cell (factor * parent.span)
        (Arithmetic.mul_nonneg_direct nonnegative parent.span_nonnegative)).upper := by
  obtain ⟨floor, determinantVariation, rootRadius, curvatureVariation, rootBound, curvatureBound, distanceRadius,
    distanceNonnegative, bounds, contracts⟩ := variation
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ := bounds
  rewrite [parent.cell_eq, child.cell_eq]
  exact cell_refines_of_variation parent.values child.values parent.bracket child.bracket parent child
    parent.weight child.weight (factor * parent.span) (factor * child.span) distanceRadius floor
    determinantVariation rootRadius curvatureVariation rootBound curvatureBound parent.weight_nonnegative
    child.weight_nonnegative (Arithmetic.mul_nonneg_direct nonnegative parent.span_nonnegative)
    (Arithmetic.mul_nonneg_direct nonnegative child.span_nonnegative) distanceNonnegative
    a b c d e f g h i j k l m contracts

end Sample

namespace Bank

/-- Build the original ordered cell frontier once from saved samples and their radius-to-span factor. -/
@[expose] def cellsOf (factor : Rational) (nonnegative : 0 ≤ factor) :
    List (Sample expressions) → List (IntegrationCell (Sample expressions))
  | [] => []
  | sample :: rest => sample.cell (factor * sample.span)
      (Arithmetic.mul_nonneg_direct nonnegative sample.span_nonnegative) :: cellsOf factor nonnegative rest

/-- Every saved sample's signed reading lies in its actual original cell. -/
theorem cellsOf_contains (factor : Rational) (nonnegative : 0 ≤ factor) :
    ∀ {samples : List (Sample expressions)} {cell : IntegrationCell (Sample expressions)},
      cell ∈ cellsOf factor nonnegative samples →
      cell.lower ≤ cell.item.signed ∧ cell.item.signed ≤ cell.upper
  | [], _, member => nomatch member
  | sample :: rest, _, member => by
      rcases Membership.mem_cons.mp member with original | remaining
      · cases original
        rewrite [sample.cell_eq]
        have radiusNonnegative := Arithmetic.mul_nonneg_direct nonnegative sample.span_nonnegative
        change reading sample.values sample.bracket - factor * sample.span ≤ sample.signed ∧
          sample.signed ≤ reading sample.values sample.bracket + factor * sample.span
        rewrite [← sample.signed_original]
        constructor
        · apply Arithmetic.le_of_sub_nonneg_direct
          exact radiusNonnegative.trans_eq (by ring1)
        · apply Arithmetic.le_of_sub_nonneg_direct
          exact radiusNonnegative.trans_eq (by ring1)
      · exact cellsOf_contains factor nonnegative remaining

/-- The original cell frontier of an appended sample list appends its two original frontiers. -/
theorem cellsOf_append (factor : Rational) (nonnegative : 0 ≤ factor)
    (first last : List (Sample expressions)) :
    cellsOf factor nonnegative (first ++ last) =
      cellsOf factor nonnegative first ++ cellsOf factor nonnegative last := by
  induction first with
  | nil => rfl
  | cons sample rest hypothesis => exact congrArg (List.cons _) hypothesis

/-- The actual head cell contributes its saved physical weight times twice its radius. -/
theorem cellsOf_oscillation_cons (factor : Rational) (nonnegative : 0 ≤ factor) (sample : Sample expressions)
    (rest : List (Sample expressions)) :
    integralOscillation (cellsOf factor nonnegative (sample :: rest)) =
      sample.weight * (2 * (factor * sample.span)) + integralOscillation (cellsOf factor nonnegative rest) := by
  dsimp only [cellsOf, integralOscillation]
  rewrite [(sample.cell_original _ _).2, sample.cell_oscillation]
  rfl

/-- Pointwise bounds on the same saved sample occurrences apply to every actual original cell. -/
theorem cellsOf_bounds (factor : Rational) (nonnegative : 0 ≤ factor)
    (parent : IntegrationCell (Sample expressions)) :
    ∀ {samples : List (Sample expressions)},
      (∀ sample ∈ samples,
        parent.lower ≤ (sample.cell (factor * sample.span)
          (Arithmetic.mul_nonneg_direct nonnegative sample.span_nonnegative)).lower ∧
        (sample.cell (factor * sample.span)
          (Arithmetic.mul_nonneg_direct nonnegative sample.span_nonnegative)).upper ≤ parent.upper) →
      ∀ cell ∈ cellsOf factor nonnegative samples, parent.lower ≤ cell.lower ∧ cell.upper ≤ parent.upper
  | [], _, _, member => nomatch member
  | sample :: rest, bounds, _, member => by
      rcases Membership.mem_cons.mp member with original | remaining
      · cases original
        exact bounds sample List.mem_cons_self
      · exact cellsOf_bounds factor nonnegative parent
          (fun sample occurs => bounds sample (List.mem_cons_of_mem _ occurs)) _ remaining

end Bank

namespace Sample.Children

/-- Four actual child samples yield the original weight-conserving split from genuine local metric payments. -/
def split {parent : Sample expressions} (saved : parent.Children) (factor : Rational) (nonnegative : 0 ≤ factor)
    (variation : ∀ xHigh yHigh, parent.Variation (saved.get xHigh yHigh) factor) :
    Area.Split (parent.cell (factor * parent.span)
      (Arithmetic.mul_nonneg_direct nonnegative parent.span_nonnegative))
      (Bank.cellsOf factor nonnegative saved.samples) := by
  have ranges : ∀ sample ∈ saved.samples,
      (parent.cell (factor * parent.span)
      (Arithmetic.mul_nonneg_direct nonnegative parent.span_nonnegative)).lower ≤
        (sample.cell (factor * sample.span) (Arithmetic.mul_nonneg_direct nonnegative sample.span_nonnegative)).lower ∧
      (sample.cell (factor * sample.span) (Arithmetic.mul_nonneg_direct nonnegative sample.span_nonnegative)).upper ≤
        (parent.cell (factor * parent.span)
        (Arithmetic.mul_nonneg_direct nonnegative parent.span_nonnegative)).upper := by
    intro sample member
    rcases Membership.mem_cons.mp member with original | member
    · cases original
      exact parent.cell_refines _ factor nonnegative (variation false false)
    rcases Membership.mem_cons.mp member with original | member
    · cases original
      exact parent.cell_refines _ factor nonnegative (variation true false)
    rcases Membership.mem_cons.mp member with original | member
    · cases original
      exact parent.cell_refines _ factor nonnegative (variation false true)
    rcases Membership.mem_cons.mp member with original | member
    · cases original
      exact parent.cell_refines _ factor nonnegative (variation true true)
    · exact nomatch member
  refine ⟨{
    children := Bank.cellsOf factor nonnegative saved.samples
    weight_conserved := ?_
    lower_refines := fun cell member => (Bank.cellsOf_bounds factor nonnegative _ ranges cell member).1
    upper_refines := fun cell member => (Bank.cellsOf_bounds factor nonnegative _ ranges cell member).2
  }, rfl⟩
  simp only [Bank.cellsOf, Sample.Children.samples, Sample.cell_eq, Area.cell, integrationWeight]
  rewrite [saved.weight_eq, saved.weight_eq, saved.weight_eq, saved.weight_eq]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = parent.weight * (4 * (4 : Rational)⁻¹) := by ring1
    _ = parent.weight := by
      rewrite [show (4 : Rational) * (4 : Rational)⁻¹ = 1 by decide]
      ring1

/-- The actual four physical children halve the original parent's weighted cell oscillation. -/
theorem oscillation {parent : Sample expressions} (saved : parent.Children) (factor : Rational)
    (nonnegative : 0 ≤ factor) :
    integralOscillation (Bank.cellsOf factor nonnegative saved.samples) =
      (parent.weight * (2 * (factor * parent.span))) / 2 := by
  simp only [samples, Bank.cellsOf_oscillation_cons,
    show integralOscillation (Bank.cellsOf factor nonnegative ([] : List (Sample expressions))) = 0 from rfl]
  rewrite [saved.weight_eq, saved.weight_eq, saved.weight_eq, saved.weight_eq,
    saved.span_eq, saved.span_eq, saved.span_eq, saved.span_eq]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (parent.weight * (2 * (factor * parent.span))) * (4 * (4 : Rational)⁻¹) * (2 : Rational)⁻¹ := by ring1
    _ = _ := by
      rewrite [show (4 : Rational) * (4 : Rational)⁻¹ = 1 by decide]
      ring1

end Sample.Children

set_option genInjectivity false in
/-- Actual sample, cell, signed-sum and whole-enclosure caches at one finite physical mesh.

The factor scales each original physical span. The structure equations retain the
same original ordered sample and cell banks and both whole observations; no
source interpretation, refinement or desired integral comparison is a field.
-/
structure Bank (expressions : Connection.Expressions metric partials) (factor : Rational)
    (nonnegative : 0 ≤ factor) where
  /-- The exact original physical sample occurrences, including repetitions. -/
  samples : List (Sample expressions)
  /-- The actual retained original integration-cell frontier. -/
  cells : List (IntegrationCell (Sample expressions))
  /-- The exact saved cell frontier is the original construction on those same sample occurrences. -/
  cells_original : cells = Bank.cellsOf factor nonnegative samples
  /-- The retained whole two-sided enclosure without folding the cells again. -/
  bound : Interval
  /-- The saved whole enclosure is the original integral bound of the same cell frontier. -/
  bound_original : bound = integralBound cells
  /-- The retained signed weighted sum without folding its occurrences again. -/
  signed : Rational
  /-- The saved whole signed sum is the original weighted evaluation on the same cell frontier. -/
  signed_original : signed = weightedEvaluation Sample.signed cells

namespace Bank

variable {factor : Rational} {nonnegative : 0 ≤ factor}

/-- The original signed cell evaluation is the same explicit bounded sample sum. -/
private theorem cellsOf_signed_sumFin (factor : Rational) (nonnegative : 0 ≤ factor)
    (samples : List (Sample expressions)) :
    weightedEvaluation Sample.signed (cellsOf factor nonnegative samples) =
      Algebra.FiniteSum.Fin.sumFin (fun index : Fin samples.length =>
        (samples[index.val]'index.isLt).weight * (samples[index.val]'index.isLt).signed) := by
  induction samples with
  | nil => rfl
  | cons sample rest hypothesis =>
      rewrite [Algebra.FiniteSum.Fin.sumFin_succ]
      change (sample.cell _ _).weight * Sample.signed (sample.cell _ _).item +
        weightedEvaluation Sample.signed (cellsOf factor nonnegative rest) =
          sample.weight * sample.signed + _
      rewrite [(sample.cell_original _ _).1, (sample.cell_original _ _).2, hypothesis]
      rfl

/-- Read the same cached whole signed observation as the finite sum of its actual original sample occurrences.

The bank's retained signed and cell equations supply this exact readback;
no canonical observation or new whole fold is evaluated. Repeated samples
keep their bounded original positions, physical weights and signed readings.
-/
theorem signed_eq_sumFin (bank : Bank expressions factor nonnegative) :
    bank.signed = Algebra.FiniteSum.Fin.sumFin (fun index : Fin bank.samples.length =>
      (bank.samples[index.val]'index.isLt).weight * (bank.samples[index.val]'index.isLt).signed) := by
  have actual := bank.signed_original
  rewrite [bank.cells_original] at actual
  exact actual.trans (cellsOf_signed_sumFin factor nonnegative bank.samples)

/-- The same saved signed cache is the coordinate sum over its original sample word.

This is a readback through the original bounded-sum law. It evaluates no
new observation, changes no sample owner and retains repeated occurrences.
-/
theorem signed_eq_coordinateSum (bank : Bank expressions factor nonnegative) :
    bank.signed = Algebra.FiniteSum.Rational.Squares.coordinateSum
      (bank.samples.map (fun sample => sample.weight * sample.signed)) :=
  bank.signed_eq_sumFin.trans
    (Algebra.FiniteSum.Rational.Squares.coordinateSum_map_eq_sumFin bank.samples
      (fun sample => sample.weight * sample.signed)).symm

/-- The actual retained sample boxes have the same structural cell sum and bounded occurrence sum. -/
private theorem sample_boxes_sumFin (samples : List (Sample expressions)) (value : Rational.Box → Rational) :
    PreparedBoxPartitions.sumCells value (samples.map Sample.box) =
      Algebra.FiniteSum.Fin.sumFin (fun index : Fin samples.length => value (samples[index.val]'index.isLt).box) := by
  induction samples with
  | nil => rfl
  | cons sample rest retained =>
      rewrite [Algebra.FiniteSum.Fin.sumFin_succ]
      change value sample.box + PreparedBoxPartitions.sumCells value (rest.map Sample.box) = _
      exact congrArg (fun tail : Rational => value sample.box + tail) retained

/-- Read a cell sum over the same retained physical sample boxes at their original bounded coordinates.

The actual box projection keeps each sample's original position and physical
owner. Structural recursion proves the readback without rebuilding the boxes,
partition, samples or whole signed observation.
-/
theorem boxes_sumFin (bank : Bank expressions factor nonnegative) (value : Rational.Box → Rational) :
    PreparedBoxPartitions.sumCells value (bank.samples.map Sample.box) =
      Algebra.FiniteSum.Fin.sumFin (fun index : Fin bank.samples.length =>
        value (bank.samples[index.val]'index.isLt).box) :=
  sample_boxes_sumFin bank.samples value

/-- The actual cached signed whole observation has the genuine mass-times-energy bound of its original samples.

The signed cache and exact cell/sample equations supply the center. Its
original nonnegative physical weights and the finite weighted Cauchy law
derive this bound without a new whole observation or desired comparison.
-/
theorem signed_sq_le (bank : Bank expressions factor nonnegative) :
    bank.signed ^ 2 ≤
      Algebra.FiniteSum.Fin.sumFin (fun index : Fin bank.samples.length =>
        (bank.samples[index.val]'index.isLt).weight) *
      Algebra.FiniteSum.Fin.sumFin (fun index : Fin bank.samples.length =>
        (bank.samples[index.val]'index.isLt).weight * (bank.samples[index.val]'index.isLt).signed ^ 2) := by
  have paid := Algebra.FiniteSum.Rational.Squares.weighted_sum_sq_le
    (fun index : Fin bank.samples.length => (bank.samples[index.val]'index.isLt).weight)
    (fun index : Fin bank.samples.length => (bank.samples[index.val]'index.isLt).signed)
    (fun index => (bank.samples[index.val]'index.isLt).weight_nonnegative)
  exact (congrArg (fun value : Rational => value ^ 2) bank.signed_eq_sumFin).trans_le paid

/-- Adopt all supplied actual sample, cell, bound and signed-sum caches with their exact original equations. -/
@[expose] def ofCaches (factor : Rational) (nonnegative : 0 ≤ factor) (samples : List (Sample expressions))
    (cells : List (IntegrationCell (Sample expressions))) (cells_original : cells = cellsOf factor nonnegative samples)
    (bound : Interval) (bound_original : bound = integralBound cells) (signed : Rational)
    (signed_original : signed = weightedEvaluation Sample.signed cells) : Bank expressions factor nonnegative :=
  ⟨samples, cells, cells_original, bound, bound_original, signed, signed_original⟩

/-- Build each original cell and both whole observations once, retaining the supplied sample bank. -/
def ofSamples (factor : Rational) (nonnegative : 0 ≤ factor) (samples : List (Sample expressions)) :
    Bank expressions factor nonnegative :=
  let cells := cellsOf factor nonnegative samples
  let bound := integralBound cells
  let signed := weightedEvaluation Sample.signed cells
  ofCaches factor nonnegative samples cells rfl bound rfl signed rfl

/-- The computing constructor retains the same supplied ordered sample bank. -/
theorem ofSamples_original (factor : Rational) (nonnegative : 0 ≤ factor) (samples : List (Sample expressions)) :
    let saved := ofSamples factor nonnegative samples
    saved.samples = samples ∧ saved.bound = integralBound saved.cells ∧
      saved.signed = weightedEvaluation Sample.signed saved.cells := ⟨rfl, rfl, rfl⟩

/-- A structural dependent tuple of actual four-child caches for the same ordered parent sample occurrences. -/
@[expose] def Children : List (Sample expressions) → Type
  | [] => Unit
  | parent :: rest => parent.Children × Children rest

namespace Children

/-- Read the same retained child sample occurrences in parent order, without rebuilding any numeric chain. -/
@[expose] def samples : {parents : List (Sample expressions)} → Children parents → List (Sample expressions)
  | [], _ => []
  | _ :: _, saved => saved.1.samples ++ samples saved.2

/-- The actual child samples retain the exact original quarter-box order of their same parent occurrences.

The original child payloads supply their own box readbacks. Mapping their
retained ordered list exposes the original dyadic leaf list, without
constructing boxes, points, Values or any replacement child bank.
-/
theorem boxes : {parents : List (Sample expressions)} → (saved : Children parents) →
    saved.samples.map Sample.box = (parents.map Sample.box).flatMap (PreparedBoxPartitions.cells 1)
  | [], _ => rfl
  | parent :: rest, saved => by
      change (saved.1.samples ++ saved.2.samples).map Sample.box =
        PreparedBoxPartitions.cells 1 parent.box ++ (rest.map Sample.box).flatMap (PreparedBoxPartitions.cells 1)
      rewrite [Map.map_append, boxes saved.2]
      have head : saved.1.samples.map Sample.box = PreparedBoxPartitions.cells 1 parent.box := by
        change [(saved.1.get false false).box, (saved.1.get true false).box,
          (saved.1.get false true).box, (saved.1.get true true).box] = _
        rewrite [saved.1.box_original false false, saved.1.box_original true false,
          saved.1.box_original false true, saved.1.box_original true true]
        rfl
      exact congrArg (fun first => first ++ (rest.map Sample.box).flatMap (PreparedBoxPartitions.cells 1)) head

/-- Each original parent occurrence contributes exactly four actual retained child sample occurrences. -/
theorem samples_length : {parents : List (Sample expressions)} → (saved : Children parents) →
    saved.samples.length = 4 * parents.length
  | [], _ => rfl
  | _ :: rest, saved => by
      rewrite [samples, Append.length_append]
      change 4 + saved.2.samples.length = 4 * (rest.length + 1)
      rewrite [samples_length saved.2]
      omega0

/-- True local coefficient and bracket payments on each retained parent-to-child occurrence. -/
@[expose] def Paid (factor : Rational) :
    {parents : List (Sample expressions)} → Children parents → Prop
  | [], _ => True
  | parent :: _, saved =>
      (∀ xHigh yHigh, parent.Variation (saved.1.get xHigh yHigh) factor) ∧ Paid factor saved.2

/-- A pointwise mathematical property on each exact retained child occurrence. -/
@[expose] def All (predicate : Sample expressions → Prop) :
    {parents : List (Sample expressions)} → Children parents → Prop
  | [], _ => True
  | _ :: _, saved => (∀ xHigh yHigh, predicate (saved.1.get xHigh yHigh)) ∧ All predicate saved.2

/-- Each actual ordered child sample inherits the property of its original parent occurrence. -/
theorem all_samples (predicate : Sample expressions → Prop) :
    {parents : List (Sample expressions)} → (saved : Children parents) → saved.All predicate →
      ∀ sample ∈ saved.samples, predicate sample
  | [], _, _, _, member => nomatch member
  | _ :: _, saved, known, sample, member => by
      rcases Membership.mem_append.mp member with current | remaining
      · rcases Membership.mem_cons.mp current with original | current
        · cases original
          exact known.1 false false
        rcases Membership.mem_cons.mp current with original | current
        · cases original
          exact known.1 true false
        rcases Membership.mem_cons.mp current with original | current
        · cases original
          exact known.1 false true
        rcases Membership.mem_cons.mp current with original | current
        · cases original
          exact known.1 true true
        · exact nomatch current
      · exact all_samples predicate saved.2 known.2 sample remaining

/-- Construct actual original child caches at one supplied bracket stage from the same saved parent bank.

Each original parent supplies its already retained lower-corner point and
numeric chain to the first child. Cuts and the other three chains are built
once per original occurrence. The admission function concerns only genuine
corners of those same physical children.
-/
def ofSamples (stage : Nat) : (parents : List (Sample expressions)) →
    (∀ parent ∈ parents, ∀ xHigh yHigh : Bool, metric.Admitted
      ⟨(PreparedBoxPartitions.child parent.box xHigh yHigh).xLower,
        (PreparedBoxPartitions.child parent.box xHigh yHigh).yLower⟩) → Children parents
  | [], _ => ()
  | parent :: rest, admitted =>
      let cuts := PreparedBoxPartitions.Children.ofBox parent.box
      let cachedAdmission : ∀ xHigh yHigh : Bool, metric.Admitted
          ⟨(cuts.get xHigh yHigh).xLower, (cuts.get xHigh yHigh).yLower⟩ := fun xHigh yHigh => by
        rewrite [cuts.get_original]
        exact admitted parent List.mem_cons_self xHigh yHigh
      let children := Sample.Children.ofParent parent cuts stage cachedAdmission
      let remaining := ofSamples stage rest
        (fun candidate member => admitted candidate (List.mem_cons_of_mem parent member))
      (children, remaining)

/-- Genuine local child certificates apply to the actual once-constructed child caches and their stage readings. -/
theorem ofSamples_certified (factor : Rational) (stage : Nat) (parents : List (Sample expressions))
    (admitted : ∀ parent ∈ parents, ∀ xHigh yHigh : Bool, metric.Admitted
      ⟨(PreparedBoxPartitions.child parent.box xHigh yHigh).xLower,
        (PreparedBoxPartitions.child parent.box xHigh yHigh).yLower⟩)
    (predicate : Sample expressions → Prop)
    (certificate : ∀ parent ∈ parents, ∀ saved : parent.Children,
      (∀ xHigh yHigh, (saved.get xHigh yHigh).stage = stage) →
      ∀ xHigh yHigh, parent.Variation (saved.get xHigh yHigh) factor ∧ predicate (saved.get xHigh yHigh)) :
    let saved := ofSamples stage parents admitted
    saved.Paid factor ∧ saved.All predicate := by
  induction parents with
  | nil => exact ⟨True.intro, True.intro⟩
  | cons parent rest hypothesis =>
      let cuts := PreparedBoxPartitions.Children.ofBox parent.box
      let cachedAdmission : ∀ xHigh yHigh : Bool, metric.Admitted
          ⟨(cuts.get xHigh yHigh).xLower, (cuts.get xHigh yHigh).yLower⟩ := fun xHigh yHigh => by
        rewrite [cuts.get_original]
        exact admitted parent List.mem_cons_self xHigh yHigh
      let current := Sample.Children.ofParent parent cuts stage cachedAdmission
      have each := certificate parent List.mem_cons_self current
        (fun xHigh yHigh => Sample.Children.ofParent_stage parent cuts stage cachedAdmission xHigh yHigh)
      have remaining := hypothesis
        (fun candidate member => admitted candidate (List.mem_cons_of_mem parent member))
        (fun candidate member => certificate candidate (List.mem_cons_of_mem parent member))
      exact ⟨⟨fun xHigh yHigh => (each xHigh yHigh).1, remaining.1⟩,
        ⟨fun xHigh yHigh => (each xHigh yHigh).2, remaining.2⟩⟩

/-- Genuine metric payments derive original finite frontier refinement for the entire retained ordered child cache. -/
theorem refines (factor : Rational) (nonnegative : 0 ≤ factor) :
    {parents : List (Sample expressions)} → (saved : Children parents) → saved.Paid factor →
      IntegrationFrontierRefines (cellsOf factor nonnegative saved.samples) (cellsOf factor nonnegative parents)
  | [], _, _ => .refl _
  | parent :: rest, saved, paid => by
      have split := saved.1.split factor nonnegative paid.1
      have head := IntegrationFrontierRefines.split [] (cellsOf factor nonnegative saved.2.samples)
        (parent.cell (factor * parent.span)
          (Arithmetic.mul_nonneg_direct nonnegative parent.span_nonnegative)) split.val
      have tail := (refines factor nonnegative saved.2 paid.2).append_left
        [parent.cell (factor * parent.span)
          (Arithmetic.mul_nonneg_direct nonnegative parent.span_nonnegative)]
      change IntegrationFrontierRefines
        (cellsOf factor nonnegative (saved.1.samples ++ saved.2.samples)) _
      rewrite [cellsOf_append]
      rewrite [split.property] at head
      exact head.trans tail

/-- The original four-child physical weights and spans halve the whole saved finite oscillation. -/
theorem oscillation (factor : Rational) (nonnegative : 0 ≤ factor) :
    {parents : List (Sample expressions)} → (saved : Children parents) →
      integralOscillation (cellsOf factor nonnegative saved.samples) =
        integralOscillation (cellsOf factor nonnegative parents) / 2
  | [], _ => by
      change (0 : Rational) = 0 / 2
      decide
  | parent :: rest, saved => by
      change integralOscillation (cellsOf factor nonnegative (saved.1.samples ++ saved.2.samples)) = _
      rewrite [cellsOf_append, integralOscillation_append, saved.1.oscillation factor nonnegative,
        oscillation factor nonnegative saved.2, cellsOf_oscillation_cons]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

end Children

/-- Retain both original banks and their genuinely derived finite frontier refinement. -/
abbrev Refinement (bank : Bank expressions factor nonnegative) :=
  {pair : Bank expressions factor nonnegative × Bank expressions factor nonnegative //
    pair.1 = bank ∧ IntegrationFrontierRefines pair.2.cells pair.1.cells}

/-- Refine the same original bank using its supplied actual child cache and true metric/bracket payments.

The new frontier and both new whole observations are constructed once. The
result retains the original bank itself alongside the new bank; all local
splits and the complete refinement are derived internally from the genuine
physical weight identities and coefficient bounds.
-/
def refine (bank : Bank expressions factor nonnegative) (children : Children bank.samples)
    (paid : children.Paid factor) : Refinement bank :=
  let next := ofSamples factor nonnegative children.samples
  ⟨(bank, next), rfl, by
    change IntegrationFrontierRefines (cellsOf factor nonnegative children.samples) bank.cells
    rewrite [bank.cells_original]
    exact children.refines factor nonnegative paid⟩

/-- The actual refinement keeps the exact input bank and adopts those same supplied child sample occurrences. -/
theorem refine_original (bank : Bank expressions factor nonnegative) (children : Children bank.samples)
    (paid : children.Paid factor) :
    (refine bank children paid).val.1 = bank ∧ (refine bank children paid).val.2.samples = children.samples :=
  ⟨rfl, rfl⟩

/-- The internally constructed next frontier refines the same original input bank's cells. -/
theorem refine_refines (bank : Bank expressions factor nonnegative) (children : Children bank.samples)
    (paid : children.Paid factor) : IntegrationFrontierRefines (refine bank children paid).val.2.cells bank.cells := by
  have derived := (refine bank children paid).property.2
  rewrite [(refine_original bank children paid).1] at derived
  exact derived

/-- The saved whole enclosure width halves after the genuine original four-child refinement. -/
theorem refine_width (bank : Bank expressions factor nonnegative) (children : Children bank.samples)
    (paid : children.Paid factor) :
    (refine bank children paid).val.2.bound.width = bank.bound.width / 2 := by
  rewrite [((refine bank children paid).val.2).bound_original, bank.bound_original,
    integralBound_width, integralBound_width, ((refine bank children paid).val.2).cells_original,
    bank.cells_original, (refine_original bank children paid).2]
  exact children.oscillation factor nonnegative

/-- The same retained signed observation is enclosed by both saved weighted endpoint sums. -/
theorem signed_contains (bank : Bank expressions factor nonnegative) : bank.bound.Contains bank.signed := by
  rewrite [bank.bound_original, bank.signed_original]
  apply weightedEvaluation_mem_integralBound Sample.signed
  intro cell member
  rewrite [bank.cells_original] at member
  exact cellsOf_contains factor nonnegative member

/-- Actual finite frontier refinement compares the two retained whole bounds without recomputing either fold. -/
theorem bound_refines {first last : Bank expressions factor nonnegative}
    (refines : IntegrationFrontierRefines last.cells first.cells) : Interval.Refines last.bound first.bound := by
  rewrite [first.bound_original, last.bound_original]
  exact refines.integralBound_refines

/-- Two actual later signed sums differ by at most the same saved earlier enclosure width.

Both original later frontiers refine the supplied earlier frontier. Their
retained signed sums lie in those actual finite enclosures, so the conclusion
uses the original earlier bound and preserves all three banks and folds.
-/
theorem signed_difference_le (earlier first last : Bank expressions factor nonnegative)
    (firstRefines : IntegrationFrontierRefines first.cells earlier.cells)
    (lastRefines : IntegrationFrontierRefines last.cells earlier.cells) :
    first.signed - last.signed ≤ earlier.bound.width ∧ last.signed - first.signed ≤ earlier.bound.width :=
  Interval.pairwise_difference_le
    ((bound_refines firstRefines).contains first.signed_contains)
    ((bound_refines lastRefines).contains last.signed_contains)

end Bank

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area
