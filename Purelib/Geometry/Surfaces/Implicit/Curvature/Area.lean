module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Enclosure.Polynomial
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary.Signed
public import Purelib.Integration.Cell.Basic
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Retained signed curvature area bounds on an original tagged patch -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (Observation Sample)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Integration (IntegrationCell integralBound weightedEvaluation weightedEvaluation_mem_integralBound)

namespace PolynomialJet

variable {equation : Sparse Rational 3} {ambient : Space.Box} {first : DerivativeRanges equation ambient}

/-- Read the original normalized curvature coefficient from the retained polynomial derivatives. -/
public def fullTurnValue (jet : PolynomialJet first) (normal : Fin 3) (grid : QuarterPeriod.Quadrature)
    (point : Fin 3 → Rational) : Rational :=
  let value := gradient first normal point
  gaussian value (jet.hessian normal point) * grid.density (Graph.gram (Graph.slope value)).determinant /
    grid.fullTurnDenominator

/-- The normalized reading uses the original Gaussian scalar and its original metric determinant. -/
public theorem fullTurnValue_formula (jet : PolynomialJet first) (normal : Fin 3)
    (grid : QuarterPeriod.Quadrature) (point : Fin 3 → Rational) :
    let value := gradient first normal point
    jet.fullTurnValue normal grid point =
      gaussian value (jet.hessian normal point) * grid.density (Graph.gram (Graph.slope value)).determinant /
        grid.fullTurnDenominator :=
  (rfl)

/-- The ambient enclosure of the same original equation does not change the polynomial observation. -/
public theorem fullTurnValue_eq {localBox : Space.Box} {localFirst : DerivativeRanges equation localBox}
    (original : PolynomialJet first) (localJet : PolynomialJet localFirst) (normal : Fin 3)
    (grid : QuarterPeriod.Quadrature) (point : Fin 3 → Rational) :
    original.fullTurnValue normal grid point = localJet.fullTurnValue normal grid point := by
  have gradients := (gradient_original first normal point).trans (gradient_original localFirst normal point).symm
  have hessians := (original.hessian_original normal point).trans (localJet.hessian_original normal point).symm
  unfold fullTurnValue
  rw [gradients, hessians]

/-- Evaluate the original source jet at the retained lifted points of the planar parameter chart. -/
public def fullTurnSource (jet : PolynomialJet first) (normal : Fin 3) (grid : QuarterPeriod.Quadrature)
    (lift : Canonical → Fin 3 → Rational) : Canonical → Rational :=
  fun parameter => jet.fullTurnValue normal grid (lift parameter)

/-- Reading the parameter source uses the same retained ambient polynomial jet at its lifted point. -/
public theorem fullTurnSource_eval (jet : PolynomialJet first) (normal : Fin 3) (grid : QuarterPeriod.Quadrature)
    (lift : Canonical → Fin 3 → Rational) (tag : Canonical) :
    jet.fullTurnSource normal grid lift tag = jet.fullTurnValue normal grid (lift tag) := (rfl)

/-- Pay an original cached lifted tag with its actual local curvature interval for the same polynomial.

The two derivative caches refer to the same original polynomial and normal
axis. The lifted tag must lie in the local ambient box. The interval is
computed by the existing signed period observation of that local jet.
-/
public def sampleRange {localBox : Space.Box} {localFirst : DerivativeRanges equation localBox}
    (original : PolynomialJet first) (normal : Fin 3) (grid : QuarterPeriod.Quadrature)
    (lift : Canonical → Fin 3 → Rational) (sample : Sample (original.fullTurnSource normal grid lift))
    (localJet : PolynomialJet localFirst)
    (saved : CurvatureEnclosure (gradientBounds localFirst normal) (localJet.hessianBounds normal))
    (inside : localBox.Contains (lift sample.tag.point)) : {range : Bounds // range.Contains sample.value} :=
  let range := localJet.fullTurnReadRange normal saved grid
  ⟨range.val, by
    rw [sample.value_eq, original.fullTurnSource_eval]
    rw [original.fullTurnValue_eq localJet]
    exact range.property (lift sample.tag.point) inside⟩

/-- Compute a signed magnitude ceiling from an original whole-box curvature enclosure. -/
public def fullTurnMagnitude (jet : PolynomialJet first) (normal : Fin 3) (grid : QuarterPeriod.Quadrature)
    (saved : CurvatureEnclosure (gradientBounds first normal) (jet.hessianBounds normal)) :
    {ceiling : Rational // 0 ≤ ceiling ∧ ∀ point, ambient.Contains point →
      -ceiling ≤ jet.fullTurnValue normal grid point ∧ jet.fullTurnValue normal grid point ≤ ceiling} := by
  let range := jet.fullTurnReadRange normal saved grid
  let magnitude := max 0 (max (-range.val.lower) range.val.upper)
  refine ⟨magnitude, Basic.le_max_left _ _, ?_⟩
  intro point inside
  have value : range.val.Contains (jet.fullTurnValue normal grid point) := range.property point inside
  have first : -range.val.lower ≤ magnitude := (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  have last : range.val.upper ≤ magnitude := (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)
  have lower := Arithmetic.neg_le_neg_direct first
  rw [show -(-range.val.lower) = range.val.lower by ring1] at lower
  exact ⟨lower.trans value.1, value.2.trans last⟩

end PolynomialJet

namespace CurvatureArea

variable {source : Canonical → Rational} {root : Box} {mesh : Mesh root}

/-- A resolved original tag has a signed interval containing its cached original coefficient. -/
public abbrev Resolved (sample : Sample source) := {range : Bounds // range.Contains sample.value}

/-- Attach the paid signed interval to the same original sample and area. -/
private def integrationCell (sample : Sample source) (paid : Resolved sample) : IntegrationCell (Sample source) :=
  ⟨sample, sample.weight, sample.weight_eq.symm ▸ Box.Content.boxContent_nonneg sample.box,
    paid.val.lower, paid.val.upper, paid.val.valid⟩

/-- Construct integration cells in the actual retained clear sample order. -/
private def cellsOf : (samples : List (Sample source)) →
    (∀ sample ∈ samples, Resolved sample) → List (IntegrationCell (Sample source))
  | [], _ => []
  | first :: rest, pay => integrationCell first (pay first List.mem_cons_self) ::
      cellsOf rest (fun sample member => pay sample (List.mem_cons_of_mem first member))

/-- The resolved area bank retains exactly its original clear sample payloads. -/
private theorem cellsOf_items : ∀ (samples : List (Sample source)) (pay : ∀ sample ∈ samples, Resolved sample),
    (cellsOf samples pay).map IntegrationCell.item = samples
  | [], _ => rfl
  | sample :: rest, pay => congrArg (List.cons sample)
      (cellsOf_items rest (fun candidate member => pay candidate (List.mem_cons_of_mem sample member)))

/-- Every retained integration cell uses the same original weight and contains its sampled value. -/
private theorem cellsOf_readbacks : ∀ (samples : List (Sample source)) (pay : ∀ sample ∈ samples, Resolved sample)
    (cell : IntegrationCell (Sample source)), cell ∈ cellsOf samples pay →
      cell.weight = cell.item.weight ∧ cell.lower ≤ cell.item.value ∧ cell.item.value ≤ cell.upper
  | [], _, _, member => nomatch member
  | sample :: rest, pay, cell, member => by
    rcases Purelib.Data.List.Membership.mem_cons.mp member with equal | remaining
    · cases equal
      exact ⟨rfl, (pay sample List.mem_cons_self).property⟩
    · exact cellsOf_readbacks rest (fun item belongs => pay item (List.mem_cons_of_mem sample belongs))
        cell remaining

/-- The actual weighted integration-cell reading is the original signed clear-sample fold. -/
private theorem cellsOf_total : ∀ (samples : List (Sample source)) (pay : ∀ sample ∈ samples, Resolved sample),
    weightedEvaluation Sample.value (cellsOf samples pay) = (samples.map Sample.weighted).sum
  | [], _ => rfl
  | sample :: rest, pay => by
    let next := fun item belongs => pay item (List.mem_cons_of_mem sample belongs)
    change sample.weight * sample.value + weightedEvaluation Sample.value (cellsOf rest next) =
      sample.value * sample.weight + (rest.map Sample.weighted).sum
    rw [cellsOf_total rest next, Fraction.Field.mul_comm sample.weight sample.value]

/-- The actual area paid for the omitted parameter cells by the independently enlarged cover. -/
public def coverArea (cover : List Box) (margin : Rational) (nonnegative : 0 ≤ margin) : Rational :=
  (cover.map fun candidate => Box.Content.boxContent (candidate.enlarge margin nonnegative)).sum

/-- Every retained covered parameter box contributes a nonnegative area. -/
private theorem coverArea_nonnegative (cover : List Box) (margin : Rational) (nonnegative : 0 ≤ margin) :
    0 ≤ coverArea cover margin nonnegative := by
  induction cover with
  | nil => exact le_rfl
  | cons candidate remaining tail =>
    change 0 ≤ Box.Content.boxContent (candidate.enlarge margin nonnegative) + coverArea remaining margin nonnegative
    exact (by decide +kernel : (0 : Rational) = 0 + 0).trans_le
      (Arithmetic.add_le_add_direct (Box.Content.boxContent_nonneg _) tail)

/-- Expand one resolved signed interval by the independently paid omitted magnitude. -/
private def pad (range : Interval) (allowance : Rational) (nonnegative : 0 ≤ allowance) : Interval :=
  ⟨range.lower - allowance, range.upper + allowance, by
    have lower := Arithmetic.sub_le_sub_left_direct nonnegative range.lower
    have upper := Arithmetic.add_le_add_direct range.valid nonnegative
    rw [show range.lower - 0 = range.lower by ring1] at lower
    rw [show range.lower + 0 = range.lower by ring1] at upper
    exact lower.trans upper⟩

/-- A signed omitted term bounded by the same allowance fits in the padded enclosure. -/
private theorem pad_contains (range : Interval) {allowance clear omitted : Rational}
    (nonnegative : 0 ≤ allowance) (covered : range.Contains clear)
    (remainder : -allowance ≤ omitted ∧ omitted ≤ allowance) :
    (pad range allowance nonnegative).Contains (omitted + clear) := by
  constructor
  · change range.lower - allowance ≤ omitted + clear
    calc
      _ = -allowance + range.lower := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct remainder.1 covered.1
  · change omitted + clear ≤ range.upper + allowance
    exact (Arithmetic.add_le_add_direct remainder.2 covered.2).trans_eq (by ring1)

set_option genInjectivity false in
/-- The specification equalities and weight laws retained by a `ResolvedBank`. -/
public structure ResolvedBankLaws (original : Observation mesh source) (cover : List Box)
    (partition : List (Sample source) × List (Sample source))
    (cells : List (IntegrationCell (Sample source))) (value : Rational) (bound : Interval) : Prop where
  /-- The two retained words are the actual original cover partition. -/
  partition_eq : partition = original.partitionCover id cover
  /-- The integration cells retain the actual clear sample payloads. -/
  cells_eq : cells.map IntegrationCell.item = partition.2
  /-- Each resolved cell uses its original sample content as its integration weight. -/
  cells_weight : ∀ cell ∈ cells, cell.weight = cell.item.weight
  /-- The resolved reading uses the retained clear cells. -/
  value_eq : value = weightedEvaluation Sample.value cells
  /-- The same reading is the actual signed fold of the original clear sample word. -/
  value_word_eq : value = (partition.2.map Sample.weighted).sum
  /-- The resolved interval is the exact weighted endpoint fold. -/
  bound_eq : bound = integralBound cells

set_option genInjectivity false in
/-- Retained clear-cell partition, integration cells and resolved signed reading for one cover. -/
public structure ResolvedBank (original : Observation mesh source) (cover : List Box) where
  /-- The original covered and clear sample words in original order. -/
  partition : List (Sample source) × List (Sample source)
  /-- The original cleared cells with their actual ranges and weights. -/
  cells : List (IntegrationCell (Sample source))
  /-- The original resolved signed sample fold. -/
  value : Rational
  /-- The interval determined from the original clear weights and signed endpoint readings. -/
  bound : Interval
  /-- The retained specification equalities and weight laws for the resolved bank. -/
  laws : ResolvedBankLaws original cover partition cells value bound

namespace ResolvedBank

/-- The two retained words are the actual original cover partition. -/
public theorem partition_eq {original : Observation mesh source} {cover : List Box}
    (s : ResolvedBank original cover) : s.partition = original.partitionCover id cover :=
  s.laws.partition_eq

/-- The integration cells retain the actual clear sample payloads. -/
public theorem cells_eq {original : Observation mesh source} {cover : List Box}
    (s : ResolvedBank original cover) : s.cells.map IntegrationCell.item = s.partition.2 :=
  s.laws.cells_eq

/-- Each resolved cell uses its original sample content as its integration weight. -/
public theorem cells_weight {original : Observation mesh source} {cover : List Box}
    (s : ResolvedBank original cover) (cell : IntegrationCell (Sample source)) (member : cell ∈ s.cells) :
    cell.weight = cell.item.weight :=
  s.laws.cells_weight cell member

/-- The resolved reading uses the retained clear cells. -/
public theorem value_eq {original : Observation mesh source} {cover : List Box}
    (s : ResolvedBank original cover) : s.value = weightedEvaluation Sample.value s.cells :=
  s.laws.value_eq

/-- The same reading is the actual signed fold of the original clear sample word. -/
public theorem value_word_eq {original : Observation mesh source} {cover : List Box}
    (s : ResolvedBank original cover) : s.value = (s.partition.2.map Sample.weighted).sum :=
  s.laws.value_word_eq

/-- The resolved interval is the exact weighted endpoint fold. -/
public theorem bound_eq {original : Observation mesh source} {cover : List Box}
    (s : ResolvedBank original cover) : s.bound = integralBound s.cells :=
  s.laws.bound_eq

end ResolvedBank

set_option genInjectivity false in
/-- A signed area enclosure derived from one original tagged observation and its independently paid boundary cover.

The clear cells retain the original signed readings and weights. The cover
supplies the remaining area separately. The enclosing interval contains
the same complete observation, including its bounded omitted contribution.
-/
public structure Bank (original : Observation mesh source) (cover : List Box)
    (margin ceiling : Rational) (marginNonnegative : 0 ≤ margin) where
  /-- The retained clear-cell partition, integration cells and resolved signed reading. -/
  resolved : ResolvedBank original cover
  /-- The retained geometric upper bound on the original unresolved parameter area. -/
  boundaryArea : Rational
  /-- The boundary area is the exact same enlarged original cover area. -/
  boundaryArea_eq : boundaryArea = coverArea cover margin marginNonnegative
  /-- The independently covered parameter area pays the actual original omitted weights. -/
  boundaryArea_bound : (resolved.partition.1.map Sample.weight).sum ≤ boundaryArea
  /-- The actual omitted signed observation has magnitude at most the paid density times area. -/
  boundary_bound : -(boundaryArea * ceiling) ≤ original.total - resolved.value ∧
    original.total - resolved.value ≤ boundaryArea * ceiling
  /-- The original resolved interval expanded by the actual paid omitted magnitude. -/
  bound : Interval
  /-- The omitted magnitude shifts the exact resolved lower endpoint down. -/
  bound_lower : bound.lower = resolved.bound.lower - boundaryArea * ceiling
  /-- The omitted magnitude shifts the exact resolved upper endpoint up. -/
  bound_upper : bound.upper = resolved.bound.upper + boundaryArea * ceiling
  /-- The bound encloses the complete original signed tagged observation. -/
  contains : bound.Contains original.total

/-- Compute an actual signed area enclosure from the original tag partition and an independent cover.

The clear ranges come from the caller's original cell-specific derivative
admissions via `PolynomialJet.sampleRange`. Fineness pays the selected
omitted area through the existing boundary cover. A separate coefficient
ceiling is only required on the omitted original samples.
-/
public def ofCover (original : Observation mesh source) (cover : List Box) (margin ceiling : Rational)
    (marginNonnegative : 0 ≤ margin) (ceilingNonnegative : 0 ≤ ceiling) (fine : mesh.Fine (margin ^ 2))
    (clear : ∀ sample ∈ (original.partitionCover id cover).2, Resolved sample)
    (covered : ∀ sample ∈ original.boundarySamples cover, -ceiling ≤ sample.value ∧ sample.value ≤ ceiling) :
    Bank original cover margin ceiling marginNonnegative := by
  let partition := original.partitionCover id cover
  let cells := cellsOf partition.2 clear
  let resolved := weightedEvaluation Sample.value cells
  let resolvedBound := integralBound cells
  let area := coverArea cover margin marginNonnegative
  let allowance := area * ceiling
  have areaNonnegative := coverArea_nonnegative cover margin marginNonnegative
  have allowanceNonnegative := Arithmetic.mul_nonneg_direct areaNonnegative ceilingNonnegative
  have selected : partition.1 = original.boundarySamples cover := by
    change (original.partitionCover id cover).1 = original.boundarySamples cover
    rw [original.partitionCover_original]
    rfl
  have areaPaid : (partition.1.map Sample.weight).sum ≤ area := by
    rw [selected]
    exact original.boundarySamples_cover_le cover marginNonnegative fine
  have boundary := original.boundarySamples_weighted_cover_bounds cover marginNonnegative
    ceilingNonnegative fine covered
  have actual : (partition.1.map Sample.weighted).sum + resolved = original.total := by
    change (partition.1.map Sample.weighted).sum + weightedEvaluation Sample.value (cellsOf partition.2 clear) = _
    rw [cellsOf_total partition.2 clear]
    exact original.partitionCover_total id cover
  have remainder : original.total - resolved = (original.boundarySamples cover |>.map Sample.weighted).sum := by
    rw [← actual, selected]
    ring1
  have clearInside : resolvedBound.Contains resolved :=
    weightedEvaluation_mem_integralBound Sample.value
      (fun cell member => (cellsOf_readbacks partition.2 clear cell member).2)
  let resolvedBank : ResolvedBank original cover :=
    { partition := partition
      cells := cells
      value := resolved
      bound := resolvedBound
      laws :=
        { partition_eq := rfl
          cells_eq := cellsOf_items partition.2 clear
          cells_weight := fun cell member => (cellsOf_readbacks partition.2 clear cell member).1
          value_eq := rfl
          value_word_eq := cellsOf_total partition.2 clear
          bound_eq := rfl } }
  refine {
    resolved := resolvedBank
    boundaryArea := area
    boundaryArea_eq := rfl
    boundaryArea_bound := areaPaid
    boundary_bound := ?_
    bound := pad resolvedBound allowance allowanceNonnegative
    bound_lower := rfl
    bound_upper := rfl
    contains := ?_ }
  · rw [remainder]
    exact boundary
  · rw [← actual, selected]
    exact pad_contains resolvedBound allowanceNonnegative clearInside boundary

namespace Bank

/-- The exact full area enclosure width is the original resolved width plus both boundary allowances. -/
public theorem width_eq {original : Observation mesh source} {cover : List Box} {margin ceiling : Rational}
    {marginNonnegative : 0 ≤ margin} (saved : Bank original cover margin ceiling marginNonnegative) :
    saved.bound.width = saved.resolved.bound.width + 2 * (saved.boundaryArea * ceiling) := by
  change saved.bound.upper - saved.bound.lower = saved.resolved.bound.width + 2 * (saved.boundaryArea * ceiling)
  rw [saved.bound_lower, saved.bound_upper]
  change _ = (saved.resolved.bound.upper - saved.resolved.bound.lower) + 2 * (saved.boundaryArea * ceiling)
  ring1

/-- The original resolved signed reading differs from the full reading by at most the squared boundary allowance. -/
public theorem boundary_squared_error {original : Observation mesh source} {cover : List Box}
    {margin ceiling : Rational} {marginNonnegative : 0 ≤ margin}
    (saved : Bank original cover margin ceiling marginNonnegative) :
    (original.total - saved.resolved.value) ^ 2 ≤ (saved.boundaryArea * ceiling) ^ 2 := by
  have lower := Arithmetic.neg_le_neg_direct saved.boundary_bound.1
  rw [show -(-(saved.boundaryArea * ceiling)) = saved.boundaryArea * ceiling by ring1] at lower
  have magnitude : Fraction.abs (original.total - saved.resolved.value) ≤ saved.boundaryArea * ceiling :=
    Basic.max_le saved.boundary_bound.2 lower
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) magnitude 2
  rw [Bounds.Abs.abs_sq_direct] at squared
  exact squared

/-- A squared allowance on the retained width pays the difference from another enclosed reading. -/
public theorem squared_payment {original : Observation mesh source} {cover : List Box} {margin ceiling : Rational}
    {marginNonnegative : 0 ≤ margin} (saved : Bank original cover margin ceiling marginNonnegative)
    {other targetSq : Rational} (inside : saved.bound.Contains other) (payment : saved.bound.width ^ 2 ≤ targetSq) :
    (original.total - other) ^ 2 ≤ targetSq := by
  have differences := Interval.pairwise_difference_le saved.contains inside
  have reversed : -(original.total - other) = other - original.total := by ring1
  have magnitude : Fraction.abs (original.total - other) ≤ saved.bound.width :=
    Basic.max_le differences.1 (reversed.trans_le differences.2)
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) magnitude 2
  rw [Bounds.Abs.abs_sq_direct] at squared
  exact squared.trans payment

end Bank

end CurvatureArea

end Purelib.Geometry.Surfaces.Implicit
