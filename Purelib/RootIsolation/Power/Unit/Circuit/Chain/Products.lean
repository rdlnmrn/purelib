module

public import Purelib.RootIsolation.Power.Unit.Circuit.Chain
public import Purelib.RootIsolation.Power.Unit.Circuit.Point
public import Purelib.RootIsolation.Progressive.Power.Unit.Move.Path.Products
public import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation
import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.RootIsolation.Power.Unit.Radius
import Purelib.RootIsolation.Power.Unit.Circuit.Join
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order

/-!
# Original product payments at each unit-circuit move

The original cons spine retains each displayed quarter step or exact stationary
join. These are proof-only readbacks of that same chain. Its actual endpoints
pay the stronger product-comparison bound without adding a runtime dispatcher
or replacing any stationary move by an identity path.
-/

public section

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

/-- An original displayed quarter step or original equal-value stationary join. -/
@[expose] def ProductStep (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (source target : UnitVertex) : Prop :=
  (∃ quarter position,
    source.value = Point.unitCircuitPoint quarter degree degreeTwo position ∧
      target.value = Point.unitCircuitPoint quarter degree degreeTwo (position + 1)) ∨
    source.value = target.value

/-- Original product-step readbacks in the exact cons order of a retained unit chain. -/
@[expose] def ProductPayments {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {source target : UnitVertex} → UnitChain degree degreeTwo source target → Prop
  | _, _, .nil _ => True
  | source, _, .cons (middle := middle) _ remaining =>
    ProductStep degree degreeTwo source middle ∧ ProductPayments remaining

namespace ProductStep

/-- Every original quarter step or stationary join pays the original product-comparison displacement bound. -/
theorem paid {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source target : UnitVertex}
    (step : ProductStep degree degreeTwo source target) :
    normSq (target.value - source.value) <
      Radius.unitRobustRadius source.unit degree degreeTwo ^ 2 / (512 * 128 * 4) := by
  rcases step with ⟨quarter, position, sourceEq, targetEq⟩ | same
  · have compare (first last : Canonical) (firstUnit : normSq first = 1)
        (firstEq : first = Point.unitCircuitPoint quarter degree degreeTwo position)
        (lastEq : last = Point.unitCircuitPoint quarter degree degreeTwo (position + 1)) :
        normSq (last - first) < Radius.unitRobustRadius firstUnit degree degreeTwo ^ 2 / (512 * 128 * 4) := by
      cases firstEq
      cases lastEq
      rewrite [Gaussian.Norm.Bounds.normSq_sub_symm]
      exact Point.unitCircuitSubdivision_radius_sq quarter degree degreeTwo position
    exact compare source.value target.value source.unit sourceEq targetEq
  · have difference : target.value - source.value = 0 :=
      (congrArg (fun value => target.value - value) same).trans (Gaussian.Basic.sub_self target.value)
    have zero : normSq (target.value - source.value) = 0 :=
      (congrArg normSq difference).trans Gaussian.Norm.Basic.normSq_zero
    have radiusPositive := Radius.unitRobustRadius_pos source.unit degree degreeTwo
    have denominatorPositive : (0 : Rat.Fraction.Rational) < 512 * 128 * 4 :=
      Arithmetic.mul_pos_direct
        (Arithmetic.mul_pos_direct
          (natCast_pos_direct (n := 512) (by decide))
          (natCast_pos_direct (n := 128) (by decide))) (by decide)
    exact zero.trans_lt (Field.div_pos_direct
      (Arithmetic.pow_pos_direct radiusPositive 2) denominatorPositive)

end ProductStep

namespace ProductPayments

/-- Endpoint equality transports the same original product-step readbacks. -/
theorem castFinish {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {source first last : UnitVertex} (same : first = last)
    (chain : UnitChain degree degreeTwo source first) (payments : ProductPayments chain) :
    ProductPayments (chain.castFinish same) := by
  cases same
  exact payments

/-- Appending actual chains appends their product payments without dropping a cons occurrence. -/
theorem append {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {source middle target : UnitVertex}
      (first : UnitChain degree degreeTwo source middle) (last : UnitChain degree degreeTwo middle target),
      ProductPayments first → ProductPayments last → ProductPayments (first.append last)
  | _, _, _, .nil _, _, _, lastPaid => lastPaid
  | _, _, _, .cons _small remaining, last, firstPaid, lastPaid =>
    ⟨firstPaid.1, append remaining last firstPaid.2 lastPaid⟩

/-- The original equal-value chain retains its one stationary product payment. -/
theorem equalValue {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {first last : UnitVertex} (same : first.value = last.value) :
    ProductPayments (UnitChain.equalValue (degree := degree) (degreeAtLeastTwo := degreeTwo) same) :=
  ⟨Or.inr same, True.intro⟩

end ProductPayments

-- Keep conversion at the saved circuit and vertex names; unfold only the current cons.
attribute [local irreducible] unitQuarterChainFrom unitQuarterChain unitCircuitChain
  Vertex.unitCircuitVertex Point.unitCircuitPoint Subdivision.unitCircuitStepCount

/-- Every move in the original quarter suffix retains its actual quarter and clock position. -/
theorem unitQuarterChainFrom_productPayments (quarter : UnitCircuitQuarter)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) (start : Nat) :
    ∀ count, ProductPayments (unitQuarterChainFrom quarter degree degreeTwo start count)
  | 0 => by
    unfold unitQuarterChainFrom
    exact True.intro
  | count + 1 => by
    unfold unitQuarterChainFrom
    apply ProductPayments.castFinish
    exact ⟨Or.inl ⟨quarter, start, by unfold Vertex.unitCircuitVertex; rfl,
      by unfold Vertex.unitCircuitVertex; rfl⟩,
      unitQuarterChainFrom_productPayments quarter degree degreeTwo (start + 1) count⟩

/-- The zero-start endpoint cast preserves the original suffix payments at a saved count. -/
private theorem quarterZeroPayments (quarter : UnitCircuitQuarter)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) (count : Nat) :
    ProductPayments (UnitChain.castFinish
      (congrArg (Vertex.unitCircuitVertex quarter degree degreeTwo) (Nat.zero_add count))
      (unitQuarterChainFrom quarter degree degreeTwo 0 count)) :=
  @ProductPayments.castFinish degree degreeTwo
    (Vertex.unitCircuitVertex quarter degree degreeTwo 0)
    (Vertex.unitCircuitVertex quarter degree degreeTwo (0 + count))
    (Vertex.unitCircuitVertex quarter degree degreeTwo count)
    (congrArg (Vertex.unitCircuitVertex quarter degree degreeTwo) (Nat.zero_add count))
    (unitQuarterChainFrom quarter degree degreeTwo 0 count)
    (unitQuarterChainFrom_productPayments quarter degree degreeTwo 0 count)

/-- The original full quarter chain retains every displayed product-step clock. -/
theorem unitQuarterChain_productPayments (quarter : UnitCircuitQuarter)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) :
    ProductPayments (unitQuarterChain quarter degree degreeTwo) := by
  unfold unitQuarterChain
  exact quarterZeroPayments quarter degree degreeTwo _

/-- The original closed unit circuit retains all quarter payments and all four stationary joins. -/
theorem unitCircuitChain_productPayments (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) :
    ProductPayments (unitCircuitChain degree degreeTwo) := by
  have firstJoin : ProductPayments (unitCircuitFirstSecondJoin degree degreeTwo) :=
    by
      unfold unitCircuitFirstSecondJoin Vertex.unitCircuitVertex
      exact ProductPayments.equalValue (Join.unitCircuitQuarters_join degree degreeTwo).1
  have secondJoin : ProductPayments (unitCircuitSecondThirdJoin degree degreeTwo) :=
    by
      unfold unitCircuitSecondThirdJoin Vertex.unitCircuitVertex
      exact ProductPayments.equalValue (Join.unitCircuitQuarters_join degree degreeTwo).2.1
  have thirdJoin : ProductPayments (unitCircuitThirdFourthJoin degree degreeTwo) :=
    by
      unfold unitCircuitThirdFourthJoin Vertex.unitCircuitVertex
      exact ProductPayments.equalValue (Join.unitCircuitQuarters_join degree degreeTwo).2.2.1
  have lastJoin : ProductPayments (unitCircuitFourthFirstJoin degree degreeTwo) :=
    by
      unfold unitCircuitFourthFirstJoin Vertex.unitCircuitVertex
      exact ProductPayments.equalValue (Join.unitCircuitQuarters_join degree degreeTwo).2.2.2
  unfold unitCircuitChain
  refine ProductPayments.append _ _ ?_ lastJoin
  refine ProductPayments.append _ _ ?_ (unitQuarterChain_productPayments .fourth degree degreeTwo)
  refine ProductPayments.append _ _ ?_ thirdJoin
  refine ProductPayments.append _ _ ?_ (unitQuarterChain_productPayments .third degree degreeTwo)
  refine ProductPayments.append _ _ ?_ secondJoin
  refine ProductPayments.append _ _ ?_ (unitQuarterChain_productPayments .second degree degreeTwo)
  exact ProductPayments.append _ _ (unitQuarterChain_productPayments .first degree degreeTwo) firstJoin

namespace ProductStep

open Purelib.Polynomial.Power.Gaussian (rootPolynomial)
open Purelib.Polynomial.Power.Gaussian (reference_degree)
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching (unitRebaseMap)
open Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching.Preparation
  (selected normalized_product_ownerIndex stationary_normalized_product_ownerIndex)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

section

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source target : UnitVertex}
    {small : Power.Unit.Move.Budget.UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo) (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    {family : Owner.Family.Basic.OwnerFamily (rootPolynomial 1 degree) degree.value}
    (phase : Power.Unit.Nonidentity degree family)
    (factor : {value : GeometricApproximation // value = phase.geometric})
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1)
    (firstProducts : UnitVertex.Prepared.Products first factor.val)
    (lastProducts : UnitVertex.Prepared.Products last factor.val)
    (products : Preparation.Prepared.Roots.Products roots factor.val)

include roots unit products

/-- Every original quarter or stationary step preserves the same saved canonical product owner under its matching.

Both normalized original laws consume the actual saved robust/canonical
source products and the same moved Root/Assignment entries. The branch is
read from the original ProductStep proof; no action equation is supplied.
-/
theorem product_ownerIndex (step : ProductStep degree degreeTwo source target) (index : Fin degree.value) :
    Power.Localization.ownerIndex (lastProducts.canonical.selection
      (Fin.cast (reference_degree target.value degree) (selected (edge.get index).selection))) =
      Fin.cast (reference_degree target.value degree)
        (unitRebaseMap source.unit target.unit degree degreeTwo small
          (Fin.cast (reference_degree target.value degree).symm
            (Power.Localization.ownerIndex (firstProducts.canonical.selection index)))) := by
  let sourceRoot := firstProducts.robust.get index
  let moved := edge.get index
  let root := roots.get index
  let product := products.get index
  let targetIndex := Fin.cast (reference_degree target.value degree) (selected moved.selection)
  let original := firstProducts.canonical.get index
  let targetProduct := lastProducts.canonical.get targetIndex
  let actionIndex := Power.Localization.ownerIndex sourceRoot.selection
  let actionEntry := edge.get actionIndex
  let actionRoot := roots.get actionIndex
  rcases step with ⟨quarter, position, sourceEq, targetEq⟩ | same
  · exact normalized_product_ownerIndex source.value target.value source.unit target.unit degree degreeTwo small
      (Fin.cast (reference_degree target.value degree).symm index) first.canonical last.canonical
      sourceRoot.owned.2.val sourceRoot.owned.initial_box_original sourceRoot.program sourceRoot.output
      moved.track root.program root.output moved.selection
      ⟨(last.canonical.track targetIndex).val, rfl⟩ (last.canonical.root last.roots targetIndex) targetProduct.output
      phase factor unit sourceRoot.product sourceRoot.selection sourceRoot.owned.1
      ⟨(first.canonical.track index).val, rfl⟩ (first.canonical.root first.roots index) original.output
      original.product (firstProducts.canonical.selection index) product.value targetProduct.product
      (lastProducts.canonical.selection targetIndex) actionEntry.track actionRoot.program actionRoot.output
      actionEntry.selection quarter position sourceEq targetEq
  · exact stationary_normalized_product_ownerIndex source.value target.value source.unit target.unit
      degree degreeTwo small (Fin.cast (reference_degree target.value degree).symm index)
      first.canonical last.canonical sourceRoot.owned.2.val sourceRoot.owned.initial_box_original
      sourceRoot.program sourceRoot.output moved.track root.program root.output moved.selection
      ⟨(last.canonical.track targetIndex).val, rfl⟩ (last.canonical.root last.roots targetIndex) targetProduct.output
      phase factor unit sourceRoot.product sourceRoot.selection sourceRoot.owned.1
      ⟨(first.canonical.track index).val, rfl⟩ (first.canonical.root first.roots index) original.output
      original.product (firstProducts.canonical.selection index) product.value targetProduct.product
      (lastProducts.canonical.selection targetIndex) actionEntry.track actionRoot.program actionRoot.output
      actionEntry.selection same

/-- The same paid step compares its saved canonical target product with the actual saved action-root output.

The root and action channels use their original stored Assignments. This is
whole-program comparison data for the supplied saved outputs, separately
from the finite owner-index equation.
-/
def product_action (step : ProductStep degree degreeTwo source target) (index : Fin degree.value) :
    NamedEquivalent
      ((lastProducts.canonical.get
        (Fin.cast (reference_degree target.value degree)
          (selected (edge.get index).selection))).product.val.toApproximation.toNamed)
      ((lastProducts.canonical.get
        (Fin.cast (reference_degree target.value degree)
          (selected (edge.get (Power.Localization.ownerIndex
            (firstProducts.robust.get index).selection)).selection))).output.val.toApproximation.toNamed) := by
  let sourceRoot := firstProducts.robust.get index
  let moved := edge.get index
  let root := roots.get index
  let product := products.get index
  let targetIndex := Fin.cast (reference_degree target.value degree) (selected moved.selection)
  let targetProduct := lastProducts.canonical.get targetIndex
  let actionIndex := Power.Localization.ownerIndex sourceRoot.selection
  let actionEntry := edge.get actionIndex
  let actionRoot := roots.get actionIndex
  let actionOutput := (lastProducts.canonical.get
    (Fin.cast (reference_degree target.value degree) (selected actionEntry.selection))).output
  let original := root.product_action sourceRoot.owned.2.val sourceRoot.owned.initial_box_original
    sourceRoot.program sourceRoot.output phase factor first.canonical.localization sourceRoot.product
    sourceRoot.selection product step.paid unit actionEntry actionRoot actionOutput
  exact (root.products_equivalent targetProduct.output factor.val targetProduct.product product).trans original

end

end ProductStep

end Purelib.RootIsolation.Power.Unit.Circuit.Chain
