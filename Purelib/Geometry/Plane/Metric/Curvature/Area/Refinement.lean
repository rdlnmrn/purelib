module

public import Purelib.Geometry.Plane.Metric.Curvature.Area
public import Purelib.Integration.Cell.Refinement
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-!
# Retained curvature-area cell refinement

Genuine determinant and curvature variation compare the actual saved parent
and child readings. Separate bracket payments and a radius contraction then
place both child endpoints inside the original parent range. The resulting
finite refinements use the original integration-cell owners and operations.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Integration (IntegrationCell)

variable {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials}
    {parentPoint childPoint : Point Rational} {parentAdmitted : metric.Admitted parentPoint}
    {childAdmitted : metric.Admitted childPoint}

/-- Genuine metric variation and separate bracket payments derive refinement of the same saved cell readings.

The radius contraction pays both the parent-to-child center displacement
and the child's own radius. Payloads and coordinate weights remain supplied
with their original owners; weight conservation is a separate finite split
condition. No desired range or integral comparison is an input.
-/
theorem cell_refines_of_variation {Payload : Type}
    (parent : Values expressions parentPoint parentAdmitted)
    (child : Values expressions childPoint childAdmitted) {parentScale childScale : Nat}
    (parentBracket : Bracket parent parentScale) (childBracket : Bracket child childScale)
    (parentPayload childPayload : Payload) (parentWeight childWeight parentRadius childRadius distanceRadius
      floor determinantVariation rootRadius curvatureVariation rootBound curvatureBound : Rational)
    (parentWeightNonnegative : 0 ≤ parentWeight) (childWeightNonnegative : 0 ≤ childWeight)
    (parentRadiusNonnegative : 0 ≤ parentRadius) (childRadiusNonnegative : 0 ≤ childRadius)
    (distanceRadiusNonnegative : 0 ≤ distanceRadius)
    (floorPositive : 0 < floor) (determinantVariationNonnegative : 0 ≤ determinantVariation)
    (childFloor : floor ^ 2 ≤ child.data.form.determinant)
    (parentFloor : floor ^ 2 ≤ parent.data.form.determinant)
    (forward : child.data.form.determinant - parent.data.form.determinant ≤ determinantVariation)
    (backward : parent.data.form.determinant - child.data.form.determinant ≤ determinantVariation)
    (childPaid : (determinantVariation + (2 * child.data.form.determinant + 3) /
      ((childScale + 1 : Nat) : Rational)) / floor ≤ rootRadius)
    (parentPaid : (determinantVariation + (2 * parent.data.form.determinant + 3) /
      ((parentScale + 1 : Nat) : Rational)) / floor ≤ rootRadius)
    (curvatureVariationNonnegative : 0 ≤ curvatureVariation)
    (curvatureDifference : (child.curvature.gaussian - parent.curvature.gaussian) ^ 2 ≤ curvatureVariation)
    (childRoot : childBracket.upper ^ 2 ≤ rootBound)
    (parentCurvature : parent.curvature.gaussian ^ 2 ≤ curvatureBound)
    (paid : 2 * (curvatureVariation * rootBound + curvatureBound * rootRadius ^ 2) ≤ distanceRadius ^ 2)
    (contracts : distanceRadius + childRadius ≤ parentRadius) :
    (cell parent parentBracket parentPayload parentWeight parentRadius parentWeightNonnegative
        parentRadiusNonnegative).lower ≤
      (cell child childBracket childPayload childWeight childRadius childWeightNonnegative
        childRadiusNonnegative).lower ∧
    (cell child childBracket childPayload childWeight childRadius childWeightNonnegative
        childRadiusNonnegative).upper ≤
      (cell parent parentBracket parentPayload parentWeight parentRadius parentWeightNonnegative
        parentRadiusNonnegative).upper := by
  have centers := cell_contains_of_variation parent child parentBracket childBracket parentPayload parentWeight
    distanceRadius floor determinantVariation rootRadius curvatureVariation rootBound curvatureBound
    parentWeightNonnegative distanceRadiusNonnegative floorPositive determinantVariationNonnegative childFloor
    parentFloor forward backward childPaid parentPaid curvatureVariationNonnegative curvatureDifference childRoot
    parentCurvature paid
  change reading parent parentBracket - distanceRadius ≤ reading child childBracket ∧
    reading child childBracket ≤ reading parent parentBracket + distanceRadius at centers
  change reading parent parentBracket - parentRadius ≤ reading child childBracket - childRadius ∧
    reading child childBracket + childRadius ≤ reading parent parentBracket + parentRadius
  constructor
  · have negative := Arithmetic.neg_le_neg_direct contracts
    have first := Arithmetic.add_le_add_direct
      (show reading parent parentBracket ≤ reading parent parentBracket from le_rfl) negative
    have last := Arithmetic.add_le_add_right_direct centers.1 (-childRadius)
    calc
      reading parent parentBracket - parentRadius = reading parent parentBracket + -parentRadius := by ring1
      _ ≤ reading parent parentBracket + -(distanceRadius + childRadius) := first
      _ = (reading parent parentBracket - distanceRadius) + -childRadius := by ring1
      _ ≤ reading child childBracket + -childRadius := last
      _ = _ := by ring1
  · calc
      reading child childBracket + childRadius ≤
          (reading parent parentBracket + distanceRadius) + childRadius :=
        Arithmetic.add_le_add_right_direct centers.2 childRadius
      _ = reading parent parentBracket + (distanceRadius + childRadius) := by ring1
      _ ≤ reading parent parentBracket + parentRadius :=
        Arithmetic.add_le_add_direct
          (show reading parent parentBracket ≤ reading parent parentBracket from le_rfl) contracts

/-- A proposition view of genuine metric variation and the actual two bracket-stage payments.

All inequalities concern the supplied original determinant, curvature and
root-bracket readings. The final scalar inequality is the numerical radius
payment; no source, integral or cell-refinement equality is included.
-/
@[expose] def Variation (parent : Values expressions parentPoint parentAdmitted)
    (child : Values expressions childPoint childAdmitted) {parentScale childScale : Nat}
    (childBracket : Bracket child childScale)
    (floor determinantVariation rootRadius curvatureVariation rootBound curvatureBound distanceRadius : Rational) :
    Prop :=
  0 < floor ∧ 0 ≤ determinantVariation ∧
    floor ^ 2 ≤ child.data.form.determinant ∧ floor ^ 2 ≤ parent.data.form.determinant ∧
    child.data.form.determinant - parent.data.form.determinant ≤ determinantVariation ∧
    parent.data.form.determinant - child.data.form.determinant ≤ determinantVariation ∧
    (determinantVariation + (2 * child.data.form.determinant + 3) /
      ((childScale + 1 : Nat) : Rational)) / floor ≤ rootRadius ∧
    (determinantVariation + (2 * parent.data.form.determinant + 3) /
      ((parentScale + 1 : Nat) : Rational)) / floor ≤ rootRadius ∧
    0 ≤ curvatureVariation ∧ (child.curvature.gaussian - parent.curvature.gaussian) ^ 2 ≤ curvatureVariation ∧
    childBracket.upper ^ 2 ≤ rootBound ∧ parent.curvature.gaussian ^ 2 ≤ curvatureBound ∧
    2 * (curvatureVariation * rootBound + curvatureBound * rootRadius ^ 2) ≤ distanceRadius ^ 2

/-- Retain an original integration split indexed by its exact supplied ordered child-cell cache. -/
abbrev Split {Payload : Type} (parent : IntegrationCell Payload) (children : List (IntegrationCell Payload)) :=
  {result : Purelib.Integration.IntegrationSplit parent // result.children = children}

/-- The adopted split reads the exact same supplied ordered children. -/
theorem Split.children_eq {Payload : Type} {parent : IntegrationCell Payload}
    {children : List (IntegrationCell Payload)} (saved : Split parent children) : saved.val.children = children :=
  saved.property

open Purelib.Data.List

/-- Adopt the supplied original child-cell list as a genuine retained integration split.

The original parent and per-occurrence child cells are supplied with their
exact cache equations. True metric variation, separate bracket payments and
radius contraction derive every local range inclusion. The retained physical
partition supplies only its exact coordinate-weight conservation, and the
original ordered occurrence list preserves repetitions and multiplicity.
-/
def split {Payload Index : Type}
    (parent : Values expressions parentPoint parentAdmitted) {parentScale childScale : Nat}
    (parentBracket : Bracket parent parentScale)
    (childPoints : Index → Point Rational) (childAdmitted : ∀ index, metric.Admitted (childPoints index))
    (childValues : ∀ index, Values expressions (childPoints index) (childAdmitted index))
    (childBrackets : ∀ index, Bracket (childValues index) childScale)
    (parentPayload : Payload) (childPayloads : Index → Payload)
    (parentWeight parentRadius : Rational) (childWeights childRadii : Index → Rational)
    (parentWeightNonnegative : 0 ≤ parentWeight) (childWeightsNonnegative : ∀ index, 0 ≤ childWeights index)
    (parentRadiusNonnegative : 0 ≤ parentRadius) (childRadiiNonnegative : ∀ index, 0 ≤ childRadii index)
    (savedParent : IntegrationCell Payload)
    (parent_original : savedParent = cell parent parentBracket parentPayload parentWeight parentRadius
      parentWeightNonnegative parentRadiusNonnegative)
    (savedCells : Index → IntegrationCell Payload)
    (cells_original : ∀ index, savedCells index = cell (childValues index) (childBrackets index)
      (childPayloads index) (childWeights index) (childRadii index) (childWeightsNonnegative index)
      (childRadiiNonnegative index))
    (word : List Index) (savedChildren : List (IntegrationCell Payload))
    (children_original : savedChildren = word.map savedCells)
    (weight_conserved : Purelib.Integration.integrationWeight savedChildren = parentWeight)
    (floor determinantVariation rootRadius curvatureVariation rootBound curvatureBound distanceRadius :
      Index → Rational)
    (distanceNonnegative : ∀ index ∈ word, 0 ≤ distanceRadius index)
    (variation : ∀ index ∈ word, Variation (parentScale := parentScale) parent (childValues index) (childBrackets index)
      (floor index) (determinantVariation index) (rootRadius index) (curvatureVariation index) (rootBound index)
      (curvatureBound index) (distanceRadius index))
    (contracts : ∀ index ∈ word, distanceRadius index + childRadii index ≤ parentRadius) :
    Split savedParent savedChildren := ⟨{
  children := savedChildren
  weight_conserved := by
    rewrite [parent_original]
    exact weight_conserved
  lower_refines candidate member := by
    rewrite [children_original] at member
    obtain ⟨index, occurs, original⟩ := Map.mem_map.mp member
    cases original
    rewrite [parent_original, cells_original]
    obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ := variation index occurs
    exact (cell_refines_of_variation parent (childValues index) parentBracket (childBrackets index)
      parentPayload (childPayloads index) parentWeight (childWeights index) parentRadius (childRadii index)
      (distanceRadius index) (floor index) (determinantVariation index) (rootRadius index) (curvatureVariation index)
      (rootBound index) (curvatureBound index) parentWeightNonnegative (childWeightsNonnegative index)
      parentRadiusNonnegative (childRadiiNonnegative index) (distanceNonnegative index occurs)
      a b c d e f g h i j k l m (contracts index occurs)).1
  upper_refines candidate member := by
    rewrite [children_original] at member
    obtain ⟨index, occurs, original⟩ := Map.mem_map.mp member
    cases original
    rewrite [parent_original, cells_original]
    obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ := variation index occurs
    exact (cell_refines_of_variation parent (childValues index) parentBracket (childBrackets index)
      parentPayload (childPayloads index) parentWeight (childWeights index) parentRadius (childRadii index)
      (distanceRadius index) (floor index) (determinantVariation index) (rootRadius index) (curvatureVariation index)
      (rootBound index) (curvatureBound index) parentWeightNonnegative (childWeightsNonnegative index)
      parentRadiusNonnegative (childRadiiNonnegative index) (distanceNonnegative index occurs)
      a b c d e f g h i j k l m (contracts index occurs)).2
}, rfl⟩

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area
