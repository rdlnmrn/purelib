module

public import Purelib.Geometry.Surfaces.Implicit.Boundary
public import Purelib.Geometry.Surfaces.Implicit.Volume

/-! # Uniform positive margins from resolved original implicit inspections -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

universe u

/-- Include a positive initial bound in the minimum over the stored dependent spine. -/
private def minimumFrom : {size : Nat} → {family : Fin size → Type u} → (entries : DependentVector family) →
    (weight : (index : Fin size) → (entry : family index) → entry = entries.get index →
      {value : Rational // 0 < value}) →
    (initial : {value : Rational // 0 < value}) →
    {value : Rational // 0 < value ∧ value ≤ initial.val ∧
      ∀ index, value ≤ (weight index (entries.get index) rfl).val}
  | _, _, .nil, _, initial =>
    ⟨initial.val, initial.property, Basic.le_refl _, fun index => Fin.elim0 index⟩
  | _, _, .cons head tail, weight, initial => by
    let first := weight 0 head rfl
    let saved := minimumFrom tail (fun index => weight index.succ) initial
    have firstLe := Basic.min_le_left first.val saved.val
    have tailLe := Basic.min_le_right first.val saved.val
    refine ⟨min first.val saved.val, Basic.lt_min first.property saved.property.1,
      tailLe.trans saved.property.2.1, ?_⟩
    exact Fin.cases firstLe (fun index => tailLe.trans (saved.property.2.2 index))

/-- Fold positive weights directly from a stored spine, using one only when it is empty. -/
private def positiveMinimum : {size : Nat} → {family : Fin size → Type u} → (entries : DependentVector family) →
    (weight : (index : Fin size) → (entry : family index) → entry = entries.get index →
      {value : Rational // 0 < value}) →
    {value : Rational // 0 < value ∧ ∀ index, value ≤ (weight index (entries.get index) rfl).val}
  | _, _, .nil, _ => ⟨1, by decide +kernel, fun index => Fin.elim0 index⟩
  | _, _, .cons head tail, weight =>
    let saved := minimumFrom tail (fun index => weight index.succ) (weight 0 head rfl)
    ⟨saved.val, saved.property.1, Fin.cases saved.property.2.1 saved.property.2.2⟩

namespace BoundaryLeaf

variable {equation : Sparse Rational 3} {box : Box}

/-- A retained signed boundary leaf supplies its strict distance from zero throughout the leaf. -/
private def margin (leaf : BoundaryLeaf equation box) (excluded : leaf.Excluded) :
    {value : Rational // 0 < value ∧ ∀ point, box.Contains point →
      value ≤ Fraction.abs (equation.eval point)} := by
  cases leaf with
  | mk values sign =>
    cases sign with
    | signed evidence =>
      exact ⟨evidence.margin, evidence.margin_pos, fun _ inside =>
        evidence.margin_le_abs (values.contains inside)⟩
    | possible _ => exact False.elim excluded

end BoundaryLeaf

namespace BoundaryInspection

variable {equation : Sparse Rational 3} {box : Box} {partition : BoundaryPartition box}

/-- The retained face leaves supply one positive bound holding on the entire face. -/
private def faceMargin {face : Box} {split : face.Partition} (saved : FaceInspection equation split)
    (ready : ∀ index, (saved.get index).Excluded) :
    {value : Rational // 0 < value ∧ ∀ point, face.Contains point →
      value ≤ Fraction.abs (equation.eval point)} := by
  let weight := fun index (leaf : BoundaryLeaf equation (split.leaves.get index))
      (same : leaf = saved.get index) =>
    let bound := leaf.margin (same.symm ▸ ready index)
    (⟨bound.val, bound.property.1⟩ : {value : Rational // 0 < value})
  let common := positiveMinimum saved weight
  refine ⟨common.val, common.property.1, ?_⟩
  intro point inside
  let leaf := split.locate point inside
  exact (common.property.2 leaf.val).trans
    (((saved.get leaf.val).margin (ready leaf.val)).property.2 point leaf.property)

/-- The pair of original faces in one direction supplies a common positive margin. -/
private def directionMargin (saved : BoundaryInspection equation partition) (ready : saved.Ready) (axis : Fin 3) :
    {value : Rational // 0 < value ∧ ∀ upper point, (box.face axis upper).Contains point →
      value ≤ Fraction.abs (equation.eval point)} := by
  let lower := faceMargin (saved.getFace axis false) (ready axis false)
  let upper := faceMargin (saved.getFace axis true) (ready axis true)
  refine ⟨min lower.val upper.val, Basic.lt_min lower.property.1 upper.property.1, ?_⟩
  intro side point inside
  cases side
  · exact (Basic.min_le_left _ _).trans (lower.property.2 point inside)
  · exact (Basic.min_le_right _ _).trans (upper.property.2 point inside)

/-- Compute one positive value margin on all six original box faces from the resolved leaf bank.

The minimum compares only retained strict-sign margins. Each point on
an original face belongs to a certified leaf and inherits its bound.
-/
public def margin (saved : BoundaryInspection equation partition) (ready : saved.Ready) :
    {value : Rational // 0 < value ∧ ∀ axis upper point, (box.face axis upper).Contains point →
      value ≤ Fraction.abs (equation.eval point)} := by
  let directions := fun axis =>
    let bound := directionMargin saved ready axis
    (⟨bound.val, bound.property.1⟩ : {value : Rational // 0 < value})
  let common := positiveMinimum saved (fun axis _ _ => directions axis)
  exact ⟨common.val, common.property.1, fun axis upper point inside =>
    (common.property.2 axis).trans ((directionMargin saved ready axis).property.2 upper point inside)⟩

end BoundaryInspection

namespace LocalInspection

variable {equation : Sparse Rational 3} {box : Box}

/-- A resolved leaf pays the original equation or one retained original derivative throughout its box. -/
private def margin (leaf : LocalInspection equation box) (resolved : leaf.Resolved) :
    {value : Rational // 0 < value ∧ ∀ point, box.Contains point →
      value ≤ Fraction.abs (equation.eval point) ∨
        ∃ axis, value ≤ Fraction.abs ((equation.coordinateDerivative axis).eval point)} := by
  cases leaf with
  | excluded values sign =>
    exact ⟨sign.margin, sign.margin_pos, fun _ inside => Or.inl (sign.margin_le_abs (values.contains inside))⟩
  | regular _ _ derivatives axis sign =>
    exact ⟨sign.margin, sign.margin_pos, fun _ inside =>
      Or.inr ⟨axis, sign.margin_le_abs (derivatives.contains axis inside)⟩⟩
  | unresolved _ _ _ _ => exact False.elim resolved

end LocalInspection

namespace VolumeInspection

variable {equation : Sparse Rational 3} {box : Box} {partition : box.Partition}

/-- Compute a positive whole-box margin from the resolved original value and derivative tests.

Every point inherits the original equation value bound from an excluded
leaf or the selected original derivative bound from a regular leaf.
-/
public def margin (saved : VolumeInspection equation partition) (resolved : ∀ index, (saved.get index).Resolved) :
    {value : Rational // 0 < value ∧ ∀ point, box.Contains point →
      value ≤ Fraction.abs (equation.eval point) ∨
        ∃ axis, value ≤ Fraction.abs ((equation.coordinateDerivative axis).eval point)} := by
  let weight := fun index (leaf : LocalInspection equation (partition.leaves.get index))
      (same : leaf = saved.get index) =>
    let bound := leaf.margin (same.symm ▸ resolved index)
    (⟨bound.val, bound.property.1⟩ : {value : Rational // 0 < value})
  let common := positiveMinimum saved weight
  refine ⟨common.val, common.property.1, ?_⟩
  intro point inside
  let leaf := partition.locate point inside
  have below := common.property.2 leaf.val
  rcases ((saved.get leaf.val).margin (resolved leaf.val)).property.2 point leaf.property with excluded | regular
  · exact .inl (below.trans excluded)
  · obtain ⟨axis, lower⟩ := regular
    exact .inr ⟨axis, below.trans lower⟩

end VolumeInspection

end Purelib.Geometry.Surfaces.Implicit
