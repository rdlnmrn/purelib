module

public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Quadrilateral
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Triangle
import Purelib.Data.Fin.Bijection.Transposition

/-!
# Classify the linear section from four retained strict signs

The ordered bank carries both maps of a permutation of the original
tetrahedron vertices. Five comparisons order the cached labels. The
result keeps the original signed values and the applicable section case.
-/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection.Transposition (swapIndices transposition transposition_forward)
open Purelib.Data.Rat.Fraction (Rational)

set_option genInjectivity false in
/-- Exact sign classification of the original four nonzero vertex values. -/
public inductive SectionCase (values : Fin 4 → Rational) where
  /-- Every original value is strictly negative. -/
  | negative (signs : ∀ index, values index < 0)
  /-- Every original value is strictly positive. -/
  | positive (signs : ∀ index, 0 < values index)
  /-- The unique negative vertex is the first vertex of the retained order. -/
  | negativeApex (order : Bijection 4 4)
      (cut : TriangleSection (fun index => values (order.forward index)))
  /-- The unique positive vertex is the first vertex of the retained order. -/
  | positiveApex (order : Bijection 4 4)
      (cut : TriangleSection (fun index => -values (order.forward index)))
  /-- The two negative vertices precede the two positive vertices. -/
  | quadrilateral (order : Bijection 4 4)
      (cut : Quadrilateral (fun index => values (order.forward index)))

namespace SectionCase

/-- A finite four-entry label table in original vertex order. -/
private def labelsOf (first second third fourth : Bool) : Fin 4 → Bool :=
  Fin.cases first (Fin.cases second (Fin.cases third (Fin.cases fourth Fin.elim0)))

/-- The four displayed positions exhaust the original index type. -/
private theorem four (index : Fin 4) : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
  (show ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 by decide +kernel) index

/-- The three displayed positions exhaust the original tail index type. -/
private theorem three (index : Fin 3) : index = 0 ∨ index = 1 ∨ index = 2 :=
  (show ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 by decide +kernel) index

set_option genInjectivity false in
/-- The current permuted labels and their exact original indexing. -/
private structure Order (original : Fin 4 → Bool) where
  /-- The actual permutation of original vertex indices. -/
  permutation : Bijection 4 4
  /-- The label view after the same comparisons. -/
  labels : Fin 4 → Bool
  /-- Each view entry reads its original label via the retained permutation. -/
  readback : ∀ index, labels index = original (permutation.forward index)

/-- Exchange one inverted pair in both original views. -/
private def compare {original : Fin 4 → Bool} (order : Order original) (first last : Fin 4) :
    Order original :=
  if order.labels first && !(order.labels last) then
    let exchanged := transposition first last
    ⟨Bijection.comp order.permutation exchanged, fun index => order.labels (swapIndices first last index),
      fun index => by
        rewrite [Bijection.comp_forward, transposition_forward]
        exact order.readback (swapIndices first last index)⟩
  else order

/-- The original five finite comparisons put all false labels before the true labels. -/
private def sort (original : Fin 4 → Bool) : Order original :=
  let initial : Order original :=
    ⟨Bijection.identity 4, original,
      fun index => (congrArg original (Bijection.identity_forward 4 index)).symm⟩
  let first := compare initial 0 1
  let second := compare first 2 3
  let third := compare second 0 2
  let fourth := compare third 1 3
  compare fourth 1 2

/-- The original comparison network orders its finite labels. -/
private theorem sorted : ∀ a b c d : Bool,
    let order := sort (labelsOf a b c d)
    (order.labels 0 = true → order.labels 1 = true) ∧
      (order.labels 1 = true → order.labels 2 = true) ∧
      (order.labels 2 = true → order.labels 3 = true) := by decide +kernel

/-- A Boolean that fails the true test is false. -/
private theorem false_of_not_true {label : Bool} (no : ¬ label = true) : label = false := by
  cases label
  · rfl
  · exact False.elim (no rfl)

/-- Use the original finite label table to construct exactly the applicable section case. -/
public def classify (values : Fin 4 → Rational) (labels : Fin 4 → Bool)
    (negative : ∀ index, labels index = false → values index < 0)
    (positive : ∀ index, labels index = true → 0 < values index) : SectionCase values :=
  let actual := labelsOf (labels 0) (labels 1) (labels 2) (labels 3)
  let order := sort actual
  have same (index : Fin 4) : actual index = labels index := by
    rcases four index with rfl | rfl | rfl | rfl <;> rfl
  have read (index : Fin 4) : order.labels index = labels (order.permutation.forward index) :=
    (order.readback index).trans (same _)
  have ascending := sorted (labels 0) (labels 1) (labels 2) (labels 3)
  have negAt (index : Fin 4) (sign : order.labels index = false) : values (order.permutation.forward index) < 0 :=
    negative _ ((read index).symm.trans sign)
  have posAt (index : Fin 4) (sign : order.labels index = true) : 0 < values (order.permutation.forward index) :=
    positive _ ((read index).symm.trans sign)
  if first : order.labels 0 = true then
    .positive (fun index => by
      have all (slot : Fin 4) : order.labels slot = true := by
        rcases four slot with rfl | rfl | rfl | rfl
        · exact first
        · exact ascending.1 first
        · exact ascending.2.1 (ascending.1 first)
        · exact ascending.2.2 (ascending.2.1 (ascending.1 first))
      exact order.permutation.forward_backward index ▸ posAt _ (all (order.permutation.backward index)))
  else if second : order.labels 1 = true then
    .negativeApex order.permutation ⟨negAt 0 (false_of_not_true first), fun index => by
      rcases three index with rfl | rfl | rfl
      · exact posAt 1 second
      · exact posAt 2 (ascending.2.1 second)
      · exact posAt 3 (ascending.2.2 (ascending.2.1 second))⟩
  else if third : order.labels 2 = true then
    .quadrilateral order.permutation
      ⟨negAt 0 (false_of_not_true first), negAt 1 (false_of_not_true second),
        posAt 2 third, posAt 3 (ascending.2.2 third)⟩
  else if fourth : order.labels 3 = true then
    let apexFirst := Bijection.comp order.permutation (transposition 0 3)
    have moved (slot : Fin 4) :
        apexFirst.forward slot = order.permutation.forward (swapIndices 0 3 slot) := by
      rewrite [Bijection.comp_forward, transposition_forward]
      rfl
    .positiveApex apexFirst (TriangleSection.ofPositiveApex
      (by rewrite [moved 0]; exact posAt 3 fourth)
      (fun slot => by
        rcases three slot with rfl | rfl | rfl
        · change values (apexFirst.forward 1) < 0
          rewrite [moved 1]
          exact negAt 1 (false_of_not_true second)
        · change values (apexFirst.forward 2) < 0
          rewrite [moved 2]
          exact negAt 2 (false_of_not_true third)
        · change values (apexFirst.forward 3) < 0
          rewrite [moved 3]
          exact negAt 0 (false_of_not_true first)))
  else
    .negative (fun index => by
      have all (slot : Fin 4) : order.labels slot = false := by
        rcases four slot with rfl | rfl | rfl | rfl
        · exact false_of_not_true first
        · exact false_of_not_true second
        · exact false_of_not_true third
        · exact false_of_not_true fourth
      exact order.permutation.forward_backward index ▸ negAt _ (all (order.permutation.backward index)))

/-- The literal computed label table reads each original label at the same finite position. -/
private theorem labelsOf_read (labels : Fin 4 → Bool) (index : Fin 4) :
    labelsOf (labels 0) (labels 1) (labels 2) (labels 3) index = labels index := by
  rcases four index with rfl | rfl | rfl | rfl <;> rfl

/-- Normalizing the labels to the same computed four-entry table leaves their classification unchanged. -/
private theorem classify_normalized (values : Fin 4 → Rational) (labels : Fin 4 → Bool)
    (negative : ∀ index, labels index = false → values index < 0)
    (positive : ∀ index, labels index = true → 0 < values index) :
    classify values labels negative positive =
      classify values (labelsOf (labels 0) (labels 1) (labels 2) (labels 3))
        (fun index sign => negative index ((labelsOf_read labels index).symm.trans sign))
        (fun index sign => positive index ((labelsOf_read labels index).symm.trans sign)) := by
  unfold classify
  dsimp only
  rfl

/-- Classifying the same four actual labels gives the same original section case and permutation.

The comparison transports the equality of their computed literal
four-entry tables. The different certificate functions serve only as
proofs that the actual labels have the displayed strict signs.
-/
public theorem classify_eq_of_labels (values : Fin 4 → Rational) (first last : Fin 4 → Bool)
    (stable : ∀ index, first index = last index)
    (firstNegative : ∀ index, first index = false → values index < 0)
    (firstPositive : ∀ index, first index = true → 0 < values index)
    (lastNegative : ∀ index, last index = false → values index < 0)
    (lastPositive : ∀ index, last index = true → 0 < values index) :
    classify values first firstNegative firstPositive = classify values last lastNegative lastPositive := by
  have literal : labelsOf (first 0) (first 1) (first 2) (first 3) =
      labelsOf (last 0) (last 1) (last 2) (last 3) := by
    rw [stable 0, stable 1, stable 2, stable 3]
  have transport (a b : Fin 4 → Bool) (same : a = b)
      (aNegative : ∀ index, a index = false → values index < 0)
      (aPositive : ∀ index, a index = true → 0 < values index)
      (bNegative : ∀ index, b index = false → values index < 0)
      (bPositive : ∀ index, b index = true → 0 < values index) :
      classify values a aNegative aPositive = classify values b bNegative bPositive := by
    cases same
    rfl
  exact (classify_normalized values first firstNegative firstPositive).trans
    ((transport _ _ literal _ _ _ _).trans (classify_normalized values last lastNegative lastPositive).symm)

/-- Bundle a pair of positive section cases with their retained sign proofs. -/
private theorem positive_pair {left right : Fin 4 → Rational}
    (l : ∀ index, 0 < left index) (r : ∀ index, 0 < right index) :
    ∃ l' r', SectionCase.positive l = .positive l' ∧ SectionCase.positive r = .positive r' :=
  ⟨l, r, rfl, rfl⟩

/-- Bundle a pair of negative section cases with their retained sign proofs. -/
private theorem negative_pair {left right : Fin 4 → Rational}
    (l : ∀ index, left index < 0) (r : ∀ index, right index < 0) :
    ∃ l' r', SectionCase.negative l = .negative l' ∧ SectionCase.negative r = .negative r' :=
  ⟨l, r, rfl, rfl⟩

/-- Bundle a pair of negative-apex section cases sharing the same vertex permutation. -/
private theorem negativeApex_pair {left right : Fin 4 → Rational} (order : Bijection 4 4)
    (l : TriangleSection (fun index => left (order.forward index)))
    (r : TriangleSection (fun index => right (order.forward index))) :
    ∃ order' l' r', SectionCase.negativeApex order l = .negativeApex order' l' ∧
      SectionCase.negativeApex order r = .negativeApex order' r' :=
  ⟨order, l, r, rfl, rfl⟩

/-- Bundle a pair of positive-apex section cases sharing the same vertex permutation. -/
private theorem positiveApex_pair {left right : Fin 4 → Rational} (order : Bijection 4 4)
    (l : TriangleSection (fun index => -left (order.forward index)))
    (r : TriangleSection (fun index => -right (order.forward index))) :
    ∃ order' l' r', SectionCase.positiveApex order l = .positiveApex order' l' ∧
      SectionCase.positiveApex order r = .positiveApex order' r' :=
  ⟨order, l, r, rfl, rfl⟩

/-- Bundle a pair of quadrilateral section cases sharing the same vertex permutation. -/
private theorem quadrilateral_pair {left right : Fin 4 → Rational} (order : Bijection 4 4)
    (l : Quadrilateral (fun index => left (order.forward index)))
    (r : Quadrilateral (fun index => right (order.forward index))) :
    ∃ order' l' r', SectionCase.quadrilateral order l = .quadrilateral order' l' ∧
      SectionCase.quadrilateral order r = .quadrilateral order' r' :=
  ⟨order, l, r, rfl, rfl⟩

/-- Classifying two strict value tables with the same sign labels selects the same branch and vertex permutation. -/
public theorem classify_same_branch (left right : Fin 4 → Rational) (labels : Fin 4 → Bool)
    (leftNegative : ∀ index, labels index = false → left index < 0)
    (leftPositive : ∀ index, labels index = true → 0 < left index)
    (rightNegative : ∀ index, labels index = false → right index < 0)
    (rightPositive : ∀ index, labels index = true → 0 < right index) :
    (∃ l r, classify left labels leftNegative leftPositive = .negative l ∧
        classify right labels rightNegative rightPositive = .negative r) ∨
    (∃ l r, classify left labels leftNegative leftPositive = .positive l ∧
        classify right labels rightNegative rightPositive = .positive r) ∨
    (∃ order l r, classify left labels leftNegative leftPositive = .negativeApex order l ∧
        classify right labels rightNegative rightPositive = .negativeApex order r) ∨
    (∃ order l r, classify left labels leftNegative leftPositive = .positiveApex order l ∧
        classify right labels rightNegative rightPositive = .positiveApex order r) ∨
    (∃ order l r, classify left labels leftNegative leftPositive = .quadrilateral order l ∧
        classify right labels rightNegative rightPositive = .quadrilateral order r) := by
  unfold classify
  dsimp only
  by_cases h0 : (sort (labelsOf (labels 0) (labels 1) (labels 2) (labels 3))).labels 0 = true
  · refine Or.inr (Or.inl ?_)
    rw [dite_eq_left h0, dite_eq_left h0]
    exact positive_pair _ _
  · by_cases h1 : (sort (labelsOf (labels 0) (labels 1) (labels 2) (labels 3))).labels 1 = true
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left h1, dite_eq_left h1]
      exact negativeApex_pair _ _ _
    · by_cases h2 : (sort (labelsOf (labels 0) (labels 1) (labels 2) (labels 3))).labels 2 = true
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h1, dite_eq_right h1,
          dite_eq_left h2, dite_eq_left h2]
        exact quadrilateral_pair _ _ _
      · by_cases h3 : (sort (labelsOf (labels 0) (labels 1) (labels 2) (labels 3))).labels 3 = true
        · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
          rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h1, dite_eq_right h1,
            dite_eq_right h2, dite_eq_right h2, dite_eq_left h3, dite_eq_left h3]
          exact positiveApex_pair _ _ _
        · refine Or.inl ?_
          rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h1, dite_eq_right h1,
            dite_eq_right h2, dite_eq_right h2, dite_eq_right h3, dite_eq_right h3]
          exact negative_pair _ _

end SectionCase

end Purelib.Geometry.Space.Tetrahedron
