module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Trim
-- Read the original integration cell's computed content without reassembling its retained data.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear

/-! # Pay the same original unresolved trim area weights by a finite geometric cover -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.AreaReading

open Purelib.Data.List
open Purelib.Data.List.Rat.Linear (sum_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational renaming Box → Rectangle
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Tagged)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (meetsCover)
open Purelib.Integration (weightedEvaluation_eq_sum)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {ambient : Box} {normal : Fin 3}
variable {patch : Patch equation ambient normal} {first : DerivativeRanges equation ambient}
variable {jet : PolynomialJet first} {grid : Quadrature} {depth : Nat}
variable {mesh : Mesh patch.parameterBox}

/-- A closed cover containing an actual original tag meets its original leaf. -/
private theorem tag_meets {leaf : Rectangle} (tag : Tagged leaf) {cover : List Rectangle}
    {region : Rectangle} (member : region ∈ cover) (within : region.Contains tag.point) :
    meetsCover leaf cover = true := by
  cases inspect : meetsCover leaf cover with
  | true => rfl
  | false => exact ((Mesh.separated_of_meetsCover_false leaf inspect member).points_ne
      tag.inside within rfl).elim

/-- Filtering a list and summing its selected weights equals summing the original weighted indicators. -/
private theorem sum_indicator {α : Type} (test : α → Bool) (value : α → Rational) :
    ∀ cells : List α,
      (cells.map fun cell => if test cell then value cell else 0).sum =
        ((cells.filter test).map value).sum
  | [] => rfl
  | cell :: tail => by
    cases accepted : test cell with
    | false =>
      have rejected : ¬ test cell = true := by rw [accepted]; intro impossible; cases impossible
      rw [Filter.filter_cons_of_neg (predicate := test) (head := cell) (tail := tail) rejected]
      change (if test cell then value cell else 0) +
        (tail.map fun entry => if test entry then value entry else 0).sum = _
      rw [ite_eq_right rejected, Fraction.Field.zero_add]
      exact sum_indicator test value tail
    | true =>
      rw [Filter.filter_cons_of_pos (predicate := test) (head := cell) (tail := tail) accepted]
      change (if test cell then value cell else 0) + (tail.map fun entry => if test entry then value entry else 0).sum =
        value cell + ((tail.filter test).map value).sum
      rw [ite_eq_left accepted]
      exact congrArg (value cell + ·) (sum_indicator test value tail)

/-- The actual undecided projected content is paid by any finite rectangles containing all undecided original tags.

The exact original cut-tree weights are counted once. Entire leaves
are paid through the same checked mesh fineness margin, so overlap
between the candidate rectangles creates no duplicate source charge.
-/
public theorem unresolvedWeight_le_cover (saved : AreaReading patch trim jet grid depth mesh)
    (cover : List Rectangle) {margin : Rational} (nonneg : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2))
    (covered : ∀ row ∈ saved.cells, row.item.unresolved = true →
      ∃ region ∈ cover, region.Contains row.item.tag.point) :
    saved.unresolvedWeight ≤
      (cover.map fun region => Rectangle.Content.boxContent (region.enlarge margin nonneg)).sum := by
  let source := fun tag => maskedValue trim jet normal grid (patch.taggedLift depth tag)
  let weight : ((box : Rectangle) × Tagged box) → Rational := fun item =>
    if meetsCover item.1 cover then Rectangle.Content.boxContent item.1 else 0
  have compare : saved.unresolvedWeight ≤ (saved.cells.map fun row => weight ⟨row.item.cell, row.item.tag⟩).sum := by
    unfold unresolvedWeight
    rw [weightedEvaluation_eq_sum]
    apply sum_le
    intro row member
    have content : row.weight = Rectangle.Content.boxContent row.item.cell :=
      congrArg (·.weight) (saved.weight_range row member)
    cases state : row.item.unresolved with
    | true =>
      obtain ⟨region, present, within⟩ := covered row member state
      change row.weight * 1 ≤
        (if meetsCover row.item.cell cover then Rectangle.Content.boxContent row.item.cell else 0)
      rw [ite_eq_left (tag_meets row.item.tag present within), content,
        Fraction.Field.mul_one_direct]
    | false =>
      change row.weight * 0 ≤
        (if meetsCover row.item.cell cover then Rectangle.Content.boxContent row.item.cell else 0)
      rw [Fraction.Field.mul_zero_direct]
      cases meetsCover row.item.cell cover
      · exact le_rfl
      · exact Rectangle.Content.boxContent_nonneg _
  have exactMeasure : (saved.cells.map fun row => weight ⟨row.item.cell, row.item.tag⟩).sum =
      mesh.selectedContent (fun cell => meetsCover cell cover) := by
    let key := fun row : Purelib.Integration.IntegrationCell (AreaLeaf patch trim jet grid depth) =>
      (⟨row.item.cell, row.item.tag⟩ : (box : Rectangle) × Tagged box)
    change (saved.cells.map (weight ∘ key)).sum = _
    rw [← Map.map_map weight key, saved.geometry source, Map.map_map]
    have reading : ((mesh.samples source).map fun sample => weight ⟨sample.box, sample.tag⟩).sum =
        ((mesh.samples source).map fun sample => if meetsCover sample.box cover then sample.weight else 0).sum := by
      apply Rat.Linear.sum_congr
      intro sample _
      unfold weight
      rw [sample.weight_eq]
    exact reading.trans ((sum_indicator _ _ _).trans
      (Mesh.selectedContent_samples mesh source (fun box => meetsCover box cover)))
  exact compare.trans (exactMeasure.trans_le (mesh.selectedContent_cover_le cover nonneg fine))

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.AreaReading
