module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.UniformBracket
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Uniform original graph heights over a projected tagged rectangle -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational renaming Box → Rectangle
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Tagged)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {ambient : Box} {normal : Fin 3}
variable {patch : Patch equation ambient normal} {cell : Rectangle}

/-- The original projected rectangle and normal interval determine one ambient prism. -/
public def projectedPrism (normal : Fin 3) (cell : Rectangle) (height : Bounds) : Box :=
  ⟨fun axis => if axis = normal then height else
    if axis = (graphAxes normal).t then ⟨cell.xLower, cell.xUpper, cell.x_valid⟩
    else ⟨cell.yLower, cell.yUpper, cell.y_valid⟩⟩

/-- The prism reads the supplied height interval along the original normal. -/
public theorem projectedPrism_normal (normal : Fin 3) (cell : Rectangle) (height : Bounds) :
    (projectedPrism normal cell height).axis normal = height := by
  exact ite_eq_left rfl

/-- The first transverse coordinate reads the original horizontal interval. -/
private theorem projectedPrism_first (normal : Fin 3) (cell : Rectangle) (height : Bounds) :
    (projectedPrism normal cell height).axis (graphAxes normal).t =
      ⟨cell.xLower, cell.xUpper, cell.x_valid⟩ := by
  show (if (graphAxes normal).t = normal then height else if (graphAxes normal).t = (graphAxes normal).t then
    _ else _) = _
  rw [ite_eq_right (graphAxes_distinct normal).2.1, ite_eq_left rfl]

/-- The second transverse coordinate reads the original vertical interval. -/
private theorem projectedPrism_last (normal : Fin 3) (cell : Rectangle) (height : Bounds) :
    (projectedPrism normal cell height).axis (graphAxes normal).r =
      ⟨cell.yLower, cell.yUpper, cell.y_valid⟩ := by
  show (if (graphAxes normal).r = normal then height else if (graphAxes normal).r = (graphAxes normal).t then
    _ else _) = _
  rw [ite_eq_right (graphAxes_distinct normal).2.2, ite_eq_right (graphAxes_distinct normal).1.symm]

/-- A projected subcell with a normal subinterval stays in the original chart. -/
public theorem projectedPrism_refines (patch : Patch equation ambient normal) (cell : Rectangle)
    (nested : cell.Refines patch.parameterBox) {height : Bounds} (heightNested : height.Refines (ambient.axis normal)) :
    (projectedPrism normal cell height).Refines ambient := by
  intro axis
  rcases graphAxes_complete normal axis with rfl | rfl | rfl
  · rw [projectedPrism_first]
    exact ⟨nested.1, nested.2.1⟩
  · rw [projectedPrism_last]
    exact ⟨nested.2.2.1, nested.2.2.2⟩
  · rw [projectedPrism_normal]
    exact heightNested

/-- A point over the original projected cell is in the prism if its normal clock is retained. -/
public theorem projectedPrism_contains (patch : Patch equation ambient normal) {point : Fin 3 → Rational}
    {height : Bounds} (projected : cell.Contains ⟨(patch.project point).x, (patch.project point).y⟩)
    (inHeight : height.Contains (point normal)) : (projectedPrism normal cell height).Contains point := by
  intro axis
  rcases graphAxes_complete normal axis with rfl | rfl | rfl
  · rw [projectedPrism_first]
    exact ⟨projected.1, projected.2.1⟩
  · rw [projectedPrism_last]
    exact ⟨projected.2.2.1, projected.2.2.2⟩
  · rw [projectedPrism_normal]
    exact inHeight

/-- A checked projected prism covers the normal coordinate of every original graph zero above its cell. -/
public theorem UniformBracket.projected_contains {height : Bounds}
    (saved : patch.UniformBracket (projectedPrism normal cell height)) {point : Fin 3 → Rational}
    (inside : ambient.Contains point) (zero : equation.eval point = 0)
    (projected : cell.Contains ⟨(patch.project point).x, (patch.project point).y⟩) :
    (projectedPrism normal cell height).Contains point := by
  let anchor (axis : Fin 3) := if axis = normal then height.lower else point axis
  have base : patch.project anchor = patch.project point := by
    change (⟨anchor (graphAxes normal).t, anchor (graphAxes normal).r⟩ : Plane.Point Rational) = _
    unfold anchor
    rw [ite_eq_right (graphAxes_distinct normal).2.1, ite_eq_right (graphAxes_distinct normal).2.2]
    rfl
  have anchorHeight : anchor normal = height.lower := ite_eq_left rfl
  have anchorInside : (projectedPrism normal cell height).Contains anchor :=
    patch.projectedPrism_contains (base.symm ▸ projected) (anchorHeight.symm ▸ ⟨le_rfl, height.valid⟩)
  let here := saved.tests.refines.contains anchorInside
  let fiber := patch.fiber (patch.project anchor) (patch.project_inside here)
  let bracket := saved.bracketAt anchorInside
  have inChart : bracket.interval.Refines (ambient.axis normal) := by
    change (saved.bracketAt anchorInside).interval.Refines _
    rw [saved.bracketAt_interval]
    exact saved.tests.refines normal
  have same (axis : Fin 3) : fiber.point (point normal) axis = point axis := by
    by_cases selected : axis = normal
    · subst axis
      exact fiber.point_direction _
    · exact (fiber.point_transverse _ _ selected).trans ((fiber.point_transverse _ _ selected).symm.trans
        ((patch.fiber_project_point here axis).trans (ite_eq_right selected)))
  have covered := (patch.tests.secants normal).zero_inside (fiber := fiber) patch.orientation bracket
    inChart (inside normal) ((equation.eval_congr _ _ same).trans zero)
  change (saved.bracketAt anchorInside).interval.Contains _ at covered
  rw [saved.bracketAt_interval, projectedPrism_normal] at covered
  exact patch.projectedPrism_contains projected covered

/-- The original lower tag point of the projected cell belongs to the original graph base. -/
public theorem contains_tag_of_refines (patch : Patch equation ambient normal)
    (nested : cell.Refines patch.parameterBox) (tag : Tagged cell) :
    patch.Contains ⟨tag.point.re, tag.point.im⟩ :=
  (patch.parameterBox_contains tag.point).mp (nested.contains tag.inside)

/-- Expand a saved normal bracket using the original transverse secant budgets.

The extension is clamped to the original normal interval. Its role is
to propose whole-cell faces for an independent original equation test.
-/
private def expandedHeight (patch : Patch equation ambient normal) (cell : Rectangle) (selected : Bounds)
    (inside : selected.Refines (ambient.axis normal)) :
    {span : Bounds // span.Refines (ambient.axis normal) ∧ selected.Refines span} := by
  let axes := graphAxes normal
  let horizontal := (cell.xUpper - cell.xLower) * (patch.tests.secants axes.t).range.magnitude
  let vertical := (cell.yUpper - cell.yLower) * (patch.tests.secants axes.r).range.magnitude
  let padding := max 0 ((horizontal + vertical) / patch.orientation.margin + selected.width)
  let clamp := ambient.axis normal
  let first := max clamp.lower (selected.lower - padding)
  let last := min clamp.upper (selected.upper + padding)
  have positive : 0 ≤ padding := Basic.le_max_left _ _
  have left : first ≤ selected.lower := Basic.max_le inside.1
    ((Arithmetic.sub_le_sub_left_direct positive selected.lower).trans_eq
      (show selected.lower - 0 = selected.lower by ring1))
  have right : selected.upper ≤ last := Basic.le_min inside.2
    ((show selected.upper + 0 = selected.upper by ring1).symm.trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) positive))
  exact ⟨⟨first, last, left.trans (selected.valid.trans right)⟩,
    ⟨Basic.le_max_left _ _, Basic.min_le_left _ _⟩, ⟨left, right⟩⟩

set_option genInjectivity false in
/-- A whole-cell height attempt retains the original tagged graph bracket and actual proposed face tests. -/
public structure ProjectedHeight (patch : Patch equation ambient normal) {cell : Rectangle}
    (tag : Tagged cell) (depth : Nat) where
  /-- The exact original leaf is a projected subcell of the graph. -/
  nested : cell.Refines patch.parameterBox
  /-- The actual original tagged fiber at the chosen depth. -/
  selected : Bracket ((patch.tests.secants normal).orientedEval
    (fiber := patch.fiber ⟨tag.point.re, tag.point.im⟩ (contains_tag_of_refines patch nested tag))
    patch.orientation) 0
  /-- The selected bracket was obtained by refinement on the exact original graph map. -/
  selected_eq : selected =
    patch.selectedBracket ⟨tag.point.re, tag.point.im⟩ (contains_tag_of_refines patch nested tag) depth
  /-- The proposed height interval for all of the original projected cell. -/
  proposed : Bounds
  /-- The finite original anchor bracket is contained in the proposed height interval. -/
  selected_in : selected.interval.Refines proposed
  /-- The original face tests over both sides of the proposed prism. -/
  tests : UniformBracket.Tests equation ambient (projectedPrism normal cell proposed) normal
  /-- The exact original face tests have either accepted the proposal or preserved the first failure. -/
  outcome : UniformBracket.Outcome patch tests
  /-- The outcome is the executable sign check on the retained original face readings. -/
  outcome_eq : outcome = tests.check patch

namespace ProjectedHeight

variable {tag : Tagged cell} {depth : Nat}

/-- Compute the actual tag bracket once, propose a whole-cell span, and check both original faces. -/
public def inspect (patch : Patch equation ambient normal) (tag : Tagged cell) (depth : Nat)
    (nested : cell.Refines patch.parameterBox) : ProjectedHeight patch tag depth :=
  let base := contains_tag_of_refines patch nested tag
  let selected := patch.selectedBracket ⟨tag.point.re, tag.point.im⟩ base depth
  let proposed := expandedHeight patch cell selected.interval (patch.selectedBracket_refines _ base depth)
  let tests := UniformBracket.Tests.ofRegion equation normal
    (patch.projectedPrism_refines cell nested proposed.property.1)
  ⟨nested, selected, rfl, proposed.val, proposed.property.2, tests, tests.check patch, rfl⟩

/-- The certified proposal supplies a smaller span, with the original chart span available on failure. -/
public def span (saved : ProjectedHeight patch tag depth) : Bounds :=
  match saved.outcome with
  | .ready _ _ => saved.proposed
  | .unresolved _ _ => ambient.axis normal

/-- The original finite lifted point uses the cached lower clock. -/
public def point (saved : ProjectedHeight patch tag depth) : Fin 3 → Rational :=
  let fiber := patch.fiber ⟨tag.point.re, tag.point.im⟩ (contains_tag_of_refines patch saved.nested tag)
  fiber.point saved.selected.interval.lower

/-- This is the exact original finite lift at the original retained tag. -/
public theorem point_eq (saved : ProjectedHeight patch tag depth) :
    saved.point = patch.liftAt ⟨tag.point.re, tag.point.im⟩ (contains_tag_of_refines patch saved.nested tag) depth := by
  unfold point
  rw [saved.selected_eq, patch.liftAt_eq_fiber]

/-- The retained ambient prism for the original projected cell. -/
public def region (saved : ProjectedHeight patch tag depth) : Box :=
  projectedPrism normal cell saved.span

/-- The retained prism fits the original graph chart. -/
public theorem region_refines (saved : ProjectedHeight patch tag depth) : saved.region.Refines ambient := by
  unfold region span
  cases saved.outcome with
  | ready _ _ => exact saved.tests.refines
  | unresolved _ _ =>
    exact patch.projectedPrism_refines cell saved.nested (height := ambient.axis normal) ⟨le_rfl, le_rfl⟩

/-- The retained finite rational lift belongs to the same prism as every classified root. -/
public theorem point_inside (saved : ProjectedHeight patch tag depth) : saved.region.Contains saved.point := by
  have projected : cell.Contains ⟨(patch.project saved.point).x, (patch.project saved.point).y⟩ := by
    rw [saved.point_eq, patch.liftAt_project]
    exact tag.inside
  have lower : saved.point normal = saved.selected.interval.lower :=
    (patch.fiber _ (contains_tag_of_refines patch saved.nested tag)).point_direction _
  have rootInside : saved.span.Contains (saved.point normal) := by
    rw [lower]
    unfold span
    cases saved.outcome with
    | ready _ _ => exact ⟨saved.selected_in.1, saved.selected.interval.valid.trans saved.selected_in.2⟩
    | unresolved _ _ =>
      rw [saved.selected_eq]
      have within := patch.selectedBracket_refines _ (contains_tag_of_refines patch saved.nested tag) depth
      let selected := patch.selectedBracket _ (contains_tag_of_refines patch saved.nested tag) depth
      exact ⟨within.1, selected.interval.valid.trans within.2⟩
  exact patch.projectedPrism_contains projected rootInside

/-- Every exact original graph zero projecting into the cell belongs to its retained prism. -/
public theorem root_inside (saved : ProjectedHeight patch tag depth) {root : Fin 3 → Rational}
    (inside : ambient.Contains root) (zero : equation.eval root = 0)
    (projected : cell.Contains ⟨(patch.project root).x, (patch.project root).y⟩) : saved.region.Contains root := by
  unfold region span
  cases saved.outcome with
  | ready certified _ => exact certified.projected_contains inside zero projected
  | unresolved _ _ => exact patch.projectedPrism_contains projected (inside normal)

end ProjectedHeight

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
