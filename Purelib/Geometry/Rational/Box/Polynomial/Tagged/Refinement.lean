module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
import Purelib.Approximation.Gaussian.Geometric.Refinement
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Direct refinement of tagged rectangular readings -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Rational

/-- A bounded source has a bounded signed reading on the original cut tree.

The same root-box bounds apply to every retained leaf tag, and exact content
additivity combines the ordered child readings.
-/
theorem reading_between {box : Box} (mesh : Mesh box) (source : Canonical → Rational)
    (lower upper : Rational)
    (bounds : ∀ point : Canonical, box.Contains point → lower ≤ source point ∧ source point ≤ upper) :
    lower * Box.Content.boxContent box ≤ mesh.reading source ∧
      mesh.reading source ≤ upper * Box.Content.boxContent box := by
  induction mesh with
  | @leaf leafBox tag =>
      have values := bounds tag.point tag.inside
      exact ⟨Arithmetic.mul_le_mul_of_nonneg_right_direct values.1 (Box.Content.boxContent_nonneg leafBox),
        Arithmetic.mul_le_mul_of_nonneg_right_direct values.2 (Box.Content.boxContent_nonneg leafBox)⟩
  | @vertical parent cut inside left right leftIH rightIH =>
      have first := leftIH (fun point member => bounds point ((parent.verticalLeft_refines cut inside).contains member))
      have last := rightIH (fun point member =>
        bounds point ((parent.verticalRight_refines cut inside).contains member))
      have area := Box.Content.vertical_content_add parent cut inside
      change lower * Box.Content.boxContent parent ≤ left.reading source + right.reading source ∧
        left.reading source + right.reading source ≤ upper * Box.Content.boxContent parent
      constructor
      · calc
          _ = lower * Box.Content.boxContent _ + lower * Box.Content.boxContent _ := by rw [← area]; ring1
          _ ≤ _ := Arithmetic.add_le_add_direct first.1 last.1
      · calc
          _ ≤ upper * Box.Content.boxContent _ + upper * Box.Content.boxContent _ :=
            Arithmetic.add_le_add_direct first.2 last.2
          _ = _ := by rw [← area]; ring1
  | @horizontal parent cut inside lowerMesh upperMesh lowerIH upperIH =>
      have first := lowerIH (fun point member =>
        bounds point ((parent.horizontalLower_refines cut inside).contains member))
      have last := upperIH (fun point member =>
        bounds point ((parent.horizontalUpper_refines cut inside).contains member))
      have area := Box.Content.horizontal_content_add parent cut inside
      change lower * Box.Content.boxContent parent ≤ lowerMesh.reading source + upperMesh.reading source ∧
        lowerMesh.reading source + upperMesh.reading source ≤ upper * Box.Content.boxContent parent
      constructor
      · calc
          _ = lower * Box.Content.boxContent _ + lower * Box.Content.boxContent _ := by rw [← area]; ring1
          _ ≤ _ := Arithmetic.add_le_add_direct first.1 last.1
      · calc
          _ ≤ upper * Box.Content.boxContent _ + upper * Box.Content.boxContent _ :=
            Arithmetic.add_le_add_direct first.2 last.2
          _ = _ := by rw [← area]; ring1

/-- Replace each original leaf by its four midpoint children, preserving cut order. -/
@[expose] def refineOnce {box : Box} : Mesh box → Mesh box
  | .leaf _ => uniform box 1
  | .vertical cut inside left right => .vertical cut inside left.refineOnce right.refineOnce
  | .horizontal cut inside lower upper => .horizontal cut inside lower.refineOnce upper.refineOnce

/-- Each original leaf controls source variation from its own retained tag. -/
@[expose] def Oscillates {box : Box} (mesh : Mesh box) (source : Canonical → Rational)
    (radius : Rational) : Prop :=
  match mesh with
  | .leaf tag => ∀ point : Canonical, box.Contains point →
      -radius ≤ source point - source tag.point ∧ source point - source tag.point ≤ radius
  | .vertical _ _ left right => left.Oscillates source radius ∧ right.Oscillates source radius
  | .horizontal _ _ lower upper => lower.Oscillates source radius ∧ upper.Oscillates source radius

/-- A direct leaf oscillation payment bounds the original and once-refined readings.

The refinement reads the source at its actual new tags. Its error is paid by
original leaf variation and exact box content, without a polynomial moment or
an existing integration certificate.
-/
theorem refineOnce_reading_bounds {box : Box} (mesh : Mesh box) (source : Canonical → Rational)
    (radius : Rational) (paid : mesh.Oscillates source radius) :
    -(radius * Box.Content.boxContent box) ≤ mesh.refineOnce.reading source - mesh.reading source ∧
      mesh.refineOnce.reading source - mesh.reading source ≤ radius * Box.Content.boxContent box := by
  induction mesh with
  | @leaf leafBox tag =>
      have localBounds : ∀ point : Canonical, leafBox.Contains point →
          source tag.point - radius ≤ source point ∧ source point ≤ source tag.point + radius := by
        intro point inside
        have variation := paid point inside
        constructor
        · calc
            _ = -radius + source tag.point := by ring1
            _ ≤ (source point - source tag.point) + source tag.point :=
              Arithmetic.add_le_add_right_direct variation.1 _
            _ = _ := by ring1
        · calc
            _ = (source point - source tag.point) + source tag.point := by ring1
            _ ≤ radius + source tag.point := Arithmetic.add_le_add_right_direct variation.2 _
            _ = _ := by ring1
      have bounds := (uniform leafBox 1).reading_between source (source tag.point - radius)
        (source tag.point + radius) localBounds
      change -(radius * Box.Content.boxContent leafBox) ≤
          (uniform leafBox 1).reading source - source tag.point * Box.Content.boxContent leafBox ∧
        (uniform leafBox 1).reading source - source tag.point * Box.Content.boxContent leafBox ≤
          radius * Box.Content.boxContent leafBox
      constructor
      · calc
          _ = (source tag.point - radius) * Box.Content.boxContent leafBox -
              source tag.point * Box.Content.boxContent leafBox := by ring1
          _ ≤ (uniform leafBox 1).reading source - source tag.point * Box.Content.boxContent leafBox :=
            Arithmetic.add_le_add_right_direct bounds.1 _
      · calc
          _ ≤ (source tag.point + radius) * Box.Content.boxContent leafBox -
              source tag.point * Box.Content.boxContent leafBox :=
            Arithmetic.add_le_add_right_direct bounds.2 _
          _ = _ := by ring1
  | @vertical parent cut inside left right leftIH rightIH =>
      have first := leftIH paid.1
      have last := rightIH paid.2
      have area := Box.Content.vertical_content_add parent cut inside
      change -(radius * Box.Content.boxContent parent) ≤
          (left.refineOnce.reading source + right.refineOnce.reading source) -
            (left.reading source + right.reading source) ∧
        (left.refineOnce.reading source + right.refineOnce.reading source) -
            (left.reading source + right.reading source) ≤ radius * Box.Content.boxContent parent
      constructor
      · calc
          _ = -(radius * Box.Content.boxContent _) + -(radius * Box.Content.boxContent _) := by rw [← area]; ring1
          _ ≤ _ := Arithmetic.add_le_add_direct first.1 last.1
          _ = _ := by ring1
      · calc
          _ = (left.refineOnce.reading source - left.reading source) +
              (right.refineOnce.reading source - right.reading source) := by ring1
          _ ≤ _ := Arithmetic.add_le_add_direct first.2 last.2
          _ = _ := by rw [← area]; ring1
  | @horizontal parent cut inside lower upper lowerIH upperIH =>
      have first := lowerIH paid.1
      have last := upperIH paid.2
      have area := Box.Content.horizontal_content_add parent cut inside
      change -(radius * Box.Content.boxContent parent) ≤
          (lower.refineOnce.reading source + upper.refineOnce.reading source) -
            (lower.reading source + upper.reading source) ∧
        (lower.refineOnce.reading source + upper.refineOnce.reading source) -
            (lower.reading source + upper.reading source) ≤ radius * Box.Content.boxContent parent
      constructor
      · calc
          _ = -(radius * Box.Content.boxContent _) + -(radius * Box.Content.boxContent _) := by rw [← area]; ring1
          _ ≤ _ := Arithmetic.add_le_add_direct first.1 last.1
          _ = _ := by ring1
      · calc
          _ = (lower.refineOnce.reading source - lower.reading source) +
              (upper.refineOnce.reading source - upper.reading source) := by ring1
          _ ≤ _ := Arithmetic.add_le_add_direct first.2 last.2
          _ = _ := by rw [← area]; ring1

/-- Refining the uniform depth once gives the next original uniform depth. -/
theorem uniform_refineOnce (box : Box) (depth : Nat) :
    (uniform box depth).refineOnce = uniform box (depth + 1) := by
  induction depth generalizing box with
  | zero => rfl
  | succ depth ih =>
      dsimp only [uniform, refineOnce]
      rw [ih, ih, ih, ih]
      rfl

/-- The adjacent uniform readings are paid by their original leaf oscillation. -/
theorem uniform_adjacent_bounds (box : Box) (source : Canonical → Rational) (depth : Nat)
    (radius : Rational) (paid : (uniform box depth).Oscillates source radius) :
    -(radius * Box.Content.boxContent box) ≤
        (uniform box (depth + 1)).reading source - (uniform box depth).reading source ∧
      (uniform box (depth + 1)).reading source - (uniform box depth).reading source ≤
        radius * Box.Content.boxContent box := by
  have result := (uniform box depth).refineOnce_reading_bounds source radius paid
  rw [uniform_refineOnce] at result
  exact result

/-- A pairwise squared source estimate and leaf size bound pay the actual leaf tags.

The estimate is on the root box, while each movement uses the retained leaf's
own diagonal. The radius must explicitly pay the product of slope and size.
-/
theorem oscillates_of_fine {root box : Box} (mesh : Mesh box) (refines : box.Refines root)
    (source : Canonical → Rational) (slope distance radius : Rational)
    (slopeNonnegative : 0 ≤ slope) (radiusNonnegative : 0 ≤ radius)
    (estimate : ∀ left right : Canonical, root.Contains left → root.Contains right →
      (source left - source right) ^ 2 ≤
        slope * ((left.re - right.re) ^ 2 + (left.im - right.im) ^ 2))
    (fine : mesh.Fine distance) (payment : slope * distance ≤ radius ^ 2) :
    mesh.Oscillates source radius := by
  induction mesh with
  | @leaf leafBox tag =>
      intro point inside
      have movement := leafBox.normSq_sub_le_diagonalSq inside tag.inside
      have movement' : (point.re - tag.point.re) ^ 2 + (point.im - tag.point.im) ^ 2 ≤ distance := by
        change _ ≤ leafBox.diagonalSq at movement
        exact movement.trans fine
      have square := (estimate point tag.point (refines.contains inside) (refines.contains tag.inside)).trans
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct movement' slopeNonnegative).trans payment)
      exact ⟨Arithmetic.neg_le_of_sq_le_sq_direct radiusNonnegative square,
        Arithmetic.le_of_sq_le_sq_direct radiusNonnegative square⟩
  | @vertical parent cut inside left right leftIH rightIH =>
      exact ⟨leftIH ((parent.verticalLeft_refines cut inside).trans refines) fine.1,
        rightIH ((parent.verticalRight_refines cut inside).trans refines) fine.2⟩
  | @horizontal parent cut inside lower upper lowerIH upperIH =>
      exact ⟨lowerIH ((parent.horizontalLower_refines cut inside).trans refines) fine.1,
        upperIH ((parent.horizontalUpper_refines cut inside).trans refines) fine.2⟩

/-- The actual uniform leaves have half-power source oscillation.

The initial radius explicitly pays the root squared diagonal and the
pairwise source slope. Every later payment uses the original midpoint tree.
-/
theorem uniform_oscillates (box : Box) (source : Canonical → Rational)
    (slope radius : Rational) (slopeNonnegative : 0 ≤ slope) (radiusNonnegative : 0 ≤ radius)
    (estimate : ∀ left right : Canonical, box.Contains left → box.Contains right →
      (source left - source right) ^ 2 ≤
        slope * ((left.re - right.re) ^ 2 + (left.im - right.im) ^ 2))
    (payment : slope * box.diagonalSq ≤ radius ^ 2) (depth : Nat) :
    (uniform box depth).Oscillates source (radius * (1 / 2 : Rational) ^ depth) := by
  have halfNonnegative : 0 ≤ (1 / 2 : Rational) ^ depth :=
    Arithmetic.pow_nonneg_direct (by decide) depth
  have radiusNonnegative' : 0 ≤ radius * (1 / 2 : Rational) ^ depth :=
    Arithmetic.mul_nonneg_direct radiusNonnegative halfNonnegative
  have quarterNonnegative : 0 ≤ (1 / 4 : Rational) ^ depth :=
    Arithmetic.pow_nonneg_direct (by decide) depth
  have scaledPayment : slope * quarterRadius box.diagonalSq depth ≤
      (radius * (1 / 2 : Rational) ^ depth) ^ 2 := by
    rewrite [quarterRadius_eq_mul_pow]
    calc
      _ = (slope * box.diagonalSq) * (1 / 4 : Rational) ^ depth := by ring1
      _ ≤ radius ^ 2 * (1 / 4 : Rational) ^ depth :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct payment quarterNonnegative
      _ = (radius * (1 / 2 : Rational) ^ depth) ^ 2 := by
        rewrite [← Dyadic.half_pow_sq depth]
        ring1
  exact (uniform box depth).oscillates_of_fine (box.refines_refl) source slope _ _
    slopeNonnegative radiusNonnegative' estimate (uniform_fine box depth) scaledPayment

/-- Every later original uniform reading has a geometrically shrinking squared difference.

The source estimate and initial scale payment are explicit. Both readings use
the original signed content and the actual tags retained by their midpoint trees.
-/
theorem uniform_later_reading_sq_le (box : Box) (source : Canonical → Rational)
    (slope radius : Rational) (slopeNonnegative : 0 ≤ slope) (radiusNonnegative : 0 ≤ radius)
    (estimate : ∀ left right : Canonical, box.Contains left → box.Contains right →
      (source left - source right) ^ 2 ≤
        slope * ((left.re - right.re) ^ 2 + (left.im - right.im) ^ 2))
    (payment : slope * box.diagonalSq ≤ radius ^ 2) {earlier later : Nat} (ordered : earlier ≤ later) :
    ((uniform box later).reading source - (uniform box earlier).reading source) ^ 2 ≤
      quarterRadius (4 * (radius * Box.Content.boxContent box) ^ 2) earlier := by
  let sample : Nat → Canonical := fun depth => ⟨(uniform box depth).reading source, 0⟩
  have scaleNonnegative : 0 ≤ (radius * Box.Content.boxContent box) ^ 2 :=
    Arithmetic.sq_nonneg_direct _
  have adjacent : ∀ depth, Purelib.Data.Gaussian.Norm.Basic.normSq (sample (depth + 1) - sample depth) ≤
      quarterRadius ((radius * Box.Content.boxContent box) ^ 2) depth := by
    intro depth
    have paid := uniform_adjacent_bounds box source depth (radius * (1 / 2 : Rational) ^ depth)
      (uniform_oscillates box source slope radius slopeNonnegative radiusNonnegative estimate payment depth)
    have square := Bounds.Square.sq_le_sq_of_bounds paid.1 paid.2
    have same : Purelib.Data.Gaussian.Norm.Basic.normSq (sample (depth + 1) - sample depth) =
        ((uniform box (depth + 1)).reading source - (uniform box depth).reading source) ^ 2 := by
      change ((uniform box (depth + 1)).reading source - (uniform box depth).reading source) ^ 2 +
        ((0 : Rational) - 0) ^ 2 = _
      ring1
    rewrite [same, quarterRadius_eq_mul_pow]
    apply square.trans_eq
    rewrite [← Dyadic.half_pow_sq depth]
    ring1
  have result := Purelib.Approximation.Gaussian.Geometric.GeometricApproximation.later_close_of_adjacent
    sample ((radius * Box.Content.boxContent box) ^ 2) scaleNonnegative adjacent ordered
  have same : Purelib.Data.Gaussian.Norm.Basic.normSq (sample later - sample earlier) =
      ((uniform box later).reading source - (uniform box earlier).reading source) ^ 2 := by
    change ((uniform box later).reading source - (uniform box earlier).reading source) ^ 2 +
      ((0 : Rational) - 0) ^ 2 = _
    ring1
  rewrite [same] at result
  exact result

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

end
