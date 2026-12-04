module

public import Purelib.Geometry.Triangles.Radial.Strip
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
import Purelib.Data.Rat.Dyadic.Power
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Requested bounds for the collapsed part of a radial chart -/

public section

namespace Purelib.Geometry.Triangles.Radial

open Purelib.Approximation.Rational
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)

/-- A selected positive radial cut and half-width physical mesh allowance.

The source below the cut and its physical image together cost at most
five times the density bound times the cut squared. The positive first
stage leaves a proper strip on the regular side.
-/
abbrev Collar (ceiling : Rational) (current : Nat) (target : Rational) :=
  Geometric.Search.Selection (5 * ceiling) (current + 1) target

namespace Collar

variable {ceiling target : Rational} {current : Nat}

/-- Choose the first dyadic collar stage at or above the requested floor that pays the original absolute error. -/
@[expose] def choose (ceiling : Rational) (nonnegative : 0 ≤ ceiling) (current : Nat)
    (target : Rational) (positive : 0 < target) : Collar ceiling current target :=
  Geometric.Search.Selection.build (5 * ceiling)
    (Arithmetic.mul_nonneg_direct (by decide) nonnegative) (current + 1) target positive

/-- Read the scale of the interface between the collapsed and regular original source children. -/
@[expose] def cut (collar : Collar ceiling current target) : Rational := (1 / 2 : Rational) ^ collar.stage

/-- The interface is strictly past the collapsed source side. -/
theorem cut_pos (collar : Collar ceiling current target) : 0 < collar.cut :=
  Arithmetic.pow_pos_direct (by decide) _

/-- The selected cut leaves a proper regular source child. -/
theorem cut_lt_one (collar : Collar ceiling current target) : collar.cut < 1 := by
  have lower : 1 ≤ collar.stage := (Nat.succ_le_succ (Nat.zero_le current)).trans collar.lower
  have half : collar.cut ≤ (1 : Rational) / 2 :=
    (Dyadic.Power.halfPow_antitone lower).trans_eq (by decide)
  exact half.trans_lt (by decide)

/-- The selected interface cuts the original closed unit parameter box. -/
theorem cut_inside (collar : Collar ceiling current target) :
    Box.unit.xLower ≤ collar.cut ∧ collar.cut ≤ Box.unit.xUpper :=
  ⟨collar.cut_pos.le, collar.cut_lt_one.le⟩

/-- Read the allowed physical diameter of a sampled target leaf. -/
@[expose] def margin (collar : Collar ceiling current target) : Rational := collar.cut / 2

/-- The physical mesh allowance is positive at the selected cut. -/
theorem margin_pos (collar : Collar ceiling current target) : 0 < collar.margin :=
  Field.div_pos_direct collar.cut_pos (by decide)

/-- The bounded depth search for the original physical rectangle and selected collar width. -/
@[expose] def targetDepth (collar : Collar ceiling current target) (root : Box) : Nat :=
  Geometric.Search.firstQuarterBelow root.diagonalSq 0 (collar.margin ^ 2)

/-- Return the original physical rectangle's midpoint mesh at the selected collar allowance. -/
def targetMesh (collar : Collar ceiling current target) (root : Box) : Mesh root :=
  Mesh.uniform root (collar.targetDepth root)

/-- The target mesh retains every original box and tag of the selected uniform depth. -/
theorem targetMesh_eq (collar : Collar ceiling current target) (root : Box) :
    collar.targetMesh root = Mesh.uniform root (collar.targetDepth root) := by rfl

/-- The all-zero source has zero reading on every retained tagged box. -/
private theorem zeroReading {box : Box} (mesh : Mesh box) : mesh.reading (fun _ => 0) = 0 := by
  induction mesh with
  | leaf tag => exact Fraction.Field.zero_mul_direct _
  | vertical cut inside left right leftZero rightZero =>
    change left.reading _ + right.reading _ = 0
    rw [leftZero, rightZero]
    decide +kernel
  | horizontal cut inside lower upper lowerZero upperZero =>
    change lower.reading _ + upper.reading _ = 0
    rw [lowerZero, upperZero]
    decide +kernel

/-- Read the original uniform collapsed-image mask by skipping boxes past the diagonal cut.

The remaining leaves use the original lower-left tags and rectangle content.
-/
private def collapsedUniformReading (cut : Rational) (density : Canonical → Rational) :
    Nat → Box → Rational
  | 0, box =>
    (if collapsedImage cut box.anchor then density box.anchor else 0) * Box.Content.boxContent box
  | depth + 1, box =>
    if cut ≤ box.xLower + box.yLower then 0
    else
      let x := Mesh.xMidpoint box
      let y := Mesh.yMidpoint box
      let hy := Mesh.yMidpoint_inside box
      let left := box.verticalLeft x (Mesh.xMidpoint_inside box)
      let right := box.verticalRight x (Mesh.xMidpoint_inside box)
      (collapsedUniformReading cut density depth (left.horizontalLower y hy) +
        collapsedUniformReading cut density depth (left.horizontalUpper y hy)) +
      (collapsedUniformReading cut density depth (right.horizontalLower y hy) +
        collapsedUniformReading cut density depth (right.horizontalUpper y hy))

/-- The pruned traversal preserves the complete masked uniform reading. -/
private theorem collapsedUniformReading_eq (cut : Rational) (density : Canonical → Rational)
    (depth : Nat) (box : Box) :
    collapsedUniformReading cut density depth box = (Mesh.uniform box depth).reading
      (fun tag => if collapsedImage cut tag then density tag else 0) := by
  induction depth generalizing box with
  | zero => rfl
  | succ depth earlier =>
    change (if cut ≤ box.xLower + box.yLower then 0 else _) = _
    split
    next past =>
      let mesh := Mesh.uniform box (depth + 1)
      have outside (tag : Canonical) (within : box.Contains tag) :
          (if collapsedImage cut tag then density tag else 0) = 0 := by
        apply ite_eq_right
        have lower := past.trans (Arithmetic.add_le_add_direct within.1 within.2.2.1)
        exact fun active => (not_lt_of_ge lower) active.2
      exact ((mesh.reading_congr _ _ outside).trans (zeroReading mesh)).symm
    next _ =>
      let x := Mesh.xMidpoint box
      let y := Mesh.yMidpoint box
      let hx := Mesh.xMidpoint_inside box
      let hy := Mesh.yMidpoint_inside box
      let left := box.verticalLeft x hx
      let right := box.verticalRight x hx
      exact congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (earlier (left.horizontalLower y hy)) (earlier (left.horizontalUpper y hy)))
        (congrArg₂ (· + ·) (earlier (right.horizontalLower y hy)) (earlier (right.horizontalUpper y hy)))

/-- Read the original collapsed mask at the selected physical grid.

Boxes wholly beyond the radial cut contribute zero without being subdivided.
-/
def readCollapsed (collar : Collar ceiling current target) (root : Box) (density : Canonical → Rational) :
    Rational :=
  collapsedUniformReading collar.cut density (collar.targetDepth root) root

/-- The pruned collar reading exactly matches the retained physical mesh and its original mask. -/
theorem readCollapsed_eq (collar : Collar ceiling current target) (root : Box)
    (density : Canonical → Rational) :
    collar.readCollapsed root density = (collar.targetMesh root).reading
      (fun tag => if collapsedImage collar.cut tag then density tag else 0) :=
  collapsedUniformReading_eq collar.cut density (collar.targetDepth root) root

/-- The selected physical mesh pays the original mesh allowance. -/
theorem targetMesh_fine (collar : Collar ceiling current target) (root : Box) :
    (collar.targetMesh root).Fine (collar.margin ^ 2) :=
  Mesh.forTolerance_fine root _ (Arithmetic.pow_pos_direct collar.margin_pos 2)

/-- The actual allowance covers both the original collapsed child and its physical collar. -/
theorem allowance_eq_payment (collar : Collar ceiling current target) :
    collar.cut ^ 2 * ceiling + (collar.cut + 2 * collar.margin) ^ 2 * ceiling = collar.allowance := by
  have power : collar.cut ^ 2 = (1 / 4 : Rational) ^ collar.stage := by
    unfold cut
    rewrite [← pow_mul, Nat.mul_comm collar.stage 2, pow_mul]
    rfl
  rw [collar.allowance_eq, quarterRadius_eq_mul_pow, ← power]
  have double : 2 * collar.margin = collar.cut := by
    rw [margin, mul_comm]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  rw [double]
  ring1

/-- Pay the difference of the two original collapsed readings at the retained request.

The source tags use the original radial determinant. The physical mask uses
the same saved target density and retains the boundary overlap within the
selected mesh allowance.
-/
theorem difference_lt (collar : Collar ceiling current target)
    (expressions : RationalMap.Expressions map) (density : Canonical → Rational)
    {source : Mesh (Box.unit.verticalLeft collar.cut collar.cut_inside)}
    (left : Mesh.Observation source (pullbackDensity expressions density))
    {root : Box} {mesh : Mesh root} (physical : Mesh.Observation mesh density)
    (fine : mesh.Fine (collar.margin ^ 2)) (nonnegative : 0 ≤ ceiling)
    (bounded : ∀ tag, -ceiling ≤ density tag ∧ density tag ≤ ceiling) :
    Fraction.abs (left.total - (physical.mask (collapsedImage collar.cut)).total) < target := by
  have sourceBound := collapsedChild_total_bounds expressions density collar.cut collar.cut_inside left
    nonnegative (fun tag _ => bounded tag)
  have physicalBound := collapsedImage_mask_bounds physical collar.cut collar.cut_pos.le collar.margin_pos.le
    nonnegative fine (fun entry _ => entry.value_eq.symm ▸ bounded entry.tag.point)
  have sourcePaid : Fraction.abs left.total ≤ collar.cut ^ 2 * ceiling :=
    Basic.max_le sourceBound.2 ((Arithmetic.neg_le_neg_direct sourceBound.1).trans_eq (by ring1))
  have physicalPaid : Fraction.abs (physical.mask (collapsedImage collar.cut)).total ≤
      (collar.cut + 2 * collar.margin) ^ 2 * ceiling :=
    Basic.max_le physicalBound.2 ((Arithmetic.neg_le_neg_direct physicalBound.1).trans_eq (by ring1))
  let collapsed := (physical.mask (collapsedImage collar.cut)).total
  have paid : Fraction.abs (left.total - collapsed) ≤
      collar.cut ^ 2 * ceiling + (collar.cut + 2 * collar.margin) ^ 2 * ceiling := by
    rw [show left.total - collapsed = left.total + -collapsed by ring1]
    exact (Bounds.Abs.abs_add_le_direct _ _).trans
      (Arithmetic.add_le_add_direct sourcePaid ((Bounds.Abs.abs_neg_direct _).trans_le physicalPaid))
  exact (paid.trans_eq collar.allowance_eq_payment).trans_lt collar.accurate

end Collar

end Purelib.Geometry.Triangles.Radial

end
