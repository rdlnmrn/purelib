module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Trim
-- The case readbacks below use the original mask range and retained unresolved predicate.
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! # Exact kept readings and omission bounds on the original implicit trim area cells -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.List.Rat.Linear (sum_add sum_congr sum_le)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Integration (IntegrationCell weightedEvaluation weightedEvaluation_eq_sum weightedEvaluation_abs_sub_le)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {ambient : Box} {normal : Fin 3}
variable {patch : Patch equation ambient normal} {first : DerivativeRanges equation ambient}
variable {jet : PolynomialJet first} {grid : Quadrature} {depth : Nat}
variable {mesh : Mesh patch.parameterBox}

namespace AreaLeaf

/-- Keep the supplied signed reading only on a cell whose actual trim stays nonpositive. -/
@[expose] public def interior (leaf : AreaLeaf patch trim jet grid depth) (reading : Rational) : Rational :=
  match leaf.mask with
  | .kept _ => reading
  | .discarded _ | .unresolved _ _ => 0

/-- The exact remaining possible trim contact on an unresolved source leaf includes zero. -/
public theorem trim_zero_possible (leaf : AreaLeaf patch trim jet grid depth) (uncertain : leaf.unresolved = true) :
    leaf.trimRange.range.Contains 0 := by
  unfold unresolved at uncertain
  cases selected : leaf.mask with
  | unresolved lower upper => exact ⟨lower, upper.le⟩
  | kept _ | discarded _ =>
    rw [selected] at uncertain
    exact Bool.noConfusion uncertain

/-- The actual trim residual anywhere in an unresolved prism is bounded by its own stored range width. -/
public theorem abs_trim_le_width (leaf : AreaLeaf patch trim jet grid depth) (uncertain : leaf.unresolved = true)
    {point : Fin 3 → Rational} (inside : leaf.height.region.Contains point) :
    Fraction.abs (trim.eval point) ≤ leaf.trimRange.range.width := by
  have paid := leaf.trimRange.range.abs_sub_le_width (leaf.trimRange.contains inside)
    (leaf.trim_zero_possible uncertain)
  have difference : trim.eval point - 0 = trim.eval point := by ring1
  exact (congrArg Fraction.abs difference) ▸ paid

/-- Pay only original cells with a trim sign that has yet to be decided. -/
public def omissionMagnitude (leaf : AreaLeaf patch trim jet grid depth) : Rational :=
  if leaf.unresolved then leaf.range.magnitude else 0

/-- Pay only curvature variation inside cells entirely retained by the original trim. -/
public def keptOscillation (leaf : AreaLeaf patch trim jet grid depth) : Rational :=
  match leaf.mask with
  | .kept _ => leaf.curvature.width
  | .discarded _ | .unresolved _ _ => 0

/-- Omitting uncertain cells changes the original signed value by at most its retained omitted magnitude. -/
public theorem value_sub_interior_le (leaf : AreaLeaf patch trim jet grid depth) :
    Fraction.abs (leaf.value - leaf.interior leaf.value) ≤ leaf.omissionMagnitude := by
  have paid := leaf.value_contains
  unfold interior omissionMagnitude unresolved
  cases selected : leaf.mask with
  | kept _ =>
    rw [show leaf.value - leaf.value = 0 by ring1]
    exact (by decide +kernel : Fraction.abs (0 : Rational) ≤ 0)
  | discarded _ =>
    have zero : leaf.value = 0 := by
      unfold range at paid
      rw [selected] at paid
      exact Basic.le_antisymm _ _ paid.2 paid.1
    rw [zero]
    exact (by decide +kernel : Fraction.abs ((0 : Rational) - 0) ≤ 0)
  | unresolved _ _ =>
    rw [show leaf.value - 0 = leaf.value by ring1]
    exact leaf.range.abs_le_magnitude paid

/-- Any compatible masked value differs from an interior reading by the kept oscillation and omitted magnitude. -/
public theorem sub_interior_le (leaf : AreaLeaf patch trim jet grid depth) {actual reading : Rational}
    (original : leaf.range.Contains actual) (inside : leaf.curvature.Contains reading) :
    Fraction.abs (actual - leaf.interior reading) ≤ leaf.keptOscillation + leaf.omissionMagnitude := by
  unfold interior keptOscillation omissionMagnitude unresolved
  cases selected : leaf.mask with
  | kept _ =>
    unfold range at original
    rw [selected] at original
    exact (leaf.curvature.abs_sub_le_width original inside).trans_eq
      (show leaf.curvature.width = leaf.curvature.width + 0 by ring1)
  | discarded _ =>
    have zero : actual = 0 := by
      unfold range at original
      rw [selected] at original
      exact Basic.le_antisymm _ _ original.2 original.1
    rw [zero]
    exact (by decide +kernel : Fraction.abs ((0 : Rational) - 0) ≤ 0 + 0)
  | unresolved _ _ =>
    rw [show actual - 0 = actual by ring1]
    exact (leaf.range.abs_le_magnitude original).trans_eq
      (show leaf.range.magnitude = 0 + leaf.range.magnitude by ring1)

end AreaLeaf

/-- Compare two weighted folds pointwise through their original nonnegative cells. -/
private theorem weighted_le {α : Type} (first last : α → Rational) (cells : List (IntegrationCell α))
    (paid : ∀ cell ∈ cells, first cell.item ≤ last cell.item) :
    weightedEvaluation first cells ≤ weightedEvaluation last cells := by
  rw [weightedEvaluation_eq_sum, weightedEvaluation_eq_sum]
  exact sum_le _ _ cells (fun cell present =>
    Arithmetic.mul_le_mul_of_nonneg_left_direct (paid cell present) cell.weight_nonnegative)

/-- Addition commutes with the same retained weighted evaluation. -/
private theorem weighted_add {α : Type} (first last : α → Rational) (cells : List (IntegrationCell α)) :
    weightedEvaluation (fun item => first item + last item) cells =
      weightedEvaluation first cells + weightedEvaluation last cells := by
  rw [weightedEvaluation_eq_sum, weightedEvaluation_eq_sum, weightedEvaluation_eq_sum, ← sum_add]
  exact sum_congr _ _ cells (fun entry _ => by ring1)

namespace AreaReading

/-- The signed finite interior quadrature on the actual retained cells, with only proved kept cells contributing. -/
@[expose] public def interior (saved : AreaReading patch trim jet grid depth mesh)
    (read : AreaLeaf patch trim jet grid depth → Rational) : Rational :=
  weightedEvaluation (fun leaf => leaf.interior (read leaf)) saved.cells

/-- The exact weighted bound for all signed contributions on the original undecided trim cells. -/
public def omissionBound (saved : AreaReading patch trim jet grid depth mesh) : Rational :=
  weightedEvaluation AreaLeaf.omissionMagnitude saved.cells

/-- The exact weighted curvature variation of retained interior cells. -/
public def interiorOscillation (saved : AreaReading patch trim jet grid depth mesh) : Rational :=
  weightedEvaluation AreaLeaf.keptOscillation saved.cells

/-- The original signed area and its own kept quadrature differ by at most the original unresolved-cell bound. -/
public theorem value_sub_interior_le (saved : AreaReading patch trim jet grid depth mesh) :
    Fraction.abs (saved.value - saved.interior AreaLeaf.value) ≤ saved.omissionBound := by
  rw [saved.value_eq, interior, omissionBound]
  exact (weightedEvaluation_abs_sub_le _ _ _).trans
    (weighted_le _ _ _ (fun row _ => row.item.value_sub_interior_le))

/-- A signed curved-mask reading and compatible independent interior reading have separate original charges.

Each actual masked reading is paid by its own original local interval.
An independent interior sample or normalized finite spatial average can
use the curvature interval of the same leaf. Its uncertainty on kept
leaves is measured by their widths. Only undecided source leaves pay the
omission magnitude.
-/
public theorem sub_interior_le (saved : AreaReading patch trim jet grid depth mesh)
    (actual read : AreaLeaf patch trim jet grid depth → Rational)
    (masked : ∀ row ∈ saved.cells, row.item.range.Contains (actual row.item))
    (compatible : ∀ row ∈ saved.cells, row.item.curvature.Contains (read row.item)) :
    Fraction.abs (weightedEvaluation actual saved.cells - saved.interior read) ≤
      saved.interiorOscillation + saved.omissionBound := by
  rw [interior, interiorOscillation, omissionBound, ← weighted_add]
  exact (weightedEvaluation_abs_sub_le _ _ _).trans (weighted_le _ _ _ fun row present =>
    row.item.sub_interior_le (masked row present) (compatible row present))

end AreaReading

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
