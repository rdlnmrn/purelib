module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.AreaCover
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Trim.Omission
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Refinement
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureArc
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Motion
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Original trimmed area refinement with checked chart support and signed error payments -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational renaming Box → Rectangle
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Integration (weightedEvaluation)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {ambient : Box} {normal : Fin 3}
variable {patch : Patch equation ambient normal} {first : DerivativeRanges equation ambient}
variable {jet : PolynomialJet first} {grid : Quadrature} {depth count : Nat}
variable {mesh : Mesh patch.parameterBox} {area : AreaReading patch trim jet grid depth mesh}
variable {bank : Fin count → ChartArc equation trim}

/-- Apply the original midpoint refinement to every retained leaf for the requested number of rounds. -/
public def refineAreaMesh {box : Rectangle} (mesh : Mesh box) (rounds : Nat) : Mesh box :=
  Nat.rec mesh (fun _ refined => refined.refineOnce) rounds

namespace AreaCover

/-- An omitted original row reads the actual chart index that paid its prism.

The ambiguous trim range itself contains zero. A strict exclusion
therefore cannot be the row's retained coverage receipt.
-/
public def omissionChart (cover : AreaCover area bank) (index : Fin area.cells.length)
    (uncertain : (area.cells.get index).item.unresolved = true) :
    {chart : Fin count // (area.cells.get index).item.height.region.Refines (bank chart).box ∧
      ∃ within, cover.rows.get index = .covered chart within} := by
  have possible := (area.cells.get index).item.trim_zero_possible uncertain
  match receipt : cover.rows.get index with
  | .covered chart within => exact ⟨chart, within, ⟨within, rfl⟩⟩
  | .clear sign => exact (sign.ne_zero possible rfl).elim
  | .uncovered _ _ =>
    have resolved := cover.resolved index
    rw [receipt] at resolved
    exact resolved.elim

/-- The displayed omission chart is exactly the covered case's retained source index. -/
public theorem omissionChart_eq (cover : AreaCover area bank) (index : Fin area.cells.length)
    (uncertain : (area.cells.get index).item.unresolved = true) :
    ∃ within, cover.rows.get index = .covered (cover.omissionChart index uncertain).val within :=
  (cover.omissionChart index uncertain).property.2

/-- Two omitted prisms on the same original arc have a paid transverse separation.

The two actual trim range widths control the G difference even when a
prism only possibly meets the trim. The original chart secants pay the
clock separation and normal graph residual in the same comparison.
-/
public theorem omission_solve_gap (cover : AreaCover area bank) (first last : Fin area.cells.length)
    (firstUncertain : (area.cells.get first).item.unresolved = true)
    (lastUncertain : (area.cells.get last).item.unresolved = true)
    (same : (cover.omissionChart first firstUncertain).val = (cover.omissionChart last lastUncertain).val)
    {p q : Fin 3 → Rational}
    (firstInside : (area.cells.get first).item.height.region.Contains p)
    (lastInside : (area.cells.get last).item.height.region.Contains q) :
    let arc := bank (cover.omissionChart first firstUncertain).val
    let along := clockAxis arc.normal arc.readingClock
    let solve := solvingAxis arc.normal arc.readingClock
    let direction := arc.readingDirection
    let trimWidth := (area.cells.get last).item.trimRange.range.width +
      (area.cells.get first).item.trimRange.range.width
    Fraction.abs (q solve - p solve) ≤
      (trimWidth + Fraction.abs (q along - p along) * (arc.patch.trimSlopeRange direction.secants along).magnitude +
        Fraction.abs (equation.eval q - equation.eval p) *
          (arc.patch.trimResidualRange direction.secants).magnitude) / direction.signed.margin := by
  let arc := bank (cover.omissionChart first firstUncertain).val
  let direction := arc.readingDirection
  have before : arc.box.Contains p := (cover.omissionChart first firstUncertain).property.1.contains firstInside
  have after : arc.box.Contains q := by
    change (bank (cover.omissionChart first firstUncertain).val).box.Contains q
    rw [same]
    exact (cover.omissionChart last lastUncertain).property.1.contains lastInside
  have original := arc.patch.abs_trim_solve_step_le direction.secants arc.readingClock direction.signed before after
  have trimGap : Fraction.abs (trim.eval q - trim.eval p) ≤
      (area.cells.get last).item.trimRange.range.width + (area.cells.get first).item.trimRange.range.width := by
    have split : trim.eval q - trim.eval p = trim.eval q + -trim.eval p := by ring1
    rw [split]
    refine (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
      ((area.cells.get last).item.abs_trim_le_width lastUncertain lastInside) ?_)
    rw [abs_neg_direct]
    exact (area.cells.get first).item.abs_trim_le_width firstUncertain firstInside
  refine original.trans ?_
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct trimGap le_rfl) le_rfl)
    (Field.inv_pos_direct direction.signed.margin_pos).le

end AreaCover

namespace AreaCoverOutcome

/-- The checked original chart cover has stopped at its original chart or cell. -/
@[expose] public def Blocked : AreaCoverOutcome area bank → Prop
  | .chartOutside _ _ | .uncovered _ _ _ _ => True
  | .ready _ => False

end AreaCoverOutcome

set_option genInjectivity false in
/-- A checked signed interior budget retains the exact two weighted charges from one covered area mesh. -/
public structure InteriorBudget (cover : AreaCover area bank) where
  /-- The signed contribution that undecided original cells could contain. -/
  omitted : Rational
  /-- The original weighted omitted bound on the same retained fine cells. -/
  omitted_eq : omitted = area.omissionBound
  /-- Interior curvature variation for compatible independent readings on the kept cells. -/
  variation : Rational
  /-- The original weighted variation on the same retained fine cells. -/
  variation_eq : variation = area.interiorOscillation

/-- The same original receipts supply both charges without revisiting their graph tags. -/
public def InteriorBudget.ofCover (cover : AreaCover area bank) : InteriorBudget cover :=
  ⟨area.omissionBound, rfl, area.interiorOscillation, rfl⟩

namespace InteriorBudget

variable {cover : AreaCover area bank}

/-- Add the independent interior variation to the omitted signed boundary magnitude. -/
@[expose] public def total (budget : InteriorBudget cover) : Rational := budget.variation + budget.omitted

/-- Omitting uncertain cells from the original tagged samples uses only the boundary charge. -/
public theorem value_sub_interior_le (budget : InteriorBudget cover) :
    Purelib.Data.Rat.Fraction.abs (area.value - area.interior AreaLeaf.value) ≤ budget.omitted := by
  rw [budget.omitted_eq]
  exact area.value_sub_interior_le

/-- A paid budget compares the actual curved-mask sum and a compatible signed interior quadrature. -/
public theorem abs_sub_le (budget : InteriorBudget cover)
    (actual read : AreaLeaf patch trim jet grid depth → Rational)
    (original : ∀ row ∈ area.cells, row.item.range.Contains (actual row.item))
    (compatible : ∀ row ∈ area.cells, row.item.curvature.Contains (read row.item)) :
    Purelib.Data.Rat.Fraction.abs (weightedEvaluation actual area.cells - area.interior read) ≤ budget.total := by
  rw [total, budget.variation_eq, budget.omitted_eq]
  exact area.sub_interior_le actual read original compatible

end InteriorBudget

set_option genInjectivity false in
/-- Inspect the actual refined mesh, retaining original coverage failures or one computed signed interior budget. -/
public inductive AreaRefinement (earlier : AreaCover area bank) (rounds heightDepth : Nat) (tolerance : Rational) where
  /-- The new mesh retains its original geometry stop, even if its area is already bounded. -/
  | coverage (fine : AreaReading patch trim jet grid heightDepth (refineAreaMesh mesh rounds))
      (attempt : AreaCoverOutcome fine bank) (blocked : attempt.Blocked)
  /-- Both original meshes have checked support, and the actual signed charge exceeds this finite request. -/
  | unpaid {fine : AreaReading patch trim jet grid heightDepth (refineAreaMesh mesh rounds)}
      (covered : AreaCover fine bank) (budget : InteriorBudget covered) (tooLarge : ¬ budget.total ≤ tolerance)
  /-- The retained refined original mesh pays the requested signed error. -/
  | paid {fine : AreaReading patch trim jet grid heightDepth (refineAreaMesh mesh rounds)}
      (covered : AreaCover fine bank) (budget : InteriorBudget covered) (within : budget.total ≤ tolerance)

/-- Generate genuine projected child leaves, recheck the same original chart bank, and pay their actual signed error. -/
public def AreaCover.inspectRefinement (earlier : AreaCover area bank) (rounds heightDepth : Nat)
    (tolerance : Rational) : AreaRefinement earlier rounds heightDepth tolerance :=
  let fine := observeArea patch trim jet grid heightDepth (refineAreaMesh mesh rounds)
  match inspectAreaCover fine bank with
  | .chartOutside index failed => .coverage fine (.chartOutside index failed) True.intro
  | .uncovered charts rows index failed => .coverage fine (.uncovered charts rows index failed) True.intro
  | .ready covered =>
    let budget := InteriorBudget.ofCover covered
    if within : budget.total ≤ tolerance then .paid covered budget within
    else .unpaid covered budget within

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary
