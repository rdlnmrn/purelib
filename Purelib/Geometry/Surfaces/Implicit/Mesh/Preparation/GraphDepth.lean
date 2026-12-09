module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood.Buffer
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation.Depth
-- The generated outcome indexes its section by `ofPerturbed`; its partition is the moved grid.
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Nat.Order
import Purelib.Tactic.Ring

/-! # Buffered graph coverage at a finite depth of the actual moved grid -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Graph.Patch (NeighborhoodScale)
open Graph.Patch.NeighborhoodScale (CellCover PartitionBuffer PartitionCover coverPartition ofBoundary)

variable {box : Box} {equation : Sparse Rational 3}

/-- Choose a production depth that leaves a common buffer inside each guaranteed chart.

One round halves the covering width. The following round absorbs the
movement of the actual grid knots. The cutoff also pays the perturbation
scale of the surrounding box.
-/
public def graphDepthFor (scale : NeighborhoodScale equation box) : Nat :=
  max (scale.coveringDepth + 1) (perturbationUnitDepth box) + 1

/-- At the selected depth every retained moved leaf fits half of the certified chart radius. -/
public theorem moved_width_le_halfGraphRadius (scale : NeighborhoodScale equation box) {depth : Nat}
    (enough : graphDepthFor scale ≤ depth)
    (grid : GridPerturbation.Perturbed (Box.Partition.bisect (Box.Partition.roundSchedule depth) box)
      equation (perturbationTolerance box depth))
    (leaf : Fin grid.moved.partition.leaves.length) (axis : Fin 3) :
    ((grid.moved.partition.leaves.get leaf).axis axis).width ≤ scale.radius / 2 := by
  cases depth with
  | zero => exact (Nat.not_succ_le_zero _ enough).elim
  | succ prior =>
    have depths := Nat.le_of_succ_le_succ enough
    have extra : scale.coveringDepth + 1 ≤ prior := (Purelib.Data.Nat.Order.le_max_left _ _).trans depths
    have unit : perturbationTolerance box (prior + 1) ≤ 1 :=
      perturbationTolerance_le_one box
        ((Purelib.Data.Nat.Order.le_max_right _ _).trans (depths.trans (Nat.le_succ _)))
    have moved := grid.width_le_round unit (perturbationTolerance_le_width box (prior + 1)) leaf axis
    cases prior with
    | zero => exact (Nat.not_succ_le_zero _ extra).elim
    | succ earlier =>
      have fits := scale.width_paid (axis := axis) (Nat.le_of_succ_le_succ extra)
        (width := (1 / 2 : Rational) ^ earlier * (box.axis axis).width) le_rfl
      have halved := Field.divide_mono fits (by decide +kernel : (0 : Rational) < 2)
      have scaling : (1 / 2 : Rational) ^ (earlier + 1) * (box.axis axis).width =
          ((1 / 2 : Rational) ^ earlier * (box.axis axis).width) / 2 := by
        rw [pow_succ]
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      exact moved.trans (scaling.trans_le halved)

/-- The dependent graph result of a section stays indexed by the original prepared partition. -/
@[expose] public def Outcome.BufferedGraphs {input : SectionInput box} (outcome : Outcome input equation)
    (scale : NeighborhoodScale equation box) : Type _ :=
  match outcome with
  | .prepared result => (charts : PartitionCover scale result.sections) × PartitionBuffer charts
  | _ => PUnit

/-- A successful generated preparation retains charts and one positive common buffer. -/
@[expose] public def GeometryOutcome.BufferedGraphs {depth : Nat} (geometry : GeometryOutcome box equation depth)
    (scale : NeighborhoodScale equation box) : Type _ :=
  match geometry with
  | .sections _ _ _ outcome => outcome.BufferedGraphs scale
  | _ => PUnit

/-- The prepared section retains the actual moved partition. -/
private theorem perturbedPartition {source : box.Partition} {tolerance : Rational}
    (grid : GridPerturbation.Perturbed source equation tolerance) (walls : BoundaryPartition box) :
    (ofPerturbed grid walls).partition = grid.moved.partition := by
  unfold ofPerturbed
  rfl

/-- Build a buffered bank on checked sections when the retained leaf widths fit. -/
private def Outcome.bufferedOfWidths {input : SectionInput box} (outcome : Outcome input equation)
    (wall : SecantRanges equation box) {boundary regularity : Rational}
    (wallPositive : 0 < boundary) (regularPositive : 0 < regularity)
    (excluded : ∀ axis side point, (box.face axis side).Contains point → boundary ≤ ratAbs (equation.eval point))
    (regular : ∀ point, box.Contains point → regularity ≤ ratAbs (equation.eval point) ∨
      ∃ axis, regularity ≤ ratAbs ((equation.coordinateDerivative axis).eval point))
    (widths : ∀ (leaf : Fin input.partition.leaves.length) (axis : Fin 3),
      ((input.partition.leaves.get leaf).axis axis).width ≤
        (ofBoundary wall wallPositive regularPositive).radius / 2) :
    outcome.BufferedGraphs (ofBoundary wall wallPositive regularPositive) := by
  cases outcome
  case prepared prepared =>
    let scale := ofBoundary wall wallPositive regularPositive
    let gap := min (scale.radius / 4) 1
    have gapPositive : 0 < gap := Basic.lt_min
      (Field.div_pos_direct scale.radius_pos (by decide +kernel)) (by decide +kernel)
    let charts := coverPartition wall wallPositive regularPositive excluded regular prepared.sections
      prepared.sectionsReady (fun leaf axis => (widths leaf axis).trans (Field.half_lt_self scale.radius_pos).le)
    refine ⟨charts, ⟨gap, gapPositive, fun leaf index => ?_⟩⟩
    apply ((charts.get leaf).get index).clearance_paid gapPositive.le (Basic.min_le_right _ _)
    intro axis
    apply (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (widths leaf axis)
      (Basic.min_le_left _ _)) (Basic.min_le_left _ _)).trans_eq
    rw [add_assoc, quarter_add_quarter_eq_half, Fraction.half_add_half]
  all_goals exact PUnit.unit

/-- Construct the buffered chart bank on the very section produced at the selected depth or later.

The supplied lower bounds hold on the original outer walls and throughout
the original box. The moved grid pays every chart width automatically.
A stopped geometry result retains its original failure and has no chart bank.
-/
public def GeometryOutcome.bufferedGraphs {depth : Nat} (geometry : GeometryOutcome box equation depth)
    (wall : SecantRanges equation box) {boundary regularity : Rational}
    (wallPositive : 0 < boundary) (regularPositive : 0 < regularity)
    (excluded : ∀ axis side point, (box.face axis side).Contains point → boundary ≤ ratAbs (equation.eval point))
    (regular : ∀ point, box.Contains point → regularity ≤ ratAbs (equation.eval point) ∨
      ∃ axis, regularity ≤ ratAbs ((equation.coordinateDerivative axis).eval point))
    (enough : graphDepthFor (ofBoundary wall wallPositive regularPositive) ≤ depth) :
    geometry.BufferedGraphs (ofBoundary wall wallPositive regularPositive) :=
  match geometry with
  | .sections _ _ grid outcome =>
    outcome.bufferedOfWidths wall wallPositive regularPositive excluded regular (by
      rw [perturbedPartition]
      exact moved_width_le_halfGraphRadius _ enough grid)
  | .degenerate .. => PUnit.unit
  | .boundary .. => PUnit.unit

end Purelib.Geometry.Surfaces.Implicit.SectionInput
