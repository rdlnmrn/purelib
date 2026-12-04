module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint
import Purelib.Approximation.Rational.Grid.Unit
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Resolution
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Productive original level-set paths and their checked mesh components -/

namespace Purelib.Geometry.Surfaces.Implicit.PointApproximation

open Purelib.Approximation.Rational.Grid
open Purelib.Data.Rat
open Bounds.Abs (abs_mul_direct abs_of_nonnegative abs_sub_comm_direct)
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)
open SectionInput.Prepared
open FaceLift.Transition (ReturnBudget)

variable {box : Box} {equation : Sparse Rational 3}

/-- A rational clock value in the closed unit interval of an original level-set path. -/
public abbrev Path.Clock := { value : Rational // 0 ≤ value ∧ value ≤ 1 }

set_option genInjectivity false in
/-- An original level-set path given by productive names at rational clocks.

One effective sampling request selects a dyadic clock mesh and a common
sample floor. It bounds each actual Cartesian observation at any two
sufficiently close clocks and any shared depth beyond that floor.
-/
public structure Path (box : Box) (equation : Sparse Rational 3) where
  /-- The original point name evaluated at a retained rational clock. -/
  point : Path.Clock → PointApproximation box equation
  /-- The clock mesh and common sample floor paying a positive Cartesian tolerance. -/
  control : (gap : Rational) → 0 < gap → { paid : Nat × Nat //
    ∀ (first last : Path.Clock), ratAbs (last.val - first.val) ≤ (1 / 2 : Rational) ^ paid.1 →
      ∀ depth, paid.2 ≤ depth → ∀ axis,
        ratAbs ((point last).sample depth axis - (point first).sample depth axis) ≤ gap }

namespace Path

/-- The initial original unit path clock. -/
@[expose] public def Clock.first : Clock := ⟨0, by decide +kernel⟩

/-- The final original unit path clock. -/
@[expose] public def Clock.last : Clock := ⟨1, by decide +kernel⟩

/-- Interpolate two original path clocks at a node of the exact closed unit grid. -/
private def node (first last : Clock) (depth : Nat) (index : Fin (2 ^ depth + 1)) : Clock := by
  let time := Unit.node (2 ^ depth) index
  have within : 0 ≤ time ∧ time ≤ 1 := Unit.node_bounds (Nat.pow_pos (by decide +kernel)) index
  refine ⟨first.val + (last.val - first.val) * time, ?_⟩
  have weight : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct within.2
  rw [show first.val + (last.val - first.val) * time = (1 - time) * first.val + time * last.val by ring1]
  constructor
  · exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct weight first.property.1)
        (Arithmetic.mul_nonneg_direct within.1 last.property.1))
  · apply (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct first.property.2 weight)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct last.property.2 within.1)).trans_eq
    ring1

/-- The first interpolated node reads the actual submitted first clock. -/
private theorem node_first (first last : Clock) (depth : Nat) : node first last depth 0 = first := by
  apply Subtype.ext
  change first.val + (last.val - first.val) * Unit.node (2 ^ depth) 0 = first.val
  rw [Unit.node_zero _ rfl, mul_zero, add_zero]

/-- The final interpolated node reads the actual submitted last clock. -/
private theorem node_last (first last : Clock) (depth : Nat) :
    node first last depth (Fin.last (2 ^ depth)) = last := by
  apply Subtype.ext
  change first.val + (last.val - first.val) * Unit.node (2 ^ depth) (Fin.last (2 ^ depth)) = last.val
  rw [Unit.node_one (Nat.pow_pos (by decide +kernel)) _ rfl]
  ring1

/-- Two adjacent interpolated clocks are separated by at most one original dyadic clock cell. -/
private theorem node_gap (first last : Clock) (depth : Nat) (index : Fin (2 ^ depth)) :
    ratAbs ((node first last depth index.succ).val - (node first last depth index.castSucc).val) ≤
      (1 / 2 : Rational) ^ depth := by
  let source := Unit.node (2 ^ depth) index.castSucc
  let target := Unit.node (2 ^ depth) index.succ
  let width := (1 / 2 : Rational) ^ depth
  have factor : target - source = width := Unit.node_dyadicStep depth index
  change ratAbs (first.val + (last.val - first.val) * target -
    (first.val + (last.val - first.val) * source)) ≤ width
  rw [show first.val + (last.val - first.val) * target - (first.val + (last.val - first.val) * source) =
    (last.val - first.val) * (target - source) by ring1, factor, abs_mul_direct]
  have nonnegative : 0 ≤ width := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  rw [abs_of_nonnegative nonnegative]
  apply (Arithmetic.mul_le_mul_of_nonneg_right_direct _ nonnegative).trans_eq (one_mul width)
  have firstUpper := Arithmetic.sub_le_sub_direct last.property.2 first.property.1
  have lastUpper := Arithmetic.sub_le_sub_direct first.property.2 last.property.1
  change max (last.val - first.val) (-(last.val - first.val)) ≤ 1
  rw [show -(last.val - first.val) = first.val - last.val by ring1]
  exact Basic.max_le
    (firstUpper.trans_eq (by decide +kernel : (1 : Rational) - 0 = 1))
    (lastUpper.trans_eq (by decide +kernel : (1 : Rational) - 0 = 1))

/-- The original level-set path lies in one actual checked mesh component.

For any two original clocks the finite interpolating clock grid pays
the common sample request. Every consecutive pair uses its two actual
late original observations and the whole certified ambient secant
segment between them. The original point location then identifies the
component at both endpoints.
-/
public theorem component_eq {input : SectionInput box} (prepared : SectionInput.Prepared input equation)
    {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence) (saved : SecantRanges equation box)
    (path : Path box equation) (first last : Clock) :
    partition.root (prepared.locatePointApproximation mesh partition saved (path.point first)).location.index =
      partition.root (prepared.locatePointApproximation mesh partition saved (path.point last)).location.index := by
  let budget := ReturnBudget.prepare prepared prepared saved 1 (by decide +kernel)
  let paid := path.control budget.gap budget.gap_pos
  let clock := node first last paid.val.1
  let location (index : Fin (2 ^ paid.val.1 + 1)) :=
    prepared.locatePointApproximation mesh partition saved (path.point (clock index))
  let component (index : Fin (2 ^ paid.val.1 + 1)) := partition.root (location index).location.index
  have step (index : Fin (2 ^ paid.val.1)) : component index.castSucc = component index.succ := by
    let early := location index.castSucc
    let late := location index.succ
    let start := path.point (clock index.castSucc)
    let residualDepth := start.residualDepth budget.residual
    let depth := max (max early.depth late.depth) (max residualDepth paid.val.2)
    have initial : early.depth ≤ depth := (Purelib.Data.Nat.Order.le_max_left _ _).trans
      (Purelib.Data.Nat.Order.le_max_left _ _)
    have finish : late.depth ≤ depth := (Purelib.Data.Nat.Order.le_max_right _ _).trans
      (Purelib.Data.Nat.Order.le_max_left _ _)
    have residual : residualDepth ≤ depth := (Purelib.Data.Nat.Order.le_max_left _ _).trans
      (Purelib.Data.Nat.Order.le_max_right _ _)
    have observed : paid.val.2 ≤ depth := (Purelib.Data.Nat.Order.le_max_right _ _).trans
      (Purelib.Data.Nat.Order.le_max_right _ _)
    exact early.component_eq_of_closeSamples late budget initial finish
      (start.residual_lt budget.residual_pos residual).le
      (paid.property _ _ (node_gap first last paid.val.1 index) depth observed)
  have connected (index : Fin (2 ^ paid.val.1 + 1)) : component 0 = component index := by
    induction index using Fin.induction with
    | zero => rfl
    | succ index earlier => exact earlier.trans (step index)
  have whole := connected (Fin.last (2 ^ paid.val.1))
  change partition.root (prepared.locatePointApproximation mesh partition saved (path.point (clock 0))).location.index =
    partition.root (prepared.locatePointApproximation mesh partition saved
      (path.point (clock (Fin.last (2 ^ paid.val.1))))).location.index at whole
  dsimp only [clock] at whole
  rw [node_first, node_last] at whole
  exact whole

end Path
end Purelib.Geometry.Surfaces.Implicit.PointApproximation
