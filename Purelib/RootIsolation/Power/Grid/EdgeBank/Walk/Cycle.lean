module

import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Loop
public import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Iteration
public import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Winding
public import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Nat.Subtraction
import Purelib.Polynomial.Geometry.Grid.Walks.Iteration
import Purelib.Polynomial.Geometry.Grid.Winding
import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Polynomial.Winding.Polygon.Phase
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Power
import Purelib.Polynomial.Winding.Polygon.Normalized
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.Ring

/-! A nonempty original grid loop constructs its first returned sampled
root polygon from the cached endpoint matching alone. The original orbit,
period, repeated tail and complete numerical samples are each retained once.
-/

public section

namespace Purelib.RootIsolation.Power.Grid.EdgeBank

open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Power
open Purelib.Polynomial.Winding.Polygon
open Purelib.Riemann.Paths.PreparedPathWinding

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree} {frames : FrameBank grid degree}

namespace Lift

set_option genInjectivity false in
/-- The first positive returned sampled lift of one original nonempty grid loop at a retained sheet.

The matching keeps its original value and pointwise agreement with the
loop action. Its original first-return orbit supplies the cached period;
the original first edge and repeated tail own the saved numerical lift.
-/
structure Cycle (bank : EdgeBank frames) {start : Gaussian.Basic.Canonical}
    (loop : Walks.Walk grid start start) (sheet : Fin degree.value) : Type 1 where
  /-- The same original loop's retained nonempty decomposition. -/
  parts : Walks.Walk.Parts loop
  /-- The original retained loop matching and its pointwise agreement with the loop action. -/
  matchingData : {value : Fin.Bijection degree.value degree.value // value.Same (bank.along loop)}
  /-- The original first-return orbit without scanning the matching again. -/
  orbit : matchingData.val.Orbit sheet
  /-- The cached positive first-return count and its orbit-length equality. -/
  periodData : {value : Nat // value = orbit.labels.length}
  /-- The saved repeated tail and its original-loop repetition equality. -/
  tailData : {value : Walks.Walk grid parts.middle start //
    value = parts.tail.append (loop.repeat (periodData.val - 1))}
  /-- The complete saved numerical lift without sampling any original edge again. -/
  samples : Lift bank parts.edge tailData.val sheet

namespace Cycle

section Readings

variable {bank : EdgeBank frames} {start : Gaussian.Basic.Canonical}
  {loop : Walks.Walk grid start start} {sheet : Fin degree.value}

/-- Read the original retained loop matching without composing its edge actions again. -/
@[expose] def matching (cycle : Cycle bank loop sheet) : Fin.Bijection degree.value degree.value :=
  cycle.matchingData.val

/-- The retained original matching agrees pointwise with the same full grid loop action. -/
theorem matching_same (cycle : Cycle bank loop sheet) : cycle.matching.Same (bank.along loop) :=
  cycle.matchingData.property

/-- Read the cached positive first-return count without recounting the original orbit labels. -/
@[expose] def period (cycle : Cycle bank loop sheet) : Nat := cycle.periodData.val

/-- The cached period is the same original first-return orbit's label count. -/
theorem period_eq (cycle : Cycle bank loop sheet) : cycle.period = cycle.orbit.labels.length :=
  cycle.periodData.property

/-- The saved cycle makes at least one full traversal of the original loop. -/
theorem period_positive (cycle : Cycle bank loop sheet) : 0 < cycle.period :=
  cycle.period_eq.symm ▸ cycle.orbit.labels_positive

/-- The saved cycle returns within the original finite sheet count. -/
theorem period_le (cycle : Cycle bank loop sheet) : cycle.period ≤ degree.value :=
  cycle.period_eq.symm ▸ cycle.orbit.length_le

/-- Read the saved repeated tail without allocating another original-loop word. -/
@[expose] def tail (cycle : Cycle bank loop sheet) : Walks.Walk grid cycle.parts.middle start :=
  cycle.tailData.val

/-- The saved tail consists of the original unchanged tail followed by the remaining original-loop copies. -/
theorem tail_eq (cycle : Cycle bank loop sheet) :
    cycle.tail = cycle.parts.tail.append (loop.repeat (cycle.period - 1)) := cycle.tailData.property

end Readings

/-- Sample the original loop to its supplied original matching's first return, retaining every computed cache.

The positive edge count supplies only the geometric nonempty decomposition.
The original matching and its actual orbit own the period; the repeated
tail and full numerical packet are constructed once at that same period.
-/
def ofOrbit (bank : EdgeBank frames) {start : Gaussian.Basic.Canonical}
    (loop : Walks.Walk grid start start) (positive : 0 < loop.edgeCount)
    (matching : Fin.Bijection degree.value degree.value) (same : matching.Same (bank.along loop))
    (sheet : Fin degree.value) (orbit : matching.Orbit sheet) : Cycle bank loop sheet :=
  let parts := Walks.Walk.Parts.ofWalk loop positive
  let period := orbit.labels.length
  let tail := parts.tail.append (loop.repeat (period - 1))
  let samples := Lift.ofWalk bank parts.edge tail sheet
  ⟨parts, ⟨matching, same⟩, orbit, ⟨period, rfl⟩, ⟨tail, rfl⟩, samples⟩

/-- Sampling a supplied original orbit retains its exact first-return period.

The period is the same supplied orbit's stored label count. This readback
identifies that original numerical value without inspecting the sampled
lift or constructing another orbit from the matching.
-/
theorem ofOrbit_period (bank : EdgeBank frames) {start : Gaussian.Basic.Canonical}
    (loop : Walks.Walk grid start start) (positive : 0 < loop.edgeCount)
    (matching : Fin.Bijection degree.value degree.value) (same : matching.Same (bank.along loop))
    (sheet : Fin degree.value) (orbit : matching.Orbit sheet) :
    (ofOrbit bank loop positive matching same sheet orbit).period = orbit.labels.length := by
  rfl

/-- Construct and sample the first positive return of the same retained matching without a supplied orbit. -/
def ofMatching (bank : EdgeBank frames) {start : Gaussian.Basic.Canonical}
    (loop : Walks.Walk grid start start) (positive : 0 < loop.edgeCount)
    (matching : Fin.Bijection degree.value degree.value) (same : matching.Same (bank.along loop))
    (sheet : Fin degree.value) : Cycle bank loop sheet :=
  let orbit := Fin.Bijection.Orbit.ofPermutation matching sheet
  ofOrbit bank loop positive matching same sheet orbit

/-- Constructing a first-return cycle preserves the complete supplied original matching value. -/
theorem ofMatching_matching (bank : EdgeBank frames) {start : Gaussian.Basic.Canonical}
    (loop : Walks.Walk grid start start) (positive : 0 < loop.edgeCount)
    (matching : Fin.Bijection degree.value degree.value) (same : matching.Same (bank.along loop))
    (sheet : Fin degree.value) : (ofMatching bank loop positive matching same sheet).matching = matching := by rfl

/-- Construct the original loop action, its first return and its saved root polygon from a base sheet alone. -/
def ofBase (bank : EdgeBank frames) {start : Gaussian.Basic.Canonical}
    (loop : Walks.Walk grid start start) (positive : 0 < loop.edgeCount) (sheet : Fin degree.value) :
    Cycle bank loop sheet :=
  let matching := bank.along loop
  ofMatching bank loop positive matching (Fin.Bijection.same_refl matching) sheet

variable {bank : EdgeBank frames} {start : Gaussian.Basic.Canonical}
  {loop : Walks.Walk grid start start} {sheet : Fin degree.value}

/-- The saved nonempty numerical word is the original loop repeated to its cached positive period. -/
theorem walk_eq_repeat (cycle : Cycle bank loop sheet) :
    Walks.Walk.cons cycle.parts.edge cycle.tail = loop.repeat (cycle.period - 1 + 1) :=
  (congrArg (Walks.Walk.cons cycle.parts.edge) cycle.tail_eq).trans
    ((congrArg (fun first => first.append (loop.repeat (cycle.period - 1))) cycle.parts.walk_eq).trans
      (Walks.Walk.repeat_succ loop (cycle.period - 1)).symm)

/-- The actual saved numerical lift returns to its original sheet without a supplied return certificate. -/
theorem returns (cycle : Cycle bank loop sheet) : cycle.samples.target = sheet := by
  have count : cycle.period - 1 + 1 = cycle.period := Nat.Subtraction.sub_add_cancel cycle.period_positive
  exact cycle.samples.target_eq.trans
    ((congrArg (fun walk => (bank.along walk).forward sheet) cycle.walk_eq_repeat).trans
      ((bank.along_repeat loop (cycle.period - 1 + 1) sheet).trans
        ((congrArg (fun copies => Fin.Bijection.iterateForward (bank.along loop) copies sheet) count).trans
          ((Fin.Bijection.Iteration.iterateForward_same cycle.matching_same cycle.period sheet).symm.trans
            ((congrArg (fun copies => Fin.Bijection.iterateForward cycle.matching copies sheet)
              cycle.period_eq).trans cycle.orbit.returns)))))

/-- No positive smaller number of original-loop traversals returns to the same original sheet. -/
theorem no_early_return (cycle : Cycle bank loop sheet) (copies : Nat) (positive : 0 < copies)
    (small : copies < cycle.period) : (bank.along (loop.repeat copies)).forward sheet ≠ sheet := by
  intro returned
  have smallOrbit : copies < cycle.orbit.labels.length :=
    (congrArg (fun bound => copies < bound) cycle.period_eq).mp small
  exact cycle.orbit.no_early_return copies positive smallOrbit
    ((Fin.Bijection.Iteration.iterateForward_same cycle.matching_same copies sheet).trans
      ((bank.along_repeat loop copies sheet).symm.trans returned))

/-- The first-return samples construct their actual closed root-to-base polynomial homotopy internally. -/
theorem closed_homotopy (cycle : Cycle bank loop sheet) :
    Comparison.ClosedHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      cycle.samples.base cycle.samples.vertices cycle.samples.basePoint cycle.samples.baseVertices :=
  cycle.samples.closed_homotopy cycle.returns

/-- The same first-return samples construct a closed coordinate phase from their retained positive floor. -/
def closed_phase (cycle : Cycle bank loop sheet) :
    Phase.ClosedPhaseFormula Monomial.Coordinate.coordinatePolynomial cycle.samples.base cycle.samples.vertices :=
  cycle.samples.closed_phase cycle.returns

/-- The first-return root and base polygons have equal powered and polynomial raw winding. -/
theorem closed_raw (cycle : Cycle bank loop sheet) :
    Basic.closedRaw polynomial cycle.samples.basePoint cycle.samples.baseVertices =
      Basic.closedRaw (Coordinate.coordinatePositivePower (degree.value - 1))
        cycle.samples.base cycle.samples.vertices := cycle.samples.closed_raw cycle.returns

/-- The actual saved first-return base polygon has the original loop's winding multiplied by its cached period. -/
theorem base_winding (cycle : Cycle bank loop sheet) :
    Basic.closedRaw polynomial cycle.samples.basePoint cycle.samples.baseVertices =
      (cycle.period : Int) * ClearPath.rawWinding loop.path := by
  have count : cycle.period - 1 + 1 = cycle.period := Nat.Subtraction.sub_add_cancel cycle.period_positive
  exact cycle.samples.closed_base_winding.trans
    ((congrArg (fun walk : Walks.Walk grid start start => ClearPath.rawWinding walk.path)
      cycle.walk_eq_repeat).trans
        ((Geometry.Grid.Winding.Walk.repeat_winding loop (cycle.period - 1 + 1)).trans
          (congrArg (fun copies : Nat => (copies : Int) * ClearPath.rawWinding loop.path) count)))

/-- The actual first-return powered root polygon has the original loop's winding times its same cached period. -/
theorem powered_winding (cycle : Cycle bank loop sheet) :
    Basic.closedRaw (Coordinate.coordinatePositivePower (degree.value - 1))
      cycle.samples.base cycle.samples.vertices = (cycle.period : Int) * ClearPath.rawWinding loop.path :=
  cycle.closed_raw.symm.trans cycle.base_winding

/-- The saved closed root word constructs every coordinate-power product certificate from its same positive floor. -/
theorem power_formula (cycle : Cycle bank loop sheet) (exponent : Nat) :
    Winding.Polygon.Power.ClosedPositivePowerFormula cycle.samples.base cycle.samples.vertices exponent :=
  Winding.Polygon.Power.ClosedPositivePowerFormula.ofEdges cycle.samples.base cycle.samples.vertices
    cycle.samples.floor cycle.samples.floor_positive
    (fun edge member _time inside =>
      cycle.samples.closed_edge_normSq_lower cycle.returns edge member inside) exponent

/-- The original degree power multiplies the same saved closed root word's coordinate winding by that degree. -/
theorem coordinate_winding (cycle : Cycle bank loop sheet) :
    Basic.closedRaw (Coordinate.coordinatePositivePower (degree.value - 1))
      cycle.samples.base cycle.samples.vertices =
        (degree.value : Int) * Basic.closedRaw Monomial.Coordinate.coordinatePolynomial
          cycle.samples.base cycle.samples.vertices :=
  (Winding.Polygon.Power.closedRaw_coordinatePositivePower cycle.samples.base cycle.samples.vertices
    (degree.value - 1) (cycle.power_formula _)).trans
      (congrArg (fun count : Nat => (count : Int) * Basic.closedRaw Monomial.Coordinate.coordinatePolynomial
        cycle.samples.base cycle.samples.vertices) (Nat.Subtraction.sub_add_cancel degree.positive))

/-- A winding-one original loop forces its actual first returned sheet cycle to contain every original sheet.

The saved root polygon constructs its normalized integer winding and
coordinate-power formula internally. Their exact scalar identity makes
the positive period a multiple of the degree; its retained upper bound
therefore forces equality with that same original degree.
-/
theorem period_eq_degree_of_winding_one (cycle : Cycle bank loop sheet)
    (winding : ClearPath.rawWinding loop.path = 4) : cycle.period = degree.value := by
  let normal := Normalized.ofPhaseFormula Monomial.Coordinate.coordinatePolynomial
    cycle.samples.base cycle.samples.vertices (cycle.closed_phase )
  have scale : (cycle.period : Int) * 4 = (degree.value : Int) * (4 * normal.winding) :=
    (cycle.powered_winding.trans
      (congrArg (fun value : Int => (cycle.period : Int) * value) winding)).symm.trans
        ((cycle.coordinate_winding ).trans
          (congrArg (fun value : Int => (degree.value : Int) * value) normal.raw_eq))
  have paid : 4 * (cycle.period : Int) = 4 * ((degree.value : Int) * normal.winding) := by
    calc
      4 * (cycle.period : Int) = (cycle.period : Int) * 4 := Int.Arithmetic.mul_comm _ _
      _ = (degree.value : Int) * (4 * normal.winding) := scale
      _ = 4 * ((degree.value : Int) * normal.winding) := by ring1
  have equal := Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) paid
  have magnitude : cycle.period = degree.value * normal.winding.natAbs :=
    (congrArg Int.natAbs equal).trans (Int.Arithmetic.natAbs_mul _ _)
  have nonzero : normal.winding.natAbs ≠ 0 := by
    intro zero
    exact Nat.ne_of_gt cycle.period_positive
      (magnitude.trans ((congrArg (fun count : Nat => degree.value * count) zero).trans (Nat.mul_zero _)))
  have lower := Nat.mul_le_mul_left degree.value (Nat.pos_of_ne_zero nonzero)
  rewrite [Nat.mul_one] at lower
  exact Nat.le_antisymm cycle.period_le (lower.trans_eq magnitude.symm)

end Cycle

end Lift

/-- A nonempty winding-one grid loop constructs a single cycle on its actual original cached sheet matching.

For each original sheet, the first-return sampler constructs all numerical
and winding comparisons. Its computed period is the original degree, so
the complete original action excludes every shorter positive return.
-/
theorem singleCycle_of_winding_one (bank : EdgeBank frames) {start : Gaussian.Basic.Canonical}
    (loop : Walks.Walk grid start start) (positive : 0 < loop.edgeCount)
    (winding : ClearPath.rawWinding loop.path = 4) : Fin.Bijection.IsSingleCycle (bank.along loop) := by
  apply Fin.Bijection.isSingleCycle_of_noEarlyReturn
  intro sheet copies before small returned
  let cycle := Lift.Cycle.ofBase bank loop positive sheet
  have period := cycle.period_eq_degree_of_winding_one winding
  have less : copies < cycle.period := (congrArg (fun bound => copies < bound) period).mpr small
  exact cycle.no_early_return copies before less ((bank.along_repeat loop copies sheet).trans returned)

end Purelib.RootIsolation.Power.Grid.EdgeBank
