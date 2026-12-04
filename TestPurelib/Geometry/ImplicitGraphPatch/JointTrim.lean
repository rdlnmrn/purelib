module

import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing.Residual
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing.Residual
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Clock
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Clock
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Square.Check
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # Finite two-equation crossings on the actual positive quadratic graph -/

namespace TestPurelib.Geometry.ImplicitGraphPatch.JointTrim

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Implicit (Fiber SecantRanges StrictSign)
open Purelib.Geometry.Surfaces.Implicit.Graph (Patch)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The original positive normal interval brackets a graph over the original transverse rectangle. -/
private def chart : Box :=
  ⟨fun axis => if axis = 0 then ⟨1 / 2, 3 / 4, by decide +kernel⟩ else
    if axis = 1 then ⟨0, 1 / 2, by decide +kernel⟩ else ⟨1 / 2, 1, by decide +kernel⟩⟩

/-- The original implicit graph is the positive square-height sheet. -/
private def equation : Sparse Rational 3 :=
  let height : Sparse Rational 3 := Sparse.atom 2
  (height.mul height).sub (Sparse.atom 0)

/-- The ambient trim directly couples the original two transverse coordinates and the normal coordinate. -/
private def cutter : Sparse Rational 3 := ((Sparse.atom 1).sub (Sparse.atom 2)).add (Sparse.atom 0)

/-- Fix one original transverse coordinate and use the other one as the actual solving coordinate. -/
private def line (x : Rational) (inside : (chart.axis 0).Contains x) : Fiber chart where
  direction := 1
  base := fun axis => if axis = 0 then x else 3 / 4
  base_inside := by
    intro axis other
    have all : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide +kernel
    rcases all axis with atZero | atOne | atTwo
    · subst axis
      exact inside
    · exact False.elim (other atOne)
    · subst axis
      change (chart.axis 2).Contains (3 / 4)
      decide +kernel

/-- The same original equations supply the selected strict trim slope, with all actual secant ranges retained. -/
private def monotoneSlice (x : Rational) (inside : (chart.axis 0).Contains x) :
    Option (Σ patch : Patch equation chart 2, Patch.Trim.Slice patch cutter (line x inside)) :=
  match Patch.inspect equation chart 2 with
  | .certified patch _ =>
    let ranges := SecantRanges.ofEquation cutter chart
    match StrictSign.check (patch.trimSlopeRange ranges 1) with
    | .signed sign =>
      have transverse : (line x inside).direction ≠ 2 := by
        change (1 : Fin 3) ≠ 2
        decide +kernel
      some ⟨patch, ⟨transverse, ranges, sign⟩⟩
    | .possible _ => none
  | _ => none

/-- The original positive height at this fixed coordinate is never a rational zero. -/
private theorem no_rational_height (point : Fin 3 → Rational) (fixed : point 0 = 1 / 2) :
    equation.eval point ≠ 0 := by
  intro zero
  have read : (point 2) ^ 2 - 1 / 2 = 0 := by
    rw [equation, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_atom, Sparse.eval_atom, fixed] at zero
    exact (pow_two (point 2)) ▸ zero
  apply (Purelib.Data.Rat.Fraction.Square.inspect (1 / 2 : Rational)).not_square_of_missing
    (by decide +kernel) (point 2)
  calc
    _ = ((point 2) ^ 2 - 1 / 2) + 1 / 2 := by ring1
    _ = _ := by rw [read]; ring1

/-- The bounded production path encloses the nonrational boundary and gives an actual finite joint sample. -/
private def irrationalCrossing : Bool :=
  match monotoneSlice (1 / 2) (by decide +kernel) with
  | none => false
  | some ⟨_, slice⟩ =>
    let domain : Purelib.Data.Rat.Interval.Bounds := ⟨0, 1 / 2, by decide +kernel⟩
    match slice.inspectEndpoints domain (by decide +kernel) 18 with
    | .certified saved =>
      match saved.refine 18 7 with
      | .finished narrowed _ retained =>
        let residual := retained.residual_le
        have fixed : retained.first.point 0 = 1 / 2 :=
          retained.first.point_other 0 (by change (0 : Fin 3) ≠ 1; decide +kernel) (by decide +kernel)
        let height : {value : Rational // value ≠ 0} :=
          ⟨equation.eval retained.first.point, no_rational_height _ fixed⟩
        let witness : {value : Rational // value ≤ retained.trimAllowance} :=
          ⟨Purelib.Data.Rat.Fraction.abs (cutter.eval retained.first.point), residual.2⟩
        decide (narrowed.lower = 53 / 256 ∧ narrowed.upper = 54 / 256 ∧
          height.val ≠ 0 ∧ witness.val ≤ retained.trimAllowance ∧ retained.trimAllowance < 1 / 32)
      | .stopped _ _ _ _ _ _ _ _ => false
    | _ => false

/-- At an exact grid midpoint the same bounded step uses the central half with both paid endpoint signs. -/
private def crossingAtMidpoint : Bool :=
  match monotoneSlice (9 / 16) (by decide +kernel) with
  | none => false
  | some ⟨_, slice⟩ =>
    let domain : Purelib.Data.Rat.Interval.Bounds := ⟨1 / 16, 5 / 16, by decide +kernel⟩
    match slice.inspectEndpoints domain (by decide +kernel) 14 with
    | .certified saved =>
      match saved.step 14 with
      | .advanced narrowed _ _ _ => decide (narrowed.lower = 1 / 8 ∧ narrowed.upper = 1 / 4)
      | _ => false
    | _ => false

/-- A coarse height budget retains exactly the first unresolved original midpoint and the prior endpoint bank. -/
private def retainsFirstUnresolved : Bool :=
  match monotoneSlice (1 / 2) (by decide +kernel) with
  | none => false
  | some ⟨_, slice⟩ =>
    let domain : Purelib.Data.Rat.Interval.Bounds := ⟨0, 1 / 2, by decide +kernel⟩
    match slice.inspectEndpoints domain (by decide +kernel) 18 with
    | .certified saved =>
      match saved.refine 0 7 with
      | .stopped kept _ earlier fuel _ _ (.midpointWide trial _ _) _ =>
        decide (kept.lower = 0 ∧ kept.upper = 1 / 2 ∧ fuel = 7 ∧
          earlier.first.heightDepth = 18 ∧ trial.heightDepth = 0)
      | _ => false
    | _ => false

#guard irrationalCrossing
#guard crossingAtMidpoint
#guard retainsFirstUnresolved

section

open Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim

/-- The two transverse intervals meet the joint level on their adjacent lower walls. -/
private def cornerDomain : Box :=
  ⟨fun axis =>
    if axis = 0 then ⟨1 / 2, 3 / 4, by decide +kernel⟩
    else if axis = 1 then ⟨0, 1 / 4, by decide +kernel⟩
    else ⟨1 / 2, 3 / 2, by decide +kernel⟩⟩

/-- The selected corner keeps its two actual crossings and both certified wall exclusions. -/
private def checksAdjacentWalls (depth : Nat) (expected : Bool) : Bool :=
  let z : Sparse Rational 3 := Sparse.atom 2
  let x : Sparse Rational 3 := Sparse.atom 0
  let y : Sparse Rational 3 := Sparse.atom 1
  let equation := (z.mul z).sub x
  let trim := (z.add y).sub (Sparse.constant (3 / 4))
  match Patch.inspect equation cornerDomain 2 with
  | .certified patch _ =>
    match (Boundary.inspect patch trim depth).2 with
    | .observed _ _ observed =>
      match observed.inspectAdjacent with
      | .crossed walls =>
        match (walls.terminalWall false).bracket.refine depth 4 with
        | .finished closest _ bracket =>
          let central := walls.centralSpan false bracket
          expected && decide (walls.first.upper = false ∧ walls.last.upper = false ∧
            closest.lower = 1 / 32 ∧ closest.upper = 3 / 64 ∧ closest.width = 1 / 64 ∧
            central.lower = 0 ∧ central.upper = 1 / 32 ∧ walls.entryTime false = 0 ∧
            bracket.first.point 0 = 1 / 2 ∧ bracket.last.point 0 = 1 / 2 ∧
            bracket.first.heightDepth = depth ∧ bracket.last.heightDepth = depth)
        | .stopped .. => false
      | .unresolvedFirst .. => !expected && decide (observed.heightDepth = 0)
      | .unresolvedLast .. => false
    | .firstUnresolved .. | .lastUnresolved .. => false
  | _ => false

#guard checksAdjacentWalls 12 true
#guard checksAdjacentWalls 0 false

end

end TestPurelib.Geometry.ImplicitGraphPatch.JointTrim
