module

import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection
meta import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection
-- This regression reduces the opaque coordinate chooser at two fixed staircase vertices.
import Purelib.Geometry.Space.Box.Tetrahedra
-- The fixture reads the original affine restriction even outside the unit clock.
import Purelib.Geometry.Space.Tetrahedron.Fiber.Bracket
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Polynomial.Multivariate.Evaluation
meta import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Square.Check
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # A nonrational crossing of an original admitted tetrahedral edge -/

namespace TestPurelib.Geometry.ImplicitNonrationalEdge

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric Fiber)
open Purelib.Geometry.Surfaces.Implicit (spatialEval spatialEval_coordinates)
open Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection (Inspection MixedAttempt VertexReadings inspect)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

/-- The original rational unit box. -/
private def cube : Box :=
  ⟨fun _ => ⟨0, 1, by decide +kernel⟩⟩

/-- The polynomial with a quadratic correction to the crossing plane. -/
private def equation : Sparse Rational 3 :=
  let x : Sparse Rational 3 := Sparse.atom 0
  let y : Sparse Rational 3 := Sparse.atom 1
  let z : Sparse Rational 3 := Sparse.atom 2
  ((x.sub y).add (Sparse.constant (1 / 2))).add ((Sparse.constant (1 / 100)).mul (z.mul z))

set_option genInjectivity false in
/-- The actual admitted original mixed cell with the two chosen edge labels. -/
private structure EdgeWitness where
  /-- The vertex values are the table of the original inspection. -/
  readings : VertexReadings equation cube 1
  /-- The original mixed attempt. -/
  attempt : MixedAttempt readings
  /-- The inspected tetrahedron is the same attempt. -/
  original : inspect equation cube 1 = .mixed readings attempt
  /-- All tests on the retained original attempt succeeded. -/
  admitted : attempt.Admitted
  /-- Vertex two is on the original negative face. -/
  negative : readings.label 2 = false
  /-- Vertex zero is on the original positive face. -/
  positive : readings.label 0 = true

/-- Run the actual original inspection and retain the expected edge only when its checks pass. -/
private def checkedEdge : Option EdgeWitness :=
  match original : inspect equation cube 1 with
  | .mixed readings attempt =>
    match attempt.verify with
    | .admitted admitted =>
      if negative : readings.label 2 = false then
        if positive : readings.label 0 = true then
          some ⟨readings, attempt, original, admitted, negative, positive⟩
        else none
      else none
    | .inconclusive _ => none
  | _ => none

namespace EdgeWitness

/-- The original fiber from vertex two to vertex zero. -/
private def edge (witness : EdgeWitness) : Fiber witness.readings.label :=
  Fiber.ofEdge 2 0 witness.negative witness.positive

/-- A rational interior point from which to recover the same original fiber. -/
private def middle (witness : EdgeWitness) : Barycentric :=
  witness.edge.atTime (1 / 2) (by decide +kernel) (by decide +kernel)

/-- Both faces have positive mass at the original edge midpoint. -/
private theorem mixed (witness : EdgeWitness) : witness.middle.Mixed witness.readings.label :=
  witness.edge.atTime_mixed (by decide +kernel : (0 : Rational) < 1 / 2)
    (by decide +kernel : (1 / 2 : Rational) < 1)

/-- The original fiber recovered from the retained midpoint. -/
private def recovered (witness : EdgeWitness) : Fiber witness.readings.label :=
  witness.middle.fiber witness.readings.label witness.mixed

/-- The recovered endpoints are the original cube vertices two and zero. -/
private theorem endpoint_positions (witness : EdgeWitness) :
    witness.recovered.first.position (cube.tetrahedronVertices 1) = (⟨0, 1, 1⟩ : Vector3 Rational) ∧
      witness.recovered.last.position (cube.tetrahedronVertices 1) = (⟨0, 0, 0⟩ : Vector3 Rational) := by
  have same (vertex : Fin 4) := witness.edge.atTime_fiber_weight
    (by decide +kernel : (0 : Rational) < 1 / 2) (by decide +kernel : (1 / 2 : Rational) < 1) vertex
  have read (endpoint original : Barycentric) (weights : ∀ vertex, endpoint.weight vertex = original.weight vertex)
      (axis : Fin 3) : endpoint.affine (cube.tetrahedronCoordinate 1 axis) =
        original.affine (cube.tetrahedronCoordinate 1 axis) :=
    sumFin_congr (fun vertex => congrArg (fun weight => weight * cube.tetrahedronCoordinate 1 axis vertex)
      (weights vertex))
  have original (axis : Fin 3) :=
    Fiber.ofEdge_affine 2 0 witness.negative witness.positive (cube.tetrahedronCoordinate 1 axis)
  have first (axis : Fin 3) :=
    (read witness.recovered.first witness.edge.first (fun index => (same index).1) axis).trans (original axis).1
  have last (axis : Fin 3) :=
    (read witness.recovered.last witness.edge.last (fun index => (same index).2) axis).trans (original axis).2
  constructor
  · rw [cube.tetrahedron_position_eq, first 0, first 1, first 2]
    rfl
  · rw [cube.tetrahedron_position_eq, last 0, last 1, last 2]
    rfl

/-- The polynomial in the original oriented clock. -/
private def clockPolynomial (time : Rational) : Rational :=
  (time ^ 2 + 98 * time - 49) / 100

/-- The original restriction reads the same displayed quadratic at every rational clock. -/
private theorem restrict_eq (witness : EdgeWitness) (time : Rational) :
    witness.recovered.restrict (cube.tetrahedronVertices 1) (spatialEval equation) time =
      clockPolynomial time := by
  unfold Fiber.restrict
  rw [witness.endpoint_positions.1, witness.endpoint_positions.2]
  let coordinates : Fin 3 → Rational := fun axis => if axis = 0 then 0 else 1 - time
  have position :
      Vector3.add (Vector3.scale (1 - time) (⟨0, 1, 1⟩ : Vector3 Rational)) (Vector3.scale time ⟨0, 0, 0⟩) =
        ⟨coordinates 0, coordinates 1, coordinates 2⟩ := by
    apply Vector3.ext
    · change (1 - time) * 0 + time * 0 = coordinates 0
      have read : coordinates 0 = 0 := rfl
      rw [read]
      ring1
    · change (1 - time) * 1 + time * 0 = coordinates 1
      have read : coordinates 1 = 1 - time := rfl
      rw [read]
      ring1
    · change (1 - time) * 1 + time * 0 = coordinates 2
      have read : coordinates 2 = 1 - time := rfl
      rw [read]
      ring1
  rw [position, spatialEval_coordinates equation coordinates]
  unfold equation clockPolynomial
  simp only [Sparse.eval_add, Sparse.eval_sub, Sparse.eval_atom, Sparse.eval_constant, Sparse.eval_mul]
  have r0 : coordinates 0 = 0 := rfl
  have r1 : coordinates 1 = 1 - time := rfl
  have r2 : coordinates 2 = 1 - time := rfl
  rw [r0, r1, r2]
  have hundredNonzero : (100 : Rational) ≠ 0 := by decide +kernel
  apply Fraction.Field.mul_right_cancel_of_ne hundredNonzero
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ hundredNonzero]
  calc
    _ = (0 - (1 - time)) * 100 + (1 / 2 : Rational) * 100 +
        ((1 / 100 : Rational) * 100) * ((1 - time) * (1 - time)) := by ring1
    _ = _ := by
      rw [show (1 / 2 : Rational) * 100 = 50 by decide +kernel,
        show (1 / 100 : Rational) * 100 = 1 by decide +kernel]
      ring1

/-- A rational clock zero would give a rational square equal to two. -/
private theorem clock_ne_zero (time : Rational) : clockPolynomial time ≠ 0 := by
  intro zero
  have hundredNonzero : (100 : Rational) ≠ 0 := by decide +kernel
  have numerator : time ^ 2 + 98 * time - 49 = 0 := by
    have cleared := congrArg (fun value : Rational => value * 100) zero
    unfold clockPolynomial at cleared
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ hundredNonzero, zero_mul] at cleared
    exact cleared
  let candidate := (time + 49) / 35
  apply (Fraction.Square.inspect (2 : Rational)).not_square_of_missing (by decide +kernel) candidate
  have scale : candidate * 35 = time + 49 :=
    Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
  apply Fraction.Field.mul_right_cancel_of_ne (c := (35 * 35 : Rational)) (by decide +kernel)
  calc
    _ = (candidate * 35) * (candidate * 35) := by ring1
    _ = (time + 49) * (time + 49) := by rw [scale]
    _ = (time ^ 2 + 98 * time - 49) + 2 * (35 * 35) := by ring1
    _ = _ := by rw [numerator, zero_add]

/-- The original admitted restriction has no exact rational zero. -/
private theorem restrict_ne_zero (witness : EdgeWitness) (time : Rational) :
    witness.recovered.restrict (cube.tetrahedronVertices 1) (spatialEval equation) time ≠ 0 := by
  rw [witness.restrict_eq]
  exact clock_ne_zero time

/-- The actual original admitted crossing bracket from the rational midpoint. -/
private def bracket (witness : EdgeWitness) :
    Bracket (witness.recovered.restrict (cube.tetrahedronVertices 1) (spatialEval equation)) 0 :=
  witness.admitted.faceSigns.crossing witness.middle witness.mixed

/-- Every finite refinement keeps the original signed clock observations. -/
private theorem refined_brackets (witness : EdgeWitness) (depth : Nat) :
    let saved := Bracket.latest (witness.bracket.refine depth)
    saved.interval.Refines witness.bracket.interval ∧
      saved.lowerValue = clockPolynomial saved.interval.lower ∧
      saved.upperValue = clockPolynomial saved.interval.upper ∧
      saved.lowerValue < 0 ∧ 0 < saved.upperValue := by
  let saved := Bracket.latest (witness.bracket.refine depth)
  have lower := saved.lower_eq.trans (witness.restrict_eq saved.interval.lower)
  have upper := saved.upper_eq.trans (witness.restrict_eq saved.interval.upper)
  have lowerNonzero : saved.lowerValue ≠ 0 := fun zero => clock_ne_zero _ (lower.symm.trans zero)
  have upperNonzero : saved.upperValue ≠ 0 := fun zero => clock_ne_zero _ (upper.symm.trans zero)
  exact ⟨witness.bracket.refine_latest_refines depth, lower, upper,
    ⟨saved.below, fun opposite => lowerNonzero (le_antisymm saved.below opposite)⟩,
    ⟨saved.above, fun opposite => upperNonzero (le_antisymm opposite saved.above)⟩⟩

end EdgeWitness

/-- Run the original admitted witness and inspect two finite brackets on its same edge. -/
private def checksOriginalBracket : Bool :=
  match checkedEdge with
  | none => false
  | some witness =>
    let middle := Bracket.latest (witness.bracket.refine 4)
    let last := Bracket.latest (witness.bracket.refine 10)
    decide (middle.interval.lower = 7 / 16 ∧ middle.interval.upper = 1 / 2 ∧
      last.interval.lower = 509 / 1024 ∧ last.interval.upper = 255 / 512 ∧
      last.lowerValue = EdgeWitness.clockPolynomial last.interval.lower ∧
      last.upperValue = EdgeWitness.clockPolynomial last.interval.upper ∧
      last.lowerValue < 0 ∧ 0 < last.upperValue)

#guard checksOriginalBracket


end TestPurelib.Geometry.ImplicitNonrationalEdge
