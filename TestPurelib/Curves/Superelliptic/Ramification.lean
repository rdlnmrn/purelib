module

import Purelib.Curves.Superelliptic.Topology.Cells.Ramification
import Purelib.Data.Fin.Bijection.Power
import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Power.Gaussian.Bezout
import Purelib.Polynomial.Power.Gaussian.Squarefree
import TestPurelib.Curves.Superelliptic.Inputs

/-! # Ramification of the squarefree three-sheet quartic and cubic -/

namespace TestPurelib.Curves.Superelliptic.Ramification

open Purelib.Curves.Superelliptic
open Purelib.Data
open Purelib.Data.Fin.Bijection
open Purelib.Polynomial
open TestPurelib.Curves.Superelliptic.Inputs

/-- The original squarefree cubic with three sheets has three infinity returns. -/
private def cubic : Curve 3 where
  polynomial := Power.Gaussian.rootPolynomial 1 ⟨3, by decide⟩
  nonzero := Power.Gaussian.Bezout.polynomial_nonzero 1 ⟨3, by decide⟩
  squarefree := Power.Gaussian.Squarefree.squarefree
    (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) ⟨3, by decide⟩
  degreeShape := ⟨by rewrite [Power.Gaussian.rootPolynomial_degree]; decide, by decide⟩

/-- The original cubic polynomial has degree three. -/
private theorem cubic_degree : cubic.polynomial.natDegree = 3 :=
  Power.Gaussian.rootPolynomial_degree 1 ⟨3, by decide⟩

/-- The quartic polygon cells are computed from the original curve. -/
private def quarticCells : quarticCurve.toCurve.CellPreparation := quarticCurve.toCurve.prepareCells

/-- The cubic polygon cells are computed from the original curve. -/
private def cubicCells : cubic.CellPreparation := cubic.prepareCells

/-- One cycle above infinity sends every quartic sheet to every other sheet in fewer than three turns. -/
private theorem quartic_infinity (first last : Fin 3) :
    ∃ turns : Fin 3, iterateForward (quarticCells.vertexTurn 0) turns.val first = last := by
  apply (quarticCells.same_vertex_iff_turns 0 first last).mp
  exact congrArg Sum.inr (quarticCells.components.component_eq_of_ramification_one
    quarticCurve.ramificationDivisor_eq_one _ _)

/-- The original quartic infinity component has ramification index three. -/
private theorem quartic_infinity_firstReturn
    (component : Fin quarticCells.components.components.length) :
    let sheet := (quarticCells.components.component component).1
    let turn := quarticCells.vertexTurn 0
    iterateForward turn 3 sheet = sheet ∧
      ∀ steps, 0 < steps → steps < 3 → iterateForward turn steps sheet ≠ sheet := by
  have firstReturn := quarticCells.vertexTurn_infinity_firstReturn component
  have basePower : quarticCurve.toCurve.infinityBasePower = 3 := quarticCurve.infinityBasePower_eq
  rewrite [basePower] at firstReturn
  exact firstReturn

/-- The actual degree-three closing turn fixes every original cubic sheet. -/
private theorem cubic_infinity (sheet : Fin 3) : (cubicCells.vertexTurn 0).forward sheet = sheet := by
  have action := (cubicCells.vertexTurn_infinity sheet).trans (cubicCells.components.action_forward sheet)
  have exponent := congrArg (fun degree : Nat => (power cubic.powerMonodromy.reverse degree).forward sheet)
    cubic_degree
  have iterate := power_forward cubic.powerMonodromy.reverse 3 sheet
  exact action.trans (exponent.trans (iterate.trans
    ((Cycle.IsSingleCycle.reverse cubic.powerMonodromy_isSingleCycle).return_at_count sheet)))

/-- Distinct cubic sheets lie over distinct actual lifted infinity vertices. -/
private theorem cubic_infinity_injective (first last : Fin 3)
    (same : cubicCells.components.vertexAbove cubicCells.positions 0 first =
      cubicCells.components.vertexAbove cubicCells.positions 0 last) : first = last := by
  obtain ⟨turns, reaches⟩ := (cubicCells.same_vertex_iff_turns 0 first last).mp same
  have stays (steps : Nat) : iterateForward (cubicCells.vertexTurn 0) steps first = first := by
    induction steps with
    | zero => rfl
    | succ steps prior =>
      exact (cubic_infinity _).trans prior
  exact (stays turns.val).symm.trans reaches

/-- The actual quartic polygon lists have Euler characteristic minus four. -/
private theorem quartic_euler :
    (quarticCells.complex.vertices.length : Int) - (quarticCells.complex.edges.length : Int) +
      (quarticCells.complex.faces.length : Int) = -4 := by
  have defect := quarticCells.ramificationDefect_eq_profile.trans quarticCurve.toCurve.branchProfile_totalDefect
  rewrite [quarticCurve.ramificationDivisor_eq_one] at defect
  exact quarticCells.riemannHurwitz.trans
    ((congrArg (fun defect : Nat => (2 : Int) * (3 : Nat) - defect) defect).trans (by decide))

/-- The actual cubic polygon lists have Euler characteristic zero. -/
private theorem cubic_euler :
    (cubicCells.complex.vertices.length : Int) - (cubicCells.complex.edges.length : Int) +
      (cubicCells.complex.faces.length : Int) = 0 := by
  have defect := cubicCells.ramificationDefect_eq_profile.trans cubic.branchProfile_totalDefect
  rewrite [cubic_degree] at defect
  have infinityCount : cubic.ramificationDivisor = 3 := by decide
  rewrite [infinityCount] at defect
  exact cubicCells.riemannHurwitz.trans
    ((congrArg (fun defect : Nat => (2 : Int) * (3 : Nat) - defect) defect).trans (by decide))

end TestPurelib.Curves.Superelliptic.Ramification
