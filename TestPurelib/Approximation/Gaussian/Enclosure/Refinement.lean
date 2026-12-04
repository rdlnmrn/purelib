module

import Purelib.Approximation.Gaussian.Name.Coherent.Refinement.Inspection
import Purelib.Approximation.Gaussian.Name.Coherent.Cell
import Purelib.Approximation.Gaussian.Name.Coherent.Cell.Refinement
import Purelib.Approximation.Gaussian.Enclosure.Ball.Refinement
import Purelib.Data.Rat.Fraction.Literal

/-! Original ball-refinement budgets and retained inspected views preserve
actual centers, requests and process states without replacing their owners. -/

namespace TestPurelib.Approximation.Gaussian.Enclosure.Refinement

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Literal (rationalLiteral)
open Purelib.Approximation.Gaussian.Enclosure (Ball)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed Cell)
open Purelib.Approximation.Gaussian.Name.Coherent.Refinement (Inspection State)

/-- Retain a noncentral original inner enclosure with a genuine positive radius. -/
private def inner : Ball := ⟨⟨1 / 8, 0⟩, rationalLiteral 1 1024 (by decide), by decide⟩

/-- Retain the original small cell used as the enclosing region. -/
private def cell : Cell := ⟨0, 1 / 16, by decide, by decide⟩

/-- Exact numerical budgets prove whole-ball refinement, rather than only sampled inclusion. -/
theorem whole_ball : Ball.Refinement.Refines inner cell.enclosure :=
  Ball.Refinement.refines_of_bound inner cell.enclosure (by decide)

/-- The original noncentral inner center is genuinely admitted by the same target cell. -/
theorem original_center : cell.enclosure.Contains inner.center := whole_ball inner.contains_center

/-- Retain the distinct original smaller enclosure with its exact normalized squared radius. -/
private def excluded : Ball := ⟨0, rationalLiteral 1 128 (by decide), by decide⟩

/-- A smaller original target excludes an actual original inner reading, so that refinement is impossible. -/
theorem excluded_ball : ¬ Ball.Refinement.Refines inner excluded := by
  intro relation
  have excludedReading : ¬ excluded.Contains inner.center := by decide
  exact excludedReading (relation inner.contains_center)

/-- Retain the actual original terminating process supplied to inspection. -/
private def original := CoherentNamed.Coherence.exact 0

/-- Cache one prescribed refinement and its same original enclosure. -/
private def inspection := Inspection.request (State.initial original) (1 / 16) (by decide)

/-- The original constant process's cached enclosure has its actual unchanged center and radius. -/
theorem original_enclosure : inspection.ball.center = 0 ∧ inspection.ball.radiusSq = 0 := ⟨rfl, rfl⟩

/-- The actual cached inspected ball supplies the based original process's small-cell membership. -/
theorem original_member : Cell.CellMember cell inspection.based :=
  inspection.based_member cell (Ball.Refinement.refines_of_bound inspection.ball cell.enclosure (by decide))

/-- Cache the finite original sampled state selected by the actual exact-output comparison. -/
private def exactRefinement := cell.refineOfExact original
  (Approximation.Gaussian.Equivalence.NamedEquivalent.refl original.name)

/-- The actual comparison and coherence requests compute the expected finite next index. -/
theorem original_exact_refinement_index : exactRefinement.val.nextIndex = 8 := by decide

/-- The computed original sampled future carries whole-process membership in the same retained cell. -/
theorem original_exact_refinement_member :
    Cell.CellMember cell (original.based exactRefinement.val.source) := exactRefinement.property

end TestPurelib.Approximation.Gaussian.Enclosure.Refinement
