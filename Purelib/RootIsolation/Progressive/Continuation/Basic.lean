module

meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
public import Purelib.Geometry.Rational.Box.Bounds
public import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Refinement
public import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table
public import Purelib.Polynomial.Winding.Box.Basic
import Purelib.Tactic.Ring
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Basic

/-! Repeatable coefficient and root continuation programs. -/

public section

open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial

namespace Purelib.RootIsolation.Progressive.Continuation.Basic

open Purelib.Data.Gaussian

/-! ## Repeatable coefficient/root continuation programs -/

set_option genInjectivity false in
/-- Coefficient-target and state-refinement operations of a progressive root continuation program. -/
structure RootContinuationStep (State : Type) where
  /-- Compute the coefficient allowance required for a displayed refinement request. -/
  coefficientTarget : State → Fraction.Rational → Fraction.Rational
  /-- Advance the coefficient reading and every indexed owner for a positive accuracy request. -/
  refine : (state : State) → (epsilon : Fraction.Rational) → 0 < epsilon → State

set_option genInjectivity false in
/-- Initial-table, degree, winding, refinement and separation laws for progressive continuation states. -/
structure RootContinuationStateLaws (initialTable : CoefficientTable) (State : Type) (initial : State)
    (table : State → CoefficientTable) (box : State → Fin initialTable.degree → Box) : Prop where
  /-- The initial state carries the specified original coefficient table. -/
  initial_table : table initial = initialTable
  /-- Every state retains the original coefficient degree. -/
  table_degree : ∀ state, (table state).degree = initialTable.degree
  /-- The original coefficient table has degree at least two. -/
  degreeAtLeastTwo : 2 ≤ initialTable.degree
  /-- Every retained owner box has strictly positive width and height. -/
  proper : ∀ state index, (box state index).Proper
  /-- Each retained owner box has raw winding four for its actual state polynomial. -/
  rawWindingFour : ∀ state index, Winding.Box.Basic.quadrupledBoxWinding (table state).polynomial (box state index) = 4
  /-- Every owner box refines the corresponding original indexed owner box. -/
  refinesInitial : ∀ state index, (box state index).Refines (box initial index)
  /-- Different original degree indices have separated owner boxes in every state. -/
  pairwiseSeparated : ∀ state left right, left ≠ right → (box state left).Separated (box state right)

set_option genInjectivity false in
/-- Positivity, table-refinement, nesting and accuracy laws for a progressive root continuation step. -/
structure RootContinuationRefineLaws (initialTable : CoefficientTable) (State : Type)
    (table : State → CoefficientTable) (box : State → Fin initialTable.degree → Box)
    (step : RootContinuationStep State) : Prop where
  /-- A positive request gives a positive coefficient allowance target. -/
  coefficientTarget_pos : ∀ state {epsilon}, 0 < epsilon → 0 < step.coefficientTarget state epsilon
  /-- The next state contains exactly the original table's prescribed simultaneous refinement. -/
  refine_table : ∀ state epsilon positive,
    table (step.refine state epsilon positive) =
      (table state).refine (step.coefficientTarget state epsilon) (coefficientTarget_pos state positive)
  /-- Each refined owner box refines its corresponding preceding box. -/
  nested : ∀ state epsilon positive index, (box (step.refine state epsilon positive) index).Refines (box state index)
  /-- Each refined owner box lies strictly inside its corresponding preceding box. -/
  strict : ∀ state epsilon positive index,
    (box (step.refine state epsilon positive) index).StrictInterior (box state index)
  /-- Every refined owner's squared diagonal is at most the squared requested accuracy. -/
  accurate : ∀ state epsilon positive index, (box (step.refine state epsilon positive) index).diagonalSq ≤ epsilon ^ 2

set_option genInjectivity false in
/-- A finite, executable continuation program for all simple root owners of
one progressive monic coefficient table.  A state contains one simultaneous
coefficient reading and one rational owner box for every degree index.  The
single refinement operation advances the coefficient table and every owner
together; the laws state the numerical facts needed by the generic CCL
transducer.

This structure is the exact boundary between the quantitative chamber
argument and the arithmetic output machinery.  In particular, the
`refine_table` field prevents an implementation from silently replacing the
progressive coefficients by an unrelated sequence of rational polynomials. -/
structure RootContinuation (initialTable : CoefficientTable) where
  /-- The executable state type carrying a simultaneous coefficient reading and root owners. -/
  State : Type
  /-- The retained initial continuation state. -/
  initial : State
  /-- Read the actual coefficient table carried by each state. -/
  table : State → CoefficientTable
  /-- Read the retained rational owner box for each state and original degree index. -/
  box : State → Fin initialTable.degree → Box
  /-- Each state polynomial has positive boundary clearance on every retained owner box. -/
  clearance : ∀ state index, Clearance.Box.Boundary.Basic.BoundaryClearance (table state).polynomial (box state index)
  /-- Coefficient-target and state-refinement operations. -/
  step : RootContinuationStep State
  /-- Initial-table, degree, winding, refinement and separation laws. -/
  stateLaws : RootContinuationStateLaws initialTable State initial table box
  /-- Positivity, table-refinement, nesting and accuracy laws. -/
  refineLaws : RootContinuationRefineLaws initialTable State table box step

constructive_injectivity RootContinuation

end Purelib.RootIsolation.Progressive.Continuation.Basic

namespace Purelib.RootIsolation.Progressive.Continuation.Basic
namespace RootContinuation

open Purelib.Data.Gaussian

/-- Compute the coefficient allowance required for a displayed refinement request. -/
abbrev coefficientTarget {initialTable : CoefficientTable} (continuation : RootContinuation initialTable) :
    continuation.State → Fraction.Rational → Fraction.Rational :=
  continuation.step.coefficientTarget

/-- Advance the coefficient reading and every indexed owner for a positive accuracy request. -/
abbrev refine {initialTable : CoefficientTable} (continuation : RootContinuation initialTable) :
    (state : continuation.State) → (epsilon : Fraction.Rational) → 0 < epsilon → continuation.State :=
  continuation.step.refine

/-- The initial state carries the specified original coefficient table. -/
theorem initial_table {initialTable : CoefficientTable} (continuation : RootContinuation initialTable) :
    continuation.table continuation.initial = initialTable :=
  continuation.stateLaws.initial_table

/-- Every state retains the original coefficient degree. -/
theorem table_degree {initialTable : CoefficientTable} (continuation : RootContinuation initialTable) :
    ∀ state, (continuation.table state).degree = initialTable.degree :=
  continuation.stateLaws.table_degree

/-- The original coefficient table has degree at least two. -/
theorem degreeAtLeastTwo {initialTable : CoefficientTable} (continuation : RootContinuation initialTable) :
    2 ≤ initialTable.degree :=
  continuation.stateLaws.degreeAtLeastTwo

/-- Every retained owner box has strictly positive width and height. -/
theorem proper {initialTable : CoefficientTable} (continuation : RootContinuation initialTable) :
    ∀ state index, (continuation.box state index).Proper :=
  continuation.stateLaws.proper

/-- Each retained owner box has raw winding four for its actual state polynomial. -/
theorem rawWindingFour {initialTable : CoefficientTable} (continuation : RootContinuation initialTable) :
    ∀ state index,
      Winding.Box.Basic.quadrupledBoxWinding (continuation.table state).polynomial (continuation.box state index) = 4 :=
  continuation.stateLaws.rawWindingFour

/-- Every owner box refines the corresponding original indexed owner box. -/
theorem refinesInitial {initialTable : CoefficientTable} (continuation : RootContinuation initialTable) :
    ∀ state index, (continuation.box state index).Refines (continuation.box continuation.initial index) :=
  continuation.stateLaws.refinesInitial

/-- Different original degree indices have separated owner boxes in every state. -/
theorem pairwiseSeparated {initialTable : CoefficientTable} (continuation : RootContinuation initialTable) :
    ∀ state left right, left ≠ right → (continuation.box state left).Separated (continuation.box state right) :=
  continuation.stateLaws.pairwiseSeparated

/-- A positive request gives a positive coefficient allowance target. -/
theorem coefficientTarget_pos {initialTable : CoefficientTable} (continuation : RootContinuation initialTable) :
    ∀ state {epsilon}, 0 < epsilon → 0 < continuation.coefficientTarget state epsilon :=
  continuation.refineLaws.coefficientTarget_pos

/-- The next state contains exactly the original table's prescribed simultaneous refinement. -/
theorem refine_table {initialTable : CoefficientTable} (continuation : RootContinuation initialTable) :
    ∀ state epsilon positive,
      continuation.table (continuation.refine state epsilon positive) =
        (continuation.table state).refine (continuation.coefficientTarget state epsilon)
          (continuation.coefficientTarget_pos state positive) :=
  continuation.refineLaws.refine_table

/-- Each refined owner box refines its corresponding preceding box. -/
theorem nested {initialTable : CoefficientTable} (continuation : RootContinuation initialTable) :
    ∀ state epsilon positive index,
      (continuation.box (continuation.refine state epsilon positive) index).Refines (continuation.box state index) :=
  continuation.refineLaws.nested

/-- Each refined owner box lies strictly inside its corresponding preceding box. -/
theorem strict {initialTable : CoefficientTable} (continuation : RootContinuation initialTable) :
    ∀ state epsilon positive index,
      (continuation.box (continuation.refine state epsilon positive) index).StrictInterior
        (continuation.box state index) :=
  continuation.refineLaws.strict

/-- Every refined owner's squared diagonal is at most the squared requested accuracy. -/
theorem accurate {initialTable : CoefficientTable} (continuation : RootContinuation initialTable) :
    ∀ state epsilon positive index,
      (continuation.box (continuation.refine state epsilon positive) index).diagonalSq ≤ epsilon ^ 2 :=
  continuation.refineLaws.accurate

open Purelib.RootIsolation in

/-- The finite degree index shared by every retained continuation state. -/
abbrev Index {initialTable :
  CoefficientTable}
    (_continuation : Progressive.Continuation.Basic.RootContinuation initialTable) :=
  Fin initialTable.degree

/-- The initial coefficient table has positive degree. -/
theorem degreePositive
    {initialTable : CoefficientTable}
    (continuation : Progressive.Continuation.Basic.RootContinuation initialTable) :
    0 < initialTable.degree :=
  (by decide : (0 : Nat) < 2).trans_le continuation.degreeAtLeastTwo

/-- Every state's polynomial retains degree at least two. -/
theorem polynomialDegreeAtLeastTwo
    {initialTable : CoefficientTable}
    (continuation : Progressive.Continuation.Basic.RootContinuation initialTable)
    (state : continuation.State) :
    2 ≤ (continuation.table state).polynomial.natDegree := by
  rw [(continuation.table state).polynomial_natDegree,
    continuation.table_degree state]
  exact continuation.degreeAtLeastTwo

/-- Every state's polynomial retains positive degree. -/
theorem polynomialDegreePositive
    {initialTable : CoefficientTable}
    (continuation : Progressive.Continuation.Basic.RootContinuation initialTable)
    (state : continuation.State) :
    0 < (continuation.table state).polynomial.natDegree := by
  rw [(continuation.table state).polynomial_natDegree,
    continuation.table_degree state]
  exact continuation.degreePositive

end RootContinuation
end Purelib.RootIsolation.Progressive.Continuation.Basic

end
