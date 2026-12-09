module

import Purelib.Approximation.Gaussian.Name.CCL.Semantics
public import Purelib.Data.CCL.Progressive.Cursor.Request
public import Purelib.RootIsolation.Progressive.Continuation.Residual
import Purelib.Polynomial.Winding.Box.Residual
import Purelib.Geometry.Projective.Line.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Residual
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.CCL.Transducer.Machine.Advance
import Purelib.Data.CCL.Transducer.Machine.Semantics.Basic
import Purelib.Data.CCL.Transducer.Mode.Semantics
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Projective.Chordal.Basic
import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table
import Purelib.RootIsolation.Progressive.Continuation.Basic
import Purelib.Tactic.Ring
public import Purelib.RootIsolation.Progressive.Continuation.Approximation
import Purelib.Data.CCL.Progressive.Cursor.Image
public import Purelib.Approximation.Gaussian.Name.CCL.Output
import Purelib.Data.CCL.Transducer.Machine.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

/-! CCL output realizations for progressive root continuation programs. -/

public section

open Purelib.Data.CCL.Transducer (Machine)
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation

namespace Purelib.RootIsolation.Progressive.Continuation.Basic
namespace RootContinuation

open Purelib.Data.Gaussian

/-- Start the persistent raw-word cursor in a retained owner box, defaulting to its initial state. -/
@[expose] def rootCursorAt
    {initialTable : CoefficientTable}
    (continuation : RootContinuation initialTable)
    (index : continuation.Index) (state : continuation.State := continuation.initial) :
    CCL.Progressive.Cursor.Request.State (continuation.toProcess index) state :=
  CCL.Progressive.Cursor.Request.State.initial (continuation.toProcess index) state

/-- Every possible tail of a live root cursor represents a point in its original winding box.

The polynomial is the coefficient reading retained at that very state. Each candidate satisfies its
finite residual bound, including after further prefix and precision requests.
-/
theorem cursor_candidate_residual {reference : CoefficientTable} (continuation : RootContinuation reference)
    (state : continuation.State) (index : continuation.Index)
    (cursor : CCL.Progressive.Cursor.Request.State (continuation.toProcess index) state)
    {tail : Basic.Canonical} (possible : CCL.Transducer.Mode.Semantics.SemanticMode.possible cursor.machine.mode tail) :
    ∃ z, (continuation.box state index).Contains z ∧
      (CCL.Progressive.Cursor.Image.Machine.image cursor.machine tail).Equivalent
        (Geometry.Projective.Line.Proj.affine z) ∧
      Norm.Basic.normSq ((continuation.table state).polynomial.eval z) ≤
        4 * Dense.Gaussian.Bounds.Box.Residual.anchorResidualBound (continuation.table state).polynomial
          (continuation.box continuation.initial index) (continuation.box state index) := by
  obtain ⟨z, inside, represents⟩ := cursor.exact.exact possible
  refine ⟨z, inside, represents, ?_⟩
  apply Winding.Box.Residual.normSq_eval_le_four_anchorResidualBound (continuation.table state).polynomial
    (continuation.polynomialDegreePositive state) (continuation.refinesInitial state index)
    (continuation.proper state index) _ inside
  rw [continuation.rawWindingFour state index]
  decide

/-- Any two possible values after a root-cursor request have squared chordal distance at most the requested bound. -/
theorem rootCursorAt_request_chordalSq_le
    {initialTable : CoefficientTable}
    (continuation : RootContinuation initialTable)
    (index : continuation.Index) (epsilonSq : Fraction.Rational)
    (positive : 0 < epsilonSq) (count : Nat)
    {left right : Basic.Canonical}
    (leftPossible : CCL.Transducer.Mode.Semantics.SemanticMode.possible
      ((continuation.rootCursorAt index).request
        epsilonSq positive count).machine.mode left)
    (rightPossible : CCL.Transducer.Mode.Semantics.SemanticMode.possible
      ((continuation.rootCursorAt index).request
        epsilonSq positive count).machine.mode right) :
    Geometry.Projective.Chordal.Basic.chordalSq
        (CCL.Progressive.Cursor.Image.Machine.image ((continuation.rootCursorAt index).request
          epsilonSq positive count).machine left)
        (CCL.Progressive.Cursor.Image.Machine.image ((continuation.rootCursorAt index).request
          epsilonSq positive count).machine right) ≤ epsilonSq :=
  (continuation.rootCursorAt index).request_pair_chordalSq_le
    epsilonSq positive count leftPossible rightPossible

/-- A root-cursor request preserves the previously emitted raw prefix. -/
theorem rootCursorAt_request_extends
    {initialTable : CoefficientTable}
    (continuation : RootContinuation initialTable)
    (index : continuation.Index) (epsilonSq : Fraction.Rational)
    (positive : 0 < epsilonSq) (count : Nat) :
    (continuation.rootCursorAt index).machine.emitted.IsPrefix
      ((continuation.rootCursorAt index).request
        epsilonSq positive count).machine.emitted :=
  (continuation.rootCursorAt index).request_extends
    epsilonSq positive count

/-- A fresh root cursor emits exactly the requested number of raw bits. -/
theorem rootCursorAt_request_length
    {initialTable : CoefficientTable}
    (continuation : RootContinuation initialTable)
    (index : continuation.Index) (epsilonSq : Fraction.Rational)
    (positive : 0 < epsilonSq) (count : Nat) :
    ((continuation.rootCursorAt index).request
        epsilonSq positive count).machine.emitted.length = count := by
  have length := (continuation.rootCursorAt index).request_length
    epsilonSq positive count
  have initialLength :
      (continuation.rootCursorAt index).machine.emitted.length = 0 := rfl
  rw [initialLength, Nat.zero_add] at length
  exact length

/-- Every finite advance of the retained root name remains an exact cursor for its original process and initial state.
-/
theorem rootNameAt_exact
    {initialTable : CoefficientTable}
    (continuation : RootContinuation initialTable)
    (index : continuation.Index) (count : Nat) :
    Machine.Semantics.Basic.ExactCursor
      (continuation.toProcess index) continuation.initial
      (Machine.Advance.advance
        (continuation.rootNameAt index).machine count) :=
  open Purelib.Approximation.Gaussian in Name.CCL.Semantics.Named.advance_exact
    (continuation.rootNameAt index) count

/-- Advancing a fresh root name preserves its prefix and emits exactly the requested number of bits. -/
theorem rootNameAt_productive
    {initialTable : CoefficientTable}
    (continuation : RootContinuation initialTable)
    (index : continuation.Index) (count : Nat) :
    (continuation.rootNameAt index).machine.emitted.IsPrefix
        (Machine.Advance.advance
          (continuation.rootNameAt index).machine count).emitted ∧
      (Machine.Advance.advance
          (continuation.rootNameAt index).machine count).emitted.length =
        count :=
  (continuation.rootNameAt index).productive count

end RootContinuation
end Purelib.RootIsolation.Progressive.Continuation.Basic

end
