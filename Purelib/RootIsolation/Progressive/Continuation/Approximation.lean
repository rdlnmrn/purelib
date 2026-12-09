module

public import Purelib.Approximation.Gaussian.Enclosure.Ball.Box
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Process.Basic
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table
public import Purelib.RootIsolation.Progressive.Continuation.Basic
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Enclosure.Ball.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Sample

/-! Approximation witnesses for progressive root continuation programs. -/

public section

open Purelib.Data.Rat.Bounds
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Approximation.Gaussian
open Purelib
open Purelib.Polynomial
open Purelib.RootIsolation

namespace Purelib.RootIsolation.Progressive.Continuation.Basic
namespace RootContinuation

open Purelib.Data.Gaussian

/-- One root owner as a progressive squared-error process.  Its possible
values are exactly the rational points in the current certified box, and a
process refinement invokes the common coefficient/root continuation step. -/
@[expose] def toProcess
    {initialTable : CoefficientTable}
    (continuation : RootContinuation initialTable)
    (index : continuation.Index) : Process where
  State := continuation.State
  ball state :=
    Enclosure.Ball.ofBox (continuation.box state index)
  Possible state value := (continuation.box state index).Contains value
  witness state :=
    ⟨(continuation.box state index).anchor,
      (continuation.box state index).contains_anchor⟩
  refine state target positive :=
    continuation.refine state
      (AccuracyRadius.accuracyRadius target)
      (AccuracyRadius.accuracyRadius_pos positive)
  centerBound :=
    (continuation.box continuation.initial index).normSqBound
  laws := by
    exact
      { possible_inside := by
          intro state value possible
          exact Enclosure.Ball.contains_ofBox possible
        refine_persists := by
          intro state target positive value possible
          exact (continuation.nested state
            (AccuracyRadius.accuracyRadius target)
            (AccuracyRadius.accuracyRadius_pos positive) index).contains
              possible
        accurate := by
          intro state target positive
          exact (continuation.accurate state
            (AccuracyRadius.accuracyRadius target)
            (AccuracyRadius.accuracyRadius_pos positive) index).trans_lt
              (AccuracyRadius.accuracyRadius_sq_lt positive)
        centerBound_nonneg :=
          (continuation.box continuation.initial index).normSqBound_nonneg
        center_bounded := by
          intro state
          exact (continuation.box continuation.initial index).normSq_le_normSqBound
            ((continuation.refinesInitial state index).contains
              (continuation.box state index).contains_anchor) }

/-- The arithmetic-ready CCL name belonging to one persistent root owner. -/
@[expose] def rootNameAt
    {initialTable : CoefficientTable}
    (continuation : RootContinuation initialTable)
    (index : continuation.Index) : Name.Basic.Named :=
  { process := continuation.toProcess index
    state := continuation.initial }

/-- The complete degree-indexed family of arithmetic-ready root names. -/
@[expose] def rootNames
    {initialTable : CoefficientTable}
    (continuation : RootContinuation initialTable) :
    Fin initialTable.degree → Name.Basic.Named :=
  continuation.rootNameAt

end RootContinuation
end Purelib.RootIsolation.Progressive.Continuation.Basic

end
