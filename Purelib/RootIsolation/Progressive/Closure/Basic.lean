module
meta import Purelib.Elab.ConstructiveInjectivity

import Purelib.Approximation.Gaussian.Name.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Sequence
public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Refinement
public import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table
import Purelib.RootIsolation.Progressive.Chamber.Basic
public import Purelib.RootIsolation.Progressive.Chamber.Ownership
import Purelib.RootIsolation.Progressive.Continuation.Basic
import Purelib.RootIsolation.Track.Basic
import Purelib.Tactic.Ring
public import Purelib.RootIsolation.Progressive.Continuation.Approximation
import Purelib.Geometry.Rational.Box.Separation
import Purelib.RootIsolation.Progressive.Chamber.Continuation
import Purelib.RootIsolation.State.WindingOne.Basic

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian

open Purelib.Polynomial

open Purelib.RootIsolation

section
@[expose] public section

/-!
# Progressive-coefficient polynomial roots

This file starts the effective algebraic-closure layer for coherent CCL
coefficients.  The first step is deliberately independent of root existence:
it packages finite simultaneous coefficient readings and proves the uniform
Horner estimate which turns coefficient accuracy into a constructive Rouché
certificate on a displayed rational box.

Every coefficient observation is an explicitly possible Gaussian-rational
reading of one finite process state.  No completed coefficient, completed
polynomial, root collection, or infinite stream is introduced.
-/

namespace Purelib.RootIsolation.Progressive.Closure.Basic
open Purelib.Data.Gaussian

set_option genInjectivity false in
/-- Headline output.  The `Fin reference.degree` index is the exact finite
root count; `continuation` contains the executable simultaneous coefficient
and owner refinement, while `roots` exposes those same owners as productive
arithmetic-ready CCL names.  Maximality is certified at the chamber's exact
reference reading, from which every later owner keeps a unique identity. -/
structure EffectiveAlgebraicClosure
    {reference : Dense.Gaussian.Coefficient.Progressive.Table.CoefficientTable} (chamber :
      Progressive.Chamber.Basic.SimpleRootChamber reference)
    where
  /-- The retained executable simultaneous coefficient and owner refinement. -/ continuation :
    Progressive.Continuation.Basic.RootContinuation reference
  /-- The productive arithmetic CCL names indexed by the original reference degree. -/ roots : Fin reference.degree →
    Name.Basic.Named
  /-- The retained root names are exactly those of the retained continuation. -/ roots_eq : roots =
    continuation.rootNames
  /-- The retained continuation is exactly the original chamber's continuation. -/ continuation_eq : continuation =
    chamber.continuation
  /-- Every retained live box has its original unique finite chamber owner index. -/ ownership : ∀ history index,
    Progressive.Chamber.Ownership.ChamberOwnership chamber (continuation.box history index)
  /-- Every finite pairwise-separated family of reference-polynomial tracks has cardinality at most the exact reference
    degree. -/ referenceMaximality : ∀ {familyCount : Nat}
    (family : Fin familyCount → Track.Basic.WindingOneTrack
      reference.polynomial
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox reference.polynomial)),
    (∀ left right, left ≠ right →
      (family left).initial.box.Separated (family right).initial.box) →
    familyCount ≤ reference.degree

constructive_injectivity EffectiveAlgebraicClosure

end Purelib.RootIsolation.Progressive.Closure.Basic

namespace Purelib.RootIsolation.Progressive.Continuation.Basic

open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat
open Purelib.Data.Rat.Bounds
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)

/-- Iterated nested continuation states shrinking every owner's squared diagonal below `quarterRadius 1 n`. -/
def RootContinuation.stateAt {initialTable : CoefficientTable}
    (continuation : RootContinuation initialTable) : Nat → continuation.State
  | 0 => continuation.initial
  | n + 1 =>
      continuation.refine (continuation.stateAt n)
        (AccuracyRadius.accuracyRadius (quarterRadius 1 (n + 1)))
        (AccuracyRadius.accuracyRadius_pos
          (quarterRadius_pos (by decide : (0 : Fraction.Rational) < 1) (n + 1)))

/-- Later iterated continuation states refine earlier ones at every root index. -/
theorem RootContinuation.stateAt_refines_of_le {initialTable : CoefficientTable}
    (continuation : RootContinuation initialTable) (index : Fin initialTable.degree) :
    ∀ {earlier later : Nat}, earlier ≤ later →
      (continuation.box (continuation.stateAt later) index).Refines
        (continuation.box (continuation.stateAt earlier) index)
  | earlier, later, hLe => by
      induction hLe with
      | refl => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
      | @step k _ ih =>
          exact (continuation.nested (continuation.stateAt k) _ _ index).trans ih

/-- Positive iterated continuation states satisfy the strict geometric quarter-radius squared-diagonal bound. -/
theorem RootContinuation.stateAt_diagonalSq_lt {initialTable : CoefficientTable}
    (continuation : RootContinuation initialTable) (index : Fin initialTable.degree)
    (n : Nat) :
    (continuation.box (continuation.stateAt (n + 1)) index).diagonalSq <
      quarterRadius 1 (n + 1) :=
  (continuation.accurate (continuation.stateAt n)
    (AccuracyRadius.accuracyRadius (quarterRadius 1 (n + 1)))
    (AccuracyRadius.accuracyRadius_pos
      (quarterRadius_pos (by decide : (0 : Fraction.Rational) < 1) (n + 1))) index).trans_lt
    (AccuracyRadius.accuracyRadius_sq_lt
      (quarterRadius_pos (by decide : (0 : Fraction.Rational) < 1) (n + 1)))

/-- Limit-free finite approximation sequence for one persistent root owner of a continuation. -/
def RootContinuation.rootApproximationAt {initialTable : CoefficientTable}
    (continuation : RootContinuation initialTable) (index : Fin initialTable.degree) :
    ApproximationData where
  sample n := (continuation.box (continuation.stateAt n) index).anchor
  radiusSq n := (continuation.box (continuation.stateAt n) index).diagonalSq
  radiusSq_nonneg n := (continuation.box (continuation.stateAt n) index).diagonalSq_nonneg
  later_close {earlier later} hLe :=
    (continuation.box (continuation.stateAt earlier) index).normSq_sub_anchor_le
      ((continuation.stateAt_refines_of_le index hLe).contains
        (continuation.box (continuation.stateAt later) index).contains_anchor)
  refineIndex current target _ :=
    Search.firstQuarterBelow 1 (current + 1) target
  refineIndex_ge current target _ :=
    Nat.le_trans (Nat.le_succ current) (Search.firstQuarterBelow_ge 1 (current + 1) target)
  refineIndex_accurate current target positive := by
    let idx := Search.firstQuarterBelow 1 (current + 1) target
    have hGe : current + 1 ≤ idx := Search.firstQuarterBelow_ge 1 (current + 1) target
    cases hIdx : idx with
    | zero =>
        rw [hIdx] at hGe
        exact False.elim (Nat.not_succ_le_zero current hGe)
    | succ k =>
        have hLtQuarter : (continuation.box (continuation.stateAt (k + 1)) index).diagonalSq <
            quarterRadius 1 (k + 1) :=
          continuation.stateAt_diagonalSq_lt index k
        have hQuarterLt : quarterRadius 1 (k + 1) < target := by
          rw [← hIdx]
          exact Search.firstQuarterBelow_accurate 1 (by decide : (0 : Fraction.Rational) ≤ 1)
            (current + 1) target positive
        change (continuation.box (continuation.stateAt idx) index).diagonalSq < target
        rw [hIdx]
        exact hLtQuarter.trans hQuarterLt
  centerBound := (continuation.box continuation.initial index).normSqBound
  centerBound_nonneg := (continuation.box continuation.initial index).normSqBound_nonneg
  sample_bounded n :=
    (continuation.box continuation.initial index).normSq_le_normSqBound
      ((continuation.refinesInitial (continuation.stateAt n) index).contains
        (continuation.box (continuation.stateAt n) index).contains_anchor)

/-- Coherent productive CCL name for one persistent root owner of a continuation. -/
def RootContinuation.coherentRootAt {initialTable : CoefficientTable}
    (continuation : RootContinuation initialTable) (index : Fin initialTable.degree) :
    CoherentNamed :=
  CoherentNamed.ofApproximation (continuation.rootApproximationAt index)

end Purelib.RootIsolation.Progressive.Continuation.Basic

namespace Purelib.RootIsolation.Progressive.Closure.Basic

open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)

/-- Coherent degree-indexed root channels exposed by an effective algebraic closure. -/
def EffectiveAlgebraicClosure.coherentRoots
    {reference : CoefficientTable} {chamber : Progressive.Chamber.Basic.SimpleRootChamber reference}
    (closure : EffectiveAlgebraicClosure chamber) : Fin reference.degree → CoherentNamed :=
  fun index => closure.continuation.coherentRootAt index

end Purelib.RootIsolation.Progressive.Closure.Basic

end

section
@[expose] public section

/-!
# Progressive-coefficient polynomial roots

This file starts the effective algebraic-closure layer for coherent CCL
coefficients.  The first step is deliberately independent of root existence:
it packages finite simultaneous coefficient readings and proves the uniform
Horner estimate which turns coefficient accuracy into a constructive Rouché
certificate on a displayed rational box.

Every coefficient observation is an explicitly possible Gaussian-rational
reading of one finite process state.  No completed coefficient, completed
polynomial, root collection, or infinite stream is introduced.
-/

namespace Purelib.RootIsolation.Progressive.Chamber.Basic.SimpleRootChamber
open Purelib.Data.Gaussian

/-- Effective algebraic closure for a monic progressive polynomial on a
finitely certified simple-root chamber.  The construction performs only
finite coefficient refinements, rational winding transport, bounded safe-cut
searches, and exact rational Newton calculations. -/
def effectiveAlgebraicClosure
    {reference : Dense.Gaussian.Coefficient.Progressive.Table.CoefficientTable} (chamber :
      Progressive.Chamber.Basic.SimpleRootChamber reference) :
    Progressive.Closure.Basic.EffectiveAlgebraicClosure chamber where
  continuation := chamber.continuation
  roots := chamber.continuation.rootNames
  roots_eq := rfl
  continuation_eq := rfl
  ownership := chamber.ownershipAt
  referenceMaximality := chamber.referenceMaximality

end Purelib.RootIsolation.Progressive.Chamber.Basic.SimpleRootChamber

end
