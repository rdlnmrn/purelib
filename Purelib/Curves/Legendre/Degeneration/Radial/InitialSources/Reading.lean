module

public import Purelib.Curves.Legendre.Degeneration.Radial.InitialSources.Dispatch
import Purelib.Curves.Legendre.Degeneration.Radial.SegmentReading.ComparisonRepeat
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Fin

open Purelib.Roots.Continuation
open Purelib.Roots.SquareRoot.Continuation

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Signed comparison of an actual retained Route source and an independently retained physical Reading

The actual zero/one/two-edge Cache and its same ordinary/corner SourceAt
are consumed without rebuilding a Reading, observation or root. Original
repeat-window geometry derives the signed full-cubic comparison. The second
edge's preceding terminal Reading remains the actual source when selected.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors

open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Segment

namespace Route.Acquisition.Comparison.Initial.Cache.SourceAt

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Rational
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels (CoveredTracedPath)
open Purelib.Curves.Hyperelliptic.RootContinuation
open Segment.Reading.Payment

variable
  {site : Fin 2} {parameter : Canonical} {firstQuarter lastQuarter : UnitCircuitQuarter}
  {firstPositive lastPositive : (0 : Fraction.Rational) < 2}
  {firstActual : Transport.Quarter site parameter 2 firstQuarter firstPositive}
  {lastActual : Transport.Quarter site parameter 2 lastQuarter lastPositive}
  {firstReference firstTargetTime lastReference lastTargetTime : Fraction.Rational}
  {firstReferenceInside : FixedRootBoxPath.Inside firstReference}
  {firstTargetInside : FixedRootBoxPath.Inside firstTargetTime}
  {lastReferenceInside : FixedRootBoxPath.Inside lastReference}
  {lastTargetInside : FixedRootBoxPath.Inside lastTargetTime}
  {firstSource : Transport.Reading firstActual firstReference firstReferenceInside}
  {firstTarget : Transport.Reading firstActual firstTargetTime firstTargetInside}
  {lastSource : Transport.Reading lastActual lastReference lastReferenceInside}
  {lastTarget : Transport.Reading lastActual lastTargetTime lastTargetInside}
  {firstAnchor : Parameter.Anchor firstSource.lift} {lastAnchor : Parameter.Anchor lastSource.lift}
  {firstBudgets : Budgets firstAnchor} {lastBudgets : Budgets lastAnchor}
  {firstPayment : (firstTargetTime - firstReference) ^ 2 ≤ quarterRadius 1 7}
  {lastPayment : (lastTargetTime - lastReference) ^ 2 ≤ quarterRadius 1 7}
  (firstGeometry : Spatial.Parallel.Geometry firstSource firstTarget firstAnchor.regular firstPayment)
  (lastGeometry : Spatial.Parallel.Geometry lastSource lastTarget lastAnchor.regular lastPayment)
  (firstEntry : Initial firstSource)
  {firstFinish : Canonical}
  (firstPath : ClearPath (Paths.polynomial parameter) (sourceBox firstAnchor)
    (Spatial.coordinate site parameter 2 firstQuarter firstPositive firstReference)
    firstFinish)
  (firstWithin : firstPath.WithinAmbient) (firstFactors : Path firstBudgets firstPath firstWithin)
  (firstPaid : CoveredTracedPath.Acquisition.Spine
    (fun {_start _finish} segment => widthRequest firstAnchor segment) firstPath firstWithin firstEntry.owner)
  (firstRetained : Cache firstEntry firstPath firstWithin firstFactors firstPaid)
  {frame : Paths.Frame parameter} {basis : Differential 1} {sheet : Fin 2} {count floor : Nat}
  {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
  {targets : CellEndpoints.Targets original stage}
  (firstKept : Physical.Spine.Sources (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets)
    (fun {_start _finish} segment => widthRequest firstAnchor segment) firstPath firstWithin firstEntry.owner firstPaid)
  (firstOuter : Fin (Physical.Spine.Sources.parentWords
    (fun {_start _finish} segment => widthRequest firstAnchor segment)
    firstPath firstWithin firstEntry.owner firstPaid firstKept).length)
  (firstChild : Fin (Physical.Spine.Sources.segmentAt
    (fun {_start _finish} segment => widthRequest firstAnchor segment)
    firstPath firstWithin firstEntry.owner firstPaid firstKept firstOuter).parents.covered.parents.length)
  (firstOrigin : SourceAt firstEntry firstPath firstWithin firstFactors firstPaid firstRetained firstKept
    firstOuter firstChild)
  (firstFactory : firstOrigin = Cache.sourceAt firstEntry firstPath firstWithin firstFactors firstPaid
    firstRetained firstKept firstOuter firstChild)
  (firstVisits : ∀ point, firstPath.HalfOpen point → firstGeometry.route.path.HalfOpen point)
  {lastStart lastFinish : Canonical}
  {lastSegment : ClearSegment (Paths.polynomial parameter) (sourceBox lastAnchor) lastStart lastFinish}
  {lastWithin : lastSegment.WithinAmbient} {lastCompleted : Segment lastBudgets lastSegment lastWithin}
  {lastTime : Fraction.Rational} {lastInside : FixedRootBoxPath.Inside lastTime}
  (last : Segment.Reading lastCompleted lastTime lastInside)
  (firstWidth : (firstReference - firstTargetTime) ^ 2 ≤ quarterRadius 1 10)
  (lastWidth : (lastReference - lastTargetTime) ^ 2 ≤ quarterRadius 1 10)
  (lastVisit : lastGeometry.route.path.HalfOpen (lastSegment.pointAt lastTime))
  (point_eq : point firstEntry firstPath firstWithin firstFactors firstPaid firstRetained firstKept
    firstOuter firstChild firstOrigin = lastSegment.pointAt lastTime)

attribute [local irreducible] Transport.Spatial.coordinate
attribute [local irreducible] Purelib.Polynomial.Geometry.ClearPath.ClearSegment.pointAt
attribute [local irreducible] SquareRootTrackEquivalence.ownerRootName

/-- Actual fine repeated visits compare this SAME retained ordinary-or-corner source with the original physical Reading.

The actual source getter's whole factory equality and retained Route-visit transport
supply the first geometric occurrence. Every branch consumes its literal
preceding/current Reading and original factor windows. Both full-cubic
owners survive; no desired signed relation or lookup-key argument is an input.
-/
def agree_with_reading :
    NamedEquivalent
      (channel firstEntry firstPath firstWithin firstFactors firstPaid firstRetained firstKept
        firstOuter firstChild firstOrigin).name last.values.value.name := by
  have firstVisit : firstGeometry.route.path.HalfOpen
      (point firstEntry firstPath firstWithin firstFactors firstPaid firstRetained
        firstKept firstOuter firstChild firstOrigin) := by
    apply firstVisits
    rewrite [firstFactory]
    exact Cache.sourceAt_halfOpen firstEntry firstPath firstWithin firstFactors firstPaid firstRetained
      firstKept firstOuter firstChild
  revert firstChild firstOrigin firstFactory point_eq firstVisit
  cases firstPath with
  | nil point => exact Fin.elim0 firstOuter
  | cons firstHead firstTail =>
      cases firstTail with
      | nil firstFinish =>
          cases firstOuter using Data.Fin.casesDependent with
          | first =>
            intro firstChild firstOrigin firstFactory point_eq firstVisit
            dsimp only [Physical.Spine.Sources.segmentAt, Fin.cases, Fin.induction] at firstChild
            cases firstOrigin with
            | inl _previous =>
                exact Reading.Comparison.agree_at_repeat firstGeometry lastGeometry
                  firstRetained.first last firstWidth lastWidth firstVisit lastVisit point_eq
            | inr current =>
                exact Reading.Comparison.agree_at_repeat firstGeometry lastGeometry
                  current.1 last firstWidth lastWidth firstVisit lastVisit point_eq
          | following empty => exact Fin.elim0 empty
      | cons firstSecond firstRest =>
          cases firstRest with
          | nil firstFinish =>
              cases firstOuter using Data.Fin.casesDependent with
              | first =>
                intro firstChild firstOrigin firstFactory point_eq firstVisit
                dsimp only [Physical.Spine.Sources.segmentAt, Fin.cases, Fin.induction] at firstChild
                cases firstOrigin with
                | inl _previous =>
                    exact Reading.Comparison.agree_at_repeat firstGeometry lastGeometry
                      firstRetained.1.first last firstWidth lastWidth firstVisit lastVisit point_eq
                | inr current =>
                    exact Reading.Comparison.agree_at_repeat firstGeometry lastGeometry
                      current.1 last firstWidth lastWidth firstVisit lastVisit point_eq
              | following next =>
                cases next using Data.Fin.casesDependent with
                | first =>
                  intro firstChild firstOrigin firstFactory point_eq firstVisit
                  dsimp only [Physical.Spine.Sources.segmentAt, Fin.cases, Fin.induction] at firstChild
                  cases firstOrigin with
                  | inl _previous =>
                      exact Reading.Comparison.agree_at_repeat firstGeometry lastGeometry
                        (Second.terminal firstEntry firstRetained.2).1 last firstWidth lastWidth firstVisit lastVisit
                        point_eq
                  | inr current =>
                      exact Reading.Comparison.agree_at_repeat firstGeometry lastGeometry
                        current.1 last firstWidth lastWidth firstVisit lastVisit point_eq
                | following empty => exact Fin.elim0 empty
          | cons _third _tail => exact nomatch firstRetained

variable
  (lastEntry : Initial lastSource)
  (lastPath : ClearPath (Paths.polynomial parameter) (sourceBox lastAnchor)
    (Spatial.coordinate site parameter 2 lastQuarter lastPositive lastReference)
    (Spatial.coordinate site parameter 2 lastQuarter lastPositive lastTargetTime))
  (lastWithinPath : lastPath.WithinAmbient) (lastFactors : Path lastBudgets lastPath lastWithinPath)
  (lastPaid : CoveredTracedPath.Acquisition.Spine
    (fun {_start _finish} segment => widthRequest lastAnchor segment) lastPath lastWithinPath lastEntry.owner)
  (lastRetained : Cache lastEntry lastPath lastWithinPath lastFactors lastPaid)
  (lastKept : Physical.Spine.Sources (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets)
    (fun {_start _finish} segment => widthRequest lastAnchor segment)
    lastPath lastWithinPath lastEntry.owner lastPaid)
  (lastOuter : Fin (Physical.Spine.Sources.parentWords
    (fun {_start _finish} segment => widthRequest lastAnchor segment)
    lastPath lastWithinPath lastEntry.owner lastPaid lastKept).length)
  (lastChild : Fin (Physical.Spine.Sources.segmentAt
    (fun {_start _finish} segment => widthRequest lastAnchor segment)
    lastPath lastWithinPath lastEntry.owner lastPaid lastKept lastOuter).parents.covered.parents.length)
  (lastOrigin : SourceAt lastEntry lastPath lastWithinPath lastFactors lastPaid lastRetained lastKept
    lastOuter lastChild)
  (lastFactory : lastOrigin = Cache.sourceAt lastEntry lastPath lastWithinPath lastFactors lastPaid
    lastRetained lastKept lastOuter lastChild)
  (lastPath_eq : lastPath = lastGeometry.route.path)
  (samePoint : point firstEntry firstPath firstWithin firstFactors firstPaid firstRetained firstKept
    firstOuter firstChild firstOrigin = point lastEntry lastPath lastWithinPath lastFactors lastPaid lastRetained
      lastKept lastOuter lastChild lastOrigin)

/-- Repeated Route occurrences derive signed full-cubic agreement from both unchanged retained source-origin caches.

Both original physical positions and actual source getter equations remain
inputs. Finite branch elimination preserves each preceding/current Reading
and its old Samples. Existing factor-window comparison derives the sign;
no desired root relation, bank Distinct or global closure is assumed.
-/
def agree_at_repeat :
    NamedEquivalent
      (channel firstEntry firstPath firstWithin firstFactors firstPaid firstRetained firstKept
        firstOuter firstChild firstOrigin).name
      (channel lastEntry lastPath lastWithinPath lastFactors lastPaid lastRetained lastKept
        lastOuter lastChild lastOrigin).name := by
  have lastVisits (point : Canonical) (visited : lastPath.HalfOpen point) :
      lastGeometry.route.path.HalfOpen point :=
    Eq.mp (congrArg (fun path => path.HalfOpen point) lastPath_eq) visited
  clear point_eq lastVisit last
  have firstVisit : firstGeometry.route.path.HalfOpen
      (point firstEntry firstPath firstWithin firstFactors firstPaid firstRetained
        firstKept firstOuter firstChild firstOrigin) := by
    apply firstVisits
    rewrite [firstFactory]
    exact Cache.sourceAt_halfOpen firstEntry firstPath firstWithin firstFactors firstPaid firstRetained
      firstKept firstOuter firstChild
  revert firstChild firstOrigin firstFactory samePoint firstVisit
  cases firstPath with
  | nil point => exact Fin.elim0 firstOuter
  | cons firstHead firstTail =>
      cases firstTail with
      | nil firstFinish =>
          cases firstOuter using Data.Fin.casesDependent with
          | first =>
            intro firstChild firstOrigin firstFactory samePoint firstVisit
            dsimp only [Physical.Spine.Sources.segmentAt, Fin.cases, Fin.induction] at firstChild
            cases firstOrigin with
            | inl _previous =>
                exact (agree_with_reading lastGeometry firstGeometry lastEntry lastPath lastWithinPath
                  lastFactors lastPaid lastRetained lastKept lastOuter lastChild lastOrigin lastFactory
                  lastVisits firstRetained.first lastWidth firstWidth firstVisit samePoint.symm).symm
            | inr current =>
                exact (agree_with_reading lastGeometry firstGeometry lastEntry lastPath lastWithinPath
                  lastFactors lastPaid lastRetained lastKept lastOuter lastChild lastOrigin lastFactory
                  lastVisits current.1 lastWidth firstWidth firstVisit samePoint.symm).symm
          | following empty => exact Fin.elim0 empty
      | cons firstSecond firstRest =>
          cases firstRest with
          | nil firstFinish =>
              cases firstOuter using Data.Fin.casesDependent with
              | first =>
                intro firstChild firstOrigin firstFactory samePoint firstVisit
                dsimp only [Physical.Spine.Sources.segmentAt, Fin.cases, Fin.induction] at firstChild
                cases firstOrigin with
                | inl _previous =>
                    exact (agree_with_reading lastGeometry firstGeometry lastEntry lastPath lastWithinPath
                      lastFactors lastPaid lastRetained lastKept lastOuter lastChild lastOrigin lastFactory
                      lastVisits firstRetained.1.first lastWidth firstWidth firstVisit samePoint.symm).symm
                | inr current =>
                    exact (agree_with_reading lastGeometry firstGeometry lastEntry lastPath lastWithinPath
                      lastFactors lastPaid lastRetained lastKept lastOuter lastChild lastOrigin lastFactory
                      lastVisits current.1 lastWidth firstWidth firstVisit samePoint.symm).symm
              | following next =>
                cases next using Data.Fin.casesDependent with
                | first =>
                  intro firstChild firstOrigin firstFactory samePoint firstVisit
                  dsimp only [Physical.Spine.Sources.segmentAt, Fin.cases, Fin.induction] at firstChild
                  cases firstOrigin with
                  | inl _previous =>
                      exact (agree_with_reading lastGeometry firstGeometry lastEntry lastPath lastWithinPath
                        lastFactors lastPaid lastRetained lastKept lastOuter lastChild lastOrigin lastFactory
                        lastVisits (Second.terminal firstEntry firstRetained.2).1 lastWidth firstWidth firstVisit
                        samePoint.symm).symm
                  | inr current =>
                      exact (agree_with_reading lastGeometry firstGeometry lastEntry lastPath lastWithinPath
                        lastFactors lastPaid lastRetained lastKept lastOuter lastChild lastOrigin lastFactory
                        lastVisits current.1 lastWidth firstWidth firstVisit samePoint.symm).symm
                | following empty => exact Fin.elim0 empty
          | cons _third _tail => exact nomatch firstRetained

end Route.Acquisition.Comparison.Initial.Cache.SourceAt

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors

end
