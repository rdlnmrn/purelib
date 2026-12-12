module
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Geometry.ClearPath

import Purelib.Roots.PreparedSheetContinuation
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
public import Purelib.Curves.Hyperelliptic.Preparation.Replay.QuadraticTrackReplay
public import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.ClearSheetContinuation
import Purelib.Curves.Hyperelliptic.Preparation.Replay.QuadraticSampleReplay

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Polynomial

open Purelib

public section

/-! The original checked-first-attempt law follows the stored subdivision,
including the terminal owner passed to the next displayed path segment. -/

namespace Purelib.Roots.SquareRoot.Replay.PreparedTrackReplay

open QuadraticSampleReplay (Gaussian Box)
open QuadraticTrackReplay (Ready advance)

open Purelib.Curves.Hyperelliptic
open Purelib.Curves.Hyperelliptic.Paths

/-- Transport readiness along equality of the owner's exact quadratic parameter. -/
theorem castOwner {source target : Gaussian} (equal : source = target)
    (owner : SquareRootContinuationChain.Owner source) (ready : Ready owner) :
    Ready (cast (congrArg SquareRootContinuationChain.Owner equal) owner) := by
  cases equal
  exact ready

/-- The owner at the end of the original prepared subdivision is ready.

Induct over the retained subdivision constructors and preserve the exact terminal owner in each branch. -/
theorem terminal {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Gaussian}
    {segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish} {within : segment.WithinAmbient}
    {left : PreparedSheetContinuation.Endpoint}
    {owner : SquareRootContinuationChain.Owner (polynomial.eval (segment.pointAt left.parameter))}
    (subdivision : PreparedSheetContinuation.Subdivision segment within left owner) :
    Ready owner → Ready subdivision.terminalOwner := by
  induction subdivision with
  | stop _ _ => exact id
  | next current owner request cached ordered small remaining ih =>
      intro ready
      exact ih (advance segment current owner request ready within small)

/-- The retained owner at a prepared track's start satisfies the checked first-attempt equation. -/
theorem ownerAtStart {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Gaussian}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (owner : SquareRootContinuationChain.Owner (polynomial.eval start)) (ready : Ready owner) :
    Ready (PreparedClearPathModels.ownerAtStart segment owner) := open Purelib.Roots in by
  have lift {source target : Gaussian} (equal : source = target)
      (retained : SquareRootContinuationChain.Owner source)
      (evidence : Ready retained) :
      Ready (Owner.Transport.castOwnerParameter equal retained) := by
    cases equal
    exact evidence
  unfold PreparedClearPathModels.ownerAtStart
  exact lift (congrArg polynomial.eval segment.pointAt_zero.symm) owner ready

open Purelib.Roots in
/-- The exact finish owner of the prepared track satisfies the checked first-attempt equation. -/
theorem finishOwner {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start finish : Gaussian}
    {segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish} {within : segment.WithinAmbient}
    {owner : SquareRootContinuationChain.Owner (polynomial.eval start)}
    (prepared : PreparedClearPathModels.CompleteSegment segment within owner) (ready : Ready owner) :
    Ready prepared.finishOwner := open Purelib.Roots in by
  have result := terminal prepared.subdivision
    (ownerAtStart segment owner ready)
  have lift {source target : Gaussian} (equal : source = target)
      (retained : SquareRootContinuationChain.Owner source)
      (evidence : Ready retained) :
      Ready (Owner.Transport.castOwnerParameter equal retained) := by
    cases equal
    exact evidence
  unfold PreparedClearPathModels.CompleteSegment.finishOwner
    PreparedClearPathModels.CompleteSegment.terminalOwner
  exact lift (congrArg polynomial.eval prepared.finish_eq)
    prepared.subdivision.terminalOwner result

end Purelib.Roots.SquareRoot.Replay.PreparedTrackReplay
