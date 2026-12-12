module
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Clearance.Box.Region

import Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts
import Purelib.Curves.Hyperelliptic.Paths.ClearBoxPathWinding
import Purelib.Roots.Continuation.ClearBoxPaths
import Purelib.Curves.Hyperelliptic.Paths.OwnerLoopMonodromy
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.Continuation.RootOwnerNegation
import Purelib.Roots.Continuation.RootPathTransport
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
public import Purelib.Roots.Continuation.ClearBoxRootNegation
public import Purelib.Curves.Hyperelliptic.Integration.Observation.PreparedFaceTracePrefixes
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Roots.OwnerTracePath
import Purelib.Roots.OwnerTraceReadings
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Roots.Continuation
open Purelib.Roots.SquareRoot.Continuation

open Purelib

open Purelib.Data

open Purelib.Geometry.Rational

open Purelib.Polynomial

@[expose] public section

/-!
# Opposite roots at actual prepared face queries

The existing reachability certificates contain finite owner prefixes with
the face's winding potential. A single return path proves that the two
queries occupy opposite endpoint occurrences. Only endpoint classification
and negation caches are executed; the prefix witnesses remain erased.
-/

namespace Purelib.Roots.SquareRoot.Preparation.FaceNegation

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {box : Box} {start finish :
  Gaussian.Basic.Canonical}
  {source : RootOwnerFrames.OwnerFrame (polynomial.eval start)} {sheet : Fin 2}
  {first last : SquareRootContinuationChain.Owner (polynomial.eval finish)}

/-- Both endpoint queries keep their actual owners. Their classification in
the supplied shared frame is retained once, with an operational negative-root
comparison obtained without a caller sign or winding hypothesis. -/
def oppositeOfReached (frame : RootOwnerFrames.OwnerFrame (polynomial.eval finish))
    (clearance : Clearance.Box.Region.RegionClearance polynomial box)
    (degreePositive : 0 < polynomial.natDegree) (reference :
      Curves.Hyperelliptic.Paths.OwnerLoopMonodromy.WindingOneLoop polynomial
      start)
    (startInside : box.Contains start) (finishInside : box.Contains finish)
    (firstReached : Curves.Hyperelliptic.Integration.Observation.PreparedFaceTracePrefixes.Reached box (source.owners
      sheet) first)
    (lastReached : Curves.Hyperelliptic.Integration.Observation.PreparedFaceTracePrefixes.Reached box (source.owners
      (Curves.Hyperelliptic.Branches.BranchCutLifts.otherSheet sheet)) last) :
    ClearBoxRootNegation.SquareRootTrace.OwnerFrame.OppositeOwners frame first last := by
  let left := frame.select first
  let right := frame.select last
  refine ⟨left, right, ?_,
    RootOwnerNegation.negation frame left.index⟩
  obtain ⟨firstPath, firstWinding⟩ := firstReached
  obtain ⟨lastPath, lastWinding⟩ := lastReached
  let route := ClearBoxPaths.Route.build clearance finish start finishInside startInside
  let backward := RootPathTransport.PathTransport.build route.path route.within frame source
  have returnWinding := Curves.Hyperelliptic.Paths.ClearBoxPathWinding.Route.winding
    clearance degreePositive route finishInside
  apply ClearBoxRootNegation.SquareRootTrace.OwnerPath.selections_opposite
    firstPath reference lastPath left right backward
  · rw [firstWinding, returnWinding]
    omega0
  · rw [lastWinding, returnWinding]
    omega0

end Purelib.Roots.SquareRoot.Preparation.FaceNegation
