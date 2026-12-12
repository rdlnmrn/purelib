module
public import Purelib.Polynomial.Geometry.ClearPath.Winding
import Purelib.Data.Int.Arithmetic
import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
import Purelib.Roots.SquareRoot.Continuation.SquareRootReconditioning
import Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Roots.OwnerTraceReadings
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Roots.OwnerTracePath
import Purelib.Roots.State.WindingOne.Basic
import Purelib.Polynomial.Winding.Polygon.Stationary

import Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts
public import Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Roots.Track.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Roots.Exact.Ownership.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
import Purelib.Roots.Residual.Global.Assignment
import Purelib.Polynomial.Dense.Basic
import Purelib.Roots.FTA.Squarefree.Prepare
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Roots.Exact.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Roots

open Purelib.Roots.SquareRoot.Continuation

/-!
# Operational closure of even-winding prepared root paths

The two executable canonical owners exhaust the square roots of a nonzero
parameter.  An even-winding path cannot change its canonical owner: appending
a winding-one branch boundary would otherwise produce an odd-winding return.
The positive return witness is built from the existing finite owner bridges,
not from an equality of sheet labels or a completed square root.
-/

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedPathClosure

open Purelib.Data

public section

namespace SquareRootTrace

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open _root_.Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients renaming CoefficientPolynomial -> Dense
open Purelib.Roots.OwnerTraceReadings (Owner ownerName)
open Purelib.Roots.OwnerTracePath (OwnerPath)
open Purelib.Geometry.Rational (Box)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

open Purelib.Approximation.Gaussian in
open Purelib.Data.Gaussian in
/-- Compare the original endpoint root names when their retained canonical assignments agree.

The exact reconditioning bridges identify both original names with the same canonical owner, yielding their retained
name equivalence. -/
@[expose] def rootEquivalent_of_assignment_eq {parameter : Basic.Canonical} (nonzero : parameter ≠ 0)
    (first last : Owner parameter)
    (equal : (SquareRootReconditioning.assignment nonzero last).owner.owner =
      (SquareRootReconditioning.assignment nonzero first).owner.owner) :
    NamedEquivalent (ownerName last) (ownerName first) := by
  have freshEqual : SquareRootReconditioning.freshOwner nonzero last =
      SquareRootReconditioning.freshOwner nonzero first := by
    rw [SquareRootReconditioning.freshOwner_eq_canonicalOwner,
      SquareRootReconditioning.freshOwner_eq_canonicalOwner]
    exact congrArg (SquareRootReconditioning.canonicalOwner nonzero) equal
  let firstEquivalent := SquareRootTrackEquivalence.rootEquivalent_of_bridge nonzero first
    (SquareRootReconditioning.bridge nonzero first)
  let lastEquivalent := SquareRootTrackEquivalence.rootEquivalent_of_bridge nonzero last
    (SquareRootReconditioning.bridge nonzero last)
  rw [freshEqual] at lastEquivalent
  exact NamedEquivalent.trans lastEquivalent firstEquivalent.symm

namespace OwnerPath

open Purelib.Data.Gaussian in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- Closing an original owner path at its exact base point adds zero to its raw chain winding.

The final stationary segment contributes zero because the retained base owner
certifies nonvanishing there; the original moving chain remains unchanged. -/
theorem closedRaw_eq_chainRaw {polynomial : Basic.GaussianPolynomial} {base : Basic.Canonical}
    {first last : Owner (polynomial.eval base)} (path : OwnerPath polynomial base first base last) :
    Winding.Polygon.Basic.closedRaw polynomial base path.vertices =
      Winding.Polygon.Basic.chainRaw polynomial base path.vertices := by
  rw [Winding.Polygon.Basic.closedRaw, Winding.Polygon.Basic.chainRaw_append,
    path.vertices_terminal, Winding.Polygon.Basic.chainRaw,
    Winding.Polygon.Stationary.segment_self_doubledWinding polynomial base first.parameterNonzero,
    Winding.Polygon.Basic.chainRaw, Int.Arithmetic.zero_add, Int.add_zero]

open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Roots in
/-- Even original owner-loop winding rules out distinct canonical endpoint assignments when a winding-one reference is
retained.

Appending the original reference boundary would otherwise give an odd loop returning to an equivalent root,
contradicting the finite root-trace winding certificate. -/
private theorem not_different_of_even {polynomial : Basic.GaussianPolynomial} {ambient : Box}
    (reference : State.WindingOne.Basic.WindingOneState polynomial ambient)
    {first last : Owner (polynomial.eval reference.box.anchor)}
    (path : OwnerPath polynomial reference.box.anchor first reference.box.anchor last)
    (turns : Int)
    (even : Winding.Polygon.Basic.chainRaw polynomial reference.box.anchor path.vertices = 8 * turns) :
    (SquareRootReconditioning.assignment first.parameterNonzero last).owner.owner ≠
      (SquareRootReconditioning.assignment first.parameterNonzero first).owner.owner → False := by
  intro different
  let boundary := PreparedPathWinding.TracedPath.ownerBoundary reference last
  let firstIndex : Fin 2 := (SquareRootReconditioning.assignment first.parameterNonzero first).owner.owner
  let lastIndex : Fin 2 := (SquareRootReconditioning.assignment first.parameterNonzero last).owner.owner
  have swapped : (SquareRootReconditioning.assignment first.parameterNonzero
      boundary.finishOwner).owner.owner = BranchCutLifts.otherSheet lastIndex :=
    PreparedPathWinding.TracedPath.ownerBoundary_assignment_swaps reference last
  have opposite : BranchCutLifts.otherSheet lastIndex = firstIndex := by
    have valueDifferent : lastIndex.val ≠ firstIndex.val := fun equal => different (Fin.ext equal)
    have firstBound : firstIndex.val < 2 := firstIndex.isLt
    have lastBound : lastIndex.val < 2 := lastIndex.isLt
    apply Fin.ext
    change 1 - lastIndex.val = firstIndex.val
    omega
  let returned := rootEquivalent_of_assignment_eq first.parameterNonzero first boundary.finishOwner
    (swapped.trans opposite)
  let joined := path.append boundary.trace.get
  have odd : Winding.Polygon.Basic.closedRaw polynomial reference.box.anchor joined.vertices =
      4 * (2 * turns + 1) := by
    rw [closedRaw_eq_chainRaw joined,
      OwnerPath.append_vertices,
      Winding.Polygon.Basic.chainRaw_append,
      path.vertices_terminal, even, PreparedPathWinding.PreparedClearPathModels.TracedPath.winding_original boundary,
        PreparedPathWinding.BranchCutLifts.ownerBoundaryPath_rawWinding]
    omega
  exact joined.not_odd_of_return returned turns odd

open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Roots in
/-- An original owner loop of even winding has equal canonical endpoint assignments relative to the retained winding-one
reference. -/
theorem assignment_eq_of_even {polynomial : Basic.GaussianPolynomial} {ambient : Box}
    (reference : State.WindingOne.Basic.WindingOneState polynomial ambient)
    {first last : Owner (polynomial.eval reference.box.anchor)}
    (path : OwnerPath polynomial reference.box.anchor first reference.box.anchor last)
    (turns : Int)
    (even : Winding.Polygon.Basic.chainRaw polynomial reference.box.anchor path.vertices = 8 * turns) :
    (SquareRootReconditioning.assignment first.parameterNonzero last).owner.owner =
      (SquareRootReconditioning.assignment first.parameterNonzero first).owner.owner := by
  by_cases equal : (SquareRootReconditioning.assignment first.parameterNonzero last).owner.owner =
      (SquareRootReconditioning.assignment first.parameterNonzero first).owner.owner
  · exact equal
  · exact (not_different_of_even reference path turns even equal).elim

open Purelib.Approximation.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Roots in
/-- Construct equivalence of the original endpoint root names from even winding and a retained winding-one reference. -/
@[expose] def rootEquivalent_of_even {polynomial : Basic.GaussianPolynomial} {ambient : Box}
    (reference : State.WindingOne.Basic.WindingOneState polynomial ambient)
    {first last : Owner (polynomial.eval reference.box.anchor)}
    (path : OwnerPath polynomial reference.box.anchor first reference.box.anchor last)
    (turns : Int)
    (even : Winding.Polygon.Basic.chainRaw polynomial reference.box.anchor path.vertices = 8 * turns) :
    NamedEquivalent (ownerName last) (ownerName first) :=
  rootEquivalent_of_assignment_eq first.parameterNonzero first last
    (assignment_eq_of_even reference path turns even)

end OwnerPath

end SquareRootTrace

namespace TracedPath

open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels (GaussianPolynomial Box Owner)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace (TracedPath)

open Purelib.Approximation.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Roots in
/-- An original traced cleared loop of even winding returns an equivalent root name relative to the retained winding-one
reference.

The exact traced-path winding equation transfers the original path's winding to its retained owner trace before forming
the endpoint comparison. -/
@[expose] def rootEquivalent_of_original_even {polynomial : Basic.GaussianPolynomial} {ambient referenceAmbient :
  Geometry.Rational.Box}
    (reference : State.WindingOne.Basic.WindingOneState polynomial referenceAmbient)
    {path : Geometry.ClearPath polynomial ambient reference.box.anchor reference.box.anchor}
    {owner : Owner (polynomial.eval reference.box.anchor)} (traced : TracedPath path owner)
    (turns : Int) (even : PreparedPathWinding.ClearPath.rawWinding path = 8 * turns) :
    Equivalence.NamedEquivalent
      (OwnerTraceReadings.ownerName traced.finishOwner)
      (OwnerTraceReadings.ownerName owner) :=
  SquareRootTrace.OwnerPath.rootEquivalent_of_even
    reference traced.trace.get turns ((PreparedPathWinding.PreparedClearPathModels.TracedPath.winding_original
      traced).trans even)

end TracedPath

end

end Purelib.Curves.Hyperelliptic.Paths.PreparedPathClosure
