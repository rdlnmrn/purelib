module
import Purelib.Roots.Newton.NewtonBandBounds
import Purelib.Roots.Newton.NewtonBandDifferentials
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Owner.Transport
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Curves.Hyperelliptic.Paths.UniformPreparedBoundarySegments
import Purelib.Curves.Hyperelliptic.Topology.PreparedBankRootChains
import Purelib.Roots.State.Raw

public import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedRootBank
public import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedSide
import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
import Purelib.Roots.Newton.Band.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Roots.SquareRoot.UniformPrimitiveMesh
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh
import Purelib.Roots.PreparedSheetContinuation
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore

@[expose] public section

/-! Whole paired-side root chains use the actual retained subdivision owners. -/
namespace Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedSideRoots
open Purelib.Roots.Newton.Band
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain)
open Purelib.Curves.Hyperelliptic.Topology.PreparedBankRootChains (ownerName)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedSide (PairedBoundarySide)
open Purelib.Roots.Newton.NewtonBandBounds (Profile)
open Purelib.Roots.Newton.NewtonBandDifferentials (DifferentialProfile)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples (PreparedBandRequest)

variable {genus : Nat} {curve : Purelib.Curves.Hyperelliptic.Basic.HyperellipticCurve genus} {differential other :
  Purelib.Curves.Hyperelliptic.Differentials.Basic.Differential genus}
  {ambient : Purelib.Geometry.Rational.Box} {current : Purelib.Roots.State.Raw.RawWindingState
    curve.polynomial ambient}
  {profile : Profile curve.squarefree current.box} {fixed : DifferentialProfile profile differential.exponent}
  {target : Purelib.Data.Rat.Fraction.Rational} {request : PreparedBandRequest fixed target}

open Purelib.Data.Gaussian in
/-- Heterogeneously equal owners at equal parameters have equal root names. -/
public theorem ownerName_heq {firstParameter secondParameter : Basic.Canonical}
    (equal : firstParameter = secondParameter) {first : Owner firstParameter} {second : Owner secondParameter}
    (same : HEq first second) : ownerName first = ownerName second := by
  cases equal
  cases same
  rfl

namespace PairedBoundarySide
variable {start finish : Purelib.Data.Gaussian.Basic.Canonical}
  {segment : Purelib.Polynomial.Geometry.ClearPath.ClearSegment curve.polynomial request.sample.output.box start finish}
  {within : segment.WithinAmbient} {owner : Owner (curve.polynomial.eval start)} {sheet : Fin 2}

open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Topology in
open Purelib.Roots in
/-- Root chain of the actual covered parents of a paired side.

Transports the original subdivision chain through exact parent and endpoint-owner identities, retaining the side's start
and actual finish owner names. -/
def parentRootChain (side : PairedBoundarySide request other segment within owner sheet) :
    RootChain side.covered.parents (ownerName owner) (ownerName side.finishOwner) := by
  have initial : ownerName (PreparedClearPathModels.ownerAtStart segment owner) = ownerName owner := by
    apply ownerName_heq (congrArg curve.polynomial.eval segment.pointAt_zero)
    unfold PreparedClearPathModels.ownerAtStart
    exact SquareRoot.Owner.Transport.castOwnerParameter_heq _ _
  have terminal : ownerName side.covered.subdivision.terminalOwner = ownerName side.finishOwner := by
    apply ownerName_heq (congrArg curve.polynomial.eval (show
      segment.pointAt side.covered.subdivision.endpoint.parameter = finish from by
        rw [side.covered.endpoint_eq]; exact segment.pointAt_one))
    exact UniformPreparedBoundarySegments.CoveredSegment.finishOwner_heq_terminalOwner side.covered |>.symm
  exact PreparedBankRootChains.RootChain.castNames initial terminal
    (PreparedBankRootChains.RootChain.castChildren side.covered.parents_eq.symm
      (PreparedBankRootChains.subdivisionRootChain curve differential segment within sheet
        side.covered.subdivision side.covered.centers))

open Purelib.Curves.Hyperelliptic.RootContinuation
/-- Root chain of the first differential's retained refined children.

Refines the actual covered-parent chain through the original paired bank without changing its endpoint names. -/
def firstRootChain (side : PairedBoundarySide request other segment within owner sheet) :
    RootChain (PreparedNewtonPairedRootBank.PairedBoundaryParents.firstChildren side.refined)
      (ownerName owner) (ownerName side.finishOwner) :=
  PreparedNewtonPairedRootBank.PairedBoundaryParents.firstRootChain side.refined
    (PreparedNewtonPairedSideRoots.PairedBoundarySide.parentRootChain side)

/-- Root chain of the second differential's retained refined children.

Uses the original paired-bank refinement and covered-parent chain, preserving the same actual start and finish owner
names. -/
def secondRootChain (side : PairedBoundarySide request other segment within owner sheet) :
    RootChain (PreparedNewtonPairedRootBank.PairedBoundaryParents.secondChildren side.refined)
      (ownerName owner) (ownerName side.finishOwner) :=
  PreparedNewtonPairedRootBank.PairedBoundaryParents.secondRootChain side.refined
    (PreparedNewtonPairedSideRoots.PairedBoundarySide.parentRootChain side)

end PairedBoundarySide
end Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedSideRoots
