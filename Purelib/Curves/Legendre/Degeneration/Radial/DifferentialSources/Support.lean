module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Differential.Refinement.Layer.Spatial.Acquisition.Sources
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel
import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Support

open Purelib.Roots.SquareRoot.Continuation

/-! # Intrinsic ambient support of the same actual refined-layer source parents -/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Differential.Refinement.Layer

namespace Spatial.Acquisition

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation.Subdivision (Endpoint)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Transport.Spatial
open Transport.Spatial.Parallel
open Transport.Spatial.Factors.Segment.Reading.Payment (widthRequest)

variable {radicand : CoefficientPolynomial}
variable {site : Fin 2} {parameter : Canonical} {differential : OddPowerDifferential radicand}
variable {data : Waist.Differential.Bounds.Data site parameter differential}
variable {quarter : UnitCircuitQuarter} {positive : (0 : Fraction.Rational) < 2}
variable {actual : Transport.Quarter site parameter 2 quarter positive} {accuracy : AccuracyRequest}
variable {regular : parameter ≠ criticalValue site}
variable {finish : Endpoint}
variable (finishQuery : { reading : ReadingAt actual finish // QueryCache actual finish reading })
variable {frame : Paths.Frame parameter} {basis : Differential 1} {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {sourcePath : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {sourceTargets : CellEndpoints.Targets sourcePath stage}

attribute [local irreducible] Transport.Spatial.coordinate
attribute [local irreducible] Purelib.Polynomial.Geometry.ClearPath.ClearSegment.pointAt
attribute [local irreducible] SquareRootTrackEquivalence.ownerRootName

namespace Sources

/-- The genuine finer Layer's SAME actual source endpoints lie in the original grid ambient. -/
theorem assemble_endpoints_inside : (remaining : List (Piece data actual accuracy)) →
    (first : Piece data actual accuracy) → (queried : ∀ piece ∈ remaining, piece.Queried) →
    (sourceOwner : OwnerAt site parameter quarter positive first.lowerEndpoint) →
    (agreement : Parallel.Steps.Acquisition.InitialAgreement first.lowerEndpoint first.source sourceOwner) →
    (retained : Acquisition regular finishQuery remaining first queried sourceOwner agreement) →
    (sources : Sources (frame := frame) (basis := basis) (count := count) (floor := floor) (sheet := sheet)
      (sourceTargets := sourceTargets) finishQuery remaining first queried sourceOwner agreement retained) →
    ∀ parent ∈ (assemble finishQuery remaining first queried sourceOwner agreement retained sources).geometry.parents,
      (Polynomial.Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Paths.polynomial parameter)).Contains
          (parent.edge.point 0) ∧
        (Polynomial.Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Paths.polynomial parameter)).Contains
          (parent.edge.point 1) := by
  intro remaining
  induction remaining with
  | nil =>
      intro _first _queried sourceOwner _agreement retained sources parent member
      have headMember := Eq.mp (congrArg (fun assembled =>
        parent ∈ (Spine.Sources.Assembled.geometry assembled).parents)
        (assemble_last_eq finishQuery retained sources)) member
      exact Spine.Sources.assemble_endpoints_inside _
        (fun {_start _finish} segment => widthRequest retained.paid.anchor segment)
        retained.geometry.route.path retained.geometry.route.within sourceOwner retained.paid.paid.spine sources
        retained.geometry.route_inAmbient parent headMember
  | cons next remaining ih =>
      intro _first queried sourceOwner _agreement retained sources parent member
      let head := Spine.Sources.assemble
        (fun {_start _finish} segment => widthRequest retained.1.paid.anchor segment)
        retained.1.geometry.route.path retained.1.geometry.route.within sourceOwner retained.1.paid.paid.spine
        sources.1
      let tail := assemble finishQuery remaining next (fun piece member => queried piece (List.Mem.tail next member))
        retained.1.finishOwner retained.1.nextAgreement retained.2 sources.2
      have words := (congrArg (fun assembled => (Spine.Sources.Assembled.geometry assembled).parents)
        (assemble_next_eq finishQuery retained sources)).trans (Spine.Sources.Assembled.append_parents head tail)
      have joined := Eq.mp (congrArg (fun word : List _ => parent ∈ word) words) member
      rcases Data.List.Membership.mem_append.mp joined with first | following
      · exact Spine.Sources.assemble_endpoints_inside _
          (fun {_start _finish} segment => widthRequest retained.1.paid.anchor segment)
          retained.1.geometry.route.path retained.1.geometry.route.within sourceOwner retained.1.paid.paid.spine
          sources.1 retained.1.geometry.route_inAmbient parent first
      · exact ih next (fun piece member => queried piece (List.Mem.tail next member))
          retained.1.finishOwner retained.1.nextAgreement retained.2 sources.2 parent following

end Sources

end Spatial.Acquisition

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Differential.Refinement.Layer
