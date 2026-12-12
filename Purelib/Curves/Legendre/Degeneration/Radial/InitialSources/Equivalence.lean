module

public import Purelib.Curves.Legendre.Degeneration.Radial.InitialSources.Selection
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Data.Fin
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Legendre.Periods.Fibre

open Purelib.Roots.Continuation
open Purelib.Roots.SquareRoot.Continuation

/-! # Signed comparison for a retained factor origin -/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors

open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Segment.Reading.Payment.Fold

namespace Route.Acquisition.Comparison.Initial

open Purelib
open Purelib.Curves.Legendre.Periods
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace
open Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels (CoveredTracedPath)
open Purelib.Curves.Hyperelliptic.RootContinuation
open Segment.Reading.Payment

variable {site : Fin 2} {parameter : Canonical} {quarter : UnitCircuitQuarter}
variable {positive : (0 : Fraction.Rational) < 2}
variable {actual : Transport.Quarter site parameter 2 quarter positive}
variable {reference : Fraction.Rational} {referenceInside : FixedRootBoxPath.Inside reference}
variable {source : Transport.Reading actual reference referenceInside} {anchor : Parameter.Anchor source.lift}
variable {budgets : Budgets anchor}
variable {frame : Paths.Frame parameter} {basis : Differential 1} {sheet : Fin 2} {count floor : Nat}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}

attribute [local irreducible] Purelib.Polynomial.Geometry.ClearPath.ClearSegment.pointAt
attribute [local irreducible] SquareRootTrackEquivalence.ownerRootName

namespace Cache

variable (entry : Initial source)

namespace SourceAt

/-- Read the original signed comparison from the literal child query to that SAME origin channel.

The only transport is the original whole acquired/traced subdivision law
retained by Parents. It changes neither Reading nor Samples. -/
def equivalent : {finish : Canonical} →
    (path : ClearPath (Paths.polynomial parameter) (sourceBox anchor)
      (Spatial.coordinate site parameter 2 quarter positive reference) finish) →
    (within : path.WithinAmbient) → (factors : Path budgets path within) →
    (paid : CoveredTracedPath.Acquisition.Spine (fun {_start _finish} segment => widthRequest anchor segment)
      path within entry.owner) → (retained : Cache entry path within factors paid) →
    (kept : Physical.Spine.Sources (frame := frame) (basis := basis) (count := count) (floor := floor)
      (sheet := sheet) (targets := targets)
      (fun {_start _finish} segment => widthRequest anchor segment) path within entry.owner paid) →
    (outer : Fin (Physical.Spine.Sources.parentWords
      (fun {_start _finish} segment => widthRequest anchor segment) path within entry.owner paid kept).length) →
    (child : Fin (Physical.Spine.Sources.segmentAt
      (fun {_start _finish} segment => widthRequest anchor segment)
      path within entry.owner paid kept outer).parents.covered.parents.length) →
    (origin : SourceAt entry path within factors paid retained kept outer child) →
      NamedEquivalent ((((Physical.Spine.Sources.segmentAt
        (fun {_start _finish} segment => widthRequest anchor segment)
        path within entry.owner paid kept outer).parents.covered.parents[child.val]'child.isLt).edge.rootName 0
        ((Physical.Spine.Sources.segmentAt
        (fun {_start _finish} segment => widthRequest anchor segment)
        path within entry.owner paid kept outer).parents.covered.parents[child.val]'child.isLt).edge.baseInside))
        (channel entry path within factors paid retained kept outer child origin).name := by
  intro finish path
  cases path with
  | nil _point =>
      intro _within _factors _paid _retained _kept outer
      exact Fin.elim0 outer
  | cons _head tail =>
      cases tail with
      | nil _finish =>
          intro _within _factors _paid retained kept outer
          cases outer using Data.Fin.casesDependent with
          | first =>
            intro child origin
            have same := congrArg (fun parent : CenteredEdge (Fibre.frameCurve frame) basis =>
              parent.edge.rootName 0 parent.edge.baseInside) (kept.1.acquiredParent_eq child)
            exact NamedEquivalent.transport same.symm rfl
              (Entry.Cache.SourceAt.equivalent retained.first origin)
          | following empty => exact Fin.elim0 empty
      | cons _second rest =>
          cases rest with
          | nil _finish =>
              intro _within _factors _paid retained kept outer
              cases outer using Data.Fin.casesDependent with
              | first =>
                intro child origin
                have same := congrArg (fun parent : CenteredEdge (Fibre.frameCurve frame) basis =>
                  parent.edge.rootName 0 parent.edge.baseInside) (kept.1.acquiredParent_eq child)
                exact NamedEquivalent.transport same.symm rfl
                  (Entry.Cache.SourceAt.equivalent retained.1.first origin)
              | following next =>
                cases next using Data.Fin.casesDependent with
                | first =>
                  intro child origin
                  dsimp only [Physical.Spine.Sources.segmentAt, Fin.cases, Fin.induction] at child ⊢
                  have same := congrArg (fun parent : CenteredEdge (Fibre.frameCurve frame) basis =>
                    parent.edge.rootName 0 parent.edge.baseInside) (kept.2.2.1.acquiredParent_eq child)
                  exact NamedEquivalent.transport same.symm rfl
                    (Entry.Cache.SourceAt.equivalent (Second.terminal entry retained.2).1 origin)
                | following empty => exact Fin.elim0 empty
          | cons _third _tail =>
              intro _within _factors _paid retained _kept _outer
              exact nomatch retained

end SourceAt

end Cache

end Route.Acquisition.Comparison.Initial

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors

end
