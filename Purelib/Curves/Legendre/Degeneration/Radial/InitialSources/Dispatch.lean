module

public import Purelib.Curves.Legendre.Degeneration.Radial.InitialSources.Equivalence
import Purelib.Curves.Legendre.Degeneration.Radial.InitialSources.Sources
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Prepared.Admission
import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Visits
import Purelib.Data.Fin
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Legendre.Periods.Fibre

open Purelib.Roots.Continuation
open Purelib.Roots.SquareRoot.Continuation

/-! # Actual original factor origins at retained paid physical source occurrences

The First operation reads the original ordinary Fold. The Second operation
reads the same stored cross-segment Entry, preserving its preceding terminal
Reading/Samples on the first child. Actual Parents centers are transported
only by the original whole traced_prepared_eq. No source or factor query,
request, observation or preparation factory is replayed. Existing operational
comparison machinery constructs the required certificates on those same inputs.
-/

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

/-- The actual selected factor origin has the literal original moving child point, including the second-edge corner. -/
theorem sourceAt_point_eq : {finish : Canonical} →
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
    SourceAt.point entry path within factors paid retained kept outer child
        (sourceAt entry path within factors paid retained kept outer child) =
      ((Physical.Spine.Sources.segmentAt
        (fun {_start _finish} segment => widthRequest anchor segment)
        path within entry.owner paid kept outer).parents.covered.parents[child.val]'child.isLt).edge.point 0 := by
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
            exact fun child => First.sourceAt_point_eq retained kept.1 child
          | following empty => exact Fin.elim0 empty
      | cons _second rest =>
          cases rest with
          | nil _finish =>
              intro _within _factors _paid retained kept outer
              cases outer using Data.Fin.casesDependent with
              | first =>
                exact fun child => First.sourceAt_point_eq retained.1 kept.1 child
              | following next =>
                cases next using Data.Fin.casesDependent with
                | first =>
                  intro child
                  dsimp only [Physical.Spine.Sources.segmentAt, Fin.cases, Fin.induction] at child ⊢
                  exact Second.sourcePoint_eq retained.2 kept.2.2.1 child
                | following empty => exact Fin.elim0 empty
          | cons _third _tail =>
              intro _within _factors _paid retained _kept _outer
              exact nomatch retained

section Selected

variable {finish : Canonical}
variable (path : ClearPath (Paths.polynomial parameter) (sourceBox anchor)
  (Spatial.coordinate site parameter 2 quarter positive reference) finish)
variable (within : path.WithinAmbient) (factors : Path budgets path within)
variable (paid : CoveredTracedPath.Acquisition.Spine (fun {_start _finish} segment => widthRequest anchor segment)
  path within entry.owner)
variable (retained : Cache entry path within factors paid)
variable (kept : Physical.Spine.Sources (frame := frame) (basis := basis) (count := count) (floor := floor)
  (sheet := sheet) (targets := targets)
  (fun {_start _finish} segment => widthRequest anchor segment) path within entry.owner paid)
variable (outer : Fin (Physical.Spine.Sources.parentWords
  (fun {_start _finish} segment => widthRequest anchor segment) path within entry.owner paid kept).length)
variable (child : Fin (Physical.Spine.Sources.segmentAt
  (fun {_start _finish} segment => widthRequest anchor segment)
  path within entry.owner paid kept outer).parents.covered.parents.length)

/-- The SAME actual origin visits the original Route's half-open image using its retained physical Mesh. -/
theorem sourceAt_halfOpen : path.HalfOpen
    (SourceAt.point entry path within factors paid retained kept outer child
        (sourceAt entry path within factors paid retained kept outer child)) := by
  have original := Physical.Spine.Sources.segmentAt_halfOpen
    (fun {_start _finish} segment => widthRequest anchor segment)
    path within entry.owner paid kept outer child
  exact Eq.mpr (congrArg (fun point => path.HalfOpen point)
    (sourceAt_point_eq entry path within factors paid retained kept outer child)) original

/-- Compare the SAME old local PreparedParent sample to its literal retained ordinary-or-corner factor origin.

Both original sample owners remain inputs. This composes the original
prepared sample/query comparison with the actual cached signed factor
comparison; it observes neither source again.
-/
def sourceSampleEquivalent :
    NamedEquivalent
      ((Physical.Spine.Sources.segmentAt
        (fun {_start _finish} segment => widthRequest anchor segment)
        path within entry.owner paid kept outer).prepared.entry child).firstSample.certificate.value.name
      (SourceAt.channel entry path within factors paid retained kept outer child
        (sourceAt entry path within factors paid retained kept outer child)).name :=
  ((Physical.Spine.Sources.segmentAt
        (fun {_start _finish} segment => widthRequest anchor segment)
        path within entry.owner paid kept outer).prepared.entry child).firstQueryEquivalent.symm.trans
    (SourceAt.equivalent entry path within factors paid retained kept outer child
      (sourceAt entry path within factors paid retained kept outer child))

end Selected

end Cache

end Route.Acquisition.Comparison.Initial

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors

end
