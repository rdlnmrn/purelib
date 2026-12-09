module

public import Purelib.Curves.Legendre.Degeneration.Radial.DifferentialSources.Entry
public import Purelib.Curves.Legendre.Degeneration.Radial.BlockSources.Occurrence
import Purelib.Data.Fin
import Purelib.Curves.Legendre.Periods.Fibre

/-! # Exact source origins below a retained genuine fine Block entry

The selected original Entry supplies its whole actual Block/source pair.
The readonly origin constructor follows the original finite Entry index,
retains its literal Piece membership and queries only the physical locator
and SourceAt getters. Original numerical/source/continuation producers are
not replayed. Every original nominal Owner and previous-corner origin stays
in the resulting SourceOccurrence.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Differential.Refinement.Layer

namespace Spatial.Acquisition.Sources.Entry

open Purelib
open Purelib.Curves.Legendre.Periods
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
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (Endpoint)
open Purelib.Riemann.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Transport.Spatial
open Transport.Spatial.Parallel
open Transport.Spatial.Factors.Segment.Reading.Payment (widthRequest)

variable {radicand : CoefficientPolynomial}
variable {site : Fin 2} {parameter : Canonical} {differential : OddPowerDifferential radicand}
variable {data : Waist.Differential.Bounds.Data site parameter differential}
variable {quarter : UnitCircuitQuarter} {positive : (0 : Fraction.Rational) < 2}
variable {actual : Transport.Quarter site parameter 2 quarter positive} {accuracy : AccuracyRequest}
variable {regular : parameter ≠ criticalValue site}
variable {frame : Paths.Frame parameter} {basis : Differential 1} {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {sourcePath : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {sourceTargets : CellEndpoints.Targets sourcePath stage}

attribute [local irreducible] coordinate
attribute [local irreducible] Purelib.Polynomial.Geometry.ClearPath.ClearSegment.pointAt
attribute [local irreducible] Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence.ownerRootName

section

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Riemann.RootContinuation.CoherentRoot.StateCache (Entry)
open Purelib.Riemann.RootContinuation

attribute [local irreducible]
  Purelib.Curves.Legendre.Paths.polynomial
  Purelib.Riemann.Integration.UniformPrimitiveNeighborhoods.Bounds.PreparedSeed.neighborhood
  Purelib.Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval DensePolynomial.normalize DensePolynomial.scale DensePolynomial.add

set_option genInjectivity false in
/-- The selected fine Piece, endpoint query, source Owner and retained Layer Block for an Origin. -/
structure OriginBlock where
  /-- The identical original Piece selected by this exact retained fine Block occurrence. -/
  piece : Piece data actual accuracy
  /-- The SAME original target endpoint of this selected fine Block. -/
  target : Endpoint
  /-- The SAME target Reading and QueryCache without performing the query. -/
  queried : { reading : ReadingAt actual target // QueryCache actual target reading }
  /-- The exact original supplied source Owner, including prior actual finish-owner handoffs. -/
  sourceOwner : OwnerAt site parameter quarter positive piece.lowerEndpoint
  /-- The SAME original source agreement attached to that literal source Owner. -/
  agreement : Steps.Acquisition.InitialAgreement piece.lowerEndpoint piece.source sourceOwner
  /-- The whole original Layer Block with its same Geometry, Route and paid acquisition. -/
  block : Block (regular := regular) piece queried sourceOwner agreement

set_option genInjectivity false in
/-- A literal fine Piece, its unchanged Block/source parents and the exact retained physical source occurrence.

This structure exposes the selected mathematical parents hidden by the Entry's
varying Piece index. The final incidence is equality of the entire original
centered parent. No root relation, numerical bound, replacement Owner, runtime
identifier or execution callback is stored.
-/
structure Origin (pieces : List (Piece data actual accuracy))
    (parent : CenteredEdge (Fibre.frameCurve frame) basis) where
  /-- The selected fine Piece, target query, source Owner and whole Layer Block. -/
  selected : OriginBlock (data := data) (actual := actual) (accuracy := accuracy) (regular := regular)
  /-- The selected Piece belongs to the original actual head/tail list, including its final span. -/
  member : selected.piece ∈ pieces
  /-- Its SAME original physical source family, including the actual previous-corner caches. -/
  sources : Spine.Sources (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := sourceTargets)
    (fun {_start _finish} segment => widthRequest selected.block.paid.anchor segment)
    selected.block.geometry.route.path selected.block.geometry.route.within selected.sourceOwner
    selected.block.paid.paid.spine
  /-- The literal bounded original source occurrence inside that SAME selected Block. -/
  index : Fin (Spine.Sources.assemble
    (fun {_start _finish} segment => widthRequest selected.block.paid.anchor segment)
    selected.block.geometry.route.path selected.block.geometry.route.within selected.sourceOwner
    selected.block.paid.paid.spine sources).geometry.parents.length
  /-- The whole original physical locator and SourceAt cache pair acquired by the readonly origin factory. -/
  occurrence : Steps.Acquisition.Block.SourceOccurrence selected.block.paid sources index
  /-- The selected source occurrence retains the SAME entire original centered parent. -/
  parent_eq : occurrence.parent = parent

end

namespace Origin

variable {pieces : List (Piece data actual accuracy)} {parent : CenteredEdge (Fibre.frameCurve frame) basis}

/-- Retain an original fine Block occurrence with its actual Piece membership and whole parent incidence.

The supplied Block, physical source family and already materialized occurrence
are stored unchanged. This constructor performs no lookup or acquisition.
-/
def ofOccurrence (piece : Piece data actual accuracy) (member : piece ∈ pieces)
    (target : Endpoint) (queried : { reading : ReadingAt actual target // QueryCache actual target reading })
    (sourceOwner : OwnerAt site parameter quarter positive piece.lowerEndpoint)
    (agreement : Steps.Acquisition.InitialAgreement piece.lowerEndpoint piece.source sourceOwner)
    (block : Block (regular := regular) piece queried sourceOwner agreement)
    (kept : Spine.Sources (frame := frame) (basis := basis) (count := count) (floor := floor)
      (sheet := sheet) (targets := sourceTargets)
      (fun {_start _finish} segment => widthRequest block.paid.anchor segment)
      block.geometry.route.path block.geometry.route.within sourceOwner block.paid.paid.spine)
    (index : Fin (Spine.Sources.assemble
      (fun {_start _finish} segment => widthRequest block.paid.anchor segment)
      block.geometry.route.path block.geometry.route.within sourceOwner
      block.paid.paid.spine kept).geometry.parents.length)
    (observed : Steps.Acquisition.Block.SourceOccurrence block.paid kept index)
    (same : observed.parent = parent) :
    Origin (regular := regular) (frame := frame) (basis := basis) (count := count) (floor := floor)
      (sheet := sheet) (sourceTargets := sourceTargets) pieces parent :=
  ⟨⟨piece, target, queried, sourceOwner, agreement, block⟩, member, kept, index, observed, same⟩

variable (retained : Origin (regular := regular) (frame := frame) (basis := basis) (count := count)
  (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) pieces parent)

/-- The identical original Piece selected by this exact retained fine Block occurrence. -/
abbrev piece : Piece data actual accuracy := retained.selected.piece

/-- The SAME original target endpoint of this selected fine Block. -/
abbrev target : Endpoint := retained.selected.target

/-- The SAME target Reading and QueryCache without performing the query. -/
abbrev queried : { reading : ReadingAt actual retained.target // QueryCache actual retained.target reading } :=
  retained.selected.queried

/-- The exact original supplied source Owner, including prior actual finish-owner handoffs. -/
abbrev sourceOwner : OwnerAt site parameter quarter positive retained.piece.lowerEndpoint :=
  retained.selected.sourceOwner

/-- The SAME original source agreement attached to that literal source Owner. -/
abbrev agreement : Steps.Acquisition.InitialAgreement retained.piece.lowerEndpoint
    retained.piece.source retained.sourceOwner :=
  retained.selected.agreement

/-- The whole original Layer Block with its same Geometry, Route and paid acquisition. -/
abbrev block : Block (regular := regular) retained.piece retained.queried retained.sourceOwner retained.agreement :=
  retained.selected.block

/-- Transport only the complete original parent index of the SAME retained source occurrence and its whole caches. -/
@[expose] def castParent {next : CenteredEdge (Fibre.frameCurve frame) basis} (same : parent = next) :
    Origin (regular := regular) (frame := frame) (basis := basis) (count := count) (floor := floor)
      (sheet := sheet) (sourceTargets := sourceTargets) pieces next := by
  cases same
  exact retained

/-- A whole-parent index transport preserves the complete original origin cache heterogeneously. -/
theorem castParent_heq {next : CenteredEdge (Fibre.frameCurve frame) basis} (same : parent = next) :
    HEq (retained.castParent same) retained := by
  cases same
  rfl

/-- Add only the original preceding Piece to membership; all selected mathematical parents remain the SAME values. -/
@[expose] def prepend (first : Piece data actual accuracy) :
    Origin (regular := regular) (frame := frame) (basis := basis) (count := count) (floor := floor)
      (sheet := sheet) (sourceTargets := sourceTargets) (first :: pieces) parent :=
  ⟨retained.selected, List.Mem.tail first retained.member, retained.sources, retained.index,
    retained.occurrence, retained.parent_eq⟩

/-- Membership extension preserves the literal whole original source occurrence unchanged. -/
theorem prepend_occurrence_heq (first : Piece data actual accuracy) :
    HEq (retained.prepend first).occurrence retained.occurrence := by rfl

end Origin

variable {finish : Endpoint}
variable (finishQuery : { reading : ReadingAt actual finish // QueryCache actual finish reading })

/-- Read the actual selected fine Entry's source origin once at its SAME original physical child.

The stored whole input-pair equality transports the original child bound.
Only existing locator/source-origin getters run; the actual Block, source
family, selected parent and previous Reading/Samples remain unchanged.
-/
def origin : (remaining : List (Piece data actual accuracy)) → (first : Piece data actual accuracy) →
    (queried : ∀ piece ∈ remaining, piece.Queried) →
    (sourceOwner : OwnerAt site parameter quarter positive first.lowerEndpoint) →
    (agreement : Steps.Acquisition.InitialAgreement first.lowerEndpoint first.source sourceOwner) →
    (retained : Acquisition regular finishQuery remaining first queried sourceOwner agreement) →
    (kept : Sources (frame := frame) (basis := basis) (count := count) (floor := floor) (sheet := sheet)
      (sourceTargets := sourceTargets) finishQuery remaining first queried sourceOwner agreement retained) →
    (outer : Fin (parentWords finishQuery remaining first queried sourceOwner agreement retained kept).length) →
    (picked : Entry finishQuery remaining first queried sourceOwner agreement retained kept outer) →
    (child : Fin ((parentWords finishQuery remaining first queried sourceOwner agreement retained kept)[outer.val]'
      outer.isLt).length) →
    Origin (regular := regular) (frame := frame) (basis := basis) (count := count) (floor := floor)
      (sheet := sheet) (sourceTargets := sourceTargets) (first :: remaining)
      (((parentWords finishQuery remaining first queried sourceOwner agreement retained kept)[outer.val]'
        outer.isLt)[child.val]'child.isLt)
  | [] => fun first _queried sourceOwner agreement retained kept outer =>
      Data.Fin.casesDependent
        (motive := fun selectedIndex :
            Fin (parentWords finishQuery [] first _queried sourceOwner agreement retained kept).length =>
          Entry finishQuery [] first _queried sourceOwner agreement retained kept selectedIndex →
          (child : Fin ((parentWords finishQuery [] first _queried
            sourceOwner agreement retained kept)[selectedIndex.val]'selectedIndex.isLt).length) →
          Origin (regular := regular) (frame := frame) (basis := basis) (count := count) (floor := floor)
            (sheet := sheet) (sourceTargets := sourceTargets) (first :: [])
            (((parentWords finishQuery [] first _queried sourceOwner agreement
              retained kept)[selectedIndex.val]'selectedIndex.isLt)[child.val]'child.isLt))
        (fun picked child => by
          let selected := picked.val.2
          have same := congrArg (fun sources => (Spine.Sources.assemble
            (fun {_start _finish} segment => widthRequest retained.paid.anchor segment)
            retained.geometry.route.path retained.geometry.route.within sourceOwner retained.paid.paid.spine
            sources).geometry.parents) (congrArg Prod.snd picked.property)
          let index : Fin (Spine.Sources.assemble
              (fun {_start _finish} segment => widthRequest retained.paid.anchor segment)
              retained.geometry.route.path retained.geometry.route.within sourceOwner retained.paid.paid.spine
              selected).geometry.parents.length :=
            ⟨child.val, Eq.mpr (congrArg (fun parents => child.val < parents.length) same) child.isLt⟩
          let observed := Steps.Acquisition.Block.sourceOccurrence retained.paid selected index
          exact Origin.ofOccurrence first (List.Mem.head []) finish finishQuery sourceOwner agreement
            retained selected index observed (getElem_congr same rfl index.isLt))
        (fun empty => Fin.elim0 empty) outer
  | next :: remaining => fun first queried sourceOwner agreement retained kept outer =>
      Data.Fin.casesDependent
        (motive := fun selectedIndex :
            Fin (parentWords finishQuery (next :: remaining) first queried
              sourceOwner agreement retained kept).length =>
          Entry finishQuery (next :: remaining) first queried sourceOwner agreement retained kept selectedIndex →
          (child : Fin ((parentWords finishQuery (next :: remaining) first queried
            sourceOwner agreement retained kept)[selectedIndex.val]'selectedIndex.isLt).length) →
          Origin (regular := regular) (frame := frame) (basis := basis) (count := count) (floor := floor)
            (sheet := sheet) (sourceTargets := sourceTargets) (first :: (next :: remaining))
            (((parentWords finishQuery (next :: remaining) first queried sourceOwner agreement
              retained kept)[selectedIndex.val]'selectedIndex.isLt)[child.val]'child.isLt))
        (fun picked child => by
          let selected := picked.val.2
          have same := congrArg (fun sources => (Spine.Sources.assemble
            (fun {_start _finish} segment => widthRequest retained.1.paid.anchor segment)
            retained.1.geometry.route.path retained.1.geometry.route.within sourceOwner retained.1.paid.paid.spine
            sources).geometry.parents) (congrArg Prod.snd picked.property)
          let index : Fin (Spine.Sources.assemble
              (fun {_start _finish} segment => widthRequest retained.1.paid.anchor segment)
              retained.1.geometry.route.path retained.1.geometry.route.within sourceOwner retained.1.paid.paid.spine
              selected).geometry.parents.length :=
            ⟨child.val, Eq.mpr (congrArg (fun parents => child.val < parents.length) same) child.isLt⟩
          let observed := Steps.Acquisition.Block.sourceOccurrence retained.1.paid selected index
          exact Origin.ofOccurrence first (List.Mem.head (next :: remaining)) next.lowerEndpoint
            (next.sourceQuery (queried next (List.Mem.head remaining))) sourceOwner agreement retained.1
            selected index observed (getElem_congr same rfl index.isLt))
        (fun following picked child =>
          (origin remaining next (fun piece member => queried piece (List.Mem.tail next member))
            retained.1.finishOwner retained.1.nextAgreement retained.2 kept.2 following picked child).prepend first)
        outer
termination_by structural remaining => remaining

end Spatial.Acquisition.Sources.Entry

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Differential.Refinement.Layer

end
