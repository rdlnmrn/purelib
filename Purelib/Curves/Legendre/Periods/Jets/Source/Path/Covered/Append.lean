module

public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Covered.Stage
public import Purelib.Curves.Hyperelliptic.Integration.PreparedCoveredParentLists

/-! # Ordered append of the original covered source preparations

Both inputs retain the same original Targets and their actual patch/endpoint
caches. The operation joins their stored source products with no new request,
model, vertex, observation, patch or allocation. Every six-channel cell list
has the original ordered append equation on the actual centered chain.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh (CoveredParents)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1} {count floor : Nat}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}

/-- Cover-index transport retains the complete original ordered vertex bank. -/
private theorem requestBank_castCover {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)}
    {covered replacement : CoveredParents count parents}
    (prepared : PreparedParents covered floor targets) (equal : covered = replacement) :
    requestBank replacement (prepared.castCover equal) = requestBank covered prepared := by
  cases equal
  rfl

/-- The one actual bank on the joined source family keeps every original signed occurrence in append order.

Repeated keys remain separate entries. This is a literal equation for the
original requestBank factory; it supplies no key injectivity or operational
agreement between distinct visits.
-/
theorem append_bank : {first last : List (CenteredEdge (Fibre.frameCurve frame) basis)} →
    (firstCover : CoveredParents count first) → (lastCover : CoveredParents count last) →
    (firstPrepared : PreparedParents firstCover floor targets) →
    (lastPrepared : PreparedParents lastCover floor targets) →
    requestBank (CoveredParents.append firstCover lastCover)
      (append firstCover lastCover firstPrepared lastPrepared) =
      requestBank firstCover firstPrepared ++ requestBank lastCover lastPrepared
  | [], _, .nil, lastCover, _, lastPrepared =>
      requestBank_castCover lastPrepared (PreparedCoveredParentLists.CoveredParents.append_nil lastCover).symm
  | _ :: _, _, .cons patch inside remaining, lastCover, firstPrepared, lastPrepared => by
      rcases firstPrepared with ⟨head, tail⟩
      have bank := requestBank_castCover
        (covered := CoveredParents.cons patch inside
          (PreparedCoveredParentLists.CoveredParents.append remaining lastCover))
        (⟨head, append remaining lastCover tail lastPrepared⟩ :
          PreparedParents (CoveredParents.cons patch inside
            (PreparedCoveredParentLists.CoveredParents.append remaining lastCover)) floor targets)
        (PreparedCoveredParentLists.CoveredParents.append_cons patch inside remaining lastCover).symm
      exact bank.trans (congrArg (List.cons
        (Vertex.Entry.request head.firstVertex.val targets.endpoint targets.endpoint_positive))
        (append_bank remaining lastCover tail lastPrepared))

/-- Every selected actual source-cell list preserves the exact original left/right append order.

The stored-cell reader and its append law identify the six selectors on
both retained centered chains. No source model or cache is replaced, and
the conclusion is literal list equality.
-/
theorem append_cells : {first last : List (CenteredEdge (Fibre.frameCurve frame) basis)} →
    (firstCover : CoveredParents count first) → (lastCover : CoveredParents count last) →
    (firstPrepared : PreparedParents firstCover floor targets) →
    (lastPrepared : PreparedParents lastCover floor targets) → {start middle finish : LiftedPoint 2} →
    (firstChain : CenteredPathChain first (start := start) (finish := middle)) →
    (lastChain : CenteredPathChain last (start := middle) (finish := finish)) → (channel : Fin 6) →
    (sources (CoveredParents.append firstCover lastCover)
      (append firstCover lastCover firstPrepared lastPrepared) (firstChain.append lastChain)).cells channel =
      (sources firstCover firstPrepared firstChain).cells channel ++
        (sources lastCover lastPrepared lastChain).cells channel
    := by
  intro first last firstCover lastCover firstPrepared lastPrepared start middle finish firstChain lastChain channel
  exact (cells_eq_sources channel _ _ (firstChain.append lastChain)).symm.trans
    ((cells_append channel firstCover lastCover firstPrepared lastPrepared).trans
      (congrArg₂ List.append
        (cells_eq_sources channel firstCover firstPrepared firstChain)
        (cells_eq_sources channel lastCover lastPrepared lastChain)))

/-- Equal original bounded occurrences retain the same entire preparation cache.

Only the original index equality is eliminated. Neither the covering patch
nor the complete source preparation is rebuilt or selected by a point key.
-/
theorem entry_congr {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)}
    (covered : CoveredParents count parents) (prepared : PreparedParents covered floor targets)
    {first last : Fin parents.length} (equal : first = last) :
    HEq (prepared.entry first) (prepared.entry last) := by
  cases equal
  rfl

/-- A left append occurrence preserves the complete original retained preparation at its SAME bounded index. -/
theorem append_entry_left : {first last : List (CenteredEdge (Fibre.frameCurve frame) basis)} →
    (firstCover : CoveredParents count first) → (lastCover : CoveredParents count last) →
    (firstPrepared : PreparedParents firstCover floor targets) →
    (lastPrepared : PreparedParents lastCover floor targets) →
    (index : Fin first.length) → (bound : index.val < (first ++ last).length) →
    HEq ((append firstCover lastCover firstPrepared lastPrepared).entry ⟨index.val, bound⟩)
      (firstPrepared.entry index)
  | [], _, .nil, _, _, _, index, _ => Fin.elim0 index
  | _ :: _, _, .cons patch inside remaining, lastCover, firstPrepared, lastPrepared, ⟨0, _⟩, bound =>
      entry_castCover
        (covered := CoveredParents.cons patch inside
          (PreparedCoveredParentLists.CoveredParents.append remaining lastCover))
        (⟨firstPrepared.1, append remaining lastCover firstPrepared.2 lastPrepared⟩ :
          PreparedParents (CoveredParents.cons patch inside
            (PreparedCoveredParentLists.CoveredParents.append remaining lastCover)) floor targets)
        (PreparedCoveredParentLists.CoveredParents.append_cons patch inside remaining lastCover).symm
        ⟨0, bound⟩
  | _ :: _, _, .cons patch inside remaining, lastCover, firstPrepared, lastPrepared,
      ⟨index + 1, bounded⟩, bound =>
      (entry_castCover
        (covered := CoveredParents.cons patch inside
          (PreparedCoveredParentLists.CoveredParents.append remaining lastCover))
        (⟨firstPrepared.1, append remaining lastCover firstPrepared.2 lastPrepared⟩ :
          PreparedParents (CoveredParents.cons patch inside
            (PreparedCoveredParentLists.CoveredParents.append remaining lastCover)) floor targets)
        (PreparedCoveredParentLists.CoveredParents.append_cons patch inside remaining lastCover).symm
        ⟨index + 1, bound⟩).trans
          (append_entry_left remaining lastCover firstPrepared.2 lastPrepared
            ⟨index, Nat.lt_of_succ_lt_succ bounded⟩ (Nat.lt_of_succ_lt_succ bound))

/-- A right append occurrence preserves the SAME entire source preparation after the original left-prefix offset. -/
theorem append_entry_right : {first last : List (CenteredEdge (Fibre.frameCurve frame) basis)} →
    (firstCover : CoveredParents count first) → (lastCover : CoveredParents count last) →
    (firstPrepared : PreparedParents firstCover floor targets) →
    (lastPrepared : PreparedParents lastCover floor targets) →
    (index : Fin last.length) → (bound : first.length + index.val < (first ++ last).length) →
    HEq ((append firstCover lastCover firstPrepared lastPrepared).entry ⟨first.length + index.val, bound⟩)
      (lastPrepared.entry index)
  | [], _, .nil, lastCover, _, lastPrepared, index, bound =>
      (entry_castCover lastPrepared (PreparedCoveredParentLists.CoveredParents.append_nil lastCover).symm
        ⟨0 + index.val, bound⟩).trans
          (entry_congr lastCover lastPrepared (first := ⟨0 + index.val, bound⟩) (last := index)
            (Fin.ext (Nat.zero_add index.val)))
  | parent :: first, last, .cons patch inside remaining, lastCover, firstPrepared, lastPrepared,
      index, bound => by
      have shift : (parent :: first).length + index.val = (first.length + index.val) + 1 :=
        Nat.succ_add first.length index.val
      have shifted : (first.length + index.val) + 1 < (first ++ last).length + 1 :=
        Eq.mp (congrArg (fun value => value < (first ++ last).length + 1) shift) bound
      have small : first.length + index.val < (first ++ last).length := Nat.lt_of_succ_lt_succ shifted
      have indices : (⟨(parent :: first).length + index.val, bound⟩ : Fin ((parent :: first) ++ last).length) =
          (⟨first.length + index.val, small⟩ : Fin (first ++ last).length).succ := Fin.ext shift
      have retained := entry_castCover
        (covered := CoveredParents.cons patch inside
          (PreparedCoveredParentLists.CoveredParents.append remaining lastCover))
        (⟨firstPrepared.1, append remaining lastCover firstPrepared.2 lastPrepared⟩ :
          PreparedParents (CoveredParents.cons patch inside
            (PreparedCoveredParentLists.CoveredParents.append remaining lastCover)) floor targets)
        (PreparedCoveredParentLists.CoveredParents.append_cons patch inside remaining lastCover).symm
        (⟨first.length + index.val, small⟩ : Fin (first ++ last).length).succ
      exact (entry_congr
        (CoveredParents.append (CoveredParents.cons patch inside remaining) lastCover)
        (append (CoveredParents.cons patch inside remaining) lastCover firstPrepared lastPrepared) indices).trans
          (retained.trans
            (append_entry_right remaining lastCover firstPrepared.2 lastPrepared index small))

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents

end
