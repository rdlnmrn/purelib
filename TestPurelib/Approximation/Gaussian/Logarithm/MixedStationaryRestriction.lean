module

import Purelib.RationalFunctions.Curve.Logarithm.Reversal

/-!
# Mixed original stationary restrictions

The word retains a stationary original cell followed by a forward occurrence,
its genuine reversal, and the original forward cell again.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.MixedStationaryRestriction

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.RationalCurve
open Logarithm
open Purelib.Geometry.Rational.Plane.Turn
open Path.Branch.Mixed
open Purelib.Integration.Partition renaming Interval → EndpointInterval

variable {curve : RationalCurve} {source target : BranchAt curve} {parameter : Rational}
variable (prepared : Turning.Prepared curve source.time target.time)
variable (whole : Path.Winding.Comparison prepared.edge parameter)
variable (stationary : Cell prepared.differential source source)
variable (cell : Cell prepared.differential source target) (reverse : Cell.Reversal cell)
variable (targetNonzero : curve.point target.time ≠ 0)
variable (strict : source.time < target.time)
variable (sourceInside : whole.interval.Contains source.time) (targetInside : whole.interval.Contains target.time)

/-- Keep the stationary and moving original occurrences in their actual order. -/
def word : Word.Oriented prepared.differential source [source, target, source, target] :=
  .cons (Cell.Oriented.forward stationary)
    (.cons (Cell.Oriented.forward cell)
      (.cons (Cell.Oriented.backward cell reverse)
        (.cons (Cell.Oriented.forward cell) (.nil target targetNonzero))))

/-- All moving occurrences have their original strict orientation. -/
theorem orientations (strict : source.time < target.time) : ∀ index,
    ((word prepared stationary cell reverse targetNonzero).sourceIndex index).time ≠
    ((word prepared stationary cell reverse targetNonzero).targetIndex index).time →
      Cell.Oriented.Strict ((word prepared stationary cell reverse targetNonzero).step index) := by
  intro index
  refine Fin.cases ?_ (fun index => ?_) index
  · intro different
    exact False.elim (different rfl)
  · refine Fin.cases ?_ (fun index => ?_) index
    · intro _; exact strict
    · refine Fin.cases ?_ (fun index => ?_) index
      · intro _; exact strict
      · refine Fin.cases ?_ (fun index => Fin.elim0 index) index
        intro _; exact strict

/-- Each occurrence source is covered by the same independent whole comparison. -/
theorem sources (sourceInside : whole.interval.Contains source.time)
    (targetInside : whole.interval.Contains target.time) : ∀ index, whole.interval.Contains
    ((word prepared stationary cell reverse targetNonzero).sourceIndex index).time := by
  intro index
  refine Fin.cases ?_ (fun index => ?_) index
  · exact sourceInside
  · refine Fin.cases ?_ (fun index => ?_) index
    · exact sourceInside
    · refine Fin.cases ?_ (fun index => ?_) index
      · exact targetInside
      · exact Fin.cases sourceInside (fun index => Fin.elim0 index) index

/-- Each occurrence target is covered by that same independent comparison. -/
theorem targets (sourceInside : whole.interval.Contains source.time)
    (targetInside : whole.interval.Contains target.time) : ∀ index, whole.interval.Contains
    ((word prepared stationary cell reverse targetNonzero).targetIndex index).time := by
  intro index
  refine Fin.cases ?_ (fun index => ?_) index
  · exact sourceInside
  · refine Fin.cases ?_ (fun index => ?_) index
    · exact targetInside
    · refine Fin.cases ?_ (fun index => ?_) index
      · exact sourceInside
      · exact Fin.cases targetInside (fun index => Fin.elim0 index) index

/-- The selected stationary original map reads its own original source parameter. -/
theorem stationary_value (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Cell.Oriented.map ((word prepared stationary cell reverse targetNonzero).step
      ⟨0, by change 0 < 4; decide⟩)).eval (Purelib.Data.Gaussian.Cast.Path.ofCoordinate time) =
        Purelib.Data.Gaussian.Cast.Path.ofCoordinate source.time :=
  Cell.Oriented.stationary_map _ rfl time lower upper

/-- The stationary occurrence contributes the actual singleton entry's zero crossings. -/
theorem stationary_crossings :
    (Word.Oriented.restrictionEntries prepared whole (word prepared stationary cell reverse targetNonzero)
      (orientations prepared stationary cell reverse targetNonzero strict)
      (sources prepared whole stationary cell reverse targetNonzero sourceInside targetInside)
      (targets prepared whole stationary cell reverse targetNonzero sourceInside targetInside)
      ⟨0, by change 0 < 4; decide⟩).crossings = 0 :=
  Word.Oriented.restrictionEntries_stationary prepared whole (word prepared stationary cell reverse targetNonzero)
    (orientations prepared stationary cell reverse targetNonzero strict)
    (sources prepared whole stationary cell reverse targetNonzero sourceInside targetInside)
    (targets prepared whole stationary cell reverse targetNonzero sourceInside targetInside)
    ⟨0, by change 0 < 4; decide⟩ rfl

/-- The word itself supplies the original endpoint chain. -/
theorem chain : EndpointInterval.Chain prepared.edge.start prepared.edge.stop
    ((word prepared stationary cell reverse targetNonzero).positions.map
      (Word.Oriented.restrictionInterval (word prepared stationary cell reverse targetNonzero))) := by
  rw [prepared.edge_start, prepared.edge_stop]
  exact Word.Oriented.restrictionInterval_chain (word prepared stationary cell reverse targetNonzero)

/-- Retain the actual mixed word, whole scan, clearance and indexed entry cache. -/
def bank (strict : source.time < target.time) (sourceInside : whole.interval.Contains source.time)
    (targetInside : whole.interval.Contains target.time) :=
  Word.Oriented.restrictionBank prepared whole (word prepared stationary cell reverse targetNonzero)
    (orientations prepared stationary cell reverse targetNonzero strict)
    (sources prepared whole stationary cell reverse targetNonzero sourceInside targetInside)
    (targets prepared whole stationary cell reverse targetNonzero sourceInside targetInside)

/-- The stored stationary occurrence retains the original singleton zero crossing. -/
theorem cached_stationary :
    ((bank prepared whole stationary cell reverse targetNonzero strict sourceInside targetInside).entries.get
      ⟨0, by change 0 < 4; decide⟩).crossings = 0 := by
  rw [(bank prepared whole stationary cell reverse targetNonzero strict sourceInside targetInside).entry_eq]
  exact stationary_crossings prepared whole stationary cell reverse targetNonzero strict sourceInside targetInside

/-- The cached original entries recover the whole scan's crossing count. -/
theorem cached_crossings :
    ((word prepared stationary cell reverse targetNonzero).positions.map (fun index =>
      ((bank prepared whole stationary cell reverse targetNonzero strict sourceInside targetInside).entries.get
        index).crossings)).foldl Int.add 0 = whole.traversal.crossings :=
  (bank prepared whole stationary cell reverse targetNonzero strict sourceInside targetInside).crossings
    (chain prepared stationary cell reverse targetNonzero)

/-- A sequential branch consumes the same cached entries. -/
theorem cached_final_winding {initial : Lifted parameter}
    (branches : Sequential
      (bank prepared whole stationary cell reverse targetNonzero strict sourceInside targetInside).entries.get
      (word prepared stationary cell reverse targetNonzero).positions initial) :
    branches.final.winding = initial.winding + whole.traversal.crossings :=
  (bank prepared whole stationary cell reverse targetNonzero strict sourceInside targetInside).final_winding
    branches (chain prepared stationary cell reverse targetNonzero)

/-- The four actual entries recover the retained independent whole crossing count. -/
theorem crossings :
    ((word prepared stationary cell reverse targetNonzero).positions.map (fun index =>
      (Word.Oriented.restrictionEntries prepared whole (word prepared stationary cell reverse targetNonzero)
        (orientations prepared stationary cell reverse targetNonzero strict)
        (sources prepared whole stationary cell reverse targetNonzero sourceInside targetInside)
        (targets prepared whole stationary cell reverse targetNonzero sourceInside targetInside)
        index).crossings)).foldl Int.add 0 = whole.traversal.crossings :=
  Word.Oriented.restriction_crossings prepared whole (word prepared stationary cell reverse targetNonzero)
    (orientations prepared stationary cell reverse targetNonzero strict)
    (sources prepared whole stationary cell reverse targetNonzero sourceInside targetInside)
    (targets prepared whole stationary cell reverse targetNonzero sourceInside targetInside)
    (chain prepared stationary cell reverse targetNonzero)

/-- The same original word entries determine the final winding of any retained sequential branch. -/
theorem final_winding {initial : Lifted parameter}
    (branches : Sequential
      (Word.Oriented.restrictionEntries prepared whole (word prepared stationary cell reverse targetNonzero)
        (orientations prepared stationary cell reverse targetNonzero strict)
        (sources prepared whole stationary cell reverse targetNonzero sourceInside targetInside)
        (targets prepared whole stationary cell reverse targetNonzero sourceInside targetInside))
      (word prepared stationary cell reverse targetNonzero).positions initial) :
    branches.final.winding = initial.winding + whole.traversal.crossings :=
  Word.Oriented.restriction_final_winding prepared whole (word prepared stationary cell reverse targetNonzero)
    (orientations prepared stationary cell reverse targetNonzero strict)
    (sources prepared whole stationary cell reverse targetNonzero sourceInside targetInside)
    (targets prepared whole stationary cell reverse targetNonzero sourceInside targetInside)
    branches (chain prepared stationary cell reverse targetNonzero)

end TestPurelib.Approximation.Gaussian.Logarithm.MixedStationaryRestriction
