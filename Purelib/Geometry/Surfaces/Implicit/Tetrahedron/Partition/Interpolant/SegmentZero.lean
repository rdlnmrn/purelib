module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin
import Purelib.Data.List.GetD
import Purelib.Data.List.Prefix.Take
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Tactic.Ring

/-! # The exact zero of the sampled affine interpolant along a retained segment split -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition
open Purelib.Polynomial.Geometry.Grid.AxisWalks (IncreasingWalk)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {first last : Fin 3 → Rational} {domain : Purelib.Data.Rat.Interval}
  {interval : ClockCell} {volume : SectionVolume equation partition}
  {split : SegmentSplit partition first last domain} {proper : box.Proper}

set_option genInjectivity false in
/-- Retained affine endpoint readings and sign change on one bracketing piece of a segment split. -/
public structure SegmentBracket (volume : SectionVolume equation partition)
    (split : SegmentSplit partition first last domain) (proper : box.Proper)
    (occurrence : Fin split.clocks.intervals.length) where
  /-- The sampled affine reading at the selected interval's lower clock. -/
  lowerValue : Rational
  /-- The sampled affine reading at the selected interval's upper clock. -/
  upperValue : Rational
  /-- The lower reading uses exactly the selected interval's tetrahedron. -/
  lowerValue_eq : lowerValue = volume.affineValue ((split.pieces.get occurrence).location proper
    (split.clocks.intervals.get occurrence).lower (Basic.le_refl _) (split.clocks.intervals.get occurrence).ordered.le)
  /-- The upper reading uses exactly the selected interval's tetrahedron. -/
  upperValue_eq : upperValue = volume.affineValue ((split.pieces.get occurrence).location proper
    (split.clocks.intervals.get occurrence).upper (split.clocks.intervals.get occurrence).ordered.le (Basic.le_refl _))
  /-- The lower endpoint has strict negative value. -/
  negative : lowerValue < 0
  /-- The upper endpoint is nonnegative. -/
  nonnegative : 0 ≤ upperValue

set_option genInjectivity false in
/-- An exact interpolant zero on the first bracketing occurrence of a retained segment split.

The endpoint observations and the root location use the original indexed
tetrahedron. Earlier interval upper endpoints have strict negative readings.
The right endpoint of the selected interval can itself be the zero.
-/
public structure SegmentZero (volume : SectionVolume equation partition)
    (split : SegmentSplit partition first last domain) (proper : box.Proper) where
  /-- The original occurrence of the bracketing interval. -/
  occurrence : Fin split.clocks.intervals.length
  /-- The retained endpoint affine readings and sign change on that bracketing piece. -/
  bracket : SegmentBracket volume split proper occurrence
  /-- Every earlier original occurrence has a negative upper endpoint reading. -/
  earlierNegative : ∀ earlier : Fin split.clocks.intervals.length, earlier.val < occurrence.val →
    volume.affineValue ((split.pieces.get earlier).location proper (split.clocks.intervals.get earlier).upper
      (split.clocks.intervals.get earlier).ordered.le (Basic.le_refl _)) < 0
  /-- The exact rational clock of the interpolant zero. -/
  clock : Rational
  /-- The clock lies within the original selected interval. -/
  inside : (split.clocks.intervals.get occurrence).lower ≤ clock ∧ clock ≤ (split.clocks.intervals.get occurrence).upper
  /-- The exact physical point of the zero in its original tetrahedron. -/
  location : Tetrahedra.Location partition (Box.segmentPoint first last clock)
  /-- The location uses the original containing tetrahedron retained by the selected interval. -/
  location_eq : location = (split.pieces.get occurrence).location proper clock inside.1 inside.2
  /-- The original sampled interpolant vanishes at the retained location. -/
  zero : volume.affineValue location = 0

/-- The affine reading in one original piece is linear in the segment clock. -/
public theorem pieceValue_affine (volume : SectionVolume equation partition)
    (piece : SegmentPiece partition first last interval) (proper : box.Proper)
    (unit : Rational) :
    let time := interval.lower + (interval.upper - interval.lower) * unit
    ∀ (lower : interval.lower ≤ time) (upper : time ≤ interval.upper),
      volume.affineValue (piece.location proper time lower upper) =
        volume.affineValue (piece.location proper interval.lower (Basic.le_refl _) interval.ordered.le) +
          (volume.affineValue (piece.location proper interval.upper interval.ordered.le (Basic.le_refl _)) -
            volume.affineValue (piece.location proper interval.lower (Basic.le_refl _) interval.ordered.le)) *
              unit := by
  dsimp only
  intro lower upper
  let child := partition.leaves.get (divNat piece.cell)
  let index := modNat piece.cell
  let values := ((volume.get (divNat piece.cell)).get index).readings.value
  let time := interval.lower + (interval.upper - interval.lower) * unit
  have properChild := partition.leaf_proper proper (List.getElem_mem (divNat piece.cell).isLt)
  have read (t : Rational) (lo : interval.lower ≤ t) (hi : t ≤ interval.upper) :
      volume.affineValue (piece.location proper t lo hi) =
        sumFin (fun vertex => child.tetrahedronWeights index (Box.segmentPoint first last t) vertex *
          values vertex) := by
    unfold affineValue
    rw [piece.location_barycentric, piece.location_index, piece.location_leaf]
    let located := piece.locate proper t lo hi
    change located.val.barycentric.affine values = _
    apply sumFin_congr
    intro vertex
    refine congrArg (fun weight => weight * values vertex) ?_
    exact ((congrArg (fun slot => child.tetrahedronWeights slot (Box.segmentPoint first last t) vertex)
      located.property).symm.trans (child.tetrahedronWeights_of_location properChild located.val vertex)).symm
  rw [read time lower upper, read interval.lower _ _, read interval.upper _ _]
  rw [← sumFin_sub, ← sumFin_mul_right, ← sumFin_add]
  apply sumFin_congr
  intro vertex
  rw [child.tetrahedronWeights_segment, child.tetrahedronWeights_segment, child.tetrahedronWeights_segment]
  dsimp only [time]
  ring1

/-- The unit clock of a negative-to-nonnegative affine segment is inside its closed endpoints. -/
private theorem unitRoot_inside {lower upper : Rational} (negative : lower < 0) (nonnegative : 0 ≤ upper) :
    let unit := -lower / (upper - lower)
    0 ≤ unit ∧ unit ≤ 1 := by
  have rising := Arithmetic.sub_pos_direct (negative.trans_le nonnegative)
  have numerator : 0 ≤ -lower := by
    have swapped := Arithmetic.neg_lt_neg_direct negative
    rewrite [neg_zero] at swapped
    exact swapped.le
  refine ⟨Field.div_nonneg_direct numerator rising.le, (Field.div_le_iff_pos rising).mpr ?_⟩
  calc
    -lower = 0 + -lower := by ring1
    _ ≤ upper + -lower := Arithmetic.add_le_add_right_direct nonnegative _
    _ = 1 * (upper - lower) := by ring1

/-- Construct the exact rational root from the two cached bracketing values. -/
private def rootOnPiece (volume : SectionVolume equation partition)
    (split : SegmentSplit partition first last domain) (proper : box.Proper)
    (occurrence : Fin split.clocks.intervals.length)
    (piece : SegmentPiece partition first last (split.clocks.intervals.get occurrence))
    (samePiece : piece = split.pieces.get occurrence) (lower upper : Rational)
    (lowerEq : lower = volume.affineValue ((split.pieces.get occurrence).location proper
      (split.clocks.intervals.get occurrence).lower (Basic.le_refl _)
      (split.clocks.intervals.get occurrence).ordered.le))
    (upperEq : upper = volume.affineValue ((split.pieces.get occurrence).location proper
      (split.clocks.intervals.get occurrence).upper (split.clocks.intervals.get occurrence).ordered.le
      (Basic.le_refl _)))
    (negative : lower < 0) (nonnegative : 0 ≤ upper)
    (earlierNegative : ∀ earlier : Fin split.clocks.intervals.length, earlier.val < occurrence.val →
      volume.affineValue ((split.pieces.get earlier).location proper (split.clocks.intervals.get earlier).upper
        (split.clocks.intervals.get earlier).ordered.le (Basic.le_refl _)) < 0) : SegmentZero volume split proper := by
  let interval := split.clocks.intervals.get occurrence
  let unit := -lower / (upper - lower)
  let clock := interval.lower + (interval.upper - interval.lower) * unit
  have unitInside := unitRoot_inside negative nonnegative
  have width : 0 ≤ interval.upper - interval.lower := Arithmetic.sub_nonneg_direct interval.ordered.le
  have inside : interval.lower ≤ clock ∧ clock ≤ interval.upper := by
    constructor
    · have ge := Arithmetic.add_le_add_direct (Basic.le_refl interval.lower)
        (Arithmetic.mul_nonneg_direct width unitInside.1)
      exact (show interval.lower = interval.lower + 0 by ring1).trans_le ge
    · exact (Arithmetic.add_le_add_direct (Basic.le_refl interval.lower)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct unitInside.2 width)).trans_eq (by ring1)
  let location := piece.location proper clock inside.1 inside.2
  have retained : location = (split.pieces.get occurrence).location proper clock inside.1 inside.2 := by
    change piece.location proper clock inside.1 inside.2 = _
    rw [samePiece]
  refine ⟨occurrence, ⟨lower, upper, lowerEq, upperEq, negative, nonnegative⟩,
    earlierNegative, clock, inside, location, retained, ?_⟩
  rw [retained]
  have affine := volume.pieceValue_affine (split.pieces.get occurrence) proper unit inside.1 inside.2
  rw [← lowerEq, ← upperEq] at affine
  refine affine.trans ?_
  change lower + (upper - lower) * (-lower / (upper - lower)) = 0
  rw [mul_comm (upper - lower), Fraction.Field.div_mul_cancel_of_ne _ _
    (Arithmetic.sub_pos_direct (negative.trans_le nonnegative)).ne']
  ring1

/-- Recover the original index and exact head payload of a retained list suffix. -/
private def suffixHead (intervals : List ClockCell) (offset : Nat) (interval : ClockCell) (tail : List ClockCell)
    (suffix : intervals.drop offset = interval :: tail) : {index : Fin intervals.length // index.val = offset ∧
      intervals.get index = interval} := by
  have bounded : offset < intervals.length := by
    by_cases h : offset < intervals.length
    · exact h
    · have empty := Purelib.Data.List.Prefix.Take.drop_eq_nil_of_le (entries := intervals) (Nat.le_of_not_gt h)
      rw [empty] at suffix
      have lengths := congrArg List.length suffix
      nomatch lengths
  have suffixBound : 0 < (intervals.drop offset).length := by
    rw [suffix]
    exact Nat.zero_lt_succ _
  have headRead := Purelib.Data.List.getElem_drop intervals offset 0 suffixBound
    (Nat.add_zero offset ▸ bounded)
  let index : Fin intervals.length := ⟨offset, bounded⟩
  have source : (intervals.drop offset)[0]'suffixBound = interval :=
    (getElem_congr suffix rfl suffixBound).trans rfl
  refine ⟨index, rfl, ?_⟩
  exact (getElem_congr rfl (Nat.add_zero offset).symm bounded).trans
    (headRead.symm.trans source)

/-- The next clock suffix removes the head of the current clock suffix. -/
private theorem suffixTail (intervals : List ClockCell) (offset : Nat) :
    intervals.drop (offset + 1) = (intervals.drop offset).tail := by
  induction offset generalizing intervals with
  | zero => cases intervals <;> rfl
  | succ offset tail =>
    cases intervals with
    | nil => rfl
    | cons _ remaining => exact tail remaining

/-- Traverse each retained interval until its original upper observation is nonnegative. -/
private def scanRoot (volume : SectionVolume equation partition)
    (split : SegmentSplit partition first last domain) (proper : box.Proper)
    (faces : Tetrahedra.CheckedFaces partition) :
    {start finish : Rational} → (walk : IncreasingWalk split.clocks.intervals start finish) →
      (endpoint : Tetrahedra.Location partition (Box.segmentPoint first last finish)) →
      (0 < volume.affineValue endpoint) →
      (offset : Nat) → (split.clocks.intervals.drop offset = walk.edges) →
      (place : Tetrahedra.Location partition (Box.segmentPoint first last start)) →
      (value : Rational) → (value = volume.affineValue place) → (value < 0) →
      (∀ earlier : Fin split.clocks.intervals.length, earlier.val < offset →
        volume.affineValue ((split.pieces.get earlier).location proper (split.clocks.intervals.get earlier).upper
          (split.clocks.intervals.get earlier).ordered.le (Basic.le_refl _)) < 0) →
      SegmentZero volume split proper
  | _, _, .nil _, finish, positive, _, _, place, value, readback, negative, _ => by
    have before := negative
    rw [readback, volume.affineValue_agrees faces proper place finish] at before
    exact (positive.2 before.le).elim
  | _, _, .cons interval _ tail, finish, positive, offset, suffix, place, value, readback, negative, prior => by
    let selected := suffixHead split.clocks.intervals offset interval tail.edges suffix
    let index := selected.val
    let original := split.clocks.intervals.get index
    let piece := split.pieces.get index
    have same : original = interval := selected.property.2
    let readUpper := piece.location proper original.upper original.ordered.le (Basic.le_refl _)
    let newValue := volume.affineValue readUpper
    let startPlace := place.ofEqualCoordinates (fun axis =>
      congrArg (fun cut : ClockCell => Box.segmentPoint first last cut.lower axis) same.symm)
    have carried : value = volume.affineValue startPlace := readback
    have priorIndex (earlier : Fin split.clocks.intervals.length) (before : earlier.val < index.val) :
        volume.affineValue ((split.pieces.get earlier).location proper (split.clocks.intervals.get earlier).upper
          (split.clocks.intervals.get earlier).ordered.le (Basic.le_refl _)) < 0 :=
      prior earlier (selected.property.1 ▸ before)
    if h : 0 ≤ newValue then
      exact volume.rootOnPiece split proper index piece rfl value newValue
        (carried.trans (volume.affineValue_agrees faces proper startPlace
          (piece.location proper original.lower (Basic.le_refl _) original.ordered.le))) rfl negative h priorIndex
    else
      have nextSuffix : split.clocks.intervals.drop (offset + 1) = tail.edges :=
        (suffixTail split.clocks.intervals offset).trans (congrArg List.tail suffix)
      have below : newValue < 0 := Arithmetic.lt_of_not_ge_direct h
      let nextPlace := readUpper.ofEqualCoordinates (fun axis =>
        congrArg (fun cut : ClockCell => Box.segmentPoint first last cut.upper axis) same)
      have nextRead : newValue = volume.affineValue nextPlace := rfl
      refine volume.scanRoot split proper faces tail finish positive (offset + 1) nextSuffix
        nextPlace newValue nextRead below ?_
      intro earlier before
      have atMost := Nat.le_of_lt_succ before
      by_cases hIndex : earlier.val = offset
      · have equality : earlier = index := Fin.ext (hIndex.trans selected.property.1.symm)
        cases equality
        exact below
      · exact prior earlier (Nat.lt_of_le_of_ne atMost hIndex)
termination_by structural _ _ walk _ _ _ _ _ _ _ _ _ => walk

/-- Find the first exact interpolant zero using a retained original starting value.

The cached value is the exact affine reading of the supplied original
start location. The original segment walk carries that same reading
into its first containing interval by shared-face agreement.
-/
public def segmentZeroFromReading (volume : SectionVolume equation partition)
    (split : SegmentSplit partition first last domain) (proper : box.Proper) (faces : Tetrahedra.CheckedFaces partition)
    (start : Tetrahedra.Location partition (Box.segmentPoint first last domain.lower))
    (finish : Tetrahedra.Location partition (Box.segmentPoint first last domain.upper))
    (reading : { value : Rational // value = volume.affineValue start })
    (negative : reading.val < 0) (positive : 0 < volume.affineValue finish) :
    SegmentZero volume split proper :=
  volume.scanRoot split proper faces split.clocks.walk finish positive 0 split.clocks.walk_edges.symm
    start reading.val reading.property negative (fun earlier before => (Nat.not_lt_zero earlier.val before).elim)

/-- Find the first exact interpolant zero on a retained split with strict opposing endpoint signs.

The supplied locations can be any checked original occurrences at the two
whole-segment endpoints. Shared-face agreement carries each cached reading
to the next interval, so it is evaluated once even at a tetrahedral seam.
-/
public def segmentZero (volume : SectionVolume equation partition)
    (split : SegmentSplit partition first last domain) (proper : box.Proper) (faces : Tetrahedra.CheckedFaces partition)
    (start : Tetrahedra.Location partition (Box.segmentPoint first last domain.lower))
    (finish : Tetrahedra.Location partition (Box.segmentPoint first last domain.upper))
    (negative : volume.affineValue start < 0) (positive : 0 < volume.affineValue finish) :
    SegmentZero volume split proper :=
  volume.segmentZeroFromReading split proper faces start finish ⟨volume.affineValue start, rfl⟩ negative positive

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
