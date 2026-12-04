module

public import Purelib.Integration.Partition.Interval.Overlap
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Map
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Comparison
import Purelib.Tactic.Ring

/-! # Tagged readings on the same original rational interval -/

namespace Purelib.Integration.Partition.Interval

open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Bounds.Abs

/-- Read the same original source at the actual low tags of a weighted interval word. -/
@[expose] public def taggedReading (cells : List Interval) (read : Rational → Rational) : Rational :=
  (cells.map fun cell => cell.signedLength * read cell.start).sum

/-- Equality at each original lower tag preserves the same weighted reading. -/
public theorem taggedReading_congr (cells : List Interval) {first last : Rational → Rational}
    (same : ∀ cell ∈ cells, first cell.start = last cell.start) :
    taggedReading cells first = taggedReading cells last :=
  congrArg List.sum (Purelib.Data.List.Map.map_congr_left fun cell member =>
    congrArg (fun reading => cell.signedLength * reading) (same cell member))

/-- Pointwise division by a fixed scalar commutes with the same original signed tag fold. -/
public theorem taggedReading_div (cells : List Interval) (read : Rational → Rational) (divisor : Rational) :
    taggedReading cells (fun time => read time / divisor) = taggedReading cells read / divisor := by
  rw [Fraction.Field.div_eq_mul_inv_direct (taggedReading cells read) divisor]
  calc
    taggedReading cells (fun time => read time / divisor) =
        (cells.map fun cell => (cell.signedLength * read cell.start) * divisor⁻¹).sum := by
      apply congrArg List.sum
      exact Purelib.Data.List.Map.map_congr_left (fun cell _ => by
        change cell.signedLength * (read cell.start / divisor) =
          (cell.signedLength * read cell.start) * divisor⁻¹
        rw [Fraction.Field.div_eq_mul_inv_direct]
        ring1)
    _ = _ := sum_mul_right (fun cell => cell.signedLength * read cell.start) divisor⁻¹ cells

/-- Use the original tags and the exact intersection lengths with a retained interval. -/
@[expose] public def clippedReading (region : Interval) (cells : List Interval) (read : Rational → Rational) :
    Rational :=
  (cells.map fun cell => region.overlap cell * read cell.start).sum

/-- Bound a finite rational sum using the absolute values at the same original positions. -/
private theorem abs_sum {α : Type} (read : α → Rational) : ∀ cells : List α,
    Fraction.abs (cells.map read).sum ≤ (cells.map fun cell => Fraction.abs (read cell)).sum
  | [] => by change Fraction.abs (0 : Rational) ≤ 0; decide
  | cell :: tail =>
      (abs_add_le_direct (read cell) (tail.map read).sum).trans
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (abs_sum read tail))

/-- Distribute subtraction over the original finite sum. -/
private theorem sum_sub {α : Type} (left right : α → Rational) : ∀ cells : List α,
    (cells.map fun cell => left cell - right cell).sum = (cells.map left).sum - (cells.map right).sum
  | [] => by change (0 : Rational) = 0 - 0; decide
  | cell :: tail => by
      change left cell - right cell + (List.map (fun item => left item - right item) tail).sum =
        left cell + (tail.map left).sum - (right cell + (tail.map right).sum)
      rw [sum_sub left right tail]
      ring1

/-- The exact total weight of the retained interval positions is their signed length sum. -/
private theorem sum_signedLength : ∀ cells : List Interval,
    (cells.map Interval.signedLength).sum = lengthSum cells
  | [] => rfl
  | cell :: tail => congrArg (fun mass => cell.signedLength + mass) (sum_signedLength tail)

/-- Pay a uniform local primitive error over the exact original chain. -/
public theorem Chain.taggedReading_sub_endpoint_le {first last : Rational} {cells : List Interval}
    (chain : Chain first last cells) (value slope : Rational → Rational) {error : Rational}
    (bounded : ∀ cell ∈ cells, Fraction.abs (value cell.finish - value cell.start -
      cell.signedLength * slope cell.start) ≤ cell.signedLength * error) :
    Fraction.abs (value last - value first - taggedReading cells slope) ≤ (last - first) * error := by
  induction chain with
  | nil point =>
      have zero : value point - value point - taggedReading [] slope = 0 := by
        change value point - value point - 0 = 0
        ring1
      rw [zero, abs_of_nonnegative (Basic.le_refl (0 : Rational)),
        show point - point = 0 by ring1, Fraction.Field.zero_mul_direct]
  | @cons start middle finish tail rest ih =>
      have head := bounded ⟨start, middle⟩ List.mem_cons_self
      have following := ih (fun cell member => bounded cell (List.mem_cons_of_mem _ member))
      change Fraction.abs (value finish - value start -
        ((middle - start) * slope start + taggedReading tail slope)) ≤ _
      have splitError : value finish - value start -
          ((middle - start) * slope start + taggedReading tail slope) =
          (value middle - value start - (middle - start) * slope start) +
            (value finish - value middle - taggedReading tail slope) := by ring1
      rw [splitError]
      exact (abs_add_le_direct _ _).trans
        ((Arithmetic.add_le_add_direct head following).trans_eq (by
          change (middle - start) * error + (finish - middle) * error = _
          ring1))

/-- Combining two original tagged integrands commutes with scalar addition and scaling. -/
public theorem taggedReading_linear (cells : List Interval) (scalar : Rational) (left right : Rational → Rational) :
    taggedReading cells (fun time => scalar * left time + right time) =
      scalar * taggedReading cells left + taggedReading cells right := by
  induction cells with
  | nil =>
      change (0 : Rational) = scalar * 0 + 0
      ring1
  | cons cell tail ih =>
      change cell.signedLength * (scalar * left cell.start + right cell.start) +
        taggedReading tail (fun time => scalar * left time + right time) =
        scalar * (cell.signedLength * left cell.start + taggedReading tail left) +
          (cell.signedLength * right cell.start + taggedReading tail right)
      rw [ih]
      ring1

/-- Uniform tag bounds integrate against the original nonnegative interval weights.

The mass used in both bounds is the exact endpoint span of the same
ordered chain that supplies the tags.
-/
public theorem Chain.taggedReading_bounds {start finish : Rational} {cells : List Interval}
    (chain : Chain start finish cells) (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish)
    (read : Rational → Rational) {lower upper : Rational}
    (bounds : ∀ cell ∈ cells, lower ≤ read cell.start ∧ read cell.start ≤ upper) :
    (finish - start) * lower ≤ taggedReading cells read ∧
      taggedReading cells read ≤ (finish - start) * upper := by
  have mass (constant : Rational) :
      (cells.map fun cell => cell.signedLength * constant).sum = (finish - start) * constant :=
    (sum_mul_right Interval.signedLength constant cells).trans
      (congrArg (· * constant) ((sum_signedLength cells).trans chain.lengthSum))
  constructor
  · rw [← mass lower]
    exact sum_le _ _ cells (fun cell member =>
      Arithmetic.mul_le_mul_of_nonneg_left_direct (bounds cell member).1
        (Arithmetic.sub_nonneg_direct (ordered cell member)))
  · rw [← mass upper]
    exact sum_le _ _ cells (fun cell member =>
      Arithmetic.mul_le_mul_of_nonneg_left_direct (bounds cell member).2
        (Arithmetic.sub_nonneg_direct (ordered cell member)))

/-- Pay a signed weighted comparison on the original forward chain of columns.

The per-column readings may retain different original vertical data. Both
totals use the same horizontal occurrences and nonnegative widths, so
their single-column bound is multiplied by the original horizontal width.
-/
public theorem Chain.weightedReading_sub_le {start finish : Rational} {cells : List Interval}
    (chain : Chain start finish cells) (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish)
    (first last : Interval → Rational) {error : Rational}
    (close : ∀ cell ∈ cells, Fraction.abs (first cell - last cell) ≤ error) :
    Fraction.abs ((cells.map fun cell => cell.signedLength * first cell).sum -
      (cells.map fun cell => cell.signedLength * last cell).sum) ≤ (finish - start) * error := by
  let left (cell : Interval) := cell.signedLength * first cell
  let right (cell : Interval) := cell.signedLength * last cell
  have payment (cell : Interval) (member : cell ∈ cells) :
      Fraction.abs (left cell - right cell) ≤ cell.signedLength * error := by
    have scalar : left cell - right cell = cell.signedLength * (first cell - last cell) := by
      change cell.signedLength * first cell - cell.signedLength * last cell = _
      ring1
    have nonnegative : 0 ≤ cell.signedLength := Arithmetic.sub_nonneg_direct (ordered cell member)
    rw [scalar, abs_mul_direct, abs_of_nonnegative nonnegative]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (close cell member) nonnegative
  change Fraction.abs ((cells.map left).sum - (cells.map right).sum) ≤ _
  rw [← sum_sub]
  exact (abs_sum (fun cell => left cell - right cell) cells).trans
    ((sum_le _ _ cells payment).trans_eq ((sum_mul_right Interval.signedLength error cells).trans
      (congrArg (· * error) ((sum_signedLength cells).trans chain.lengthSum))))


/-- All original low tags of two overlapping forward intervals are within their combined widths. -/
public theorem abs_sub_start_le {left right : Interval}
    (leftOrdered : left.start ≤ left.finish) (rightOrdered : right.start ≤ right.finish)
    (overlap : 0 < left.overlap right) :
    Fraction.abs (left.start - right.start) ≤ left.signedLength + right.signedLength := by
  let l : Purelib.Data.Rat.Interval := ⟨left.start, left.finish, leftOrdered⟩
  let r : Purelib.Data.Rat.Interval := ⟨right.start, right.finish, rightOrdered⟩
  have common := left.overlap_point right overlap
  exact Purelib.Data.Rat.Interval.abs_sub_le_of_overlaps (left := l) (right := r)
    ⟨Basic.le_refl _, leftOrdered⟩ ⟨Basic.le_refl _, rightOrdered⟩
    ⟨common.1.1.trans common.2.2, common.2.1.trans common.1.2⟩

/-- Clamping the second ordinate cannot increase its distance from an inside ordinate. -/
public theorem abs_sub_clamp_le (interval : Interval) {inside : Rational}
    (lower : interval.start ≤ inside) (upper : inside ≤ interval.finish) (outside : Rational) :
    Fraction.abs (inside - interval.clamp outside) ≤ Fraction.abs (inside - outside) := by
  have ordered := lower.trans upper
  by_cases below : outside ≤ interval.start
  · rw [interval.clamp_before ordered _ below, abs_of_nonnegative (Arithmetic.sub_nonneg_direct lower),
      abs_of_nonnegative (Arithmetic.sub_nonneg_direct (below.trans lower))]
    exact Arithmetic.sub_le_sub_direct (Basic.le_refl _) below
  by_cases above : interval.finish ≤ outside
  · rw [interval.clamp_after ordered _ above, abs_of_nonpositive (Boundary.sub_nonpositive_iff.mpr upper),
      abs_of_nonpositive (Boundary.sub_nonpositive_iff.mpr (upper.trans above))]
    exact Arithmetic.neg_le_neg_direct (Arithmetic.sub_le_sub_direct (Basic.le_refl _) above)
  rw [interval.clamp_inside _ (Arithmetic.lt_of_not_ge_direct below).le
    (Arithmetic.lt_of_not_ge_direct above).le]

/-- Compare a source interval word to a target word clipped to the original source region.

The target chain covers the source region. Both exact length marginals
follow by clamping the original endpoints. Only positively weighted
pairs need the supplied comparison of their actual original tag values.
-/
public theorem Chain.tagged_clipped_reading_le {region ambient : Interval} {left right : List Interval}
    (source : Chain region.start region.finish left) (target : Chain ambient.start ambient.finish right)
    (regionOrdered : region.start ≤ region.finish)
    (leftInside : ∀ cell ∈ left, region.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ region.finish)
    (rightOrdered : ∀ cell ∈ right, cell.start ≤ cell.finish)
    (lower : ambient.start ≤ region.start) (upper : region.finish ≤ ambient.finish)
    (read : Rational → Rational) {error : Rational}
    (localBound : ∀ first ∈ left, ∀ last ∈ right, 0 < first.overlap last →
      Fraction.abs (read first.start - read last.start) ≤ error) :
    Fraction.abs (taggedReading left read - region.clippedReading right read) ≤ region.signedLength * error := by
  let weight (first last : Interval) := first.overlap last
  let firstRead (first last : Interval) := weight first last * read first.start
  let lastRead (first last : Interval) := weight first last * read last.start
  let row (entry : Interval → Interval → Rational) (first : Interval) := (right.map (entry first)).sum
  have rowMass (first : Interval) (member : first ∈ left) : row weight first = first.signedLength :=
    target.overlap_sum rightOrdered first (leftInside first member).2.1
      (lower.trans (leftInside first member).1) ((leftInside first member).2.2.trans upper)
  have colMass (last : Interval) (member : last ∈ right) :
      (left.map (fun first => weight first last)).sum = region.overlap last := by
    rw [sum_congr (fun first => weight first last) last.overlap left (fun first _ => overlap_comm first last),
      source.overlap_sum_clamped (fun first member => (leftInside first member).2.1) last (rightOrdered last member),
      overlap_comm region last, overlap_eq_clampedLength last region (rightOrdered last member) regionOrdered]
  have firstReading : taggedReading left read = (left.map (row firstRead)).sum := by
    apply sum_congr
    intro first member
    change first.signedLength * read first.start =
      (right.map fun last => weight first last * read first.start).sum
    rw [sum_mul_right]
    change first.signedLength * read first.start = row weight first * read first.start
    rw [rowMass first member]
  have lastReading : region.clippedReading right read = (left.map (row lastRead)).sum := by
    rw [← sum_swap lastRead left right]
    apply sum_congr
    intro last member
    change region.overlap last * read last.start = (left.map fun first => weight first last * read last.start).sum
    rw [sum_mul_right, colMass last member]
  have paired (first : Interval) (firstMember : first ∈ left) (last : Interval) (lastMember : last ∈ right) :
      Fraction.abs (firstRead first last - lastRead first last) ≤ weight first last * error := by
    have scalar : firstRead first last - lastRead first last =
        weight first last * (read first.start - read last.start) := by dsimp [firstRead, lastRead]; ring1
    rw [scalar, abs_mul_direct, abs_of_nonnegative (overlap_nonnegative first last)]
    by_cases zero : first.overlap last = 0
    · change first.overlap last * Fraction.abs (read first.start - read last.start) ≤ first.overlap last * error
      rw [zero, Purelib.Data.Rat.Fraction.Field.zero_mul_direct, Purelib.Data.Rat.Fraction.Field.zero_mul_direct]
    have positive : 0 < weight first last :=
      ⟨overlap_nonnegative first last, fun reverse => zero (Basic.le_antisymm _ _
        reverse (overlap_nonnegative first last))⟩
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (localBound first firstMember last lastMember positive)
      (overlap_nonnegative first last)
  have rowBound (first : Interval) (member : first ∈ left) :
      Fraction.abs (row firstRead first - row lastRead first) ≤ first.signedLength * error := by
    change Fraction.abs ((right.map (firstRead first)).sum - (right.map (lastRead first)).sum) ≤ _
    rw [← sum_sub]
    exact (abs_sum (fun last => firstRead first last - lastRead first last) right).trans
      ((sum_le _ _ right (fun last lastMember => paired first member last lastMember)).trans_eq
        ((sum_mul_right (weight first) error right).trans (congrArg (· * error) (rowMass first member))))
  have lengths : (left.map Interval.signedLength).sum = region.signedLength := by
    have each (cell : Interval) (member : cell ∈ left) : region.overlap cell = cell.signedLength := by
      have inside := leftInside cell member
      rw [overlap_eq_clampedLength region cell regionOrdered inside.2.1]
      exact region.clamp_child_length cell inside.1 inside.2.1 inside.2.2
    exact (sum_congr _ _ left each).symm.trans
      (source.overlap_sum (fun cell member => (leftInside cell member).2.1) region regionOrdered
        (Basic.le_refl _) (Basic.le_refl _))
  rw [firstReading, lastReading, ← sum_sub]
  exact (abs_sum (fun first => row firstRead first - row lastRead first) left).trans
    ((sum_le _ _ left rowBound).trans_eq
      ((sum_mul_right Interval.signedLength error left).trans (congrArg (· * error) lengths)))

/-- Compare two independently tagged chains on the same forward span.

The overlap pairing uses each original chain's tags and exact interval
weights. Only tag pairs with positive overlap need a local error bound.
-/
public theorem Chain.taggedReading_sub_le {region : Interval} {left right : List Interval}
    (source : Chain region.start region.finish left) (target : Chain region.start region.finish right)
    (ordered : region.start ≤ region.finish)
    (leftInside : ∀ cell ∈ left, region.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ region.finish)
    (rightInside : ∀ cell ∈ right, region.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ region.finish)
    (read : Rational → Rational) {error : Rational}
    (localBound : ∀ first ∈ left, ∀ last ∈ right, 0 < first.overlap last →
      Fraction.abs (read first.start - read last.start) ≤ error) :
    Fraction.abs (taggedReading left read - taggedReading right read) ≤ region.signedLength * error := by
  have unclipped : region.clippedReading right read = taggedReading right read := by
    unfold clippedReading taggedReading
    apply sum_congr
    intro cell belongs
    have inside := rightInside cell belongs
    rw [overlap_eq_clampedLength region cell ordered inside.2.1]
    exact congrArg (· * read cell.start) (region.clamp_child_length cell inside.1 inside.2.1 inside.2.2)
  have clipped := source.tagged_clipped_reading_le target ordered leftInside
    (fun cell belongs => (rightInside cell belongs).2.1) (Basic.le_refl _) (Basic.le_refl _) read localBound
  rwa [unclipped] at clipped

/-- A half-open interval charges a retained endpoint to its actual starting occurrence. -/
private def endpointLength (endpoint : Rational) (cell : Interval) : Rational :=
  if cell.start ≤ endpoint ∧ endpoint < cell.finish then cell.signedLength else 0

/-- The marked endpoint weight is nonnegative on each ordered cell. -/
private theorem endpointLength_nonnegative (endpoint : Rational) (cell : Interval)
    (ordered : cell.start ≤ cell.finish) : 0 ≤ endpointLength endpoint cell := by
  unfold endpointLength
  split
  · exact Arithmetic.sub_nonneg_direct ordered
  · exact Basic.le_refl _

/-- A half-open endpoint meets at most one original positive-length occurrence. -/
private theorem Chain.endpointLength_le {start finish : Rational} {cells : List Interval}
    (chain : Chain start finish cells) (endpoint width : Rational) (widthNonnegative : 0 ≤ width)
    (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish)
    (small : ∀ cell ∈ cells, cell.signedLength ≤ width) :
    (cells.map (endpointLength endpoint)).sum ≤ width := by
  induction chain with
  | nil point => exact widthNonnegative
  | @cons start middle finish tail rest ih =>
    let head : Interval := ⟨start, middle⟩
    have tailOrdered : ∀ cell ∈ tail, cell.start ≤ cell.finish :=
      fun cell member => ordered cell (List.mem_cons_of_mem head member)
    have tailSmall : ∀ cell ∈ tail, cell.signedLength ≤ width :=
      fun cell member => small cell (List.mem_cons_of_mem head member)
    change endpointLength endpoint head + (tail.map (endpointLength endpoint)).sum ≤ width
    by_cases hits : head.start ≤ endpoint ∧ endpoint < head.finish
    · have remaining (cell : Interval) (member : cell ∈ tail) : endpointLength endpoint cell = 0 := by
        have startBound := rest.start_le_of_ordered tailOrdered cell member
        exact ite_eq_right (fun marked => hits.2.not_ge (startBound.trans marked.1))
      have zero := (sum_congr _ (fun _ => (0 : Rational)) tail remaining).trans (sum_zero tail)
      have headMark : endpointLength endpoint head = head.signedLength := ite_eq_left hits
      have addZero : head.signedLength + 0 = head.signedLength := by ring1
      rw [headMark, zero, addZero]
      exact small head List.mem_cons_self
    · have headMark : endpointLength endpoint head = 0 := ite_eq_right hits
      rw [headMark, Purelib.Data.Rat.Fraction.Field.zero_add]
      exact ih tailOrdered tailSmall

/-- Use the actual low tag to select a cell's whole original signed length. -/
private def maskedLength (region cell : Interval) : Rational :=
  if region.start ≤ cell.start ∧ cell.start ≤ region.finish then cell.signedLength else 0

/-- Away from the two half-open endpoint cells, clipped and low-tag lengths are exactly equal. -/
private theorem maskedLength_eq_overlap (region cell : Interval)
    (regionOrdered : region.start ≤ region.finish) (ordered : cell.start ≤ cell.finish)
    (leftClear : ¬ (cell.start ≤ region.start ∧ region.start < cell.finish))
    (rightClear : ¬ (cell.start ≤ region.finish ∧ region.finish < cell.finish)) :
    maskedLength region cell = region.overlap cell := by
  by_cases proper : cell.start < cell.finish
  · by_cases before : cell.finish ≤ region.start
    · have inactive : ¬ (region.start ≤ cell.start ∧ cell.start ≤ region.finish) :=
        fun included => (proper.trans_le before).not_ge included.1
      rw [maskedLength, ite_eq_right inactive, overlap_eq_clampedLength region cell regionOrdered ordered]
      exact (region.clamp_child_before cell regionOrdered ordered before).symm
    by_cases after : region.finish < cell.start
    · have inactive : ¬ (region.start ≤ cell.start ∧ cell.start ≤ region.finish) :=
        fun included => after.not_ge included.2
      rw [maskedLength, ite_eq_right inactive, overlap_eq_clampedLength region cell regionOrdered ordered]
      exact (region.clamp_child_after cell regionOrdered ordered after.le).symm
    have lowInside : region.start ≤ cell.start := by
      apply Arithmetic.le_of_not_gt_direct
      intro below
      exact leftClear ⟨below.le, Arithmetic.lt_of_not_ge_direct before⟩
    have highStart : cell.start ≤ region.finish := Arithmetic.le_of_not_gt_direct after
    have highInside : cell.finish ≤ region.finish :=
      Arithmetic.le_of_not_gt_direct (fun above => rightClear ⟨highStart, above⟩)
    rw [maskedLength, ite_eq_left ⟨lowInside, highStart⟩, overlap_eq_clampedLength region cell regionOrdered ordered]
    exact (region.clamp_child_length cell lowInside ordered highInside).symm
  · have equal := Basic.le_antisymm _ _ ordered (Arithmetic.le_of_not_gt_direct proper)
    have cellZero : cell.signedLength = 0 := by unfold signedLength; rw [equal]; ring1
    have overlapZero : region.overlap cell = 0 := by
      have upper := overlap_le_length cell region ordered
      rw [cellZero] at upper
      exact (overlap_comm region cell).trans (Basic.le_antisymm _ _ upper (overlap_nonnegative cell region))
    unfold maskedLength
    rw [cellZero, overlapZero]
    split <;> rfl

/-- Either endpoint can charge a change from clipped length to the original low-tag mask. -/
private theorem abs_maskedLength_sub_overlap_le (region cell : Interval)
    (regionOrdered : region.start ≤ region.finish) (ordered : cell.start ≤ cell.finish) :
    Fraction.abs (maskedLength region cell - region.overlap cell) ≤
      endpointLength region.start cell + endpointLength region.finish cell := by
  have widthNonnegative := Arithmetic.sub_nonneg_direct ordered
  have overlapBounds : 0 ≤ region.overlap cell ∧ region.overlap cell ≤ cell.signedLength :=
    ⟨overlap_nonnegative _ _, (overlap_comm region cell).trans_le (overlap_le_length cell region ordered)⟩
  have maskedBounds : 0 ≤ maskedLength region cell ∧ maskedLength region cell ≤ cell.signedLength := by
    unfold maskedLength
    split
    · exact ⟨widthNonnegative, Basic.le_refl _⟩
    · exact ⟨Basic.le_refl _, widthNonnegative⟩
  have difference : Fraction.abs (maskedLength region cell - region.overlap cell) ≤ cell.signedLength := by
    change max (maskedLength region cell - region.overlap cell) (-(maskedLength region cell - region.overlap cell)) ≤ _
    have signed : -(maskedLength region cell - region.overlap cell) = region.overlap cell - maskedLength region cell :=
      by ring1
    have zero : cell.signedLength - 0 = cell.signedLength := by ring1
    rw [signed, ← zero]
    exact Basic.max_le (Arithmetic.sub_le_sub_direct maskedBounds.2 overlapBounds.1)
      (Arithmetic.sub_le_sub_direct overlapBounds.2 maskedBounds.1)
  by_cases left : cell.start ≤ region.start ∧ region.start < cell.finish
  · have last := endpointLength_nonnegative region.finish cell ordered
    change _ ≤ (if cell.start ≤ region.start ∧ region.start < cell.finish then cell.signedLength else 0) + _
    rw [ite_eq_left left]
    have addZero : cell.signedLength + 0 = cell.signedLength := by ring1
    exact difference.trans (addZero.symm.trans_le (Arithmetic.add_le_add_direct (Basic.le_refl _) last))
  by_cases right : cell.start ≤ region.finish ∧ region.finish < cell.finish
  · have first := endpointLength_nonnegative region.start cell ordered
    change _ ≤ _ + (if cell.start ≤ region.finish ∧ region.finish < cell.finish then cell.signedLength else 0)
    rw [ite_eq_left right]
    exact difference.trans ((Purelib.Data.Rat.Fraction.Field.zero_add _).symm.trans_le
      (Arithmetic.add_le_add_direct first (Basic.le_refl _)))
  · rw [maskedLength_eq_overlap region cell regionOrdered ordered left right]
    unfold endpointLength
    rw [ite_eq_right left, ite_eq_right right]
    have zero : region.overlap cell - region.overlap cell = 0 := by ring1
    rw [zero]
    decide

/-- An original closed interval mask differs from the exactly clipped reading by at most two cell widths.

The tag is the original starting endpoint of each cell. The two boundary
endpoints charge half-open cells, including a tag at the finishing endpoint
of the closed region. All other cells retain exactly their clipped weight.
-/
public theorem Chain.tagged_mask_clipped_le {ambient region : Interval} {cells : List Interval}
    (target : Chain ambient.start ambient.finish cells) (regionOrdered : region.start ≤ region.finish)
    (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish)
    (read : Rational → Rational) {width ceiling : Rational} (widthNonnegative : 0 ≤ width)
    (ceilingNonnegative : 0 ≤ ceiling) (small : ∀ cell ∈ cells, cell.signedLength ≤ width)
    (bounded : ∀ cell ∈ cells, Fraction.abs (read cell.start) ≤ ceiling) :
    Fraction.abs (taggedReading cells (fun tag =>
      if region.start ≤ tag ∧ tag ≤ region.finish then read tag else 0) - region.clippedReading cells read) ≤
        (width + width) * ceiling := by
  let clipped (cell : Interval) := region.overlap cell * read cell.start
  let masked (cell : Interval) := cell.signedLength *
    (if region.start ≤ cell.start ∧ cell.start ≤ region.finish then read cell.start else 0)
  let left := endpointLength region.start
  let right := endpointLength region.finish
  have each (cell : Interval) (member : cell ∈ cells) :
      Fraction.abs (masked cell - clipped cell) ≤ (left cell + right cell) * ceiling := by
    have factored : masked cell - clipped cell =
        (maskedLength region cell - region.overlap cell) * read cell.start := by
      unfold masked clipped maskedLength
      split <;> ring1
    rw [factored, abs_mul_direct]
    exact Arithmetic.mul_le_mul_direct (abs_maskedLength_sub_overlap_le region cell regionOrdered (ordered cell member))
      (bounded cell member) (Arithmetic.abs_nonneg_direct _) (Arithmetic.add_le_add_direct
        (endpointLength_nonnegative region.start cell (ordered cell member))
        (endpointLength_nonnegative region.finish cell (ordered cell member)))
  change Fraction.abs ((cells.map masked).sum - (cells.map clipped).sum) ≤ _
  rw [← sum_sub]
  refine (abs_sum (fun cell => masked cell - clipped cell) cells).trans ((sum_le _ _ cells each).trans ?_)
  rw [sum_mul_right, sum_add]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.add_le_add_direct (target.endpointLength_le region.start width widthNonnegative ordered small)
      (target.endpointLength_le region.finish width widthNonnegative ordered small)) ceilingNonnegative

end Purelib.Integration.Partition.Interval
