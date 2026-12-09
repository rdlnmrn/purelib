module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mask
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary.Signed
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! # Signed point masks of an original tagged mesh -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum coordinateSum_eq_sum coordinateSum_map_eq_sumFin)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Bounds.Abs (abs_of_nonnegative abs_add_le_direct abs_neg_direct abs_mul_direct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List

/-- Sum the signed membership of the original cell occurrences at one physical tag. -/
@[expose] def signedMembership {count : Nat} (active : Fin count → Canonical → Prop)
    [∀ cell tag, Decidable (active cell tag)] (sign : Fin count → Rational) (tag : Canonical) : Rational :=
  sumFin fun cell => if active cell tag then sign cell else 0

/-- A tag selected by one original cell has the sign of that occurrence. -/
theorem signedMembership_single {count : Nat} (active : Fin count → Canonical → Prop)
    [∀ cell tag, Decidable (active cell tag)] (sign : Fin count → Rational) (tag : Canonical) (kept : Fin count)
    (membership : ∀ cell, active cell tag ↔ cell = kept) :
    signedMembership active sign tag = sign kept := by
  calc
    _ = sumFin (fun cell => if cell = kept then sign cell else 0) := by
      apply sumFin_congr
      intro cell
      by_cases selected : cell = kept
      · rw [ite_eq_left ((membership cell).mpr selected), ite_eq_left selected]
      · rw [ite_eq_right (fun accepted => selected ((membership cell).mp accepted)), ite_eq_right selected]
    _ = _ := sumFin_ite_eq kept sign

/-- A tag excluded by every original cell has zero signed membership. -/
theorem signedMembership_empty {count : Nat} (active : Fin count → Canonical → Prop)
    [∀ cell tag, Decidable (active cell tag)] (sign : Fin count → Rational) (tag : Canonical)
    (excluded : ∀ cell, ¬ active cell tag) : signedMembership active sign tag = 0 := by
  exact (sumFin_congr fun cell => ite_eq_right (excluded cell)).trans sumFin_zero

/-- Scale the cached density of the same sampled leaf by its tag coefficient. -/
private def scaleSample {density : Canonical → Rational}
    (factor : Canonical → Rational) (sample : Sample density) :
    Sample (fun tag => factor tag * density tag) :=
  ⟨sample.box, sample.tag, sample.weight, sample.weight_eq, factor sample.tag.point * sample.value,
    congrArg (fun value => factor sample.tag.point * value) sample.value_eq⟩

/-- Scaling the samples keeps the original mesh spine and prescribed point source. -/
private theorem scale_samples {box : Box} (mesh : Mesh box)
    (density factor : Canonical → Rational) :
    (mesh.samples density).map (scaleSample factor) = mesh.samples (fun tag => factor tag * density tag) := by
  induction mesh with
  | leaf tag => rfl
  | vertical _ _ left right leftIH rightIH =>
      change ((left.samples density ++ right.samples density).map (scaleSample factor)) = _
      rw [Map.map_append, leftIH, rightIH]
      rfl
  | horizontal _ _ lower upper lowerIH upperIH =>
      change ((lower.samples density ++ upper.samples density).map (scaleSample factor)) = _
      rw [Map.map_append, lowerIH, upperIH]
      rfl

/-- The multiplier is evaluated once at each retained original tag. -/
private def scaleObservation {box : Box} {mesh : Mesh box} {density : Canonical → Rational}
    (original : Observation mesh density) (factor : Canonical → Rational) :
    Observation mesh (fun tag => factor tag * density tag) :=
  let samples := original.samples.map (scaleSample factor)
  ⟨samples, (congrArg (List.map (scaleSample factor)) original.samples_eq).trans
    (scale_samples mesh density factor), (samples.map Sample.weighted).sum, rfl⟩

/-- Read the scaled total on the original bounded indices of the physical sample word. -/
private theorem scaleObservation_total {box : Box} {mesh : Mesh box} {density : Canonical → Rational}
    (original : Observation mesh density) (factor : Canonical → Rational) :
    (scaleObservation original factor).total = sumFin (fun index : Fin original.samples.length =>
      let sample := original.samples.get index
      factor sample.tag.point * sample.weighted) := by
  let entry := fun sample : Sample density => factor sample.tag.point * sample.weighted
  change ((original.samples.map (scaleSample factor)).map Sample.weighted).sum = _
  rw [Map.map_map]
  calc
    _ = (original.samples.map entry).sum :=
      Rat.Linear.sum_congr _ _ _ (fun sample _ => by
        change (factor sample.tag.point * sample.value) * sample.weight =
          factor sample.tag.point * (sample.value * sample.weight)
        ring1)
    _ = coordinateSum (original.samples.map entry) := (coordinateSum_eq_sum _).symm
    _ = _ := coordinateSum_map_eq_sumFin original.samples entry

/-- The cached point mask agrees with the same saved samples scaled by its indicator. -/
private theorem mask_eq_scaleObservation {box : Box} {mesh : Mesh box} {density : Canonical → Rational}
    (original : Observation mesh density) (inside : Canonical → Prop) [∀ tag, Decidable (inside tag)] :
    (original.mask inside).total =
      (scaleObservation original (fun tag => if inside tag then 1 else 0)).total := by
  rw [Observation.total_reading, Observation.total_reading]
  have pointwise (tag : Canonical) : (if inside tag then density tag else 0) =
      (if inside tag then (1 : Rational) else 0) * density tag := by
    by_cases member : inside tag
    · rw [ite_eq_left member, ite_eq_left member]
      ring1
    · rw [ite_eq_right member, ite_eq_right member]
      ring1
  clear original
  induction mesh with
  | leaf tag =>
      exact congrArg (fun value : Rational => value * Box.Content.boxContent _) (pointwise tag.point)
  | vertical _ _ left right leftIH rightIH =>
      change left.reading _ + right.reading _ = left.reading _ + right.reading _
      rw [leftIH, rightIH]
  | horizontal _ _ lower upper lowerIH upperIH =>
      change lower.reading _ + upper.reading _ = lower.reading _ + upper.reading _
      rw [lowerIH, upperIH]

/-- Read a signed point mask on the original bounded indices of an observation.

The selected samples retain the same cached density values and leaf content.
Every other original occurrence contributes zero at its own index.
-/
theorem Observation.signedMask_total {box : Box} {mesh : Mesh box}
    {density : Canonical → Rational} (original : Observation mesh density) (active : Canonical → Prop)
    [∀ tag, Decidable (active tag)] (sign : Rational) :
    sign * (original.mask active).total = sumFin (fun index : Fin original.samples.length =>
      let sample := original.samples.get index
      (if active sample.tag.point then sign else 0) * sample.weighted) := by
  rw [mask_eq_scaleObservation, scaleObservation_total, ← sumFin_mul_left]
  apply sumFin_congr
  intro index
  let sample := original.samples.get index
  change sign * ((if active sample.tag.point then 1 else 0) * sample.weighted) =
    (if active sample.tag.point then sign else 0) * sample.weighted
  by_cases member : active sample.tag.point
  · rw [ite_eq_left member, ite_eq_left member]
    ring1
  · rw [ite_eq_right member, ite_eq_right member]
    ring1

/-- Sum the original signed cell readings on their common physical sample word.

Each cell uses the same retained physical density, weights and tags with its
own exact membership test. At every original occurrence the combined factor
is the signed multiplicity of that tag.
-/
theorem Observation.signedMasks_total {count : Nat} {box : Box} {mesh : Mesh box}
    {density : Canonical → Rational} (original : Observation mesh density)
    (active : Fin count → Canonical → Prop) [∀ cell tag, Decidable (active cell tag)] (sign : Fin count → Rational) :
    sumFin (fun cell => sign cell * (original.mask (active cell)).total) =
      sumFin (fun index : Fin original.samples.length =>
        let sample := original.samples.get index
        signedMembership active sign sample.tag.point * sample.weighted) := by
  let entry := fun (cell : Fin count) (index : Fin original.samples.length) =>
    let sample := original.samples.get index
    (if active cell sample.tag.point then sign cell else 0) * sample.weighted
  calc
    _ = sumFin (fun cell => sumFin (entry cell)) := by
      exact sumFin_congr (fun cell => original.signedMask_total (active cell) (sign cell))
    _ = sumFin (fun index => sumFin (fun cell => entry cell index)) := sumFin_swap entry
    _ = _ := sumFin_congr (fun index => sumFin_mul_right _ _)

/-- A coefficient that vanishes off a physical cover bounds the whole signed reading.

The coefficients are applied to the same saved densities and leaf contents.
Only the content of the enlarged cover and the weighted coefficient bound
enter the result.
-/
private theorem Observation.scaleObservation_cover_bounds {box : Box} {mesh : Mesh box}
    {density : Canonical → Rational} (original : Observation mesh density) (factor : Canonical → Rational)
    (cover : List Box) {margin ceiling : Rational} (marginNonnegative : 0 ≤ margin)
    (ceilingNonnegative : 0 ≤ ceiling) (fine : mesh.Fine (margin ^ 2))
    (clear : ∀ sample ∈ original.samples, meetsCover sample.box cover = false → factor sample.tag.point = 0)
    (bounded : ∀ sample ∈ original.samples, meetsCover sample.box cover = true →
      -ceiling ≤ factor sample.tag.point * sample.value ∧ factor sample.tag.point * sample.value ≤ ceiling) :
    let allowance := (cover.map fun candidate => Box.Content.boxContent
      (candidate.enlarge margin marginNonnegative)).sum * ceiling;
    -allowance ≤ (scaleObservation original factor).total ∧
      (scaleObservation original factor).total ≤ allowance := by
  let adjusted := scaleObservation original factor
  have selected := adjusted.boundarySamples_weighted_cover_bounds cover marginNonnegative
    ceilingNonnegative fine (by
      intro sample member
      have both := Filter.mem_filter.mp member
      rcases Map.mem_map.mp both.1 with ⟨before, saved, equal⟩
      cases equal
      exact bounded before saved both.2)
  have vanished : (((adjusted.partitionCover id cover).2).map Sample.weighted).sum = 0 := by
    rw [adjusted.partitionCover_original]
    change (((adjusted.samples.filter fun sample => !meetsCover sample.box cover).map
      Sample.weighted).sum) = 0
    calc
      _ = ((adjusted.samples.filter fun sample => !meetsCover sample.box cover).map
          (fun _ => (0 : Rational))).sum := by
        apply Rat.Linear.sum_congr
        intro sample member
        have both := Filter.mem_filter.mp member
        rcases Map.mem_map.mp both.1 with ⟨before, saved, equal⟩
        cases equal
        have apart : meetsCover before.box cover = false := by
          have accepted := both.2
          change (!meetsCover before.box cover) = true at accepted
          cases checked : meetsCover before.box cover
          · rfl
          · rw [checked] at accepted
            exact Bool.noConfusion accepted
        change factor before.tag.point * before.value * before.weight = 0
        rw [clear before saved apart]
        ring1
      _ = 0 := Rat.Linear.sum_zero _
  have total := adjusted.partitionCover_total id cover
  dsimp only at total
  rw [vanished, add_zero, adjusted.partitionCover_original] at total
  dsimp only
  rw [← total]
  exact selected

/-- A signed membership discrepancy is supported on the original boundary-cover word.

The independent reference uses its own point test on the same physical
observation. On all clear leaves the original cell masks have its signed
multiplicity. The remaining signed discrepancy is paid by the enlarged
content of the supplied physical boundary cover and a density bound at its
selected tags.
-/
theorem Observation.signedMasks_reference_bounds {count : Nat} {box : Box} {mesh : Mesh box}
    {density : Canonical → Rational} (original : Observation mesh density)
    (active : Fin count → Canonical → Prop) [∀ cell tag, Decidable (active cell tag)] (sign : Fin count → Rational)
    (inside : Canonical → Prop) [∀ tag, Decidable (inside tag)] (cover : List Box)
    {margin ceiling : Rational} (marginNonnegative : 0 ≤ margin) (ceilingNonnegative : 0 ≤ ceiling)
    (fine : mesh.Fine (margin ^ 2))
    (clear : ∀ sample ∈ original.samples, meetsCover sample.box cover = false →
      signedMembership active sign sample.tag.point = if inside sample.tag.point then 1 else 0)
    (bounded : ∀ sample ∈ original.samples, meetsCover sample.box cover = true →
      let discrepancy := (signedMembership active sign sample.tag.point -
        (if inside sample.tag.point then 1 else 0)) * sample.value;
      -ceiling ≤ discrepancy ∧ discrepancy ≤ ceiling) :
    let difference := sumFin (fun cell =>
      sign cell * (original.mask (active cell)).total) - (original.mask inside).total;
    let allowance := (cover.map fun candidate => Box.Content.boxContent
      (candidate.enlarge margin marginNonnegative)).sum * ceiling;
    -allowance ≤ difference ∧ difference ≤ allowance := by
  let indicator := fun tag => if inside tag then (1 : Rational) else 0
  let factor := fun tag => signedMembership active sign tag - indicator tag
  have discrepancy : sumFin (fun cell => sign cell *
      (original.mask (active cell)).total) -
        (original.mask inside).total = (scaleObservation original factor).total := by
    rw [Observation.signedMasks_total, mask_eq_scaleObservation, scaleObservation_total, ← sumFin_sub]
    rw [scaleObservation_total]
    apply sumFin_congr
    intro index
    let sample := original.samples.get index
    change signedMembership active sign sample.tag.point * sample.weighted -
      indicator sample.tag.point * sample.weighted = factor sample.tag.point * sample.weighted
    change _ = (signedMembership active sign sample.tag.point -
      indicator sample.tag.point) * sample.weighted
    ring1
  rw [discrepancy]
  exact original.scaleObservation_cover_bounds factor cover marginNonnegative ceilingNonnegative fine
    (fun sample member offCover => by
      change signedMembership active sign sample.tag.point - indicator sample.tag.point = 0
      rw [clear sample member offCover]
      change indicator sample.tag.point - indicator sample.tag.point = 0
      ring1) bounded

/-- Compare the signed readings of two original mask families on one physical observation.

Each mask is tested at the same saved tags using its own occurrence indices.
The signed multiplicities agree on clear leaves and the weighted difference
on the other leaves is charged to the enlarged cover.
-/
theorem Observation.signedMasks_compare_bounds {leftCount rightCount : Nat} {box : Box} {mesh : Mesh box}
    {density : Canonical → Rational} (original : Observation mesh density)
    (left : Fin leftCount → Canonical → Prop) [∀ cell tag, Decidable (left cell tag)]
    (leftSign : Fin leftCount → Rational)
    (right : Fin rightCount → Canonical → Prop) [∀ cell tag, Decidable (right cell tag)]
    (rightSign : Fin rightCount → Rational)
    (cover : List Box) {margin ceiling : Rational} (marginNonnegative : 0 ≤ margin)
    (ceilingNonnegative : 0 ≤ ceiling) (fine : mesh.Fine (margin ^ 2))
    (clear : ∀ sample ∈ original.samples, meetsCover sample.box cover = false →
      signedMembership left leftSign sample.tag.point = signedMembership right rightSign sample.tag.point)
    (bounded : ∀ sample ∈ original.samples, meetsCover sample.box cover = true →
      let discrepancy := (signedMembership left leftSign sample.tag.point -
        signedMembership right rightSign sample.tag.point) * sample.value;
      -ceiling ≤ discrepancy ∧ discrepancy ≤ ceiling) :
    let difference := sumFin (fun cell => leftSign cell * (original.mask (left cell)).total) -
      sumFin (fun cell => rightSign cell * (original.mask (right cell)).total);
    let allowance := (cover.map fun candidate => Box.Content.boxContent
      (candidate.enlarge margin marginNonnegative)).sum * ceiling;
    -allowance ≤ difference ∧ difference ≤ allowance := by
  let factor := fun tag => signedMembership left leftSign tag - signedMembership right rightSign tag
  have discrepancy : sumFin (fun cell => leftSign cell * (original.mask (left cell)).total) -
      sumFin (fun cell => rightSign cell * (original.mask (right cell)).total) =
        (scaleObservation original factor).total := by
    rw [original.signedMasks_total left leftSign, original.signedMasks_total right rightSign, ← sumFin_sub,
      scaleObservation_total]
    apply sumFin_congr
    intro index
    let sample := original.samples.get index
    change signedMembership left leftSign sample.tag.point * sample.weighted -
      signedMembership right rightSign sample.tag.point * sample.weighted =
        (signedMembership left leftSign sample.tag.point - signedMembership right rightSign sample.tag.point) *
          sample.weighted
    ring1
  dsimp only
  rw [discrepancy]
  exact original.scaleObservation_cover_bounds factor cover marginNonnegative ceilingNonnegative fine
    (fun sample member offCover => by
      change signedMembership left leftSign sample.tag.point - signedMembership right rightSign sample.tag.point = 0
      rw [clear sample member offCover]
      ring1) bounded

/-- Observe a signed cell family at the saved physical density and mesh.

The transformed samples retain the original tags and weights. Their
coefficient is the original family's signed count at each tag.
-/
def Observation.signedMasks {count : Nat} {box : Box} {mesh : Mesh box}
    {density : Canonical → Rational} (original : Observation mesh density)
    (active : Fin count → Canonical → Prop) [∀ cell tag, Decidable (active cell tag)]
    (sign : Fin count → Rational) :
    Observation mesh (fun tag => signedMembership active sign tag * density tag) :=
  scaleObservation original (signedMembership active sign)

/-- The observed total is the signed sum of the original separately masked cells. -/
theorem Observation.signedMasks_reading {count : Nat} {box : Box} {mesh : Mesh box}
    {density : Canonical → Rational} (original : Observation mesh density)
    (active : Fin count → Canonical → Prop) [∀ cell tag, Decidable (active cell tag)]
    (sign : Fin count → Rational) :
    (original.signedMasks active sign).total =
      sumFin (fun cell => sign cell * (original.mask (active cell)).total) :=
  (scaleObservation_total original _).trans (original.signedMasks_total active sign).symm

/-- Signed multiplicity one on the actual saved tags preserves their same total. -/
theorem Observation.signedMasks_total_of_count_one {count : Nat} {box : Box} {mesh : Mesh box}
    {density : Canonical → Rational} (original : Observation mesh density)
    (active : Fin count → Canonical → Prop) [∀ cell tag, Decidable (active cell tag)]
    (sign : Fin count → Rational)
    (multiplicity : ∀ sample ∈ original.samples, signedMembership active sign sample.tag.point = 1) :
    (original.signedMasks active sign).total = original.total := by
  change (scaleObservation original (signedMembership active sign)).total = original.total
  rw [scaleObservation_total, original.total_eq, ← coordinateSum_eq_sum,
    coordinateSum_map_eq_sumFin]
  apply sumFin_congr
  intro index
  let sample := original.samples.get index
  change signedMembership active sign sample.tag.point * sample.weighted = sample.weighted
  rw [multiplicity sample (List.getElem_mem index.isLt), Fraction.Field.one_mul]

section

variable
  {leftCount rightCount : Nat} {box : Box} {mesh : Mesh box} {density : Canonical → Rational}

set_option genInjectivity false in
/-- The two observation words and signed discrepancy paid by one actual physical cover. -/
structure SignedMaskComparison (original : Observation mesh density)
    (left : Fin leftCount → Canonical → Prop) [∀ cell tag, Decidable (left cell tag)]
    (leftSign : Fin leftCount → Rational)
    (right : Fin rightCount → Canonical → Prop) [∀ cell tag, Decidable (right cell tag)]
    (rightSign : Fin rightCount → Rational)
    (cover : List Box) {margin : Rational} (marginNonnegative : 0 ≤ margin) (ceiling : Rational) where
  /-- The retained left signed-mask observation. -/
  first : Observation mesh (fun tag => signedMembership left leftSign tag * density tag)
  /-- The left observation equals the original left signed-mask observation. -/
  first_eq : first = original.signedMasks left leftSign
  /-- The retained right signed-mask observation. -/
  last : Observation mesh (fun tag => signedMembership right rightSign tag * density tag)
  /-- The right observation equals the original right signed-mask observation. -/
  last_eq : last = original.signedMasks right rightSign
  /-- The enlarged-cover discrepancy allowance paid by the physical cover. -/
  allowance : Rational
  /-- The allowance equals the enlarged cover content times the discrepancy ceiling. -/
  allowance_eq : allowance = (cover.map fun candidate => Box.Content.boxContent
    (candidate.enlarge margin marginNonnegative)).sum * ceiling
  /-- The difference of saved totals is bounded below by the negated allowance. -/
  lower_bound : -allowance ≤ first.total - last.total
  /-- The difference of saved totals is bounded above by the allowance. -/
  upper_bound : first.total - last.total ≤ allowance

end

/-- Retain both original signed cell observations with their common physical cover payment.

The mesh and density observation are shared inputs. The result retains
the two resulting sample words, the exact enlarged-cover allowance and
the two signed bounds on the difference of the saved totals.
-/
def Observation.compareSignedMasks {leftCount rightCount : Nat} {box : Box} {mesh : Mesh box}
    {density : Canonical → Rational} (original : Observation mesh density)
    (left : Fin leftCount → Canonical → Prop) [∀ cell tag, Decidable (left cell tag)]
    (leftSign : Fin leftCount → Rational)
    (right : Fin rightCount → Canonical → Prop) [∀ cell tag, Decidable (right cell tag)]
    (rightSign : Fin rightCount → Rational)
    (cover : List Box) {margin ceiling : Rational} (marginNonnegative : 0 ≤ margin)
    (ceilingNonnegative : 0 ≤ ceiling) (fine : mesh.Fine (margin ^ 2))
    (clear : ∀ sample ∈ original.samples, meetsCover sample.box cover = false →
      signedMembership left leftSign sample.tag.point = signedMembership right rightSign sample.tag.point)
    (bounded : ∀ sample ∈ original.samples, meetsCover sample.box cover = true →
      let discrepancy := (signedMembership left leftSign sample.tag.point -
        signedMembership right rightSign sample.tag.point) * sample.value;
      -ceiling ≤ discrepancy ∧ discrepancy ≤ ceiling) :
    SignedMaskComparison original left leftSign right rightSign cover marginNonnegative ceiling := by
  let first := original.signedMasks left leftSign
  let last := original.signedMasks right rightSign
  let allowance := (cover.map fun candidate => Box.Content.boxContent
    (candidate.enlarge margin marginNonnegative)).sum * ceiling
  have paid : -allowance ≤ first.total - last.total ∧ first.total - last.total ≤ allowance := by
    rw [original.signedMasks_reading left leftSign, original.signedMasks_reading right rightSign]
    exact original.signedMasks_compare_bounds left leftSign right rightSign cover
      marginNonnegative ceilingNonnegative fine clear bounded
  exact ⟨first, rfl, last, rfl, allowance, rfl, paid.1, paid.2⟩

/-- Bound the magnitude of the original rational signed index sum by its coefficient magnitudes. -/
private theorem abs_sumFin_le {count : Nat} (values : Fin count → Rational) :
    Fraction.abs (sumFin values) ≤ sumFin (fun index => Fraction.abs (values index)) := by
  induction count with
  | zero =>
      change Fraction.abs 0 ≤ 0
      decide +kernel
  | succ count smaller =>
      rw [sumFin_succ, sumFin_succ]
      exact (abs_add_le_direct _ _).trans
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (smaller _))

/-- Every saved signed multiplicity is bounded by the magnitudes of its original signs. -/
theorem abs_signedMembership_le {count : Nat} (active : Fin count → Canonical → Prop)
    [∀ index tag, Decidable (active index tag)] (sign : Fin count → Rational) (tag : Canonical) :
    Fraction.abs (signedMembership active sign tag) ≤ sumFin (fun index => Fraction.abs (sign index)) := by
  apply (abs_sumFin_le (fun index => if active index tag then sign index else 0)).trans
  apply sumFin_le
  intro index
  by_cases accepted : active index tag
  · rw [ite_eq_left accepted]
  · rw [ite_eq_right accepted, abs_of_nonnegative (Basic.le_refl 0)]
    exact Arithmetic.abs_nonneg_direct _

/-- The combined original sign magnitudes price one bounded density value in the two layouts. -/
@[expose] def signedMaskCeiling {leftCount rightCount : Nat} (leftSign : Fin leftCount → Rational)
    (rightSign : Fin rightCount → Rational) (densityBound : Rational) : Rational :=
  (sumFin (fun index => Fraction.abs (leftSign index)) + sumFin (fun index => Fraction.abs (rightSign index))) *
    densityBound

/-- The total magnitude of each original finite signed word is nonnegative. -/
private theorem signSums_nonnegative {leftCount rightCount : Nat} (leftSign : Fin leftCount → Rational)
    (rightSign : Fin rightCount → Rational) :
    0 ≤ sumFin (fun index => Fraction.abs (leftSign index)) + sumFin (fun index => Fraction.abs (rightSign index)) := by
  have nonnegative {count : Nat} (sign : Fin count → Rational) :
      0 ≤ sumFin (fun index => Fraction.abs (sign index)) := by
    have point : sumFin (fun _ : Fin count => (0 : Rational)) ≤ sumFin (fun index => Fraction.abs (sign index)) :=
      sumFin_le (fun index => Arithmetic.abs_nonneg_direct (sign index))
    rw [sumFin_zero] at point
    exact point
  rw [show (0 : Rational) = 0 + 0 by decide +kernel]
  exact Arithmetic.add_le_add_direct (nonnegative leftSign) (nonnegative rightSign)

/-- Nonnegative physical density bounds give a nonnegative combined signed-mask ceiling. -/
theorem signedMaskCeiling_nonnegative {leftCount rightCount : Nat} (leftSign : Fin leftCount → Rational)
    (rightSign : Fin rightCount → Rational) {densityBound : Rational} (nonnegative : 0 ≤ densityBound) :
    0 ≤ signedMaskCeiling leftSign rightSign densityBound :=
  Arithmetic.mul_nonneg_direct (signSums_nonnegative leftSign rightSign) nonnegative

/-- Compare two certified layouts of one oriented physical region on their shared observation.

Each independently supplied clear-tag identification reads the same
original region predicate. Near either layout's boundary, the original
finite sign sums and the physical density ceiling bound the unresolved
weighted discrepancy. The paid result keeps both signed observations and
the exact enlargement of the supplied joint boundary cover.
-/
def Observation.compareSignedMasksOfReference {leftCount rightCount : Nat} {box : Box} {mesh : Mesh box}
    {density : Canonical → Rational} (original : Observation mesh density)
    (inside : Canonical → Prop) [∀ tag, Decidable (inside tag)]
    (left : Fin leftCount → Canonical → Prop) [∀ cell tag, Decidable (left cell tag)]
    (leftSign : Fin leftCount → Rational)
    (right : Fin rightCount → Canonical → Prop) [∀ cell tag, Decidable (right cell tag)]
    (rightSign : Fin rightCount → Rational)
    (cover : List Box) {margin densityBound : Rational} (marginNonnegative : 0 ≤ margin)
    (densityNonnegative : 0 ≤ densityBound) (fine : mesh.Fine (margin ^ 2))
    (leftClear : ∀ sample ∈ original.samples, meetsCover sample.box cover = false →
      signedMembership left leftSign sample.tag.point = if inside sample.tag.point then 1 else 0)
    (rightClear : ∀ sample ∈ original.samples, meetsCover sample.box cover = false →
      signedMembership right rightSign sample.tag.point = if inside sample.tag.point then 1 else 0)
    (densityPaid : ∀ sample ∈ original.samples, meetsCover sample.box cover = true →
      Fraction.abs sample.value ≤ densityBound) :
    SignedMaskComparison original left leftSign right rightSign cover marginNonnegative
      (signedMaskCeiling leftSign rightSign densityBound) := by
  let size := sumFin (fun index => Fraction.abs (leftSign index)) +
    sumFin (fun index => Fraction.abs (rightSign index))
  have sizeNonnegative : 0 ≤ size := signSums_nonnegative leftSign rightSign
  apply original.compareSignedMasks left leftSign right rightSign cover marginNonnegative
    (signedMaskCeiling_nonnegative leftSign rightSign densityNonnegative) fine
  · intro sample member clear
    exact (leftClear sample member clear).trans (rightClear sample member clear).symm
  · intro sample member covered
    let first := signedMembership left leftSign sample.tag.point
    let last := signedMembership right rightSign sample.tag.point
    let delta := (first - last) * sample.value
    have signs : Fraction.abs (first - last) ≤ size := by
      rw [show first - last = first + -last by ring1]
      apply (abs_add_le_direct first (-last)).trans
      rw [abs_neg_direct]
      exact Arithmetic.add_le_add_direct (abs_signedMembership_le left leftSign sample.tag.point)
        (abs_signedMembership_le right rightSign sample.tag.point)
    have paid : Fraction.abs delta ≤ size * densityBound := by
      change Fraction.abs ((first - last) * sample.value) ≤ _
      rw [abs_mul_direct]
      exact (Arithmetic.mul_le_mul_of_nonneg_right_direct signs (Arithmetic.abs_nonneg_direct _)).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (densityPaid sample member covered) sizeNonnegative)
    have upper : delta ≤ size * densityBound := (Basic.le_max_left _ _).trans paid
    have lower : -delta ≤ size * densityBound := (Basic.le_max_right _ _).trans paid
    refine ⟨?_, upper⟩
    have reversed := Arithmetic.neg_le_neg_direct lower
    rw [show -(-delta) = delta by ring1] at reversed
    exact reversed

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

end
