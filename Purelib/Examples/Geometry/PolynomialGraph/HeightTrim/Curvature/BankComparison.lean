module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Tagged
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.PhysicalGrid
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.Overlap
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.Sewn
-- The exact upper profile and indexed tag laws reduce their original owners.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Truncation
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.MaskedArea
-- The bank-sum proof reduces the actual single-cell construction and the period scalar.
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Sewing
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period
import Purelib.Data.List.OfFn.Basic
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.GetD
import Purelib.Data.List.Map
import Purelib.Data.List.Fold
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.List.Rat.Linear
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Partition
import Purelib.Tactic.Ring

/-! # Regroup the physical cut-tree comparison into its original strip banks -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum_map_eq_sumFin coordinateSum_eq_sum)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip
open Slabs (Sewing)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialMetric)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap
  (boxAt indices content sample targetBox)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth : Nat} (saved : Slab unit depth)
variable (proper : (1 / 2 : Rational) < saved.lower.interval.lower)

/-- An indexed Cartesian tag keeps the two original left endpoints. -/
private theorem diskPhysicalTags_start (spatial : Nat)
    (x : Fin (saved.diskPhysicalPartition proper spatial).horizontal.intervals.length)
    (y : Fin (saved.diskPhysicalPartition proper spatial).vertical.intervals.length) :
    (saved.diskPhysicalTags proper spatial).tag x.val y.val =
      ⟨((saved.diskPhysicalPartition proper spatial).horizontal.intervals.get x).start,
       ((saved.diskPhysicalPartition proper spatial).vertical.intervals.get y).start⟩ := by
  unfold diskPhysicalTags
  dsimp only
  rw [getElem?_eq_getElem _ x.val x.isLt, getElem?_eq_getElem _ y.val y.isLt]
  rfl

/-- The finite double indexed sum reads the exact same ordered horizontal and vertical words. -/
private theorem cartesianReading_product (grid : Quadrature) (spatial : Nat) :
    saved.truncationCartesianReading grid (saved.diskPhysicalPartition proper spatial)
      (saved.diskPhysicalTags proper spatial) =
      Mesh.productReading (saved.diskPhysicalIntervals spatial) (Clock.dyadic unit spatial)
        (saved.truncationCurvature grid) := by
  let target := saved.diskPhysicalPartition proper spatial
  let tags := saved.diskPhysicalTags proper spatial
  let xWord := target.horizontal.intervals
  let yWord := target.vertical.intervals
  let source := saved.truncationCurvature grid
  let value (x y : Clock) := source ⟨x.start, y.start⟩ * (x.signedLength * y.signedLength)
  have reindex (x : Fin xWord.length) :
      sumFin (fun y : Fin yWord.length => source (tags.tag x.val y.val) * Box.Content.boxContent (boxAt target x y)) =
        sumFin (fun y : Fin yWord.length => value (xWord.get x) (yWord.get y)) := by
    apply sumFin_congr
    intro y
    change source ((saved.diskPhysicalTags proper spatial).tag x.val y.val) *
      Box.Content.boxContent (boxAt target x y) = value (xWord.get x) (yWord.get y)
    rw [saved.diskPhysicalTags_start proper spatial]
    rfl
  unfold truncationCartesianReading
  change sumFin (fun x : Fin xWord.length => sumFin (fun y : Fin yWord.length =>
    source (tags.tag x.val y.val) * Box.Content.boxContent (boxAt target x y))) = _
  rw [sumFin_congr reindex]
  have flatten (x : Clock) :
      sumFin (fun y : Fin yWord.length => value x (yWord.get y)) = (yWord.map (value x)).sum :=
    ((coordinateSum_map_eq_sumFin yWord (value x)).symm).trans (coordinateSum_eq_sum _)
  rw [sumFin_congr (fun x => flatten (xWord.get x))]
  have outer := ((coordinateSum_map_eq_sumFin xWord (fun x => (yWord.map (value x)).sum)).symm).trans
    (coordinateSum_eq_sum _)
  refine outer.trans ?_
  change Mesh.productReading target.horizontal.intervals target.vertical.intervals source = _
  rw [saved.diskPhysicalPartition_horizontal proper spatial, saved.diskPhysicalPartition_vertical proper spatial]

/-- Physical strip membership agrees with the actual capped mask throughout that bank's horizontal domain. -/
private theorem diskStrip_mask (bank : Fin 2) (grid : Quadrature) (tag : Canonical)
    (belongs : (saved.diskStrip bank).horizontal.Contains tag.re)
    (ordinate : unit.Contains tag.im) :
    saved.truncationCurvature grid tag =
      if (saved.diskStrip bank).Contains ⟨tag.re, tag.im⟩ then curvatureSource grid tag else 0 := by
  have horizontal := saved.diskStrip_horizontal bank belongs
  rw [truncationCurvature, ite_eq_left horizontal.2]
  unfold maskedCurvature
  have same : (saved.diskStrip bank).Contains ⟨tag.re, tag.im⟩ ↔ fiber tag.im tag.re ≤ 1 / 2 := by
    constructor
    · intro inside
      have capped := (saved.diskStrip_covers ⟨tag.re, tag.im⟩).mpr ⟨bank, inside⟩
      exact ((trimmed_position _).mp capped.1).2
    · intro heightBound
      refine ⟨belongs, ?_, ?_⟩
      · rw [saved.diskStrip_lowerAt]
        exact ordinate.1
      · rw [saved.diskStrip_upperAt bank belongs]
        exact (profile_le_iff horizontal.1).mpr ⟨ordinate.2, heightBound⟩
  by_cases level : fiber tag.im tag.re ≤ 1 / 2
  · rw [ite_eq_left level, ite_eq_left (same.mpr level)]
  · rw [ite_eq_right level, ite_eq_right (fun inside => level (same.mp inside))]

/-- Read one actual bank mask on its physical Cartesian mesh, retaining its own lower tags. -/
public def diskBankArea (grid : Quadrature) (bank : Fin 2) (spatial : Nat) : Rational :=
  let strip := saved.diskStrip bank
  let physical := (Mesh.uniform strip.box spatial).observe (curvatureSource grid)
  (physical.mask fun tag => strip.Contains ⟨tag.re, tag.im⟩).total

/-- The horizontal bank's physical sample word is exactly its own portion of the whole capped product reading. -/
private theorem diskBankArea_eq_columns (grid : Quadrature) (bank : Fin 2) (spatial : Nat) :
    saved.diskBankArea grid bank spatial =
      Mesh.productReading (Clock.dyadic (saved.diskStrip bank).horizontal spatial) (Clock.dyadic unit spatial)
        (saved.truncationCurvature grid) := by
  unfold diskBankArea
  rw [Mesh.Observation.uniform_total_product]
  apply sum_congr
  intro x xMember
  apply sum_congr
  intro y yMember
  have xInside := (Clock.dyadic_contained (saved.diskStrip bank).horizontal spatial xMember).1
  have yInside := (Clock.dyadic_contained unit spatial yMember).1
  exact congrArg (fun result => result * (x.signedLength * y.signedLength))
    (saved.diskStrip_mask bank grid ⟨x.start, y.start⟩ xInside yInside).symm

/-- The extra horizontal word contributes precisely its original capped mask on the exterior partition. -/
public def diskCapColumnReading (grid : Quadrature) (spatial : Nat) : Rational :=
  Mesh.productReading (Clock.dyadic saved.diskComplement spatial) (Clock.dyadic unit spatial)
    (saved.truncationCurvature grid)

/-- The exact common product reading consists of both actual bank masks and the additional cap-column reading.

The original physical mask includes its closed cap. The right exterior
word may therefore keep the tag directly on that cap. This term is
retained separately so that it can be paid without moving any original tag.
-/
public theorem diskCartesian_regroup (grid : Quadrature) (spatial : Nat) :
    saved.truncationCartesianReading grid (saved.diskPhysicalPartition proper spatial)
      (saved.diskPhysicalTags proper spatial) =
      saved.diskBankArea grid 0 spatial +
        (saved.diskBankArea grid 1 spatial + saved.diskCapColumnReading grid spatial) := by
  rw [saved.cartesianReading_product proper grid spatial, saved.diskBankArea_eq_columns,
    saved.diskBankArea_eq_columns]
  unfold diskPhysicalIntervals diskCapColumnReading Mesh.productReading
  rw [Map.map_append, Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
    Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]

/-- Within a forward chain every interval starts at or after the chain's original start. -/
private theorem chain_le_start {first last : Rational} {word : List Clock}
    (chain : Clock.Chain first last word) (ordered : ∀ interval ∈ word, interval.start ≤ interval.finish)
    (interval : Clock) (member : interval ∈ word) : first ≤ interval.start := by
  induction chain with
  | nil => cases member
  | @cons start middle finish rest following induction =>
    cases member with
    | head => exact le_rfl
    | tail _ member =>
      exact (ordered _ List.mem_cons_self).trans
        (induction (fun cell found => ordered cell (List.mem_cons_of_mem _ found)) member)

/-- A forward dyadic clock with positive length samples its exact left endpoint only once. -/
private theorem dyadic_initial_read (span : Bounds) (positive : span.lower < span.upper)
    (spatial : Nat) (source : Rational → Rational) :
    Clock.taggedReading (Clock.dyadic span spatial) (fun time => if time ≤ span.lower then source time else 0) =
      span.width * (1 / 2 : Rational) ^ spatial * source span.lower := by
  let word := Clock.dyadic span spatial
  have chain : Clock.Chain span.lower span.upper word := Clock.dyadic_chain span spatial
  have ordered : ∀ interval ∈ word, interval.start ≤ interval.finish := Clock.dyadic_ordered span spatial
  have readback (interval : Clock) (member : interval ∈ word) :
      interval.signedLength = span.width * (1 / 2 : Rational) ^ spatial :=
    Clock.dyadic_signedLength span spatial member
  change Clock.taggedReading word _ = _
  cases original : word with
  | nil =>
    have nonempty := chain.nonempty positive.ne
    rw [original] at nonempty
    exact False.elim (Nat.not_lt_zero _ nonempty)
  | cons head tail =>
    have actual : Clock.Chain span.lower span.upper (head :: tail) := original ▸ chain
    have headStart : head.start = span.lower := actual.first_start (Nat.zero_lt_succ _)
    have headMember : head ∈ word := original.symm ▸ List.mem_cons_self
    have length := readback head headMember
    have headPositive : span.lower < head.finish := by
      rw [← headStart]
      apply Arithmetic.lt_of_sub_pos_direct
      change 0 < head.signedLength
      rw [length]
      exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct positive)
        (Arithmetic.pow_pos_direct (by decide +kernel) _)
    have atTail (interval : Clock) (member : interval ∈ tail) : span.lower < interval.start :=
      headPositive.trans_le (chain_le_start actual.tail
        (fun cell found => ordered cell (original.symm ▸ List.mem_cons_of_mem head found)) interval member)
    have noTail : Clock.taggedReading tail (fun time => if time ≤ span.lower then source time else 0) = 0 := by
      unfold Clock.taggedReading
      calc
        _ = (tail.map fun _ => (0 : Rational)).sum := by
          apply sum_congr
          intro interval member
          change interval.signedLength * (if interval.start ≤ span.lower then source interval.start else 0) = 0
          rw [ite_eq_right (atTail interval member).not_ge, Fraction.Field.mul_zero_direct]
        _ = _ := sum_zero tail
    change head.signedLength * (if head.start ≤ span.lower then source head.start else 0) +
      Clock.taggedReading tail (fun time => if time ≤ span.lower then source time else 0) = _
    rw [headStart, ite_eq_left le_rfl, noTail, length]
    ring1

/-- The finite cap-column term is exactly its first genuine cell width times its original vertical tag read. -/
public theorem diskCapColumnReading_eq (grid : Quadrature) (spatial : Nat) :
    saved.diskCapColumnReading grid spatial =
      saved.diskComplement.width * (1 / 2 : Rational) ^ spatial *
        Clock.taggedReading (Clock.dyadic unit spatial)
          (fun y => maskedCurvature grid ⟨saved.lower.interval.lower, y⟩) := by
  let marker := saved.lower.interval.lower
  let vertical := Clock.dyadic unit spatial
  let source (x : Rational) := Clock.taggedReading vertical (fun y => maskedCurvature grid ⟨x, y⟩)
  let horizontal := Clock.dyadic saved.diskComplement spatial
  unfold diskCapColumnReading
  rw [Mesh.productReading_eq_columns]
  have reading : (horizontal.map fun x => x.signedLength *
      (vertical.map fun y => y.signedLength * saved.truncationCurvature grid ⟨x.start, y.start⟩).sum).sum =
      Clock.taggedReading horizontal (fun x => if x ≤ marker then source x else 0) := by
    apply sum_congr
    intro x _
    change x.signedLength * Clock.taggedReading vertical
      (fun y => saved.truncationCurvature grid ⟨x.start, y⟩) =
      x.signedLength * (if x.start ≤ marker then source x.start else 0)
    apply congrArg (x.signedLength * ·)
    by_cases cap : x.start ≤ marker
    · rw [ite_eq_left cap]
      exact Clock.taggedReading_congr vertical (fun _ _ => ite_eq_left cap)
    · rw [ite_eq_right cap]
      unfold Clock.taggedReading
      calc
        _ = (vertical.map fun _ => (0 : Rational)).sum := by
          apply sum_congr
          intro cell _
          exact (congrArg (cell.signedLength * ·) (ite_eq_right cap)).trans (Fraction.Field.mul_zero_direct _)
        _ = _ := sum_zero vertical
  rw [reading]
  exact dyadic_initial_read saved.diskComplement (marker_before_one saved) spatial source

/-- Only one original dyadic exterior column can read the closed cap.

Its retained content is paid by the actual width of that column and the
original curvature ceiling. The term vanishes with the spatial mesh.
-/
public theorem diskCapColumnReading_abs_le (grid : Quadrature) (spatial : Nat) :
    Fraction.abs (saved.diskCapColumnReading grid spatial) ≤
      saved.diskComplement.width * (1 / 2 : Rational) ^ spatial * (curvatureCeiling grid).val := by
  let marker := saved.lower.interval.lower
  let read := fun y => maskedCurvature grid ⟨marker, y⟩
  let width := saved.diskComplement.width * (1 / 2 : Rational) ^ spatial
  let ceiling := (curvatureCeiling grid).val
  have positive : 0 ≤ width := Arithmetic.mul_nonneg_direct
    (Arithmetic.sub_nonneg_direct saved.diskComplement.valid)
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
  have markerInside : unit.Contains marker :=
    ⟨(by decide +kernel : (0 : Rational) ≤ 1 / 2).trans saved.refines.1.1, (marker_before_one saved).le⟩
  have sampleBound (interval : Clock) (member : interval ∈ Clock.dyadic unit spatial) :
      -ceiling ≤ read interval.start ∧ read interval.start ≤ ceiling := by
    have y := (Clock.dyadic_contained unit spatial member).1
    exact maskedCurvature_bounds grid ⟨marker, interval.start⟩ ⟨markerInside.1, markerInside.2, y.1, y.2⟩
  have integral := (Clock.dyadic_chain unit spatial).taggedReading_bounds (Clock.dyadic_ordered unit spatial)
    read sampleBound
  have spanWidth : (1 : Rational) - 0 = 1 := by decide +kernel
  change (1 - 0) * -ceiling ≤ Clock.taggedReading (Clock.dyadic unit spatial) read ∧
    Clock.taggedReading (Clock.dyadic unit spatial) read ≤ (1 - 0) * ceiling at integral
  rw [spanWidth, Fraction.Field.one_mul, Fraction.Field.one_mul] at integral
  have bounded : Fraction.abs (Clock.taggedReading (Clock.dyadic unit spatial) read) ≤ ceiling :=
    Basic.max_le integral.2 ((Arithmetic.neg_le_neg_direct integral.1).trans_eq (neg_neg _))
  rw [saved.diskCapColumnReading_eq]
  change Fraction.abs (width * Clock.taggedReading (Clock.dyadic unit spatial) read) ≤ width * ceiling
  rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative positive]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct bounded positive

/-- Each proper original bank contains exactly its original unsplit strip cell. -/
private theorem diskBank_length (bank : Fin 2) :
    ((saved.sewnDiskLayout proper).banks bank).intervals.length = 1 :=
  (rfl)

/-- The sole bank cell remains indexed by the very layout used by the paid reading. -/
private def diskOriginalCell (bank : Fin 2) : ((saved.sewnDiskLayout proper).banks bank).Cell :=
  ⟨0, (saved.diskBank_length proper bank).symm ▸ Nat.zero_lt_succ 0⟩

variable {grid clock : Quadrature} {spatial : Nat}

/-- Normalized curvature on the original single occurrence of one of the two banks. -/
private def normalizedBank (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper)
    (polynomialMetric height) grid clock spatial) (bank : Fin 2) : Rational :=
  ((samples.areas.get bank).get (saved.diskOriginalCell proper bank)).total / samples.divisorCache.value

/-- The actual normalized sum retains the original two bank contributions. -/
private theorem periodCurvature_bank_sum
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial) :
    samples.curvature = saved.normalizedBank proper samples 0 + saved.normalizedBank proper samples 1 := by
  unfold Sewing.PeriodSamples.curvature Sewing.PeriodSamples.rawCurvature normalizedBank
  have single (bank : Fin 2) :
      (List.ofFn fun cell => ((samples.areas.get bank).get cell).total).sum =
        ((samples.areas.get bank).get (saved.diskOriginalCell proper bank)).total := by
    let entries := fun cell => ((samples.areas.get bank).get cell).total
    have eqList : List.ofFn entries = [entries (saved.diskOriginalCell proper bank)] := by
      change List.ofFn (fun cell : Fin 1 => entries cell) = _
      rw [OfFn.Basic.ofFn_succ, List.ofFn_zero]
      rfl
    rw [eqList]
    change entries (saved.diskOriginalCell proper bank) + 0 = _
    ring1
  rw [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_cons, List.sum_nil]
  have first := single 0
  have last := single 1
  change ((List.ofFn fun cell => ((samples.areas.get (0 : Fin 2)).get cell).total).sum +
    ((List.ofFn fun cell => ((samples.areas.get (1 : Fin 2)).get cell).total).sum + 0)) / samples.divisorCache.value = _
  rw [first, last]
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Each original bank normalization pays its retagging to its actual physical bank mask. -/
private theorem periodCurvature_bank_le
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial)
    (bank : Fin 2) :
    let strip := saved.diskStrip bank
    let bounds := curvatureSpatialBounds grid
    Fraction.abs (saved.normalizedBank proper samples bank - saved.diskBankArea grid bank spatial) ≤
      strip.horizontal.width * fibreError strip.box bounds.val.slope bounds.val.value spatial := by
  exact periodCurvature_cell_mask samples bank (saved.diskOriginalCell proper bank)

/-- The same two retained original banks pay their separate affine-fiber retaggings. -/
private theorem normalizedBanks_sub_le
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial) :
    let first := saved.diskStrip 0
    let last := saved.diskStrip 1
    let bounds := curvatureSpatialBounds grid
    Fraction.abs (samples.curvature - (saved.diskBankArea grid 0 spatial + saved.diskBankArea grid 1 spatial)) ≤
      first.horizontal.width * fibreError first.box bounds.val.slope bounds.val.value spatial +
        last.horizontal.width * fibreError last.box bounds.val.slope bounds.val.value spatial := by
  let firstNative := saved.normalizedBank proper samples 0
  let lastNative := saved.normalizedBank proper samples 1
  let firstPhysical := saved.diskBankArea grid 0 spatial
  let lastPhysical := saved.diskBankArea grid 1 spatial
  have regroup : firstNative + lastNative - (firstPhysical + lastPhysical) =
      (firstNative - firstPhysical) + (lastNative - lastPhysical) := by ring1
  dsimp only
  rw [saved.periodCurvature_bank_sum proper samples]
  change Fraction.abs (firstNative + lastNative - (firstPhysical + lastPhysical)) ≤ _
  rw [regroup]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (saved.periodCurvature_bank_le proper samples 0)
      (saved.periodCurvature_bank_le proper samples 1))

/-- Pay the overlap, closed cap tag and affine fiber error for the two original area readers.

Both actual meshes keep their original tags. Only contact with the
original trim or cap increases the overlap cost above the smooth bound.
-/
@[expose] public def truncationAreaComparisonAllowance (grid : Quadrature)
    (verticalDepth spatial : Nat) (extra : Rational) : Rational :=
  let first := saved.diskStrip 0
  let last := saved.diskStrip 1
  let original := saved.truncationAreaObservation grid verticalDepth extra
  let target := saved.diskPhysicalPartition proper spatial
  let bounds := curvatureSpatialBounds grid
  let intersections := ((indices original target).map fun index => content index *
    (saved.truncationOscillation grid verticalDepth (sample index).box +
      saved.truncationOscillation grid verticalDepth (targetBox index))).sum
  let cap := saved.diskComplement.width * (1 / 2 : Rational) ^ spatial * (curvatureCeiling grid).val
  let fibre := first.horizontal.width * fibreError first.box bounds.val.slope bounds.val.value spatial +
    last.horizontal.width * fibreError last.box bounds.val.slope bounds.val.value spatial
  intersections + (cap + fibre)

/-- The original capped cut-tree area and the retained intrinsic area have an explicit common-refinement bound.

Both observations read the same original finite disk with the same period
grid. The comparison retains its original overlap charge, then adds the
two genuine affine-fiber retagging charges and the single closed cap tag.
Each contribution compares the actual values of its original observers.
-/
public theorem truncationArea_sub_periodCurvature_le
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial)
    (verticalDepth : Nat) (extra : Rational) :
    Fraction.abs (saved.truncationAreaReading grid verticalDepth extra - samples.curvature) ≤
      saved.truncationAreaComparisonAllowance proper grid verticalDepth spatial extra := by
  let target := saved.diskPhysicalPartition proper spatial
  let tags := saved.diskPhysicalTags proper spatial
  let physical := saved.truncationCartesianReading grid target tags
  let legacy := saved.truncationAreaReading grid verticalDepth extra
  let bankSum := saved.diskBankArea grid 0 spatial + saved.diskBankArea grid 1 spatial
  let cap := saved.diskCapColumnReading grid spatial
  let native := samples.curvature
  have whole : legacy - native = (legacy - physical) + (cap + (bankSum - native)) := by
    unfold physical bankSum cap
    rw [saved.diskCartesian_regroup proper grid spatial]
    ring1
  change Fraction.abs (legacy - native) ≤ _
  rw [whole]
  have overlap := saved.truncationArea_overlap_le grid verticalDepth extra target tags
  have capPaid := saved.diskCapColumnReading_abs_le grid spatial
  have banks := saved.normalizedBanks_sub_le proper samples
  have close := (Bounds.Abs.abs_sub_comm_direct bankSum native).trans_le banks
  have after := (Bounds.Abs.abs_add_le_direct cap (bankSum - native)).trans
    (Arithmetic.add_le_add_direct capPaid close)
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct overlap after)

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
