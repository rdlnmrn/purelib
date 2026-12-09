module

public import Purelib.Geometry.Triangles.Metric.Sector.Period.Affine
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Directions
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Plane.Point.Affine
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.List.Fold
public import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Tactic.Ring

/-! # Positive ray incidence for the original affine scans -/

public section

namespace Purelib.Geometry.Triangles.Metric.Sector

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple (intMultiple)
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path (value)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve.Canonical.Line (segment_defined segment_denominator)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords (WordInputs)

variable {form : Gram Rational}

/-- Read a Cartesian ray in Euclidean pair coordinates. -/
private def ray (point : Point Rational) : Pair Rational 1 := ⟨point.x, point.y⟩

/-- Nonzero original Cartesian rays have nonzero Euclidean pair coordinates. -/
private theorem ray_nonzero (point : Point Rational) (nonzero : point ≠ ⟨0, 0⟩) : ray point ≠ 0 :=
  fun zero => nonzero (Point.ext (congrArg Pair.re zero) (congrArg Pair.im zero))

/-- The genuine positive affine connector has the positive sector lift of those same rays in the Euclidean form. -/
private theorem affineScan_lifted (sector : Sector form) :
    sector.affineScan.traversal.turn =
      (ofCorner (sector.corner.reform Gram.euclidean)).lifted Gram.euclidean_positive := by
  let first : Canonical := ⟨sector.corner.left.x, sector.corner.left.y⟩
  let last : Canonical := ⟨sector.corner.right.x, sector.corner.right.y⟩
  let scan := sector.affineScan
  let corner := sector.corner.reform Gram.euclidean
  have oriented : 0 < first.re * last.im - first.im * last.re := by
    have original := sector.orientation
    unfold positionDeterminant at original
    exact original.trans_eq (by dsimp only [first, last]; ring1)
  have product : (ray sector.corner.left).conjugate * ray sector.corner.right = corner.turn := by
    change _ = (sector.corner.reform Gram.euclidean).turn
    rewrite [(Corner.reform_fields Gram.euclidean sector.corner).2.2]
    apply Pair.ext
    · dsimp only [ray, Pair.mul_re, Pair.conjugate, Gram.turn, Gram.pairing,
          Gram.euclidean, Gram.ofCoefficients, Gram.ofMatrix]
      ring1
    · dsimp only [ray, Pair.mul_im, Pair.conjugate, Gram.turn, positionDeterminant]
      ring1
  have nonzero : (ray sector.corner.left).conjugate * ray sector.corner.right ≠ 0 :=
    fun zero => corner.turn_ne_zero (product.symm.trans zero)
  have relative := Comparison.relative_direction_of_segment (parameter := 1) first last scan nonzero
  have same : Direction.ofPair ((ray sector.corner.left).conjugate * ray sector.corner.right) nonzero =
      corner.direction := Direction.ext (congrArg Direction.normalizedPair product)
  exact (Comparison.turn_of_segment first last scan oriented).trans
    (congrArg (Lifted.positiveTurn scan.traversal.positive) (relative.trans same))

/-- The original unframed scans meet when their actual adjacent ray vectors differ by a positive scalar. -/
private theorem affineScan_join (first last : Sector form) (factor : Rational) (positive : 0 < factor)
    (joined : last.corner.left = scale factor first.corner.right) :
    first.affineScan.traversal.terminal.direction = last.affineScan.traversal.initial.direction := by
  have endpoint (sector : Sector form) :=
    Comparison.raySegment_directions (ray sector.corner.left) (ray sector.corner.right)
      (ray_nonzero _ sector.corner.vectors_nonzero.1) (ray_nonzero _ sector.corner.vectors_nonzero.2) sector.affineScan
  have scaled : ray last.corner.left = Pair.scale factor (ray first.corner.right) := by
    rewrite [joined]
    rfl
  exact (endpoint first).2.trans (((endpoint last).1.trans
    ((Direction.ext (congrArg Direction.normalizedPair scaled)).trans
      (Direction.ofPair_scale _ positive _ (ray_nonzero _ first.corner.vectors_nonzero.2)))).symm)

/-- The original framed scan samples the calibrated affine point in the same unit clock. -/
private theorem calibratedAffine_value (sector : Sector form) (grid : Quadrature) (time : Rational) :
    value (sector.calibratedAffineSource grid).edge 1 time =
      form.calibratedDirection grid ⟨1, 0⟩
        (affineCombination (1 - time) sector.corner.left time sector.corner.right) := by
  let source := sector.calibratedAffineSource grid
  have one : ((form.calibratedCorner grid sector.corner.left sector.corner.right).denominatorAt time).normSq = 1 := by
    rewrite [show (form.calibratedCorner grid sector.corner.left sector.corner.right).denominatorAt time = 1 from
      segment_denominator _ _ time]
    decide +kernel
  exact (source.value_eq 1 time (segment_defined _ _ time)).trans (by
    rewrite [one, Pair.scale_one]
    exact (form.calibratedCornerSource_jet grid sector.corner.left sector.corner.right time).1)

/-- The original scan directions normalize the two actual coframe endpoints. -/
private theorem calibratedAffine_directions (sector : Sector form) (grid : Quadrature) (positive : form.Positive) :
    let scan := sector.calibratedAffineScan grid positive
    let frame := form.calibratedDirection grid ⟨1, 0⟩
    scan.traversal.initial.direction.value = Direction.normalizedPair (frame sector.corner.left) ∧
      scan.traversal.terminal.direction.value = Direction.normalizedPair (frame sector.corner.right) := by
  let source := sector.calibratedAffineSource grid
  let scan := sector.calibratedAffineScan grid positive
  let frame := form.calibratedDirection grid ⟨1, 0⟩
  let evaluate := value source.edge 1
  have start : scan.interval.lower = 0 := scan.start_eq.trans source.edge_start
  have stop : scan.interval.upper = 1 := scan.stop_eq.trans source.edge_stop
  have firstRay : affineCombination (1 - 0) sector.corner.left 0 sector.corner.right = sector.corner.left := by
    apply Point.ext <;> dsimp only [affineCombination] <;> ring1
  have lastRay : affineCombination (1 - 1) sector.corner.left 1 sector.corner.right = sector.corner.right := by
    apply Point.ext <;> dsimp only [affineCombination] <;> ring1
  have firstRead : evaluate scan.interval.lower = frame sector.corner.left :=
    (congrArg evaluate start).trans ((sector.calibratedAffine_value grid 0).trans (congrArg frame firstRay))
  have lastRead : evaluate scan.interval.upper = frame sector.corner.right :=
    (congrArg evaluate stop).trans ((sector.calibratedAffine_value grid 1).trans (congrArg frame lastRay))
  exact ⟨(congrArg Direction.value scan.traversal.initial.direction_eq).symm.trans
      (congrArg Direction.normalizedPair firstRead),
    (congrArg Direction.value scan.traversal.terminal.direction_eq).symm.trans
      (congrArg Direction.normalizedPair lastRead)⟩

/-- Positive ray rescaling also joins the same two sector scans after the original common coframe. -/
private theorem calibratedAffineScan_join (first last : Sector form) (grid : Quadrature) (positive : form.Positive)
    (factor : Rational) (factorPositive : 0 < factor) (joined : last.corner.left = scale factor first.corner.right) :
    (first.calibratedAffineScan grid positive).traversal.terminal.direction =
      (last.calibratedAffineScan grid positive).traversal.initial.direction := by
  let frame := form.calibratedDirection grid ⟨1, 0⟩
  have scaled : frame last.corner.left = Pair.scale factor (frame first.corner.right) := by
    rewrite [joined]
    apply Pair.ext <;> dsimp only [frame, Gram.calibratedDirection, Gram.turn, Gram.pairing,
      positionDeterminant, scale, Pair.scale] <;> ring1
  have nonzero : frame first.corner.right ≠ 0 :=
    form.calibratedDirection_nonzero grid positive ⟨1, 0⟩ first.corner.right
      (fun equality => (by decide +kernel : (1 : Rational) ≠ 0) (congrArg Point.x equality))
      first.corner.vectors_nonzero.2
  have normalized := (congrArg Direction.normalizedPair scaled).trans
    (congrArg Direction.value (Direction.ofPair_scale factor factorPositive (frame first.corner.right) nonzero))
  exact Direction.ext ((first.calibratedAffine_directions grid positive).2.trans
    ((last.calibratedAffine_directions grid positive).1.trans normalized).symm)

/-- The sum of original unframed scans has exactly one crossing when their actual proper sectors cover a unique cut.

The Euclidean view adopts the original geometric rays literally. The
finite endpoint permutation and the existing metric-sector covering law
derive the scan count, with no angular or numerical sum as a premise.
-/
theorem affineScans_crossings_one {Item : Type} (sectors : Item → Sector form) (items : List Item)
    (next : Item → Item) (ordering : List.Perm (items.map next) items) (distinct : items.Nodup)
    (factors : Item → Rational) (factorPositive : ∀ item ∈ items, 0 < factors item)
    (joined : ∀ item ∈ items, (sectors (next item)).corner.left = scale (factors item) (sectors item).corner.right)
    (cut : Point Rational) (cutNonzero : cut ≠ ⟨0, 0⟩) (selected : Item)
    (selectedMember : selected ∈ items) (selectedInside : (sectors selected).Contains cut)
    (unique : ∀ item ∈ items, (sectors item).Contains cut → item = selected) :
    ((items.map fun item => (sectors item).affineScan.traversal.crossings).foldl Int.add 0) = 1 := by
  let euclidean := fun item => ofCorner ((sectors item).corner.reform Gram.euclidean)
  let scans := fun item => (sectors item).affineScan
  let initial := fun item => (scans item).traversal.initial.direction
  let terminal := fun item => (scans item).traversal.terminal.direction
  have sharedLeft (item : Item) : (euclidean item).corner.left = (sectors item).corner.left :=
    (Corner.reform_fields _ (sectors item).corner).1
  have sharedRight (item : Item) : (euclidean item).corner.right = (sectors item).corner.right :=
    (Corner.reform_fields _ (sectors item).corner).2.1
  have sharedCut (item : Item) : (euclidean item).Contains cut ↔ (sectors item).Contains cut := by
    unfold Contains
    rewrite [sharedLeft, sharedRight]
    exact Iff.rfl
  have sharedJoin (item : Item) (member : item ∈ items) :
      (euclidean (next item)).corner.left = scale (factors item) (euclidean item).corner.right := by
    rewrite [sharedLeft, sharedRight]
    exact joined item member
  have geometry := lifted_sum_of_cover Gram.euclidean_positive euclidean next factors items ordering factorPositive
    sharedJoin distinct cut cutNonzero selected selectedMember ((sharedCut selected).mpr selectedInside)
    (fun item member inside => unique item member ((sharedCut item).mp inside))
  have sectorTurns := Lifted.sum_congr (by decide +kernel : (0 : Rational) < 1) items
    (fun item => (scans item).traversal.turn) (fun item => (euclidean item).lifted Gram.euclidean_positive)
    (fun item _ => (sectors item).affineScan_lifted)
  have inventory : List.Perm (items.map initial) (items.map terminal) := by
    have compatible := Permutation.map initial ordering
    rewrite [Map.map_map] at compatible
    have meetings : items.map (initial ∘ next) = items.map terminal :=
      Map.map_congr_left (fun item member => (affineScan_join (sectors item) (sectors (next item))
        (factors item) (factorPositive item member) (joined item member)).symm)
    rewrite [meetings] at compatible
    exact Permutation.symm compatible
  have winding := Comparison.sum_turns_of_endpoints scans (by decide +kernel) items inventory
  exact congrArg Lifted.winding (winding.symm.trans (sectorTurns.trans geometry))

/-- An actual nonempty cyclic fan with a unique cut reads exactly one Euclidean period.

The original geometric incidence supplies both the chronological source
joins and the positive complete turn. The same retained original framed
word is compared with its own canonical period.
-/
@[noinline] def calibratedAffineWord_one {count : Nat} (sectors : Fin (count + 1) → Sector form)
    (positive : form.Positive) (grid : Quadrature) (canonical : Source 1)
    (word : WordInputs.Preparation (fun index => (sectors index).calibratedAffineSource grid)
      (fun index => (sectors index).calibratedAffineScan grid positive) canonical canonical.observePeriod.2.val)
    (next : Fin (count + 1) → Fin (count + 1))
    (ordering : List.Perm (List.ofFn next) (List.ofFn fun index => index))
    (adjacent : ∀ left right, left.val + 1 = right.val → next left = right)
    (closing : next (Fin.last count) = 0)
    (factors : Fin (count + 1) → Rational) (factorPositive : ∀ index, 0 < factors index)
    (joined : ∀ index, (sectors (next index)).corner.left = scale (factors index) (sectors index).corner.right)
    (cut : Point Rational) (cutNonzero : cut ≠ ⟨0, 0⟩) (selected : Fin (count + 1))
    (selectedInside : (sectors selected).Contains cut)
    (unique : ∀ index, (sectors index).Contains cut → index = selected) :
    NamedEquivalent word.whole.value.name (intMultiple 1 canonical.observePeriod.2.val.1).name := by
  let indices := List.ofFn fun index : Fin (count + 1) => index
  have listed : List.Perm (indices.map next) indices := by
    rewrite [show indices.map next = List.ofFn next from OfFn.Basic.map_ofFn]
    exact ordering
  have distinct : indices.Nodup := OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)
  have countOne := affineScans_crossings_one sectors indices next listed distinct factors
    (fun index _ => factorPositive index) (fun index _ => joined index) cut cutNonzero selected
    (OfFn.Basic.mem_ofFn.mpr ⟨selected, rfl⟩) selectedInside (fun index _ => unique index)
  let scans := fun index => (sectors index).calibratedAffineScan grid positive
  have preserving (index : Fin (count + 1)) :
      (scans index).traversal.crossings = (sectors index).affineScan.traversal.crossings :=
    form.calibratedCorner_crossings_eq grid (sectors index).corner.left
      (sectors index).corner.right positive (sectors index).affineScan (scans index)
  have realCount : (List.ofFn fun index => (scans index).traversal.crossings).foldr Int.add 0 = 1 := by
    rewrite [OfFn.Basic.ofFn_congr preserving]
    rewrite [Fold.int_foldl_add, Int.zero_add] at countOne
    rewrite [show indices.map (fun index => (sectors index).affineScan.traversal.crossings) =
      List.ofFn (fun index => (sectors index).affineScan.traversal.crossings) from OfFn.Basic.map_ofFn] at countOne
    exact countOne
  have meeting (index : Fin (count + 1)) :
      (scans index).traversal.terminal.direction = (scans (next index)).traversal.initial.direction :=
    calibratedAffineScan_join (sectors index) (sectors (next index)) grid positive
      (factors index) (factorPositive index) (joined index)
  have comparison := word.input.multiple 0 (Fin.last count) rfl rfl
    (fun left right step => (meeting left).trans (congrArg (fun index => (scans index).traversal.initial.direction)
      (adjacent left right step)))
    ((meeting (Fin.last count)).trans (congrArg (fun index => (scans index).traversal.initial.direction) closing))
  exact realCount ▸ comparison

end Purelib.Geometry.Triangles.Metric.Sector
