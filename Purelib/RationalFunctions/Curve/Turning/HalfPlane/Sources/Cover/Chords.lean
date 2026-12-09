module

public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
public import Purelib.Topology.Chain.PathBoundary
import Purelib.RationalFunctions.Curve.Turning.HalfPlane
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.List.Map
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.List.OfFn.Basic
public import Purelib.Data.Rat.Interval.Partition.Chain
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Retained endpoint chords of an original physical source cover

The shared cut points, actual endpoint chords, preparations and independent
scans stay indexed by the original exhaustive source cover. Source programs,
heads and output folds remain in their supplied original parent bank.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources

open Purelib
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List.OfFn.Basic
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Resolution)
open Purelib.Data.List
open Purelib.Integration
open Purelib.Integration.Partition.Interval (Chain)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Topology.Chain

/-- An exact finite word reads its original supplied entry through only a scalar length transport. -/
private theorem exactWordGet {α : Type _} {count : Nat} (values : List α) (entries : Fin count → α)
    (same : values = List.ofFn entries) (index : Fin count) :
    values[(Fin.cast ((congrArg List.length same).trans length_ofFn).symm index).val]'
      (Fin.cast ((congrArg List.length same).trans length_ofFn).symm index).isLt = entries index := by
  cases same
  have count : (List.ofFn entries).length = count := length_ofFn
  exact getElem_ofFn entries index (Fin.cast count.symm index).isLt

namespace Chords

set_option genInjectivity false in
/-- Retained shared physical cut word, curve evaluations and per-leaf endpoint views.

The cut table evaluates the original curve once along the exact physical
interval word, and each leaf reads its consecutive endpoint pair from that
same saved vector.
-/
structure Cuts (curve : RationalCurve) {start stop : Rational}
    {prepared : Prepared curve start stop} (interval : Interval.Bounds)
    (leaves : List (Path.Cover.Leaf prepared.edge))
    (physical : Fin leaves.length → Partition.Interval) where
  /-- The same original ordered physical interval word for dependent point indices. -/
  word : List Partition.Interval
  /-- The saved word retains the exact original physical occurrence pointers. -/
  word_original : word = List.ofFn physical
  /-- The same cached shared physical cut-point table. -/
  points : VectorData Canonical (word.length + 1)
  /-- Shared cut points retain their actual same-curve endpoint readings. -/
  points_original : ∀ index : Fin (word.length + 1),
    points index = curve.point (Chain.endpoint word interval.upper index)
  /-- The cached first point of every original physical occurrence. -/
  first : VectorData Canonical leaves.length
  /-- The cached first point reads the same retained cut table. -/
  first_eq : ∀ index : Fin leaves.length, first index = points
    (Fin.cast ((congrArg List.length word_original).trans length_ofFn).symm index).castSucc
  /-- The cached next shared cut point of every original physical occurrence. -/
  last : VectorData Canonical leaves.length
  /-- The cached terminal point reads the next cut of that same retained table. -/
  last_eq : ∀ index : Fin leaves.length, last index = points
    (Fin.cast ((congrArg List.length word_original).trans length_ofFn).symm index).succ

end Chords

variable {curve : RationalCurve} {start stop : Rational} {prepared : Prepared curve start stop}
  {interval : Interval.Bounds} {cover : Path.Cover prepared.edge interval}
  {leaves : List (Path.Cover.Leaf prepared.edge)}
  {physical : Fin leaves.length → Partition.Interval} {raw : RationalPolynomial}
  {floor upper numeratorFactor : Rational}
  (bank : CoverSources prepared interval cover leaves physical raw floor upper numeratorFactor)

namespace Chords

/-- The original physical interval word retains the exact supplied source-cover order. -/
abbrev Word (_bank : CoverSources prepared interval cover leaves physical raw floor upper numeratorFactor) :=
  {word : List Partition.Interval // word = List.ofFn physical}

/-- Shared physical cut points retain their actual original curve evaluations. -/
abbrev Points (word : Word bank) :=
  {points : VectorData Canonical (word.val.length + 1) // ∀ index,
    points index = curve.point (Chain.endpoint word.val interval.upper index)}

/-- Initial occurrence points read their same saved shared physical cut positions. -/
abbrev First (word : Word bank) (points : Points bank word) :=
  {first : VectorData Canonical leaves.length // ∀ index, first index = points.val
    (Fin.cast ((congrArg List.length word.property).trans length_ofFn).symm index).castSucc}

/-- Terminal occurrence points read the next positions of that same saved cut table. -/
abbrev Last (word : Word bank) (points : Points bank word) :=
  {last : VectorData Canonical leaves.length // ∀ index, last index = points.val
    (Fin.cast ((congrArg List.length word.property).trans length_ofFn).symm index).succ}

/-- The retained chord curve family is the original segment between the same supplied endpoints. -/
abbrev Curves (first last : VectorData Canonical leaves.length) :=
  {curves : VectorData RationalCurve leaves.length // ∀ index,
    curves index = Line.segment (first index) (last index)}

/-- Original chord preparations retain their actual curve parents and unit intervals. -/
abbrev Preparations (curves : VectorData RationalCurve leaves.length) :=
  DependentVector (fun index : Fin leaves.length => Prepared (curves index) 0 1)

/-- Chosen chord pivot tables retain the same original strict source-axis selection. -/
abbrev Pivots (curves : VectorData RationalCurve leaves.length) (preparations : Preparations curves) :=
  {pivots : VectorData CoordinatePolynomial leaves.length // ∀ index,
    pivots index = if (bank.cell index).axis then (preparations.get index).edge.imagPart else
      (preparations.get index).edge.realPart}

/-- Chord minima retain the actual endpoint-square readings on the source-selected axis. -/
abbrev Minima (first last : VectorData Canonical leaves.length) :=
  {minima : VectorData Rational leaves.length // ∀ index, minima index = min
    ((if (bank.cell index).axis then (first index).im else (first index).re) ^ 2)
    ((if (bank.cell index).axis then (last index).im else (last index).re) ^ 2)}

/-- Independent chord comparisons retain the same original prepared edge owners. -/
abbrev Comparisons (curves : VectorData RationalCurve leaves.length) (preparations : Preparations curves)
    (parameter : Rational := 1) :=
  DependentVector (fun index : Fin leaves.length => Comparison (preparations.get index).edge parameter)

end Chords

set_option genInjectivity false in
/-- One original source cover retains its shared physical cuts and independently scanned endpoint chords.

The nominal structure stores the shared physical cuts, endpoint curves,
preparations, pivot/minimum tables and comparisons. All source programs and
observations remain in the supplied original bank. No source-reading,
count, admission or comparison-output relation is a field.
-/
structure Chords (parameter : Rational := 1) where
  /-- The retained shared physical cut word, cut-point table and leaf endpoint views. -/
  cutData : Chords.Cuts curve interval leaves physical
  /-- The retained actual endpoint-chord curve vector. -/
  curves : VectorData RationalCurve leaves.length
  /-- The original curve cache is the segment between the same saved endpoint points. -/
  curves_original : ∀ index : Fin leaves.length,
    curves index = Line.segment (cutData.first index) (cutData.last index)
  /-- The original chord preparations without rebuilding their differentials. -/
  preparations : Chords.Preparations curves
  /-- The same source-selected chord pivot table. -/
  pivots : VectorData CoordinatePolynomial leaves.length
  /-- The saved pivot belongs to the actual original source-axis choice and same chord preparation. -/
  pivots_original : ∀ index : Fin leaves.length, pivots index =
    if (bank.cell index).axis then (preparations.get index).edge.imagPart else
      (preparations.get index).edge.realPart
  /-- The same true endpoint-square minimum vector. -/
  minima : VectorData Rational leaves.length
  /-- The saved minimum is the true squared endpoint pivot minimum of those same chord points. -/
  minima_original : ∀ index : Fin leaves.length, minima index = min
    ((if (bank.cell index).axis then (cutData.first index).im else (cutData.first index).re) ^ 2)
    ((if (bank.cell index).axis then (cutData.last index).im else (cutData.last index).re) ^ 2)
  /-- The already completed independent original chord comparisons. -/
  comparisons : Chords.Comparisons curves preparations parameter

namespace Chords

/-- Read the original source preparation through only its exact physical-leaf endpoint index. -/
private def sourceAt (index : Fin leaves.length) :
    Prepared curve (leaves[index.val]'index.isLt).1.lower (leaves[index.val]'index.isLt).1.upper :=
  Eq.ndrec (motive := fun span : Partition.Interval => Prepared curve span.start span.finish)
    (bank.pieces.get index) (bank.physical_original index)

/-- Source endpoint adoption preserves the same complete original cleared edge. -/
private theorem sourceAt_edge (index : Fin leaves.length) :
    (sourceAt bank index).edge = (bank.pieces.get index).edge := by
  have law (span : Partition.Interval) (same : physical index = span) :
      (Eq.ndrec (motive := fun target : Partition.Interval => Prepared curve target.start target.finish)
        (bank.pieces.get index) same).edge = (bank.pieces.get index).edge := by
    cases same
    rfl
  exact law _ (bank.physical_original index)

/-- The original strict source cell is kept on that same original source preparation view. -/
private def cellAt (index : Fin leaves.length) := (bank.cell index).cast (sourceAt_edge bank index).symm

/-- Original source-cell adoption preserves its chosen coordinate axis. -/
private theorem cellAt_axis (index : Fin leaves.length) : (cellAt bank index).axis = (bank.cell index).axis := by
  dsimp only [cellAt]
  exact (bank.cell index).axis_cast (sourceAt_edge bank index).symm

/-- The original exact physical word carries the original exhaustive ordered interval chain. -/
private theorem wordChain (word : Word bank) :
    Chain interval.lower interval.upper word.val := by
  have displayed : word.val = leaves.map Path.Cover.Leaf.interval := word.property.trans
    ((ofFn_congr bank.physical_original).trans (ofFn_map_cast leaves rfl Path.Cover.Leaf.interval))
  rewrite [displayed, bank.leaves_original]
  exact cover.leaves_chain

/-- Each exact word position reads the same original physical source interval. -/
private theorem wordGet (word : Word bank) (index : Fin leaves.length) :
    word.val[(Fin.cast ((congrArg List.length word.property).trans length_ofFn).symm index).val]'
      (Fin.cast ((congrArg List.length word.property).trans length_ofFn).symm index).isLt = physical index := by
  exact exactWordGet word.val physical word.property index

/-- Shared original first cuts evaluate the same curve at the actual original physical leaf starts. -/
private theorem firstEndpoint (word : Word bank) (points : Points bank word)
    (first : First bank word points) (index : Fin leaves.length) :
    first.val index = curve.point (leaves[index.val]'index.isLt).1.lower := by
  have endpoint := Chain.endpoint_start word.val interval.upper
    (Fin.cast ((congrArg List.length word.property).trans length_ofFn).symm index)
  have physical := congrArg Partition.Interval.start ((wordGet bank word index).trans (bank.physical_original index))
  exact (first.property index).trans ((points.property _).trans (congrArg curve.point (endpoint.trans physical)))

/-- Shared original next cuts evaluate the same curve at the actual original physical leaf finishes. -/
private theorem lastEndpoint (word : Word bank) (points : Points bank word)
    (last : Last bank word points) (index : Fin leaves.length) :
    last.val index = curve.point (leaves[index.val]'index.isLt).1.upper := by
  have endpoint := Chain.endpoint_finish (wordChain bank word)
    (Fin.cast ((congrArg List.length word.property).trans length_ofFn).symm index)
  have physical := congrArg Partition.Interval.finish ((wordGet bank word index).trans (bank.physical_original index))
  exact (last.property index).trans ((points.property _).trans (congrArg curve.point (endpoint.trans physical)))

variable {bank} {parameter : Rational} (actual : Chords bank parameter)

/-- Read the saved original ordered physical interval word. -/
abbrev word : List Partition.Interval := actual.cutData.word

/-- The saved word retains the exact original physical occurrence pointers. -/
theorem word_original : actual.word = List.ofFn physical := actual.cutData.word_original

/-- Read the cached shared physical cut-point table. -/
abbrev points : VectorData Canonical (actual.word.length + 1) := actual.cutData.points

/-- Shared cut points retain their actual same-curve endpoint readings. -/
theorem points_original (index : Fin (actual.word.length + 1)) :
    actual.points index = curve.point (Chain.endpoint actual.word interval.upper index) :=
  actual.cutData.points_original index

/-- Read the cached first point of every original physical occurrence. -/
abbrev first : VectorData Canonical leaves.length := actual.cutData.first

/-- The cached first point reads the same retained cut table. -/
theorem first_eq (index : Fin leaves.length) : actual.first index = actual.points
    (Fin.cast ((congrArg List.length actual.word_original).trans length_ofFn).symm index).castSucc :=
  actual.cutData.first_eq index

/-- Read the cached next shared cut point of every original physical occurrence. -/
abbrev last : VectorData Canonical leaves.length := actual.cutData.last

/-- The cached terminal point reads the next cut of that same retained table. -/
theorem last_eq (index : Fin leaves.length) : actual.last index = actual.points
    (Fin.cast ((congrArg List.length actual.word_original).trans length_ofFn).symm index).succ :=
  actual.cutData.last_eq index

/-- The saved physical occurrence word has its original source-cover length. -/
theorem word_length : actual.word.length = leaves.length :=
  (congrArg List.length actual.word_original).trans length_ofFn

/-- Read the first shared-cut position of the same original occurrence. -/
def starts (index : Fin leaves.length) := (Fin.cast actual.word_length.symm index).castSucc

/-- Read the next shared-cut position of the same original occurrence. -/
def finishes (index : Fin leaves.length) := (Fin.cast actual.word_length.symm index).succ

/-- The cached first point reads the same retained cut table. -/
theorem first_original (index : Fin leaves.length) : actual.first index = actual.points (actual.starts index) :=
  actual.first_eq index

/-- The cached terminal point reads the next cut of that same retained table. -/
theorem last_original (index : Fin leaves.length) : actual.last index = actual.points (actual.finishes index) :=
  actual.last_eq index

/-- Read the same original source preparation at its true retained leaf endpoints. -/
def source (_actual : Chords bank parameter) (index : Fin leaves.length) := sourceAt bank index

/-- The original source preparation view keeps its same original cleared edge object. -/
theorem source_edge (index : Fin leaves.length) :
    (actual.source index).edge = (bank.pieces.get index).edge := sourceAt_edge bank index

/-- Read the same retained strict source cell at that original preparation index. -/
def cell (actual : Chords bank parameter) (index : Fin leaves.length) :
    Path.HalfPlane (actual.source index).edge (leaves[index.val]'index.isLt).1 := cellAt bank index

/-- The source-cell view retains the same original chosen coordinate. -/
theorem cell_axis (index : Fin leaves.length) : (actual.cell index).axis = (bank.cell index).axis :=
  cellAt_axis bank index

/-- The cached first chord point is the actual same-curve original physical leaf start. -/
theorem first_point (index : Fin leaves.length) :
    actual.first index = curve.point (leaves[index.val]'index.isLt).1.lower :=
  firstEndpoint bank ⟨actual.word, actual.word_original⟩ ⟨actual.points, actual.points_original⟩
    ⟨actual.first, actual.first_eq⟩ index

/-- The cached last chord point is the actual same-curve original physical leaf finish. -/
theorem last_point (index : Fin leaves.length) :
    actual.last index = curve.point (leaves[index.val]'index.isLt).1.upper :=
  lastEndpoint bank ⟨actual.word, actual.word_original⟩ ⟨actual.points, actual.points_original⟩
    ⟨actual.last, actual.last_eq⟩ index

/-- The cached pivot table has the same chosen axis as the retained source-cell view. -/
theorem pivots_source (index : Fin leaves.length) : actual.pivots index =
    if (actual.cell index).axis then (actual.preparations.get index).edge.imagPart else
      (actual.preparations.get index).edge.realPart := by
  exact (actual.pivots_original index).trans (congrArg (fun axis : Bool =>
    if axis then (actual.preparations.get index).edge.imagPart else
      (actual.preparations.get index).edge.realPart) (actual.cell_axis index).symm)

/-- The cached endpoint-square floor uses the same original source-cell axis. -/
theorem minima_source (index : Fin leaves.length) : actual.minima index = min
    ((if (actual.cell index).axis then (actual.first index).im else (actual.first index).re) ^ 2)
    ((if (actual.cell index).axis then (actual.last index).im else (actual.last index).re) ^ 2) := by
  exact (actual.minima_original index).trans (congrArg (fun axis : Bool => min
    ((if axis then (actual.first index).im else (actual.first index).re) ^ 2)
    ((if axis then (actual.last index).im else (actual.last index).re) ^ 2)) (actual.cell_axis index).symm)

/-- The retained physical word has the same original exhaustive endpoint chain. -/
theorem chain : Chain interval.lower interval.upper actual.word :=
  wordChain bank ⟨actual.word, actual.word_original⟩

/-- Enumerate the same original physical chord occurrences in their retained order. -/
def positions (_actual : Chords bank parameter) := List.ofFn (fun index : Fin leaves.length => index)

/-- Ordered positions retain exactly the original finite source-cover occurrence inventory. -/
theorem positions_original : actual.positions = List.ofFn (fun index : Fin leaves.length => index) := by
  exact Eq.trans rfl rfl

/-- The saved physical cuts form the actual consecutive endpoint path, including an empty original cover. -/
theorem path : PathBoundary.PathEndpoints actual.starts actual.finishes actual.positions
    (0 : Fin (actual.word.length + 1)) (Fin.last actual.word.length) := by
  let vertex (entry : Fin (leaves.length + 1)) : Fin (actual.word.length + 1) :=
    ⟨entry.val, by rewrite [actual.word_length]; exact entry.isLt⟩
  dsimp only [positions]
  have retained := PathBoundary.pathEndpoints_consecutive leaves.length vertex actual.starts actual.finishes
    (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
  exact (retained.castStart (Fin.ext rfl)).castFinish (Fin.ext actual.word_length.symm)

section Adoption

variable (bank) (word : List Partition.Interval) (wordOriginal : word = List.ofFn physical)
  (points : VectorData Canonical (word.length + 1))
  (pointsOriginal : ∀ index,
    points index = curve.point (Chain.endpoint word interval.upper index))
  (first last : VectorData Canonical leaves.length)
  (firstOriginal : ∀ index, first index = points
    (Fin.cast ((congrArg List.length wordOriginal).trans length_ofFn).symm index).castSucc)
  (lastOriginal : ∀ index, last index = points
    (Fin.cast ((congrArg List.length wordOriginal).trans length_ofFn).symm index).succ)
  (curves : VectorData RationalCurve leaves.length)
  (curvesOriginal : ∀ index, curves index = Line.segment (first index) (last index))
  (preparations : DependentVector (fun index : Fin leaves.length => Prepared (curves index) 0 1))
  (pivots : VectorData CoordinatePolynomial leaves.length)
  (pivotsOriginal : ∀ index, pivots index = if (bank.cell index).axis then
    (preparations.get index).edge.imagPart else (preparations.get index).edge.realPart)
  (minima : VectorData Rational leaves.length)
  (minimaOriginal : ∀ index, minima index = min
    ((if (bank.cell index).axis then (first index).im else (first index).re) ^ 2)
    ((if (bank.cell index).axis then (last index).im else (last index).re) ^ 2))
  (comparisons : DependentVector fun index : Fin leaves.length =>
    Comparison (preparations.get index).edge parameter)

/-- Adopt all nine supplied geometry caches in their original order and nominal parents.

The exact endpoint and constructor equations describe the actual retained
word, points and chord data. The original comparisons remain supplied
completed values; no source, point, curve, preparation or scan is replayed.
-/
def ofCaches : Chords bank parameter :=
  ⟨⟨word, wordOriginal, points, pointsOriginal, first, firstOriginal, last, lastOriginal⟩,
    curves, curvesOriginal, preparations, pivots, pivotsOriginal, minima, minimaOriginal, comparisons⟩

/-- Cache adoption retains the same supplied original physical interval word. -/
theorem ofCaches_word :
    (ofCaches bank word wordOriginal points pointsOriginal first last firstOriginal lastOriginal
    curves curvesOriginal preparations pivots pivotsOriginal minima minimaOriginal comparisons).word = word := by
  exact Eq.trans rfl rfl

/-- Cache adoption retains the same complete supplied shared cut-point vector. -/
theorem ofCaches_points :
    HEq ((ofCaches bank word wordOriginal points pointsOriginal first last firstOriginal lastOriginal
    curves curvesOriginal preparations pivots pivotsOriginal minima minimaOriginal comparisons).points)
      points := HEq.rfl

/-- Cache adoption retains the same supplied first endpoint vector. -/
theorem ofCaches_first :
    (ofCaches bank word wordOriginal points pointsOriginal first last firstOriginal lastOriginal
    curves curvesOriginal preparations pivots pivotsOriginal minima minimaOriginal comparisons).first = first := by
  exact Eq.trans rfl rfl

/-- Cache adoption retains the same supplied terminal endpoint vector. -/
theorem ofCaches_last :
    (ofCaches bank word wordOriginal points pointsOriginal first last firstOriginal lastOriginal
    curves curvesOriginal preparations pivots pivotsOriginal minima minimaOriginal comparisons).last = last := by
  exact Eq.trans rfl rfl

/-- Cache adoption retains the same supplied endpoint-chord curves. -/
theorem ofCaches_curves :
    (ofCaches bank word wordOriginal points pointsOriginal first last firstOriginal lastOriginal
    curves curvesOriginal preparations pivots pivotsOriginal minima minimaOriginal comparisons).curves = curves := by
  exact Eq.trans rfl rfl

/-- Cache adoption retains the same complete supplied dependent preparation bank. -/
theorem ofCaches_preparations :
    HEq ((ofCaches bank word wordOriginal points pointsOriginal first last firstOriginal lastOriginal
    curves curvesOriginal preparations pivots pivotsOriginal minima minimaOriginal comparisons).preparations)
      preparations := HEq.rfl

/-- Cache adoption retains the same original supplied pivot vector. -/
theorem ofCaches_pivots :
    (ofCaches bank word wordOriginal points pointsOriginal first last firstOriginal lastOriginal
    curves curvesOriginal preparations pivots pivotsOriginal minima minimaOriginal comparisons).pivots = pivots := by
  exact Eq.trans rfl rfl

/-- Cache adoption retains the same supplied actual endpoint-square minima. -/
theorem ofCaches_minima :
    (ofCaches bank word wordOriginal points pointsOriginal first last firstOriginal lastOriginal
    curves curvesOriginal preparations pivots pivotsOriginal minima minimaOriginal comparisons).minima = minima := by
  exact Eq.trans rfl rfl

/-- Cache adoption retains the same completed independent chord comparisons. -/
theorem ofCaches_comparisons :
    HEq ((ofCaches bank word wordOriginal points pointsOriginal first last firstOriginal lastOriginal
    curves curvesOriginal preparations pivots pivotsOriginal minima minimaOriginal comparisons).comparisons)
      comparisons := HEq.rfl

/-- Cache adoption retains each original independently scanned signed crossing count. -/
theorem ofCaches_crossings (index : Fin leaves.length) :
    ((ofCaches bank word wordOriginal points pointsOriginal first last firstOriginal lastOriginal
      curves curvesOriginal preparations pivots pivotsOriginal minima minimaOriginal comparisons).comparisons.get
        index).traversal.crossings = (comparisons.get index).traversal.crossings := by
  exact Eq.trans rfl rfl

/-- Adopting supplied scans retains the complete original nine-cache tuple in its same quadratic parameter.

All source-cover, endpoint, curve, preparation, pivot and minimum parents
remain the supplied objects. Only the comparison index varies; no source,
head, scanner or endpoint factory is evaluated by this adoption.
-/
theorem ofCaches_original :
    ofCaches bank word wordOriginal points pointsOriginal first last firstOriginal lastOriginal
      curves curvesOriginal preparations pivots pivotsOriginal minima minimaOriginal comparisons =
      (⟨⟨word, wordOriginal, points, pointsOriginal, first, firstOriginal, last, lastOriginal⟩,
        curves, curvesOriginal, preparations, pivots, pivotsOriginal, minima, minimaOriginal,
        comparisons⟩ : Chords bank parameter) := by
  exact Eq.trans rfl rfl

end Adoption

section Construction

variable (bank)

/-- Construct the genuinely missing shared cuts, endpoint chords and independent scans once.

The original exhaustive source bank supplies the source preparations,
strict cells and interval order. True denominator-domain evidence proves
whole-chord clearance; each new comparison consumes its saved chord and
endpoint-square minimum. The final tuple follows the same supplied-cache
adoption branch and does not construct source programs or observations.
-/
def prepare (domain : ∀ index : Fin leaves.length, ∀ time,
    (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0) : Chords bank := by
  let word : Word bank := ⟨List.ofFn physical, rfl⟩
  let points : Points bank word := ⟨vectorOfFn (fun index =>
    curve.point (Chain.endpoint word.val interval.upper index)), vectorOfFn_apply _⟩
  let first : First bank word points := ⟨vectorOfFn (fun index => points.val
    (Fin.cast ((congrArg List.length word.property).trans length_ofFn).symm index).castSucc),
      vectorOfFn_apply _⟩
  let last : Last bank word points := ⟨vectorOfFn (fun index => points.val
    (Fin.cast ((congrArg List.length word.property).trans length_ofFn).symm index).succ),
      vectorOfFn_apply _⟩
  let curves : Curves first.val last.val := ⟨vectorOfFn (fun index =>
    Line.segment (first.val index) (last.val index)), vectorOfFn_apply _⟩
  let differentials := DependentVector.ofFn (fun index : Fin leaves.length =>
    RationalCurve.Differential.ofCurve (curves.val index))
  let preparations : Preparations curves.val := DependentVector.ofFn (fun index : Fin leaves.length =>
    Prepared.ofDifferential (differentials.get index) 0 1)
  let pivots : Pivots bank curves.val preparations := ⟨vectorOfFn (fun index =>
    if (bank.cell index).axis then (preparations.get index).edge.imagPart else
      (preparations.get index).edge.realPart), vectorOfFn_apply _⟩
  let minima : Minima bank first.val last.val := ⟨vectorOfFn (fun index => min
    ((if (bank.cell index).axis then (first.val index).im else (first.val index).re) ^ 2)
    ((if (bank.cell index).axis then (last.val index).im else (last.val index).re) ^ 2)), vectorOfFn_apply _⟩
  let comparisons : Comparisons curves.val preparations := DependentVector.ofFn (fun index : Fin leaves.length =>
    (sourceAt bank index).halfPlane_segment_comparison (cellAt bank index)
      ⟨⟨first.val index, last.val index, curves.val index, preparations.get index,
          pivots.val index, minima.val index⟩,
        ⟨firstEndpoint bank word points first index, lastEndpoint bank word points last index,
          domain index, curves.property index,
          (pivots.property index).trans (congrArg (fun axis : Bool =>
            if axis then (preparations.get index).edge.imagPart else
              (preparations.get index).edge.realPart) (cellAt_axis bank index).symm),
          (minima.property index).trans (congrArg (fun axis : Bool => min
            ((if axis then (first.val index).im else (first.val index).re) ^ 2)
            ((if axis then (last.val index).im else (last.val index).re) ^ 2)) (cellAt_axis bank index).symm)⟩⟩)
  exact ofCaches bank word.val word.property points.val points.property first.val last.val
    first.property last.property curves.val curves.property preparations pivots.val pivots.property
    minima.val minima.property comparisons

end Construction

/-- The same source-cell view retains its original strict certificate's exact squared-floor reading.

Endpoint and cleared-edge adoption transports the retained certificate;
this law permits reading an already cached floor without reevaluating its
sample polynomial or whole-cell coefficient bound.
-/
theorem cell_squaredFloor (index : Fin leaves.length) :
    (actual.cell index).pivotCertificate.squaredFloor = (bank.cell index).pivotCertificate.squaredFloor := by
  dsimp only [cell, cellAt]
  exact (bank.cell index).cast_squaredFloor (sourceAt_edge bank index).symm

/-- The original initial cut index retains the same physical occurrence number. -/
private theorem starts_val_proof (index : Fin leaves.length) : (actual.starts index).val = index.val := rfl

/-- Read the original source occurrence number of the same retained initial cut index. -/
theorem starts_val (index : Fin leaves.length) : (actual.starts index).val = index.val :=
  starts_val_proof actual index

/-- The original terminal cut index retains the next physical occurrence number. -/
private theorem finishes_val_proof (index : Fin leaves.length) : (actual.finishes index).val = index.val + 1 := rfl

/-- Read the genuine next shared-cut number of the same retained physical chord occurrence. -/
theorem finishes_val (index : Fin leaves.length) : (actual.finishes index).val = index.val + 1 :=
  finishes_val_proof actual index

/-- The retained physical chord word has the complete signed count of its original independent root scan.

The source bank keeps the same actual root cover through only its exact
interval transport. Original compared-leaf provenance identifies each
strict source occurrence and its already retained preparation. Genuine
quotient domains and shared physical cuts then compare every independent
chord scan with that source occurrence. The original resolution telescope
supplies the whole count, preserving cuts, axis endpoints and all signed
multiplicities; no desired count or source-output relation is supplied.
-/
theorem crossings (whole : Comparison prepared.edge parameter)
    (intervalOriginal : whole.interval = interval)
    (coverOriginal : cover = Eq.ndrec (motive := fun span => Path.Cover prepared.edge span)
      whole.traversal.cover intervalOriginal)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0) :
    (actual.positions.map (fun index => (actual.comparisons.get index).traversal.crossings)).foldr Int.add 0 =
      whole.traversal.crossings := by
  cases intervalOriginal
  cases coverOriginal
  let compared := whole.resolution.comparedLeaves whole.traversal.positive
    whole.traversal.initial whole.traversal.terminal
  have inventory : compared.map (fun entry => entry.1.coverLeaf) = leaves := by
    have original := whole.resolution.comparedLeaves_cover whole.traversal.positive
      whole.traversal.initial whole.traversal.terminal
    rewrite [← whole.cover_eq] at original
    exact original.trans bank.leaves_original.symm
  have count : leaves.length = compared.length := by
    have original := congrArg List.length inventory
    rewrite [Map.length_map] at original
    exact original.symm
  let entries : Fin leaves.length → Resolution.LeafComparison prepared.edge parameter := fun index =>
    compared[(Fin.cast count index).val]'(Fin.cast count index).isLt
  have entry_original (index : Fin leaves.length) : (entries index).1.coverLeaf = leaves[index.val]'index.isLt := by
    have bound : (Fin.cast count index).val < (compared.map (fun entry => entry.1.coverLeaf)).length := by
      rewrite [Map.length_map]
      exact (Fin.cast count index).isLt
    have mapped := Map.getElem_map (fun entry => entry.1.coverLeaf) compared
      (Fin.cast count index).val (Fin.cast count index).isLt bound
    exact mapped.symm.trans (getElem_congr inventory (Eq.refl (Fin.cast count index).val) bound)
  have entriesOriginal : List.ofFn entries = whole.resolution.comparedLeaves whole.traversal.positive
      whole.traversal.initial whole.traversal.terminal :=
    (ofFn_map_cast compared count (fun entry => entry)).trans (Map.map_id compared)
  let sourcePreparations := DependentVector.ofFn (fun index : Fin leaves.length => actual.source index)
  have edgeOriginal (index : Fin leaves.length) :
      prepared.edge.restrict (entries index).1.1.lower (entries index).1.1.upper =
        (sourcePreparations.get index).edge := by
    have actualEdge := congrArg (fun leaf : Path.Cover.Leaf prepared.edge =>
      prepared.edge.restrict leaf.1.lower leaf.1.upper) (entry_original index)
    have preparedEdge := congrArg
      (fun value : Prepared curve (physical index).start (physical index).finish => value.edge)
        (bank.pieces_original index)
    have endpoints := congrArg (fun span : Partition.Interval =>
      prepared.edge.restrict span.start span.finish) (bank.physical_original index)
    have stored := (actual.source_edge index).trans (preparedEdge.trans endpoints)
    exact actualEdge.trans (stored.symm.trans
      (congrArg Prepared.edge (DependentVector.ofFn_get (fun leaf => actual.source leaf) index)).symm)
  let sourceScans := DependentVector.ofFn (fun index : Fin leaves.length =>
    (entries index).2.cast (edgeOriginal index))
  have sourceInterval (index : Fin leaves.length) :
      (sourceScans.get index).interval = (leaves[index.val]'index.isLt).1 := by
    have member : entries index ∈ compared := List.getElem_mem _
    have original := whole.resolution.comparedLeaves_entry whole.traversal.positive
      whole.traversal.initial whole.traversal.terminal (entries index) member
    rewrite [show sourceScans.get index = (entries index).2.cast (edgeOriginal index) from
      DependentVector.ofFn_get _ index]
    exact (Comparison.cast_interval _ _).trans
      (original.1.trans (congrArg (fun leaf : Path.Cover.Leaf prepared.edge => leaf.1) (entry_original index)))
  let sourceCells : DependentVector (fun index : Fin leaves.length =>
      Path.HalfPlane (sourcePreparations.get index).edge (sourceScans.get index).interval) :=
    DependentVector.ofFn (fun index => Eq.mp
      (congrArg₂ Path.HalfPlane
        (congrArg Prepared.edge (DependentVector.ofFn_get (fun leaf => actual.source leaf) index)).symm
        (sourceInterval index).symm) (actual.cell index))
  rewrite [actual.positions_original]
  exact prepared.cover_segment_crossings whole entries entriesOriginal (fun _ => curve)
    (fun index => (leaves[index.val]'index.isLt).1.lower)
    (fun index => (leaves[index.val]'index.isLt).1.upper)
    sourcePreparations edgeOriginal sourceScans (fun index => DependentVector.ofFn_get _ index)
    sourceCells (fun index time inside => domain index time (by rewrite [sourceInterval index] at inside; exact inside))
    actual.first actual.last
    (fun index => (actual.first_point index).trans
      (congrArg curve.point (congrArg Interval.Bounds.lower (sourceInterval index)).symm))
    (fun index => (actual.last_point index).trans
      (congrArg curve.point (congrArg Interval.Bounds.upper (sourceInterval index)).symm))
    actual.curves actual.curves_original actual.preparations actual.comparisons

section QuadraticConstruction

open Purelib.Data.Rat.Fraction.Order

/-- Unit endpoint equations identify the same complete rational bounds record. -/
private theorem unitBounds (bounds : Interval.Bounds)
    (initial : bounds.lower = 0) (terminal : bounds.upper = 1) : bounds = ⟨0, 1, by decide⟩ := by
  cases bounds with
  | mk lower upper ordered =>
      cases initial
      cases terminal
      rfl

/-- A common lower endpoint bound persists along the original unit affine segment. -/
private theorem affineLower (first last magnitude time : Rational)
    (firstBound : magnitude ≤ first) (lastBound : magnitude ≤ last)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    magnitude ≤ first + time * (last - first) := by
  have complement := Arithmetic.sub_nonneg_direct upper
  have firstPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct firstBound complement
  have lastPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct lastBound lower
  exact (show magnitude = (1 - time) * magnitude + time * magnitude by ring1).trans_le
    ((Arithmetic.add_le_add_direct firstPaid lastPaid).trans_eq (by ring1))

/-- The original source's endpoint signs give a full-unit signed bound on its actual prepared chord. -/
private def chordCoordinateBound {curve : RationalCurve} {interval : Interval.Bounds}
    (source : Prepared curve interval.lower interval.upper)
    (cell : Path.HalfPlane source.edge interval) (first last : Canonical)
    (firstOriginal : first = curve.point interval.lower) (lastOriginal : last = curve.point interval.upper)
    (domain : ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0)
    (target : RationalCurve) (targetOriginal : target = Line.segment first last)
    (chord : Prepared target 0 1) :
    Path.CoordinateBound chord.edge (⟨0, 1, by decide⟩ : Interval.Bounds) cell.axis := by
  let a := if cell.axis then first.im else first.re
  let b := if cell.axis then last.im else last.re
  have signs := source.segment_endpoint_floor cell.axis cell.pivot cell.pivot_axis cell.pivotCertificate
    first last firstOriginal lastOriginal
    (domain interval.lower ⟨Basic.le_refl _, interval.valid⟩)
    (domain interval.upper ⟨interval.valid, Basic.le_refl _⟩)
    (min (a ^ 2) (b ^ 2)) rfl
  have product : 0 < a * b := signs.2.2.2
  have affine (time : Rational) : (Path.coordinate chord.edge cell.axis).eval time = a + time * (b - a) := by
    cases targetOriginal
    cases axis : cell.axis with
    | false =>
        simpa only [-eq_self, -iff_self, a, b, axis, Path.coordinate,
          ite_eq_right (by decide : (false : Bool) ≠ true)] using
          Line.segment_edge_real first last chord time
    | true =>
        simpa only [-eq_self, -iff_self, a, b, axis, Path.coordinate,
          ite_eq_left (rfl : (true : Bool) = true)] using
          Line.segment_edge_imaginary first last chord time
  by_cases positive : 0 < a
  · have bPositive : 0 < b := Arithmetic.positive_of_mul_pos_right_pos
      (by simpa only [-eq_self, -iff_self, Data.Rat.Fraction.Field.mul_comm] using product) positive
    refine .lower (min a b) (Basic.lt_min positive bPositive) ?_
    intro time inside
    rw [affine]
    exact affineLower a b (min a b) time (Basic.min_le_left _ _)
      (Basic.min_le_right _ _) inside.1 inside.2
  · have aNegative : a < 0 := by
      rcases lt_trichotomy a 0 with negative | zero | positive'
      · exact negative
      · rw [zero, Data.Rat.Fraction.Field.zero_mul_direct] at product
        exact (lt_irrefl 0 product).elim
      · exact (positive positive').elim
    have bNegative : b < 0 := Arithmetic.negative_of_mul_pos_right_neg
      (by simpa only [-eq_self, -iff_self, Data.Rat.Fraction.Field.mul_comm] using product) aNegative
    have negA : 0 < -a := by
      simpa only [-eq_self, -iff_self, neg_zero] using Arithmetic.neg_lt_neg_direct aNegative
    have negB : 0 < -b := by
      simpa only [-eq_self, -iff_self, neg_zero] using Arithmetic.neg_lt_neg_direct bNegative
    refine .upper (min (-a) (-b)) (Basic.lt_min negA negB) ?_
    intro time inside
    rw [affine]
    have bound := affineLower (-a) (-b) (min (-a) (-b)) time
      (Basic.min_le_left _ _) (Basic.min_le_right _ _)
      inside.1 inside.2
    have reversed := Arithmetic.neg_le_neg_direct bound
    exact (show a + time * (b - a) = -(-a + time * (-b - -a)) by ring1).trans_le reversed

/-- Adopt the actual signed chord cover while retaining its independent source clearance. -/
private def coordinateQuadratic {curve : RationalCurve} {interval : Interval.Bounds}
    (source : Prepared curve interval.lower interval.upper)
    (cell : Path.HalfPlane source.edge interval) (first last : Canonical)
    (firstOriginal : first = curve.point interval.lower) (lastOriginal : last = curve.point interval.upper)
    (domain : ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0)
    (target : RationalCurve) (targetOriginal : target = Line.segment first last)
    (chord : Prepared target 0 1) (pivot : CoordinatePolynomial)
    (pivotOriginal : pivot = if cell.axis then chord.edge.imagPart else chord.edge.realPart)
    (minimum : Rational) (minimumOriginal : minimum =
      min ((if cell.axis then first.im else first.re) ^ 2) ((if cell.axis then last.im else last.re) ^ 2))
    (parameter : Rational) (positive : 0 < parameter) : Comparison chord.edge parameter := by
  let clearance := source.halfPlane_segment_clearance cell
    ⟨⟨first, last, target, chord, pivot, minimum⟩,
      ⟨firstOriginal, lastOriginal, domain, targetOriginal, pivotOriginal, minimumOriginal⟩⟩
  let bound := chordCoordinateBound source cell first last firstOriginal lastOriginal domain target targetOriginal chord
  let half : Path.HalfPlane chord.edge (⟨0, 1, by decide⟩ : Interval.Bounds) := by
    cases axis : cell.axis with
    | false => exact .realBound (Eq.mp (congrArg
        (Path.CoordinateBound chord.edge (⟨0, 1, by decide⟩ : Interval.Bounds)) axis) bound)
    | true => exact .imaginaryBound (Eq.mp (congrArg
        (Path.CoordinateBound chord.edge (⟨0, 1, by decide⟩ : Interval.Bounds)) axis) bound)
  have proper : chord.edge.start < chord.edge.stop := by
    rewrite [chord.edge_start, chord.edge_stop]
    decide
  have original : (⟨chord.edge.start, chord.edge.stop, proper.le⟩ : Interval.Bounds) = ⟨0, 1, by decide⟩ :=
    unitBounds _ chord.edge_start chord.edge_stop
  let cover : Path.Cover chord.edge ⟨chord.edge.start, chord.edge.stop, proper.le⟩ :=
    Eq.ndrec (motive := fun span : Interval.Bounds => Path.Cover chord.edge span)
      (Path.Cover.cell half) original.symm
  let retained := Eq.ndrec (motive := fun span : Interval.Bounds =>
    Polynomial.Clearance.Pair.Basic.Certificate chord.edge.realPart chord.edge.imagPart span)
      clearance original.symm
  exact Comparison.ofCoordinateCover positive proper cover retained

/-- Genuine source half-plane clearance supplies the independent scan in its positive quadratic parameter. -/
private def scanQuadratic {curve : RationalCurve} {interval : Interval.Bounds}
    (source : Prepared curve interval.lower interval.upper)
    (cell : Path.HalfPlane source.edge interval) (first last : Canonical)
    (firstOriginal : first = curve.point interval.lower) (lastOriginal : last = curve.point interval.upper)
    (domain : ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0)
    (target : RationalCurve) (targetOriginal : target = Line.segment first last)
    (chord : Prepared target 0 1) (pivot : CoordinatePolynomial)
    (pivotOriginal : pivot = if cell.axis then chord.edge.imagPart else chord.edge.realPart)
    (minimum : Rational) (minimumOriginal : minimum =
      min ((if cell.axis then first.im else first.re) ^ 2) ((if cell.axis then last.im else last.re) ^ 2))
    (parameter : Rational) (positive : 0 < parameter) : Comparison chord.edge parameter := by
  let clearance := source.halfPlane_segment_clearance cell
    ⟨⟨first, last, target, chord, pivot, minimum⟩,
      ⟨firstOriginal, lastOriginal, domain, targetOriginal, pivotOriginal, minimumOriginal⟩⟩
  have proper : chord.edge.start < chord.edge.stop := by
    rewrite [chord.edge_start, chord.edge_stop]
    decide
  have original : (⟨chord.edge.start, chord.edge.stop, proper.le⟩ : Interval.Bounds) = ⟨0, 1, by decide⟩ :=
    unitBounds _ chord.edge_start chord.edge_stop
  let retained := Eq.ndrec (motive := fun span : Interval.Bounds =>
    Polynomial.Clearance.Pair.Basic.Certificate chord.edge.realPart chord.edge.imagPart span)
      clearance original.symm
  exact Comparison.ofClearance chord.edge positive proper retained

variable (bank)

/-- Construct retained endpoint chords with selected direct covers in a positive quadratic parameter.

The original physical cover, shared cuts, endpoint curves, differentials,
preparations and strict-axis minima follow the original geometric branch.
Each selected leaf uses its original chord and source evidence to construct
its comparison; other leaves retain the clearance-backed scan.
-/
def prepareQuadraticSelecting (direct : Fin leaves.length → Bool)
    (parameter : Rational) (positive : 0 < parameter)
    (domain : ∀ index : Fin leaves.length, ∀ time,
    (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0) : Chords bank parameter := by
  let word : Word bank := ⟨List.ofFn physical, rfl⟩
  let points : Points bank word := ⟨vectorOfFn (fun index =>
    curve.point (Chain.endpoint word.val interval.upper index)), vectorOfFn_apply _⟩
  let first : First bank word points := ⟨vectorOfFn (fun index => points.val
    (Fin.cast ((congrArg List.length word.property).trans length_ofFn).symm index).castSucc),
      vectorOfFn_apply _⟩
  let last : Last bank word points := ⟨vectorOfFn (fun index => points.val
    (Fin.cast ((congrArg List.length word.property).trans length_ofFn).symm index).succ),
      vectorOfFn_apply _⟩
  let curves : Curves first.val last.val := ⟨vectorOfFn (fun index =>
    Line.segment (first.val index) (last.val index)), vectorOfFn_apply _⟩
  let differentials := DependentVector.ofFn (fun index : Fin leaves.length =>
    RationalCurve.Differential.ofCurve (curves.val index))
  let preparations : Preparations curves.val := DependentVector.ofFn (fun index : Fin leaves.length =>
    Prepared.ofDifferential (differentials.get index) 0 1)
  let pivots : Pivots bank curves.val preparations := ⟨vectorOfFn (fun index =>
    if (bank.cell index).axis then (preparations.get index).edge.imagPart else
      (preparations.get index).edge.realPart), vectorOfFn_apply _⟩
  let minima : Minima bank first.val last.val := ⟨vectorOfFn (fun index => min
    ((if (bank.cell index).axis then (first.val index).im else (first.val index).re) ^ 2)
    ((if (bank.cell index).axis then (last.val index).im else (last.val index).re) ^ 2)), vectorOfFn_apply _⟩
  let comparisons : Comparisons curves.val preparations parameter :=
    DependentVector.ofFn (fun index : Fin leaves.length =>
    (if direct index then coordinateQuadratic else scanQuadratic)
      (sourceAt bank index) (cellAt bank index) (first.val index) (last.val index)
      (firstEndpoint bank word points first index)
      (lastEndpoint bank word points last index) (domain index) (curves.val index) (curves.property index)
      (preparations.get index) (pivots.val index)
      ((pivots.property index).trans (congrArg (fun axis : Bool =>
        if axis then (preparations.get index).edge.imagPart else
          (preparations.get index).edge.realPart) (cellAt_axis bank index).symm))
      (minima.val index) ((minima.property index).trans (congrArg (fun axis : Bool => min
        ((if axis then (first.val index).im else (first.val index).re) ^ 2)
        ((if axis then (last.val index).im else (last.val index).re) ^ 2)) (cellAt_axis bank index).symm))
      parameter positive)
  exact ofCaches bank word.val word.property points.val points.property first.val last.val
    first.property last.property curves.val curves.property preparations pivots.val pivots.property
    minima.val minima.property comparisons

/-- Construct the original independently scanned chord bank without selecting a direct cover. -/
def prepareQuadratic (parameter : Rational) (positive : 0 < parameter)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0) : Chords bank parameter :=
  prepareQuadraticSelecting bank (fun _ => false) parameter positive domain

/-- The positive-parameter constructor retains every complete original geometric cache.

Only the independent comparison bank changes. These equalities cover the
word and all seven dependent endpoint, curve, preparation, pivot and
minimum caches, including their original retained certificates.
-/
theorem prepareQuadratic_geometry (parameter : Rational) (positive : 0 < parameter)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0) :
    let actual := prepareQuadratic bank parameter positive domain
    let original := prepare bank domain
    actual.word = original.word ∧ HEq actual.points original.points ∧
    actual.first = original.first ∧ actual.last = original.last ∧
    actual.curves = original.curves ∧ HEq actual.preparations original.preparations ∧
    actual.pivots = original.pivots ∧ actual.minima = original.minima := by
  exact ⟨rfl, HEq.rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl⟩

/-- Every new positive-parameter comparison retains its actual unit chord interval. -/
theorem prepareQuadratic_interval (parameter : Rational) (positive : 0 < parameter)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0)
    (index : Fin leaves.length) :
    ((prepareQuadratic bank parameter positive domain).comparisons.get index).interval = ⟨0, 1, by decide⟩ := by
  let actual := prepareQuadratic bank parameter positive domain
  exact unitBounds _ ((actual.comparisons.get index).start_eq.trans (actual.preparations.get index).edge_start)
    ((actual.comparisons.get index).stop_eq.trans (actual.preparations.get index).edge_stop)

end QuadraticConstruction

section RetainedQuadraticGeometry

variable {oldRaw : RationalPolynomial} {oldFloor oldUpper oldNumeratorFactor oldParameter : Rational}
  {oldBank : CoverSources prepared interval cover leaves physical
    oldRaw oldFloor oldUpper oldNumeratorFactor}
  (bank) (original : Chords oldBank oldParameter)

/-- Scan a retained endpoint-chord geometry bank in another positive quadratic parameter.

The supplied word, cut points, endpoints, curves, preparations, pivots and
minima are read directly. Only their source-bank axis certificates are
transported. Each genuinely missing comparison scans that same original
chord from its source half-plane clearance; no geometric or source factory
is replayed.
-/
def prepareQuadraticOfGeometry (parameter : Rational) (positive : 0 < parameter)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0) :
    Chords bank parameter := by
  have axes (index : Fin leaves.length) : (oldBank.cell index).axis = (bank.cell index).axis :=
    (oldBank.cell_axis index).trans (bank.cell_axis index).symm
  let comparisons : Comparisons original.curves original.preparations parameter :=
    DependentVector.ofFn (fun index : Fin leaves.length =>
      scanQuadratic (original.source index) (original.cell index)
        (original.first index) (original.last index) (original.first_point index) (original.last_point index)
        (domain index) (original.curves index) (original.curves_original index)
        (original.preparations.get index) (original.pivots index)
        ((original.pivots_original index).trans (congrArg (fun axis : Bool =>
          if axis then (original.preparations.get index).edge.imagPart else
            (original.preparations.get index).edge.realPart) (original.cell_axis index).symm))
        (original.minima index) ((original.minima_original index).trans (congrArg (fun axis : Bool => min
          ((if axis then (original.first index).im else (original.first index).re) ^ 2)
          ((if axis then (original.last index).im else (original.last index).re) ^ 2))
            (original.cell_axis index).symm)) parameter positive)
  exact ofCaches bank original.word original.word_original original.points original.points_original
    original.first original.last original.first_original original.last_original
    original.curves original.curves_original original.preparations original.pivots
    (fun index => (original.pivots_original index).trans (congrArg (fun axis : Bool =>
      if axis then (original.preparations.get index).edge.imagPart else
        (original.preparations.get index).edge.realPart) (axes index))) original.minima
    (fun index => (original.minima_original index).trans (congrArg (fun axis : Bool => min
      ((if axis then (original.first index).im else (original.first index).re) ^ 2)
      ((if axis then (original.last index).im else (original.last index).re) ^ 2)) (axes index))) comparisons

/-- Retained-geometry scanning preserves every supplied geometric cache without rebuilding it.

The new parameter-indexed comparison bank is separate. Source-bank proof
transport changes neither the retained arrays nor the complete dependent
preparation values, including their original derivative and cleared paths.
-/
theorem prepareQuadraticOfGeometry_original (parameter : Rational) (positive : 0 < parameter)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0) :
    let actual := prepareQuadraticOfGeometry bank original parameter positive domain
    actual.word = original.word ∧ HEq actual.points original.points ∧
    actual.first = original.first ∧ actual.last = original.last ∧ actual.curves = original.curves ∧
    HEq actual.preparations original.preparations ∧ actual.pivots = original.pivots ∧
    actual.minima = original.minima := by
  exact ⟨rfl, HEq.rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl⟩

/-- Scans of supplied retained chord geometry keep the original unit parameter endpoints. -/
theorem prepareQuadraticOfGeometry_interval (parameter : Rational) (positive : 0 < parameter)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0)
    (index : Fin leaves.length) :
    ((prepareQuadraticOfGeometry bank original parameter positive domain).comparisons.get index).interval =
      ⟨0, 1, by decide⟩ := by
  let actual := prepareQuadraticOfGeometry bank original parameter positive domain
  exact unitBounds _ ((actual.comparisons.get index).start_eq.trans (actual.preparations.get index).edge_start)
    ((actual.comparisons.get index).stop_eq.trans (actual.preparations.get index).edge_stop)

end RetainedQuadraticGeometry

section QuadraticSources

open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial
open Purelib.Data.Rat.Geometric
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Pair the same original physical curve with its retained endpoint chord. -/
abbrev pairedCurves (index : Fin leaves.length) : Fin 2 → RationalCurve :=
  Fin.cases curve (fun _ => actual.curves index)

/-- Pair the actual original physical leaf interval with the retained chord's unit interval. -/
abbrev pairedIntervals (_actual : Chords bank parameter) (index : Fin leaves.length) : Fin 2 → Interval.Bounds :=
  Fin.cases (leaves[index.val]'index.isLt).1 (fun _ => ⟨0, 1, by decide⟩)

/-- Pair the exact supplied source and chord preparations without rebuilding either cache. -/
abbrev pairedPreparations (index : Fin leaves.length) : ∀ side,
    Prepared (actual.pairedCurves index side) (actual.pairedIntervals index side).lower
      (actual.pairedIntervals index side).upper :=
  Fin.cases (actual.source index) (fun _ => actual.preparations.get index)

/-- Original physical-source admissions transport only their exact retained endpoint indices. -/
theorem source_admitted (partials : VectorData CoordinatePolynomial 2)
    (partialsOriginal : partials = prepared.edge.derivatives)
    (rawOriginal : raw = prepared.turningExpression partials parameter)
    (defined : ∀ index time, 0 ≤ time → time ≤ 1 → curve.denominatorAt
      ((physical index).start + ((physical index).finish - (physical index).start) * time) ≠ 0)
    (positive : 0 < parameter) (index : Fin leaves.length) :
    (bank.sources.get index).program.Admits ((actual.source index).turningCoefficient parameter) := by
  have original := bank.admitted partials partialsOriginal rawOriginal defined index positive
  have transported (span : Partition.Interval) (same : physical index = span) :
      (bank.sources.get index).program.Admits
        ((Eq.ndrec (motive := fun target : Partition.Interval => Prepared curve target.start target.finish)
          (bank.pieces.get index) same).turningCoefficient parameter) := by
    cases same
    exact original
  exact transported _ (bank.physical_original index)

variable (index : Fin leaves.length) (positive : 0 < parameter)
  (domain : ∀ time, (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0)
  (expression : RationalPolynomial)
  (expressionOriginal : expression = Line.turningExpression (actual.first index) (actual.last index)
    parameter 0 1)
  (ceiling : Rational)
  (ceilingOriginal : ceiling =
    (⟨(actual.first index).re, (actual.first index).im⟩ : Algebra.Quadratic.Pair Rational parameter).norm +
      (⟨(actual.last index).re, (actual.last index).im⟩ : Algebra.Quadratic.Pair Rational parameter).norm)
  (numeratorBound : Rational)
  (numeratorOriginal : numeratorBound = ((1 - 0) *
    ((actual.first index).re * (actual.last index).im - (actual.first index).im * (actual.last index).re)) ^ 2)

/-- The exact original rational-source owner for the retained positive-parameter endpoint chord.

Only the actual expression and numerical caches vary. Its genuine bounds
come from the same source strict cell, physical endpoint equations and
original chord preparation, including the actual selected coordinate.
-/
abbrev QuadraticSource := RefinementProgram.RationalSource expression
  (min 1 parameter * actual.minima index) ceiling numeratorBound
  (quadratic_halfPlane_segment_bounds (actual.source index) (actual.cell index)
    ⟨⟨actual.first index, actual.last index, actual.curves index, actual.preparations.get index,
        actual.pivots index, actual.minima index⟩,
      ⟨actual.first_point index, actual.last_point index, domain, actual.curves_original index,
        actual.pivots_source index, actual.minima_source index⟩⟩
    parameter positive expression expressionOriginal ceiling ceilingOriginal numeratorBound numeratorOriginal)

variable (reciprocal : Rational) (reciprocalOriginal : reciprocal = ceiling⁻¹)
  (scaledNumerator residual : ScalarPolynomial)
  (scaledOriginal : scaledNumerator = Polynomial.Ascending.Rational.Basic.scale reciprocal expression.numerator)
  (residualOriginal : residual = Polynomial.Ascending.Rational.Reciprocal.residual
    expression.denominator reciprocal)
  (block : Nat) (blockOriginal : block = Contraction.block (min 1 parameter * actual.minima index) ceiling)

/-- Construct only a missing chord programme from its original supplied coefficient and reciprocal caches.

The actual chord geometry derives the bounds. The retained expression,
reciprocal, scaled numerator, residual and contraction block are adopted
once, and the original rational programme constructor computes only the
missing programme; no curve, preparation, scan or observation runs.
-/
def prepareQuadraticSource : actual.QuadraticSource index positive domain expression expressionOriginal
    ceiling ceilingOriginal numeratorBound numeratorOriginal := by
  let bounds := quadratic_halfPlane_segment_bounds (actual.source index) (actual.cell index)
    ⟨⟨actual.first index, actual.last index, actual.curves index, actual.preparations.get index,
        actual.pivots index, actual.minima index⟩,
      ⟨actual.first_point index, actual.last_point index, domain, actual.curves_original index,
        actual.pivots_source index, actual.minima_source index⟩⟩
    parameter positive expression expressionOriginal ceiling ceilingOriginal numeratorBound numeratorOriginal
  let program := RefinementProgram.ofRationalCaches expression (min 1 parameter * actual.minima index)
    ceiling numeratorBound reciprocal bounds reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal
    block blockOriginal
  exact RefinementProgram.RationalSource.ofCaches expression (min 1 parameter * actual.minima index)
    ceiling numeratorBound bounds reciprocal reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal
    block blockOriginal program rfl

/-- Actual chord-source cache construction retains all four supplied numerical cache fields. -/
theorem prepareQuadraticSource_original :
    let source := prepareQuadraticSource actual index positive domain expression expressionOriginal
      ceiling ceilingOriginal numeratorBound numeratorOriginal reciprocal reciprocalOriginal
      scaledNumerator residual scaledOriginal residualOriginal block blockOriginal
    source.reciprocal = reciprocal ∧ source.scaledNumerator = scaledNumerator ∧ source.residual = residual ∧
      source.block = block := by
  dsimp only [prepareQuadraticSource]
  have saved := RefinementProgram.RationalSource.ofCaches_original expression
    (min 1 parameter * actual.minima index) ceiling numeratorBound
    (quadratic_halfPlane_segment_bounds (actual.source index) (actual.cell index)
      ⟨⟨actual.first index, actual.last index, actual.curves index, actual.preparations.get index,
          actual.pivots index, actual.minima index⟩,
        ⟨actual.first_point index, actual.last_point index, domain, actual.curves_original index,
          actual.pivots_source index, actual.minima_source index⟩⟩
      parameter positive expression expressionOriginal ceiling ceilingOriginal numeratorBound numeratorOriginal)
    reciprocal reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal _ rfl
  exact ⟨saved.1, saved.2.1, saved.2.2.1, saved.2.2.2.1⟩

/-- Every retained geometric chord source admits its actual original prepared coefficient. -/
theorem quadraticSource_admitted
    (source : actual.QuadraticSource index positive domain expression expressionOriginal
      ceiling ceilingOriginal numeratorBound numeratorOriginal) :
    source.program.Admits ((actual.preparations.get index).turningCoefficient parameter) :=
  quadratic_halfPlane_segment_admitted (actual.source index) (actual.cell index)
    ⟨⟨actual.first index, actual.last index, actual.curves index, actual.preparations.get index,
        actual.pivots index, actual.minima index⟩,
      ⟨actual.first_point index, actual.last_point index, domain, actual.curves_original index,
        actual.pivots_source index, actual.minima_source index⟩⟩
    parameter positive expression expressionOriginal ceiling ceilingOriginal numeratorBound numeratorOriginal source

/-- Compare the actual original physical leaf source with its retained chord source through supplied observations.

The original physical source equation and chord-source bounds derive both
admissions. Actual retained derivative and weighted quotient caches supply
the two genuine parameter maps; the same strict source cell derives their
floors, ranges and endpoint agreement. Only the paid local comparison and
small numerical budget vectors are computed, with both supplied original
observation controllers retained.
-/
def quadratic_output_equivalent_ofObservations
    (source : actual.QuadraticSource index positive domain expression expressionOriginal
      ceiling ceilingOriginal numeratorBound numeratorOriginal)
    (rootPartials : VectorData CoordinatePolynomial 2) (rootPartialsOriginal : rootPartials = prepared.edge.derivatives)
    (rawOriginal : raw = prepared.turningExpression rootPartials parameter)
    (defined : ∀ index time, 0 ≤ time → time ≤ 1 → curve.denominatorAt
      ((physical index).start + ((physical index).finish - (physical index).start) * time) ≠ 0)
    (partials : Fin 2 → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ side, partials side = (actual.pairedPreparations index side).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin 2 → CoordinatePolynomial)
    (pivotsOriginal : ∀ side, pivots side = if (actual.cell index).axis then
      (actual.pairedPreparations index side).edge.imagPart else (actual.pairedPreparations index side).edge.realPart)
    (transversesOriginal : ∀ side, transverses side = if (actual.cell index).axis then
      DensePolynomial.scale (-1 / parameter)
        (actual.pairedPreparations index side).edge.realPart else (actual.pairedPreparations index side).edge.imagPart)
    (pivotDerivativesOriginal : ∀ side,
      pivotDerivatives side = Polynomial.Dense.Derivative.derivative (pivots side))
    (transverseDerivativesOriginal : ∀ side,
      transverseDerivatives side = Polynomial.Dense.Derivative.derivative (transverses side))
    (values : ∀ side, Quotient.Values (transverses side) (pivots side)
      (transverseDerivatives side) (pivotDerivatives side) (actual.pairedIntervals index side))
    (radius factor : Rational)
    (radiusOriginal : radius = (values 0).numeratorBounds.value / (actual.cell index).pivotCertificate.squaredFloor + 1)
    (factorOriginal : factor = 1 / (2 * radius)) (common : RefinementProgram)
    (commonAdmitted : common.Admits (fun time =>
      (⟨2 * radius / (1 + parameter * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical)))
    (sourceObservation : (bank.sources.get index).program.Observation) (targetObservation :
      source.program.Observation) :
    NamedEquivalent sourceObservation.output.name targetObservation.output.name := by
  let programs : Fin 2 → RefinementProgram := Fin.cases (bank.sources.get index).program (fun _ => source.program)
  have admitted : ∀ side, (programs side).Admits
      ((actual.pairedPreparations index side).turningCoefficient parameter) :=
    Fin.cases (actual.source_admitted rootPartials rootPartialsOriginal rawOriginal defined positive index)
      (fun _ => quadraticSource_admitted actual index positive domain expression expressionOriginal
        ceiling ceilingOriginal numeratorBound numeratorOriginal source)
  let floors : Fin 2 → Rational :=
    Fin.cases (actual.cell index).pivotCertificate.squaredFloor (fun _ => actual.minima index)
  exact quadratic_segment_output_equivalent_ofObservationCaches parameter positive (actual.pairedCurves index)
    (actual.pairedIntervals index) (actual.pairedPreparations index) (actual.cell index).axis
    partials partialsOriginal pivots transverses pivotDerivatives transverseDerivatives pivotsOriginal
      transversesOriginal
    pivotDerivativesOriginal transverseDerivativesOriginal radius factor factorOriginal (actual.cell index) rfl
    (actual.first index) (actual.last index) (actual.first_point index) (actual.last_point index) domain
    (actual.curves_original index) rfl values floors rfl (actual.minima_source index) radiusOriginal
    programs admitted common commonAdmitted sourceObservation targetObservation

end QuadraticSources

section UnitQuadraticSource

open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial
open Purelib.Data.Rat.Geometric

variable (unit : Chords bank 1) (index : Fin leaves.length)
  (domain : ∀ time, (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0)
  (expression : RationalPolynomial)
  (expressionOriginal : expression = Line.turningExpression (unit.first index) (unit.last index) 1 0 1)
  (ceiling : Rational)
  (ceilingOriginal : ceiling =
    (⟨(unit.first index).re, (unit.first index).im⟩ : Algebra.Quadratic.Pair Rational 1).norm +
      (⟨(unit.last index).re, (unit.last index).im⟩ : Algebra.Quadratic.Pair Rational 1).norm)
  (numeratorBound : Rational)
  (numeratorOriginal : numeratorBound = ((1 - 0) *
    ((unit.first index).re * (unit.last index).im - (unit.first index).im * (unit.last index).re)) ^ 2)
  (reciprocal : Rational) (reciprocalOriginal : reciprocal = ceiling⁻¹)
  (scaledNumerator residual : ScalarPolynomial)
  (scaledOriginal : scaledNumerator = Polynomial.Ascending.Rational.Basic.scale reciprocal expression.numerator)
  (residualOriginal : residual = Polynomial.Ascending.Rational.Reciprocal.residual
    expression.denominator reciprocal)
  (block : Nat) (blockOriginal : block = Contraction.block (min 1 1 * unit.minima index) ceiling)

include ceilingOriginal in
/-- The retained unit-parameter ceiling is the original sum of endpoint quadrances. -/
theorem unitQuadraticSource_ceiling :
    ceiling = (unit.first index).normSq + (unit.last index).normSq := by
  simpa only [Algebra.Quadratic.Pair.norm, Canonical.normSq, Data.Rat.Fraction.Field.one_mul] using ceilingOriginal

/-- The retained unit-parameter chord program has its original strict-leaf factory provenance.

The program and every cache are those constructed by `prepareQuadraticSource`.
The original endpoint ceiling and the scalar normalization of the minimum
connect the quadratic source to the half-plane factory.
-/
theorem prepareQuadraticSource_unit_original :
    segmentProgramOriginal (unit.source index) (unit.cell index)
      ⟨⟨unit.first index, unit.last index, unit.curves index, unit.preparations.get index,
          unit.pivots index, unit.minima index⟩,
        ⟨unit.first_point index, unit.last_point index, domain, unit.curves_original index,
          unit.pivots_source index, unit.minima_source index⟩⟩
      ⟨ceiling, unitQuadraticSource_ceiling unit index ceiling ceilingOriginal,
        expression, expressionOriginal, numeratorBound, numeratorOriginal⟩
      ⟨⟨reciprocal, scaledNumerator, residual, block⟩,
        ⟨reciprocalOriginal, scaledOriginal, residualOriginal,
          by simpa only [min_self, Data.Rat.Fraction.Field.one_mul] using blockOriginal⟩⟩
      (prepareQuadraticSource unit index (by decide) domain expression expressionOriginal
        ceiling ceilingOriginal numeratorBound numeratorOriginal reciprocal reciprocalOriginal
        scaledNumerator residual scaledOriginal residualOriginal block blockOriginal).program := by
  dsimp only [prepareQuadraticSource]
  rw [RefinementProgram.RationalSource.ofCaches_program]
  simp only [min_self, Data.Rat.Fraction.Field.one_mul]
  apply halfPlane_segment_program_cached

end UnitQuadraticSource

/-- Every covered source view retains the same root coordinate derivative tables under its endpoint-only restriction. -/
theorem source_derivatives (index : Fin leaves.length) :
    (actual.source index).edge.derivatives = prepared.edge.derivatives := by
  have edge : (actual.source index).edge =
      prepared.edge.restrict (physical index).start (physical index).finish :=
    (actual.source_edge index).trans
      (congrArg Prepared.edge (bank.pieces_original index))
  exact (congrArg (fun value => value.derivatives) edge).trans
    (prepared.edge.derivatives_restrict (physical index).start (physical index).finish)

end Chords

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources
