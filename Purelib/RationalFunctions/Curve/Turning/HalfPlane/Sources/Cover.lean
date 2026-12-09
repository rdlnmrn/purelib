module

public import Purelib.RationalFunctions.Curve.Turning.HalfPlane
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
public import Purelib.Data.List.OfFn.Basic
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Polynomial.Bounds.Horner
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Data.Rat.Geometric.Contraction

/-!
# Sources on the retained leaves of an original strict cover

A single actual cover supplies the ordered physical intervals and a genuine
whole-path norm floor. The original partial and Horner banks, reciprocal and
contraction block are shared by its whole and restricted affine sources.
The cache tuple has no quadratic parameter index. Admission and reassembly
use the positive parameter from its actual raw-expression equation; the
original Euclidean norm and Horner constructors retain parameter one.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List.OfFn.Basic (map_ofFn ofFn_congr ofFn_cast ofFn_map_cast)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {curve : RationalCurve} {start stop : Rational}

namespace CoverSources

set_option genInjectivity false in
/-- Exact cover-leaf, restriction and output-head provenance equations for retained cover sources. -/
structure Laws (prepared : Prepared curve start stop) (interval : Interval.Bounds)
    (cover : Path.Cover prepared.edge interval) (leaves : List (Path.Cover.Leaf prepared.edge))
    (physical : Fin leaves.length → Partition.Interval) {raw : RationalPolynomial}
    {floor upper numeratorFactor : Rational}
    (pieces : DependentVector fun index => Prepared curve (physical index).start (physical index).finish)
    (whole : RefinementProgram.AffineSource raw ⟨start, stop⟩ floor upper ((stop - start) ^ 2 * numeratorFactor))
    (sources : DependentVector fun index => RefinementProgram.AffineSource raw (physical index) floor upper
      (((physical index).finish - (physical index).start) ^ 2 * numeratorFactor))
    (heads : VectorData CoherentNamed leaves.length) (output : CoherentNamed) : Prop where
  /-- The retained physical leaf word belongs to the same original cover. -/
  leaves_eq : leaves = cover.leaves
  /-- Every retained interval reads its same original leaf's materialized endpoints. -/
  physical_eq : ∀ index, physical index = (leaves[index.val]'index.isLt).interval
  /-- Each preparation retains the original root's differential and restricted endpoints. -/
  pieces_eq : ∀ index, pieces.get index = prepared.restrict (physical index).start (physical index).finish
  /-- Each saved head is the output of its same actual affine-source program. -/
  heads_eq : ∀ index, heads index = (sources.get index).program.output
  /-- The saved whole output belongs to its same retained original affine-source program. -/
  output_eq : output = whole.program.output

end CoverSources

set_option genInjectivity false in
/-- Original preparations and affine sources retain one actual cover's ordered physical leaves.

The structure stores restricted preparations, the whole source, leaf sources,
saved output heads and the whole output, with its cover, interval-word and
constructor readback certificates bundled in `laws`. All sources keep the
original raw expression, common denominator bounds and their own signed affine
widths. No scanner, comparison or desired output relation is a field.
-/
structure CoverSources (prepared : Prepared curve start stop) (interval : Interval.Bounds)
    (cover : Path.Cover prepared.edge interval) (leaves : List (Path.Cover.Leaf prepared.edge))
    (physical : Fin leaves.length → Partition.Interval) (raw : RationalPolynomial)
    (floor upper numeratorFactor : Rational) where
  /-- The same original restricted preparation bank without preparing its curves again. -/
  pieces : DependentVector fun index => Prepared curve (physical index).start (physical index).finish
  /-- The actual whole affine source and its retained rational-program caches. -/
  whole : RefinementProgram.AffineSource raw ⟨start, stop⟩ floor upper ((stop - start) ^ 2 * numeratorFactor)
  /-- The ordered original leaf sources without constructing another affine source. -/
  sources : DependentVector fun index => RefinementProgram.AffineSource raw (physical index) floor upper
    (((physical index).finish - (physical index).start) ^ 2 * numeratorFactor)
  /-- The already completed output heads in their actual leaf order. -/
  heads : VectorData CoherentNamed leaves.length
  /-- The original whole output without replaying its program's output controller. -/
  output : CoherentNamed
  /-- Exact cover-leaf, restriction and output-head provenance equations for this cover source bank. -/
  laws : CoverSources.Laws prepared interval cover leaves physical pieces whole sources heads output

namespace CoverSources

variable
  {prepared : Prepared curve start stop} {interval : Interval.Bounds}
  {cover : Path.Cover prepared.edge interval} {leaves : List (Path.Cover.Leaf prepared.edge)}
  {physical : Fin leaves.length → Partition.Interval} {raw : RationalPolynomial}
  {floor upper numeratorFactor : Rational}
  (actual : CoverSources prepared interval cover leaves physical raw floor upper numeratorFactor)

include actual

/-- The retained physical leaf word belongs to the same original cover. -/
theorem leaves_original : leaves = cover.leaves :=
  actual.laws.leaves_eq

/-- Every retained interval reads its same original leaf's materialized endpoints. -/
theorem physical_original : ∀ index, physical index = (leaves[index.val]'index.isLt).interval :=
  actual.laws.physical_eq

/-- Each preparation retains the original root's differential and restricted endpoints. -/
theorem pieces_original : ∀ index,
    actual.pieces.get index = prepared.restrict (physical index).start (physical index).finish :=
  actual.laws.pieces_eq

/-- Each saved head is the output of its same actual affine-source program. -/
theorem heads_original : ∀ index, actual.heads index = (actual.sources.get index).program.output :=
  actual.laws.heads_eq

/-- The saved whole output belongs to its same retained original affine-source program. -/
theorem output_original : actual.output = actual.whole.program.output :=
  actual.laws.output_eq

/-- Form the ordered word of the same retained source-program pointers. -/
def word : List RefinementProgram := List.ofFn (fun index => (actual.sources.get index).program)

/-- The saved word contains exactly the same original source-program pointers in their retained order. -/
theorem word_original : actual.word = List.ofFn (fun index => (actual.sources.get index).program) := by
  dsimp only [word]

/-- Fold the saved original leaf heads once, without invoking their output factories. -/
def outputSum : CoherentNamed := Sum.sumList (List.ofFn actual.heads)

/-- The saved-head fold is the output fold of those same original source occurrences. -/
theorem outputSum_original : actual.outputSum = RefinementProgram.outputSum actual.word := by
  change Sum.sumList (List.ofFn actual.heads) =
    RefinementProgram.outputSum (List.ofFn (fun index => (actual.sources.get index).program))
  rewrite [RefinementProgram.outputSum_eq_sumList, map_ofFn]
  exact congrArg Sum.sumList (ofFn_congr actual.heads_original)

/-- Adopt the same actual successful half-plane payload on one saved original restricted preparation.

The endpoint view is derived from the original leaf and transported along the
actual edge equality. It retains the same strict interval, selected coordinate
and squared floor; no sign checker, coefficient bank or preparation runs.
-/
def cell (index : Fin leaves.length) :
    Path.HalfPlane (actual.pieces.get index).edge (leaves[index.val]'index.isLt).1 := by
  have edgeOriginal : prepared.edge.restrict (physical index).start (physical index).finish =
      (actual.pieces.get index).edge :=
    (congrArg (fun edge => edge.restrict (physical index).start (physical index).finish)
      prepared.edge_eq).trans (actual.pieces.get index).edge_eq.symm
  exact ((leaves[index.val]'index.isLt).2.withEndpoints
    (physical index).start (physical index).finish).cast edgeOriginal

/-- The saved preparation view preserves its original leaf's selected strict coordinate. -/
theorem cell_axis (index : Fin leaves.length) :
    (actual.cell index).axis = (leaves[index.val]'index.isLt).2.axis := by
  dsimp only [cell]
  exact (Path.HalfPlane.axis_cast _ _).trans (Path.HalfPlane.axis_withEndpoints _ _ _)

/-- The viewed strict cell retains its original actual squared norm floor. -/
theorem cell_squaredFloor (index : Fin leaves.length) :
    (actual.cell index).pivotCertificate.squaredFloor =
      (leaves[index.val]'index.isLt).2.pivotCertificate.squaredFloor := by
  dsimp only [cell]
  exact (Path.HalfPlane.cast_squaredFloor _ _).trans (Path.HalfPlane.withEndpoints_squaredFloor _ _ _)

/-- The original strict payload derives a genuine norm bound on the same saved preparation. -/
theorem norm_lower (index : Fin leaves.length) (time : Rational)
    (inside : (leaves[index.val]'index.isLt).1.Contains time) :
    (leaves[index.val]'index.isLt).2.pivotCertificate.squaredFloor ≤
      (Path.value (actual.pieces.get index).edge 1 time).norm := by
  have lower := (actual.cell index).norm_one_lower inside
  rewrite [actual.cell_squaredFloor index] at lower
  exact lower

/-- Actual original curve-domain evidence and the retained strict cell exclude zero physical position. -/
theorem position_nonzero (index : Fin leaves.length) (time : Rational)
    (inside : (leaves[index.val]'index.isLt).1.Contains time) (defined : curve.denominatorAt time ≠ 0) :
    (actual.pieces.get index).position 1 time ≠ 0 :=
  (actual.pieces.get index).halfPlane_position_nonzero (actual.cell index) inside defined

variable
  {parameter : Rational}
  (partials : VectorData CoordinatePolynomial 2) (partialsOriginal : partials = prepared.edge.derivatives)
  (rawOriginal : raw = prepared.turningExpression partials parameter)

include partialsOriginal rawOriginal

/-- Actual original curve domains derive admission for every saved restricted source program. -/
theorem admitted
    (defined : ∀ index time, 0 ≤ time → time ≤ 1 → curve.denominatorAt
      ((physical index).start + ((physical index).finish - (physical index).start) * time) ≠ 0)
    (index : Fin leaves.length) (positive : 0 < parameter) :
    (actual.sources.get index).program.Admits ((actual.pieces.get index).turningCoefficient parameter) :=
  prepared.interval_sources_admitted partials partialsOriginal raw rawOriginal physical floor upper
    (fun index => ((physical index).finish - (physical index).start) ^ 2 * numeratorFactor)
    actual.sources actual.pieces actual.pieces_original defined index (positive := positive)

/-- The same actual whole affine source admits the original root coefficient on its genuine domain. -/
theorem whole_admitted (defined : ∀ time, 0 ≤ time → time ≤ 1 →
    curve.denominatorAt (start + (stop - start) * time) ≠ 0)
    (positive : 0 < parameter) :
    actual.whole.program.Admits (prepared.turningCoefficient parameter) :=
  prepared.turningExpression_affineSource_admitted_of_domain partials partialsOriginal raw rawOriginal
    floor upper ((stop - start) ^ 2 * numeratorFactor) actual.whole defined (positive := positive)

/-- Genuine cover geometry and retained source admissions compare the same whole and leaf observations.

The original cover supplies the ordered physical chain. The supplied
normalized interval word retains its true affine-coordinate construction;
all source admissions follow from actual curve-domain and raw-table data.
Both saved whole geometric folds and the already completed output heads
are consumed without invoking any source, output or whole-fold factory.
-/
def output_equivalent_ofObservations
    (initial : interval.lower = start) (terminal : interval.upper = stop) (proper : start < stop)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 →
      curve.denominatorAt (start + (stop - start) * time) ≠ 0)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = (stop - start)⁻¹)
    (normalized : List Partition.Interval) (countOriginal : normalized.length = leaves.length)
    (normalizedOriginal : ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
      Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal
        (physical (Fin.cast countOriginal index)))
    (word : List RefinementProgram) (wordOriginal : word = actual.word)
    (after : CoherentNamed) (afterOriginal : after = RefinementProgram.outputSum word)
    (beforeGeometric afterGeometric : GeometricApproximation)
    (beforeGeometricOriginal : beforeGeometric = actual.whole.program.geometric)
    (afterGeometricOriginal : afterGeometric = RefinementProgram.geometricSum word)
    (positive : 0 < parameter) :
    NamedEquivalent actual.output.name after.name :=
  prepared.cover_affineSources_output_equivalent_ofObservations interval cover leaves physical
    (fun index => actual.pieces.get index) partials raw floor upper ((stop - start) ^ 2 * numeratorFactor)
    actual.whole (fun _ => floor) (fun _ => upper)
    (fun index => ((physical index).finish - (physical index).start) ^ 2 * numeratorFactor)
    (fun index => actual.sources.get index) reciprocal (List.ofFn (fun index => index))
    normalized (fun index => Fin.cast countOriginal index) word actual.heads
    actual.output after beforeGeometric afterGeometric
    initial terminal proper actual.leaves_original actual.physical_original partialsOriginal rawOriginal defined
    reciprocalOriginal rfl (ofFn_cast countOriginal (fun index => index)).symm normalizedOriginal
    (wordOriginal.trans (map_ofFn (function := fun index : Fin leaves.length => index)
      (transform := fun index => (actual.sources.get index).program)).symm)
    actual.heads_original actual.output_original afterOriginal
    beforeGeometricOriginal afterGeometricOriginal (positive := positive)

/-- The retained whole-to-leaf controller is exactly its original genuine affine-source constructor.

The readback unfolds only the original comparison wrapper inside its own
owner. Every source, preparation, head, whole output, geometric fold and
numerical cache stays the same retained input; no controller is replayed.
-/
theorem output_equivalent_ofObservations_original
    (initial : interval.lower = start) (terminal : interval.upper = stop) (proper : start < stop)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 →
      curve.denominatorAt (start + (stop - start) * time) ≠ 0)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = (stop - start)⁻¹)
    (normalized : List Partition.Interval) (countOriginal : normalized.length = leaves.length)
    (normalizedOriginal : ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
      Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal
        (physical (Fin.cast countOriginal index)))
    (word : List RefinementProgram) (wordOriginal : word = actual.word)
    (after : CoherentNamed) (afterOriginal : after = RefinementProgram.outputSum word)
    (beforeGeometric afterGeometric : GeometricApproximation)
    (beforeGeometricOriginal : beforeGeometric = actual.whole.program.geometric)
    (afterGeometricOriginal : afterGeometric = RefinementProgram.geometricSum word)
    (positive : 0 < parameter) :
    actual.output_equivalent_ofObservations partials partialsOriginal rawOriginal
      initial terminal proper defined reciprocal reciprocalOriginal normalized countOriginal normalizedOriginal
      word wordOriginal after afterOriginal beforeGeometric afterGeometric
      beforeGeometricOriginal afterGeometricOriginal (positive := positive) =
  prepared.cover_affineSources_output_equivalent_ofObservations interval cover leaves physical
    (fun index => actual.pieces.get index) partials raw floor upper ((stop - start) ^ 2 * numeratorFactor)
    actual.whole (fun _ => floor) (fun _ => upper)
    (fun index => ((physical index).finish - (physical index).start) ^ 2 * numeratorFactor)
    (fun index => actual.sources.get index) reciprocal (List.ofFn (fun index => index))
    normalized (fun index => Fin.cast countOriginal index) word actual.heads
    actual.output after beforeGeometric afterGeometric
    initial terminal proper actual.leaves_original actual.physical_original partialsOriginal rawOriginal defined
    reciprocalOriginal rfl (ofFn_cast countOriginal (fun index => index)).symm normalizedOriginal
    (wordOriginal.trans (actual.word_original.trans (map_ofFn (function := fun index : Fin leaves.length => index)
      (transform := fun index => (actual.sources.get index).program)).symm))
    actual.heads_original actual.output_original afterOriginal
    beforeGeometricOriginal afterGeometricOriginal (positive := positive) := by
  dsimp only [output_equivalent_ofObservations]

end CoverSources

namespace CoverSources

section Adoption

variable
  (prepared : Prepared curve start stop) (interval : Interval.Bounds)
  (cover : Path.Cover prepared.edge interval) (leaves : List (Path.Cover.Leaf prepared.edge))
  (physical : Fin leaves.length → Partition.Interval) (raw : RationalPolynomial)
  (floor upper numeratorFactor : Rational)
  (pieces : DependentVector fun index =>
    Prepared curve (physical index).start (physical index).finish)
  (leavesOriginal : leaves = cover.leaves)
  (physicalOriginal : ∀ index, physical index = (leaves[index.val]'index.isLt).interval)
  (piecesOriginal : ∀ index,
    pieces.get index = prepared.restrict (physical index).start (physical index).finish)
  (whole : RefinementProgram.AffineSource raw ⟨start, stop⟩ floor upper
    ((stop - start) ^ 2 * numeratorFactor))
  (sources : DependentVector fun index => RefinementProgram.AffineSource raw (physical index) floor upper
    (((physical index).finish - (physical index).start) ^ 2 * numeratorFactor))
  (heads : VectorData CoherentNamed leaves.length)
  (headsOriginal : ∀ index, heads index = (sources.get index).program.output)
  (output : CoherentNamed) (outputOriginal : output = whole.program.output)

/-- Adopt an original cover's completed preparation, source, head and whole-output banks directly.

Every supplied source retains its actual rational constructor and bounds.
The literal equations identify the same physical cover and each original
restricted preparation. The existing exact tuple keeps all five runtime
objects in their original order; it computes no preparation, source,
program, head or output again and assumes no source-reading relation.
-/
def ofCaches : CoverSources prepared interval cover leaves physical raw floor upper numeratorFactor :=
  ⟨pieces, whole, sources, heads, output,
    ⟨leavesOriginal, physicalOriginal, piecesOriginal, headsOriginal, outputOriginal⟩⟩

/-- Cache adoption retains the exact supplied restricted preparation bank. -/
theorem ofCaches_pieces :
    (ofCaches prepared interval cover leaves physical raw floor upper numeratorFactor
    pieces leavesOriginal physicalOriginal piecesOriginal whole sources heads headsOriginal
      output outputOriginal).pieces = pieces := by
  exact Eq.trans rfl rfl

/-- Cache adoption retains the exact supplied whole original affine source. -/
theorem ofCaches_whole :
    (ofCaches prepared interval cover leaves physical raw floor upper numeratorFactor
    pieces leavesOriginal physicalOriginal piecesOriginal whole sources heads headsOriginal
      output outputOriginal).whole = whole := by
  exact Eq.trans rfl rfl

/-- Cache adoption retains the exact supplied ordered original leaf-source bank. -/
theorem ofCaches_sources :
    (ofCaches prepared interval cover leaves physical raw floor upper numeratorFactor
    pieces leavesOriginal physicalOriginal piecesOriginal whole sources heads headsOriginal
      output outputOriginal).sources = sources := by
  exact Eq.trans rfl rfl

/-- Cache adoption retains the exact supplied completed original output-head bank. -/
theorem ofCaches_heads :
    (ofCaches prepared interval cover leaves physical raw floor upper numeratorFactor
    pieces leavesOriginal physicalOriginal piecesOriginal whole sources heads headsOriginal
      output outputOriginal).heads = heads := by
  exact Eq.trans rfl rfl

/-- Cache adoption retains the exact supplied completed original whole output. -/
theorem ofCaches_output :
    (ofCaches prepared interval cover leaves physical raw floor upper numeratorFactor
    pieces leavesOriginal physicalOriginal piecesOriginal whole sources heads headsOriginal
      output outputOriginal).output = output := by
  exact Eq.trans rfl rfl

end Adoption

section Construction

variable
  (prepared : Prepared curve start stop) (interval : Interval.Bounds)
  (cover : Path.Cover prepared.edge interval) (leaves : List (Path.Cover.Leaf prepared.edge))
  (leavesOriginal : leaves = cover.leaves)
  (physical : Fin leaves.length → Partition.Interval)
  (physicalOriginal : ∀ index, physical index = (leaves[index.val]'index.isLt).interval)
  (partials : VectorData CoordinatePolynomial 2)
  (realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds : Horner)
  (realOriginal : realBounds = Lipschitz.denseHornerSqBounds prepared.edge.realPart interval)
  (imaginaryOriginal : imaginaryBounds = Lipschitz.denseHornerSqBounds prepared.edge.imagPart interval)
  (realDerivativeOriginal : realDerivativeBounds = Lipschitz.denseHornerSqBounds (partials.get 0) interval)
  (imaginaryDerivativeOriginal :
    imaginaryDerivativeBounds = Lipschitz.denseHornerSqBounds (partials.get 1) interval)
  (initial : interval.Contains start) (terminal : interval.Contains stop)
  (floors : List Rational)
  (floorsOriginal : floors = cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor))
  (floor : Rational) (floorOriginal : floor = Data.Rat.List.Minimum.positiveMinimum floors)
  (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
  (reciprocal : Rational) (reciprocalOriginal : reciprocal = (realBounds.value + imaginaryBounds.value)⁻¹)
  (block : Nat) (blockOriginal : block = Contraction.block floor (realBounds.value + imaginaryBounds.value))

include leavesOriginal physicalOriginal

/-- An original leaf's first endpoint lies in the same actual retained whole-cover interval. -/
private theorem physical_initial (index : Fin leaves.length) : interval.Contains (physical index).start := by
  have member : leaves[index.val]'index.isLt ∈ cover.leaves :=
    Eq.mp (congrArg (fun values => leaves[index.val]'index.isLt ∈ values) leavesOriginal)
      (List.getElem_mem index.isLt)
  have bounds := cover.leaves_bounds (leaves[index.val]'index.isLt) member
  rewrite [physicalOriginal index]
  exact ⟨bounds.1, (leaves[index.val]'index.isLt).1.valid.trans bounds.2⟩

/-- An original leaf's last endpoint lies in the same actual retained whole-cover interval. -/
private theorem physical_terminal (index : Fin leaves.length) : interval.Contains (physical index).finish := by
  have member : leaves[index.val]'index.isLt ∈ cover.leaves :=
    Eq.mp (congrArg (fun values => leaves[index.val]'index.isLt ∈ values) leavesOriginal)
      (List.getElem_mem index.isLt)
  have bounds := cover.leaves_bounds (leaves[index.val]'index.isLt) member
  rewrite [physicalOriginal index]
  exact ⟨bounds.1.trans (leaves[index.val]'index.isLt).1.valid, bounds.2⟩

/-- Construct whole and leaf sources once from an original cover and its shared genuine bound caches.

The original strict certificates derive the positive whole norm floor.
Four supplied Horner caches bound the same raw coordinate and partial tables;
one reciprocal and contraction block are reused outside the leaf builder.
Only missing restricted preparations, affine sources and output observations
are constructed. Cover traversal and interval endpoint materialization stay
with their original supplied owners.
-/
def prepare : CoverSources prepared interval cover leaves physical raw floor
    (realBounds.value + imaginaryBounds.value)
    ((realBounds.value + imaginaryBounds.value) * (realDerivativeBounds.value + imaginaryDerivativeBounds.value)) := by
  have positive : 0 < floor := floorOriginal.symm ▸ cover.leaves_floor_positive floors floorsOriginal
  have normLower := fun time inside =>
    floorOriginal.symm ▸ cover.norm_one_lower floors floorsOriginal (time := time) inside
  let pieces := DependentVector.ofFn (fun index =>
    prepared.restrict (physical index).start (physical index).finish)
  let whole := prepared.interval_horner_source interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal
    ⟨start, stop⟩ initial terminal floor positive normLower raw rawOriginal
    reciprocal reciprocalOriginal block blockOriginal
  let sources := prepared.interval_horner_sources interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal
    physical (physical_initial prepared interval cover leaves leavesOriginal physical physicalOriginal)
    (physical_terminal prepared interval cover leaves leavesOriginal physical physicalOriginal)
    floor positive normLower raw rawOriginal reciprocal reciprocalOriginal block blockOriginal
  let heads := vectorOfFn (fun index => (sources.get index).program.output)
  let output := whole.program.output
  exact ofCaches prepared interval cover leaves physical raw floor
    (realBounds.value + imaginaryBounds.value)
    ((realBounds.value + imaginaryBounds.value) * (realDerivativeBounds.value + imaginaryDerivativeBounds.value))
    pieces leavesOriginal physicalOriginal (DependentVector.ofFn_get _) whole sources heads
    (vectorOfFn_apply _) output rfl

end Construction

section QuadraticConstruction

variable
  (prepared : Prepared curve start stop) (interval : Interval.Bounds)
  (cover : Path.Cover prepared.edge interval) (leaves : List (Path.Cover.Leaf prepared.edge))
  (leavesOriginal : leaves = cover.leaves)
  (physical : Fin leaves.length → Partition.Interval)
  (physicalOriginal : ∀ index, physical index = (leaves[index.val]'index.isLt).interval)
  (partials : VectorData CoordinatePolynomial 2)
  (realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds : Horner)
  (realOriginal : realBounds = Lipschitz.denseHornerSqBounds prepared.edge.realPart interval)
  (imaginaryOriginal : imaginaryBounds = Lipschitz.denseHornerSqBounds prepared.edge.imagPart interval)
  (realDerivativeOriginal : realDerivativeBounds = Lipschitz.denseHornerSqBounds (partials.get 0) interval)
  (imaginaryDerivativeOriginal :
    imaginaryDerivativeBounds = Lipschitz.denseHornerSqBounds (partials.get 1) interval)
  (initial : interval.Contains start) (terminal : interval.Contains stop)
  (floors : List Rational)
  (floorsOriginal : floors = cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor))
  (floor : Rational) (floorOriginal : floor = Data.Rat.List.Minimum.positiveMinimum floors)
  (parameter : Rational) (positive : 0 < parameter)
  (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials parameter)
  (reciprocal : Rational)
  (reciprocalOriginal : reciprocal = (realBounds.value + parameter * imaginaryBounds.value)⁻¹)
  (block : Nat)
  (blockOriginal : block = Contraction.block (min 1 parameter * floor)
    (realBounds.value + parameter * imaginaryBounds.value))

/-- Construct the same cover source bank in its actual positive quadratic parameter.

The original strict floors and shared coordinate Horner caches derive the
weighted denominator bounds. Every physical interval keeps its actual
signed width and determinant numerator budget. The one supplied reciprocal
and contraction schedule are shared outside the source-entry producer;
only missing restrictions, sources and completed heads are constructed.
-/
def prepareQuadratic : CoverSources prepared interval cover leaves physical raw (min 1 parameter * floor)
    (realBounds.value + parameter * imaginaryBounds.value)
    ((realBounds.value + imaginaryBounds.value) * (realDerivativeBounds.value + imaginaryDerivativeBounds.value)) := by
  have floorPositive : 0 < floor := floorOriginal.symm ▸ cover.leaves_floor_positive floors floorsOriginal
  have normLower := fun time inside =>
    floorOriginal.symm ▸ cover.norm_one_lower floors floorsOriginal (time := time) inside
  let pieces := DependentVector.ofFn (fun index =>
    prepared.restrict (physical index).start (physical index).finish)
  let whole := prepared.quadratic_interval_horner_source interval partials
    realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal
    parameter positive ⟨start, stop⟩ initial terminal floor floorPositive normLower raw rawOriginal
    reciprocal reciprocalOriginal block blockOriginal
  let sources := DependentVector.ofFn (fun index =>
    prepared.quadratic_interval_horner_source interval partials
      realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds
      realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal
      parameter positive (physical index)
      (physical_initial prepared interval cover leaves leavesOriginal physical physicalOriginal index)
      (physical_terminal prepared interval cover leaves leavesOriginal physical physicalOriginal index)
      floor floorPositive normLower raw rawOriginal reciprocal reciprocalOriginal block blockOriginal)
  let heads := vectorOfFn (fun index => (sources.get index).program.output)
  let output := whole.program.output
  exact ofCaches prepared interval cover leaves physical raw (min 1 parameter * floor)
    (realBounds.value + parameter * imaginaryBounds.value)
    ((realBounds.value + imaginaryBounds.value) * (realDerivativeBounds.value + imaginaryDerivativeBounds.value))
    pieces leavesOriginal physicalOriginal (DependentVector.ofFn_get _) whole sources heads
    (vectorOfFn_apply _) output rfl

/-- The parameter-valued producer retains its exact original restriction bank and completed source-head readings.

All returned data are the objects stored by this original constructor.
The readback neither reconstructs a source nor exposes its finite rational
contraction implementation to clients.
-/
theorem prepareQuadratic_original :
    let actual := prepareQuadratic prepared interval cover leaves leavesOriginal physical physicalOriginal partials
      realBounds imaginaryBounds realDerivativeBounds imaginaryDerivativeBounds realOriginal imaginaryOriginal
      realDerivativeOriginal imaginaryDerivativeOriginal initial terminal floors floorsOriginal floor floorOriginal
      parameter positive raw rawOriginal reciprocal reciprocalOriginal block blockOriginal
    actual.pieces = DependentVector.ofFn (fun index =>
      prepared.restrict (physical index).start (physical index).finish) ∧
    actual.heads = vectorOfFn (fun index => (actual.sources.get index).program.output) ∧
    actual.output = actual.whole.program.output := by
  dsimp only [prepareQuadratic, ofCaches, pieces, heads, sources, output, whole]
  exact ⟨rfl, rfl, rfl⟩

end QuadraticConstruction

section WholeAdoption

variable
  (prepared : Prepared curve start stop) (interval : Interval.Bounds)
  (cover : Path.Cover prepared.edge interval) (leaves : List (Path.Cover.Leaf prepared.edge))
  (leavesOriginal : leaves = cover.leaves)
  (physical : Fin leaves.length → Partition.Interval)
  (physicalOriginal : ∀ index, physical index = (leaves[index.val]'index.isLt).interval)
  (ambient : Interval.Bounds) (partials : VectorData CoordinatePolynomial 2)
  (real imaginary realDerivative imaginaryDerivative : Horner)
  (realOriginal : real = Lipschitz.denseHornerSqBounds prepared.edge.realPart ambient)
  (imaginaryOriginal : imaginary = Lipschitz.denseHornerSqBounds prepared.edge.imagPart ambient)
  (realDerivativeOriginal : realDerivative = Lipschitz.denseHornerSqBounds (partials.get 0) ambient)
  (imaginaryDerivativeOriginal :
    imaginaryDerivative = Lipschitz.denseHornerSqBounds (partials.get 1) ambient)
  (physicalInitial : ∀ index, ambient.Contains (physical index).start)
  (physicalTerminal : ∀ index, ambient.Contains (physical index).finish)
  (floor : Rational) (positive : 0 < floor)
  (normLower : ∀ time, ambient.Contains time → floor ≤ (Path.value prepared.edge 1 time).norm)
  (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
  (reciprocal : Rational) (reciprocalOriginal : reciprocal = (real.value + imaginary.value)⁻¹)
  (block : Nat) (blockOriginal : block = Contraction.block floor (real.value + imaginary.value))
  (whole : RefinementProgram.AffineSource raw ⟨start, stop⟩ floor (real.value + imaginary.value)
    ((stop - start) ^ 2 * ((real.value + imaginary.value) * (realDerivative.value + imaginaryDerivative.value))))
  (output : CoherentNamed) (outputOriginal : output = whole.program.output)

/-- Complete only missing cover-leaf data while adopting a retained whole source and its original head.

The supplied ambient interval owns the original partial/Horner bounds and
uniform norm floor. Its genuine endpoint certificates admit every actual
physical leaf interval of the separate retained cover. Restrictions retain
the same root Differential; one supplied reciprocal and contraction block
serve all new leaf sources. Neither the whole source nor its output is
constructed again, and no source/period reading is assumed.
-/
def prepareOfWhole : CoverSources prepared interval cover leaves physical raw floor
    (real.value + imaginary.value) ((real.value + imaginary.value) *
      (realDerivative.value + imaginaryDerivative.value)) :=
  let pieces := DependentVector.ofFn (fun index =>
    prepared.restrict (physical index).start (physical index).finish)
  let sources := prepared.interval_horner_sources ambient partials real imaginary realDerivative imaginaryDerivative
    realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal physical physicalInitial
    physicalTerminal floor positive normLower raw rawOriginal reciprocal reciprocalOriginal block blockOriginal
  let heads := vectorOfFn (fun index => (sources.get index).program.output)
  ofCaches prepared interval cover leaves physical raw floor (real.value + imaginary.value)
    ((real.value + imaginary.value) * (realDerivative.value + imaginaryDerivative.value))
    pieces leavesOriginal physicalOriginal (DependentVector.ofFn_get _) whole sources heads
    (vectorOfFn_apply _) output outputOriginal

/-- The complete whole-source adopter retains the same input source/head and exact new per-leaf factories. -/
theorem prepareOfWhole_original :
    prepareOfWhole prepared interval cover leaves leavesOriginal physical physicalOriginal ambient partials
      real imaginary realDerivative imaginaryDerivative realOriginal imaginaryOriginal realDerivativeOriginal
      imaginaryDerivativeOriginal physicalInitial physicalTerminal floor positive normLower raw rawOriginal
      reciprocal reciprocalOriginal block blockOriginal whole output outputOriginal =
      (let pieces := DependentVector.ofFn (fun index =>
         prepared.restrict (physical index).start (physical index).finish)
       let sources := prepared.interval_horner_sources ambient partials
         real imaginary realDerivative imaginaryDerivative
         realOriginal imaginaryOriginal realDerivativeOriginal imaginaryDerivativeOriginal physical physicalInitial
         physicalTerminal floor positive normLower raw rawOriginal reciprocal reciprocalOriginal block blockOriginal
       let heads := vectorOfFn (fun index => (sources.get index).program.output)
       ofCaches prepared interval cover leaves physical raw floor (real.value + imaginary.value)
         ((real.value + imaginary.value) * (realDerivative.value + imaginaryDerivative.value))
         pieces leavesOriginal physicalOriginal (DependentVector.ofFn_get _) whole sources heads
         (vectorOfFn_apply _) output outputOriginal) := by rfl

/-- Whole-source cache adoption retains the exact supplied source object. -/
theorem prepareOfWhole_whole :
    (prepareOfWhole prepared interval cover leaves leavesOriginal physical physicalOriginal ambient partials
      real imaginary realDerivative imaginaryDerivative realOriginal imaginaryOriginal realDerivativeOriginal
      imaginaryDerivativeOriginal physicalInitial physicalTerminal floor positive normLower raw rawOriginal
      reciprocal reciprocalOriginal block blockOriginal whole output outputOriginal).whole = whole := by rfl

/-- Whole-source cache adoption retains the exact supplied already-completed head. -/
theorem prepareOfWhole_output :
    (prepareOfWhole prepared interval cover leaves leavesOriginal physical physicalOriginal ambient partials
      real imaginary realDerivative imaginaryDerivative realOriginal imaginaryOriginal realDerivativeOriginal
      imaginaryDerivativeOriginal physicalInitial physicalTerminal floor positive normLower raw rawOriginal
      reciprocal reciprocalOriginal block blockOriginal whole output outputOriginal).output = output := by rfl

end WholeAdoption

/-- The actual cover compares any admitted original whole observation with its same saved leaf fold.

The original cover and physical interval readbacks derive the true ordered
chain and containment of every leaf. Actual partials, raw-expression and
denominator evidence derive the leaf admissions. The supplied programme,
complete whole observation and complete leaf observations remain the
operands of the existing interval-chain payment; no programme, source,
observation, scan or fold is constructed again. The compiler boundary
keeps private interval-normalization code in its original provider module.
-/
@[noinline] def output_equivalent_ofObservedFold
    {curve : RationalCurve} {start stop parameter : Rational} {prepared : Prepared curve start stop}
    {interval : Interval.Bounds} {cover : Path.Cover prepared.edge interval}
    {leaves : List (Path.Cover.Leaf prepared.edge)} {physical : Fin leaves.length → Partition.Interval}
    {raw : RationalPolynomial} {floor upper numeratorFactor : Rational}
    (actual : CoverSources prepared interval cover leaves physical raw floor upper numeratorFactor)
    (partials : VectorData CoordinatePolynomial 2) (source : RefinementProgram)
    (whole : source.Observation) (observations : ∀ index, (actual.sources.get index).program.Observation)
    (items : List (Fin leaves.length))
    (fold : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) items)
    (reciprocal : Rational) (normalized : List Partition.Interval)
    (occurrences : Fin normalized.length → Fin leaves.length) (word : List RefinementProgram) :
    partials = prepared.edge.derivatives → raw = prepared.turningExpression partials parameter →
    interval.lower = start → interval.upper = stop → start < stop →
    (∀ index time, 0 ≤ time → time ≤ 1 → curve.denominatorAt
      ((physical index).start + ((physical index).finish - (physical index).start) * time) ≠ 0) →
    0 < parameter → source.Admits (prepared.turningCoefficient parameter) →
    items = List.ofFn (fun index => index) →
    (reciprocalOriginal : reciprocal = (stop - start)⁻¹) →
    items = List.ofFn occurrences →
    (∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
      Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal (physical (occurrences index))) →
    word = items.map (fun index => (actual.sources.get index).program) →
    NamedEquivalent whole.output.name fold.value.name := by
  intro partialsOriginal rawOriginal initial terminal proper defined positive sourceAdmitted
    itemsOriginal reciprocalOriginal inventory normalizedOriginal wordOriginal
  have physicalWord : items.map physical = cover.leaves.map Path.Cover.Leaf.interval := by
    rewrite [itemsOriginal, map_ofFn]
    exact (ofFn_congr actual.physical_original).trans
      ((ofFn_map_cast leaves rfl Path.Cover.Leaf.interval).trans
        (congrArg (fun values => values.map Path.Cover.Leaf.interval) actual.leaves_original))
  have originalChain : Partition.Interval.Chain start stop (cover.leaves.map Path.Cover.Leaf.interval) :=
    Eq.mp (congrArg₂ (fun first last => Partition.Interval.Chain first last
      (cover.leaves.map Path.Cover.Leaf.interval)) initial terminal) cover.leaves_chain
  have chain : Partition.Interval.Chain start stop (items.map physical) :=
    Eq.mpr (congrArg (Partition.Interval.Chain start stop) physicalWord) originalChain
  have within (index : Fin leaves.length) (_member : index ∈ items) :
      (physical index).Within start stop := by
    have member : leaves[index.val]'index.isLt ∈ cover.leaves :=
      Eq.mp (congrArg (fun values => leaves[index.val]'index.isLt ∈ values) actual.leaves_original)
        (List.getElem_mem index.isLt)
    have bounds := cover.leaves_bounds _ member
    rewrite [actual.physical_original index]
    exact ⟨Eq.mp (congrArg (fun point => point ≤ (leaves[index.val]'index.isLt).interval.start) initial) bounds.1,
      (leaves[index.val]'index.isLt).1.valid,
      Eq.mp (congrArg (fun point => (leaves[index.val]'index.isLt).interval.finish ≤ point) terminal) bounds.2⟩
  exact prepared.interval_chain_output_equivalent_ofObservedFold parameter reciprocal reciprocalOriginal proper
    physical (fun index => actual.pieces.get index) source sourceAdmitted
    (fun index => (actual.sources.get index).program)
    (fun index => actual.admitted partials partialsOriginal rawOriginal defined index positive)
    items chain within normalized occurrences inventory normalizedOriginal word wordOriginal whole observations fold
end CoverSources

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
