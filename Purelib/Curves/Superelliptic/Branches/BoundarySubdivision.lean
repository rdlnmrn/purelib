module

public import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Curves.Superelliptic.Branches.Holes.Lift
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

/-!
# The original packet subdivision underlying the joined boundary curve

Each retained joined occurrence selects one original packet source and
one original chord interval. Their ordered table expands the same saved
packet source list by the same complete dyadic interval list. The true
curve programs stay on their incoming packet occurrence at row ends;
the absorbed rational connector remains a program comparison at the join.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

universe u

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Topology.Polygon
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_pos)
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}

/-- Read one joined occurrence as its retained original lifted source and original dyadic interval.

The source keeps its actual sheet, local indexed edge and mapped common
edge. The interval reads the two original endpoints of the same cached
supporting chord. No point, packet, sheet transport or path is prepared.
-/
public def subdivision (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    boundary.LiftedOccurrence identified × Subdivision.ParameterEdge :=
  let original := cycle.source (row polygon index)
  let actual := chord polygon index
  (original, actual.interval)

/-- The subdivision source is the same original bounded packet occurrence. -/
public theorem subdivision_source (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    (subdivision polygon index).1 = cycle.source (row polygon index) := by
  unfold subdivision
  rfl

/-- The subdivision interval is read from the same original supporting chord. -/
public theorem subdivision_interval (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    (subdivision polygon index).2 = (chord polygon index).interval := by
  unfold subdivision
  rfl

/-- The common indexed edge remains the original bounded packet edge with its original orientation. -/
public theorem subdivision_edge (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    (subdivision polygon index).1.edge =
      cycle.edges[(row polygon index).val]'(row polygon index).isLt :=
  (congrArg LiftedOccurrence.edge (subdivision_source polygon index)).trans
    (cycle.source_edge (row polygon index))

/-- The retained interval belongs to the exact original dyadic subdivision at the saved path depth. -/
public theorem subdivision_interval_mem (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    (subdivision polygon index).2 ∈
      Subdivision.dyadicEdges path.sampling.depth path.first.endpoint path.last.endpoint := by
  have included := List.Map.mem_map_of_mem (f := ParameterChord.interval) (chord_mem polygon index)
  exact Eq.mp (congrArg (fun intervals => (subdivision polygon index).2 ∈ intervals) path.intervals)
    (Eq.mpr (congrArg (fun interval => interval ∈ path.chords.map ParameterChord.interval)
      (subdivision_interval polygon index)) included)

/-- Each retained original chord interval is strictly increasing in its signed packet parameter. -/
public theorem subdivision_strict (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    (subdivision polygon index).2.left.parameter < (subdivision polygon index).2.right.parameter := by
  have ordered := path.ordered (chord polygon index) (chord_mem polygon index)
  have displacement := path.displacement (chord polygon index) (chord_mem polygon index)
  have positive : 0 < quarterRadius 1 path.sampling.depth :=
    quarterRadius_pos (by decide : (0 : Fraction.Rational) < 1) _
  have strict : (chord polygon index).1.endpoint.parameter < (chord polygon index).2.endpoint.parameter := by
    refine ⟨ordered, ?_⟩
    intro reverse
    have same := Basic.le_antisymm _ _ ordered reverse
    have zero : ((chord polygon index).1.endpoint.parameter -
        (chord polygon index).2.endpoint.parameter) ^ 2 = 0 := by
      rewrite [same]
      ring1
    exact positive.2 (displacement.symm.trans zero).le
  exact Eq.mpr (congrArg (fun interval : Subdivision.ParameterEdge =>
    interval.left.parameter < interval.right.parameter) (subdivision_interval polygon index)) strict

/-- The same original local time reads the signed packet parameter within its retained dyadic interval. -/
public theorem subdivision_parameter (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) :
    parameter polygon index time = (subdivision polygon index).2.left.parameter +
      ((subdivision polygon index).2.right.parameter - (subdivision polygon index).2.left.parameter) * time := by
  have reading := parameter_read polygon index time
  exact reading.trans (congrArg (fun interval : Subdivision.ParameterEdge =>
    interval.left.parameter + (interval.right.parameter - interval.left.parameter) * time)
      (subdivision_interval polygon index).symm)

/-- The local source time is the exact left endpoint of the same retained packet interval. -/
public theorem subdivision_parameter_zero (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    parameter polygon index 0 = (subdivision polygon index).2.left.parameter :=
  (parameter_zero polygon index).trans
    (congrArg (fun interval : Subdivision.ParameterEdge => interval.left.parameter)
      (subdivision_interval polygon index).symm)

/-- The local target time is the exact right endpoint of the same retained packet interval. -/
public theorem subdivision_parameter_one (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    parameter polygon index 1 = (subdivision polygon index).2.right.parameter :=
  (parameter_one polygon index).trans
    (congrArg (fun interval : Subdivision.ParameterEdge => interval.right.parameter)
      (subdivision_interval polygon index).symm)

/-- Reversing a cap outer side traverses the same original packet interval from right to left. -/
public theorem outer_subdivision_parameter (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) :
    parameter polygon index (1 - time) = (subdivision polygon index).2.right.parameter +
      ((subdivision polygon index).2.left.parameter - (subdivision polygon index).2.right.parameter) * time :=
  (subdivision_parameter polygon index (1 - time)).trans (by ring1)

/-- The same original supporting chord gives the same retained dyadic interval. -/
public theorem interval_at_index (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    (chord polygon index).interval =
      (path.chords[(position polygon index).val]'(position polygon index).isLt).interval :=
  congrArg ParameterChord.interval (chord_at_index polygon index)

/-- Every unit local time lies in its same retained original dyadic interval. -/
public theorem subdivision_parameter_between (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    (subdivision polygon index).2.left.parameter ≤ parameter polygon index time ∧
      parameter polygon index time ≤ (subdivision polygon index).2.right.parameter := by
  have between := path.parameter_between (chord polygon index) (chord_mem polygon index) unit
  have atTime : (chord polygon index).parameter time = parameter polygon index time :=
    (parameter_read polygon index time).symm
  have sameTime := Eq.mp (congrArg (fun value : Fraction.Rational =>
    (chord polygon index).1.endpoint.parameter ≤ value ∧
      value ≤ (chord polygon index).2.endpoint.parameter) atTime) between
  exact Eq.mpr (congrArg (fun interval : Subdivision.ParameterEdge =>
    interval.left.parameter ≤ parameter polygon index time ∧
      parameter polygon index time ≤ interval.right.parameter) (subdivision_interval polygon index)) sameTime

/-- Strictly increasing local times preserve the original signed packet orientation. -/
public theorem parameter_strict_mono (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    {first last : Fraction.Rational} (ordered : first < last) :
    parameter polygon index first < parameter polygon index last := by
  have positive := Arithmetic.sub_pos_direct (subdivision_strict polygon index)
  have scaled := Arithmetic.mul_lt_mul_of_pos_left_direct positive ordered
  have moved := Arithmetic.add_lt_add_left_direct scaled (subdivision polygon index).2.left.parameter
  exact (subdivision_parameter polygon index first).trans_lt
    (moved.trans_eq (subdivision_parameter polygon index last).symm)

/-- The joined affine point follows the same original common indexed edge at its exact interval time. -/
public theorem subdivision_point (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) :
    Affine.line (polygon.joinedReadings[index.val]'index.isLt).2.1.2
      ((polygon.joinedReadings[index.val]'index.isLt).2.2.2 -
        (polygon.joinedReadings[index.val]'index.isLt).2.1.2) time =
      Affine.line (vertices.coordinate (subdivision polygon index).1.edge.start)
        (vertices.coordinate (subdivision polygon index).1.edge.finish -
          vertices.coordinate (subdivision polygon index).1.edge.start) (parameter polygon index time) :=
  (affine_cycle_eq polygon index time).trans
    (congrArg (fun edge : Stokes.OrientedEdge vertices.count => Affine.line (vertices.coordinate edge.start)
      (vertices.coordinate edge.finish - vertices.coordinate edge.start) (parameter polygon index time))
        (subdivision_edge polygon index).symm)

/-- Reading a value from all original joined row and chord labels preserves their complete row-major order. -/
private theorem joined_label_table (polygon : Polygon path) {Value : Type u}
    (reading : Fin cycle.edges.length → Fin path.chords.length → Value) :
    List.ofFn (fun index : Fin polygon.joinedReadings.length =>
      reading (row polygon index) (position polygon index)) =
        (List.ofFn fun row : Fin cycle.edges.length => row).flatMap
          (fun row => List.ofFn (reading row)) := by
  have nonempty : 0 < path.chords.length :=
    (show 0 < 2 ^ path.sampling.depth from Nat.pow_pos (by decide : 0 < 2)).trans_eq path.length.symm
  let interpret : Segment path → Value := fun label =>
    match label.2 with
    | some original => reading label.1 original
    | none => reading label.1 ⟨0, nonempty⟩
  have entryRead (index : Fin polygon.joinedReadings.length) :
      interpret (segment polygon index) = reading (row polygon index) (position polygon index) := by
    change (match (segment polygon index).2 with
      | some original => reading (segment polygon index).1 original
      | none => reading (segment polygon index).1 ⟨0, nonempty⟩) = _
    rewrite [position_eq polygon index]
    exact congrArg (fun original => reading original (position polygon index))
      ((congrArg Prod.fst (segment_eq polygon index)).trans (row_eq polygon index).symm)
  have labels : List.ofFn (fun index : Fin polygon.joinedReadings.length => segment polygon index) =
      polygon.joinedSegments := by
    exact (List.OfFn.Basic.ofFn_congr (fun index => segment_eq polygon index)).trans
      ((List.OfFn.Basic.map_ofFn
        (function := fun index : Fin polygon.joinedReadings.length =>
          polygon.joinedReadings[index.val]'index.isLt) (transform := Prod.fst)).symm.trans
        ((congrArg (List.map Prod.fst) (List.OfFn.Basic.ofFn_getElem polygon.joinedReadings)).trans
          polygon.joinedSegments_eq.symm))
  have mappedRows : ∀ rows : List (Fin cycle.edges.length),
      (rows.flatMap (fun row => List.ofFn fun original : Fin path.chords.length =>
        (row, some original))).map interpret = rows.flatMap (fun row => List.ofFn (reading row)) := by
    intro rows
    induction rows with
    | nil => rfl
    | cons first tail previous =>
        have blockRead : (List.ofFn fun original : Fin path.chords.length =>
            (first, some original)).map interpret = List.ofFn (reading first) :=
          List.OfFn.Basic.map_ofFn
        exact (List.Map.map_append interpret _ _).trans
          (congrArg₂ List.append blockRead previous)
  calc
    _ = (List.ofFn fun index : Fin polygon.joinedReadings.length => segment polygon index).map interpret :=
      (List.OfFn.Basic.ofFn_congr (fun index => (entryRead index).symm)).trans
        (List.OfFn.Basic.map_ofFn
          (function := fun index : Fin polygon.joinedReadings.length => segment polygon index)
          (transform := interpret)).symm
    _ = polygon.joinedSegments.map interpret := congrArg (List.map interpret) labels
    _ = _ := (congrArg (List.map interpret) polygon.joined_segments_chords).trans (mappedRows _)

/-- The original bounded packet and chord positions enumerate the same complete ordered subdivision labels. -/
public theorem subdivision_index_word (polygon : Polygon path) :
    List.ofFn (fun index : Fin polygon.joinedReadings.length =>
      (row polygon index, position polygon index)) =
        (List.ofFn fun original : Fin cycle.edges.length => original).flatMap
          (fun original => List.ofFn fun chord : Fin path.chords.length => (original, chord)) :=
  joined_label_table polygon fun original chord => (original, chord)

/-- The complete subdivision expands the same retained packet sources by their exact saved dyadic interval word.

The equality preserves the original source list, packet multiplicities,
bounded row order, chord order and interval endpoint records. The proof
reads the retained caches; it prepares no inverse, sample, lift or path.
-/
public theorem subdivision_word (polygon : Polygon path) :
    List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index) =
      cycle.sources.flatMap (fun original =>
        (Subdivision.dyadicEdges path.sampling.depth path.first.endpoint path.last.endpoint).map
          (fun interval => (original, interval))) := by
  let intervals := Subdivision.dyadicEdges path.sampling.depth path.first.endpoint path.last.endpoint
  let block := fun original : boundary.LiftedOccurrence identified =>
    intervals.map (fun interval => (original, interval))
  let rows := List.ofFn fun row : Fin cycle.edges.length => row
  have rowRead (row : Fin cycle.edges.length) :
      List.ofFn (fun original : Fin path.chords.length =>
        (cycle.source row, (path.chords[original.val]'original.isLt).interval)) = block (cycle.source row) := by
    let attach := fun interval : Subdivision.ParameterEdge => (cycle.source row, interval)
    have sameChords : List.ofFn (fun original : Fin path.chords.length =>
        (path.chords[original.val]'original.isLt).interval) = path.chords.map ParameterChord.interval :=
      (List.OfFn.Basic.map_ofFn
        (function := fun original : Fin path.chords.length => path.chords[original.val]'original.isLt)
        (transform := ParameterChord.interval)).symm.trans
          (congrArg (List.map ParameterChord.interval) (List.OfFn.Basic.ofFn_getElem path.chords))
    exact (List.OfFn.Basic.map_ofFn
      (function := fun original : Fin path.chords.length => (path.chords[original.val]'original.isLt).interval)
      (transform := attach)).symm.trans
        ((congrArg (List.map attach) sameChords).trans (congrArg (List.map attach) path.intervals))
  have sourceTable : List.ofFn cycle.source = cycle.sources :=
    (List.OfFn.Basic.ofFn_congr_size cycle.sources_length.symm cycle.source
      (fun original : Fin cycle.sources.length => cycle.sources[original.val]'original.isLt) (by
        intro first last same
        change cycle.sources[first.val]'(cycle.sources_length.symm ▸ first.isLt) =
          cycle.sources[last.val]'last.isLt
        exact getElem_congr rfl same (cycle.sources_length.symm ▸ first.isLt))).trans
      (List.OfFn.Basic.ofFn_getElem cycle.sources)
  have sources : rows.map cycle.source = cycle.sources :=
    (List.OfFn.Basic.map_ofFn (function := fun row : Fin cycle.edges.length => row)
      (transform := cycle.source)).trans sourceTable
  have entryRead (index : Fin polygon.joinedReadings.length) :
      subdivision polygon index =
        (cycle.source (row polygon index),
          (path.chords[(position polygon index).val]'(position polygon index).isLt).interval) :=
    Prod.ext (subdivision_source polygon index)
      ((subdivision_interval polygon index).trans (interval_at_index polygon index))
  calc
    _ = List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        (cycle.source (row polygon index),
          (path.chords[(position polygon index).val]'(position polygon index).isLt).interval)) :=
      List.OfFn.Basic.ofFn_congr entryRead
    _ = rows.flatMap (fun row => List.ofFn fun original : Fin path.chords.length =>
        (cycle.source row, (path.chords[original.val]'original.isLt).interval)) :=
      joined_label_table polygon fun row original =>
        (cycle.source row, (path.chords[original.val]'original.isLt).interval)
    _ = rows.flatMap (fun row => block (cycle.source row)) :=
      List.Flatten.flatMap_congr_direct _ _ rows (fun row _member => rowRead row)
    _ = (rows.map cycle.source).flatMap block := (List.Flatten.flatMap_map block cycle.source rows).symm
    _ = _ := congrArg (fun originals => originals.flatMap block) sources

/-- The reversed outer traversal preserves the reversed original source and dyadic-subinterval order. -/
public theorem outer_subdivision_word (polygon : Polygon path) :
    (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse =
      (cycle.sources.flatMap (fun original =>
        (Subdivision.dyadicEdges path.sampling.depth path.first.endpoint path.last.endpoint).map
          (fun interval => (original, interval)))).reverse :=
  congrArg List.reverse (subdivision_word polygon)

/-- Materialize the ordered outer source map once using a supplied retained occurrence count.

The count controls the complete finite table before reversal. Its
bounded entries read the same original polygon, packet sources and
chord intervals. The original count identity is only an index transport;
no word length, inverse bank or subdivision is constructed in the entry
callback. The subtype retains that actual table and its exact readback.
-/
public def prepareSubdivision (polygon : Polygon path) (count : Nat)
    (count_eq : count = polygon.joinedReadings.length) :
    {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse} :=
  let entries := (List.ofFn (fun index : Fin count =>
    subdivision polygon (Fin.cast count_eq index))).reverse
  ⟨entries, congrArg List.reverse
    (List.OfFn.Basic.ofFn_congr_size count_eq
      (fun index : Fin count => subdivision polygon (Fin.cast count_eq index))
      (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)
      (fun _first _last same => congrArg (subdivision polygon) (Fin.ext same)))⟩

namespace Preparation

/-- Both actual cap-image channels compare to the same original signed packet point programs.

The x channel uses the exact original signed affine occurrence at the
retained dyadic parameter. The y channel uses the actual signed sample
value in the supplied original packet bank, with its same transported
sheet and inverse owner. No chart or point program is prepared here.
-/
public def packet_images {polygon : Polygon path} {index : Fin polygon.joinedReadings.length}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (prepared : Preparation polygon index time unit) :
    NamedEquivalent prepared.coordinate.image.1.name
      (Named.exact ((boundary.occurrence (cycle.source (row polygon index)).position).point
        (BoundaryCurve.parameter polygon index time))) ×
    NamedEquivalent prepared.coordinate.image.2.name (prepared.readings.samples (row polygon index)).value.name :=
  ⟨prepared.base.transport rfl (congrArg Named.exact (affine_eq polygon index time)), prepared.parameter⟩

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
