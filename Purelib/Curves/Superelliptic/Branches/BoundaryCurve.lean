module

public import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Vector.Dependent
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Tactic.Ring

/-!
# Original curve programs along the retained joined polygon

Every joined occurrence retains its actual incoming chord and affine
interval. Supplied packet readings reuse the same cap inverse programs.
The saved original endpoint banks compare both channels at every local
or cyclic join, including a rational target that absorbed a connector.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Geometry.Rational
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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

/-- Read the same original incoming segment label of a bounded joined occurrence. -/
def segment (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) : Segment path :=
  (polygon.joinedReadings[index.val]'index.isLt).1

/-- The original segment view reads the same bounded label from the retained joined word. -/
theorem segment_eq (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    segment polygon index = (polygon.joinedReadings[index.val]'index.isLt).1 := by
  unfold segment
  rfl

/-- Read the original packet-row position of a bounded joined occurrence. -/
def row (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) : Fin cycle.edges.length :=
  (segment polygon index).1

/-- The original packet-row view reads the same bounded row from the retained joined occurrence. -/
theorem row_eq (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    row polygon index = (polygon.joinedReadings[index.val]'index.isLt).1.1 := by
  unfold row segment
  rfl

/-- The same joined label cannot be its removed terminal connector. -/
private theorem position_present (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    (segment polygon index).2 ≠ none := by
  obtain ⟨position, same⟩ := polygon.joinedReadings_position (List.getElem_mem index.isLt)
  intro absent
  have impossible : some position = (none : Option (Fin path.chords.length)) := same.symm.trans absent
  nomatch impossible

/-- Recover the actual chord position directly from the original joined label.

The executable branch reads the retained option. The original membership
law only excludes the absent case; no existential proof selects data.
-/
def position (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) : Fin path.chords.length :=
  match selected : (segment polygon index).2 with
  | some position => position
  | none => False.elim (position_present polygon index selected)

/-- The recovered position is the same original option payload. -/
theorem position_eq (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    (segment polygon index).2 = some (position polygon index) := by
  unfold position
  split
  · rename_i actual selected
    exact selected
  · rename_i absent
    exact (position_present polygon index absent).elim

/-- Read the actual supporting chord from the retained original path. -/
def chord (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    ParameterChord overlaps path.sampling.stage :=
  path.chords[(position polygon index).val]'(position polygon index).isLt

/-- The supporting chord is the complete original payload at its retained bounded path position. -/
theorem chord_at_index (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    chord polygon index = path.chords[(position polygon index).val]'(position polygon index).isLt := by
  unfold chord
  rfl

/-- The supporting chord belongs to the same retained path word. -/
theorem chord_mem (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    chord polygon index ∈ path.chords := List.getElem_mem (position polygon index).isLt

/-- The original affine-edge time at a unit parameter on the joined occurrence. -/
def parameter (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) : Fraction.Rational := (chord polygon index).parameter time

/-- The displayed time uses the supporting chord's exact two original endpoint parameters. -/
theorem parameter_read (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) : parameter polygon index time =
      (chord polygon index).1.endpoint.parameter +
        ((chord polygon index).2.endpoint.parameter - (chord polygon index).1.endpoint.parameter) * time := by
  unfold parameter ParameterChord.parameter
  rfl

/-- The recovered time agrees with the same original incoming segment's time. -/
theorem parameter_segment (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) : parameter polygon index time = (segment polygon index).parameter time := by
  unfold Segment.parameter
  rewrite [position_eq polygon index]
  rfl

/-- Every unit joined-edge parameter gives a unit time on its original affine occurrence. -/
theorem parameter_inside (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ parameter polygon index time ∧ parameter polygon index time ≤ 1 :=
  path.parameter_inside (chord polygon index) (chord_mem polygon index) unit

/-- The source time is the same supporting chord's retained initial time. -/
theorem parameter_zero (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    parameter polygon index 0 = (chord polygon index).1.endpoint.parameter := by
  rewrite [parameter_read]
  ring1

/-- The target time is the same supporting chord's retained final time. -/
theorem parameter_one (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    parameter polygon index 1 = (chord polygon index).2.endpoint.parameter := by
  rewrite [parameter_read]
  ring1

/-- The joined affine segment follows its same original signed occurrence at the recovered time.

Absorbing a terminal connector changes its sampled parameter endpoint,
but preserves the original affine endpoints and chord interval exactly.
-/
theorem affine_eq (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) :
    Affine.line (polygon.joinedReadings[index.val]'index.isLt).2.1.2
      ((polygon.joinedReadings[index.val]'index.isLt).2.2.2 -
        (polygon.joinedReadings[index.val]'index.isLt).2.1.2) time =
      (boundary.occurrence (cycle.source (row polygon index)).position).point (parameter polygon index time) := by
  let entry := polygon.joinedReadings[index.val]'index.isLt
  let evaluate : Canonical × Canonical → Canonical :=
    fun edge => Affine.line edge.1 (edge.2 - edge.1) time
  have retained : (entry.2.1.2, entry.2.2.2) = entry.1.affineEdge :=
    polygon.joinedReadings_affine (List.getElem_mem index.isLt)
  have scalar : evaluate (entry.2.1.2, entry.2.2.2) = evaluate entry.1.affineEdge :=
    congrArg evaluate retained
  have affine : Affine.line entry.2.1.2 (entry.2.2.2 - entry.2.1.2) time = entry.1.affinePoint time := by
    unfold Segment.affinePoint
    exact scalar
  have original : entry.1.affinePoint time =
      (boundary.occurrence (cycle.source entry.1.1).position).point (entry.1.parameter time) :=
    entry.1.affine_eq time
  have atTime : entry.1.parameter time = parameter polygon index time :=
    (parameter_segment polygon index time).symm
  have reading : (boundary.occurrence (cycle.source entry.1.1).position).point (entry.1.parameter time) =
      (boundary.occurrence (cycle.source entry.1.1).position).point (parameter polygon index time) :=
    congrArg (fun time => (boundary.occurrence (cycle.source entry.1.1).position).point time) atTime
  exact affine.trans (original.trans reading)

/-- The same affine point has the original indexed packet edge's exact directed coordinates. -/
theorem affine_cycle_eq (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) :
    Affine.line (polygon.joinedReadings[index.val]'index.isLt).2.1.2
      ((polygon.joinedReadings[index.val]'index.isLt).2.2.2 -
        (polygon.joinedReadings[index.val]'index.isLt).2.1.2) time =
      Affine.line (vertices.coordinate (cycle.edges[(row polygon index).val]'(row polygon index).isLt).start)
        (vertices.coordinate (cycle.edges[(row polygon index).val]'(row polygon index).isLt).finish -
          vertices.coordinate (cycle.edges[(row polygon index).val]'(row polygon index).isLt).start)
            (parameter polygon index time) :=
  (affine_eq polygon index time).trans (source_point cycle (row polygon index) (parameter polygon index time))

/-- The original supporting chord, whole packet reading, and its same transported cap inverse cache.

The complete reading is actual input data. Its retained cap coordinate
reuses the original progressive inverse and both image programs, while
the chord remains a value with its exact original lookup identity.
-/
@[expose] def Preparation (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) : Type 2 :=
  {actual : ParameterChord overlaps path.sampling.stage // actual = chord polygon index} ×
    (readings : overlaps.At (parameter polygon index time) (parameter_inside polygon index unit)) ×
      {coordinate : Progressive overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
        (readings.overlap (row polygon index)).input
        (fun stage => overlaps.cap.parameter_inside (readings.cap_inside (row polygon index) stage)) //
          coordinate = readings.capCoordinate (row polygon index)}

namespace Preparation

variable {polygon : Polygon path} {index : Fin polygon.joinedReadings.length}
  {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}

/-- Read the same retained original supporting chord. -/
@[expose] def chord (prepared : Preparation polygon index time unit) :
    ParameterChord overlaps path.sampling.stage := prepared.1.val

/-- The saved chord is exactly the original bounded path entry. -/
theorem chord_eq (prepared : Preparation polygon index time unit) :
    prepared.chord = BoundaryCurve.chord polygon index := prepared.1.property

/-- Read the complete original packet bank supplied to preparation. -/
@[expose] def readings (prepared : Preparation polygon index time unit) :
    overlaps.At (parameter polygon index time) (parameter_inside polygon index unit) := prepared.2.1

/-- Read the same original cap inverse cache over the retained input stream. -/
@[expose] def coordinate (prepared : Preparation polygon index time unit) :
    Progressive overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
      (prepared.readings.overlap (row polygon index)).input
      (fun stage => overlaps.cap.parameter_inside (prepared.readings.cap_inside (row polygon index) stage)) :=
  prepared.2.2.val

/-- The retained cap cache is literally the supplied original reading's transported cache. -/
theorem coordinate_eq (prepared : Preparation polygon index time unit) :
    prepared.coordinate = prepared.readings.capCoordinate (row polygon index) := prepared.2.2.property

/-- Compare the actual x program with the same retained joined edge's affine point. -/
def base (prepared : Preparation polygon index time unit) :
    NamedEquivalent prepared.coordinate.image.1.name
      (Named.exact (Affine.line (polygon.joinedReadings[index.val]'index.isLt).2.1.2
        ((polygon.joinedReadings[index.val]'index.isLt).2.2.2 -
          (polygon.joinedReadings[index.val]'index.isLt).2.1.2) time)) :=
  (prepared.readings.cap_base (row polygon index)).transport
    (congrArg (fun coordinate => coordinate.image.1.name) prepared.coordinate_eq).symm
    (congrArg Named.exact (affine_cycle_eq polygon index time)).symm

/-- Compare the actual y program with the same original signed point-reading program. -/
def parameter (prepared : Preparation polygon index time unit) :
    NamedEquivalent prepared.coordinate.image.2.name
      (prepared.readings.samples (row polygon index)).value.name :=
  (prepared.readings.cap_parameter (row polygon index)).transport
    (congrArg (fun coordinate => coordinate.image.2.name) prepared.coordinate_eq).symm rfl

end Preparation

/-- Retain the supplied original chord and packet reading without producing any new program bank. -/
private def ofChord (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (actual : ParameterChord overlaps path.sampling.stage) (same : actual = chord polygon index)
    (readings : overlaps.At (parameter polygon index time) (parameter_inside polygon index unit)) :
    Preparation polygon index time unit :=
  ⟨⟨actual, same⟩, readings, ⟨readings.capCoordinate (row polygon index), rfl⟩⟩

/-- Prepare the original joined boundary curve from a supplied actual packet reading.

Only the original supporting chord is looked up. The complete packet bank
and its original transported cap inverse are retained as the supplied
values; no whole-edge reading or inverse procedure is rerun.
-/
def prepare (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (readings : overlaps.At (parameter polygon index time) (parameter_inside polygon index unit)) :
    Preparation polygon index time unit :=
  let actual := chord polygon index
  ofChord polygon index time unit actual rfl readings

/-- Preparation returns the identical original whole packet reading. -/
theorem prepare_readings (polygon : Polygon path) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (readings : overlaps.At (parameter polygon index time) (parameter_inside polygon index unit)) :
    (prepare polygon index time unit readings).readings = readings := by
  unfold prepare ofChord Preparation.readings
  rfl

/-- Prepare the source from its actual saved original chord endpoint bank. -/
def source (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    Preparation polygon index 0 (by constructor <;> decide) :=
  let actual := chord polygon index
  let readings := actual.1.readingsAt (parameter_zero polygon index).symm
    (parameter_inside polygon index (by constructor <;> decide))
  ofChord polygon index 0 (by constructor <;> decide) actual rfl readings

/-- Prepare the target from its actual incoming chord endpoint bank.

The joined rational target may absorb an outgoing connector. Its true
curve endpoint remains the original incoming program, which compares
with that outgoing program through the same retained cyclic seam.
-/
def target (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    Preparation polygon index 1 (by constructor <;> decide) :=
  let actual := chord polygon index
  let readings := actual.2.readingsAt (parameter_one polygon index).symm
    (parameter_inside polygon index (by constructor <;> decide))
  ofChord polygon index 1 (by constructor <;> decide) actual rfl readings

/-- Prepare both endpoint views with one original supporting-chord lookup.

Both views retain that identical chord value. Their packet banks and cap
inverse programs come directly from its two saved original endpoint
points; neither endpoint preparation produces another whole-edge bank.
-/
def prepareEndpoints (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    Preparation polygon index 0 (by constructor <;> decide) ×
      Preparation polygon index 1 (by constructor <;> decide) :=
  let actual := chord polygon index
  let sources := actual.1.readingsAt (parameter_zero polygon index).symm
    (parameter_inside polygon index (by constructor <;> decide))
  let targets := actual.2.readingsAt (parameter_one polygon index).symm
    (parameter_inside polygon index (by constructor <;> decide))
  ⟨ofChord polygon index 0 (by constructor <;> decide) actual rfl sources,
    ofChord polygon index 1 (by constructor <;> decide) actual rfl targets⟩

/-- The paired preparation's source is the same original source preparation. -/
theorem prepareEndpoints_source (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    (prepareEndpoints polygon index).1 = source polygon index := by
  unfold prepareEndpoints source
  rfl

/-- The paired preparation's target is the same original incoming target preparation. -/
theorem prepareEndpoints_target (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    (prepareEndpoints polygon index).2 = target polygon index := by
  unfold prepareEndpoints target
  rfl

/-- Equal-time transport preserves both original cap image programs of a saved parameter point. -/
private theorem readingsAt_image {stage : Nat} (point : ParameterPoint overlaps stage)
    {time : Fraction.Rational} (same : point.endpoint.parameter = time) (inside : 0 ≤ time ∧ time ≤ 1)
    (index : Fin cycle.edges.length) :
    ((point.readingsAt same inside).capCoordinate index).image = (point.readings.capCoordinate index).image := by
  cases same
  rfl

/-- Source preparation retains both complete original source endpoint programs. -/
theorem source_image (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    (source polygon index).coordinate.image =
      ((chord polygon index).1.readings.capCoordinate (row polygon index)).image :=
  readingsAt_image (chord polygon index).1 (parameter_zero polygon index).symm
    (parameter_inside polygon index (by constructor <;> decide)) (row polygon index)

/-- Target preparation retains both complete original incoming endpoint programs. -/
theorem target_image (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    (target polygon index).coordinate.image =
      ((chord polygon index).2.readings.capCoordinate (row polygon index)).image :=
  readingsAt_image (chord polygon index).2 (parameter_one polygon index).symm
    (parameter_inside polygon index (by constructor <;> decide)) (row polygon index)

/-- The original consecutive labels determine a local chord join or the actual next packet row. -/
private theorem consecutive_cases (polygon : Polygon path)
    (first last : Fin polygon.joinedReadings.length)
    (consecutive : (segment polygon first).Consecutive (segment polygon last)) :
    (row polygon first = row polygon last ∧ (position polygon first).val + 1 = (position polygon last).val) ∨
      (row polygon last = overlaps.next (row polygon first) ∧
        (position polygon first).val + 1 = path.chords.length ∧ (position polygon last).val = 0) := by
  obtain ⟨firstPosition, lastPosition, firstSelected, lastSelected, branches⟩ := consecutive
  have firstEq : firstPosition = position polygon first :=
    Option.some.inj (firstSelected.symm.trans (position_eq polygon first))
  have lastEq : lastPosition = position polygon last :=
    Option.some.inj (lastSelected.symm.trans (position_eq polygon last))
  cases firstEq
  cases lastEq
  exact branches

/-- Construct both original program comparisons across any consecutive joined occurrences.

An actual finite index decision selects the local or cyclic branch. Local
joins retain the exact whole shared endpoint cache. At the last chord,
the original first and last endpoint banks supply both cap seam
comparisons, including the original final-to-first packet join.
-/
def join (polygon : Polygon path) (first last : Fin polygon.joinedReadings.length)
    (consecutive : (segment polygon first).Consecutive (segment polygon last))
    (incoming : Preparation polygon first 1 (by constructor <;> decide))
    (outgoing : Preparation polygon last 0 (by constructor <;> decide))
    (incoming_eq : incoming = target polygon first) (outgoing_eq : outgoing = source polygon last) :
    NamedEquivalent incoming.coordinate.image.1.name outgoing.coordinate.image.1.name ×
      NamedEquivalent incoming.coordinate.image.2.name outgoing.coordinate.image.2.name := by
  have incomingImage := (congrArg (fun prepared => prepared.coordinate.image) incoming_eq).trans
    (target_image polygon first)
  have outgoingImage := (congrArg (fun prepared => prepared.coordinate.image) outgoing_eq).trans
    (source_image polygon last)
  if withinRow : row polygon first = row polygon last ∧
      (position polygon first).val + 1 = (position polygon last).val then
    have bound : (position polygon first).val + 1 < path.chords.length :=
      withinRow.2.symm ▸ (position polygon last).isLt
    have adjacent := path.endpoints.get_adjacent (position polygon first).val bound
    have points : (chord polygon first).2 = (chord polygon last).1 :=
      adjacent.trans (congrArg Prod.fst (getElem_congr (Eq.refl path.chords) withinRow.2 bound))
    have programs : incoming.coordinate.image = outgoing.coordinate.image :=
      incomingImage.trans
        ((congrArg (fun point : ParameterPoint overlaps path.sampling.stage =>
          (point.readings.capCoordinate (row polygon first)).image) points).trans
            ((congrArg (fun index : Fin cycle.edges.length =>
              ((chord polygon last).1.readings.capCoordinate index).image) withinRow.1).trans
                outgoingImage.symm))
    exact ⟨(NamedEquivalent.refl _).transport rfl (congrArg (fun image => image.1.name) programs),
      (NamedEquivalent.refl _).transport rfl (congrArg (fun image => image.2.name) programs)⟩
  else
    have following : row polygon last = overlaps.next (row polygon first) ∧
        (position polygon first).val + 1 = path.chords.length ∧ (position polygon last).val = 0 :=
      (consecutive_cases polygon first last consecutive).resolve_left withinRow
    have lastPoint : (chord polygon first).2 = path.last :=
      path.endpoints.get_last (position polygon first) following.2.1
    have firstPoint : (chord polygon last).1 = path.first :=
      path.endpoints.get_first (position polygon last) following.2.2
    have targetPrograms : incoming.coordinate.image =
        (path.targets.capCoordinate (row polygon first)).image :=
      incomingImage.trans
        ((congrArg (fun point : ParameterPoint overlaps path.sampling.stage =>
          (point.readings.capCoordinate (row polygon first)).image) lastPoint).trans
            (readingsAt_image path.last path.last_time (by constructor <;> decide) (row polygon first)).symm)
    have sourcePrograms : outgoing.coordinate.image =
        (path.sources.capCoordinate (overlaps.next (row polygon first))).image :=
      outgoingImage.trans
        ((congrArg (fun point : ParameterPoint overlaps path.sampling.stage =>
          (point.readings.capCoordinate (row polygon last)).image) firstPoint).trans
            ((readingsAt_image path.first path.first_time (by constructor <;> decide)
              (row polygon last)).symm.trans
                (congrArg (fun index : Fin cycle.edges.length => (path.sources.capCoordinate index).image)
                  following.1)))
    let base := overlaps.cap_seam_base path.sources path.targets (row polygon first)
    let parameter := cap_seam_parameter (cells := cells) (refined := refined) (boundary := boundary)
      (cycle := cycle) (vertices := vertices) (identified := identified)
      (ambient := domains.val.bank.ambient) (ambient_eq := rfl)
      overlaps path.sources path.targets (row polygon first)
    exact ⟨base.transport (congrArg (fun image => image.1.name) targetPrograms).symm
        (congrArg (fun image => image.1.name) sourcePrograms).symm,
      parameter.transport (congrArg (fun image => image.2.name) targetPrograms).symm
        (congrArg (fun image => image.2.name) sourcePrograms).symm⟩

/-- The actual cyclic successor has the original consecutive label in an embedded joined word.

The saved closed endpoint law identifies the unit and zero endpoint
readings. Embeddedness then identifies their directed original labels;
the other two endpoint alternatives would identify zero with one.
-/
theorem cyclic_consecutive (polygon : Polygon path) (embedded : polygon.Embedded)
    (index : Fin polygon.joinedReadings.length) :
    (segment polygon index).Consecutive
      (segment polygon (Successor.cyclicSuccessor polygon.joinedReadings_pos index)) := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  let first := polygon.joinedReadings[index.val]'index.isLt
  let last := polygon.joinedReadings[next.val]'next.isLt
  have joined : first.2.2.1 = last.2.1.1 :=
    congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos index)
  have same : Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) 1 =
      Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) 0 :=
    (Affine.line_one _ _).trans (joined.trans (Affine.line_zero _ _).symm)
  have cases := (embedded.2 first last (List.getElem_mem index.isLt) (List.getElem_mem next.isLt)
    1 0 (by constructor <;> decide) (by constructor <;> decide)).mp same
  rcases cases with sameLabel | forward | backward
  · exact ((by decide : (1 : Fraction.Rational) ≠ 0) sameLabel.2).elim
  · exact forward.1
  · exact ((by decide : (1 : Fraction.Rational) ≠ 0) backward.2.1).elim

/-- The original complete dependent-vector construction interface at a retained count. -/
private def EndpointBuilders (count : Nat) : Type 3 :=
  {family : Fin count → Type 2} → ((index : Fin count) → family index) → DependentVector family

/-- A count-transported original vector constructor retains each exact supplied entry. -/
private theorem endpointBuilder_get {count originalCount : Nat} (same : count = originalCount)
    {family : Fin originalCount → Type 2} (entries : (index : Fin originalCount) → family index)
    (index : Fin originalCount) :
    ((Eq.ndrec (motive := EndpointBuilders) (@DependentVector.ofFn.{2} count) same) entries).get index =
      entries index := by
  cases same
  exact DependentVector.ofFn_get entries index

/-- The complete original cyclic successor interface at a retained count. -/
private def CyclicSuccessors (count : Nat) : Type :=
  (positive : 0 < count) → Fin count → Fin count

/-- Transporting the complete successor interface keeps its original bounded reading. -/
private theorem cyclicSuccessor_read {count originalCount : Nat} (same : count = originalCount)
    (positive : 0 < originalCount) (index : Fin originalCount) :
    (Eq.ndrec (motive := CyclicSuccessors) (@Successor.cyclicSuccessor count) same) positive index =
      Successor.cyclicSuccessor positive index := by
  cases same
  rfl

/-- One retained pair of original curve-endpoint preparations for every joined occurrence.

The original dependent vector materializes all entries once. Each pair
keeps its actual incoming chord, complete original endpoint packet banks,
and the same original cap inverse programs at those two endpoints.
-/
@[expose] def EndpointBank (polygon : Polygon path) : Type 3 :=
  DependentVector fun index : Fin polygon.joinedReadings.length =>
    Preparation polygon index 0 (by constructor <;> decide) ×
      Preparation polygon index 1 (by constructor <;> decide)

namespace EndpointBank

/-- Read one same retained endpoint pair at its original bounded occurrence. -/
@[expose] def get {polygon : Polygon path} (bank : EndpointBank polygon)
    (index : Fin polygon.joinedReadings.length) :
    Preparation polygon index 0 (by constructor <;> decide) ×
      Preparation polygon index 1 (by constructor <;> decide) := DependentVector.get bank index

/-- Read the original source preparation stored in the selected retained pair. -/
@[expose] def source {polygon : Polygon path} (bank : EndpointBank polygon)
    (index : Fin polygon.joinedReadings.length) : Preparation polygon index 0 (by constructor <;> decide) :=
  (bank.get index).1

/-- Read the original incoming target preparation stored in the selected retained pair. -/
@[expose] def target {polygon : Polygon path} (bank : EndpointBank polygon)
    (index : Fin polygon.joinedReadings.length) : Preparation polygon index 1 (by constructor <;> decide) :=
  (bank.get index).2

/-- Materialize all original endpoint pairs at one supplied retained occurrence count.

The complete original dependent-vector constructor is specialized at the
numeric count before its exact count identity transports the interface.
Its callback then shares one supporting chord between both saved endpoint
preparations. Subsequent queries only read that same materialized spine.
-/
def ofPolygon (polygon : Polygon path) (count : Nat) (count_eq : count = polygon.joinedReadings.length) :
    EndpointBank polygon :=
  let original : EndpointBuilders count := @DependentVector.ofFn.{2} count
  let construct : EndpointBuilders polygon.joinedReadings.length :=
    Eq.ndrec (motive := EndpointBuilders) original count_eq
  construct (fun index => prepareEndpoints polygon index)

/-- The complete bank retains exactly the original paired endpoint preparation at each index. -/
theorem get_ofPolygon (polygon : Polygon path) (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (index : Fin polygon.joinedReadings.length) :
    (ofPolygon polygon count count_eq).get index = prepareEndpoints polygon index := by
  unfold ofPolygon get
  exact endpointBuilder_get count_eq (fun index => prepareEndpoints polygon index) index

/-- A stored source in the constructed bank is the same original source preparation. -/
theorem source_eq (polygon : Polygon path) (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (index : Fin polygon.joinedReadings.length) :
    (ofPolygon polygon count count_eq).source index = BoundaryCurve.source polygon index :=
  (congrArg Prod.fst (get_ofPolygon polygon count count_eq index)).trans (prepareEndpoints_source polygon index)

/-- A stored target in the constructed bank is the same original incoming target preparation. -/
theorem target_eq (polygon : Polygon path) (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (index : Fin polygon.joinedReadings.length) :
    (ofPolygon polygon count count_eq).target index = BoundaryCurve.target polygon index :=
  (congrArg Prod.snd (get_ofPolygon polygon count count_eq index)).trans (prepareEndpoints_target polygon index)

/-- Both retained endpoint views keep their same original supporting chord. -/
theorem chord_eq {polygon : Polygon path} (bank : EndpointBank polygon)
    (index : Fin polygon.joinedReadings.length) :
    (bank.source index).chord = BoundaryCurve.chord polygon index ∧
      (bank.target index).chord = BoundaryCurve.chord polygon index :=
  ⟨(bank.source index).chord_eq, (bank.target index).chord_eq⟩

/-- Compare both cached endpoint programs at the actual original cyclic successor.

The supplied materialized bank retains its exact construction identity.
The local or cyclic comparison consumes its saved endpoint values and
preserves the final-to-first packet seam without rematerializing a bank.
-/
def cyclicJoin (polygon : Polygon path) (bank : EndpointBank polygon)
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (bank_eq : bank = ofPolygon polygon count count_eq) (embedded : polygon.Embedded)
    (index : Fin polygon.joinedReadings.length) :
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    NamedEquivalent (bank.target index).coordinate.image.1.name (bank.source next).coordinate.image.1.name ×
      NamedEquivalent (bank.target index).coordinate.image.2.name
        (bank.source next).coordinate.image.2.name :=
  let original : CyclicSuccessors count := @Successor.cyclicSuccessor count
  let successor : CyclicSuccessors polygon.joinedReadings.length :=
    Eq.ndrec (motive := CyclicSuccessors) original count_eq
  let next := successor polygon.joinedReadings_pos index
  have next_eq : next = Successor.cyclicSuccessor polygon.joinedReadings_pos index :=
    cyclicSuccessor_read count_eq polygon.joinedReadings_pos index
  let compared := join polygon index next
    (next_eq.symm ▸ cyclic_consecutive polygon embedded index)
    (bank.target index) (bank.source next)
    ((congrArg (fun retained => retained.target index) bank_eq).trans (target_eq polygon count count_eq index))
    ((congrArg (fun retained => retained.source next) bank_eq).trans (source_eq polygon count count_eq next))
  Eq.ndrec (motive := fun last =>
    NamedEquivalent (bank.target index).coordinate.image.1.name (bank.source last).coordinate.image.1.name ×
      NamedEquivalent (bank.target index).coordinate.image.2.name (bank.source last).coordinate.image.2.name)
    compared next_eq

end EndpointBank

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
