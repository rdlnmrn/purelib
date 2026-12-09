module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Points
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Coordinates
public import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Occurrences
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Topology.Polygon.Stokes
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.List.Flatten.Index
import Purelib.Data.List.Map
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters.Refinement
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.Tactic.Ring

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! Native saved child positions read the same global spatial node and
fine triangle-host endpoint. The original right preparation and point
cache remain actual values, with their original construction identities. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Collar (outerTriangleParameters_outer)
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

open ParameterPath.SpatialRefinement (FineWords)

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
  {polygon : Polygon path} {extra : Nat}
  {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

namespace RefinedParent

/-- The saved child count is the original binary subdivision width. -/
public theorem count_pow (parent : RefinedParent polygon extra saved) : parent.count = 2 ^ extra :=
  parent.count_eq.trans ((congrArg List.length parent.children_eq).trans
    (Subdivision.dyadicEdges_length extra parent.original.2.left parent.original.2.right))

end RefinedParent

namespace RefinedEntry

/-- Read the same native child's global position using its cached parent width.

The original old-chord position selects its uniform block. Multiplication
by the already retained parent count and addition of the original native
index give the same flattened position, without a search or new cache.
-/
public def spatialIndex (entry : RefinedEntry polygon extra saved) (spatial : path.SpatialRefinement extra) :
    Fin spatial.chords.length := by
  let oldPosition := position polygon entry.parent.index
  let blockWidth := entry.parent.count
  let fiber := fun block : (originalChord : ParameterChord overlaps path.sampling.stage) ×
    ParameterPath.SubdivisionBlock overlaps path.sampling.stage extra originalChord => block.2.val
  have uniform : ∀ block ∈ spatial.blocks, (fiber block).length = blockWidth :=
    fun block _member => block.2.length.trans entry.parent.count_pow.symm
  let blockPosition : Fin spatial.blocks.length :=
    ⟨oldPosition.val, oldPosition.isLt.trans_eq spatial.blocks_length.symm⟩
  have bound := Flatten.flatMap_index_lt spatial.blocks fiber blockWidth uniform blockPosition entry.index
  exact ⟨oldPosition.val * blockWidth + entry.index.val,
    bound.trans_eq (congrArg List.length spatial.chords_eq).symm⟩

/-- The global position uses only its actual original parent position, saved count and native child index. -/
public theorem spatialIndex_val (entry : RefinedEntry polygon extra saved) (spatial : path.SpatialRefinement extra) :
    (entry.spatialIndex spatial).val =
      (position polygon entry.parent.index).val * entry.parent.count + entry.index.val := by
  unfold spatialIndex
  rfl

/-- The global child position reads the identical complete point pair retained by the original native reader.

The scalar flattening index is derived from uniform stored block lengths.
Original get_val and points_val transport only the same cached child
payloads; interval equality is not used to select another point program.
-/
public theorem spatialIndex_points (entry : RefinedEntry polygon extra saved)
    (spatial : path.SpatialRefinement extra) :
    spatial.chords[(entry.spatialIndex spatial).val]'(entry.spatialIndex spatial).isLt =
      (entry.points spatial).val := by
  let oldPosition := position polygon entry.parent.index
  let blockWidth := entry.parent.count
  let fiber := fun block : (originalChord : ParameterChord overlaps path.sampling.stage) ×
    ParameterPath.SubdivisionBlock overlaps path.sampling.stage extra originalChord => block.2.val
  have uniform : ∀ block ∈ spatial.blocks, (fiber block).length = blockWidth :=
    fun block _member => block.2.length.trans entry.parent.count_pow.symm
  have oldBound : oldPosition.val < spatial.blocks.length :=
    oldPosition.isLt.trans_eq spatial.blocks_length.symm
  have indexEq := entry.spatialIndex_val spatial
  have flatBound : oldPosition.val * blockWidth + entry.index.val < (spatial.blocks.flatMap fiber).length :=
    (indexEq ▸ (entry.spatialIndex spatial).isLt).trans_eq (congrArg List.length spatial.chords_eq)
  have flattened := Flatten.getElem_flatMap_uniform spatial.blocks fiber blockWidth uniform
    oldPosition.val oldBound entry.index.val entry.index.isLt flatBound
  have original := getElem_congr spatial.chords_eq indexEq (entry.spatialIndex spatial).isLt
  have blockRead := spatial.get_val oldPosition oldBound
  have nativeBound : entry.index.val < (spatial.get oldPosition).val.length :=
    entry.index.isLt.trans_eq (entry.parent.count_pow.trans (spatial.get oldPosition).length.symm)
  have nativeRead := getElem_congr blockRead (Eq.refl entry.index.val) nativeBound
  exact (original.trans flattened).trans ((entry.points_val spatial nativeBound).trans nativeRead).symm

/-- The saved right preparation's original point program agrees with its same actual fine host endpoint.

Both point pair and BoundaryCurve preparation are supplied as values,
with their original construction identities. The source row and global
child position are derived internally. No Samples, preparation, host,
point bank, lifted word or collar is constructed again.
-/
public def equivalent_right_preparation {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {commonSaved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval})
    (actual_eq : actual = entry.points spatial)
    (prepared : Preparation polygon entry.parent.index entry.right entry.bounds.2.1)
    (prepared_eq : prepared = entry.prepareRight actual) :
    let sourceIndex := row polygon entry.parent.index
    let selected := words.get sourceIndex
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
    NamedEquivalent
      (Occurrence.Samples.value
        (inside := parameter_inside polygon entry.parent.index entry.bounds.2.1)
        (prepared.readings.samples sourceIndex)).name
      ((fine.mesh (boundary.occurrence selected.source.position).face).vertices.value
        ((selected.hosts.get hostPosition).edge.finish)).name := by
  intro sourceIndex selected globalPosition hostPosition
  let node := spatial.chords[(entry.spatialIndex spatial).val]'(entry.spatialIndex spatial).isLt
  have nodeEq : node = actual.val :=
    (entry.spatialIndex_points spatial).trans (congrArg Subtype.val actual_eq).symm
  let compared := FineWords.equivalent_right_node words retains sourceIndex globalPosition
  have rawValue := congrArg (fun chord : ParameterChord overlaps path.sampling.stage =>
    Occurrence.Samples.value (inside := chord.2.endpoint.inside) (chord.2.readings.samples sourceIndex)) nodeEq
  have readingsEq := (congrArg Preparation.readings prepared_eq).trans (entry.prepareRight_readings_eq actual)
  have preparedValue :
      Occurrence.Samples.value
        (inside := parameter_inside polygon entry.parent.index entry.bounds.2.1)
        (prepared.readings.samples sourceIndex) =
      Occurrence.Samples.value (inside := actual.val.2.endpoint.inside)
        (actual.val.2.readings.samples sourceIndex) :=
    (congrArg (fun readings : overlaps.At (parameter polygon entry.parent.index entry.right)
        (parameter_inside polygon entry.parent.index entry.bounds.2.1) =>
      Occurrence.Samples.value
        (inside := parameter_inside polygon entry.parent.index entry.bounds.2.1)
        (readings.samples sourceIndex)) readingsEq).trans
      (actual.val.2.readingsAt_value (entry.points_right actual)
        (parameter_inside polygon entry.parent.index entry.bounds.2.1) sourceIndex)
  exact compared.transport
    (congrArg (fun value : CoherentNamed => value.name) (rawValue.trans preparedValue.symm)) (Eq.refl _)

/-- The first native child retains the original complete source ParameterPoint cache.

The original saved block supplies its exact path endpoint. The supplied
actual child is read from that same block; no equal-parameter replacement
of Samples or cap coordinates is made.
-/
public theorem points_first
    (entry : RefinedEntry polygon extra saved) (spatial : path.SpatialRefinement extra)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval})
    (actual_eq : actual = entry.points spatial) (first : entry.index.val = 0) :
    actual.val.1 = (chord polygon entry.parent.index).1 := by
  let block := spatial.get (position polygon entry.parent.index)
  have nativeBound : entry.index.val < block.val.length :=
    entry.index.isLt.trans_eq (entry.parent.count_pow.trans block.length.symm)
  have sameChild : actual.val = block.val[entry.index.val]'nativeBound :=
    (congrArg Subtype.val actual_eq).trans (entry.points_val spatial nativeBound)
  have original := block.property.1.get_first ⟨entry.index.val, nativeBound⟩ first
  exact (congrArg Prod.fst sameChild).trans
    (original.trans (congrArg Prod.fst (chord_at_index polygon entry.parent.index)).symm)

/-- The final native child retains the original complete incoming target ParameterPoint cache.

The final native position is taken in the original forward child word,
regardless of the cap's reversed face traversal. This is equality of
complete saved packet endpoints, not only their affine parameters.
-/
public theorem points_last
    (entry : RefinedEntry polygon extra saved) (spatial : path.SpatialRefinement extra)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval})
    (actual_eq : actual = entry.points spatial) (last : entry.index.val + 1 = entry.parent.count) :
    actual.val.2 = (chord polygon entry.parent.index).2 := by
  let block := spatial.get (position polygon entry.parent.index)
  have nativeBound : entry.index.val < block.val.length :=
    entry.index.isLt.trans_eq (entry.parent.count_pow.trans block.length.symm)
  have sameChild : actual.val = block.val[entry.index.val]'nativeBound :=
    (congrArg Subtype.val actual_eq).trans (entry.points_val spatial nativeBound)
  have final : entry.index.val + 1 = block.val.length :=
    last.trans (entry.parent.count_pow.trans block.length.symm)
  have original := block.property.1.get_last ⟨entry.index.val, nativeBound⟩ final
  exact (congrArg Prod.snd sameChild).trans
    (original.trans (congrArg Prod.snd (chord_at_index polygon entry.parent.index)).symm)

/-- The actual saved right point has the base coordinate of its same original fine host endpoint.

The source row and global child position use the original bounded parent
and native child. Only scalar point and source readbacks identify the
rational coordinate; the host and full point caches remain unchanged.
-/
public theorem right_coordinate {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {commonSaved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval})
    (actual_eq : actual = entry.points spatial) :
    let sourceIndex := row polygon entry.parent.index
    let selected := words.get sourceIndex
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
    (fine.mesh (boundary.occurrence selected.source.position).face).vertices.coordinate
        ((selected.hosts.get hostPosition).edge.finish) =
      (boundary.occurrence (cycle.source sourceIndex).position).point actual.val.2.endpoint.parameter := by
  intro sourceIndex selected globalPosition hostPosition
  let node := spatial.chords[(entry.spatialIndex spatial).val]'(entry.spatialIndex spatial).isLt
  have nodeEq : node = actual.val :=
    (entry.spatialIndex_points spatial).trans (congrArg Subtype.val actual_eq).symm
  have sameTime : node.2.endpoint.parameter = actual.val.2.endpoint.parameter :=
    congrArg (fun chord : ParameterChord overlaps path.sampling.stage => chord.2.endpoint.parameter) nodeEq
  have originalSource := congrArg (fun source : boundary.LiftedOccurrence identified =>
    (boundary.occurrence source.position).point actual.val.2.endpoint.parameter) selected.source_eq
  exact ((FineWords.right_coordinate words sourceIndex globalPosition).trans
    (congrArg (fun time => (boundary.occurrence selected.source.position).point time) sameTime)).trans
      originalSource

/-- The actual saved left point has the base coordinate of its same original fine host endpoint.

The source row and global child position use the original bounded parent
and native child. Only scalar point and source readbacks identify the
rational coordinate; the host and full point caches remain unchanged.
-/
public theorem left_coordinate {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {commonSaved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval})
    (actual_eq : actual = entry.points spatial) :
    let sourceIndex := row polygon entry.parent.index
    let selected := words.get sourceIndex
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
    (fine.mesh (boundary.occurrence selected.source.position).face).vertices.coordinate
        ((selected.hosts.get hostPosition).edge.start) =
      (boundary.occurrence (cycle.source sourceIndex).position).point actual.val.1.endpoint.parameter := by
  intro sourceIndex selected globalPosition hostPosition
  let node := spatial.chords[(entry.spatialIndex spatial).val]'(entry.spatialIndex spatial).isLt
  have nodeEq : node = actual.val :=
    (entry.spatialIndex_points spatial).trans (congrArg Subtype.val actual_eq).symm
  have sameTime : node.1.endpoint.parameter = actual.val.1.endpoint.parameter :=
    congrArg (fun chord : ParameterChord overlaps path.sampling.stage => chord.1.endpoint.parameter) nodeEq
  have originalSource := congrArg (fun source : boundary.LiftedOccurrence identified =>
    (boundary.occurrence source.position).point actual.val.1.endpoint.parameter) selected.source_eq
  exact ((FineWords.left_coordinate words sourceIndex globalPosition).trans
    (congrArg (fun time => (boundary.occurrence selected.source.position).point time) sameTime)).trans
      originalSource

end RefinedEntry

/-- Equal original source and clock readings transport the same saved sample cache. -/
private def packet_samples_at
    (coordinates : HoleBoundary.Coordinates boundary)
    {first last : boundary.LiftedOccurrence identified} (sourceEq : first = last)
    {firstTime lastTime : Fraction.Rational} (clock : firstTime = lastTime)
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (samples : Occurrence.Samples (boundary.occurrence last.position)
      (coordinates.get last.position) last.sheet firstTime firstUnit) :
    Occurrence.Samples (boundary.occurrence first.position)
      (coordinates.get first.position) first.sheet lastTime lastUnit := by
  cases sourceEq
  cases clock
  exact samples

/-- Equal-source, equal-clock transport preserves the complete original coherent program. -/
private theorem packet_samples_at_value
    (coordinates : HoleBoundary.Coordinates boundary)
    {first last : boundary.LiftedOccurrence identified} (sourceEq : first = last)
    {firstTime lastTime : Fraction.Rational} (clock : firstTime = lastTime)
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (samples : Occurrence.Samples (boundary.occurrence last.position)
      (coordinates.get last.position) last.sheet firstTime firstUnit) :
    Occurrence.Samples.value (inside := lastUnit)
        (packet_samples_at coordinates sourceEq clock firstUnit lastUnit samples) =
      Occurrence.Samples.value (inside := firstUnit) samples := by
  cases sourceEq
  cases clock
  rfl

namespace RefinedEntry

variable {common : Nat}
  {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {commonSaved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

/-- Read the same fine signed-word position as the saved global native child.

Only the original host-count and word-length identities cast the bound.
The index retains the actual spatial child value and does not search or
rebuild either the packet source word or its host bank.
-/
@[expose] public def finePosition
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors) :
    Fin (words.get (row polygon entry.parent.index)).subdivision.edges.length :=
  let selected := words.get (row polygon entry.parent.index)
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  Fin.cast (selected.hosts_count.symm.trans selected.hosts.count_eq) globalPosition

/-- The same fine signed position reads the original saved child's complete interval. -/
public theorem finePosition_interval
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors) :
    words.intervals[(entry.finePosition spatial words).val]'
        ((entry.finePosition spatial words).isLt.trans_eq
          (words.get (row polygon entry.parent.index)).subdivision.intervals_length) = entry.interval := by
  let position := entry.spatialIndex spatial
  have bound : position.val < (spatial.chords.map ParameterChord.interval).length :=
    position.isLt.trans_eq (List.Map.length_map ParameterChord.interval spatial.chords).symm
  have intervalRead : words.intervals[position.val]'
        (position.isLt.trans_eq ((FineWords.spatial_count words).symm.trans words.count_eq)) =
      (spatial.chords[position.val]'position.isLt).interval :=
    (getElem_congr words.intervals_eq (Eq.refl position.val)
      (position.isLt.trans_eq ((FineWords.spatial_count words).symm.trans words.count_eq))).trans
      (List.Map.getElem_map ParameterChord.interval spatial.chords position.val position.isLt bound)
  exact intervalRead.trans
    ((congrArg ParameterChord.interval (entry.spatialIndex_points spatial)).trans
      (entry.points spatial).property)

/-- The reversed outer side remains within its same old supporting chord. -/
public theorem outer_unit (entry : RefinedEntry polygon extra saved)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ entry.right + (entry.left - entry.right) * time ∧
      entry.right + (entry.left - entry.right) * time ≤ 1 := by
  have bounded := Box.coordinate_between entry.bounds.2.1 entry.bounds.1 unit
  have scalar : entry.right + time * (entry.left - entry.right) =
      entry.right + (entry.left - entry.right) * time := by ring1
  exact ⟨bounded.1.trans_eq scalar, scalar.symm.trans_le bounded.2⟩

/-- The cap's reversed side and the same fine signed edge have identical original packet clocks.

Cap time traverses right to left. The original fine word traverses left
to right, so its parameter is exactly one minus cap time. The actual child
interval is read through the stored spatial map, without another interval
subdivision or a second choice of packet source.
-/
public theorem outer_clock
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors) (time : Fraction.Rational) :
    (words.get (row polygon entry.parent.index)).subdivision.localParameter
        (entry.finePosition spatial words) (1 - time) =
      parameter polygon entry.parent.index (entry.right + (entry.left - entry.right) * time) := by
  have intervalRead := entry.finePosition_interval spatial words
  have selectedRead := congrArg (fun interval : Subdivision.ParameterEdge =>
    interval.left.parameter + (1 - time) * (interval.right.parameter - interval.left.parameter)) intervalRead
  have sameScalar : entry.interval.left.parameter +
      (1 - time) * (entry.interval.right.parameter - entry.interval.left.parameter) =
      entry.interval.right.parameter + (entry.interval.left.parameter - entry.interval.right.parameter) * time :=
    by ring1
  have capScalar := congrArg (parameter polygon entry.parent.index)
    (congrArg Prod.fst (outerTriangleParameters_outer
      entry.left entry.right time))
  exact selectedRead.trans (sameScalar.trans
    (capScalar.symm.trans (entry.outer_parameter time)).symm)

/-- The inverse bank at the same retained fine signed child. -/
@[expose] public def FineCoordinates
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors) : Type 1 :=
  let selected := words.get (row polygon entry.parent.index)
  EdgeBank.Entry.Coordinates
    (fine.mesh (boundary.occurrence selected.source.position).face)
    (selected.subdivision.selected (entry.finePosition spatial words)).1

/-- Actual saved samples at the same fine signed child and its original incoming prefix sheet. -/
@[expose] public def FineSamples
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (coordinates : entry.FineCoordinates spatial words)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) : Type 1 :=
  let selected := words.get (row polygon entry.parent.index)
  let word := selected.subdivision
  let position := entry.finePosition spatial words
  let occurrence := boundary.occurrence selected.source.position
  EdgeBank.Entry.SignedSamples
    ((cells.get occurrence.face).budget.withDepthFloor (cells.get occurrence.face).comparison.floor
      |>.withDepthFloor (cells.depth + common))
    (fine.mesh occurrence.face) (fine.moves occurrence.face)
    (word.selected position).1 (word.selected_member position) coordinates
    (word.selected position).2 (word.incoming position) time unit

/-- Read the actual retained fine host's affine base point at its signed traversal time.

The saved spatial index selects the same host through its retained count
identities. The supplied fine mesh provides its original vertex readings;
no host lookup table, mesh or parameter sample is prepared again.
-/
@[expose] public def hostPoint
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (fine : CellMeshes.Refinement cells (cells.depth + common))
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors) (time : Fraction.Rational) :
    Gaussian.Basic.Canonical :=
  let selected := words.get (row polygon entry.parent.index)
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
  let mesh := fine.mesh (boundary.occurrence selected.source.position).face
  let host := selected.hosts.get hostPosition
  Affine.line (mesh.vertices.coordinate host.edge.start)
    (mesh.vertices.coordinate host.edge.finish - mesh.vertices.coordinate host.edge.start) time

/-- Read the same saved fine signed sample's original coherent output.

The retained fine mesh, selected signed entry, prefix sheet and sample
family stay explicit. This delegates to the original stored-output reader
with its actual bank, membership and signed unit proof.
-/
@[expose] public def fineValue
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (fine : CellMeshes.Refinement cells (cells.depth + common))
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (coordinates : entry.FineCoordinates spatial words)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (samples : entry.FineSamples spatial words coordinates time unit) : CoherentNamed :=
  let selected := words.get (row polygon entry.parent.index)
  let position := entry.finePosition spatial words
  let occurrence := boundary.occurrence selected.source.position
  EdgeBank.Entry.Samples.value (mesh := fine.mesh occurrence.face)
    (bank := fine.moves occurrence.face) (member := selected.subdivision.selected_member position)
    (inside := EdgeBank.Entry.orientedTime_inside (selected.subdivision.selected position).2 unit) samples

/-- The same prepared packet reading agrees with actual fine samples along the entire reversed child side.

Both interior samples remain actual supplied values. The original child
point pair supplies its already saved positive-source endpoint sample,
selected by the retained reversal flag. Equal-clock and equal-source
transports only change dependent indices, then the original local-time
comparison retains its own residual protocol and auxiliary move witnesses.
-/
public def equivalent_outer_samples
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (prepared : Preparation polygon entry.parent.index
      (entry.right + (entry.left - entry.right) * time) (entry.outer_unit unit))
    (fineCoordinates : entry.FineCoordinates spatial words)
    (fineRetained : entry.FineSamples spatial words fineCoordinates (1 - time)
      (EdgeBank.Entry.orientedTime_inside true unit)) :
    NamedEquivalent
      (Occurrence.Samples.value
        (inside := parameter_inside polygon entry.parent.index (entry.outer_unit unit))
        (prepared.readings.samples (row polygon entry.parent.index))).name
      (entry.fineValue fine spatial words fineCoordinates (1 - time)
        (EdgeBank.Entry.orientedTime_inside true unit) fineRetained).name := by
  let sourceIndex := row polygon entry.parent.index
  let selected := words.get sourceIndex
  let word := selected.subdivision
  let position := entry.finePosition spatial words
  let fineUnit := EdgeBank.Entry.orientedTime_inside true unit
  let interval := words.intervals[position.val]'(position.isLt.trans_eq word.intervals_length)
  let child := entry.points spatial
  let endpoint := if (word.selected position).2 then interval.right else interval.left
  let anchor := if (word.selected position).2 then child.val.2 else child.val.1
  have childInterval : child.val.interval = interval :=
    child.property.trans (entry.finePosition_interval spatial words).symm
  have anchorClock : anchor.endpoint.parameter = endpoint.parameter := by
    change (if (word.selected position).2 then child.val.2 else child.val.1).endpoint.parameter =
      (if (word.selected position).2 then interval.right else interval.left).parameter
    cases reversed : (word.selected position).2 with
    | false =>
        rewrite [ite_eq_right (show (false : Bool) ≠ true by decide),
          ite_eq_right (show (false : Bool) ≠ true by decide)]
        exact congrArg (fun edge : Subdivision.ParameterEdge => edge.left.parameter) childInterval
    | true =>
        rewrite [ite_eq_left (Eq.refl true), ite_eq_left (Eq.refl true)]
        exact congrArg (fun edge : Subdivision.ParameterEdge => edge.right.parameter) childInterval
  let anchorSamples := packet_samples_at overlaps.coordinates selected.source_eq anchorClock
    anchor.endpoint.inside endpoint.inside (anchor.readings.samples sourceIndex)
  let originalSamples := packet_samples_at overlaps.coordinates selected.source_eq
    (entry.outer_clock spatial words time).symm
    (parameter_inside polygon entry.parent.index (entry.outer_unit unit))
    (word.localParameter_inside position fineUnit) (prepared.readings.samples sourceIndex)
  let compared := word.equivalent_at_local_time (source := refined) (fine := fine) retains
    (overlaps.coordinates.get selected.source.position) position (1 - time) fineUnit
    anchorSamples originalSamples fineCoordinates fineRetained
  have originalValue :
      Occurrence.Samples.value (inside := word.localParameter_inside position fineUnit) originalSamples =
        Occurrence.Samples.value
          (inside := parameter_inside polygon entry.parent.index (entry.outer_unit unit))
          (prepared.readings.samples sourceIndex) :=
    packet_samples_at_value overlaps.coordinates selected.source_eq
      (entry.outer_clock spatial words time).symm
      (parameter_inside polygon entry.parent.index (entry.outer_unit unit))
      (word.localParameter_inside position fineUnit) (prepared.readings.samples sourceIndex)
  exact compared.transport (congrArg (fun value : CoherentNamed => value.name) originalValue) (Eq.refl _)

/-- The same actual fine host side at one minus cap time has the original packet's exact base point.

The directed host endpoints are read from the saved host word. Their
original affine interpolation agrees with the same coarse signed
occurrence at the clock already derived from the saved spatial child.
-/
public theorem outer_host_point
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors) (time : Fraction.Rational) :
    entry.hostPoint fine spatial words (1 - time) =
      (boundary.occurrence (cycle.source (row polygon entry.parent.index)).position).point
        (parameter polygon entry.parent.index (entry.right + (entry.left - entry.right) * time)) := by
  let selected := words.get (row polygon entry.parent.index)
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
  let mesh := fine.mesh (boundary.occurrence selected.source.position).face
  let host := selected.hosts.get hostPosition
  let interval := words.intervals[globalPosition.val]'(globalPosition.isLt.trans_eq words.count_eq)
  let occurrence := boundary.occurrence selected.source.position
  have endpoints := congrArg₂ (fun first last : Gaussian.Basic.Canonical =>
    Affine.line first (last - first) (1 - time))
      (selected.left_coordinate globalPosition) (selected.right_coordinate globalPosition)
  have lines := congrArg₂ (fun first last : Gaussian.Basic.Canonical =>
    Affine.line first (last - first) (1 - time))
      (occurrence.point_eq interval.left.parameter) (occurrence.point_eq interval.right.parameter)
  have interpolated := Affine.line_between occurrence.key.1 occurrence.key.2
    interval.left.parameter interval.right.parameter (1 - time)
  have originalPoint := (lines.trans interpolated).trans
    (occurrence.point_eq (selected.subdivision.localParameter (entry.finePosition spatial words) (1 - time))).symm
  have sourceAndTime := congrArg₂
    (fun source : boundary.LiftedOccurrence identified => fun clock : Fraction.Rational =>
      (boundary.occurrence source.position).point clock)
    selected.source_eq (entry.outer_clock spatial words time)
  exact endpoints.trans (originalPoint.trans sourceAndTime)

end RefinedEntry

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
