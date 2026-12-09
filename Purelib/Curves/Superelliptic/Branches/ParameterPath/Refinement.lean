module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Topology.Chain.PathBoundary
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten

/-! Spatial refinement materializes new packet-node caches while retaining
all old endpoint observations and the same original path owner. It does
not replace the saved polygon geometry or build another collar. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}

namespace ParameterPath

variable {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

/-- The actual original chord's spatial children retain both complete endpoint caches and their exact interval word. -/
@[expose] public def SubdivisionBlock (overlaps : BranchOverlaps cycle start square) (stage extra : Nat)
    (original : ParameterChord overlaps stage) : Type 2 :=
  {children : List (ParameterChord overlaps stage) //
    PathEndpoints Prod.fst Prod.snd children original.1 original.2 ∧
      children.map ParameterChord.interval =
        Subdivision.dyadicEdges extra original.1.endpoint original.2.endpoint}

/-- Read the concatenated retained block paths along their same exact original complete endpoints. -/
private theorem blocks_connected {stage extra : Nat}
    (blocks : List ((original : ParameterChord overlaps stage) × SubdivisionBlock overlaps stage extra original))
    {first last : ParameterPoint overlaps stage}
    (original : PathEndpoints Prod.fst Prod.snd (blocks.map fun block => block.1) first last) :
    PathEndpoints Prod.fst Prod.snd (blocks.flatMap fun block => block.2.val) first last := by
  induction blocks generalizing first with
  | nil =>
      have equal := original.nil_eq
      exact (PathEndpoints.nil last).castStart equal.symm
  | cons block remaining previous =>
      exact ((block.2.property.1).append (previous original.cons_tail)).castStart original.cons_start.symm

/-- Mapping the actual retained children reads each original dyadic interval block in order. -/
private theorem blocks_intervals {stage extra : Nat} :
    (blocks : List ((original : ParameterChord overlaps stage) × SubdivisionBlock overlaps stage extra original)) →
    (blocks.flatMap fun block => block.2.val).map ParameterChord.interval =
      (blocks.map fun block => block.1).flatMap (fun chord =>
        Subdivision.dyadicEdges extra chord.1.endpoint chord.2.endpoint)
  | [] => rfl
  | block :: remaining => by
      change (block.2.val ++ remaining.flatMap (fun block :
          (original : ParameterChord overlaps stage) ×
            SubdivisionBlock overlaps stage extra original => block.2.val)).map ParameterChord.interval =
        Subdivision.dyadicEdges extra block.1.1.endpoint block.1.2.endpoint ++
          (remaining.map fun block => block.1).flatMap (fun chord =>
            Subdivision.dyadicEdges extra chord.1.endpoint chord.2.endpoint)
      exact (List.Map.map_append ParameterChord.interval _ _).trans
        (congrArg₂ List.append block.2.property.2 (blocks_intervals remaining))

/-- Saved spatial blocks refine the same old complete chord word and retain its flattened children once.

Only genuinely new midpoint banks are produced. Each old endpoint remains
an actual argument of the original subdivision producer, and all children
are flattened from the same retained blocks before any packet-row client.
-/
@[expose] public def SpatialRefinement (path : ParameterPath overlaps requested) (extra : Nat) : Type 2 :=
  (blocks : {entries : List ((original : ParameterChord overlaps path.sampling.stage) ×
    SubdivisionBlock overlaps path.sampling.stage extra original) //
      entries.map (fun block => block.1) = path.chords}) ×
  {children : List (ParameterChord overlaps path.sampling.stage) //
    children = blocks.val.flatMap (fun block => block.2.val) ∧
    PathEndpoints Prod.fst Prod.snd children path.first path.last ∧
    children.map ParameterChord.interval =
      Subdivision.dyadicEdges (path.sampling.depth + extra) path.first.endpoint path.last.endpoint}

/-- Refine each actual saved old chord through the original shared-midpoint producer exactly once.

The same old path, stage, source banks and endpoint observations remain
unchanged. This operation supplies program caches at new parameter nodes;
it constructs no new polygon, collar, strip or inner filling.
-/
public def refineSpatial (path : ParameterPath overlaps requested) (extra : Nat) : SpatialRefinement path extra := by
  let make := fun chord : ParameterChord overlaps path.sampling.stage =>
    (⟨chord, subdivide overlaps path.sampling.stage extra chord.1 chord.2⟩ :
      (original : ParameterChord overlaps path.sampling.stage) ×
        SubdivisionBlock overlaps path.sampling.stage extra original)
  let blocks := path.chords.map make
  have originals : blocks.map (fun block => block.1) = path.chords := by
    have read : ∀ chords : List (ParameterChord overlaps path.sampling.stage),
        (chords.map make).map (fun block => block.1) = chords := by
      intro chords
      induction chords with
      | nil => rfl
      | cons chord tail previous => exact congrArg (List.cons chord) previous
    exact read path.chords
  let children := blocks.flatMap (fun block => block.2.val)
  have connected := blocks_connected blocks
    (Eq.mpr (congrArg (fun chords => PathEndpoints Prod.fst Prod.snd chords path.first path.last) originals)
      path.endpoints)
  have intervals : children.map ParameterChord.interval =
      Subdivision.dyadicEdges (path.sampling.depth + extra) path.first.endpoint path.last.endpoint := by
    calc
      _ = (blocks.map fun block => block.1).flatMap (fun chord =>
          Subdivision.dyadicEdges extra chord.1.endpoint chord.2.endpoint) := blocks_intervals blocks
      _ = path.chords.flatMap (fun chord =>
          Subdivision.dyadicEdges extra chord.1.endpoint chord.2.endpoint) :=
        congrArg (fun chords => chords.flatMap (fun chord =>
          Subdivision.dyadicEdges extra chord.1.endpoint chord.2.endpoint)) originals
      _ = (path.chords.map ParameterChord.interval).flatMap (fun interval =>
          Subdivision.dyadicEdges extra interval.left interval.right) :=
        (List.Flatten.flatMap_map (fun interval : Subdivision.ParameterEdge =>
          Subdivision.dyadicEdges extra interval.left interval.right) ParameterChord.interval path.chords).symm
      _ = (Subdivision.dyadicEdges path.sampling.depth path.first.endpoint path.last.endpoint).flatMap
          (fun interval => Subdivision.dyadicEdges extra interval.left interval.right) :=
        congrArg (fun intervals : List Subdivision.ParameterEdge => intervals.flatMap
          (fun interval => Subdivision.dyadicEdges extra interval.left interval.right)) path.intervals
      _ = _ := (Subdivision.dyadicEdges_add path.sampling.depth extra path.first.endpoint path.last.endpoint).symm
  exact ⟨⟨blocks, originals⟩, children, rfl, connected, intervals⟩

namespace SpatialRefinement

variable {path : ParameterPath overlaps requested} {extra : Nat}

/-- Read the same complete retained old-chord block table. -/
@[expose] public def blocks (retained : SpatialRefinement path extra) :
    List ((original : ParameterChord overlaps path.sampling.stage) ×
      SubdivisionBlock overlaps path.sampling.stage extra original) := retained.1.val

/-- The retained blocks keep every old complete chord in its original occurrence order. -/
public theorem originals (retained : SpatialRefinement path extra) :
    retained.blocks.map (fun block => block.1) = path.chords := retained.1.property

/-- The block table has precisely the old path's number of actual chord occurrences. -/
public theorem blocks_length (retained : SpatialRefinement path extra) :
    retained.blocks.length = path.chords.length :=
  (List.Map.length_map (fun block => block.1) retained.blocks).symm.trans
    (congrArg List.length retained.originals)

/-- Read the same flattened actual spatial children, without repeating midpoint preparation. -/
@[expose] public def chords (retained : SpatialRefinement path extra) :
    List (ParameterChord overlaps path.sampling.stage) := retained.2.val

/-- The returned child word is flattened from the same stored old-chord block table. -/
public theorem chords_eq (retained : SpatialRefinement path extra) :
    retained.chords = retained.blocks.flatMap (fun block => block.2.val) := retained.2.property.1

/-- The saved finer program observations keep the original path's two complete endpoint objects. -/
public theorem endpoints (retained : SpatialRefinement path extra) :
    PathEndpoints Prod.fst Prod.snd retained.chords path.first path.last := retained.2.property.2.1

/-- The saved finer program observations have the exact summed-depth parameter interval word. -/
public theorem intervals (retained : SpatialRefinement path extra) :
    retained.chords.map ParameterChord.interval =
      Subdivision.dyadicEdges (path.sampling.depth + extra) path.first.endpoint path.last.endpoint :=
  retained.2.property.2.2

/-- Read one actual saved spatial block at its original bounded chord occurrence.

The list value is read from the retained table. Only its two endpoint and
interval certificates are transported to the old chord's lookup identity.
-/
public def get (retained : SpatialRefinement path extra) (position : Fin path.chords.length) :
    SubdivisionBlock overlaps path.sampling.stage extra (path.chords[position.val]'position.isLt) := by
  have bound : position.val < retained.blocks.length := position.isLt.trans_eq retained.blocks_length.symm
  let actual := retained.blocks[position.val]'bound
  have original : actual.1 = path.chords[position.val]'position.isLt :=
    (List.Map.getElem_map (fun block => block.1) retained.blocks position.val bound
      (position.isLt.trans_eq (congrArg List.length retained.originals).symm)).symm.trans
        (getElem_congr retained.originals rfl _)
  exact ⟨actual.2.val,
    Eq.mp (congrArg (fun chord : ParameterChord overlaps path.sampling.stage =>
      PathEndpoints Prod.fst Prod.snd actual.2.val chord.1 chord.2) original) actual.2.property.1,
    actual.2.property.2.trans (congrArg (fun chord : ParameterChord overlaps path.sampling.stage =>
      Subdivision.dyadicEdges extra chord.1.endpoint chord.2.endpoint) original)⟩

/-- The original bounded block reader returns the identical stored child list.

The explicit bound may be any proof at the same natural position. Only
its endpoint certificates were transported by get; the child cache itself
remains the original saved block payload.
-/
public theorem get_val (retained : SpatialRefinement path extra) (position : Fin path.chords.length)
    (bound : position.val < retained.blocks.length) :
    (retained.get position).val = (retained.blocks[position.val]'bound).2.val := by
  unfold get
  rfl

end SpatialRefinement

end ParameterPath

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
