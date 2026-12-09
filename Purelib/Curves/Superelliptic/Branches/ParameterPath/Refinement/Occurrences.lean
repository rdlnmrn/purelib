module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement
public import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences
public import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.Geometry.Rational.Affine
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
import Purelib.Data.Nat.Subtraction
import Purelib.Data.List.OfFn.Basic

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! Actual saved spatial intervals locate fine source words and their original
triangle hosts. The original packet, fine refinement and both word caches
remain values; no dyadic interval or parameter-node bank is regenerated. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)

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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}

namespace ParameterPath

variable {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace SpatialRefinement

/-- One original packet source with its actual fine lifted word and cached original triangle hosts.

The source remains a value with its original bounded packet identity. The
lifted word belongs to the same actual fine exterior and supplied interval
list. Its host count is the already saved common interval count.
-/
@[expose] public def SourceWord (common : Nat)
    (fine : CellMeshes.Refinement cells (cells.depth + common))
    (fineExteriors : CellMeshes.Refinement.Exteriors fine)
    (intervals : List Subdivision.ParameterEdge) (count : Nat) (index : Fin cycle.edges.length) : Type 1 :=
  (source : {actual : boundary.LiftedOccurrence identified // actual = cycle.source index}) ×
  (word : CellMeshes.Refinement.Exteriors.Occurrence.Subdivision fineExteriors
    (boundary.occurrence source.val.position) common source.val.sheet intervals) ×
  {hosts : LiftedWord.HostPreparation (fine.mesh (boundary.occurrence source.val.position).face) word.2.val //
    hosts.count = count}

/-- The actual saved interval list and its original per-source fine words and triangle hosts.

The interval projection is materialized once from the same spatial child
objects. Every original packet row consumes that identical list. The count
is saved before the source and host callbacks.
-/
@[expose] public def FineWords (path : ParameterPath overlaps requested) (common : Nat)
    (retained : SpatialRefinement path (common - path.sampling.depth))
    (fine : CellMeshes.Refinement cells (cells.depth + common))
    (fineExteriors : CellMeshes.Refinement.Exteriors fine) : Type 2 :=
  (intervals : {actual : List Subdivision.ParameterEdge //
    actual = retained.chords.map ParameterChord.interval ∧
      actual = Subdivision.dyadicEdges common path.first.endpoint path.last.endpoint}) ×
  (count : {value : Nat // value = intervals.val.length}) ×
    DependentVector (fun index : Fin cycle.edges.length =>
      SourceWord common fine fineExteriors intervals.val count.val index)

/-- Locate every original source's actual finer edge word and retain one triangle host per saved edge.

The only interval data is projected from the supplied spatial child cache.
The same retained fine refinement and exterior receive one original signed
word lookup/lift per packet source. Each host callback invokes the original
triangle-edge finder on that same fine mesh and saved lifted edge.
-/
public def prepareFineWords (path : ParameterPath overlaps requested) (common : Nat)
    (within : path.sampling.depth ≤ common)
    (retained : SpatialRefinement path (common - path.sampling.depth))
    (fine : CellMeshes.Refinement cells (cells.depth + common))
    (fineExteriors : CellMeshes.Refinement.Exteriors fine)
    (refines : CellMeshes.Refinement.RefinesSides refined fine) :
    FineWords path common retained fine fineExteriors := by
  let intervals := retained.chords.map ParameterChord.interval
  have intervalsRead : intervals = Subdivision.dyadicEdges common path.first.endpoint path.last.endpoint :=
    retained.intervals.trans
      (congrArg (fun depth : Nat => Subdivision.dyadicEdges depth path.first.endpoint path.last.endpoint)
        (Purelib.Data.Nat.Subtraction.add_sub_of_le within))
  let count := intervals.length
  let make := fun index : Fin cycle.edges.length =>
    let source := cycle.source index
    let word := source.prepareSubdivision fineExteriors refines common
      (Purelib.Data.Nat.Subtraction.add_sub_cancel_left cells.depth common).symm
      path.first.endpoint path.last.endpoint path.first_time path.last_time intervals intervalsRead
    let mesh := fine.mesh (boundary.occurrence source.position).face
    have lengthRead : word.edges.length = intervals.length :=
      (LiftedWord.length word.2.val).trans
        ((congrArg List.length word.parameter_word).trans
          (List.Map.length_map (fun interval : Subdivision.ParameterEdge =>
            (Affine.line (boundary.occurrence source.position).key.1
                ((boundary.occurrence source.position).key.2 - (boundary.occurrence source.position).key.1)
                interval.left.parameter,
              Affine.line (boundary.occurrence source.position).key.1
                ((boundary.occurrence source.position).key.2 - (boundary.occurrence source.position).key.1)
                interval.right.parameter)) intervals))
    let hosts := LiftedWord.prepareHosts mesh word.2.val mesh.vertices.count rfl count lengthRead.symm
    have hostCount : hosts.count = count := hosts.count_eq.trans lengthRead
    (⟨⟨source, rfl⟩, word, ⟨hosts, hostCount⟩⟩ : SourceWord common fine fineExteriors intervals count index)
  let rows := DependentVector.ofFn make
  exact ⟨⟨intervals, rfl, intervalsRead⟩, ⟨count, rfl⟩, rows⟩

namespace FineWords

variable {path : ParameterPath overlaps requested} {common : Nat}
  {retained : SpatialRefinement path (common - path.sampling.depth)}
  {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}

/-- Read the identical saved full-path interval list. -/
@[expose] public def intervals (prepared : FineWords path common retained fine fineExteriors) :
    List Subdivision.ParameterEdge := prepared.1.val

/-- The supplied spatial child cache is the exact original source of these saved interval records. -/
public theorem intervals_eq (prepared : FineWords path common retained fine fineExteriors) :
    prepared.intervals = retained.chords.map ParameterChord.interval := prepared.1.property.1

/-- The same actual interval list has the chosen common relative depth. -/
public theorem intervals_dyadic (prepared : FineWords path common retained fine fineExteriors) :
    prepared.intervals = Subdivision.dyadicEdges common path.first.endpoint path.last.endpoint :=
  prepared.1.property.2

/-- Read the saved numerical extent shared by every same-source host word. -/
@[expose] public def count (prepared : FineWords path common retained fine fineExteriors) : Nat := prepared.2.1.val

/-- The saved extent counts the same retained full-path interval list. -/
public theorem count_eq (prepared : FineWords path common retained fine fineExteriors) :
    prepared.count = prepared.intervals.length := prepared.2.1.property

/-- Read the same original-source fine word and its saved triangle-host bank. -/
@[expose] public def get (prepared : FineWords path common retained fine fineExteriors)
    (index : Fin cycle.edges.length) : SourceWord common fine fineExteriors prepared.intervals prepared.count index :=
  prepared.2.2.get index

end FineWords

namespace SourceWord

variable {common : Nat}
  {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {intervals : List Subdivision.ParameterEdge} {count : Nat} {index : Fin cycle.edges.length}

/-- Read the same cached original packet-source value. -/
@[expose] public def source (prepared : SourceWord common fine fineExteriors intervals count index) :
    boundary.LiftedOccurrence identified := prepared.1.val

/-- The actual saved source is the exact original source at the same packet position. -/
public theorem source_eq (prepared : SourceWord common fine fineExteriors intervals count index) :
    prepared.source = cycle.source index := prepared.1.property

/-- Read the same saved fine coordinate word and its actual indexed lift. -/
@[expose] public def subdivision (prepared : SourceWord common fine fineExteriors intervals count index) :
    CellMeshes.Refinement.Exteriors.Occurrence.Subdivision fineExteriors
      (boundary.occurrence prepared.source.position) common prepared.source.sheet intervals := prepared.2.1

/-- Read the same cached triangle hosts, without repeating the source lift or original host finder. -/
@[expose] public def hosts (prepared : SourceWord common fine fineExteriors intervals count index) :
    LiftedWord.HostPreparation (fine.mesh (boundary.occurrence prepared.source.position).face)
      prepared.subdivision.2.val := prepared.2.2.val

/-- Every retained source uses the identical precomputed host extent. -/
public theorem hosts_count (prepared : SourceWord common fine fineExteriors intervals count index) :
    prepared.hosts.count = count := prepared.2.2.property

end SourceWord

namespace FineWords

variable {path : ParameterPath overlaps requested} {common : Nat}
  {retained : SpatialRefinement path (common - path.sampling.depth)}
  {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}

/-- The actual saved per-source word bank keeps the complete original packet-source order. -/
public theorem source_word (prepared : FineWords path common retained fine fineExteriors) :
    List.ofFn (fun index : Fin cycle.edges.length => (prepared.get index).source) = cycle.sources := by
  refine (List.OfFn.Basic.ofFn_congr (fun index => (prepared.get index).source_eq)).trans ?_
  have selected : List.ofFn cycle.source =
      List.ofFn (fun index : Fin cycle.sources.length => cycle.sources[index.val]'index.isLt) := by
    apply List.OfFn.Basic.ofFn_congr_size cycle.sources_length.symm
    intro first second same
    exact getElem_congr (Eq.refl cycle.sources) same
      (cycle.sources_length.symm ▸ first.isLt)
  exact selected.trans (List.OfFn.Basic.ofFn_getElem cycle.sources)

/-- The two actual saved word banks have the exact same complete original source and parameter labels.

Each saved source is expanded by the same retained spatial interval list.
Only its exact source and interval readbacks identify the chosen common-depth word.
-/
public theorem label_word (prepared : FineWords path common retained fine fineExteriors) :
    (List.ofFn (fun index : Fin cycle.edges.length => (prepared.get index).source)).flatMap
        (fun source => prepared.intervals.map (fun interval => (source, interval))) =
      cycle.sources.flatMap (fun source =>
        (Subdivision.dyadicEdges common path.first.endpoint path.last.endpoint).map
          (fun interval => (source, interval))) :=
  (congrArg (fun sources : List (boundary.LiftedOccurrence identified) =>
    sources.flatMap (fun source => prepared.intervals.map (fun interval => (source, interval))))
      prepared.source_word).trans
    (congrArg (fun intervals : List Subdivision.ParameterEdge =>
      cycle.sources.flatMap (fun source => intervals.map (fun interval => (source, interval))))
        prepared.intervals_dyadic)

end FineWords

end SpatialRefinement

end ParameterPath

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
