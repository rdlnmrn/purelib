module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Region
public import Purelib.Integration.Partition.Interval.Tiling
import Purelib.Data.List.CountWhere
import Purelib.Data.List.Filter
import Purelib.Data.List.FilterMap
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Pairwise
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Topology.Surface.Triangulation.FaceRegion.Partition

/-! # Tiling the actual original right edges by projected common-mesh seam pairs -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

namespace TargetSeam.Interval

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {right : Prepared input equation} {proposal : MeshProposal right.flat.source}
  {mesh : SectionMesh proposal} {firstFace lastFace : Fin right.flat.faceCount}
  {firstOpen firstClose lastOpen lastClose : Fin 3 → Rational}

/-- Express a forward parameter span in the indicated orientation of the same unit clock. -/
public def orient (span : Rational × Rational) (reversed : Bool) : Cell :=
  if reversed then ⟨1 - span.2, 1 - span.1⟩ else ⟨span.1, span.2⟩

set_option genInjectivity false in
/-- The same checked projected interval in its actual original right edge's positive stored clock. -/
public structure Stored (interval : Interval mesh firstFace lastFace firstOpen firstClose lastOpen lastClose) where
  /-- The exact original right internal-edge index. -/
  edge : Fin mesh.owner.internalEdges.length
  /-- The first target occurrence has this orientation in the stored edge cell. -/
  reversed : Bool
  /-- The original checked slot supplies the index and orientation. -/
  slot_eq : mesh.manifold.incidence.slot ⟨firstFace, interval.first⟩ = .interior edge reversed
  /-- The cached normalized interval on the original right edge. -/
  span : Cell
  /-- The normalized interval is read from the same retained original seam data. -/
  span_eq : span = orient (clocks firstOpen firstClose interval.first) reversed

/-- Normalize the actual first occurrence once, retaining its original edge and orientation. -/
public def stored (interval : Interval mesh firstFace lastFace firstOpen firstClose lastOpen lastClose) :
    Stored interval :=
  match read : mesh.manifold.incidence.slot ⟨firstFace, interval.first⟩ with
  | .boundary absent => (Nat.not_lt_zero absent.val (mesh.closed ▸ absent.isLt)).elim
  | .interior edge reversed => ⟨edge, reversed, read, orient (clocks firstOpen firstClose interval.first) reversed, rfl⟩

/-- The actual positive stored-clock span is strictly forward inside the original right unit edge. -/
public theorem Stored.inside {interval : Interval mesh firstFace lastFace firstOpen firstClose lastOpen lastClose}
    (saved : Stored interval) : saved.span.Valid := by
  have fit := interval.fits
  rw [saved.span_eq]
  unfold orient
  cases saved.reversed
  · exact ⟨fit.2.1, fit.2.2.1, fit.2.2.2.1⟩
  · exact ⟨Arithmetic.sub_nonneg_direct fit.2.2.2.1,
      Arithmetic.sub_lt_sub_left_direct fit.2.2.1 1,
      (Arithmetic.sub_le_sub_left_direct fit.2.1 1).trans_eq (by ring1)⟩

/-- Read the positive original corner from the actual target edge and the retained orientation. -/
public theorem Stored.corner_eq {interval : Interval mesh firstFace lastFace firstOpen firstClose lastOpen lastClose}
    (saved : Stored interval) :
    mesh.manifold.incidence.corner (.interior saved.edge false) =
      if saved.reversed then ⟨lastFace, interval.last⟩ else ⟨firstFace, interval.first⟩ := by
  cases backwards : saved.reversed
  ·
    have original := mesh.manifold.incidence.corner_slot ⟨firstFace, interval.first⟩
    rw [saved.slot_eq, backwards] at original
    exact original
  ·
    have actual := mesh.manifold.incidence.mate_of_internal ⟨firstFace, interval.first⟩
      saved.edge saved.reversed saved.slot_eq
    rw [backwards] at actual
    exact Option.some.inj (actual.symm.trans interval.fits.1)

end TargetSeam.Interval

namespace CommonCut.TargetBank.PairBank

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}
  {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}
  {bank : TargetBank images} {ready : ∀ child, bank.Located child}
  {nextProposal : MeshProposal next.flat.source} {rightMesh : SectionMesh nextProposal}

/-- The original matched interval type at the specified source pair. -/
public abbrev MatchedInterval (pair : Fin stage.owner.internalEdges.length) :=
  let first := stage.incidence.corner (.interior pair false)
  let last := stage.incidence.corner (.interior pair true)
  TargetSeam.Interval rightMesh (bank.cornerFace first) (bank.cornerFace last)
    (bank.cornerRow ready first).val.val (bank.cornerRow ready first.next).val.val
    (bank.cornerRow ready last).val.val (bank.cornerRow ready last.next).val.val

set_option genInjectivity false in
/-- One original crossing pair and its cached span on the actual right edge. -/
public structure Piece (seams : PairBank bank ready rightMesh) where
  /-- The original source pair is retained once in its stored forward orientation. -/
  pair : Fin stage.owner.internalEdges.length
  /-- The exact checked match from the original outcome. -/
  interval : MatchedInterval (bank := bank) (ready := ready) (rightMesh := rightMesh) pair
  /-- This is the original checked across-face outcome. -/
  original : ∃ different, seams.get pair = .across different (.matched interval)
  /-- The checked match is expressed in its original right edge's stored clock. -/
  store : interval.Stored

variable {seams : PairBank bank ready rightMesh}

/-- Read a crossing piece once from the original pair bank, with no second direction counted. -/
public def pieceAt (seams : PairBank bank ready rightMesh) (resolved : ∀ pair, (seams.get pair).Resolved)
    (pair : Fin stage.owner.internalEdges.length) : Option (Piece seams) :=
  match read : seams.get pair with
  | .within _ => none
  | .across different (.matched interval) => some ⟨pair, interval, ⟨different, read⟩, interval.stored⟩
  | .across _ (.unresolved _) =>
    have impossible : False := by
      have original := resolved pair
      rw [read] at original
      exact original
    impossible.elim

/-- The projected piece reads the pair that selected it. -/
public theorem pieceAt_pair (resolved : ∀ pair, (seams.get pair).Resolved)
    {pair : Fin stage.owner.internalEdges.length} {piece : Piece seams}
    (selected : seams.pieceAt resolved pair = some piece) : piece.pair = pair := by
  unfold pieceAt at selected
  split at selected
  · nomatch selected
  · exact (congrArg Piece.pair (Option.some.inj selected)).symm
  · rename_i read
    have impossible := resolved pair
    rw [read] at impossible
    exact (show False from impossible).elim

/-- Precisely the original matched outcomes give an original crossing piece. -/
public theorem pieceAt_some_iff (resolved : ∀ pair, (seams.get pair).Resolved)
    (pair : Fin stage.owner.internalEdges.length) :
    (∃ piece, seams.pieceAt resolved pair = some piece) ↔
      ∃ (interval : MatchedInterval (bank := bank) (ready := ready) (rightMesh := rightMesh) pair),
        ∃ different, seams.get pair = .across different (.matched interval) := by
  constructor
  · rintro ⟨piece, selected⟩
    have source := seams.pieceAt_pair resolved selected
    exact source ▸ ⟨piece.interval, piece.original⟩
  · rintro ⟨interval, different, read⟩
    unfold pieceAt
    split
    · rename_i same witnessed
      rw [read] at witnessed
      nomatch witnessed
    · exact ⟨_, rfl⟩
    · rename_i witnessed
      have impossible := resolved pair
      rw [witnessed] at impossible
      exact (show False from impossible).elim

/-- Materialize every checked original crossing pair in source index order. -/
public def projectPieces (seams : PairBank bank ready rightMesh) (resolved : ∀ pair, (seams.get pair).Resolved) :
    List (Piece seams) :=
  (List.ofFn fun pair : Fin stage.owner.internalEdges.length => pair).filterMap (seams.pieceAt resolved)

/-- The projected list includes precisely the original successful crossing observations. -/
public theorem mem_projectPieces (resolved : ∀ pair, (seams.get pair).Resolved) (piece : Piece seams) :
    piece ∈ seams.projectPieces resolved ↔ seams.pieceAt resolved piece.pair = some piece := by
  unfold projectPieces
  constructor
  · intro member
    obtain ⟨pair, _, selected⟩ := FilterMap.mem_filterMap.mp member
    rw [seams.pieceAt_pair resolved selected]
    exact selected
  · intro selected
    exact FilterMap.mem_filterMap.mpr ⟨piece.pair, OfFn.Basic.mem_ofFn.mpr ⟨piece.pair, rfl⟩, selected⟩

/-- Filtering the original distinct source indices cannot repeat a projected pair. -/
private theorem projected_pairwise (resolved : ∀ pair, (seams.get pair).Resolved)
    (indices : List (Fin stage.owner.internalEdges.length)) (unique : indices.Nodup) :
    (indices.filterMap (seams.pieceAt resolved)).Pairwise (fun a b => a.pair ≠ b.pair) := by
  induction indices with
  | nil => exact .nil
  | cons first rest retained =>
    have remaining := retained (List.pairwise_cons.mp unique).2
    cases chosen : seams.pieceAt resolved first with
    | none =>
      rw [FilterMap.filterMap_cons_none chosen]
      exact remaining
    | some item =>
      rw [FilterMap.filterMap_cons_some chosen]
      refine .cons (fun later member equal => ?_) remaining
      obtain ⟨original, belongs, selected⟩ := FilterMap.mem_filterMap.mp member
      have repeated := ((seams.pieceAt_pair resolved chosen).symm.trans equal).trans
        (seams.pieceAt_pair resolved selected)
      exact (List.pairwise_cons.mp unique).1 original belongs repeated

/-- The original projected crossing list has only one occurrence per original source pair. -/
public theorem projectPieces_pairwise (resolved : ∀ pair, (seams.get pair).Resolved) :
    (seams.projectPieces resolved).Pairwise (fun a b => a.pair ≠ b.pair) :=
  projected_pairwise resolved _ (OfFn.Nodup.nodup_ofFn_of_injective fun _ _ equal => equal)

/-- The cached projection of the actual checked original pair bank. -/
public abbrev Projected (seams : PairBank bank ready rightMesh) (resolved : ∀ pair, (seams.get pair).Resolved) :=
  { entries : List (Piece seams) // entries = seams.projectPieces resolved }

/-- Retain all projected pieces once before selecting any individual right edge. -/
public def project (seams : PairBank bank ready rightMesh) (resolved : ∀ pair, (seams.get pair).Resolved) :
    seams.Projected resolved :=
  ⟨seams.projectPieces resolved, rfl⟩

open FacePartition (pairLabel crossingPairs)

/-- The resolved original pair has a projected interval exactly when its original labels differ. -/
private theorem pieceAt_crosses (resolved : ∀ pair, (seams.get pair).Resolved)
    (pair : Fin stage.owner.internalEdges.length) :
    (∃ piece, seams.pieceAt resolved pair = some piece) ↔
      pairLabel stage.incidence bank.assignment pair false ≠ pairLabel stage.incidence bank.assignment pair true := by
  constructor
  · intro selected
    obtain ⟨_, different, _⟩ := (seams.pieceAt_some_iff resolved pair).mp selected
    exact different
  · intro different
    apply (seams.pieceAt_some_iff resolved pair).mpr
    cases read : seams.get pair with
    | within same => exact (different same).elim
    | across unequal attempt =>
      cases attempt with
      | matched interval => exact ⟨interval, unequal, rfl⟩
      | unresolved _ =>
        have impossible := resolved pair
        rw [read] at impossible
        exact (show False from impossible).elim

namespace Projected

variable {resolved : ∀ pair, (seams.get pair).Resolved}

/-- Select all actual projected pieces assigned to one original right edge. -/
public def onEdge (projected : Projected seams resolved) (edge : Fin rightMesh.owner.internalEdges.length) :
    List (Piece seams) :=
  projected.val.filter (fun piece => decide (piece.store.edge = edge))

/-- An edge bucket contains exactly the successful original crossing pieces with that right-edge index. -/
public theorem mem_onEdge (projected : Projected seams resolved) (edge : Fin rightMesh.owner.internalEdges.length)
    (piece : Piece seams) :
    piece ∈ projected.onEdge edge ↔ seams.pieceAt resolved piece.pair = some piece ∧ piece.store.edge = edge := by
  unfold onEdge
  rw [projected.property]
  constructor
  · intro member
    have found := Filter.mem_filter.mp member
    exact ⟨(seams.mem_projectPieces resolved piece).mp found.1, of_decide_eq_true found.2⟩
  · rintro ⟨source, same⟩
    exact Filter.mem_filter.mpr ⟨(seams.mem_projectPieces resolved piece).mpr source, decide_eq_true same⟩

/-- Every original crossing assigned to this edge contributes only one occurrence. -/
public theorem onEdge_nodup (projected : Projected seams resolved)
    (edge : Fin rightMesh.owner.internalEdges.length) :
    ((projected.onEdge edge).map Piece.pair).Nodup := by
  apply Pairwise.pairwise_map.mpr
  unfold onEdge
  rw [projected.property]
  exact Filter.pairwise_filter _ (seams.projectPieces_pairwise resolved)

/-- The positive stored clock of every original right edge. -/
public def unitClock : Cell := ⟨0, 1⟩

/-- Read the two outer parameters of the original stored right-edge clock. -/
public theorem unitClock_eq : unitClock = ⟨0, 1⟩ := (rfl)

set_option genInjectivity false in
/-- The actual right-edge bucket and its typed finite endpoint tiling attempt. -/
public structure EdgeAttempt (projected : Projected seams resolved)
    (edge : Fin rightMesh.owner.internalEdges.length) where
  /-- The retained pieces on this original right edge. -/
  entries : List (Piece seams)
  /-- The list is exactly the original checked source pieces assigned to this edge. -/
  original : entries = projected.onEdge edge
  /-- The interval check retains coverage or the exact failed original condition. -/
  outcome : Cell.Tiling.Outcome unitClock (fun index : Fin entries.length => (entries.get index).store.span)

/-- Check the actual interval tiling on this original edge without evaluating projections again. -/
public def checkEdge (projected : Projected seams resolved) (edge : Fin rightMesh.owner.internalEdges.length) :
    EdgeAttempt projected edge :=
  let entries := projected.onEdge edge
  ⟨entries, rfl, Cell.Tiling.check unitClock (fun index => (entries.get index).store.span)⟩

/-- Check every real original right internal edge once in the same order. -/
public def checkEdges (projected : Projected seams resolved) :
    DependentVector (fun edge : Fin rightMesh.owner.internalEdges.length => EdgeAttempt projected edge) :=
  DependentVector.ofFn projected.checkEdge

/-- Erasing the projected coordinates gives exactly the ordered original crossing-pair inventory. -/
public theorem pairIndices (projected : Projected seams resolved) :
    projected.val.map Piece.pair = crossingPairs stage.incidence bank.assignment := by
  rw [projected.property]
  unfold projectPieces
  rw [FacePartition.crossingPairs_eq]
  generalize List.ofFn (fun pair : Fin stage.owner.internalEdges.length => pair) = indices
  induction indices with
  | nil => rfl
  | cons pair remaining previous =>
    let crosses := fun index => pairLabel stage.incidence bank.assignment index false ≠
      pairLabel stage.incidence bank.assignment index true
    cases selected : seams.pieceAt resolved pair with
    | none =>
      have missed : ¬ crosses pair := by
        intro different
        obtain ⟨piece, found⟩ := (pieceAt_crosses resolved pair).mpr different
        rw [selected] at found
        nomatch found
      rw [FilterMap.filterMap_cons_none selected, previous,
         Filter.filter_cons_of_neg (predicate := fun index => decide (crosses index))
           (fun read => missed (of_decide_eq_true read))]
    | some piece =>
      have different : crosses pair := (pieceAt_crosses resolved pair).mp ⟨piece, selected⟩
      rw [FilterMap.filterMap_cons_some selected, List.map_cons, previous, seams.pieceAt_pair resolved selected,
         Filter.filter_cons_of_pos (predicate := fun index => decide (crosses index)) (decide_eq_true different)]

/-- The natural fold of one per original list entry is its length. -/
private theorem fold_ones {Item : Type} (items : List Item) :
    (items.map fun _ => (1 : Nat)).foldr Nat.add 0 = items.length := by
  induction items with
  | nil => rfl
  | cons _ _ previous =>
    rw [List.map_cons, List.foldr_cons, previous, List.length_cons]
    exact Nat.add_comm _ _

/-- The actual right-edge table counts each original crossing pair once. -/
public theorem sum_pieceCounts (projected : Projected seams resolved)
    (attempts : ∀ edge : Fin rightMesh.owner.internalEdges.length, EdgeAttempt projected edge) :
    (List.ofFn fun edge => (attempts edge).entries.length).foldr Nat.add 0 =
      (crossingPairs stage.incidence bank.assignment).length := by
  let edges := List.ofFn fun edge : Fin rightMesh.owner.internalEdges.length => edge
  let belongs := fun edge (piece : Piece seams) => decide (piece.store.edge = edge)
  have counts : (List.ofFn fun edge => (attempts edge).entries.length) =
      edges.map (fun edge => CountWhere.listCountWhere projected.val (belongs edge)) := by
    unfold edges
    rw [OfFn.Basic.map_ofFn]
    apply OfFn.Basic.ofFn_congr
    intro edge
    exact congrArg List.length (attempts edge).original
  have each (piece : Piece seams) : CountWhere.listCountWhere edges (fun edge => belongs edge piece) = 1 :=
    (CountWhere.listCountWhere_congr edges (fun edge => belongs edge piece)
      (fun edge => decide (edge = piece.store.edge)) (fun edge _ => by
        change decide (piece.store.edge = edge) = decide (edge = piece.store.edge)
        by_cases same : piece.store.edge = edge
        · rw [decide_eq_true same, decide_eq_true same.symm]
        · rw [decide_eq_false same, decide_eq_false (fun reversed => same reversed.symm)])).trans
      (CountWhere.listCountWhere_eq_one_of_eq_target inferInstance edges
        (OfFn.Nodup.nodup_ofFn_of_injective fun _ _ equal => equal) piece.store.edge
        (OfFn.Basic.mem_ofFn.mpr ⟨piece.store.edge, rfl⟩))
  have ones : (projected.val.map fun piece => CountWhere.listCountWhere edges (fun edge => belongs edge piece)) =
      projected.val.map (fun _ => 1) := Map.map_congr_left (fun piece _ => each piece)
  have length := congrArg List.length projected.pairIndices
  rw [Map.length_map] at length
  rw [counts, CountWhere.listCountWhere_sum_swap edges projected.val belongs, ones, fold_ones]
  exact length

/-- The accepted tiling read back from the actual retained inspection on this original right edge. -/
public abbrev EdgeAttempt.Certified {projected : Projected seams resolved}
    {edge : Fin rightMesh.owner.internalEdges.length} (attempt : EdgeAttempt projected edge) :=
  { tiling : Cell.Tiling unitClock (fun index : Fin attempt.entries.length => (attempt.entries.get index).store.span) //
      attempt.outcome = .certified tiling }

/-- The original crossing-pair count is the sum of right edges and their actual interior seam junctions.

Every certified right edge loses its first and last coordinates from the
endpoint word. The retained intervals are exactly the original paired
source seams, counted once over their original right-edge indices.
-/
public theorem sum_interiorClockCounts_add_edges (projected : Projected seams resolved)
    (attempts : ∀ edge : Fin rightMesh.owner.internalEdges.length, EdgeAttempt projected edge)
    (verified : ∀ edge, (attempts edge).Certified) :
    (List.ofFn fun edge => (verified edge).val.interiorEndpoints.length).foldr Nat.add 0 +
      rightMesh.owner.internalEdges.length = (crossingPairs stage.incidence bank.assignment).length := by
  let edges := List.ofFn fun edge : Fin rightMesh.owner.internalEdges.length => edge
  let cuts := fun edge => (verified edge).val.interiorEndpoints.length
  have each (edge : Fin rightMesh.owner.internalEdges.length) : cuts edge + 1 = (attempts edge).entries.length := by
    have length := (verified edge).val.interiorEndpoints_length
    have positive := (verified edge).val.count_positive
    change cuts edge = (attempts edge).entries.length - 1 at length
    change 0 < (attempts edge).entries.length at positive
    omega0
  have left : (edges.map cuts).foldr Nat.add 0 =
      (List.ofFn fun edge => (verified edge).val.interiorEndpoints.length).foldr Nat.add 0 := by
    unfold edges
    rw [OfFn.Basic.map_ofFn]
    rfl
  have right : (edges.map (fun _ => 1)).foldr Nat.add 0 = rightMesh.owner.internalEdges.length :=
    (fold_ones edges).trans OfFn.Basic.length_ofFn
  have add := Fold.foldr_add_map_pointwise_add edges cuts (fun _ => 1)
  rw [left, right] at add
  refine add.symm.trans ?_
  have merged : (edges.map (fun edge => cuts edge + 1)) = List.ofFn (fun edge => (attempts edge).entries.length) := by
    unfold edges
    rw [OfFn.Basic.map_ofFn]
    exact OfFn.Basic.ofFn_congr each
  rw [merged]
  exact projected.sum_pieceCounts attempts

end Projected

end CommonCut.TargetBank.PairBank

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
