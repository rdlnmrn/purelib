module

public import Purelib.Geometry.Surfaces.Atlas.Refinement.CutTree
public import Purelib.Geometry.Rational.Box.Subdivision.Triangulation
public import Purelib.Topology.Surface.Sewing.Interval
public import Purelib.Topology.Polygon.Stokes.BoundaryFan
public import Purelib.Integration.Partition.Unit.Common.Reverse
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Topology.Polygon.Stokes.Relabeling

/-! # Conforming incidence of the actual finite rectangular cut tree -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Cyclic.Predecessor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Affine (line_zero line_one)
open Purelib.Geometry.Rational.Box.Gaussian.Corners (sideStart sideFinish lowerLeft lowerRight upperRight upperLeft)
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Partition.Unit (Normalized)
open Purelib.Integration.Partition.Unit.Common (CommonRefinement)
open Purelib.Integration.Partition.Unit.Reverse (partition)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Polygon.Stokes.Triangulation (IntervalSewing intervalEdges)
open Purelib.Topology.Surface.Triangulation

set_option genInjectivity false in
/-- The four original directed side words of an actual indexed box incidence.

The coordinates are the original native coordinates, and every boundary
occurrence is classified in the four displayed words. Each word joins
its same original endpoints in the retained direction.
-/
public structure FourBanks (box : Box) {vertices faces : Nat} (owner : Triangulation vertices faces) where
  /-- The actual native coordinate at every bounded indexed vertex. -/
  coordinate : Fin vertices → Canonical
  /-- The four original directed side occurrence lists. -/
  side : Fin 4 → List (OrientedEdge vertices)
  /-- The exact boundary incidence has precisely the four original side words. -/
  perimeter : List.Perm owner.boundary ((List.ofFn side).flatten)
  /-- Each directed original side has its own actual endpoint path. -/
  path : ∀ sideIndex, PathEndpoints (fun edge => coordinate edge.start) (fun edge => coordinate edge.finish)
    (side sideIndex) (sideStart box sideIndex) (sideFinish box sideIndex)
  /-- The exact original directed clock of each retained native side. -/
  clock : Fin 4 → Normalized
  /-- Each actual side occurrence reads the endpoints of its own directed clock interval. -/
  timed : ∀ sideIndex,
    (side sideIndex).map (fun edge => (coordinate edge.start, coordinate edge.finish)) =
      (clock sideIndex).intervals.map (fun part =>
        (box.sidePoint sideIndex part.start, box.sidePoint sideIndex part.finish))

namespace FourBanks

/-- An exact interval chain and its same mapped edge readings yield the original joined geometric path. -/
private theorem interval_path {vertices : Nat} (coordinates : Fin vertices → Canonical)
    (point : Rational → Canonical) {first last : Rational} {intervals : List Interval}
    (chain : Interval.Chain first last intervals) (edges : List (OrientedEdge vertices))
    (same : edges.map (fun edge => (coordinates edge.start, coordinates edge.finish)) =
      intervals.map (fun part => (point part.start, point part.finish))) :
    PathEndpoints (fun edge => coordinates edge.start) (fun edge => coordinates edge.finish)
      edges (point first) (point last) := by
  induction chain generalizing edges with
  | nil phase =>
    cases edges with
    | nil => exact .nil _
    | cons edge tail => cases same
  | @cons first middle last parts rest continued =>
    cases edges with
    | nil => cases same
    | cons edge tail =>
      have compared := List.cons.inj same
      have next := continued tail compared.2
      have aligned := next.castStart (congrArg Prod.snd compared.1).symm
      exact (PathEndpoints.cons aligned).castStart (congrArg Prod.fst compared.1)

/-- Define the actual joined original geometry directly from its certified ordered clock observations. -/
public theorem path_of_timed {box : Box} {vertices : Nat} (side : Fin 4)
    (coordinates : Fin vertices → Canonical) (edges : List (OrientedEdge vertices)) (clock : Normalized)
    (timed : edges.map (fun edge => (coordinates edge.start, coordinates edge.finish)) =
      clock.intervals.map (fun part => (box.sidePoint side part.start, box.sidePoint side part.finish))) :
    PathEndpoints (fun edge => coordinates edge.start) (fun edge => coordinates edge.finish) edges
      (sideStart box side) (sideFinish box side) :=
  ((interval_path coordinates (box.sidePoint side) clock.chain edges timed).castStart
    (line_zero _ _)).castFinish (line_one _ _)

/-- The original nominal rectangle vertices retain their four actual native corners. -/
@[expose] public def diskCoordinate (box : Box) : Fin 4 → Canonical :=
  Fin.cases (lowerLeft box) (Fin.cases (upperRight box)
    (Fin.cases (upperLeft box) (Fin.cases (lowerRight box) Fin.elim0)))

/-- The original rectangle labels read its one boundary occurrence per directed side. -/
@[expose] public def diskSide : Fin 4 → List (OrientedEdge 4) :=
  Fin.cases [⟨0, 3⟩] (Fin.cases [⟨3, 1⟩] (Fin.cases [⟨1, 2⟩] (Fin.cases [⟨2, 0⟩] Fin.elim0)))

/-- Materialize the four exact original rectangle paths of the original disk. -/
public def disk (box : Box) : FourBanks box Quadrilateral.disk where
  coordinate := diskCoordinate box
  side := diskSide
  perimeter := by
    let before : List (OrientedEdge 4) := [⟨1, 2⟩, ⟨2, 0⟩]
    let after : List (OrientedEdge 4) := [⟨0, 3⟩, ⟨3, 1⟩]
    change List.Perm (before ++ after) (after ++ before)
    exact Permutation.append_swap before after []
  path := by
    intro side
    rcases (by decide +kernel : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3) side with
      rfl | rfl | rfl | rfl <;> exact .cons (.nil _)
  clock := fun _ => Normalized.ofRequest []
  timed := by
    intro side
    have starts : box.sidePoint side 0 = sideStart box side := line_zero _ _
    have finishes : box.sidePoint side 1 = sideFinish box side := line_one _ _
    change (diskSide side).map (fun edge => (diskCoordinate box edge.start, diskCoordinate box edge.finish)) =
      [(box.sidePoint side 0, box.sidePoint side 1)]
    rw [starts, finishes]
    rcases (by decide +kernel : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3) side with
      rfl | rfl | rfl | rfl <;> rfl

/-- The rectangle's actual label reads its same original native corner. -/
public theorem disk_coordinate (box : Box) (index : Fin 4) :
    (disk box).coordinate index = diskCoordinate box index := by
  unfold disk
  rfl

/-- The rectangle's original side reads its one directed original edge. -/
public theorem disk_side (box : Box) (side : Fin 4) : (disk box).side side = diskSide side := by
  unfold disk
  rfl

/-- The rectangle's original uncut side uses its one exact unit interval. -/
public theorem disk_clock (box : Box) (side : Fin 4) : (disk box).clock side = Normalized.ofRequest [] := by
  unfold disk
  rfl

/-- Relabel a box's retained side words and native points by the same actual bounded index bijection. -/
public def relabel {box : Box} {vertices faces : Nat} {owner : Triangulation vertices faces}
    (bank : FourBanks box owner) (bij : Bijection vertices vertices) :
    FourBanks box (owner.mapVertices bij.forward) where
  coordinate := fun index => bank.coordinate (bij.backward index)
  side := fun side => (bank.side side).map (OrientedEdge.map bij.forward)
  perimeter := by
    have ordered := Permutation.map (OrientedEdge.map bij.forward) bank.perimeter
    rw [Flatten.map_flatten, OfFn.Basic.map_ofFn] at ordered
    exact ordered
  path := fun side => (bank.path side).map (OrientedEdge.map bij.forward)
    (fun edge => congrArg bank.coordinate (bij.backward_forward edge.start))
    (fun edge => congrArg bank.coordinate (bij.backward_forward edge.finish))
  clock := bank.clock
  timed := fun side => by
    rw [Map.map_map]
    refine (Map.map_congr_left ?_).trans (bank.timed side)
    intro edge _
    exact congrArg₂ Prod.mk (congrArg bank.coordinate (bij.backward_forward edge.start))
      (congrArg bank.coordinate (bij.backward_forward edge.finish))

/-- The same original vertex reads its native coordinate at its actual renamed bounded position. -/
public theorem relabel_coordinate {box : Box} {vertices faces : Nat} {owner : Triangulation vertices faces}
    (bank : FourBanks box owner) (bij : Bijection vertices vertices) (index : Fin vertices) :
    (bank.relabel bij).coordinate (bij.forward index) = bank.coordinate index :=
  congrArg bank.coordinate (bij.backward_forward index)

/-- The exact renamed side follows the same original edge occurrences through the given bounded relabeling. -/
public theorem relabel_side {box : Box} {vertices faces : Nat} {owner : Triangulation vertices faces}
    (bank : FourBanks box owner) (bij : Bijection vertices vertices) (side : Fin 4) :
    (bank.relabel bij).side side = (bank.side side).map (OrientedEdge.map bij.forward) := by
  unfold relabel
  rfl

/-- The relabeled index has the exact original native coordinate selected by the inverse finite map. -/
public theorem relabel_coordinate_at {box : Box} {vertices faces : Nat} {owner : Triangulation vertices faces}
    (bank : FourBanks box owner) (bij : Bijection vertices vertices) (index : Fin vertices) :
    (bank.relabel bij).coordinate index = bank.coordinate (bij.backward index) := by
  unfold relabel
  rfl

/-- Relabeling retains the same original directed side clock. -/
public theorem relabel_clock {box : Box} {vertices faces : Nat} {owner : Triangulation vertices faces}
    (bank : FourBanks box owner) (bij : Bijection vertices vertices) (side : Fin 4) :
    (bank.relabel bij).clock side = bank.clock side := by
  unfold relabel
  rfl

end FourBanks

namespace MatchedCut

set_option genInjectivity false in
/-- Retained original child clocks, common refinement and side placement along a shared cut seam. -/
public structure Clocks {box : Box} (cut : CoordinateCut box)
    {segments firstVertices lastVertices firstFaces lastFaces : Nat}
    {first : Triangulation (segments + 1 + firstVertices) firstFaces}
    {last : Triangulation (segments + 1 + lastVertices) lastFaces}
    (left : FourBanks (cut.child 0) first) (right : FourBanks (cut.child 1) last) where
  /-- The original normalized directed clock of the first child. -/
  firstClock : Normalized
  /-- The original normalized opposite directed clock of the second child. -/
  lastClock : Normalized
  /-- The actual common work on the two original clocks. -/
  common : CommonRefinement firstClock (partition lastClock)
  /-- Its exact retained interval inventory determines the shared vertex and edge positions. -/
  commonCount : common.partition.intervals.length = segments
  /-- The actual first child boundary uses the common directed clock. -/
  firstPlacement : left.clock (cut.bank 0) = common.partition
  /-- The actual second child boundary uses the reversed common directed clock. -/
  lastPlacement : right.clock (cut.bank 1) = partition common.partition

set_option genInjectivity false in
/-- Seam edge orientation and shared-vertex coordinate agreement between the two cut children. -/
public structure Seam {box : Box} (cut : CoordinateCut box)
    {segments firstVertices lastVertices firstFaces lastFaces : Nat}
    {first : Triangulation (segments + 1 + firstVertices) firstFaces}
    {last : Triangulation (segments + 1 + lastVertices) lastFaces}
    (left : FourBanks (cut.child 0) first) (right : FourBanks (cut.child 1) last) : Prop where
  /-- The actual first child seam is the forward orientation of the common interval. -/
  firstSeam : left.side (cut.bank 0) = (intervalEdges segments).map (OrientedEdge.map (Fin.castAdd firstVertices))
  /-- The actual second child seam reverses the common interval's direction and order. -/
  lastSeam : right.side (cut.bank 1) =
    ((intervalEdges segments).map (OrientedEdge.map (Fin.castAdd lastVertices))).reverse.map OrientedEdge.reverse
  /-- The same shared bounded vertex reads the same native coordinate in both child caches. -/
  shared : ∀ (index : Fin (segments + 1)),
    left.coordinate (Fin.castAdd firstVertices index) = right.coordinate (Fin.castAdd lastVertices index)

set_option genInjectivity false in
/-- Exterior word and vertex-coordinate readback laws for the sewn parent four-side incidence. -/
public structure ResultLaws {box : Box} (cut : CoordinateCut box)
    {segments firstVertices lastVertices firstFaces lastFaces : Nat}
    {first : Triangulation (segments + 1 + firstVertices) firstFaces}
    {last : Triangulation (segments + 1 + lastVertices) lastFaces}
    (left : FourBanks (cut.child 0) first) (right : FourBanks (cut.child 1) last)
    (sewing : IntervalSewing first last) (result : FourBanks box sewing.triangulation) : Prop where
  /-- Every parent word concatenates exactly the surviving original child words in directed order. -/
  exterior : ∀ side,
    result.side side = (cut.exterior side).flatMap fun piece =>
      Fin.cases ((left.side piece.2).map (OrientedEdge.map IntervalSewing.firstVertex))
        (fun _ => (right.side piece.2).map (OrientedEdge.map IntervalSewing.lastVertex)) piece.1
  /-- The resulting cached coordinates retain every first-child vertex. -/
  firstCoordinates : ∀ index, result.coordinate (IntervalSewing.firstVertex index) = left.coordinate index
  /-- The resulting cached coordinates retain every second-child vertex. -/
  lastCoordinates : ∀ index, result.coordinate (IntervalSewing.lastVertex index) = right.coordinate index

end MatchedCut

set_option genInjectivity false in
/-- A cut keeps the two actual child incidences and their common directed seam.

The shared interval belongs to the original checked common clock. Its two
opposite child occurrences use the same bounded vertex indices under the
respective embeddings. The surviving four words are the actual mapped
exterior pieces selected by the same coordinate cut.
-/
public structure MatchedCut {box : Box} (cut : CoordinateCut box)
    {segments firstVertices lastVertices firstFaces lastFaces : Nat}
    {first : Triangulation (segments + 1 + firstVertices) firstFaces}
    {last : Triangulation (segments + 1 + lastVertices) lastFaces}
    (left : FourBanks (cut.child 0) first) (right : FourBanks (cut.child 1) last) where
  /-- Retained child clocks, common refinement and boundary placements along the cut seam. -/
  clocks : MatchedCut.Clocks cut left right
  /-- The exact original boundary occurrence relations for the two children. -/
  sewing : IntervalSewing first last
  /-- Opposite seam edge orientations and shared-vertex coordinate agreement. -/
  seam : MatchedCut.Seam cut left right
  /-- The resulting actual incidence retains four parent words. -/
  result : FourBanks box sewing.triangulation
  /-- Exterior side concatenation and child-vertex coordinate readbacks of the sewn parent. -/
  resultLaws : MatchedCut.ResultLaws cut left right sewing result

namespace MatchedCut

variable {box : Box} {cut : CoordinateCut box}
  {segments firstVertices lastVertices firstFaces lastFaces : Nat}
  {first : Triangulation (segments + 1 + firstVertices) firstFaces}
  {last : Triangulation (segments + 1 + lastVertices) lastFaces}
  {left : FourBanks (cut.child 0) first} {right : FourBanks (cut.child 1) last}

/-- The original normalized directed clock of the first child. -/
public abbrev firstClock (matched : MatchedCut cut left right) : Normalized :=
  matched.clocks.firstClock

/-- The original normalized opposite directed clock of the second child. -/
public abbrev lastClock (matched : MatchedCut cut left right) : Normalized :=
  matched.clocks.lastClock

/-- The actual common work on the two original clocks. -/
public abbrev common (matched : MatchedCut cut left right) :
    CommonRefinement matched.firstClock (partition matched.lastClock) :=
  matched.clocks.common

/-- Its exact retained interval inventory determines the shared vertex and edge positions. -/
public theorem commonCount (matched : MatchedCut cut left right) :
    matched.common.partition.intervals.length = segments :=
  matched.clocks.commonCount

/-- The actual first child boundary uses the common directed clock. -/
public theorem firstClockPlacement (matched : MatchedCut cut left right) :
    left.clock (cut.bank 0) = matched.common.partition :=
  matched.clocks.firstPlacement

/-- The actual second child boundary uses the reversed common directed clock. -/
public theorem lastClockPlacement (matched : MatchedCut cut left right) :
    right.clock (cut.bank 1) = partition matched.common.partition :=
  matched.clocks.lastPlacement

/-- The actual first child seam is the forward orientation of the common interval. -/
public theorem firstSeam (matched : MatchedCut cut left right) :
    left.side (cut.bank 0) = (intervalEdges segments).map (OrientedEdge.map (Fin.castAdd firstVertices)) :=
  matched.seam.firstSeam

/-- The actual second child seam reverses the common interval's direction and order. -/
public theorem lastSeam (matched : MatchedCut cut left right) :
    right.side (cut.bank 1) =
      ((intervalEdges segments).map (OrientedEdge.map (Fin.castAdd lastVertices))).reverse.map OrientedEdge.reverse :=
  matched.seam.lastSeam

/-- The same shared bounded vertex reads the same native coordinate in both child caches. -/
public theorem shared (matched : MatchedCut cut left right) (index : Fin (segments + 1)) :
    left.coordinate (Fin.castAdd firstVertices index) = right.coordinate (Fin.castAdd lastVertices index) :=
  matched.seam.shared index

/-- Every parent word concatenates exactly the surviving original child words in directed order. -/
public theorem exterior (matched : MatchedCut cut left right) (side : Fin 4) :
    matched.result.side side = (cut.exterior side).flatMap fun piece =>
      Fin.cases ((left.side piece.2).map (OrientedEdge.map IntervalSewing.firstVertex))
        (fun _ => (right.side piece.2).map (OrientedEdge.map IntervalSewing.lastVertex)) piece.1 :=
  matched.resultLaws.exterior side

/-- The resulting cached coordinates retain every first-child vertex. -/
public theorem firstCoordinates (matched : MatchedCut cut left right)
    (index : Fin (segments + 1 + firstVertices)) :
    matched.result.coordinate (IntervalSewing.firstVertex index) = left.coordinate index :=
  matched.resultLaws.firstCoordinates index

/-- The resulting cached coordinates retain every second-child vertex. -/
public theorem lastCoordinates (matched : MatchedCut cut left right)
    (index : Fin (segments + 1 + lastVertices)) :
    matched.result.coordinate (IntervalSewing.lastVertex index) = right.coordinate index :=
  matched.resultLaws.lastCoordinates index

end MatchedCut

set_option genInjectivity false in
/-- A child triangulation and its four-side incidence along a seam with `segments + 1` shared vertices. -/
public structure SeamChild (box : Box) (segments : Nat) where
  /-- Vertices of the child outside the shared seam. -/
  extraVertices : Nat
  /-- Face count of the child triangulation. -/
  faces : Nat
  /-- Triangulation of the child box. -/
  owner : Triangulation (segments + 1 + extraVertices) faces
  /-- Four-side boundary incidence of the child triangulation. -/
  banks : FourBanks box owner

set_option genInjectivity false in
/-- A conforming realization follows the same original integral tree and exact four-side incidence.

Each split consumes the actual two original descendants and a finite
matched occurrence proof at that cut. Relabeling may align the exact
same bounded vertices for a later parent seam. Every output triangulation
is obtained by the indicated existing topology construction.
-/
public inductive Conforming (source : Canonical → Rational) :
    {box : Box} → {parent : CachedProgram} → CutTree source box parent →
      {vertices faces : Nat} → (owner : Triangulation vertices faces) → FourBanks box owner → Type where
  /-- The original unsplit rectangle disk at a leaf. -/
  | disk {box : Box} (program : CachedProgram) (banks : FourBanks box Quadrilateral.disk) :
      Conforming source (.leaf program) Quadrilateral.disk banks
  /-- Retain a checked local fan when the original leaf already has additional boundary subdivisions. -/
  | fan {box : Box} (program : CachedProgram) {count : Nat} (center : Fin (count + 1))
      (boundary : List (OrientedEdge (count + 1))) (size : boundary.length = count)
      (positive : 0 < boundary.length)
      (joined : ∀ index : Fin boundary.length,
        (boundary.get index).finish =
          (boundary.get (cyclicSuccessor positive index)).start)
      (banks : FourBanks box (Triangulation.ofBoundaryFan center boundary positive joined))
      (centerInside : box.StrictContains (banks.coordinate center)) :
      Conforming source (.leaf program) (Triangulation.ofBoundaryFan center boundary positive joined) banks
  /-- Sew the actual two child realizations using their original common seam and retained outer words. -/
  | cut {box : Box} {parent firstProgram lastProgram : CachedProgram}
      (detail : CutSplit source box parent firstProgram lastProgram)
      {firstTree : CutTree source (detail.cut.child 0) firstProgram}
      {lastTree : CutTree source (detail.cut.child 1) lastProgram}
      {segments : Nat}
      {first : SeamChild (detail.cut.child 0) segments}
      {last : SeamChild (detail.cut.child 1) segments}
      (firstTopology : Conforming source firstTree first.owner first.banks)
      (lastTopology : Conforming source lastTree last.owner last.banks)
      (matched : MatchedCut detail.cut first.banks last.banks) :
      Conforming source (.split detail firstTree lastTree)
        matched.sewing.triangulation matched.result
  /-- Relabel the original realization without changing its incidence, side words or native vertex readings. -/
  | relabel {box : Box} {program : CachedProgram} {tree : CutTree source box program}
      {vertices faces : Nat} {original : Triangulation vertices faces} {banks : FourBanks box original}
      (prior : Conforming source tree original banks) (relabeling : Bijection vertices vertices)
      (result : FourBanks box (original.mapVertices relabeling.forward))
      (coordinates : ∀ index, result.coordinate (relabeling.forward index) = banks.coordinate index)
      (sides : ∀ side, result.side side = (banks.side side).map (OrientedEdge.map relabeling.forward)) :
      Conforming source tree (original.mapVertices relabeling.forward) result

namespace Conforming

/-- Align the same original finite realization for its next common seam using a checked whole-vertex relabeling. -/
public def reorder {source : Canonical → Rational} {box : Box} {program : CachedProgram}
    {tree : CutTree source box program} {vertices faces : Nat} {owner : Triangulation vertices faces}
    {banks : FourBanks box owner} (value : Conforming source tree owner banks) (bij : Bijection vertices vertices) :
    Conforming source tree (owner.mapVertices bij.forward) (banks.relabel bij) :=
  .relabel value bij (banks.relabel bij) (banks.relabel_coordinate bij) (banks.relabel_side bij)

/-- The original finite cut tree and its checked occurrence words derive the exact disk Euler count. -/
public theorem euler {source : Canonical → Rational} {box : Box} {program : CachedProgram}
    {tree : CutTree source box program} {vertices faces : Nat} {owner : Triangulation vertices faces}
    {banks : FourBanks box owner} (value : Conforming source tree owner banks) :
    owner.eulerCharacteristic = 1 := by
  induction value with
  | disk program banks => exact Quadrilateral.euler
  | fan program center boundary size positive joined banks centerInside =>
    unfold Triangulation.eulerCharacteristic
    rw [Triangulation.ofBoundaryFan_boundary, Triangulation.ofBoundaryFan_internalEdges, Map.length_map, size]
    omega0
  | cut _ _ _ _ firstEuler lastEuler =>
    rw [IntervalSewing.euler, firstEuler, lastEuler]
    rfl
  | relabel prior relabeling result coordinates sides previous =>
    unfold Triangulation.eulerCharacteristic at previous ⊢
    simpa only [Triangulation.mapVertices, Map.length_map] using previous

end Conforming
end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree
