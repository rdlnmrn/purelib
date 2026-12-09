module

import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial

import Purelib.Data.List.Search

public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
public import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation
public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Preparation
public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Products
public import Purelib.RootIsolation.Power.Unit.Circuit.Phase
public import Purelib.Data.List.DependentProduct
import Purelib.RootIsolation.Power.Unit.Chain.Vertices
import Purelib.RootIsolation.Power.Unit.Circuit.Chain
import Purelib.RootIsolation.Power.Unit.Circuit.Point
import Purelib.Geometry.Gaussian.UnitCircle.Basic
import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Preparation
import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.RootIsolation.Power.Unit.Segment.Clearance
import Purelib.Geometry.Rational.Affine
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.RootIsolation.Progressive.Chamber.Path.Basic
import Purelib.Data.List.Append
import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Riemann.RootContinuation.CoherentRoot.Family
import Purelib.Polynomial.Power.Gaussian
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison

/-!
# Retained vertex preparations along the original positive unit circuit

One original chain supplies its ordered source occurrences, including all four
stationary joins. The frame/root stage precedes phase selection. Products are
materialized later with one supplied saved factor and equation. The final
duplicate vertex reads the first stored preparation instead of constructing
another frame, isolation, Family or product family.
-/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop

open Purelib
open Purelib.Riemann.RootContinuation
open Purelib.Polynomial.Power.Gaussian (rootPolynomial rootPolynomial_degree)
open Purelib.Data
open Purelib.RootIsolation
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter unitCircuitMultiplier)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RootIsolation.Power.Unit.Circuit
open Purelib.RootIsolation.Power.Unit (Identity)
open Purelib.RootIsolation.Power.Unit.Circuit (Phase)
open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)
open Purelib.RootIsolation.Progressive.Chamber.Path.Basic (ChamberPath)
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)

/-- The original circuit has a source occurrence even when its earlier quarter chains are left opaque. -/
private theorem sources_positive (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) :
    0 < (Chain.unitCircuitChain degree degreeTwo).sourceVertices.length := by
  let stitched := ((((((Chain.unitQuarterChain .first degree degreeTwo).append
    (Chain.unitCircuitFirstSecondJoin degree degreeTwo)).append
    (Chain.unitQuarterChain .second degree degreeTwo)).append
    (Chain.unitCircuitSecondThirdJoin degree degreeTwo)).append
    (Chain.unitQuarterChain .third degree degreeTwo)).append
    (Chain.unitCircuitThirdFourthJoin degree degreeTwo)).append
    (Chain.unitQuarterChain .fourth degree degreeTwo)
  have words := UnitChain.sourceVertices_append stitched (Chain.unitCircuitFourthFirstJoin degree degreeTwo)
  have last : (Chain.unitCircuitFourthFirstJoin degree degreeTwo).sourceVertices.length = 1 := by rfl
  have lengths : (Chain.unitCircuitChain degree degreeTwo).sourceVertices.length =
      stitched.sourceVertices.length + 1 :=
    (congrArg List.length words).trans
      ((List.Append.length_append _ _).trans (congrArg (fun count => stitched.sourceVertices.length + count) last))
  exact Eq.mpr (congrArg (fun count : Nat => 0 < count) lengths) (Nat.zero_lt_succ _)

/-- Materialize one original vertex preparation at each retained source occurrence. -/
private def prepareSources (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) :
    (sources : List UnitVertex) →
      List.DependentProduct sources (fun index => UnitVertex.Prepared (sources.get index) degree degreeTwo)
  | [] => PUnit.unit
  | vertex :: remaining =>
    (UnitVertex.prepare vertex degree degreeTwo, prepareSources degree degreeTwo remaining)

set_option genInjectivity false in
/-- Actual chain, ordered source word, cached occurrence count and original vertex preparations.

The terminal repeat of the first vertex is not materialized. Every stationary
join still contributes its original source occurrence; each stored entry keeps
one actual robust frame, canonical preparation and original root family.
-/
structure Frames (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) : Type 2 where
  /-- The same actual original chain, including its four stationary joins. -/
  chain : {actual : UnitChain degree degreeTwo
      (Vertex.unitCircuitVertex .first degree degreeTwo 0) (Vertex.unitCircuitVertex .first degree degreeTwo 0) //
    actual = Chain.unitCircuitChain degree degreeTwo}
  /-- The retained original source-occurrence word. -/
  sources : {actual : List UnitVertex // actual = chain.val.sourceVertices}
  /-- The stored source count and its original word-length identity. -/
  count : {actual : Nat // actual = sources.val.length ∧ 0 < actual}
  /-- The same materialized preparations in their original list occurrence order. -/
  entries : List.DependentProduct sources.val
    (fun index => UnitVertex.Prepared (sources.val.get index) degree degreeTwo)

/-- Materialize the original prepared source entries from an actual retained circuit chain. -/
private def prepareFramesFromChain (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (chain : UnitChain degree degreeTwo
      (Vertex.unitCircuitVertex .first degree degreeTwo 0) (Vertex.unitCircuitVertex .first degree degreeTwo 0))
    (chain_eq : chain = Chain.unitCircuitChain degree degreeTwo) : Frames degree degreeTwo :=
  let sources := chain.sourceVertices
  let count := sources.length
  let entries := prepareSources degree degreeTwo sources
  have positive : 0 < count :=
    Eq.mpr (congrArg (fun actual => 0 < actual.sourceVertices.length) chain_eq) (sources_positive degree degreeTwo)
  ⟨⟨chain, chain_eq⟩, ⟨sources, rfl⟩, ⟨count, rfl, positive⟩, entries⟩

/-- Prepare the actual original circuit's source vertices before any phase factor is needed.

The chain, source word and source count are each bound once. Structural
materialization reads each actual source vertex directly rather than invoking
a vertex producer through a bounded lookup callback.
-/
def prepareFrames (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) : Frames degree degreeTwo :=
  let chain := Chain.unitCircuitChain degree degreeTwo
  prepareFramesFromChain degree degreeTwo chain rfl

namespace Frames

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}

/-- Read the original unit vertex at a bounded stored source occurrence. -/
@[expose] def vertex (prepared : Frames degree degreeTwo) (index : Fin prepared.count.val) : UnitVertex :=
  prepared.sources.val.get (Fin.cast prepared.count.property.1 index)

/-- Read the exact cached preparation at that same retained source occurrence. -/
@[expose] def get (prepared : Frames degree degreeTwo) (index : Fin prepared.count.val) :
    UnitVertex.Prepared (prepared.vertex index) degree degreeTwo :=
  List.DependentProduct.get prepared.sources.val prepared.entries (Fin.cast prepared.count.property.1 index)

/-- The first retained source is the original circuit's exact initial unit vertex. -/
private theorem first_source
    (chain : UnitChain degree degreeTwo
      (Vertex.unitCircuitVertex .first degree degreeTwo 0) (Vertex.unitCircuitVertex .first degree degreeTwo 0))
    (sources : List UnitVertex) (same : sources = chain.sourceVertices) (positive : 0 < sources.length) :
    sources.get ⟨0, positive⟩ = Vertex.unitCircuitVertex .first degree degreeTwo 0 := by
  cases same
  exact UnitChain.sourceVertices_first chain positive

/-- The first bounded source occurrence of the same retained count. -/
@[expose] def zero (prepared : Frames degree degreeTwo) : Fin prepared.count.val :=
  ⟨0, prepared.count.property.2⟩

/-- The original source word identifies the zero occurrence with the exact circuit-start unit vertex. -/
theorem first_vertex (prepared : Frames degree degreeTwo) :
    prepared.vertex prepared.zero = Vertex.unitCircuitVertex .first degree degreeTwo 0 := by
  have positive : 0 < prepared.sources.val.length :=
    Eq.mp (congrArg (fun count : Nat => 0 < count) prepared.count.property.1) prepared.count.property.2
  have index_eq : Fin.cast prepared.count.property.1 prepared.zero = ⟨0, positive⟩ := Fin.ext rfl
  exact (congrArg prepared.sources.val.get index_eq).trans
    (first_source prepared.chain.val prepared.sources.val prepared.sources.property positive)

/-- Read the actual first vertex preparation with its exact original circuit-start identity. -/
@[expose] def first (prepared : Frames degree degreeTwo) :
    UnitVertex.Prepared (Vertex.unitCircuitVertex .first degree degreeTwo 0) degree degreeTwo :=
  Eq.mp (congrArg (fun vertex : UnitVertex => UnitVertex.Prepared vertex degree degreeTwo) prepared.first_vertex)
    (prepared.get prepared.zero)

/-- Read the same first cache at the exact unit parameter using the original circuit's scalar endpoint law.

Only the original UnitVertex index changes. The complete stored frame,
canonical preparation, root family and every root cache remain the same
actual values, so the identity can use this localization directly.
-/
@[expose] def firstAtOne (prepared : Frames degree degreeTwo) :
    UnitVertex.Prepared (⟨1, by decide⟩ : UnitVertex) degree degreeTwo :=
  Eq.mp (congrArg (fun vertex : UnitVertex => UnitVertex.Prepared vertex degree degreeTwo)
    (UnitVertex.eq_of_value_eq
      (left := Vertex.unitCircuitVertex .first degree degreeTwo 0) (right := (⟨1, by decide⟩ : UnitVertex))
      (Power.Unit.Circuit.Point.first_zero degree degreeTwo))) prepared.first

/-- The closed terminal vertex reuses the same entire first preparation. -/
abbrev last (prepared : Frames degree degreeTwo) :
    UnitVertex.Prepared (Vertex.unitCircuitVertex .first degree degreeTwo 0) degree degreeTwo := prepared.first

/-- Both closed endpoint readings are the same actual saved preparation, including every cache. -/
theorem last_eq_first (prepared : Frames degree degreeTwo) : prepared.last = prepared.first := by rfl

/-- The retained source word has exactly the original circuit's ordered source occurrences. -/
theorem sources_eq (prepared : Frames degree degreeTwo) :
    prepared.sources.val = (Chain.unitCircuitChain degree degreeTwo).sourceVertices :=
  prepared.sources.property.trans (congrArg UnitChain.sourceVertices prepared.chain.property)

/-- Read the same source product at the actual saved chain's original occurrence word. -/
@[expose] def chainEntries (prepared : Frames degree degreeTwo) :
    UnitChain.SourcePreparations prepared.chain.val :=
  Eq.mp (congrArg (fun sources : List UnitVertex =>
    List.DependentProduct sources (fun index => UnitVertex.Prepared (sources.get index) degree degreeTwo))
      prepared.sources.property) prepared.entries

/-- The bounded head lookup is the same first stored preparation of an actual chain. -/
private theorem firstEntry_eq {start finish : UnitVertex}
    (chain : UnitChain degree degreeTwo start finish) (sources : List UnitVertex)
    (sourceEq : sources = chain.sourceVertices) (count : Nat) (countEq : count = sources.length)
    (positive : 0 < count)
    (entries : List.DependentProduct sources
      (fun index => UnitVertex.Prepared (sources.get index) degree degreeTwo))
    (firstEq : sources.get (Fin.cast countEq ⟨0, positive⟩) = start) :
    Eq.mp (congrArg (fun vertex : UnitVertex => UnitVertex.Prepared vertex degree degreeTwo) firstEq)
      (List.DependentProduct.get sources entries (Fin.cast countEq ⟨0, positive⟩)) =
      UnitChain.firstPreparation chain
        (Eq.mp (congrArg (fun value : Nat => 0 < value)
          (countEq.trans (congrArg List.length sourceEq))) positive)
        (Eq.mp (congrArg (fun values : List UnitVertex => List.DependentProduct values
          (fun index => UnitVertex.Prepared (values.get index) degree degreeTwo)) sourceEq) entries) := by
  cases sourceEq
  cases countEq
  cases chain with
  | nil => exact (Nat.not_lt_zero _ positive).elim
  | cons => rfl

/-- The original bounded first lookup is the same saved head of the structural chain product. -/
private theorem first_eq_chain (prepared : Frames degree degreeTwo) :
    prepared.first = UnitChain.firstPreparation prepared.chain.val
      (Eq.mp (congrArg (fun count : Nat => 0 < count)
        (prepared.count.property.1.trans (congrArg List.length prepared.sources.property)))
        prepared.count.property.2) prepared.chainEntries :=
  firstEntry_eq prepared.chain.val prepared.sources.val prepared.sources.property prepared.count.val
    prepared.count.property.1 prepared.count.property.2 prepared.entries prepared.first_vertex

/-- The same bounded occurrence expressed in the original retained chain's source word. -/
@[expose] def chainIndex (prepared : Frames degree degreeTwo) (index : Fin prepared.count.val) :
    Fin prepared.chain.val.sourceVertices.length :=
  Fin.cast (prepared.count.property.1.trans (congrArg List.length prepared.sources.property)) index

/-- Read the same complete source preparation through its original retained chain word. -/
@[expose] def chainEntry (prepared : Frames degree degreeTwo) (index : Fin prepared.count.val) :
    UnitVertex.Prepared (prepared.chain.val.sourceVertices.get (prepared.chainIndex index)) degree degreeTwo :=
  List.DependentProduct.get prepared.chain.val.sourceVertices prepared.chainEntries (prepared.chainIndex index)

/-- Transporting an actual source product preserves the whole selected vertex preparation. -/
private theorem entryAtSource_data (sources target : List UnitVertex) (same : sources = target)
    (entries : List.DependentProduct sources
      (fun index => UnitVertex.Prepared (sources.get index) degree degreeTwo))
    (index : Fin sources.length) :
    (⟨target.get (Fin.cast (congrArg List.length same) index),
      List.DependentProduct.get target
        (Eq.mp (congrArg (fun values : List UnitVertex => List.DependentProduct values
          (fun position => UnitVertex.Prepared (values.get position) degree degreeTwo)) same) entries)
        (Fin.cast (congrArg List.length same) index)⟩ :
      (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
      ⟨sources.get index, List.DependentProduct.get sources entries index⟩ := by
  cases same
  rfl

/-- The chain-index lookup is the same complete original bounded frame entry.

Both the unit vertex and every retained frame, root and output field
travel together. This whole-data equality does not replace a prepared
owner using only an equality of scalar parameter values.
-/
theorem chainEntry_data (prepared : Frames degree degreeTwo) (index : Fin prepared.count.val) :
    (⟨prepared.chain.val.sourceVertices.get (prepared.chainIndex index),
      List.DependentProduct.get prepared.chain.val.sourceVertices prepared.chainEntries
        (prepared.chainIndex index)⟩ :
      (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
      ⟨prepared.vertex index, prepared.get index⟩ := by
  have positions : prepared.chainIndex index =
      Fin.cast (congrArg List.length prepared.sources.property) (Fin.cast prepared.count.property.1 index) :=
    Fin.ext rfl
  have changed := congrArg (fun position : Fin prepared.chain.val.sourceVertices.length =>
    (⟨prepared.chain.val.sourceVertices.get position,
      List.DependentProduct.get prepared.chain.val.sourceVertices prepared.chainEntries position⟩ :
      (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo)) positions
  exact changed.trans (entryAtSource_data prepared.sources.val prepared.chain.val.sourceVertices
    prepared.sources.property prepared.entries (Fin.cast prepared.count.property.1 index))

/-- The saved source product starts at the same entire original first preparation. -/
theorem start_eq_first (prepared : Frames degree degreeTwo) :
    UnitChain.startPreparation prepared.chain.val prepared.chainEntries prepared.last = prepared.first := by
  have positive : 0 < prepared.chain.val.sourceVertices.length :=
    Eq.mp (congrArg (fun count : Nat => 0 < count)
      (prepared.count.property.1.trans (congrArg List.length prepared.sources.property))) prepared.count.property.2
  exact (UnitChain.startPreparation_eq_first prepared.chain.val positive prepared.chainEntries prepared.last).trans
    (first_eq_chain prepared).symm

/-- Select an actual retained quarter-boundary source occurrence.

The existing bounded list search reads the saved source word once.
The original preceding circuit join supplies acceptance, and the result
keeps the original stored occurrence count and scalar source reading.
-/
def prepareQuarter (prepared : Frames degree degreeTwo) (quarter : UnitCircuitQuarter) :
    {index : Fin prepared.count.val // (prepared.vertex index).value = unitCircuitMultiplier quarter} := by
  have present : ∃ vertex ∈ prepared.sources.val, vertex.value = unitCircuitMultiplier quarter :=
    Eq.mpr (congrArg (fun values : List UnitVertex =>
      ∃ vertex ∈ values, vertex.value = unitCircuitMultiplier quarter) prepared.sources_eq)
      (Chain.quarter_source degree degreeTwo quarter)
  let selected := List.Search.selectIndex (fun vertex : UnitVertex => vertex.value = unitCircuitMultiplier quarter)
    prepared.sources.val present
  let index : Fin prepared.count.val := Fin.cast prepared.count.property.1.symm selected.val
  have position : Fin.cast prepared.count.property.1 index = selected.val := Fin.ext rfl
  exact ⟨index, (congrArg (fun position : Fin prepared.sources.val.length =>
    (prepared.sources.val.get position).value) position).trans selected.property⟩

/-- Transport an actual open fold to the same saved endpoint preparation without rebuilding it. -/
private def closePreparedPath {vertex : UnitVertex}
    (first last : UnitVertex.Prepared vertex degree degreeTwo) (same : first = last)
    (path : ChamberPath first.frame.val last.frame.val) : ChamberPath last.frame.val last.frame.val :=
  Eq.mp (congrArg (fun actual : UnitVertex.Prepared vertex degree degreeTwo =>
    ChamberPath actual.frame.val last.frame.val) same) path

/-- Closing the same prepared path changes only its endpoint type, preserving the complete original path. -/
private theorem closePreparedPath_heq {vertex : UnitVertex}
    (first last : UnitVertex.Prepared vertex degree degreeTwo) (same : first = last)
    (path : ChamberPath first.frame.val last.frame.val) :
    HEq (closePreparedPath first last same path) path := by
  cases same
  rfl

/-- The endpoint transport of the same actual fold carries its scalar owner agreement. -/
private theorem closePreparedPath_finalIndex {vertex : UnitVertex}
    (first last : UnitVertex.Prepared vertex degree degreeTwo) (same : first = last)
    (path : ChamberPath first.frame.val last.frame.val)
    (original : ChamberPath (vertex.frame degree degreeTwo) (vertex.frame degree degreeTwo))
    (agreement : ∀ index, Fin.cast (congrArg ChamberFrame.degree last.frame.property) (path.finalIndex index) =
      original.finalIndex (Fin.cast (congrArg ChamberFrame.degree first.frame.property) index))
    (index : last.frame.val.Index) :
    Fin.cast (congrArg ChamberFrame.degree last.frame.property)
      ((closePreparedPath first last same path).finalIndex index) =
      original.finalIndex (Fin.cast (congrArg ChamberFrame.degree last.frame.property) index) := by
  cases same
  exact agreement index

/-- Exact retained stages and a closed path at one actual prepared chain endpoint. -/
private abbrev ClosedChain {vertex : UnitVertex} (chain : UnitChain degree degreeTwo vertex vertex)
    (entries : UnitChain.SourcePreparations chain) (first : UnitVertex.Prepared vertex degree degreeTwo) :=
  (fold : UnitChain.Prepared chain entries first) ×
    {loop : ChamberPath first.frame.val first.frame.val //
      (∀ index, Fin.cast (congrArg ChamberFrame.degree first.frame.property) (loop.finalIndex index) =
        chain.toPath.finalIndex (Fin.cast (congrArg ChamberFrame.degree first.frame.property) index)) ∧
      HEq loop fold.path}

/-- Fold the retained endpoints and keep the same original edge phase values.

The closed loop transports only its existing endpoint. The returned phase
spine is indexed by the actual saved edge fold and is not prepared again.
-/
private def prepareClosedChainWithPhases {vertex : UnitVertex} (chain : UnitChain degree degreeTwo vertex vertex)
    (entries : UnitChain.SourcePreparations chain) (first : UnitVertex.Prepared vertex degree degreeTwo)
    (same : UnitChain.startPreparation chain entries first = first) :
    (closed : ClosedChain chain entries first) × UnitChain.EdgeEntries.Phases chain entries first closed.1.edges :=
  let retained := UnitChain.prepareWithPhases chain entries first
  let fold := retained.1
  let loop := closePreparedPath _ first same fold.path
  have agreement (index : first.frame.val.Index) :
      Fin.cast (congrArg ChamberFrame.degree first.frame.property) (loop.finalIndex index) =
        chain.toPath.finalIndex (Fin.cast (congrArg ChamberFrame.degree first.frame.property) index) :=
    closePreparedPath_finalIndex _ first same fold.path chain.toPath fold.finalIndex index
  let closed : ClosedChain chain entries first :=
    ⟨fold, loop, agreement, closePreparedPath_heq _ first same fold.path⟩
  ⟨closed, retained.2⟩

/-- The closed chain keeps the edge and phase pair from the same original chain producer. -/
private theorem prepareClosedChainWithPhases_fromPreparation {vertex : UnitVertex}
    (chain : UnitChain degree degreeTwo vertex vertex) (entries : UnitChain.SourcePreparations chain)
    (first : UnitVertex.Prepared vertex degree degreeTwo)
    (same : UnitChain.startPreparation chain entries first = first) :
    let retained := prepareClosedChainWithPhases chain entries first same
    UnitChain.EdgeEntries.Phases.FromPreparation chain entries first retained.1.1.edges retained.2 := by
  change UnitChain.EdgeEntries.Phases.FromPreparation chain entries first
    (UnitChain.prepareWithPhases chain entries first).1.1 (UnitChain.prepareWithPhases chain entries first).2
  exact UnitChain.EdgeEntries.Phases.prepareWithPhases_fromPreparation chain entries first

/-- Saved original edge stages and an actual loop at the same retained first preparation.

The exact view retains every edge cache, the assembled loop and its derived
pointwise transport law. Its whole path is the retained original edge
fold after endpoint-only transport. The terminal value is the original
saved first preparation, including all root/program/source caches.
-/
@[expose] def Path (prepared : Frames degree degreeTwo) :=
  (fold : UnitChain.Prepared prepared.chain.val prepared.chainEntries prepared.last) ×
    {loop : ChamberPath prepared.first.frame.val prepared.first.frame.val //
      (∀ index, Fin.cast (congrArg ChamberFrame.degree prepared.first.frame.property) (loop.finalIndex index) =
        (unitCircuitLoop degree degreeTwo).finalIndex
          (Fin.cast (congrArg ChamberFrame.degree prepared.first.frame.property) index)) ∧
      HEq loop fold.path}

/-- The original ordered edge phase values of one retained circuit path. -/
@[expose] def Path.Phases {prepared : Frames degree degreeTwo} (path : Path prepared) : Type 2 :=
  UnitChain.EdgeEntries.Phases prepared.chain.val prepared.chainEntries prepared.last path.1.edges

section PathWithPhases

attribute [local irreducible] Chain.unitCircuitChain Vertex.unitCircuitVertex Point.unitCircuitPoint
  Subdivision.unitCircuitStepCount

/-- Assemble the actual original circuit from its pre-phase saved endpoint caches.

The fold consumes each original cons and the same source-product tail. Its
last target is the saved first preparation. Only endpoint type transports
close the resulting loop; the owner action is derived pointwise from all
original ordinary and stationary edges, with no whole-path equality.
-/
def preparePathWithPhases (prepared : Frames degree degreeTwo) :
    (path : Path prepared) × Path.Phases path := by
  have positive : 0 < prepared.chain.val.sourceVertices.length :=
    Eq.mp (congrArg (fun count : Nat => 0 < count)
      (prepared.count.property.1.trans (congrArg List.length prepared.sources.property))) prepared.count.property.2
  have same : UnitChain.startPreparation prepared.chain.val prepared.chainEntries prepared.first = prepared.first :=
    (UnitChain.startPreparation_eq_first prepared.chain.val positive prepared.chainEntries prepared.first).trans
      (first_eq_chain prepared).symm
  let retained := prepareClosedChainWithPhases prepared.chain.val prepared.chainEntries prepared.first same
  let closed := retained.1
  have agreement (index : prepared.first.frame.val.Index) :
      Fin.cast (congrArg ChamberFrame.degree prepared.first.frame.property) (closed.2.val.finalIndex index) =
        (unitCircuitLoop degree degreeTwo).finalIndex
          (Fin.cast (congrArg ChamberFrame.degree prepared.first.frame.property) index) :=
    (closed.2.property.1 index).trans (congrArg (fun chain : UnitChain degree degreeTwo
      (Vertex.unitCircuitVertex .first degree degreeTwo 0) (Vertex.unitCircuitVertex .first degree degreeTwo 0) =>
        chain.toPath.finalIndex (Fin.cast (congrArg ChamberFrame.degree prepared.first.frame.property) index))
      prepared.chain.property)
  let path : Path prepared := ⟨closed.1, closed.2.val, agreement, closed.2.property.2⟩
  exact ⟨path, retained.2⟩

/-- The edge and phase spine of a saved path comes from its original chain preparation. -/
@[expose] def Path.Phases.FromPreparation {prepared : Frames degree degreeTwo}
    (path : Path prepared) (phases : Path.Phases path) : Prop :=
  UnitChain.EdgeEntries.Phases.FromPreparation prepared.chain.val prepared.chainEntries prepared.last
    path.1.edges phases

/-- The path producer keeps the edge and phase pair from the original chain producer. -/
theorem preparePathWithPhases_fromPreparation (prepared : Frames degree degreeTwo) :
    let retained := preparePathWithPhases prepared
    Path.Phases.FromPreparation retained.1 retained.2 := by
  have positive : 0 < prepared.chain.val.sourceVertices.length :=
    Eq.mp (congrArg (fun count : Nat => 0 < count)
      (prepared.count.property.1.trans (congrArg List.length prepared.sources.property))) prepared.count.property.2
  have same : UnitChain.startPreparation prepared.chain.val prepared.chainEntries prepared.first = prepared.first :=
    (UnitChain.startPreparation_eq_first prepared.chain.val positive prepared.chainEntries prepared.first).trans
      (first_eq_chain prepared).symm
  let retained := prepareClosedChainWithPhases prepared.chain.val prepared.chainEntries prepared.first same
  dsimp only [Path.Phases.FromPreparation, last]
  exact prepareClosedChainWithPhases_fromPreparation prepared.chain.val prepared.chainEntries prepared.first same

end PathWithPhases

/-- Assemble the original circuit path from its saved endpoint caches. -/
def preparePath (prepared : Frames degree degreeTwo) : Path prepared := (preparePathWithPhases prepared).1

/-- The phase-producing operation retains the exact standalone circuit path. -/
theorem preparePathWithPhases_path (prepared : Frames degree degreeTwo) :
    (preparePathWithPhases prepared).1 = preparePath prepared := (rfl)

namespace Path

/-- Read the actual retained loop after all edge preparations have been assembled once. -/
@[expose] def loop {prepared : Frames degree degreeTwo} (path : Path prepared) :
    ChamberPath prepared.first.frame.val prepared.first.frame.val := path.2.val

/-- Read the internally derived pointwise original circuit action of the same saved loop. -/
theorem agrees {prepared : Frames degree degreeTwo} (path : Path prepared)
    (index : prepared.first.frame.val.Index) :
    Fin.cast (congrArg ChamberFrame.degree prepared.first.frame.property) (path.loop.finalIndex index) =
      (unitCircuitLoop degree degreeTwo).finalIndex
        (Fin.cast (congrArg ChamberFrame.degree prepared.first.frame.property) index) := path.2.property.1 index

/-- The complete retained loop is the same original cached edge fold after endpoint-only transport. -/
theorem loop_heq {prepared : Frames degree degreeTwo} (path : Path prepared) :
    HEq path.loop path.1.path := path.2.property.2

/-- The actual transported root caches of the same saved path fold and original endpoint preparations. -/
@[expose] def Roots {prepared : Frames degree degreeTwo} (path : Path prepared) :=
  UnitChain.RootEntries prepared.chain.val prepared.chainEntries prepared.last path.1.edges

/-- Materialize each original path-edge root and Assignment once from the same saved numerical fold. -/
def prepareRoots (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (prepared : Frames degree degreeTwo) (path : Path prepared) : Roots path :=
  UnitChain.prepareRoots degree degreeTwo prepared.chain.val prepared.chainEntries prepared.last path.1.edges

namespace Roots

/-- The actual products of the same saved path roots with one retained common factor. -/
@[expose] def Products {prepared : Frames degree degreeTwo} {path : Path prepared}
    (roots : Roots path) (factor : GeometricApproximation) :=
  UnitChain.ProductEntries prepared.chain.val prepared.chainEntries prepared.last path.1.edges roots factor

/-- Materialize each path-edge product once without repeating the original edge or root stages. -/
def prepareProducts (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (prepared : Frames degree degreeTwo) (path : Path prepared) (roots : Roots path)
    (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) :
    Products roots factor :=
  UnitChain.prepareProducts degree degreeTwo factor unit prepared.chain.val prepared.chainEntries
    prepared.last path.1.edges roots

end Roots

end Path

/-- Pointwise original frame transport gives the same reindexed loop permutation. -/
private theorem reindex_agrees (actual original : ChamberFrame) (same : actual = original)
    (degreeEq : original.degree = degree.value)
    (first : ChamberPath actual actual) (last : ChamberPath original original)
    (agreement : ∀ index, Fin.cast (congrArg ChamberFrame.degree same) (first.finalIndex index) =
      last.finalIndex (Fin.cast (congrArg ChamberFrame.degree same) index)) :
    Fin.Bijection.Same
      (Fin.Bijection.reindex ((congrArg ChamberFrame.degree same).trans degreeEq) first.monodromy)
      (Fin.Bijection.reindex degreeEq last.monodromy) := by
  cases same
  intro index
  have left := Fin.Bijection.reindex_forward_original degreeEq first.monodromy index
  have middle := agreement (Fin.cast degreeEq.symm index)
  have right := Fin.Bijection.reindex_forward_original degreeEq last.monodromy index
  apply Fin.ext
  exact (congrArg (fun point : actual.Index => point.val) left).trans
    ((congrArg (fun point : actual.Index => point.val) middle).trans
      (congrArg (fun point : actual.Index => point.val) right).symm)

/-- Select the original phase successor using the same internally assembled loop and supplied identity.

The agreement argument of the original phase operation is derived from the
retained fold, rather than supplied by this operation's caller. The actual
start frame and loop remain executable arguments of the phase preparation.
-/
def preparePhase (prepared : Frames degree degreeTwo) (path : Path prepared)
    (identity : Identity degree degreeTwo) : Phase degree degreeTwo :=
  Phase.ofLoop degree degreeTwo identity prepared.first.frame.val prepared.first.frame.property path.loop
    (reindex_agrees prepared.first.frame.val
      ((Vertex.unitCircuitVertex .first degree degreeTwo 0).frame degree degreeTwo)
      prepared.first.frame.property (Monodromy.frame_degree degree degreeTwo)
      path.loop (unitCircuitLoop degree degreeTwo) path.agrees)

-- Preserve the original circuit as a retained value in endpoint scalar transports.
attribute [local irreducible] Chain.unitCircuitChain Subdivision.unitCircuitStepCount

/-- The original scalar endpoint law identifies the actual first unit vertex with exact one. -/
private theorem first_vertex_one :
    Vertex.unitCircuitVertex .first degree degreeTwo 0 = (⟨1, by decide⟩ : UnitVertex) :=
  UnitVertex.eq_of_value_eq (Power.Unit.Circuit.Point.first_zero degree degreeTwo)

/-- A retained bijection's scalar equality carries its original pointwise agreement. -/
private theorem retained_agrees {count : Nat} (actual target : Fin.Bijection count count)
    (saved : {value : Fin.Bijection count count // value = actual}) (agrees : Fin.Bijection.Same actual target) :
    Fin.Bijection.Same saved.val target := by
  intro index
  exact (congrArg (fun value : Fin.Bijection count count => value.forward index) saved.property).trans (agrees index)

/-- Select the original exact identity using the same saved first localization and its complete caches. -/
def prepareIdentity (prepared : Frames degree degreeTwo) : Identity degree degreeTwo :=
  Identity.ofPreparation degree degreeTwo prepared.firstAtOne.canonical.localization

/-- The saved first localization is the actual parent retained by the identity selector. -/
theorem prepareIdentity_localization (prepared : Frames degree degreeTwo) :
    (prepareIdentity prepared).1 = prepared.firstAtOne.canonical.localization :=
  Identity.ofPreparation_prepared degree degreeTwo prepared.firstAtOne.canonical.localization

/-- The actual identity and once-prepared loop permutation retain the same original selected phase. -/
@[expose] def PhasePreparation (prepared : Frames degree degreeTwo) (path : Path prepared) :=
  (identity : {actual : Identity degree degreeTwo // actual = prepareIdentity prepared}) ×
    Phase.LoopPreparation degree degreeTwo identity.val prepared.first.frame.val
      prepared.first.frame.property path.loop

/-- Prepare the identity, actual loop permutation and original successor phase exactly once.

The same saved first localization supplies the identity. The actual loop is
already assembled from the retained edge fold, and its original pointwise
action proves the phase selection internally.
-/
def preparePhaseLoop (prepared : Frames degree degreeTwo) (path : Path prepared) : PhasePreparation prepared path :=
  let identity := prepareIdentity prepared
  let result := Phase.prepareLoop degree degreeTwo identity prepared.first.frame.val
    prepared.first.frame.property path.loop
      (reindex_agrees prepared.first.frame.val
        ((Vertex.unitCircuitVertex .first degree degreeTwo 0).frame degree degreeTwo)
        prepared.first.frame.property (Monodromy.frame_degree degree degreeTwo)
        path.loop (unitCircuitLoop degree degreeTwo) path.agrees)
  ⟨⟨identity, rfl⟩, result⟩

namespace PhasePreparation

/-- Read the same actual identity without running its selector again. -/
@[expose] def identity {prepared : Frames degree degreeTwo} {path : Path prepared}
    (result : PhasePreparation prepared path) : Identity degree degreeTwo := result.1.val

/-- Read the loop permutation retained by the same original phase preparation. -/
@[expose] def permutation {prepared : Frames degree degreeTwo} {path : Path prepared}
    (result : PhasePreparation prepared path) : Fin.Bijection degree.value degree.value := result.2.1.val

/-- Read the same actual owner family used by the original phase selection. -/
@[expose] def family {prepared : Frames degree degreeTwo} {path : Path prepared}
    (result : PhasePreparation prepared path) :
    {value : Owner.Family.Basic.OwnerFamily (rootPolynomial 1 degree) degree.value //
      value = Power.Unit.owners degree degreeTwo} := result.2.2.1

/-- Read the same original successor phase selected beside that actual loop permutation. -/
@[expose] def phase {prepared : Frames degree degreeTwo} {path : Path prepared}
    (result : PhasePreparation prepared path) : Phase degree degreeTwo := result.2.2.2.val

/-- The actual identity uses the saved first localization. -/
theorem identity_localization {prepared : Frames degree degreeTwo} {path : Path prepared}
    (result : PhasePreparation prepared path) : result.identity.1 = prepared.firstAtOne.canonical.localization :=
  (congrArg (fun actual : Identity degree degreeTwo => actual.1) result.1.property).trans
    (prepareIdentity_localization prepared)

/-- The original phase has the same actual retained identity. -/
theorem phase_identity {prepared : Frames degree degreeTwo} {path : Path prepared}
    (result : PhasePreparation prepared path) : result.phase.1 = result.identity := result.2.2.2.property.1

/-- The saved actual loop permutation agrees pointwise with the original positive circuit. -/
theorem permutation_agrees {prepared : Frames degree degreeTwo} {path : Path prepared}
    (result : PhasePreparation prepared path) :
    Fin.Bijection.Same result.permutation (Monodromy.permutation degree degreeTwo) := by
  exact retained_agrees _ _ result.2.1
    (reindex_agrees prepared.first.frame.val
      ((Vertex.unitCircuitVertex .first degree degreeTwo 0).frame degree degreeTwo)
      prepared.first.frame.property (Monodromy.frame_degree degree degreeTwo)
      path.loop (unitCircuitLoop degree degreeTwo) path.agrees)

end PhasePreparation

end Frames

/-- Materialize products structurally over the same original prepared source entries. -/
private def prepareSourceProducts (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) :
    (sources : List UnitVertex) →
      (entries : List.DependentProduct sources
        (fun index => UnitVertex.Prepared (sources.get index) degree degreeTwo)) →
      List.DependentProduct sources (fun index =>
        UnitVertex.Prepared.Products (List.DependentProduct.get sources entries index) factor)
  | [], _ => PUnit.unit
  | vertex :: remaining, entries =>
    (UnitVertex.Prepared.prepareProducts (degree := degree) (degreeTwo := degreeTwo) vertex entries.1 factor unit,
      prepareSourceProducts degree degreeTwo factor unit remaining entries.2)

/-- Both original product families for each same saved circuit source preparation. -/
@[expose] def Products {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (prepared : Frames degree degreeTwo) (factor : GeometricApproximation) : Type 2 :=
  List.DependentProduct prepared.sources.val (fun index =>
    UnitVertex.Prepared.Products (List.DependentProduct.get prepared.sources.val prepared.entries index) factor)

/-- Prepare each source's actual canonical and robust products with the same supplied saved factor and equation.

Only the existing per-source prepared entries are consumed. The common factor
and equation are actual value arguments to structural product materialization;
the same stored source entries supply both original product builders.
-/
def prepareProducts {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (prepared : Frames degree degreeTwo) (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) : Products prepared factor :=
  prepareSourceProducts degree degreeTwo factor unit prepared.sources.val prepared.entries

namespace Products

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {prepared : Frames degree degreeTwo} {factor : GeometricApproximation}

/-- Read the same saved canonical and robust products at the original bounded source occurrence. -/
@[expose] def get (products : Products prepared factor) (index : Fin prepared.count.val) :
    UnitVertex.Prepared.Products (prepared.get index) factor :=
  List.DependentProduct.get prepared.sources.val products (Fin.cast prepared.count.property.1 index)

/-- Read the same actual initial product families at the original circuit-start vertex. -/
@[expose] def first (products : Products prepared factor) : UnitVertex.Prepared.Products prepared.first factor :=
  UnitVertex.Prepared.Products.castVertex prepared.first_vertex
    (prepared.get prepared.zero) (products.get prepared.zero)

/-- The closed endpoint uses the same initial products, with every original cache and selected index retained. -/
def last (products : Products prepared factor) : UnitVertex.Prepared.Products prepared.first factor := products.first

/-- Initial and final product readings are the same entire saved value. -/
theorem last_eq_first (products : Products prepared factor) : products.last = products.first := by rfl

/-- Transport the same source-product spine along its complete original source-word equality. -/
private def castSourceProducts {first last : List UnitVertex} (same : first = last)
    (entries : List.DependentProduct first
      (fun index => UnitVertex.Prepared (first.get index) degree degreeTwo))
    (products : List.DependentProduct first (fun index =>
      UnitVertex.Prepared.Products (List.DependentProduct.get first entries index) factor)) :
    List.DependentProduct last (fun index => UnitVertex.Prepared.Products
      (List.DependentProduct.get last
        (Eq.mp (congrArg (fun sources : List UnitVertex => List.DependentProduct sources
          (fun index => UnitVertex.Prepared (sources.get index) degree degreeTwo)) same) entries) index) factor) := by
  cases same
  exact products

/-- Read the same saved source products at the retained chain's original source occurrences.

Only the same complete source-word equality transports the dependent family.
The existing product spine is returned without materialization or a bounded
lookup callback; its original vertex preparations remain the parents.
-/
def chainEntries (products : Products prepared factor) :
    UnitChain.SourceProducts prepared.chain.val prepared.chainEntries factor :=
  castSourceProducts prepared.sources.property prepared.entries products

/-- The original bounded first product is the same actual head of the transported source-product spine. -/
private theorem firstProduct_heq {start finish : UnitVertex}
    (chain : UnitChain degree degreeTwo start finish) (sources : List UnitVertex)
    (sourceEq : sources = chain.sourceVertices) (count : Nat) (countEq : count = sources.length)
    (positive : 0 < count)
    (entries : List.DependentProduct sources
      (fun index => UnitVertex.Prepared (sources.get index) degree degreeTwo))
    (firstEq : sources.get (Fin.cast countEq ⟨0, positive⟩) = start)
    (products : List.DependentProduct sources (fun index =>
      UnitVertex.Prepared.Products (List.DependentProduct.get sources entries index) factor))
    (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (terminalProducts : UnitVertex.Prepared.Products terminal factor) :
    HEq (UnitVertex.Prepared.Products.castVertex firstEq
      (List.DependentProduct.get sources entries (Fin.cast countEq ⟨0, positive⟩))
      (List.DependentProduct.get sources products (Fin.cast countEq ⟨0, positive⟩)))
      (UnitChain.startProducts chain
        (Eq.mp (congrArg (fun values : List UnitVertex => List.DependentProduct values
          (fun index => UnitVertex.Prepared (values.get index) degree degreeTwo)) sourceEq) entries)
        terminal (castSourceProducts sourceEq entries products) terminalProducts) := by
  cases sourceEq
  cases countEq
  cases chain with
  | nil => exact (Nat.not_lt_zero _ positive).elim
  | cons => rfl

/-- Whole retained product identity transports its same original scalar owner index. -/
private theorem index_of_heq {vertex : UnitVertex}
    (first last : UnitVertex.Prepared vertex degree degreeTwo) (same : first = last)
    (firstProducts : UnitVertex.Prepared.Products first factor)
    (lastProducts : UnitVertex.Prepared.Products last factor) (actual : HEq firstProducts lastProducts)
    (index : Fin degree.value) :
    Power.Localization.ownerIndex (firstProducts.canonical.selection index) =
      Power.Localization.ownerIndex (lastProducts.canonical.selection index) := by
  cases same
  exact congrArg (fun products : UnitVertex.Prepared.Products first factor =>
    Power.Localization.ownerIndex (products.canonical.selection index)) (eq_of_heq actual)

/-- The actual chain head and saved closed endpoint retain the same original product owner at every index. -/
private theorem chain_first_index (products : Products prepared factor) (index : Fin degree.value) :
    Power.Localization.ownerIndex
      ((UnitChain.startProducts prepared.chain.val prepared.chainEntries prepared.first
        products.chainEntries products.first).canonical.selection index) =
      Power.Localization.ownerIndex (products.first.canonical.selection index) := by
  have positive : 0 < prepared.chain.val.sourceVertices.length :=
    Eq.mp (congrArg (fun count : Nat => 0 < count)
      (prepared.count.property.1.trans (congrArg List.length prepared.sources.property))) prepared.count.property.2
  have preparedSame : UnitChain.startPreparation prepared.chain.val prepared.chainEntries prepared.first =
      prepared.first :=
    (UnitChain.startPreparation_eq_first prepared.chain.val positive prepared.chainEntries prepared.first).trans
      (Frames.first_eq_chain prepared).symm
  have actual := firstProduct_heq prepared.chain.val prepared.sources.val prepared.sources.property prepared.count.val
    prepared.count.property.1 prepared.count.property.2 prepared.entries prepared.first_vertex products
    prepared.first products.first
  exact (index_of_heq prepared.first _ preparedSame.symm products.first _ actual index).symm

-- Keep the canonical circuit and its saved subdivision count opaque in scalar transports.
attribute [local irreducible] Chain.unitCircuitChain Vertex.unitCircuitVertex Point.unitCircuitPoint
  Subdivision.unitCircuitStepCount

/-- A retained closed-chain equality identifies only its scalar reindexed owner action. -/
private theorem closed_chain_degree {vertex : UnitVertex}
    (actual original : UnitChain degree degreeTwo vertex vertex) (same : actual = original)
    (degreeEq : (vertex.frame degree degreeTwo).degree = degree.value)
    (permutation : Fin.Bijection degree.value degree.value)
    (read : ∀ index, permutation.forward (Fin.cast degreeEq index) =
      Fin.cast degreeEq (original.toPath.finalIndex index)) (index : Fin degree.value) :
    Fin.cast degreeEq (actual.toPath.finalIndex (Fin.cast degreeEq.symm index)) = permutation.forward index := by
  have chainEq := congrArg (fun chain : UnitChain degree degreeTwo vertex vertex =>
    Fin.cast degreeEq (chain.toPath.finalIndex (Fin.cast degreeEq.symm index))) same
  have roundtrip : Fin.cast degreeEq (Fin.cast degreeEq.symm index) = index := by
    apply Fin.ext
    rfl
  exact chainEq.trans ((read (Fin.cast degreeEq.symm index)).symm.trans (congrArg permutation.forward roundtrip))

/-- The actual saved chain has the original degree-indexed positive circuit action. -/
private theorem chain_action (prepared : Frames degree degreeTwo) (index : Fin degree.value) :
    Fin.cast (Monodromy.frame_degree degree degreeTwo)
      (prepared.chain.val.toPath.finalIndex (Fin.cast (Monodromy.frame_degree degree degreeTwo).symm index)) =
        (Monodromy.permutation degree degreeTwo).forward index :=
  closed_chain_degree prepared.chain.val (Chain.unitCircuitChain degree degreeTwo) prepared.chain.property
    (Monodromy.frame_degree degree degreeTwo) (Monodromy.permutation degree degreeTwo)
    (Monodromy.permutation_forward degree degreeTwo) index

/-- The same saved first-product owner map commutes with the internally retained positive circuit.

Every ordinary and stationary cons uses the original normalized product law
through its saved selections and Root/Assignment caches. The original source
word identifies the same first and terminal products; only scalar actions are
transported to the positive circuit permutation.
-/
theorem commutes (prepared : Frames degree degreeTwo) (path : Frames.Path prepared)
    (roots : Frames.Path.Roots path)
    {family : Owner.Family.Basic.OwnerFamily (rootPolynomial 1 degree) degree.value}
    (phase : Power.Unit.Nonidentity degree family)
    (factor : {value : GeometricApproximation // value = phase.geometric})
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1)
    (products : Products prepared factor.val) (edgeProducts : Frames.Path.Roots.Products roots factor.val) :
    ∀ index : Fin degree.value,
      Power.Localization.ownerIndex
        (products.first.canonical.selection ((Monodromy.permutation degree degreeTwo).forward index)) =
      (Monodromy.permutation degree degreeTwo).forward
        (Power.Localization.ownerIndex (products.first.canonical.selection index)) := by
  have paid : Chain.ProductPayments prepared.chain.val :=
    Eq.mpr (congrArg Chain.ProductPayments prepared.chain.property)
      (Chain.unitCircuitChain_productPayments degree degreeTwo)
  have fold := UnitChain.products_commute degree degreeTwo phase factor unit prepared.chain.val prepared.chainEntries
    prepared.last path.1.edges roots edgeProducts products.chainEntries products.last paid
  intro index
  let action (position : Fin degree.value) :=
    Power.Localization.ownerIndex (products.first.canonical.selection position)
  let chainAction (position : Fin degree.value) := Fin.cast (Monodromy.frame_degree degree degreeTwo)
    (prepared.chain.val.toPath.finalIndex (Fin.cast (Monodromy.frame_degree degree degreeTwo).symm position))
  have original := fold index
  exact (congrArg action (chain_action prepared index)).symm.trans
    (original.trans ((congrArg chainAction (chain_first_index products index)).trans
      (chain_action prepared (action index))))

/-- Read the actual saved first products at the original exact unit parameter. -/
def firstAtOne (products : Products prepared factor) :
    UnitVertex.Prepared.Products prepared.firstAtOne factor :=
  UnitVertex.Prepared.Products.castVertex
    (Frames.first_vertex_one (degree := degree) (degreeTwo := degreeTwo)) prepared.first products.first

/-- Transporting the actual vertex index preserves its same scalar selected product owner. -/
private theorem cast_vertex_index {first last : UnitVertex} (same : first = last)
    (entry : UnitVertex.Prepared first degree degreeTwo) (products : UnitVertex.Prepared.Products entry factor)
    (index : Fin degree.value) :
    Power.Localization.ownerIndex
      ((UnitVertex.Prepared.Products.castVertex same entry products).canonical.selection index) =
      Power.Localization.ownerIndex (products.canonical.selection index) := by
  cases same
  rfl

/-- The unit-parameter reading has the same original selected owner as the saved first product. -/
private theorem firstAtOne_index (products : Products prepared factor) (index : Fin degree.value) :
    Power.Localization.ownerIndex (products.firstAtOne.canonical.selection index) =
      Power.Localization.ownerIndex (products.first.canonical.selection index) :=
  cast_vertex_index
    (Frames.first_vertex_one (degree := degree) (degreeTwo := degreeTwo)) prepared.first products.first index

/-- The actual first-product owner action is the same once-retained positive loop permutation.

All original edge selections derive commutation, including the four
stationary joins. The actual exact-identity product anchors this action at
one original owner, and the original finite single-cycle law determines it
at every index without equating cached matching functions.
-/
theorem action (prepared : Frames degree degreeTwo) (path : Frames.Path prepared)
    (phase : Frames.PhasePreparation prepared path) (roots : Frames.Path.Roots path)
    (factor : {value : GeometricApproximation // value = phase.phase.selected.geometric})
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1)
    (products : Products prepared factor.val) (edgeProducts : Frames.Path.Roots.Products roots factor.val) :
    ∀ index : Fin degree.value,
      Power.Localization.ownerIndex (products.first.canonical.selection index) = phase.permutation.forward index := by
  let owner (index : Fin degree.value) :=
    Power.Localization.ownerIndex (products.first.canonical.selection index)
  have anchor : owner phase.identity.index = (Monodromy.permutation degree degreeTwo).forward phase.identity.index :=
    (firstAtOne_index products phase.identity.index).symm.trans
      ((phase.identity.product_ownerIndex prepared.firstAtOne.canonical prepared.firstAtOne.roots
        phase.identity_localization phase.phase.selected factor products.firstAtOne.canonical).trans
          (phase.phase.selected_index.trans
            (congrArg (fun actual : Identity degree degreeTwo =>
              (Monodromy.permutation degree degreeTwo).forward actual.index) phase.phase_identity)))
  have all := (Monodromy.permutation_isSingleCycle degree degreeTwo).eq_forward_of_commutes owner
    phase.identity.index (commutes prepared path roots phase.phase.selected factor unit products edgeProducts) anchor
  intro index
  exact (all index).trans (phase.permutation_agrees index).symm

/-- A scalar selected-index equality transports the supplied saved Family output and its original comparison. -/
private def outputAtOwner {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    (frame : Progressive.Power.Frame.Preparation.Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks)
    (source : GeometricApproximation) (selection : frame.localization.RootSelection source)
    {target : Fin degree.value} (same : Power.Localization.ownerIndex selection = target)
    (output : {value : GeometricApproximation // value = (frame.root roots target).geometric}) :
    Equivalence.NamedEquivalent source.toApproximation.toNamed output.val.toApproximation.toNamed :=
  let actual : {value : GeometricApproximation // value =
      (frame.root roots (Power.Localization.ownerIndex selection)).geometric} :=
    ⟨output.val, output.property.trans (congrArg (fun index => (frame.root roots index).geometric) same.symm)⟩
  frame.selection_output_equivalent roots source selection actual

/-- Compare a saved first-root product to its actual saved output under the internally derived loop action.

The existing RootSelection supplies its retained operational comparison.
Only its scalar selected index is transported to the same retained loop
permutation. The actual selection and output remain the comparison parents.
-/
def output_action (prepared : Frames degree degreeTwo) (path : Frames.Path prepared)
    (phase : Frames.PhasePreparation prepared path) (roots : Frames.Path.Roots path)
    (factor : {value : GeometricApproximation // value = phase.phase.selected.geometric})
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1)
    (products : Products prepared factor.val) (edgeProducts : Frames.Path.Roots.Products roots factor.val)
    (index : Fin degree.value) :
    Equivalence.NamedEquivalent
      ((products.first.canonical.get index).product.val.toApproximation.toNamed)
      ((products.first.canonical.get (phase.permutation.forward index)).output.val.toApproximation.toNamed) :=
  outputAtOwner prepared.first.canonical prepared.first.roots
    (products.first.canonical.get index).product.val (products.first.canonical.selection index)
    (action prepared path phase roots factor unit products edgeProducts index)
    (products.first.canonical.get (phase.permutation.forward index)).output

/-- Actual operational comparisons for every original first-root index under the same retained loop permutation. -/
@[expose] def OutputActions (prepared : Frames degree degreeTwo) (path : Frames.Path prepared)
    (phase : Frames.PhasePreparation prepared path) (factor : GeometricApproximation)
    (products : Products prepared factor) :=
  Vector.DependentVector (fun index : Fin degree.value => Equivalence.NamedEquivalent
    ((products.first.canonical.get index).product.val.toApproximation.toNamed)
    ((products.first.canonical.get (phase.permutation.forward index)).output.val.toApproximation.toNamed))

/-- Retain each actual first-product comparison once using the same saved selections and Family outputs. -/
def prepareOutputActions (prepared : Frames degree degreeTwo) (path : Frames.Path prepared)
    (phase : Frames.PhasePreparation prepared path) (roots : Frames.Path.Roots path)
    (factor : {value : GeometricApproximation // value = phase.phase.selected.geometric})
    (unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1)
    (products : Products prepared factor.val) (edgeProducts : Frames.Path.Roots.Products roots factor.val) :
    OutputActions prepared path phase factor.val products :=
  Vector.DependentVector.ofFn
    (output_action prepared path phase roots factor unit products edgeProducts)

/-- A retained vertex transport preserves the actual saved canonical output at every original degree index. -/
private theorem cast_vertex_output {first last : UnitVertex} (same : first = last)
    (entry : UnitVertex.Prepared first degree degreeTwo) (products : UnitVertex.Prepared.Products entry factor)
    (index : Fin degree.value) :
    ((UnitVertex.Prepared.Products.castVertex same entry products).canonical.get index).output.val =
      (products.canonical.get index).output.val := by
  cases same
  rfl

/-- The exact-unit view reads the same original saved first output at its original root index. -/
theorem firstAtOne_output (products : Products prepared factor) (index : Fin degree.value) :
    (products.firstAtOne.canonical.get index).output.val = (products.first.canonical.get index).output.val :=
  cast_vertex_output
    (Frames.first_vertex_one (degree := degree) (degreeTwo := degreeTwo)) prepared.first products.first index

end Products

namespace Frames.PhasePreparation

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {prepared : Frames degree degreeTwo} {path : Frames.Path prepared}

/-- The actual selected-root stages, vertex and edge products, and retained first-output comparisons.

The original selected root certificate is an actual stored value. Its same
tail and factor feed every original vertex and edge product, while each
operational comparison reads the saved first product and target output.
-/
@[expose] def Programs (phase : Frames.PhasePreparation prepared path) (roots : Frames.Path.Roots path) : Type 2 :=
  (program : CoherentRoot.CertifiedName phase.phase.selected.2.val) ×
  (values : Power.Unit.Nonidentity.Values phase.phase.selected program) ×
  (Provenance.Power.PowerIdentity
    (CoherentNamed.ofApproximation values.factor.val.toApproximation) degree.value 1 ×
    (products : Loop.Products prepared values.factor.val) ×
    (Frames.Path.Roots.Products roots values.factor.val ×
      Loop.Products.OutputActions prepared path phase values.factor.val products))

namespace Programs

variable {phase : Frames.PhasePreparation prepared path} {roots : Frames.Path.Roots path}

/-- The same actual selected-root certificate retained before its tail and factor were prepared. -/
@[expose] def program (result : Programs phase roots) := result.1

/-- The actual retained tail, raw name, division-safe value and factor of the same selected root. -/
@[expose] def values (result : Programs phase roots) := result.2.1

/-- The original power equation of that same saved factor. -/
@[expose] def unit (result : Programs phase roots) := result.2.2.1

/-- The original source-occurrence product spine with the same saved first and terminal entry. -/
@[expose] def products (result : Programs phase roots) := result.2.2.2.1

/-- The products of the same saved edge-root and Assignment spine. -/
@[expose] def edgeProducts (result : Programs phase roots) := result.2.2.2.2.1

/-- The materialized original first-product comparisons without invoking any producer. -/
@[expose] def actions (result : Programs phase roots) := result.2.2.2.2.2

end Programs

/-- The actual retained owner family prepares the same selected-root stages across its original type identity. -/
private def valuesAtFamily
    (family : Owner.Family.Basic.OwnerFamily (rootPolynomial 1 degree) degree.value) :
    {original : Owner.Family.Basic.OwnerFamily (rootPolynomial 1 degree) degree.value} →
      family = original → (selected : Power.Unit.Nonidentity degree original) →
      (program : CoherentRoot.CertifiedName selected.2.val) → Power.Unit.Nonidentity.Values selected program
  | _, rfl, selected, program => Power.Unit.Nonidentity.prepareValues (family := family) selected program

/-- The same saved selected-root stages use the retained actual family in their original factor equation. -/
private def equationAtFamily
    (family : Owner.Family.Basic.OwnerFamily (rootPolynomial 1 degree) degree.value) :
    {original : Owner.Family.Basic.OwnerFamily (rootPolynomial 1 degree) degree.value} →
      family = original → (selected : Power.Unit.Nonidentity degree original) →
      (program : CoherentRoot.CertifiedName selected.2.val) →
      (values : Power.Unit.Nonidentity.Values selected program) →
      Provenance.Power.PowerIdentity
        (CoherentNamed.ofApproximation values.factor.val.toApproximation) degree.value 1
  | _, rfl, _, _, values => Power.Unit.Nonidentity.Values.geometricEquation (family := family) values

/-- Prepare the original selected track certificate using its same actual retained owner ambient. -/
private def programAtFamily
    (family : Owner.Family.Basic.OwnerFamily (rootPolynomial 1 degree) degree.value) :
    {original : Owner.Family.Basic.OwnerFamily (rootPolynomial 1 degree) degree.value} →
      family = original → (selected : Power.Unit.Nonidentity degree original) →
      CoherentRoot.CertifiedName selected.2.val
  | _, rfl, selected =>
    let polynomial := rootPolynomial 1 degree
    let ambient := (family.owner selected.1).box
    let track := selected.2.val
    CoherentRoot.certifiedName (polynomial := polynomial) (ambient := ambient) track
      (Eq.mpr (congrArg (fun count : Nat => 0 < count) (rootPolynomial_degree 1 degree)) degree.positive)

/-- Materialize the original selected track certificate once using its retained actual owner family. -/
def prepareProgram (phase : Frames.PhasePreparation prepared path) :
    CoherentRoot.CertifiedName phase.phase.selected.2.val :=
  let family := phase.family
  programAtFamily family.val family.property phase.phase.selected

/-- Prepare the original selected-root factor and all same-parent products and operational output comparisons once.

The root certificate may be supplied or prepared once by the default. The
pre-phase edge roots are supplied caches. The internally prepared phase
supplies the same identity and loop action;
no action certificate or cross-ambient default root is accepted.
-/
def preparePrograms (phase : Frames.PhasePreparation prepared path) (roots : Frames.Path.Roots path)
    (program : CoherentRoot.CertifiedName phase.phase.selected.2.val := prepareProgram phase) : Programs phase roots :=
  let family := phase.family
  let values := valuesAtFamily family.val family.property phase.phase.selected program
  let factor := values.factor
  let unit := equationAtFamily family.val family.property phase.phase.selected program values
  let products := Loop.prepareProducts prepared factor.val unit
  let edgeProducts := Frames.Path.Roots.prepareProducts degree degreeTwo prepared path roots factor.val unit
  let actions := Loop.Products.prepareOutputActions prepared path phase roots factor unit products edgeProducts
  ⟨program, values, ⟨unit, products, edgeProducts, actions⟩⟩

namespace Programs

variable {phase : Frames.PhasePreparation prepared path} {roots : Frames.Path.Roots path}

/-- Read the same common geometric factor supplied to every retained product. -/
@[expose] def factor (result : Programs phase roots) :
    {value : GeometricApproximation // value = phase.phase.selected.geometric} := result.values.factor

-- Retained scalar reading types do not reduce the concrete circuit-start coordinates.
attribute [local irreducible] Chain.unitCircuitChain Vertex.unitCircuitVertex Point.unitCircuitPoint
  Subdivision.unitCircuitStepCount

/-- Read the named channel of the same actual saved first-root output.

Only the existing geometric output is viewed as a coherent name. The
original saved samples and approximation data remain its executable source.
-/
@[expose] def reading (prepared : Frames degree degreeTwo) (path : Frames.Path prepared)
    (phase : Frames.PhasePreparation prepared path) (roots : Frames.Path.Roots path)
    (programs : Programs phase roots) (index : Fin degree.value) : CoherentNamed :=
  CoherentNamed.ofApproximation (programs.products.first.canonical.get index).output.val.toApproximation

/-- Original retained root and factor readings compare through their actual supplied sample product. -/
private def productReading (source factor target : CoherentNamed)
    (sourceOutput factorOutput productOutput targetOutput : GeometricApproximation)
    (sourceEq : Equivalence.NamedEquivalent source.name sourceOutput.toApproximation.toNamed)
    (factorEq : Equivalence.NamedEquivalent factor.name factorOutput.toApproximation.toNamed)
    (targetEq : Equivalence.NamedEquivalent target.name targetOutput.toApproximation.toNamed)
    (samples : ∀ stage, productOutput.sample stage = sourceOutput.sample stage * factorOutput.sample stage)
    (action : Equivalence.NamedEquivalent productOutput.toApproximation.toNamed targetOutput.toApproximation.toNamed) :
    Equivalence.NamedEquivalent target.name (CoherentNamed.mul source factor).name :=
  targetEq.trans (action.symm.trans
    (Geometric.Coherent.Comparison.mul_agreesWith source factor sourceOutput factorOutput productOutput
      sourceEq factorEq samples).symm)

/-- The retained product/output vector supplies a named forward reading over actual canonical cache values. -/
private def firstReadingForward {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    (frame : Progressive.Power.Frame.Preparation.Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) (factor : GeometricApproximation)
    (products : Progressive.Power.Frame.Preparation.Prepared.Products frame roots factor)
    (permutation : Fin.Bijection degree.value degree.value) (phase : CoherentNamed)
    (factorEq : Equivalence.NamedEquivalent phase.name factor.toApproximation.toNamed)
    (index : Fin degree.value)
    (action : Equivalence.NamedEquivalent ((products.get index).product.val.toApproximation.toNamed)
      ((products.get (permutation.forward index)).output.val.toApproximation.toNamed)) :
    Equivalence.NamedEquivalent
      (CoherentNamed.ofApproximation (products.get (permutation.forward index)).output.val.toApproximation).name
      (CoherentNamed.mul
        (CoherentNamed.ofApproximation (products.get index).output.val.toApproximation) phase).name :=
  productReading (CoherentNamed.ofApproximation (products.get index).output.val.toApproximation) phase
    (CoherentNamed.ofApproximation (products.get (permutation.forward index)).output.val.toApproximation)
    (products.get index).output.val factor (products.get index).product.val
    (products.get (permutation.forward index)).output.val
    (Equivalence.NamedEquivalent.refl _) factorEq (Equivalence.NamedEquivalent.refl _)
    (fun stage => (congrArg (fun actual : GeometricApproximation => actual.sample stage)
      (products.get index).product.property).trans
        (GeometricApproximation.mul_sample (products.get index).output.val factor stage))
    action

/-- Read one original scalar product/output comparison from the actual retained finite vector. -/
private def scalarAction (prepared : Frames degree degreeTwo) (path : Frames.Path prepared)
    (phase : Frames.PhasePreparation prepared path) (roots : Frames.Path.Roots path)
    (programs : Programs phase roots) (index : Fin degree.value) :
    Equivalence.NamedEquivalent ((programs.products.first.canonical.get index).product.val.toApproximation.toNamed)
      ((programs.products.first.canonical.get (phase.permutation.forward index)).output.val.toApproximation.toNamed) :=
  Vector.DependentVector.get (size := degree.value) programs.actions index

/-- One retained loop step multiplies the actual saved root value by the same actual saved phase value.

The original whole-loop action supplies its saved product/output comparison.
The existing multiplication bridge consumes the retained root and factor
channels with their exact synchronized samples; no phase-power matching or
three-sheet assumption is supplied.
-/
def reading_forward (prepared : Frames degree degreeTwo) (path : Frames.Path prepared)
    (phase : Frames.PhasePreparation prepared path) (roots : Frames.Path.Roots path)
    (programs : Programs phase roots) (index : Fin degree.value) :
    Equivalence.NamedEquivalent (reading prepared path phase roots programs (phase.permutation.forward index)).name
      (CoherentNamed.mul (reading prepared path phase roots programs index) programs.values.value.val).name :=
  firstReadingForward (degree := degree) (degreeTwo := degreeTwo)
    prepared.first.canonical prepared.first.roots programs.factor.val
    programs.products.first.canonical phase.permutation programs.values.value.val
    programs.values.factor_equivalent.symm index
    (scalarAction prepared path phase roots programs index)

end Programs

end Frames.PhasePreparation

set_option genInjectivity false in
/-- The actual saved circuit stages and their same complete first-root product action.

The pre-phase frames and edge roots precede one identity, loop permutation
and original selected phase. Its same root certificate, factor, products
and operational output comparisons are retained in their original parents.
-/
structure Prepared (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) : Type 2 where
  /-- The same saved source-occurrence frame preparations. -/
  frames : Frames degree degreeTwo
  /-- The actual path assembled from the same original retained edge fold. -/
  path : Frames.Path frames
  /-- The materialized root certificates and Assignments of those same saved edges. -/
  roots : Frames.Path.Roots path
  /-- The retained identity, actual loop permutation, owner family and selected phase. -/
  phase : Frames.PhasePreparation frames path
  /-- The same selected-root program, factor and actual vertex/edge products and comparisons. -/
  programs : Frames.PhasePreparation.Programs phase roots

/-- The original ordered edge phase values of one retained complete circuit. -/
@[expose] def Prepared.Phases {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (actual : Prepared degree degreeTwo) : Type 2 := Frames.Path.Phases actual.path

/-- Complete the original circuit stages and retain their same ordered edge phases. -/
private def prepareFromFramesWithPhases (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (frames : Frames degree degreeTwo) : (actual : Prepared degree degreeTwo) × Prepared.Phases actual :=
  let retained := Frames.preparePathWithPhases frames
  let path := retained.1
  let roots := Frames.Path.prepareRoots degree degreeTwo frames path
  let phase := Frames.preparePhaseLoop frames path
  let programs := Frames.PhasePreparation.preparePrograms phase roots
  let actual : Prepared degree degreeTwo := ⟨frames, path, roots, phase, programs⟩
  ⟨actual, retained.2⟩

/-- The edge and phase spine of a complete circuit comes from its original chain preparation. -/
@[expose] def Prepared.Phases.FromPreparation {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (actual : Prepared degree degreeTwo) (phases : actual.Phases) : Prop :=
  Frames.Path.Phases.FromPreparation actual.path phases

/-- Complete the saved frames while retaining their same producer-aligned edge and phase spine. -/
private theorem prepareFromFramesWithPhases_fromPreparation (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (frames : Frames degree degreeTwo) :
    let retained := prepareFromFramesWithPhases degree degreeTwo frames
    Prepared.Phases.FromPreparation retained.1 retained.2 := by
  change Frames.Path.Phases.FromPreparation (Frames.preparePathWithPhases frames).1
    (Frames.preparePathWithPhases frames).2
  exact Frames.preparePathWithPhases_fromPreparation frames

/-- Prepare the complete original circuit and its actual saved first-root product comparisons once.

Every ordered source occurrence and stationary join is retained. The final
endpoint reuses the saved first preparation and products. The actual loop
selects its own phase; no action equation or topology certificate is supplied.
-/
def prepareWithPhases (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) :
    (actual : Prepared degree degreeTwo) × Prepared.Phases actual :=
  let frames := prepareFrames degree degreeTwo
  prepareFromFramesWithPhases degree degreeTwo frames

/-- Prepare the original complete circuit using its original frame and path stages. -/
def prepare (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) : Prepared degree degreeTwo :=
  (prepareWithPhases degree degreeTwo).1

/-- The phase-producing operation retains the exact standalone complete circuit. -/
theorem prepareWithPhases_prepared (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) :
    (prepareWithPhases degree degreeTwo).1 = prepare degree degreeTwo := (rfl)

/-- The actual complete circuit retains its exact original chain edge and phase pair. -/
theorem prepareWithPhases_fromPreparation (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) :
    let retained := prepareWithPhases degree degreeTwo
    Prepared.Phases.FromPreparation retained.1 retained.2 :=
  prepareFromFramesWithPhases_fromPreparation degree degreeTwo (prepareFrames degree degreeTwo)

namespace Prepared

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}

/-- Read the same materialized first-product comparison vector at its original finite root indices. -/
@[expose] def actions (result : Prepared degree degreeTwo) :
    Products.OutputActions result.frames result.path result.phase result.programs.factor.val result.programs.products :=
  result.programs.actions

/-- Read the named channel of the same actual saved first-root output. -/
@[expose] def reading (result : Prepared degree degreeTwo) (index : Fin degree.value) : CoherentNamed :=
  Frames.PhasePreparation.Programs.reading result.frames result.path result.phase result.roots result.programs index

/-- The saved loop action compares its same original first-root channel after multiplication by its actual phase. -/
def reading_forward (result : Prepared degree degreeTwo) (index : Fin degree.value) :
    Equivalence.NamedEquivalent (result.reading (result.phase.permutation.forward index)).name
      (CoherentNamed.mul (result.reading index) result.programs.values.value.val).name :=
  Frames.PhasePreparation.Programs.reading_forward
    result.frames result.path result.phase result.roots result.programs index

set_option genInjectivity false in
/-- One original bounded source occurrence, saved prefix labels and cached robust outputs.

The occurrence is bounded by the same retained frame count. One prefix
of the actual edge paths and its degree-indexed labels are materialized
before the output callbacks. Every output is the original stored robust
root at that label and carries the displayed source power equation.
-/
structure SourceOutputs (actual : Prepared degree degreeTwo)
    (parameter : Data.Gaussian.Basic.Canonical) : Type 2 where
  /-- The bounded original source occurrence and its displayed parameter equality. -/
  halfData : {index : Fin actual.frames.count.val // (actual.frames.vertex index).value = parameter}
  /-- The saved edge-prefix value with its original endpoint frames and prefix identity. -/
  sourcePrefixData : {value : ChamberPath
      (UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries actual.frames.last).frame.val
      (actual.frames.chainEntry halfData.val).frame.val //
    value = UnitChain.EdgeEntries.sourcePrefix actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges (actual.frames.chainIndex halfData.val)}
  /-- The retained degree labels reached by the actual saved prefix. -/
  labelsData : {value : Vector.DependentVector (fun _ : Fin degree.value => Fin degree.value) // ∀ index,
    value.get index = (actual.frames.chainEntry halfData.val).degreeIndex
      (sourcePrefixData.val.finalIndex
        (Fin.cast (UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
          actual.frames.last).frame_degree.symm index))}
  /-- The cached robust outputs and their operational source power equations. -/
  readings : Vector.DependentVector (fun index : Fin degree.value =>
    (output : {value : GeometricApproximation // value =
      ((actual.frames.get halfData.val).robustRoots.get (labelsData.val.get index)).output.val}) ×
      Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation output.val.toApproximation)
        degree.value parameter)

/-- Materialize the actual bounded prefix labels and read their same retained robust root outputs once.

The original frame and edge banks supply every value. Only the bounded
source occurrence and saved-path prefix are read before the finite label
vector; no circuit, frame, root certificate or query is prepared again.
-/
def prepareSourceOutputs (actual : Prepared degree degreeTwo) {parameter : Data.Gaussian.Basic.Canonical}
    (half : {index : Fin actual.frames.count.val // (actual.frames.vertex index).value = parameter}) :
    SourceOutputs actual parameter := by
  let middle := actual.frames.get half.val
  let source := UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries actual.frames.last
  let target := actual.frames.chainEntry half.val
  let sourcePrefix := UnitChain.EdgeEntries.sourcePrefix
    actual.frames.chain.val actual.frames.chainEntries actual.frames.last
    actual.path.1.edges (actual.frames.chainIndex half.val)
  let labels := Vector.DependentVector.ofFn fun index : Fin degree.value =>
    target.degreeIndex (sourcePrefix.finalIndex (Fin.cast source.frame_degree.symm index))
  have labelsRead (index : Fin degree.value) : labels.get index =
      target.degreeIndex (sourcePrefix.finalIndex (Fin.cast source.frame_degree.symm index)) :=
    Vector.DependentVector.ofFn_get _ index
  let readings : Vector.DependentVector (fun index : Fin degree.value =>
      (output : {value : GeometricApproximation // value =
        (middle.robustRoots.get (labels.get index)).output.val}) ×
        Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation output.val.toApproximation)
          degree.value parameter) := Vector.DependentVector.ofFn fun index : Fin degree.value =>
    let root := middle.robustRoots.get (labels.get index)
    let output := root.output
    let equation := root.program.power_identity.transport
      (root.program.geometric_agreesWith output.val (fun stage =>
        congrArg (fun value : GeometricApproximation => value.sample stage) output.property)).symm
    let negative := Eq.mp (congrArg (fun parameter : Data.Gaussian.Basic.Canonical =>
      Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation output.val.toApproximation)
        degree.value parameter) half.property) equation
    ⟨⟨output.val, rfl⟩, negative⟩
  exact ⟨half, ⟨sourcePrefix, rfl⟩, ⟨labels, labelsRead⟩, readings⟩

namespace SourceOutputs

variable {actual : Prepared degree degreeTwo} {parameter : Data.Gaussian.Basic.Canonical}

/-- Read the bounded original source occurrence. -/
@[expose] def occurrence (outputs : SourceOutputs actual parameter) : Fin actual.frames.count.val :=
  outputs.halfData.val

/-- The selected occurrence belongs to the actual retained displayed parameter frame. -/
theorem parameter_read (outputs : SourceOutputs actual parameter) :
    (actual.frames.vertex outputs.occurrence).value = parameter :=
  outputs.halfData.property

/-- Read the same saved edge-prefix value with its actual original endpoint frames. -/
@[expose] def sourcePrefix (outputs : SourceOutputs actual parameter) : ChamberPath
    (UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries actual.frames.last).frame.val
    (actual.frames.chainEntry outputs.occurrence).frame.val := outputs.sourcePrefixData.val

/-- Read the retained degree label reached by the actual saved prefix. -/
@[expose] def label (outputs : SourceOutputs actual parameter) (index : Fin degree.value) : Fin degree.value :=
  outputs.labelsData.val.get index

/-- The stored source label is the actual saved prefix action with its original degree casts. -/
theorem prefix_label (outputs : SourceOutputs actual parameter) (index : Fin degree.value) :
    outputs.label index = (actual.frames.chainEntry outputs.occurrence).degreeIndex
      (outputs.sourcePrefix.finalIndex
        (Fin.cast (UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries
          actual.frames.last).frame_degree.symm index)) :=
  outputs.labelsData.property index

/-- The saved source label is selected by the original bounded canonical unit-chain prefix.

Both paths retain their original source and selected-source frames. The
comparison consumes the same saved-prefix identity and the pointwise
invariants of its actual edge entries; it does not replace a root query.
-/
theorem canonical_prefix_label (outputs : SourceOutputs actual parameter) (index : Fin degree.value) :
    let source := UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries actual.frames.last
    let target := actual.frames.chainEntry outputs.occurrence
    let original := actual.frames.chain.val.sourcePrefix (actual.frames.chainIndex outputs.occurrence)
    outputs.label index =
      Fin.cast ((congrArg ChamberFrame.degree target.frame.property).symm.trans target.frame_degree)
        (original.toPath.finalIndex
          (Fin.cast (congrArg ChamberFrame.degree source.frame.property)
            (Fin.cast source.frame_degree.symm index))) := by
  let source := UnitChain.startPreparation actual.frames.chain.val actual.frames.chainEntries actual.frames.last
  let target := actual.frames.chainEntry outputs.occurrence
  let sourceIndex := Fin.cast source.frame_degree.symm index
  apply Fin.ext
  have retained := congrArg (fun path : ChamberPath source.frame.val target.frame.val =>
    (path.finalIndex sourceIndex).val) outputs.sourcePrefixData.property
  have original := congrArg Fin.val
    (UnitChain.EdgeEntries.sourcePrefix_finalIndex actual.frames.chain.val actual.frames.chainEntries actual.frames.last
      actual.path.1.edges (actual.frames.chainIndex outputs.occurrence) sourceIndex)
  exact (congrArg Fin.val (outputs.prefix_label index)).trans (retained.trans original)

/-- Read the same original cached robust output at the prefix-selected source label. -/
@[expose] def get (outputs : SourceOutputs actual parameter) (index : Fin degree.value) : GeometricApproximation :=
  (outputs.readings.get index).1.val

/-- The source output is the original robust-root output of the same whole saved frame entry. -/
theorem get_eq (outputs : SourceOutputs actual parameter) (index : Fin degree.value) :
    outputs.get index =
      ((actual.frames.get outputs.occurrence).robustRoots.get (outputs.label index)).output.val :=
  (outputs.readings.get index).1.property

/-- Every saved source reading has its original robust-box quadrance floor.

The same retained CertifiedName, output and initial-track identity pay
this bound at every observation stage. No endpoint power equation or
arithmetic mean is used to manufacture input apartness.
-/
theorem sample_lower (outputs : SourceOutputs actual parameter) (index : Fin degree.value) (stage : Nat) :
    (1 / 4 : Rat.Fraction.Rational) ≤ Data.Gaussian.Norm.Basic.normSq ((outputs.get index).sample stage) := by
  let vertex := actual.frames.vertex outputs.occurrence
  let entry := (actual.frames.get outputs.occurrence).robustRoots.get (outputs.label index)
  have sampleRead : (outputs.get index).sample stage = entry.program.approximation.sample stage :=
    (congrArg (fun value : GeometricApproximation => value.sample stage) (outputs.get_eq index)).trans
      (congrArg (fun value : GeometricApproximation => value.sample stage) entry.output.property)
  have initialInside := Eq.mpr (congrArg entry.owned.2.val.initial.box.Contains sampleRead)
    (entry.program.sample_initial_inside stage)
  have inside := Eq.mp (congrArg (fun box : Geometry.Rational.Box =>
    box.Contains ((outputs.get index).sample stage))
      (Progressive.Power.Unit.Frame.Preparation.OwnerTrack.initial_box_original entry.owned)) initialInside
  have lower := Power.Unit.Segment.Clearance.unitRobustSegment_coordinate_lower
    (Data.Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo
    (outputs.label index) inside inside (time := 0) ⟨by decide, by decide⟩
  exact lower.trans_eq (congrArg Data.Gaussian.Norm.Basic.normSq (Geometry.Rational.Affine.line_zero _ _))

/-- The same saved source program has original whole-process apartness at that quadrance floor. -/
def apart (outputs : SourceOutputs actual parameter) (index : Fin degree.value) :=
  (outputs.get index).possibleApart (1 / 4) (by decide) (outputs.sample_lower index)

/-- Every original prefix-selected robust observation pays its displayed source power residual.

Both the complete stored output and its parameter source are read from
the same retained occurrence. No finite observation is declared an exact
root, and no additional comparison request is needed for this bound.
-/
theorem sample_power_residual_le (outputs : SourceOutputs actual parameter) (index : Fin degree.value)
    (stage : Nat) :
    Data.Gaussian.Norm.Basic.normSq ((outputs.get index).sample stage ^ degree.value - parameter) ≤
      (1 / 32 : Rat.Fraction.Rational) := by
  let entry := (actual.frames.get outputs.occurrence).robustRoots.get (outputs.label index)
  have original := entry.sample_power_residual_le stage
  have sampleRead : (outputs.get index).sample stage = entry.output.val.sample stage :=
    congrArg (fun value : GeometricApproximation => value.sample stage) (outputs.get_eq index)
  have sameSample := Eq.mpr (congrArg (fun value : Data.Gaussian.Basic.Canonical =>
    Data.Gaussian.Norm.Basic.normSq
      (value ^ degree.value - (actual.frames.vertex outputs.occurrence).value) ≤
        (1 / 32 : Rat.Fraction.Rational)) sampleRead) original
  exact Eq.mp (congrArg (fun value : Data.Gaussian.Basic.Canonical =>
    Data.Gaussian.Norm.Basic.normSq ((outputs.get index).sample stage ^ degree.value - value) ≤
      (1 / 32 : Rat.Fraction.Rational)) outputs.parameter_read) sameSample

/-- Read the saved operational power equation of that same source output. -/
def equation (outputs : SourceOutputs actual parameter) (index : Fin degree.value) :
    Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation (outputs.get index).toApproximation)
      degree.value parameter :=
  (outputs.readings.get index).2

/-- The actual bounded prefix and its original suffix are the same whole retained fold path. -/
theorem prefix_split (outputs : SourceOutputs actual parameter) :
    outputs.sourcePrefix.append (UnitChain.EdgeEntries.suffix actual.frames.chain.val actual.frames.chainEntries
      actual.frames.last actual.path.1.edges (actual.frames.chainIndex outputs.occurrence)) = actual.path.1.path :=
  (congrArg (fun sourcePrefix => sourcePrefix.append (UnitChain.EdgeEntries.suffix actual.frames.chain.val
    actual.frames.chainEntries actual.frames.last actual.path.1.edges
      (actual.frames.chainIndex outputs.occurrence))) outputs.sourcePrefixData.property).trans
    ((UnitChain.EdgeEntries.sourcePrefix_append_suffix actual.frames.chain.val actual.frames.chainEntries
      actual.frames.last actual.path.1.edges (actual.frames.chainIndex outputs.occurrence)).trans
        actual.path.1.path_eq.symm)

/-- The same two retained path pieces form the original loop after its endpoint-only closure. -/
theorem loop_split (outputs : SourceOutputs actual parameter) :
    HEq (outputs.sourcePrefix.append (UnitChain.EdgeEntries.suffix actual.frames.chain.val actual.frames.chainEntries
      actual.frames.last actual.path.1.edges (actual.frames.chainIndex outputs.occurrence))) actual.path.loop :=
  (heq_of_eq outputs.prefix_split).trans actual.path.loop_heq.symm

end SourceOutputs

end Prepared

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop

end
