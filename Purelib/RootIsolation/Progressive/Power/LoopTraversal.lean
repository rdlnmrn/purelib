module

public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Intervals
import Purelib.RootIsolation.Progressive.Power.Traversal
public import Purelib.RootIsolation.Progressive.Power.Traversal.ClockReadback
import Purelib.RootIsolation.Progressive.Power.LiftEdges
import Purelib.RootIsolation.Power.Unit.Circuit.Vertex

/-! # The normalized point traversal of the original saved circuit suffix -/

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Rational
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Unit.Circuit
open Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain (EdgeEntries)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Prepare the normalized point traversal of the supplied original suffix.

The complete phase tail, normalization, anchor and per-edge requests are
supplied values. The producer alignment transports to that same tail,
whose forward traversal keeps each original move, rebase and robust word.
-/
public def prepareToEndPointTraversal {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (actual : Prepared degree degreeTwo) (phases : actual.Phases)
    (aligned : Prepared.Phases.FromPreparation actual phases)
    {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : {value : ToEnd outputs // value = prepareToEnd actual outputs})
    (phaseTail : {value : cache.val.Phases // value = retainedToEndPhases actual phases outputs cache})
    (index : Fin degree.value) (normalization : NormalizedToEnd outputs cache.val index)
    (anchor : CoherentNamed) (requests : EdgeEntries.PointRequests cache.val.chain) :
    EdgeEntries.PointTraversal cache.val.chain cache.val.sources cache.val.target cache.val.saved.edges
      cache.val.roots phaseTail.val (outputs.label index) normalization.denominator.1
      normalization.denominator.2 anchor requests := by
  let suffix := cache.val
  let alignment := fun value : suffix.Phases =>
    EdgeEntries.Phases.FromPreparation suffix.chain suffix.sources suffix.target suffix.saved.edges value
  have tailAligned : alignment phaseTail.val :=
    Eq.mpr (congrArg alignment phaseTail.property)
      (retainedToEndPhases_fromPreparation actual phases outputs cache aligned)
  let word := suffix.chain.sourceVertices
  let finish : UnitVertex := Vertex.unitCircuitVertex .first degree degreeTwo 0
  let denominator := normalization.denominator
  exact EdgeEntries.preparePointTraversal suffix.chain suffix.sources suffix.target suffix.saved.edges suffix.roots
    phaseTail.val tailAligned (outputs.label index) denominator.1 denominator.2 anchor requests
    ⟨word, rfl⟩ ⟨finish, rfl⟩

/-- The original suffix phase tail and the point traversal that uses it. -/
@[expose] public def ToEndPointTraversal {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {actual : Prepared degree degreeTwo} {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) (index : Fin degree.value) (normalization : NormalizedToEnd outputs cache index)
    (anchor : CoherentNamed) (requests : EdgeEntries.PointRequests cache.chain) : Type 2 :=
  (phaseTail : cache.Phases) ×
    EdgeEntries.PointTraversal cache.chain cache.sources cache.target cache.saved.edges cache.roots
      phaseTail (outputs.label index) normalization.denominator.1 normalization.denominator.2 anchor requests

/-- Read the original phase tail once and use it to prepare the normalized point traversal. -/
public def prepareRetainedToEndPointTraversal {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (actual : Prepared degree degreeTwo) (phases : actual.Phases)
    (aligned : Prepared.Phases.FromPreparation actual phases)
    {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : {value : ToEnd outputs // value = prepareToEnd actual outputs})
    (index : Fin degree.value) (normalization : NormalizedToEnd outputs cache.val index)
    (anchor : CoherentNamed) (requests : EdgeEntries.PointRequests cache.val.chain) :
    ToEndPointTraversal outputs cache.val index normalization anchor requests :=
  let phaseTail := retainedToEndPhases actual phases outputs cache
  ⟨phaseTail, prepareToEndPointTraversal actual phases aligned outputs cache
    ⟨phaseTail, rfl⟩ index normalization anchor requests⟩

/-- The normalized point traversal reaches the original phase-selected terminal label.

The actual labels stored by the traversal agree with the same suffix
edge fold. Its terminal label is the one used in the normalization's
original denominator and at the start of the reversed suffix.
-/
public theorem toEnd_pointTraversal_label {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {actual : Prepared degree degreeTwo} {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) (phases : cache.Phases) (index : Fin degree.value)
    (normalization : NormalizedToEnd outputs cache index)
    (anchor : CoherentNamed) (requests : EdgeEntries.PointRequests cache.chain)
    (traversal : EdgeEntries.PointTraversal cache.chain cache.sources cache.target cache.saved.edges cache.roots
      phases (outputs.label index) normalization.denominator.1 normalization.denominator.2 anchor requests) :
    EdgeEntries.PointTraversal.finalLabel cache.chain cache.sources cache.target cache.saved.edges cache.roots
      phases (outputs.label index) normalization.denominator.1 normalization.denominator.2 anchor requests traversal =
        actual.phase.permutation.forward index :=
  Eq.trans (EdgeEntries.PointTraversal.finalLabel_eq_path cache.chain cache.sources cache.target cache.saved.edges
    cache.roots phases (outputs.label index) normalization.denominator.1 normalization.denominator.2 anchor requests
    traversal) (outputs.toEnd_edges_label cache index)

/-- Read the saved phase slot and its original forward clocks in reverse traversal order.

The reversed polygon ordinal first selects the actual phase-expanded
edge. The resulting move ordinal reads the same traversal's point word;
its original initial clock and both stationary phase slots are retained.
-/
public def reversedPhaseClockWord {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {actual : Prepared degree degreeTwo} {parameter : Canonical} (outputs : SourceOutputs actual parameter)
    (cache : ToEnd outputs) (phases : cache.Phases) (index : Fin degree.value)
    (normalization : NormalizedToEnd outputs cache index)
    (anchor : CoherentNamed) (requests : EdgeEntries.PointRequests cache.chain)
    (traversal : EdgeEntries.PointTraversal cache.chain cache.sources cache.target cache.saved.edges cache.roots
      phases (outputs.label index) normalization.denominator.1 normalization.denominator.2 anchor requests)
    (position : Fin (Polygon.Chain.edges
      (actual.frames.chain.val.sourceVertices.get (actual.frames.chainIndex outputs.occurrence)).value
      cache.chain.liftParameterVertices).length) : Fin 3 × List Subdivision.Endpoint :=
  let phase := cache.chain.liftParameterEdgePhase position.rev
  let move := Fin.cast (cache.chain.originalParameterEdges_length) phase.1
  let targets := EdgeEntries.PointTraversal.targetClocks cache.chain cache.sources cache.target cache.saved.edges
    cache.roots phases (outputs.label index) normalization.denominator.1 normalization.denominator.2 anchor requests
    traversal move
  ⟨phase.2, (Subdivision.Endpoint.first :: targets).reverse⟩

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs
