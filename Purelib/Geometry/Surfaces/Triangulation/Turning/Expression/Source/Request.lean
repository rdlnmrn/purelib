module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source
public import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
import Purelib.Geometry.Surfaces.Triangulation.Realization
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Triangulation.Link.Preparation
import Purelib.Data.Vector.Basic

/-!
# Requested original corner-source readings

A supplied completed source reading retains its actual original expression.
Two chronological requests consume the same reading and preceding snapshot;
physical sources, preparations and paid quotients are never reconstructed.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Approximation.Gaussian.Observation.Source (Recording)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : FaceBank owner inputs}

set_option genInjectivity false in
/-- Two original request results retain the same completed source reading and its original expression equation.

The initial recording and both dependent successor results are the original
observation owners. Their snapshots, replies and refinement histories remain
stored once; the expression equation is erased provenance of that reading.
-/
structure Requests (halfUnit : CoherentNamed) (heads : Corner owner → CoherentNamed)
    (value : Expression realization) (reading : CoherentNamed) (first second : Request) where
  /-- The initial observation recording of the completed reading. -/
  initial : Recording reading.name.process reading.name.state
  /-- Provenance identifying the initial recording with `Recording.initial`. -/
  initial_eq : initial = Recording.initial reading.name.process reading.name.state
  /-- The first completed request transition from the initial recording. -/
  before : Recording.RequestResult initial first
  /-- The second completed request transition from the first transition's successor recording. -/
  after : Recording.RequestResult before.next second
  /-- Provenance identifying the retained reading with the original expression source reading. -/
  original : reading = sourceReading halfUnit heads value

/-- Execute both supplied requests on the actual completed expression reading, retaining each transition once. -/
def requests (halfUnit : CoherentNamed) (heads : Corner owner → CoherentNamed)
    (value : Expression realization) (reading : CoherentNamed)
    (original : reading = sourceReading halfUnit heads value) (first second : Request) :
    Requests halfUnit heads value reading first second :=
  let initial := Recording.initial reading.name.process reading.name.state
  let before := initial.prepareRequest first
  let after := before.next.prepareRequest second
  ⟨initial, rfl, before, after, original⟩

namespace Requests

variable {halfUnit : CoherentNamed} {heads : Corner owner → CoherentNamed}
  {value : Expression realization} {reading : CoherentNamed} {first second : Request}

/-- A requested vertex value retains the original link weight minus the same ordered normalized corner heads. -/
theorem vertex_eq {vertex : Fin vertexCount}
    (completed : Requests (realization := realization) halfUnit heads
      (Expression.vertexContribution (orders := orders) vertex) reading first second) :
    reading = CoherentNamed.add
      (Additive.Multiple.intMultiple (Expression.unitWeight (orders := orders) vertex) halfUnit)
      (CoherentNamed.neg (Additive.Sum.sumList ((orders vertex).corners.map heads))) :=
  completed.original.trans (Expression.Source.vertex_eq halfUnit heads vertex)

/-- Both actual replies pay their own original positive squared-error requests. -/
theorem accurate (completed : Requests halfUnit heads value reading first second) :
    completed.before.occurrence.reply.radiusSq < first.targetSq ∧
      completed.after.occurrence.reply.radiusSq < second.targetSq := by
  constructor
  · have paid := completed.before.occurrence.accurate
    rewrite [completed.before.questionEq] at paid
    exact paid
  · have paid := completed.after.occurrence.accurate
    rewrite [completed.after.questionEq] at paid
    exact paid

/-- The final occurrence list retains the same two completed transitions in execution order. -/
theorem occurrences (completed : Requests halfUnit heads value reading first second) :
    completed.after.next.occurrences =
      [completed.before.occurrence, completed.after.occurrence] := by
  have empty : completed.initial.occurrences = [] :=
    congrArg Recording.occurrences completed.initial_eq
  exact completed.after.occurrencesEq.trans
    ((congrArg (fun entries => entries ++ [completed.after.occurrence])
      completed.before.occurrencesEq).trans
      (congrArg (fun entries => (entries ++ [completed.before.occurrence]) ++
        [completed.after.occurrence]) empty))

/-- The final original snapshot records both supplied requests, including repeated or descending targets. -/
theorem path (completed : Requests halfUnit heads value reading first second) :
    completed.after.next.current.path = [first, second] := by
  have empty : completed.initial.current.path = [] :=
    congrArg (fun recording => recording.current.path) completed.initial_eq
  exact completed.after.pathEq.trans
    ((congrArg (fun entries => entries ++ [second]) completed.before.pathEq).trans
      (congrArg (fun entries => (entries ++ [first]) ++ [second]) empty))

/-- The first actual transition consumes this completed reading's original state. -/
theorem first_state (completed : Requests halfUnit heads value reading first second) :
    completed.before.snapshot.state = reading.name.process.refine reading.name.state
      first.targetSq first.positive := by
  have same := (congrArg (fun snapshot => snapshot.state) completed.before.snapshotEq).trans
    (completed.initial.current.request_state first)
  have initial : completed.initial.current.state = reading.name.state :=
    congrArg (fun recording => recording.current.state) completed.initial_eq
  exact same.trans (congrArg (fun state => reading.name.process.refine state
    first.targetSq first.positive) initial)

/-- The second actual transition consumes the exact first snapshot without replaying its request. -/
theorem second_state (completed : Requests halfUnit heads value reading first second) :
    completed.after.snapshot.state = reading.name.process.refine completed.before.snapshot.state
      second.targetSq second.positive := by
  exact ((congrArg (fun snapshot => snapshot.state) completed.after.snapshotEq).trans
    (completed.before.next.current.request_state second)).trans
      (congrArg (fun state => reading.name.process.refine state second.targetSq second.positive)
        (congrArg (fun snapshot => snapshot.state) completed.before.currentEq))

end Requests

end Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source

end
