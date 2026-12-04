module

import Purelib.Examples.Geometry.Sphere.StellarMesh.Period.Request
meta import Purelib.Examples.Geometry.Sphere.StellarMesh.Period.Charts
import Purelib.System.IO

namespace TestPurelib.Geometry.SphereSharedRequest

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Examples.Geometry.Sphere.StellarMesh

/-- The original sphere receives one genuine stellar subdivision. -/
private def refined := mesh 1

/-- This actual refined sphere supplies both original programs to the shared automatic request. -/
private def requestRefined (request : Request) :=
  readRequested refined 0 request

/-- The new vertex uses the original representative sphere chart and its exact inverse. -/
private def newVertexRoundTrip : Bool :=
  let vertex : Fin (6 + 1) := 6
  let actual := refined.vertexImage vertex
  let common := (vertexProgram refined).common vertex
  let represented := common.position common.point
  decide (actual.t = represented.t ∧ actual.r = represented.r ∧ actual.s = represented.s)

#guard newVertexRoundTrip

/-- The refined sphere retains both directions of a genuinely crossed original hemisphere seam. -/
private def crossedSeamRoundTrip : Bool :=
  let indices := List.ofFn fun index : Fin refined.owner.internalEdges.length => index
  let crossed (index : Fin refined.owner.internalEdges.length) :=
    decide ((refined.seamChart index false).val < 4) != decide ((refined.seamChart index true).val < 4)
  match indices.find? crossed with
  | none => false
  | some edge =>
    let checked (reverse : Bool) :=
      let corner := refined.surface.incidence.corner (.interior edge reverse)
      let time : Rational := 1 / 3
      let source := refined.seamPoint edge reverse time
      let paired := refined.seamPoint edge (!reverse) (refined.clock corner time)
      let mapped := (seamChanges refined reverse edge).val.eval source
      decide (mapped.x = paired.x ∧ mapped.y = paired.y)
    checked false && checked true

#guard crossedSeamRoundTrip

/-- Run a generated triangulation of the original unit sphere through the shared reader.

The compiled regression checks the original signed readings and uses
the same squared-error request as the other whole-sphere reader.
-/
public def run (refinement : Nat) : IO Unit := do
  let supplied := mesh refinement
  let request := Request.ofPositive 1 (by decide +kernel)
  Purelib.System.IO.println "Preparing the shared original sphere request"
  match readRequested supplied 0 request with
  | .paid result =>
    let samples := result.reading.samples
    unless supplied.owner.eulerCharacteristic = 2 do
      throw (IO.userError "The original sphere Euler characteristic changed")
    unless samples.smooth = 0 ∧ samples.corners = 0 do
      throw (IO.userError "The closed sphere has a nonzero exterior contribution")
    unless 0 < samples.area ∧ (samples.total - 2) ^ 2 < request.targetSq do
      throw (IO.userError "The original sphere curvature missed its requested accuracy")
    Purelib.System.IO.println "The shared original sphere passed"
  | .face index _ =>
    throw (IO.userError s!"The original sphere has an unresolved face {index.val}")
  | .metric edge _ =>
    throw (IO.userError s!"The original sphere has an unresolved metric overlap {edge.val}")
  | .seam _ edge _ =>
    throw (IO.userError s!"The original sphere has an unresolved seam {edge.val}")
  | .missingCommonChart index =>
    throw (IO.userError s!"The original sphere has no common chart at a closed vertex {index.val}")
  | .vertex _ index _ =>
    throw (IO.userError s!"The original sphere has an unresolved closed vertex {index.val}")

end TestPurelib.Geometry.SphereSharedRequest
