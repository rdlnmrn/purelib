module

import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Examples.Geometry.Sphere.StellarMesh.Implicit.Period
import Purelib.Examples.Geometry.Sphere.StellarMesh.Period.Request
import Purelib.System.IO

/-!
# Purely rational sphere Gauss–Bonnet runtime regression

Verifies the closed curved unit sphere through the purely rational
`StellarMesh.readRequested` period reader (Euler characteristic 2) and its
exact rational `equationTotal` readback, without Cauchy-limit or
`CoherentNamed` approximation layers.
-/

namespace TestPurelib.Geometry.SphereGaussBonnetMain

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Examples.Geometry.Sphere
open Purelib.System.IO (println)

/-- Verify a purely rational closed curved unit sphere through `StellarMesh.readRequested`. -/
private def checkStellarMesh (refinement : Nat) : IO Unit := do
  let supplied := StellarMesh.mesh refinement
  let request := Request.ofPositive 1 (by decide +kernel)
  match StellarMesh.readRequested supplied 0 request with
  | .paid result =>
      let samples := result.reading.samples
      have _equationPaid := StellarMesh.equationTotal_paid result
      unless supplied.owner.eulerCharacteristic = 2 do
        throw (IO.userError "Sphere Euler characteristic changed")
      unless samples.smooth = 0 ∧ samples.corners = 0 do
        throw (IO.userError "Closed sphere has a nonzero exterior contribution")
      unless 0 < samples.area ∧ (samples.total - 2) ^ 2 < request.targetSq do
        throw (IO.userError "Closed sphere curvature missed its requested accuracy")
      println s!"StellarMesh sphere (refinement {refinement}) Euler {supplied.owner.eulerCharacteristic}, \
        total {samples.total.num}/{samples.total.den}"
  | .face index _ =>
      throw (IO.userError s!"Unresolved sphere face {index.val}")
  | .metric edge _ =>
      throw (IO.userError s!"Unresolved sphere metric overlap {edge.val}")
  | .seam _ edge _ =>
      throw (IO.userError s!"Unresolved sphere seam {edge.val}")
  | .missingCommonChart index =>
      throw (IO.userError s!"Missing common chart at closed sphere vertex {index.val}")
  | .vertex _ index _ =>
      throw (IO.userError s!"Unresolved closed sphere vertex {index.val}")

/-- Run the purely rational sphere Gauss–Bonnet regression checks. -/
public def run : List String → IO Unit
  | [] | ["stellar-mesh"] => checkStellarMesh 0
  | ["refined"] => checkStellarMesh 1
  | _ => throw (IO.userError "Expected no arguments, or one of: stellar-mesh, refined")

end TestPurelib.Geometry.SphereGaussBonnetMain

/-- Execute the purely rational sphere Gauss–Bonnet runtime regression. -/
public def main (arguments : List String) : IO Unit :=
  TestPurelib.Geometry.SphereGaussBonnetMain.run arguments
