module

import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Examples.Geometry.Sphere.ParallelHolonomy
import Purelib.Examples.Geometry.Sphere.ParallelHolonomy.Chart
import Purelib.Examples.Geometry.Sphere.ParallelHolonomy.Filling
import Purelib.Examples.Geometry.Sphere.StellarMesh.Period.Request
import Purelib.System.IO

/-!
# Sphere Gauss–Bonnet runtime regression

Verifies both the closed curved unit-sphere `StellarMesh.readRequested`
period reading (Euler characteristic 2) and the exact two-chart octant
parallel-transport holonomy comparisons (original and coordinate-refined).
-/

namespace TestPurelib.Geometry.SphereGaussBonnetMain

open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Examples.Geometry.Sphere
open Purelib.Examples.Geometry.Sphere.ParallelHolonomy
open Purelib.System.IO (println)

/-- Verify the closed curved unit sphere through `StellarMesh.readRequested`. -/
private def checkStellarMesh : IO Unit := do
  let supplied := StellarMesh.mesh 0
  let request := Observation.Request.ofPositive 1 (by decide +kernel)
  match StellarMesh.readRequested supplied 0 request with
  | .paid result =>
      let samples := result.reading.samples
      unless supplied.owner.eulerCharacteristic = 2 do
        throw (IO.userError "Sphere Euler characteristic changed")
      unless samples.smooth = 0 ∧ samples.corners = 0 do
        throw (IO.userError "Closed sphere has a nonzero exterior contribution")
      unless 0 < samples.area ∧ (samples.total - 2) ^ 2 < request.targetSq do
        throw (IO.userError "Closed sphere curvature missed its requested accuracy")
      println s!"StellarMesh sphere Euler {supplied.owner.eulerCharacteristic}, \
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

/-- Verify the exact two-chart parallel-transport holonomy comparison on the spherical octant. -/
private def checkHolonomy : IO Unit := do
  let result := Chart.compare 1 (by decide) 0
  let fields := Chart.fields
  let reading := result.2.1
  let comparison := result.2.2
  let count := -result.1.val.winding
  let endpoint := endpointWithCount reading count
  let left := (Name.Sampling.approximation nativeArea.name).sample comparison.leftIndex
  let right := (Name.Sampling.approximation endpoint.name).sample comparison.rightIndex
  let first := (fields.curves.get 0).point 0
  let last := (fields.curves.get 2).point 1
  let oppositeFirst := Chart.oppositeCurve.point 0
  let oppositeLast := Chart.oppositeCurve.point 1
  let oppositeBase := Chart.oppositePoint 1
  let distance := Basic.normSq (left - right)
  unless first == 1 && last == ⟨0, 1⟩ && @decide _ (Int.decEq count 0) &&
      oppositeFirst == -2 && oppositeLast == ⟨0, 2⟩ && oppositeBase == ⟨0, -1⟩ &&
      0 ≤ comparison.leftIndex && 0 ≤ comparison.rightIndex && distance < 4 do
    throw (IO.userError "Parallel holonomy: chart fields, crossings, floors, or squared bound failed")
  println s!"Parallel holonomy turns {count}, stages {comparison.leftIndex}/{comparison.rightIndex}, \
    squared error {distance.num}/{distance.den} < 4"

/-- Verify both original and coordinate-refined octant fillings against their common mixed-period endpoint. -/
private def checkMixedFillings : IO Unit := do
  let target : Rational := 1
  let saved := Chart.compareMixedWithFillings target (by decide) 1 2
  unless saved.original.rightIndex = saved.refined.rightIndex do
    throw (IO.userError "Mixed-filling endpoint stages differ")
  let endpoint := endpointWithCount saved.reading (-saved.walk.terminal.winding)
  let last := (Name.Sampling.approximation endpoint.name).sample saved.refined.rightIndex
  let refined := (Name.Sampling.approximation Chart.refinedArea.name).sample saved.refined.leftIndex
  let original := (Name.Sampling.approximation nativeArea.name).sample saved.original.leftIndex
  let originalError := Basic.normSq (original - last)
  let refinedError := Basic.normSq (refined - last)
  unless originalError < target do
    throw (IO.userError "Original filling squared error missed its target")
  unless refinedError < target do
    throw (IO.userError "Refined filling squared error missed its target")
  let stages := s!"{saved.original.leftIndex}/{saved.refined.leftIndex}/{saved.refined.rightIndex}"
  println s!"Mixed fillings winding {saved.walk.terminal.winding}, stages {stages}"

/-- Run all sphere Gauss–Bonnet regression checks or one selected mode. -/
public def run : List String → IO Unit
  | [] => do
      let stellar ← IO.asTask checkStellarMesh
      let holonomy ← IO.asTask checkHolonomy
      let mixed ← IO.asTask checkMixedFillings
      for task in [stellar, holonomy, mixed] do
        match task.get with
        | .ok () => pure ()
        | .error err => throw err
  | ["stellar-mesh"] => checkStellarMesh
  | ["holonomy"] => checkHolonomy
  | ["mixed-fillings"] => checkMixedFillings
  | _ => throw (IO.userError "Expected no arguments, or one of: stellar-mesh, holonomy, mixed-fillings")

end TestPurelib.Geometry.SphereGaussBonnetMain

/-- Execute the consolidated sphere Gauss–Bonnet runtime regression. -/
public def main (arguments : List String) : IO Unit :=
  TestPurelib.Geometry.SphereGaussBonnetMain.run arguments
