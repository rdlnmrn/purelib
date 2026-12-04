module

import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.String.Parsing
import Purelib.Examples.Geometry.GraphStrip.MetricSelection
import Purelib.Examples.Geometry.GraphStrip.UnitSquare
import Purelib.Examples.Geometry.Sphere.ParallelHolonomy
import Purelib.Examples.Geometry.Sphere.ParallelHolonomy.Chart
import Purelib.Examples.Geometry.Sphere.StellarMesh.Period.Request
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodReader
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Metric
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation
import Purelib.System.IO

/-! # Gauss–Bonnet CLI for planar graph strips, closed sphere atlases, and parallel holonomy -/

namespace Purelib.Examples.Geometry.GraphStrip

open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Examples.Geometry.Sphere
open Purelib.Geometry.Surfaces.Atlas.GraphStrip (Slabs)
open Purelib.System.IO (println)

/-- Render an exact rational in its retained numerator and denominator. -/
private def display (value : Rational) : String := s!"{value.num}/{value.den}"

/-- Parse an optional natural-number argument with a supplied default. -/
private def readOptionalNat (label : String) (fallback : Nat) : List String → Except String Nat
  | [] => .ok fallback
  | [raw] =>
      match Purelib.Data.String.toNat? raw with
      | some value => .ok value
      | none => .error s!"Expected a natural-number {label}"
  | _ => .error s!"Expected at most one {label} argument"

/-- Identify the exact admission condition witnessed at an invalid point. -/
private def condition : Slabs.MetricObligation → String
  | .xxDenominator => "first diagonal denominator vanishes"
  | .xyDenominator => "mixed denominator vanishes"
  | .yyDenominator => "second diagonal denominator vanishes"
  | .first => "first diagonal coefficient is nonpositive"
  | .determinant => "determinant is nonpositive"

/-- Print the separate signed terms and their sum in Euclidean full turns. -/
private def printReading (curvature geodesic corner : Rational) (count : Int) : IO Unit := do
  println s!"Gaussian curvature in full turns {display curvature}"
  println s!"Smooth geodesic curvature in full turns {display geodesic}"
  println s!"Signed corners in full turns {display corner}"
  println s!"Signed sum in full turns {display (curvature + geodesic + corner)}"
  println s!"Euler characteristic {count}"

/-- Prepare the unit square and read the selected original metric on it. -/
private def runSquare (source : MetricSelection.Source) (depth : Nat) : IO Unit := do
  let .ready prepared := Slabs.prepare UnitSquare.strip [] 0
    | throw (IO.userError "The unit-square preparation did not certify the original region")
  let preset := source.selectedPreset
  println s!"Metric {source.describe}"
  match prepared.prepareMetric preset.metric depth with
  | .invalid witness =>
      throw (IO.userError s!"Invalid metric at ({display witness.point.x}, {display witness.point.y}) \
        where the {condition witness.obligation}")
  | .inconclusive report =>
      throw (IO.userError s!"Inconclusive metric preparation at depth {depth} with \
        {report.unresolved.length} unresolved cells")
  | .certified saved =>
      println s!"Metric admitted with first diagonal floor {display saved.firstLower} and determinant floor \
        {display saved.determinantLower}"
      let request := Observation.Request.ofPositive (1 / 16) (by decide +kernel)
      let count := prepared.slabs.triangulation.eulerCharacteristic
      let preparedEuler := prepared.preparePeriodEuler preset.metric saved request
      let reading := preparedEuler.2.read
      printReading reading.curvature reading.geodesic reading.corners count

/-- Read Gauss–Bonnet on the closed curved unit sphere via `StellarMesh.readRequested`. -/
private def runSphere (refinement : Nat) : IO Unit := do
  let supplied := StellarMesh.mesh refinement
  let request := Observation.Request.ofPositive 1 (by decide +kernel)
  println s!"Closed unit sphere (stellar refinement {refinement})"
  match StellarMesh.readRequested supplied 0 request with
  | .paid result =>
      let samples := result.reading.samples
      printReading samples.area samples.smooth samples.corners supplied.owner.eulerCharacteristic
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

/-- Compare covered octant curvature against the exact two-chart parallel-transport walk. -/
private def runHolonomy : IO Unit := do
  let result := ParallelHolonomy.Chart.compareExact 1 (by decide) 0
  let reading := result.2.1
  let comparison := result.2.2
  let count := -result.1.val.winding
  let endpoint := ParallelHolonomy.endpointWithCount reading count
  let left := (Name.Sampling.approximation ParallelHolonomy.nativeArea.name).sample comparison.leftIndex
  let right := (Name.Sampling.approximation endpoint.name).sample comparison.rightIndex
  let distance := Basic.normSq (left - right)
  println "Unit sphere octant parallel-transport holonomy"
  println s!"Signed complete turns {count}"
  println s!"Selected stages {comparison.leftIndex}, {comparison.rightIndex}"
  println s!"Covered area ({display left.re}, {display left.im})"
  println s!"Parallel endpoint ({display right.re}, {display right.im})"
  println s!"Squared difference {display distance} < 1"

/-- Dispatch subcommands: `square [depth]` (default), `sphere [refinement]`, `holonomy`. -/
public def dispatch (arguments : List String) : IO Unit := do
  match arguments with
  | "sphere" :: rest =>
      let refinement ← IO.ofExcept (readOptionalNat "refinement" 0 rest)
      runSphere refinement
  | "holonomy" :: [] =>
      runHolonomy
  | "holonomy" :: _ =>
      throw (IO.userError "Subcommand `holonomy` takes no extra arguments")
  | "square" :: rest =>
      let depth ← IO.ofExcept (readOptionalNat "preparation depth" 4 rest)
      match ← MetricSelection.resolve with
      | .error error => throw (IO.userError error.message)
      | .ok source => runSquare source depth
  | _ =>
      let depth ← IO.ofExcept (readOptionalNat "preparation depth" 4 arguments)
      match ← MetricSelection.resolve with
      | .error error => throw (IO.userError error.message)
      | .ok source => runSquare source depth

end Purelib.Examples.Geometry.GraphStrip

open Purelib.Examples.Geometry.GraphStrip in
/-- Run the Gauss–Bonnet CLI (`square [depth]`, `sphere [refinement]`, or `holonomy`). -/
public def main (arguments : List String) : IO Unit :=
  dispatch arguments
