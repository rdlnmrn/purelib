module

import Purelib.Examples.Geometry.Paraboloid.Triangle.Period
import Purelib.Examples.Geometry.Paraboloid.Triangle.SourceArea
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Correction
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period.Boundary
import TestPurelib.Geometry.ImplicitInterpolant

namespace TestPurelib.Geometry.ParaboloidTrianglePeriodMain

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Surfaces.Implicit (PolynomialJet)
open Purelib.Geometry.Surfaces.Implicit.GaussMap.Census (Named)
open Purelib.Geometry.Surfaces.Implicit.Graph (Patch)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Examples.Geometry.Paraboloid
open Purelib.Geometry.Surfaces.Triangulation.Atlas

/-- The original diagonal trim pays both signed Euler comparisons with the exact induced metric. -/
private def read (request : Request) : Bool :=
  match Patch.inspect Triangle.equation Triangle.ambient 2 with
  | .certified patch _ =>
    let zero := Triangle.spatialCoordinate (Triangle.position (Triangle.trim.edge 1 (1 / 3)))
    match Triangle.readPeriod request with
    | .paid region _ result =>
      let observed := result.observation
      let grouped := Stellar.Triangle.readBoundary observed
      decide (Triangle.equation.eval zero = 0 ∧ patch.project zero = ⟨2 / 3, 1 / 3⟩ ∧
        region.triangles.mesh.triangulation.eulerCharacteristic = 1 ∧ 0 < observed.totals.area ∧
        observed.totals.smooth < 0 ∧ 0 < observed.totals.corners ∧ grouped.side 0 = 0 ∧
        grouped.side 1 < 0 ∧ grouped.side 2 = 0 ∧ (observed.total - 1) ^ 2 < request.targetSq)
    | _ => false
  | _ => false

/-- Check the exact quarter readings from both bounded inverse halves on the original paraboloid. -/
private def checkInverse : IO Unit := do
  let .admitted name same := Triangle.checkInterior
    | throw (IO.userError "the original paraboloid inverse census was unresolved")
  let continued := Named.Continuation.prepare (Triangle.interiorCensus name)
  let leaf := Triangle.interiorCensus_leaf name
  let cell := continued.target
  let fits := RayBox.refines_refl cell
  let jet := PolynomialJet.ofRanges (continued.sheet leaf).derivatives
  let grid := QuarterPeriod.Quadrature.build 1
  let request : Rational := 1 / 32
  let check (upper : Bool) : Bool :=
    let bounded := Named.TriangleRead.inspect continued leaf cell fits upper request 8
    match bounded.entry with
    | none => false
    | some saved =>
      let target := Named.TriangleRead.targetQuarter cell upper grid
      let prescribed := Named.TriangleRead.build continued leaf cell fits upper request
      let checked : {value : Rational // value = target} :=
        ⟨saved.val.sourceQuarter jet grid, Triangle.InverseTriangle.quarter_eq saved.val same jet grid⟩
      decide (checked.val = target ∧ checked.val = prescribed.sourceQuarter jet grid)
  unless check false && check true do
    throw (IO.userError "bounded paraboloid corrections changed an original inverse quarter reading")

end TestPurelib.Geometry.ParaboloidTrianglePeriodMain

/-- Check independently sampled sections and run the original signed paraboloid triangle comparison. -/
public def main : IO Unit := do
  TestPurelib.Geometry.ImplicitInterpolant.run
  TestPurelib.Geometry.ParaboloidTrianglePeriodMain.checkInverse
  match TestPurelib.Geometry.ParaboloidTrianglePeriodMain.read ⟨1 / 4, by decide +kernel⟩ with
  | true => pure ()
  | false => throw (IO.userError "The original paraboloid triangle did not pay its signed Euler comparison.")
