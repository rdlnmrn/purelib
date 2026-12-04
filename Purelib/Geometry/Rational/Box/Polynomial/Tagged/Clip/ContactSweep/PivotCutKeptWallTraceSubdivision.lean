module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCutKeptWallTrace
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Schedule.Whole

/-! # Subdivision at the exact retained original wall crossings -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.WallTrace

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Triangulation
open EdgeSplit.Interior (Schedule)

variable {model : Sparse Rational 2} {source}
variable {cell lowCell highCell : ClipCell model source} {axis : Axis} {depth childDepth : Nat}
variable {parent : ContactArc cell axis depth}
variable {low : ContactTurn.AtDepth lowCell childDepth} {high : ContactTurn.AtDepth highCell childDepth}
variable {cut : parent.PivotCut low high} {wall : cut.KeptWall}
variable {vertices faces : Nat} {owner : Triangulation vertices faces}
variable {gluing : Gluing owner} {checked : Incidence gluing} {points : Fin vertices → Canonical}
variable {entry exit : Fin owner.boundary.length} (trace : wall.WallTrace checked points entry exit)

/-- Execute the original whole-pair schedule using the exact checked wall intersections. -/
public def splitPairs : Schedule.Whole checked points trace.request :=
  Schedule.runWhole checked points trace.request

/-- Each original wall crossing is retained at its actual inserted subdivision vertex. -/
public def placed (result : Schedule.Whole checked points trace.request)
    (hit : wall.PairedHit (owner := owner) points) (member : hit ∈ trace.ordered) :
    { vertex : Fin result.triangulation.1 //
      result.inserted hit.1 = some vertex ∧ result.point vertex = hit.2.point } :=
  result.locateInserted hit.1 hit.2.point (trace.request_read hit member)

/-- The original wall-crossing subdivisions preserve the exact original Euler count. -/
public theorem euler_eq (result : Schedule.Whole checked points trace.request) :
    result.triangulation.2.2.eulerCharacteristic = owner.eulerCharacteristic :=
  result.euler_eq

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.WallTrace
