module

import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.ProgramComparison

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original sphere program comparison client

The finite comparison is available at every stage to an ordinary-import client.
-/

namespace TestPurelib.Geometry.SphereDissectionProgramComparison

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Cells
open Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Approximation.Rational

/-- The saved original samples obey the dissection's retained two-period bound at any stage. -/
example (stage : Nat) :
    (sumFin (fun face : Fin 8 =>
        ((Integral.trianglePrograms.get (Cells.quadrant face)).approximation.sample stage).re +
        ((Integral.capPrograms.get (Cells.quadrant face)).approximation.sample stage).re) -
      2 * sumFin (fun _ : Quadrant =>
        (Purelib.Polynomial.Ascending.Rational.Integral.definiteIntegral
          (Original.capBoundary stage).right ⟨0, 0⟩ ⟨1, 0⟩).re)) ^ 2 ≤
      8 * sumFin (fun _ : Fin 8 => 32 * (quarterRadius 64 stage +
        quarterRadius 64 stage) + 8 * quarterRadius 1 (2 * stage)) :=
  ProgramComparison.curvature_period_bound stage

end TestPurelib.Geometry.SphereDissectionProgramComparison
