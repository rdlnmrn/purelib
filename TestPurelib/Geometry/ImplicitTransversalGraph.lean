module

import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal.Graph
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature
meta import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal.Graph
meta import Purelib.Data.Rat.Fraction

/-! # Induced Gram forms under the original implicit graph coordinate change -/

namespace TestPurelib.Geometry.ImplicitTransversalGraph

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Geometry.Surfaces.Implicit.SectionInput (Prepared)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod

/-- A non-axis-aligned original gradient with nonzero selected dependent partial. -/
private def gradient : Vector3 Rational := ⟨1, 2, 3⟩

/-- The original clock moves in all three coordinates. -/
private def transversal : Vector3 Rational := ⟨1, 1, 1⟩

/-- The first parameter direction of the original clocked chart. -/
private def first : Vector3 Rational := ⟨1, 0, 0⟩

/-- The second parameter direction of the original clocked chart. -/
private def second : Vector3 Rational := ⟨0, 1, 0⟩

/-- A common positive interval for the two nonsquare Gram determinants and the Euclidean reference. -/
private def domain : Interval.Bounds := ⟨1 / 4, 2, by decide +kernel⟩

/-- Both parameter orders retain the expected nonunit signed Jacobian and exact Gram determinants. -/
private def exactChange : Bool :=
  let forward := Transversal.graphJacobian gradient transversal first second
  let reverse := Transversal.graphJacobian gradient transversal second first
  let chart := Transversal.gram gradient transversal first second
  let graph := Graph.gram (Graph.slope gradient)
  decide (forward.a = 5 / 6 ∧ forward.b = -1 / 3 ∧ forward.c = -1 / 6 ∧ forward.d = 2 / 3 ∧
    forward.determinant = 1 / 2 ∧ reverse.determinant = -1 / 2 ∧
    chart.determinant = 7 / 18 ∧ graph.determinant = 14 / 9)

/-- The reversed original chart compares its actual rational observations on one shared grid. -/
private def paysOriginalGrid : Bool :=
  let grid := Quadrature.build 4
  let chart := Transversal.gram gradient transversal second first
  let graph := Graph.gram (Graph.slope gradient)
  let scale := Fraction.abs (Transversal.graphJacobian gradient transversal second first).determinant
  let difference := Fraction.abs (grid.density chart.determinant - scale * grid.density graph.determinant)
  let error := 2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth *
    Quadrature.squareScale domain domain.lower)
  decide (0 < difference ∧ difference ≤ error)

#guard exactChange
#guard paysOriginalGrid

/-- The shared period comparison consumes the retained sample's actual face parameters, clock and original gradient. -/
private theorem faceSample {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
    {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
    {lifted : prepared.FaceLift index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth)
    (first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell)))
    (sufficient : lifted.interiorDepth ≤ depth) (grid : Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (axisRegular : (PolynomialJet.gradient first 2 sample.point).s ≠ 0)
    (axisInside : domain.Contains (Graph.gram (Graph.slope (PolynomialJet.gradient first 2 sample.point))).determinant)
    (chartInside : domain.Contains (Transversal.gram (PolynomialJet.gradient first 2 sample.point)
      lifted.clockDirection (lifted.chartTangent 0 sample.bracket.interval.lower)
      (lifted.chartTangent 1 sample.bracket.interval.lower)).determinant) :
    let gradient := PolynomialJet.gradient first 2 sample.point
    let first := lifted.chartTangent 0 sample.bracket.interval.lower
    let second := lifted.chartTangent 1 sample.bracket.interval.lower
    Fraction.abs (grid.density (Transversal.gram gradient lifted.clockDirection first second).determinant -
      Fraction.abs (Transversal.graphJacobian gradient lifted.clockDirection first second).determinant *
        grid.density (Graph.gram (Graph.slope gradient)).determinant) ≤
      2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower) :=
  Transversal.density_graph_error _ _ _ _ (sample.gradient_dot_clockDirection_pos first sufficient).ne' axisRegular
    grid domain positive unit axisInside chartInside

end TestPurelib.Geometry.ImplicitTransversalGraph
