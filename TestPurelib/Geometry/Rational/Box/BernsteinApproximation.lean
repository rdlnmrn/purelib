module

import Purelib.Geometry.Rational.Box.Polynomial.Bernstein.Approximation
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.Area

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Original box-grid sample provenance -/

namespace TestPurelib.Geometry.Rational.Box.BernsteinApproximation

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Multivariate (Sparse)

/-- Every cached signed source value is read at the same original bounded grid indices. -/
example (box : Box) (source : Canonical → Rational) (degree : Nat)
    (x y : Fin (degree + 1)) :
    Box.Bernstein.samples box source degree x y =
      source (Box.Bernstein.gridPoint box degree x y) :=
  Box.Bernstein.samples_apply box source degree x y

/-- An original signed coordinate source retains its two distinct degree-one corner samples. -/
example : Box.Bernstein.samples Box.unit (fun point : Canonical => point.re - point.im) 1 1 0 = 1 ∧
    Box.Bernstein.samples Box.unit (fun point : Canonical => point.re - point.im) 1 0 1 = -1 := by
  constructor <;> rewrite [Box.Bernstein.samples_apply] <;> decide +kernel

/-- Both collapsed-coordinate cases preserve their original zero normalized readings. -/
example (x y : Rational) :
    (x - x) * (x - x)⁻¹ = 0 ∧ (y - y) * (y - y)⁻¹ = 0 :=
  ⟨Box.Bernstein.normalized_zero x x, Box.Bernstein.normalized_zero y y⟩

/-- The actual signed coordinate source's degree-one sparse polynomial reads its first corner. -/
example : (Box.Bernstein.sampledPolynomial Box.unit (fun point : Canonical => point.re - point.im) 1).eval
    (fun index => if index.val = 0 then 1 else 0) = 1 := by
  decide +kernel

/-- A stage retains fresh samples and the polynomial built from exactly that same table. -/
example (horizontal vertical : Nat → Sparse Rational 2) (scale : Rational) (depth : Nat)
    (x y : Fin (Box.Bernstein.stageDegree Box.unit horizontal vertical scale depth + 1)) :
    let source : Canonical → Rational := fun point => point.re - point.im
    let stage := Box.Bernstein.stageData Box.unit horizontal vertical scale source depth
    stage.1 x y = source (Box.Bernstein.gridPoint Box.unit
      (Box.Bernstein.stageDegree Box.unit horizontal vertical scale depth) x y) ∧
    stage.2 = Box.Bernstein.polynomial Box.unit
      (Box.Bernstein.stageDegree Box.unit horizontal vertical scale depth) stage.1 := by
  exact ⟨Box.Bernstein.stageData_sample _ _ _ _ _ _ _ _,
    Box.Bernstein.stageData_polynomial _ _ _ _ _ _⟩

/-- A vertical segment retains a zero horizontal width. -/
private def verticalSegment : Box := ⟨2, 2, 0, 1, by decide, by decide⟩

/-- A horizontal segment retains a zero vertical width. -/
private def horizontalSegment : Box := ⟨0, 1, 2, 2, by decide, by decide⟩

/-- The signed source's sampled polynomial reads original points on both collapsed boxes. -/
example :
    (Box.Bernstein.sampledPolynomial verticalSegment (fun point : Canonical => point.re - point.im) 1).eval
      (fun index => if index.val = 0 then 2 else 1) = 1 ∧
    (Box.Bernstein.sampledPolynomial horizontalSegment (fun point : Canonical => point.re - point.im) 1).eval
      (fun index => if index.val = 0 then 1 else 2) = -1 := by
  constructor <;> decide +kernel

end TestPurelib.Geometry.Rational.Box.BernsteinApproximation

namespace TestPurelib.Geometry.Rational.Box.BernsteinChart

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Rational
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Source
open Purelib.Approximation.Rational

variable {faceCount : Nat} {parameters : Fin faceCount → Rational}

/-- The sampled polynomial approximates the actual signed chart source on its whole original box. -/
theorem chart_residual (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : Faces.ChartSources faces views)
    (face : Fin faceCount) (cell : Fin (faces face).cellCount) (depth : Nat)
    (point : Canonical) (inside : ((faces face).boxes cell).Contains point) :
    let box := (faces face).boxes cell
    let horizontal := (faces face).horizontal cell
    let vertical := (faces face).vertical cell
    let scale := (faces face).areaScales cell
    let source : Canonical → Rational := fun p => -((views face).cells cell).orientation.sign *
      ((views face).cells cell).physical.scaled.curvatureCoefficient.eval
        (Point.environment (((views face).cells cell).composite.map.eval ⟨p.re, p.im⟩)) *
      ((views face).cells cell).composite.expressions.determinant.eval
        (fun component => if component.val = 0 then p.re else p.im)
    (source point - (Box.Bernstein.stageData box horizontal vertical scale source depth).2.eval
      (fun index => if index.val = 0 then point.re else point.im)) ^ 2 ≤
        quarterRadius 1 depth :=
  Box.Bernstein.stageResidual (Faces.chart_integrates faces views areas face cell) depth point inside

end TestPurelib.Geometry.Rational.Box.BernsteinChart
