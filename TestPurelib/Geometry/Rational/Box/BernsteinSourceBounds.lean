module

import Purelib.Geometry.Rational.Box.Polynomial.Bernstein.SourceBounds
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.Area

/-! # Original signed chart source bounds -/

namespace TestPurelib.Geometry.Rational.Box.BernsteinSourceBounds

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Source
open Purelib.Geometry.Rational.Box.PolynomialBoundary

variable {faceCount : Nat} {parameters : Fin faceCount → Rational}

/-- The actual signed chart source has finite magnitude and an every-positive-request oscillation bound. -/
theorem chart_bounds (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : Faces.ChartSources faces views)
    (face : Fin faceCount) (cell : Fin (faces face).cellCount)
    (target : Rational) (positive : 0 < target) :
    let box := (faces face).boxes cell
    let horizontal := (faces face).horizontal cell
    let vertical := (faces face).vertical cell
    let scale := (faces face).areaScales cell
    let source : Canonical → Rational := fun point => -((views face).cells cell).orientation.sign *
      ((views face).cells cell).physical.scaled.curvatureCoefficient.eval
        (Point.environment (((views face).cells cell).composite.map.eval ⟨point.re, point.im⟩)) *
      ((views face).cells cell).composite.expressions.determinant.eval
        (fun component => if component.val = 0 then point.re else point.im)
    0 < Family.Integrates.sourceTolerance box horizontal vertical scale target ∧
      (∀ point, box.Contains point → source point ^ 2 ≤
        Family.Integrates.sourceMagnitude box horizontal vertical scale) ∧
      (∀ first last, box.Contains first → box.Contains last →
        (∀ index : Fin 2, ((if index.val = 0 then first.re else first.im) -
          (if index.val = 0 then last.re else last.im)) ^ 2 ≤
          Family.Integrates.sourceTolerance box horizontal vertical scale target) →
        (source first - source last) ^ 2 < target) := by
  let integrates := Faces.chart_integrates faces views areas face cell
  exact ⟨integrates.sourceTolerance_pos target positive,
    fun point inside => integrates.source_sq_le point inside,
    fun first last firstInside lastInside movement =>
      integrates.source_difference_sq_lt target positive first last firstInside lastInside movement⟩

end TestPurelib.Geometry.Rational.Box.BernsteinSourceBounds
