module

import Purelib.Geometry.Plane.PolynomialForm
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial.Differential
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Integral
import Purelib.Geometry.Rational.Box.Polynomial.Source
import Purelib.Data.Vector.Dependent

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Retained exact cap maps and finite differentiated coefficient models

The approximation bank is distinct from the original boundary, preparation,
map and derivative owners. Actual original-domain density errors concern
those same retained maps and expression banks. Original finite side sources
sample the genuine polynomial exterior; no boundary period is assigned as
a region integral.
-/

namespace TestPurelib.Geometry.SphereCapPolynomial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Approximation.Rational

/-- The original quarter-line and arc bank is retained before the actual preparations. -/
private def boundaries := Boundaries.ofQuadrants

/-- The original preparations adopt their original supplied quotient derivative banks. -/
private def preparations := Boundaries.Preparations.ofDifferentials (Boundaries.Differentials.ofCurves boundaries)

/-- The original four chord-cap rational maps retain those same preparation occurrences. -/
private def maps := Cap.Map.ofPreparations preparations

/-- Each original cached map reads its original supplied preparation construction. -/
private theorem maps_readback (index : Quadrant) :
    maps.get index = Cap.Map.ofPrepared (preparations.get index) := Cap.Map.ofPreparations_get preparations index

/-- The actual partial and Jacobian banks are retained on the original map occurrences. -/
private def expressions : DependentVector (fun index : Quadrant => RationalMap.Expressions (maps.get index)) :=
  DependentVector.ofFn (fun index => RationalMap.Expressions.ofMap (maps.get index))

/-- One doubled-depth parameter coefficient bank is shared by the same-oriented original quadrant maps. -/
private def models (stage : Nat) := Cap.Polynomial.coefficients (2 * stage)

/-- The original four-side polynomial source cache consumes that same actual model bank. -/
private def modelBoundary (stage : Nat) := Primitive.Polynomial.boundary Box.unit (models stage)

/-- The same original maps and derivative banks adopt actual density programs through one shared source builder. -/
private def densityPrograms := vectorOfFn (fun index : Quadrant =>
  Cap.Integral.program (preparations.get index) (maps_readback index) (expressions.get index))

/-- Every stored density program keeps its actual original geometric construction inputs. -/
private theorem densityPrograms_get (index : Quadrant) : densityPrograms.get index =
    Cap.Integral.program (preparations.get index) (maps_readback index) (expressions.get index) := by
  dsimp only [densityPrograms]
  rewrite [vectorOfFn_apply]
  rfl

/-- The actual original initial polynomial boundary is stored before source-program cache adoption. -/
private def initialBoundary := modelBoundary 0

/-- The supplied family returns that same original initial cache before producing later model caches. -/
private def retainedBoundaries : Cap.Integral.ModelFamily :=
  fun
    | 0 => initialBoundary
    | depth + 1 => Cap.Integral.boundary (depth + 1)

/-- The actual cache-adoption programs retain that same original supplied boundary family. -/
private def retainedPrograms := vectorOfFn (fun index : Quadrant =>
  Cap.Integral.programOfFamily (preparations.get index) (maps_readback index)
    (expressions.get index) retainedBoundaries)

/-- Every stored adopted program keeps its actual supplied family and original geometry inputs. -/
private theorem retainedPrograms_get (index : Quadrant) : retainedPrograms.get index =
    Cap.Integral.programOfFamily (preparations.get index) (maps_readback index)
      (expressions.get index) retainedBoundaries := by
  dsimp only [retainedPrograms]
  rewrite [vectorOfFn_apply]
  rfl

/-- The adopted original program's zero sample reads the same pre-existing boundary cache integral. -/
example (index : Quadrant) : (retainedPrograms.get index).approximation.sample 0 = initialBoundary.integral := by
  rewrite [retainedPrograms_get]
  exact Cap.Integral.programOfFamily_sample _ (maps_readback index) _ retainedBoundaries 0

/-- The shared source-stage implementation receives the same actual supplied original boundary family. -/
example (index : Quadrant) (depth : Nat) :
    (retainedPrograms.get index).stage depth = PolynomialBoundary.Family.stages retainedBoundaries
      (retainedBoundaries 0).cachedModel rfl depth := by
  rewrite [retainedPrograms_get, Cap.Integral.programOfFamily]
  exact PolynomialBoundary.Family.program_stage _ _ _ _ depth

/-- Genuine differentiated models approximate the true density times the same retained original signed Jacobian. -/
example (index : Quadrant) (stage : Nat) (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    (density.eval (Point.environment ((maps.get index).eval point)) *
        (expressions.get index).determinant.eval (Point.environment point) -
      (PolynomialForm.exterior (models stage)).eval (Point.environment point)) ^ 2 ≤
        (8 * (1 / 2 : Rational) ^ stage) ^ 2 :=
  Cap.Polynomial.density_error_rate (preparations.get index) (maps_readback index) (expressions.get index)
    stage point scaleLower scaleUpper timeLower timeUpper

/-- The actual same-bank exterior has its exact retained finite remainder against the original density. -/
example (index : Quadrant) (stage : Nat) (point : Point Rational) :
    (1 - Cap.Polynomial.chordParameter.eval (Point.environment point)) ^ 2 *
        (density.eval (Point.environment ((maps.get index).eval point)) *
            (expressions.get index).determinant.eval (Point.environment point) -
          (PolynomialForm.exterior (models stage)).eval (Point.environment point)) =
      point.x * point.y ^ 2 * (Cap.Polynomial.chordParameter.eval (Point.environment point)) ^ (2 * stage) *
        (Cap.Polynomial.chordParameter.eval (Point.environment point) + ((2 * stage + 1 : Nat) : Rational) *
          (1 - Cap.Polynomial.chordParameter.eval (Point.environment point))) :=
  Cap.Polynomial.density_remainder_product (preparations.get index) (maps_readback index)
    (expressions.get index) (2 * stage) point

/-- The original chord parameter agrees exactly with the original triangle ratio at the shared terminal side. -/
example (scale : Rational) :
    Cap.Polynomial.chordParameter.eval (Point.environment (⟨scale, 1⟩ : Point Rational)) = scale - scale ^ 2 :=
  Cap.Polynomial.chord_parameter scale

/-- Actual finite coefficients cancel exactly on the collapsed side, independently of winding machinery. -/
example (stage : Nat) (time : Rational) :
    (models stage 1).eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 :=
  Cap.Polynomial.time_zero (2 * stage) time

/-- The outer side uses the same actual finite angular reciprocal factor. -/
example (stage : Nat) (time : Rational) :
    (models stage 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) =
      (Sparse.Geometric.sum Cap.Polynomial.angularParameter (2 * stage)).eval
        (Point.environment (⟨1, time⟩ : Point Rational)) :=
  Cap.Polynomial.time_outer (2 * stage) time

/-- Original admitted polynomial sources sample the genuine differentiated model's same interior moment. -/
example (stage : Nat) :
    Partition.Source.sourceSample (modelBoundary stage).source =
      (⟨Sparse.rectangleIntegral Box.unit (PolynomialForm.exterior (models stage)), 0⟩ : Canonical) :=
  (modelBoundary stage).source_sample.trans (modelBoundary stage).green

/-- Actual original cap program samples read the same genuine finite interior moments. -/
example (index : Quadrant) (depth : Nat) :
    (densityPrograms.get index).approximation.sample depth = (⟨Cap.Integral.moment depth, 0⟩ : Canonical) := by
  rewrite [densityPrograms_get]
  exact Cap.Integral.program_sample _ (maps_readback index) _ depth

/-- Both geometry clients use the original shared initial-cache adoption and source-stage implementation. -/
example (index : Quadrant) (depth : Nat) :
    (densityPrograms.get index).stage depth = PolynomialBoundary.Family.stages Cap.Integral.boundary
      (Cap.Integral.boundary 0).cachedModel rfl depth := by
  rewrite [densityPrograms_get, Cap.Integral.program, Cap.Integral.programOfFamily]
  exact PolynomialBoundary.Family.program_stage _ _ _ _ depth

/-- Whole-region density residual payment gives actual same-program later-sample coherence. -/
example (index : Quadrant) {earlier later : Nat} (ordered : earlier ≤ later) :
    Norm.Basic.normSq ((densityPrograms.get index).approximation.sample later -
      (densityPrograms.get index).approximation.sample earlier) ≤ quarterRadius 1024 earlier := by
  rewrite [densityPrograms_get]
  exact PolynomialBoundary.Family.stages_later_close Cap.Integral.boundary 1024
    (Cap.Integral.boundary_coherent (preparations.get index) (maps_readback index) (expressions.get index)
      Cap.Integral.boundary)
    (Cap.Integral.boundary 0).cachedModel rfl ordered

/-- Actual finite requests retain their original current index and compute a later stage with smaller allowance. -/
example (index : Quadrant) (current : Nat) (target : Rational) (positive : 0 < target) :
    current ≤ (densityPrograms.get index).approximation.refineIndex current target positive ∧
      (densityPrograms.get index).approximation.radiusSq
        ((densityPrograms.get index).approximation.refineIndex current target positive) < target :=
  ⟨(densityPrograms.get index).approximation.refineIndex_ge current target positive,
    (densityPrograms.get index).approximation.refineIndex_accurate current target positive⟩

/-- Every original rational cap point has its actual preimage in the same retained unit parameter box. -/
example (index : Quadrant) (original : Point Rational) (inside : Cap.Contains index original) :
    Box.unit.Contains ⟨(Cap.coordinates index original).x, (Cap.coordinates index original).y⟩ ∧
      (maps.get index).eval (Cap.coordinates index original) = original :=
  Cap.Integral.covers (preparations.get index) (maps_readback index) original inside

end TestPurelib.Geometry.SphereCapPolynomial
