module

public import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Tactic.Ring

/-!
# Finite-request crossing clocks on an implicit tetrahedral section

The same signed original restriction supplies each finite root-clock
sample. A Lipschitz bound for that restriction pays its residual, and
both incident occurrences of a shared face produce identical samples.
-/

namespace Purelib.Geometry.Surfaces.Implicit.FaceSigns

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Space.Tetrahedron (Barycentric Fiber)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {vertices : Fin 4 → Vector3 Rational} {labels : Fin 4 → Bool}
  {level : Vector3 Rational → Rational}

/-- Use the exact original mixed fiber's signed bracket as its finite-request crossing clock. -/
public def clockApproximation (signs : FaceSigns vertices labels level) (point : Barycentric)
    (mixed : point.Mixed labels) : GeometricApproximation :=
  (signs.crossing point mixed).clockApproximation

/-- The finite clock reading is the actual lower parameter of the same signed bracket. -/
public theorem clockApproximation_sample (signs : FaceSigns vertices labels level) (point : Barycentric)
    (mixed : point.Mixed labels) (depth : Nat) :
    (signs.clockApproximation point mixed).sample depth =
      realPoint (Bracket.latest ((signs.crossing point mixed).refine depth)).interval.lower :=
  (signs.crossing point mixed).clockApproximation_sample depth

/-- The original restriction at the sampled clock has a squared residual paid by its actual Lipschitz modulus. -/
public theorem clockApproximation_residual (signs : FaceSigns vertices labels level) (point : Barycentric)
    (mixed : point.Mixed labels) (slope : Rational)
    (modulus : let saved := signs.crossing point mixed
      ∀ first last, saved.interval.Contains first → saved.interval.Contains last →
        ((point.fiber labels mixed).restrict vertices level last -
          (point.fiber labels mixed).restrict vertices level first) ^ 2 ≤ slope * (last - first) ^ 2)
    (depth : Nat) :
    let saved := signs.crossing point mixed
    ((point.fiber labels mixed).restrict vertices level (Bracket.latest (saved.refine depth)).interval.lower) ^ 2 ≤
      slope * quarterRadius (saved.interval.width ^ 2) depth := by
  dsimp only
  have paid := (signs.crossing point mixed).clock_residual_sq slope modulus depth
  let saved := signs.crossing point mixed
  let value := (point.fiber labels mixed).restrict vertices level (Bracket.latest (saved.refine depth)).interval.lower
  have same : (0 - value) ^ 2 = value ^ 2 := by ring1
  change (0 - value) ^ 2 ≤ _ at paid
  rewrite [same] at paid
  exact paid

/-- The two original occurrences of a shared face give the same finite clock sample.

The original supported weights and corresponding vertex positions are
matched by their retained index bijection. The face label agreement
fixes the orientation of the same restriction.
-/
public theorem sharedClock_sample {left right : Barycentric}
    {leftLabels rightLabels : Fin 4 → Bool} {leftVertices rightVertices : Fin 4 → Vector3 Rational}
    (leftSigns : FaceSigns leftVertices leftLabels level) (rightSigns : FaceSigns rightVertices rightLabels level)
    (order : Bijection 4 4) (weights : ∀ index, left.weight index = right.weight (order.forward index))
    (labelsAgree : ∀ index, left.weight index ≠ 0 → leftLabels index = rightLabels (order.forward index))
    (leftMixed : left.Mixed leftLabels) (rightMixed : right.Mixed rightLabels)
    (verticesAgree : ∀ index, left.weight index ≠ 0 → leftVertices index = rightVertices (order.forward index))
    (depth : Nat) :
    (leftSigns.clockApproximation left leftMixed).sample depth =
      (rightSigns.clockApproximation right rightMixed).sample depth := by
  let leftFiber := left.fiber leftLabels leftMixed
  let rightFiber := right.fiber rightLabels rightMixed
  have brackets := Fiber.sharedBracket_agrees order weights labelsAgree leftMixed rightMixed
    leftVertices rightVertices verticesAgree level
    (leftSigns.negative leftFiber.first leftFiber.first_off)
    (leftSigns.positive leftFiber.last leftFiber.last_off)
    (rightSigns.negative rightFiber.first rightFiber.first_off)
    (rightSigns.positive rightFiber.last rightFiber.last_off) depth
  rewrite [clockApproximation_sample, clockApproximation_sample]
  rewrite [leftSigns.crossing_eq, rightSigns.crossing_eq]
  exact congrArg (fun interval : Bounds => realPoint interval.lower) brackets.1

end Purelib.Geometry.Surfaces.Implicit.FaceSigns
