module

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Winding
public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Actual derivative banks of the retained equatorial frame trace

The supplied original frame edges retain their original prepared quarter
arcs. Each edge's actual dense coordinate derivatives are cached once in
the existing dependent-vector owner. The quadratic product rule and the
original cleared-curve normalization derive the signed turning factor;
the independent original scans are not premises of the differential law.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Curve.RationalCurve

variable {boundaries : Sector.Boundaries} {preparations : boundaries.Preparations}

/-- The same original stored frame edges index the retained actual dense derivative banks. -/
abbrev Derivatives (edges : Edges preparations) :=
  DependentVector (fun index : Quadrant =>
    { partials : VectorData (DensePolynomial Rational) 2 // partials = (edges.get index).val.derivatives })

namespace Derivatives

/-- Compute each original stored frame edge's derivative tables once in its same original bounded occurrence. -/
@[expose] def ofEdges (edges : Edges preparations) : Derivatives edges :=
  DependentVector.ofFn (fun index => ⟨(edges.get index).val.derivatives, rfl⟩)

end Derivatives

/-- Every original prepared sector arc position is nonzero by its genuine unit-radius equation. -/
private theorem position_nonzero {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    prepared.position 1 time ≠ 0 := by
  have radius := boundaries.arc_radius index time
  rewrite [radiusSquared_eval] at radius
  have norm : (prepared.position 1 time).norm = 1 := by
    change (boundaries.point index 1 time).x * (boundaries.point index 1 time).x +
      1 * (boundaries.point index 1 time).y * (boundaries.point index 1 time).y = 1
    rewrite [Fraction.Field.one_mul]
    exact radius
  intro zero
  have reading := congrArg Pair.norm zero
  rewrite [norm] at reading
  exact (by decide : (1 : Rational) ≠ 0) reading

/-- The same retained original cleared edge is nonzero at every actual original circle parameter. -/
private theorem edge_nonzero {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    Turn.Path.value prepared.edge 1 time ≠ 0 := by
  have positive := prepared.scale_positive time (boundaries.defined index 1 time)
  have nonzero := Turn.Differential.denominator_nonzero (by decide) _ (position_nonzero prepared time)
  intro zero
  have reading := congrArg Pair.norm zero
  rewrite [prepared.value_eq 1 time (boundaries.defined index 1 time), Pair.norm_scale] at reading
  exact (Fraction.Field.mul_ne_zero_direct
    (Fraction.Field.mul_ne_zero_direct positive.ne' positive.ne') nonzero) reading

/-- The actual stored frame trace and its retained genuine tangent have minus twice the original prepared arc turning.

All coordinate product derivatives consume the supplied original edge
derivative caches. The original denominator's actual radial variation
cancels under the turning form, preserving the same supplied quotient
tangent. No proposed winding or source integral is used.
-/
theorem turning_eq (edges : Edges preparations) (partials : Derivatives edges) (index : Quadrant)
    (time : Rational) :
    Turn.Path.turning (edges.get index).val (partials.get index).val 1 time =
      -2 * Turn.Differential.eta ((preparations.get index).position 1 time)
        ((preparations.get index).tangent 1 time) := by
  have actual : (partials.get index).val = (preparations.get index).edge.negativeConjugateSquare.derivatives :=
    (partials.get index).property.trans (congrArg PolynomialEdge.derivatives (edges.get index).property)
  calc
    _ = Turn.Path.turning (preparations.get index).edge.negativeConjugateSquare
        (partials.get index).val 1 time :=
      congrArg (fun edge : PolynomialEdge => Turn.Path.turning edge (partials.get index).val 1 time)
        (edges.get index).property
    _ = -2 * Turn.Path.turning (preparations.get index).edge
        (preparations.get index).edge.derivatives 1 time :=
      Turn.Path.negativeConjugateSquare_turning _ _ _ rfl actual time (edge_nonzero _ time)
    _ = _ := by
      rewrite [(preparations.get index).edge_turning _ rfl time (boundaries.defined index 1 time)
        (position_nonzero _ time)]
      rfl

/-- The same genuine original frame-trace pullback reads minus twice the original rational circle kernel. -/
theorem turning_kernel (edges : Edges preparations) (partials : Derivatives edges) (index : Quadrant)
    (time : Rational) :
    Turn.Path.turning (edges.get index).val (partials.get index).val 1 time = -2 * (2 / (1 + time ^ 2)) := by
  rewrite [turning_eq, Sector.Radial.arc_eta]
  rfl

end Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath
