module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Quadrature
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Observation.Transcript
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Finite coefficient programs on generated stellar meshes

The original chart supplies a coherent coefficient at its own parameter
point. Each generated triangle samples the same original program with its
actual radial and volume weights. A positive squared-error request selects
a coefficient stage for the retained quadrature at the supplied spatial
resolution.
-/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Polygon

universe u v

variable {rootVertices rootFaces : Nat} {Ambient : Type u}
  {Original : Fin rootFaces → Type v} {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient Original} {vertices faces : Nat}

/-- An original chart program evaluates a named coefficient using the retained chart data.

The input point and domain evidence belong to that original chart. The
coefficient can be obtained from the value or slope of a checked program.
-/
public abbrev Charts.Coefficient (charts : Charts rootFaces Ambient Original) :=
  ∀ face, Original face → ∀ point : Point Rational, (charts.triangles face).Contains point → CoherentNamed

/-- Read the real coordinate of the actual original finite coefficient sample. -/
public def Charts.coefficientSample (program : charts.Coefficient) (stage : Nat)
    (face : Fin rootFaces) (point : Point Rational) (inside : (charts.triangles face).Contains point) : Rational :=
  ((Sampling.approximation (program face (charts.observed face) point inside).name).sample stage).re

/-- Canonical finite samples pay a uniform absolute bound on their real-coordinate displacement. -/
private theorem coefficientSample_later_le (program : charts.Coefficient)
    {earlier later : Nat} (ordered : earlier ≤ later)
    (face : Fin rootFaces) (point : Point Rational) (inside : (charts.triangles face).Contains point) :
    Fraction.abs (Charts.coefficientSample program later face point inside -
      Charts.coefficientSample program earlier face point inside) ≤ 2 * (1 / 2 : Rational) ^ earlier := by
  let samples := Sampling.approximation (program face (charts.observed face) point inside).name
  let first := samples.sample earlier
  let last := samples.sample later
  let radius := 2 * (1 / 2 : Rational) ^ earlier
  have nonnegative : 0 ≤ radius := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.pow_nonneg_direct (by decide) earlier)
  have coordinate : (last.re - first.re) ^ 2 ≤ normSq (last - first) := by
    change (last.re - first.re) ^ 2 ≤ (last.re - first.re) ^ 2 + (last.im - first.im) ^ 2
    have extended := Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl ((last.re - first.re) ^ 2))
      (Arithmetic.sq_nonneg_direct (last.im - first.im))
    rw [show (last.re - first.re) ^ 2 + 0 = (last.re - first.re) ^ 2 by ring1] at extended
    exact extended
  have allowance : quarterRadius 4 earlier = radius ^ 2 := by
    dsimp only [radius]
    rw [quarterRadius_eq_mul_pow, Fraction.Field.mul_pow_direct, Dyadic.half_pow_sq]
    rfl
  have signed := Bounds.Square.signed_bounds_of_sq_le_sq nonnegative
    (coordinate.trans ((samples.later_close ordered).trans_eq allowance))
  have negative := Arithmetic.neg_le_neg_direct signed.1
  rw [neg_neg] at negative
  exact Fraction.Order.Basic.max_le signed.2 negative

namespace Mesh

/-- The exact total double area of the retained parameter triangles. -/
public def doubleArea (mesh : Mesh original charts vertices faces) : Rational :=
  sumFin fun cell => (mesh.triangles cell).doubleArea

/-- Read the same original named coefficient at the actual retained child tags. -/
public def readCoefficient (mesh : Mesh original charts vertices faces) (program : charts.Coefficient)
    (count stage : Nat) : mesh.Quadrature count (Charts.coefficientSample program stage) :=
  mesh.quadrature count (Charts.coefficientSample program stage)

/-- The exact child weights pay the change between two coefficient stages on the same fixed spatial rule.

Both supplied values retain the actual original coefficient samples.
The stage allowance is the square of the total double area times the
canonical quarter decay. Spatial quadrature resolution is held fixed.
-/
public theorem Quadrature.coefficient_later_sq_le {mesh : Mesh original charts vertices faces}
    {program : charts.Coefficient} {count earlier later : Nat} (ordered : earlier ≤ later)
    (first : mesh.Quadrature count (Charts.coefficientSample program earlier))
    (last : mesh.Quadrature count (Charts.coefficientSample program later)) :
    (last.total - first.total) ^ 2 ≤ quarterRadius (mesh.doubleArea ^ 2) earlier := by
  let radius := (1 / 2 : Rational) ^ earlier
  have paid := last.total_sub_le first (fun _ => 2 * radius)
    (coefficientSample_later_le program ordered)
  have factor : sumFin (fun cell => (mesh.triangles cell).doubleArea * (2 * radius) * (1 / 2)) =
      mesh.doubleArea * radius := by
    calc
      _ = sumFin (fun cell => (mesh.triangles cell).doubleArea * radius) :=
        sumFin_congr (fun cell => by
          have unit : (2 : Rational) * (1 / 2) = 1 := by decide +kernel
          calc
            _ = (mesh.triangles cell).doubleArea * radius * (2 * (1 / 2)) := by
              generalize radius = budget
              ring1
            _ = _ := by rw [unit, Fraction.Field.mul_one_direct])
      _ = _ := sumFin_mul_right _ _
  rw [factor] at paid
  have nonnegative := Arithmetic.abs_nonneg_direct (last.total - first.total)
  have squared := Bounds.Square.sq_le_sq_of_nonneg paid nonnegative (nonnegative.trans paid)
  rw [Bounds.Abs.abs_sq_direct] at squared
  exact squared.trans_eq (by
    dsimp only [radius]
    rw [Fraction.Field.mul_pow_direct, Dyadic.half_pow_sq, quarterRadius_eq_mul_pow])

/-- Choose a coefficient stage and retain the original quadrature that pays the squared-error request.

The stage is computed from the actual parameter volume and the positive
request before querying the original coefficient program. Any later
reading on the same mesh and spatial rule lies within the request of
the returned reading.
-/
public def requestCoefficient (mesh : Mesh original charts vertices faces) (program : charts.Coefficient)
    (count start : Nat) (request : Observation.Request) :
    (selected : Search.Selection (mesh.doubleArea ^ 2) start request.targetSq) ×
      {first : mesh.Quadrature count (Charts.coefficientSample program selected.stage) //
        ∀ later, selected.stage ≤ later →
          ∀ last : mesh.Quadrature count (Charts.coefficientSample program later),
            (last.total - first.total) ^ 2 < request.targetSq} :=
  let scale := mesh.doubleArea ^ 2
  let selected := Search.Selection.build scale (Arithmetic.sq_nonneg_direct _) start request.targetSq request.positive
  let first := mesh.readCoefficient program count selected.stage
  ⟨selected, first, fun _ ordered last => (first.coefficient_later_sq_le ordered last).trans_lt
    (selected.allowance_eq ▸ selected.accurate)⟩

end Mesh

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
