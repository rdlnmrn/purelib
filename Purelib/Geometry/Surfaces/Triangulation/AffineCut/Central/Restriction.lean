module

public import Purelib.Data.Vector.Dependent
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Central.Cone
public import Purelib.Geometry.Triangles.AffineCut
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Facet
import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Tactic.Ring

/-! # Exact planar restriction of spatial halfspaces to an original triangle -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation (Corner)

set_option genInjectivity false in
/-- The exact signed restriction of a spatial plane in the source triangle's normalized chart.

The normalized coordinates are the original source weights at corners
one and two. A nonconstant restriction retains a directed planar line
whose determinant level is the original spatial level itself.
-/
public inductive PlaneRestriction (plane : Plane3 Rational) (source : Fin 3 → Vector3 Rational) where
  /-- The same constant applies to every normalized original source row. -/
  | constant (value : Rational)
      (read : ∀ weights, sumFin weights = 1 → level plane (trianglePosition source weights) = value)
  /-- The directed line retains the exact signed spatial reading in every normalized row. -/
  | line (first last : Canonical) (distinct : first ≠ last)
      (read : ∀ weights, sumFin weights = 1 →
        level plane (trianglePosition source weights) = Triangles.AffineCut.level first last ⟨weights 1, weights 2⟩)

namespace PlaneRestriction

variable {plane : Plane3 Rational} {source : Fin 3 → Vector3 Rational}

/-- The restricted spatial level is affine in the last two normalized source weights. -/
private theorem level_normalized (plane : Plane3 Rational) (source : Fin 3 → Vector3 Rational)
    (weights : Fin 3 → Rational) (total : sumFin weights = 1) :
    level plane (trianglePosition source weights) =
      level plane (source 0) + (level plane (source 1) - level plane (source 0)) * weights 1 +
        (level plane (source 2) - level plane (source 0)) * weights 2 := by
  have sum : weights 0 + weights 1 + weights 2 = 1 := by
    have cycle := (sum_cyclic weights 0).symm.trans total
    rw [show Corner.nextPosition 0 = 1 from rfl, show Corner.previousPosition 0 = 2 from rfl] at cycle
    exact cycle
  have leading : weights 0 = 1 - weights 1 - weights 2 := by
    calc
      _ = (weights 0 + weights 1 + weights 2) - weights 1 - weights 2 := by ring1
      _ = _ := congrArg (fun value : Rational => value - weights 1 - weights 2) sum
  rw [level_trianglePosition plane source weights total, sum_cyclic _ 0]
  change weights 0 * level plane (source 0) + weights 1 * level plane (source 1) +
    weights 2 * level plane (source 2) = _
  rw [leading]
  ring1

/-- A zero-level base point and the perpendicular rational direction give the exact oriented determinant. -/
private theorem line_level (a b c : Rational) (origin : Canonical)
    (zero : a * origin.re + b * origin.im = -c) (point : Canonical) :
    Triangles.AffineCut.level origin ⟨origin.re + b, origin.im - a⟩ point = c + a * point.re + b * point.im := by
  rw [Triangles.AffineCut.level_eq]
  change (origin.re + b - origin.re) * (point.im - origin.im) -
    (origin.im - a - origin.im) * (point.re - origin.re) = _
  calc
    _ = a * point.re + b * point.im - (a * origin.re + b * origin.im) := by ring1
    _ = _ := by rw [zero]; ring1

/-- Compute one plane restriction from the exact three original triangle corner levels.

The constant case retains its signed value, including an identically
zero facet. Otherwise a nonzero chart coefficient selects a zero-level
point and its exact directed line.
-/
public def build (plane : Plane3 Rational) (source : Fin 3 → Vector3 Rational) :
    PlaneRestriction plane source := by
  let c := level plane (source 0)
  let a := level plane (source 1) - c
  let b := level plane (source 2) - c
  have reads := level_normalized plane source
  by_cases aZero : a = 0
  · by_cases bZero : b = 0
    · refine .constant c (fun weights total => (reads weights total).trans ?_)
      change c + a * weights 1 + b * weights 2 = c
      rw [aZero, bZero, zero_mul, zero_mul, add_zero, add_zero]
    · let origin : Canonical := ⟨0, -c / b⟩
      have zero : a * origin.re + b * origin.im = -c := by
        change a * 0 + b * (-c / b) = -c
        rw [mul_zero, zero_add, mul_comm b]
        exact Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ bZero
      refine .line origin ⟨origin.re + b, origin.im - a⟩ (fun equal => bZero ?_) (fun weights total => ?_)
      · have component : (0 : Rational) = 0 + b := congrArg Canonical.re equal
        exact ((zero_add b).symm.trans component.symm)
      · exact (reads weights total).trans ((line_level a b c origin zero ⟨weights 1, weights 2⟩).symm)
  · let origin : Canonical := ⟨-c / a, 0⟩
    have zero : a * origin.re + b * origin.im = -c := by
      change a * (-c / a) + b * 0 = -c
      rw [mul_zero, add_zero, mul_comm a]
      exact Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ aZero
    refine .line origin ⟨origin.re + b, origin.im - a⟩ (fun equal => aZero ?_) (fun weights total => ?_)
    · have component : (0 : Rational) = 0 - a := congrArg Canonical.im equal
      calc
        a = 0 - (0 - a) := by ring1
        _ = 0 - 0 := congrArg (fun value : Rational => 0 - value) component.symm
        _ = 0 := by decide +kernel
    · exact (reads weights total).trans ((line_level a b c origin zero ⟨weights 1, weights 2⟩).symm)

/-- Read the actual stored signed value at one original chart point. -/
public def chartLevel : PlaneRestriction plane source → Canonical → Rational
  | .constant value _, _ => value
  | .line first last _ _, point => Triangles.AffineCut.level first last point

/-- A constant restriction reads its retained signed constant at every chart point. -/
public theorem chartLevel_constant (value : Rational) (read) (query : Canonical) :
    (PlaneRestriction.constant (plane := plane) (source := source) value read).chartLevel query = value := by
  rw [chartLevel]

/-- A directed restriction reads the level of its retained original planar line. -/
public theorem chartLevel_line (first last : Canonical) (distinct) (read) (query : Canonical) :
    (PlaneRestriction.line (plane := plane) (source := source) first last distinct read).chartLevel query =
      Triangles.AffineCut.level first last query := by
  rw [chartLevel]

/-- The exact stored planar level reads the original spatial plane at a normalized row. -/
public theorem chartLevel_eq (saved : PlaneRestriction plane source)
    (weights : Fin 3 → Rational) (total : sumFin weights = 1) :
    saved.chartLevel ⟨weights 1, weights 2⟩ = level plane (trianglePosition source weights) := by
  cases saved with
  | constant value read => exact (read weights total).symm
  | line first last distinct read => exact (read weights total).symm

end PlaneRestriction

namespace Cone

variable {center : Vector3 Rational} {target source : Fin 3 → Vector3 Rational}

/-- The restricted records of the three original normalized cone facets in one source triangle. -/
public abbrev Restrictions (saved : Cone center target) (source : Fin 3 → Vector3 Rational) :=
  DependentVector fun facet => PlaneRestriction (saved.planes facet) source

/-- Materialize all exact original cone facets in the same normalized source chart. -/
public def restrict (saved : Cone center target) (source : Fin 3 → Vector3 Rational) : saved.Restrictions source :=
  DependentVector.ofFn fun facet => PlaneRestriction.build (saved.planes facet) source

/-- The three restricted planar inequalities are exactly original spatial cone membership. -/
public theorem contains_iff_restricted (saved : Cone center target) (restricted : saved.Restrictions source)
    (weights : Fin 3 → Rational) (total : sumFin weights = 1) :
    saved.Contains (trianglePosition source weights) ↔
      ∀ facet, 0 ≤ (restricted.get facet).chartLevel ⟨weights 1, weights 2⟩ := by
  constructor
  · intro inside facet
    exact (inside facet).trans_eq ((restricted.get facet).chartLevel_eq weights total).symm
  · intro inside facet
    exact (inside facet).trans_eq ((restricted.get facet).chartLevel_eq weights total)

end Cone
end Purelib.Geometry.Surfaces.Triangulation.AffineCut
