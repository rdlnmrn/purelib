module

public import Purelib.Geometry.Space.Tetrahedron.Fiber
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Inherited affine readings on an actual subsimplex -/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

set_option genInjectivity false in
/-- The four actual smaller vertices in the original larger tetrahedron.

Each supplied smaller vertex has its own retained original barycentric
location. The certificate covers the whole smaller simplex by
composition of these convex coordinates.
-/
public structure Subsimplex (parent child : Fin 4 → Vector3 Rational) where
  /-- The four smaller vertices in the original larger order of weights. -/
  corners : Fin 4 → Barycentric
  /-- The original smaller vertices are exactly those spatial readings. -/
  corner_eq : ∀ index, (corners index).position parent = child index

namespace Subsimplex

variable {parent child : Fin 4 → Vector3 Rational}

/-- Retain the original affine reading at each actual smaller vertex. -/
@[expose] public def inherit (saved : Subsimplex parent child) (values : Fin 4 → Rational) : Fin 4 → Rational :=
  fun index => (saved.corners index).affine values

/-- Compose the smaller point's actual weights with the four retained original vertex coordinates. -/
public def embed (saved : Subsimplex parent child) (point : Barycentric) : Barycentric where
  weight := fun slot => sumFin fun index => point.weight index * (saved.corners index).weight slot
  nonnegative := fun slot => weight_sum_nonnegative _
    (fun index => Arithmetic.mul_nonneg_direct (point.nonnegative index) ((saved.corners index).nonnegative slot))
  total := by
    calc
      _ = sumFin (fun index => sumFin (fun slot => point.weight index * (saved.corners index).weight slot)) :=
        sumFin_swap _
      _ = sumFin point.weight := by
        apply sumFin_congr
        intro index
        rw [sumFin_mul_left, (saved.corners index).total, mul_one]
      _ = _ := point.total

/-- The smaller point uses the actual composed original vertex weights. -/
public theorem embed_weight (saved : Subsimplex parent child) (point : Barycentric) (slot : Fin 4) :
    (saved.embed point).weight slot = sumFin (fun index => point.weight index * (saved.corners index).weight slot) :=
  (rfl)

/-- Affine evaluation in the parent agrees with the inherited affine evaluation in the smaller simplex. -/
public theorem affine_embed (saved : Subsimplex parent child) (point : Barycentric) (values : Fin 4 → Rational) :
    (saved.embed point).affine values = point.affine (saved.inherit values) := by
  let term := fun (slot index : Fin 4) => point.weight index * ((saved.corners index).weight slot * values slot)
  calc
    _ = sumFin (fun slot => sumFin (term slot)) := by
      apply sumFin_congr
      intro slot
      rw [saved.embed_weight point slot, ← sumFin_mul_right]
      exact sumFin_congr (fun _ => by dsimp only [term]; ring1)
    _ = sumFin (fun index => sumFin (fun slot => term slot index)) := sumFin_swap term
    _ = _ := by
      apply sumFin_congr
      intro index
      exact sumFin_mul_left _ _

/-- The composed coordinates give exactly the same physical point in the parent. -/
public theorem position_embed (saved : Subsimplex parent child) (point : Barycentric) :
    (saved.embed point).position parent = point.position child := by
  have coordinate (read : Vector3 Rational → Rational) (coordinate_read : ∀ vertices (point : Barycentric),
      read (point.position vertices) = point.affine (fun index => read (vertices index))) :
      (saved.embed point).affine (fun index => read (parent index)) =
        point.affine (fun index => read (child index)) := by
    rw [saved.affine_embed]
    exact sumFin_congr (fun index =>
      congrArg (fun value => point.weight index * value)
        ((coordinate_read parent (saved.corners index)).symm.trans (congrArg read (saved.corner_eq index))))
  exact Vector3.ext (coordinate Vector3.t (fun _ _ => rfl)) (coordinate Vector3.r (fun _ _ => rfl))
    (coordinate Vector3.s (fun _ _ => rfl))

/-- The inherited exact affine section cuts the smaller simplex at the original parent zero section. -/
public theorem zero_iff (saved : Subsimplex parent child) (point : Barycentric) (values : Fin 4 → Rational) :
    point.affine (saved.inherit values) = 0 ↔ (saved.embed point).affine values = 0 :=
  ⟨fun zero => (saved.affine_embed point values).trans zero,
    fun zero => (saved.affine_embed point values).symm.trans zero⟩

end Subsimplex

end Purelib.Geometry.Space.Tetrahedron
