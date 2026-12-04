module

public import Purelib.Polynomial.Multivariate.Rational.Dense
import Purelib.Polynomial.Dense.Rational.Nonzero.Search.Family
import Purelib.Data.List.Map
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Simultaneous translation of finite points away from an exact polynomial level -/

namespace Purelib.Polynomial.Multivariate.Sparse.Kronecker

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Polynomial.Dense.Rational.Nonzero.Search
open Purelib.Data.List.Map (mem_map)

/-- A positive shift smaller than the supplied tolerance avoids zero at every original listed point.

The chosen parameter gives the same positive displacement in each original
coordinate of every point. The result concerns exact zero avoidance and
therefore can be used with finite rational interior vertex banks.
-/
public def select {arity : Nat} (polynomial : Sparse Rational arity) (nonempty : polynomial.terms ≠ [])
    (points : List (Fin arity → Rational)) (tolerance : Rational) (positive : 0 < tolerance) :
    {parameter : Rational // 0 < parameter ∧ parameter < tolerance ∧
      (∀ axis, 0 < displacement polynomial parameter axis ∧ displacement polynomial parameter axis < tolerance) ∧
      ∀ point ∈ points, polynomial.eval (fun axis => point axis + displacement polynomial parameter axis) ≠ 0} := by
  let perturbed := translated polynomial
  let restrictions := points.map perturbed
  let limit := min tolerance 1
  have proper : 0 < limit := Basic.lt_min positive (by decide +kernel)
  let interval : Bounds := ⟨0, limit, proper.le⟩
  have nonzero : ∀ restricted ∈ restrictions, restricted.isZero = false := by
    intro restricted member
    obtain ⟨point, _, observation⟩ := (mem_map.mp member)
    rw [← observation]
    exact translated_nonzero polynomial point nonempty
  let retained := Family.select restrictions nonzero interval proper
  have belowTolerance := retained.property.2.1.trans_le (Basic.min_le_left tolerance 1)
  have beforeOne := retained.property.2.1.trans_le (Basic.min_le_right tolerance 1)
  refine ⟨retained.val, retained.property.1, belowTolerance, ?_, ?_⟩
  · intro axis
    exact ⟨displacement_pos polynomial axis retained.property.1,
      (displacement_le polynomial axis retained.property.1.le beforeOne.le).trans_lt belowTolerance⟩
  · intro point member
    rw [← translated_eval]
    exact retained.property.2.2 _ (mem_map.mpr ⟨point, member, rfl⟩)

end Purelib.Polynomial.Multivariate.Sparse.Kronecker
