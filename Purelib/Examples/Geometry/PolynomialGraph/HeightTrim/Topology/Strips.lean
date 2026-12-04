module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Truncation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation
-- The exact coverage proof reads the previously proved profile membership equivalence.
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Two original rational chart banks of the nonrational height trim's finite disk -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment_zero)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {depth : Nat} (saved : Slab unit depth)

/-- The left rectangle is the unchanged part of the unit square before the rational top meet. -/
@[expose] public def diskLeftBox : Box :=
  ⟨0, 1 / 2, 0, 1, by decide +kernel, by decide +kernel⟩

/-- The exact original rational ordinate on the clipped right bank. -/
@[expose] public def levelGraph : RationalFunction 2 :=
  let x : Sparse Rational 2 := Sparse.atom 0
  let square := x.mul x
  ⟨(Sparse.constant (1 / 2)).sub square, square⟩

/-- A positive abscissa keeps the original level graph's denominator away from zero. -/
private theorem levelGraph_defined {x : Rational} (positive : 0 < x) :
    levelGraph.Defined (⟨x, 0⟩ : Point Rational).environment := by
  unfold RationalFunction.Defined
  change ((Sparse.atom 0 : Sparse Rational 2).mul (Sparse.atom 0)).eval _ ≠ 0
  rw [Sparse.eval_mul, Sparse.eval_atom, environment_zero]
  exact (Arithmetic.mul_pos_direct positive positive).ne'

/-- The same quotient evaluates to the original arc ordinate. -/
private theorem levelGraph_read {x : Rational} (positive : 0 < x) :
    levelGraph.eval (⟨x, 0⟩ : Point Rational).environment = (levelPoint x).y := by
  unfold RationalFunction.eval
  change ((Sparse.constant (1 / 2 : Rational)).sub
      ((Sparse.atom 0 : Sparse Rational 2).mul (Sparse.atom 0))).eval _ /
    ((Sparse.atom 0 : Sparse Rational 2).mul (Sparse.atom 0)).eval _ = _
  rw [Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_mul, Sparse.eval_atom, environment_zero]
  change ((1 / 2 : Rational) - x * x) / (x * x) = (1 / 2 : Rational) / (x * x) - 1
  have nonzero := (Arithmetic.mul_pos_direct positive positive).ne'
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  have cancel := Fraction.Field.div_mul_cancel_of_ne (1 / 2 : Rational) (x * x) nonzero
  calc
    _ = (1 / 2 : Rational) - x * x := rfl
    _ = ((1 / 2 : Rational) / (x * x) * (x * x)) - x * x := by rw [cancel]
    _ = _ := by ring1

/-- The right strip uses the unchanged original bottom and level graph between the actual retained endpoints. -/
@[expose] public def diskRightStrip : GraphStrip :=
  ⟨⟨1 / 2, saved.lower.interval.lower, saved.refines.1.1⟩, .constant 0, levelGraph⟩

/-- The two exact finite chart banks are the left rectangle and the curved right strip. -/
public def diskStrip (bank : Fin 2) : GraphStrip :=
  if bank.val = 0 then GraphStrip.ofBox diskLeftBox else saved.diskRightStrip

/-- Read the original left strip from its bounded bank. -/
public theorem diskStrip_left : saved.diskStrip 0 = GraphStrip.ofBox diskLeftBox := by
  unfold diskStrip
  rw [ite_eq_left (show (0 : Fin 2).val = (0 : Nat) by decide +kernel)]

/-- Read the exact curved strip from its bounded bank. -/
public theorem diskStrip_right : saved.diskStrip 1 = saved.diskRightStrip := by
  unfold diskStrip
  rw [ite_eq_right (by decide +kernel : (1 : Fin 2).val ≠ 0)]

/-- There are exactly the two original banks in the finite disk. -/
private theorem bank_cases : ∀ bank : Fin 2, bank = 0 ∨ bank = 1 := by decide +kernel

/-- Both original strips have positive horizontal width whenever the original curved side is nonstationary. -/
public theorem diskStrip_proper (proper : (1 / 2 : Rational) < saved.lower.interval.lower) (bank : Fin 2) :
    (saved.diskStrip bank).horizontal.lower < (saved.diskStrip bank).horizontal.upper := by
  rcases bank_cases bank with rfl | rfl
  · rw [saved.diskStrip_left]
    decide +kernel
  · rw [saved.diskStrip_right]
    exact proper

/-- Both actual banks use the same original zero lower ordinate. -/
public theorem diskStrip_lowerAt (bank : Fin 2) (x : Rational) : (saved.diskStrip bank).lowerAt x = 0 := by
  rcases bank_cases bank with rfl | rfl
  · rw [saved.diskStrip_left]
    exact GraphStrip.ofBox_lowerAt _ _
  · rw [saved.diskStrip_right]
    exact RationalFunction.eval_constant _ _

/-- The abscissa from either original bank stays in the exact truncated interval. -/
public theorem diskStrip_horizontal (bank : Fin 2) {x : Rational}
    (belongs : (saved.diskStrip bank).horizontal.Contains x) :
    0 ≤ x ∧ x ≤ saved.lower.interval.lower := by
  rcases bank_cases bank with rfl | rfl
  · rw [saved.diskStrip_left] at belongs
    exact ⟨belongs.1, belongs.2.trans saved.refines.1.1⟩
  · rw [saved.diskStrip_right] at belongs
    exact ⟨(show (0 : Rational) ≤ 1 / 2 by decide +kernel).trans belongs.1, belongs.2⟩

/-- The original top wall is the same exact profile read from its owning chart. -/
public theorem diskStrip_upperAt (bank : Fin 2) {x : Rational}
    (belongs : (saved.diskStrip bank).horizontal.Contains x) :
    (saved.diskStrip bank).upperAt x = profile x := by
  rcases bank_cases bank with rfl | rfl
  · rw [saved.diskStrip_left, GraphStrip.ofBox_upperAt, profile_before (saved.diskStrip_left ▸ belongs).2]
    rfl
  · let inside : saved.diskRightStrip.horizontal.Contains x := saved.diskStrip_right ▸ belongs
    have positive := (show (0 : Rational) < 1 / 2 by decide +kernel).trans_le inside.1
    rw [saved.diskStrip_right, profile_after inside.1]
    exact levelGraph_read positive

/-- All coefficient denominators and vertical widths are analytically certified on the original banks. -/
public theorem diskStrip_regular (bank : Fin 2) : (saved.diskStrip bank).Regular := by
  constructor
  · intro x inside
    rcases bank_cases bank with rfl | rfl
    · rw [saved.diskStrip_left]
      exact RationalFunction.defined_constant _ _
    · rw [saved.diskStrip_right]
      exact RationalFunction.defined_constant _ _
  · intro x inside
    rcases bank_cases bank with rfl | rfl
    · rw [saved.diskStrip_left]
      exact RationalFunction.defined_constant _ _
    · rw [saved.diskStrip_right] at inside ⊢
      exact levelGraph_defined ((show (0 : Rational) < 1 / 2 by decide +kernel).trans_le inside.1)
  · intro x inside
    rw [saved.diskStrip_lowerAt, saved.diskStrip_upperAt bank inside]
    exact saved.profile_positive (saved.diskStrip_horizontal bank inside).2

/-- Both rational charts read the exact earlier truncation transport on all their original clocks. -/
public theorem diskStrip_forward (bank : Fin 2) (point : Point Rational)
    (belongs : (saved.diskStrip bank).horizontal.Contains point.x) :
    (saved.diskStrip bank).forward.eval point = truncationLift point := by
  rw [GraphStrip.forward_eval (saved.diskStrip_regular bank) point belongs,
    saved.diskStrip_lowerAt, saved.diskStrip_upperAt bank belongs]
  refine Point.ext rfl ?_
  change 0 + point.y * (profile point.x - 0) = profile point.x * point.y
  ring1

/-- The union of the two original rational banks is precisely the independent original ambient trim at this stage. -/
public theorem diskStrip_covers (point : Point Rational) :
    saved.Truncated point ↔ ∃ bank : Fin 2, (saved.diskStrip bank).Contains point := by
  constructor
  · intro inside
    have original := (trimmed_position point).mp inside.1
    have upper := (profile_le_iff original.1.1).mpr ⟨original.1.2.2.2, original.2⟩
    have bankAt (bank : Fin 2) (belongs : (saved.diskStrip bank).horizontal.Contains point.x) :
        (saved.diskStrip bank).Contains point :=
      ⟨belongs, (saved.diskStrip_lowerAt bank point.x).symm ▸ original.1.2.2.1,
        (saved.diskStrip_upperAt bank belongs).symm ▸ upper⟩
    by_cases split : point.x ≤ 1 / 2
    · exact ⟨0, bankAt 0 (saved.diskStrip_left.symm ▸ ⟨original.1.1, split⟩)⟩
    · exact ⟨1, bankAt 1 (saved.diskStrip_right.symm ▸ ⟨(Arithmetic.lt_of_not_ge_direct split).le, inside.2⟩)⟩
  · rintro ⟨bank, inside⟩
    have belongs := saved.diskStrip_horizontal bank inside.1
    have lower : 0 ≤ point.y := (saved.diskStrip_lowerAt bank point.x) ▸ inside.2.1
    have upper : point.y ≤ profile point.x := (saved.diskStrip_upperAt bank inside.1) ▸ inside.2.2
    have original := (profile_le_iff belongs.1).mp upper
    exact ⟨(trimmed_position point).mpr
      ⟨⟨belongs.1, belongs.2.trans (saved.lower.interval.valid.trans saved.refines.1.2), lower, original.1⟩,
        original.2⟩, belongs.2⟩

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
