module

public import Purelib.Measure.Distribution.Expectation
public import Purelib.GameTheory.SimplexVector
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-! Finite coordinates for rational distributions and tabulation from a displayed probability vector. -/

public section

namespace Purelib.Measure.Distribution

open Purelib.GameTheory
open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin

variable {α : Type} {n : Nat}

private theorem tabulated_total (a : Fin n → Weighted α) :
    totalWeight (List.ofFn a) = sumFin (fun i => (a i).weight) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Data.List.OfFn.Basic.ofFn_succ, totalWeight_cons, sumFin_succ]
    exact congrArg ((a 0).weight + ·) (ih (fun i => a i.succ))

private theorem tabulated_expectation (a : Fin n → Weighted α) (f : α → Rational) :
    expectationWeight (List.ofFn a) f = sumFin (fun i => (a i).weight * f (a i).item) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Data.List.OfFn.Basic.ofFn_succ, expectationWeight, sumFin_succ]
    exact congrArg ((a 0).weight * f (a 0).item + ·) (ih (fun i => a i.succ))

/-- Build a distribution by attaching each probability coordinate to its displayed payload. -/
def ofSimplex (p : SimplexVector n) (value : Fin n → α) : Distribution α :=
  let atoms := fun i => (⟨value i, p.weight i, p.nonneg i⟩ : Weighted α)
  ⟨List.ofFn atoms, (tabulated_total atoms).trans p.sum_one⟩

/-- Tabulated expectations are finite weighted sums over the same coordinates, including repeated payloads. -/
theorem ofSimplex_expectation (p : SimplexVector n) (value : Fin n → α) (f : α → Rational) :
    (ofSimplex p value).expectation f = sumFin (fun i => p.weight i * f (value i)) :=
  tabulated_expectation (fun i => ⟨value i, p.weight i, p.nonneg i⟩) f

variable (D : Distribution α)

/-- The actual atom retained at a bounded occurrence index. -/
@[expose] def indexedAtom (i : Fin D.atoms.length) : Weighted α := D.atoms[i.val]'i.isLt

/-- The probability vector on the original list of occurrences. -/
def simplex : SimplexVector D.atoms.length :=
  { weight := fun i => (D.indexedAtom i).weight, nonneg := fun i => (D.indexedAtom i).nonnegative
    sum_one := (tabulated_total D.indexedAtom).symm.trans
      ((congrArg totalWeight (Data.List.OfFn.Basic.ofFn_getElem D.atoms)).trans D.total_one) }

/-- The probability at an occurrence is its retained rational weight. -/
theorem simplex_weight (i : Fin D.atoms.length) : D.simplex.weight i = (D.indexedAtom i).weight := (rfl)

/-- Every distribution expectation is the finite weighted sum over its original occurrences. -/
theorem indexed_expectation (f : α → Rational) :
    D.expectation f = sumFin (fun i => D.simplex.weight i * f (D.indexedAtom i).item) :=
  (congrArg (fun xs => expectationWeight xs f) (Data.List.OfFn.Basic.ofFn_getElem D.atoms).symm).trans
    (tabulated_expectation D.indexedAtom f)

/-- Expectation commutes with an exact finite sum of observables on this law. -/
theorem expectation_sumFin {n : Nat} (v : Fin n → α → Rational) :
    D.expectation (fun x => sumFin (fun i => v i x)) = sumFin (fun i => D.expectation (v i)) := by
  induction n with
  | zero => exact D.expectation_constant 0
  | succ n ih =>
    rw [sumFin_succ]
    exact (D.expectation_congr _ _ (fun x => sumFin_succ (fun i => v i x))).trans
      ((D.expectation_add _ _).trans (congrArg (D.expectation (v 0) + ·) (ih (fun i => v i.succ))))

/-- Integrating a finite probability mixture of densities mixes their individual integrals with the same weights. -/
theorem expectation_mean_mul (p : SimplexVector n) (r : Fin n → α → Rational) (f : α → Rational) :
    D.expectation (fun x => p.mean (fun i => r i x) * f x) =
      p.mean (fun i => D.expectation (fun x => r i x * f x)) := by
  calc
    _ = D.expectation (fun x => sumFin (fun i => p.weight i * (r i x * f x))) := by
      apply D.expectation_congr
      intro x
      exact (sumFin_mul_right (fun i => r i x * p.weight i) (f x)).symm.trans
        (sumFin_congr fun i => by ring1)
    _ = _ := (D.expectation_sumFin _).trans (sumFin_congr fun i =>
      (D.expectation_scale _ _).trans (Purelib.Data.Rat.Fraction.mul_comm _ _))

end Purelib.Measure.Distribution
