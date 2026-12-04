module

public import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
public import Purelib.Polynomial.Multivariate.Renaming
public import Purelib.Data.Fin.Bijection.Basic

/-! # Formal derivatives under finite variable bijections -/

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Rat.Fraction (Rational)

namespace Monomial

/-- Every entry of the zero exponent vector is zero. -/
private theorem zero_exponent : ∀ arity (index : Fin arity), (zero arity).exponent index.val = 0
  | 0, index => Fin.elim0 index
  | arity + 1, index => Fin.cases rfl (zero_exponent arity) index

/-- Read componentwise addition at the same original bounded coordinate. -/
private theorem add_exponent : ∀ {arity} (first last : Monomial arity) (index : Fin arity),
    (first.add last).exponent index.val = first.exponent index.val + last.exponent index.val
  | 0, _, _, index => Fin.elim0 index
  | _ + 1, .cons _ first, .cons _ last, index => Fin.cases rfl (add_exponent first last) index

/-- A variable contributes one at its own coordinate and zero elsewhere. -/
private theorem atom_exponent : ∀ {arity} (direction query : Fin arity),
    (atom arity direction).exponent query.val = if direction = query then 1 else 0
  | 0, direction, _ => Fin.elim0 direction
  | arity + 1, direction, query => by
    refine Fin.cases ?_ (fun tail => ?_) direction
    · refine Fin.cases rfl (fun last => ?_) query
      have distinct : (0 : Fin (arity + 1)) ≠ last.succ := fun same =>
        Nat.succ_ne_zero last.val (congrArg Fin.val same.symm)
      change (zero arity).exponent last.val = _
      rw [zero_exponent, ite_eq_right distinct]
    · refine Fin.cases ?_ (fun last => ?_) query
      · have distinct : tail.succ ≠ (0 : Fin (arity + 1)) := fun same =>
          Nat.succ_ne_zero tail.val (congrArg Fin.val same)
        change (0 : Nat) = _
        rw [ite_eq_right distinct]
      · change (atom arity tail).exponent last.val = _
        rw [atom_exponent tail last]
        by_cases same : tail = last
        · rw [ite_eq_left same, ite_eq_left (congrArg Fin.succ same)]
        · rw [ite_eq_right same, ite_eq_right (fun equal => same (Fin.ext (Nat.succ.inj (congrArg Fin.val equal))))]

/-- Repeated exponent addition multiplies the original coordinate by the power. -/
private theorem power_exponent {arity : Nat} (monomial : Monomial arity) (index : Fin arity) (count : Nat) :
    (monomial.power count).exponent index.val = monomial.exponent index.val * count := by
  induction count with
  | zero => exact zero_exponent arity index
  | succ count previous =>
    change ((monomial.power count).add monomial).exponent index.val = _
    rw [add_exponent, previous, Nat.mul_succ]

/-- A coordinate outside the image of the index map has zero renamed exponent. -/
private theorem rename_exponent_miss {target : Nat} (query : Fin target) : ∀ {source : Nat}
    (monomial : Monomial source) (mapping : Fin source → Fin target), (∀ i, mapping i ≠ query) →
    (monomial.rename mapping).exponent query.val = 0
  | 0, .nil, _, _ => zero_exponent target query
  | _ + 1, .cons count tail, mapping, absent => by
    change (((atom target (mapping 0)).power count).add (tail.rename fun i => mapping i.succ)).exponent query.val = _
    rw [add_exponent, power_exponent, atom_exponent, ite_eq_right (absent 0), Nat.zero_mul, Nat.zero_add]
    exact rename_exponent_miss query tail (fun i => mapping i.succ) (fun i => absent i.succ)

/-- An injective renaming retains the original exponent at its mapped coordinate. -/
private theorem rename_exponent {target : Nat} : ∀ {source : Nat} (monomial : Monomial source)
    (mapping : Fin source → Fin target), Function.Injective mapping → (index : Fin source) →
    (monomial.rename mapping).exponent (mapping index).val = monomial.exponent index.val
  | 0, .nil, _, _, index => Fin.elim0 index
  | _ + 1, .cons count tail, mapping, injective, index => by
    refine Fin.cases ?_ (fun coordinate => ?_) index
    · change (((atom target (mapping 0)).power count).add (tail.rename fun i => mapping i.succ)).exponent
        (mapping 0).val = count
      have absent (i : Fin _) : mapping i.succ ≠ mapping 0 := fun equal =>
        Nat.succ_ne_zero i.val (congrArg Fin.val (injective equal))
      rw [add_exponent, power_exponent, atom_exponent, ite_eq_left rfl,
        rename_exponent_miss (mapping 0) tail (fun i => mapping i.succ) absent, Nat.one_mul, Nat.add_zero]
    · change (((atom target (mapping 0)).power count).add (tail.rename fun i => mapping i.succ)).exponent
        (mapping coordinate.succ).val = tail.exponent coordinate.val
      have distinct : mapping 0 ≠ mapping coordinate.succ := fun equal =>
        Nat.succ_ne_zero coordinate.val (congrArg Fin.val (injective equal).symm)
      rw [add_exponent, power_exponent, atom_exponent, ite_eq_right distinct, Nat.zero_mul, Nat.zero_add]
      exact rename_exponent tail (fun i => mapping i.succ)
        (fun _ _ equal => Fin.ext (Nat.succ.inj (congrArg Fin.val (injective equal)))) coordinate

/-- Equal bounded exponents identify the two original finite exponent vectors. -/
private theorem eq_of_exponents : ∀ {arity : Nat} (first last : Monomial arity),
    (∀ i : Fin arity, first.exponent i.val = last.exponent i.val) → first = last
  | 0, .nil, .nil, _ => rfl
  | _ + 1, .cons _ first, .cons _ last, same =>
    congrArg₂ Monomial.cons (same 0) (eq_of_exponents first last fun i => same i.succ)

/-- The returned original exponent of a lowered monomial is its entry at the requested coordinate. -/
private theorem lower_degree : ∀ {arity : Nat} (monomial : Monomial arity) (index : Fin arity),
    (monomial.lowerExponent index).1 = monomial.exponent index.val
  | 0, .nil, index => Fin.elim0 index
  | _ + 1, .cons _ tail, index => Fin.cases rfl (lower_degree tail) index

/-- Lowering changes exactly the displayed exponent, including when that exponent is zero. -/
private theorem lower_read : ∀ {arity : Nat} (monomial : Monomial arity) (direction query : Fin arity),
    (monomial.lowerExponent direction).2.exponent query.val =
      if direction = query then monomial.exponent query.val - 1 else monomial.exponent query.val
  | 0, .nil, direction, _ => Fin.elim0 direction
  | arity + 1, .cons exponent tail, direction, query => by
    refine Fin.cases ?_ (fun first => ?_) direction
    · refine Fin.cases rfl (fun last => ?_) query
      have distinct : (0 : Fin (arity + 1)) ≠ last.succ := fun equal =>
        Nat.succ_ne_zero last.val (congrArg Fin.val equal.symm)
      change tail.exponent last.val = _
      rw [ite_eq_right distinct]
      rfl
    · refine Fin.cases ?_ (fun last => ?_) query
      · have distinct : first.succ ≠ (0 : Fin (arity + 1)) := fun equal =>
          Nat.succ_ne_zero first.val (congrArg Fin.val equal)
        change exponent = _
        rw [ite_eq_right distinct]
        rfl
      · change (tail.lowerExponent first).2.exponent last.val = _
        rw [lower_read tail first last]
        by_cases same : first = last
        · rw [ite_eq_left same, ite_eq_left (congrArg Fin.succ same)]
          rfl
        · rw [ite_eq_right same,
            ite_eq_right (fun equal => same (Fin.ext (Nat.succ.inj (congrArg Fin.val equal))))]
          rfl

/-- Lowering the mapped coordinate retains the same original exponent and the same renamed remainder. -/
private theorem lower_rename {source target : Nat} (monomial : Monomial source)
    (mapping : Bijection source target) (direction : Fin source) :
    (monomial.rename mapping.forward).lowerExponent (mapping.forward direction) =
      ((monomial.lowerExponent direction).1, (monomial.lowerExponent direction).2.rename mapping.forward) := by
  apply Prod.ext
  · rw [lower_degree, lower_degree, rename_exponent _ _ mapping.forward_injective]
  · apply eq_of_exponents
    intro query
    let coordinate := mapping.backward query
    have original : mapping.forward coordinate = query := mapping.forward_backward query
    rw [← original, lower_read, rename_exponent _ _ mapping.forward_injective,
      rename_exponent _ _ mapping.forward_injective, lower_read]
    by_cases same : direction = coordinate
    · rw [ite_eq_left (congrArg mapping.forward same), ite_eq_left same]
    · rw [ite_eq_right (fun equal => same (mapping.forward_injective equal)), ite_eq_right same]

end Monomial

namespace Term

/-- The formal derivative of one renamed term is its original formal derivative with renamed variables. -/
private theorem derivative_rename {source target : Nat} (term : Term Rational source)
    (mapping : Bijection source target) (direction : Fin source) :
    (term.rename mapping.forward).coordinateDerivative (mapping.forward direction) =
      (term.coordinateDerivative direction).rename mapping.forward := by
  change (let lowered := (term.monomial.rename mapping.forward).lowerExponent (mapping.forward direction)
    (⟨lowered.2, term.coefficient * (lowered.1 : Rational)⟩ : Term Rational target)) = _
  rw [Monomial.lower_rename]
  rfl

end Term

namespace Sparse

/-- Differentiate at the mapped variable and read the original derivative in the pullback environment. -/
public theorem eval_coordinateDerivative_rename {source target : Nat} (polynomial : Sparse Rational source)
    (mapping : Bijection source target) (direction : Fin source) (environment : Fin target → Rational) :
    ((polynomial.rename mapping.forward).coordinateDerivative (mapping.forward direction)).eval environment =
      (polynomial.coordinateDerivative direction).eval (fun index => environment (mapping.forward index)) := by
  rw [rename, eval_coordinateDerivative_ofTerms, eval_coordinateDerivative]
  induction polynomial.terms with
  | nil => rfl
  | cons term tail previous =>
    change ((term.rename mapping.forward).coordinateDerivative (mapping.forward direction)).eval environment + _ =
      (term.coordinateDerivative direction).eval (fun index => environment (mapping.forward index)) + _
    rw [Term.derivative_rename, Term.eval_rename]
    exact congrArg (_ + ·) previous

/-- Two differentiated variable slots both retain their displayed original indices under a finite bijection. -/
public theorem eval_secondCoordinateDerivative_rename {source target : Nat} (polynomial : Sparse Rational source)
    (mapping : Bijection source target) (first last : Fin source) (environment : Fin target → Rational) :
    (((polynomial.rename mapping.forward).coordinateDerivative (mapping.forward first)).coordinateDerivative
      (mapping.forward last)).eval environment =
      ((polynomial.coordinateDerivative first).coordinateDerivative last).eval
        (fun index => environment (mapping.forward index)) := by
  rw [rename, eval_secondCoordinateDerivative_ofTerms]
  rw [eval_secondCoordinateDerivative]
  induction polynomial.terms with
  | nil => rfl
  | cons term tail previous =>
    change (((term.rename mapping.forward).coordinateDerivative (mapping.forward first)).coordinateDerivative
      (mapping.forward last)).eval environment + _ =
      ((term.coordinateDerivative first).coordinateDerivative last).eval
        (fun index => environment (mapping.forward index)) + _
    rw [Term.derivative_rename, Term.derivative_rename, Term.eval_rename]
    exact congrArg (_ + ·) previous

end Sparse

end Purelib.Polynomial.Multivariate
