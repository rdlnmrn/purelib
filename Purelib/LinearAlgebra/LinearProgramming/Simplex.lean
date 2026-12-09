module

public import Purelib.LinearAlgebra.LinearProgramming.PivotValue
public import Purelib.Data.Function.TerminalIteration
import Purelib.LinearAlgebra.LinearProgramming.Direction
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Algebra.Ring.Normalization
import Purelib.Data.Fin.Minimum
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Anti-cycling under Bland's rule and total Phase-II simplex on any feasible rational dictionary. -/

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.Rat.Fraction
open Purelib.Data.Fin
open Purelib.Data.List.Map
open Purelib.Data.Function.TerminalIteration

attribute [local instance 1100] instBEqOfDecidableEq instLawfulBEq

set_option genInjectivity false in
private structure Exchange {r n : Nat} (p : Program r n) (m : Nat) where
  source : Dictionary p m
  enter : Fin n
  row : Fin m
  rule : source.tableau.BlandPivot enter row

variable {m n r : Nat} {p : Program r n}

namespace Exchange

variable (a : Exchange p m)

private def leave : Fin n := a.source.tableau.basis a.row

private def target : Dictionary p m := a.source.advance a.rule

private theorem leave_mem : a.leave ∈ a.source.key.val :=
  (a.source.tableau.mem_basisSet a.source.canonical _).mpr ⟨a.row, rfl⟩

private theorem enter_absent : a.enter ∉ a.source.key.val := by
  intro mem
  obtain ⟨i, hi⟩ := (a.source.tableau.mem_basisSet a.source.canonical _).mp mem
  exact a.rule.negative.ne (hi ▸ a.source.canonical.cost i)

private theorem target_mem (j : Fin n) : j ∈ a.target.key.val ↔
    j = a.enter ∨ (j ∈ a.source.key.val ∧ j ≠ a.leave) :=
  a.source.key_exchange a.target a.enter a.row (fun _ => rfl) j

private theorem leave_absent : a.leave ∉ a.target.key.val := by
  intro mem
  rcases (a.target_mem _).mp mem with eq | ⟨_, ne⟩
  · exact a.enter_absent (eq ▸ a.leave_mem)
  · exact ne rfl

private theorem direction_basic (i : Fin m) :
    a.source.tableau.direction a.enter (a.source.tableau.basis i) = -a.source.tableau.matrix i a.enter := by
  have ne : a.source.tableau.basis i ≠ a.enter := fun hi =>
    a.enter_absent ((a.source.tableau.mem_basisSet a.source.canonical _).mpr ⟨i, hi⟩)
  unfold Tableau.direction
  rw [ite_eq_right ne, a.source.canonical.scatter_basic, zero_sub]

private theorem cost_nonnegative (b : Exchange p m) {j : Fin n} (earlier : j.val < b.enter.val) :
    0 ≤ b.source.tableau.reducedCost j :=
  le_of_not_gt (fun neg => Nat.not_le_of_lt earlier (b.rule.first j neg))

private theorem coefficient_nonpositive (i : Fin m)
    (earlier : (a.source.tableau.basis i).val < a.leave.val)
    (zero : a.source.tableau.rhs a.row = 0) (otherZero : a.source.tableau.rhs i = 0) :
    a.source.tableau.matrix i a.enter ≤ 0 := by
  apply le_of_not_gt
  intro positive
  have same : a.source.tableau.ratio a.enter a.row = a.source.tableau.ratio a.enter i := by
    unfold Tableau.ratio
    rw [zero, otherZero, Field.zero_div_direct, Field.zero_div_direct]
  exact Nat.not_le_of_lt earlier (a.rule.tie i positive same)

private theorem incompatible (b : Exchange p m) (label : b.enter = a.leave) (earlier : a.enter.val < a.leave.val)
    (zero : a.source.tableau.rhs a.row = 0)
    (points : ∀ j, a.source.tableau.basicSolution j = b.source.tableau.basicSolution j)
    (stable : ∀ j : Fin n, a.leave.val < j.val → j ∈ a.source.key.val → j ∈ b.source.key.val) : False := by
  let w := a.source.tableau.direction a.enter
  have nonneg (j : Fin n) : 0 ≤ b.source.tableau.reducedCost j * w j := by
    by_cases basicB : j ∈ b.source.key.val
    · obtain ⟨k, hk⟩ := (b.source.tableau.mem_basisSet b.source.canonical j).mp basicB
      rw [← hk, b.source.canonical.cost, Purelib.Data.Rat.Fraction.Field.zero_mul_direct]
    by_cases basicA : j ∈ a.source.key.val
    · by_cases same : j = a.leave
      · subst j
        change 0 ≤ b.source.tableau.reducedCost a.leave * a.source.tableau.direction a.enter a.leave
        rw [show a.source.tableau.direction a.enter a.leave = _ from a.direction_basic a.row, ← label]
        have neg := Order.Arithmetic.neg_lt_neg_direct a.rule.positive
        rw [show -(0 : Rational) = 0 by decide +kernel] at neg
        exact (Order.Arithmetic.mul_pos_of_neg_of_neg_direct b.rule.negative neg).le
      · have small : j.val < a.leave.val := by
          rcases Nat.lt_trichotomy j.val a.leave.val with lt | eq | gt
          · exact lt
          · exact (same (Fin.ext eq)).elim
          · exact (basicB (stable j gt basicA)).elim
        obtain ⟨i, hi⟩ := (a.source.tableau.mem_basisSet a.source.canonical j).mp basicA
        subst j
        have rhs : a.source.tableau.rhs i = 0 :=
          (a.source.canonical.scatter_basic a.source.tableau.rhs i).symm.trans
            ((points _).trans (b.source.tableau.scatter_nonbasic b.source.canonical _ basicB))
        apply Order.Arithmetic.mul_nonneg_direct (b.cost_nonnegative (label ▸ small))
        change 0 ≤ a.source.tableau.direction a.enter (a.source.tableau.basis i)
        rw [a.direction_basic]
        have pos := Order.Arithmetic.neg_le_neg_direct (a.coefficient_nonpositive i small zero rhs)
        rw [show -(0 : Rational) = 0 by decide +kernel] at pos
        exact pos
    · change 0 ≤ b.source.tableau.reducedCost j * ((if j = a.enter then 1 else 0) -
          a.source.tableau.scatter (fun i => a.source.tableau.matrix i a.enter) j)
      rw [a.source.tableau.scatter_nonbasic a.source.canonical _ basicA, Purelib.Algebra.Ring.Normalization.sub_zero]
      by_cases same : j = a.enter
      · subst j
        rw [ite_eq_left rfl, mul_one]
        exact b.cost_nonnegative (label ▸ earlier)
      · rw [ite_eq_right same, Purelib.Data.Rat.Fraction.Field.mul_zero_direct]
  have bound : 0 ≤ dot b.source.tableau.reducedCost w :=
    Purelib.Algebra.FiniteSum.Rational.Order.weight_sum_nonnegative _ nonneg
  have cost := (b.source.represents.kernel_cost w
    (a.source.represents.direction_kernel a.source.canonical a.enter)).trans
      (a.source.represents.direction_cost a.source.canonical a.enter)
  exact a.rule.negative.not_ge (cost ▸ bound)

end Exchange

private inductive PivotWalk : Dictionary p m → List (Exchange p m) → Dictionary p m → Prop where
  | nil (D : Dictionary p m) : PivotWalk D [] D
  | cons (a : Exchange p m) {xs F} (rest : PivotWalk a.target xs F) : PivotWalk a.source (a :: xs) F

namespace PivotWalk

variable {D F : Dictionary p m} {xs : List (Exchange p m)} (walk : PivotWalk D xs F)
include walk

private theorem transfer {P : Dictionary p m → Prop} (preserved : ∀ a ∈ xs, P a.source → P a.target) :
    P D → P F := by
  induction walk with
  | nil => exact id
  | cons a _ ih => exact fun h => ih (fun b hb => preserved b (.tail _ hb)) (preserved a (.head _) h)

private theorem through {P : Dictionary p m → Prop} (preserved : ∀ a ∈ xs, P a.source → P a.target)
    {a : Exchange p m} (member : a ∈ xs) : (P D → P a.source) ∧ (P a.target → P F) := by
  induction walk with
  | nil => exact nomatch member
  | @cons b ys _ rest ih =>
    have tail := fun c (hc : c ∈ ys) => preserved c (.tail b hc)
    cases member with
    | head => exact ⟨id, rest.transfer tail⟩
    | tail _ mem =>
      obtain ⟨initial, suffix⟩ := ih tail mem
      exact ⟨fun h => initial (preserved b (.head _) h), suffix⟩

private theorem objective_le : F.tableau.objective ≤ D.tableau.objective := by
  induction walk with
  | nil => exact le_rfl
  | cons a _ ih => exact ih.trans (a.source.advance_le a.rule)

private theorem flat (balanced : D.tableau.objective = F.tableau.objective) :
    ∀ a ∈ xs, a.target.tableau.objective = a.source.tableau.objective := by
  induction walk with
  | nil => intro _ mem; exact nomatch mem
  | cons a rest ih =>
    have eq := le_antisymm (a.source.advance_le a.rule) (balanced.trans_le rest.objective_le)
    intro b member
    cases member with
    | head => exact eq
    | tail _ mem => exact ih (eq.trans balanced) b mem

private theorem point_agreement (balanced : D.tableau.objective = F.tableau.objective)
    {a b : Exchange p m} (ha : a ∈ xs) (hb : b ∈ xs) (j : Fin n) :
    a.source.tableau.basicSolution j = b.source.tableau.basicSolution j := by
  let P := fun E : Dictionary p m => E.tableau.basicSolution j = D.tableau.basicSolution j
  have preserve (c : Exchange p m) (hc : c ∈ xs) (h : P c.source) : P c.target :=
    (c.source.point_of_equal c.rule (walk.flat balanced c hc) j).trans h
  exact ((walk.through preserve ha).1 rfl).trans ((walk.through preserve hb).1 rfl).symm

private theorem around {P : Dictionary p m → Prop} (back : P F → P D)
    (preserve : ∀ a ∈ xs, P a.source → P a.target) {a b : Exchange p m}
    (ha : a ∈ xs) (hb : b ∈ xs) : P a.target → P b.source := fun h =>
  (walk.through preserve hb).1 (back ((walk.through preserve ha).2 h))

private theorem enters_of_leaves (closed : D.key = F.key) {a : Exchange p m} (ha : a ∈ xs) :
    a.leave ∈ xs.map Exchange.enter := by
  by_cases found : a.leave ∈ xs.map Exchange.enter
  · exact found
  · let P := fun S : Dictionary p m => a.leave ∉ S.key.val
    have preserve (b : Exchange p m) (hb : b ∈ xs) (absent : P b.source) : P b.target := by
      intro mem
      rcases (b.target_mem _).mp mem with eq | pair
      · exact found (mem_map.mpr ⟨b, hb, eq.symm⟩)
      · exact absent pair.1
    have back : P F → P D := fun h mem => h (closed ▸ mem)
    exact (walk.around back preserve ha ha a.leave_absent a.leave_mem).elim

private theorem leaves_of_enters (closed : D.key = F.key) {a : Exchange p m} (ha : a ∈ xs) :
    a.enter ∈ xs.map Exchange.leave := by
  by_cases found : a.enter ∈ xs.map Exchange.leave
  · exact found
  · let P := fun S : Dictionary p m => a.enter ∈ S.key.val
    have preserve (b : Exchange p m) (hb : b ∈ xs) (present : P b.source) : P b.target :=
      (b.target_mem _).mpr (.inr ⟨present, fun eq => found (mem_map.mpr ⟨b, hb, eq.symm⟩)⟩)
    have back : P F → P D := by
      intro h
      change a.enter ∈ D.key.val
      rw [closed]
      exact h
    have entered := (a.target_mem a.enter).mpr (.inl rfl)
    exact (a.enter_absent (walk.around back preserve ha ha entered)).elim

private theorem no_cycle (closed : D.key = F.key) {first : Exchange p m} (nonempty : first ∈ xs) : False := by
  let labels := xs.map Exchange.leave
  have firstLabel : first.leave ∈ labels := mem_map.mpr ⟨first, nonempty, rfl⟩
  cases Minimum.choose (fun j => j ∈ labels) (fun i j => j.val ≤ i.val)
      (fun i j => Nat.le_total j.val i.val) (fun _ _ _ a b => Nat.le_trans b a) with
  | absent excluded => exact excluded _ firstLabel
  | found q present largest =>
    obtain ⟨a, ha, leave⟩ := mem_map.mp present
    obtain ⟨b, hb, enter⟩ := mem_map.mp (walk.enters_of_leaves closed ha)
    have upper (c : Exchange p m) (hc : c ∈ xs) : c.leave.val ≤ a.leave.val :=
      leave.symm ▸ largest c.leave (mem_map.mpr ⟨c, hc, rfl⟩)
    have enterLe := largest a.enter (walk.leaves_of_enters closed ha)
    have distinct : a.enter ≠ a.leave := fun eq => a.enter_absent (eq.symm ▸ a.leave_mem)
    have earlier : a.enter.val < a.leave.val := Nat.lt_of_le_of_ne (leave.symm ▸ enterLe)
      (fun eq => distinct (Fin.ext eq))
    have balanced := D.objective_of_key closed
    apply a.incompatible b enter earlier (a.source.rhs_zero_of_equal a.rule (walk.flat balanced a ha))
      (walk.point_agreement balanced ha hb)
    intro j gt basic
    let P := fun S : Dictionary p m => j ∈ S.key.val
    have preserve (c : Exchange p m) (hc : c ∈ xs) (h : P c.source) : P c.target := by
      apply (c.target_mem j).mpr
      apply Or.inr
      exact ⟨h, fun eq => Nat.not_le_of_lt gt (eq.symm ▸ upper c hc)⟩
    have back : P F → P D := by
      intro h
      change j ∈ D.key.val
      rw [closed]
      exact h
    exact walk.around back preserve ha hb (preserve a ha basic)

end PivotWalk

namespace Dictionary

private theorem excludes_past {start current : Dictionary p m} {past : List (Basis m n)}
    (history : Prefix Dictionary.step Dictionary.key start past current)
    {finish : Dictionary p m} {xs : List (Exchange p m)} (suffix : PivotWalk current xs finish) :
    finish.key ∉ past := by
  induction history generalizing xs with
  | start => intro mem; exact nomatch mem
  | @next past source future _ advance ih =>
    obtain ⟨e, l, rule, eq⟩ := source.advance_of_step advance
    subst future
    let a : Exchange p m := ⟨source, e, l, rule⟩
    have whole : PivotWalk source (a :: xs) finish := .cons a suffix
    intro member
    rcases Purelib.Data.List.Membership.mem_cons.mp member with repeated | earlier
    · exact whole.no_cycle repeated.symm (.head _)
    · exact ih whole earlier

/-- The current canonical basis has never occurred earlier along this Bland execution. -/
public theorem fresh_basis {start current : Dictionary p m} {past : List (Basis m n)}
    (history : Prefix Dictionary.step Dictionary.key start past current) : current.key ∉ past :=
  excludes_past history (.nil _)

/-- Execute feasible simplex with a checked bound of one call more than the displayed number of bases.
The returned history retains the final dictionary and the terminal certificate in the original coordinates. -/
public def runBland (D : Dictionary p m) :
    Terminal Dictionary.step Dictionary.key D ((allBases m n).length + 1) :=
  run Dictionary.step Dictionary.key D (allBases m n)
    (fun _ => mem_allBases _) fresh_basis

end Dictionary

/-- Solve a feasible dictionary by Bland's rule, returning matching primal and dual values or an improving ray. -/
public def solveBland (D : Dictionary p m) : p.PhaseTwoResult := D.runBland.answer

end Purelib.LinearAlgebra.LinearProgramming
