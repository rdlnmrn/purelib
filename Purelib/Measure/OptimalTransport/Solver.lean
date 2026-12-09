module

public import Purelib.Measure.OptimalTransport.Basic
import Purelib.LinearAlgebra.LinearProgramming.BlockPairing
import Purelib.LinearAlgebra.LinearProgramming.Duality
import Purelib.GameTheory.PayoffShift
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Total exact transport optimization via standard-form LP duality and complementary slackness. -/

public section

namespace Purelib.Measure.OptimalTransport

open Purelib.GameTheory
open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.LinearProgramming
open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod addCases addCases_left addCases_right)

variable {m n : Nat}

private abbrev unit {d : Nat} (i j : Fin d) : Rational := if j = i then 1 else 0

private theorem unit_symm {d : Nat} (i j : Fin d) : unit i j = unit j i := by
  by_cases eq : i = j
  · subst j; rfl
  · exact (ite_eq_right (Ne.symm eq)).trans (ite_eq_right eq).symm

namespace TransportProblem

variable (P : TransportProblem m n)

private def program : Program (m + n) (m * n) :=
  { matrix := fun h e => addCases (fun i => unit i (divNat e)) (fun j => unit j (modNat e)) h
    rhs := addCases P.mu.weight P.nu.weight
    cost := fun e => P.cost (divNat e) (modNat e) }

private theorem row_rhs (i : Fin m) : P.program.rhs (Fin.castAdd n i) = P.mu.weight i := addCases_left _ _ i

private theorem col_rhs (j : Fin n) : P.program.rhs (Fin.natAdd m j) = P.nu.weight j := addCases_right _ _ j

private theorem row_cell (i k : Fin m) (j : Fin n) :
    P.program.matrix (Fin.castAdd n i) (Fin.mkDivMod k j) = unit i k :=
  (addCases_left (fun a => unit a (divNat (Fin.mkDivMod k j))) (fun b => unit b (modNat (Fin.mkDivMod k j))) i).trans
    (congrArg (unit i) (divNat_mkDivMod k j))

private theorem col_cell (j l : Fin n) (i : Fin m) :
    P.program.matrix (Fin.natAdd m j) (Fin.mkDivMod i l) = unit j l :=
  (addCases_right (fun a => unit a (divNat (Fin.mkDivMod i l))) (fun b => unit b (modNat (Fin.mkDivMod i l))) j).trans
    (congrArg (unit j) (modNat_mkDivMod i l))

private theorem row_action (x : Fin (m * n) → Rational) (i : Fin m) :
    dot (P.program.matrix (Fin.castAdd n i)) x = sumFin (fun j => x (Fin.mkDivMod i j)) := by
  unfold dot
  rw [sumFin_product, sumFin_swap]
  apply sumFin_congr
  intro j
  exact (sumFin_congr fun k => congrArg (· * x (Fin.mkDivMod k j)) (P.row_cell i k j)).trans
    (dot_unit_left i (fun k => x (Fin.mkDivMod k j)))

private theorem col_action (x : Fin (m * n) → Rational) (j : Fin n) :
    dot (P.program.matrix (Fin.natAdd m j)) x = sumFin (fun i => x (Fin.mkDivMod i j)) := by
  unfold dot
  rw [sumFin_product]
  apply sumFin_congr
  intro i
  exact (sumFin_congr fun l => congrArg (· * x (Fin.mkDivMod i l)) (P.col_cell j l i)).trans
    (dot_unit_left j (fun l => x (Fin.mkDivMod i l)))

private theorem dual_column (y : Fin (m + n) → Rational) (i : Fin m) (j : Fin n) :
    dot y (fun h => P.program.matrix h (Fin.mkDivMod i j)) = y (Fin.castAdd n i) + y (Fin.natAdd m j) := by
  unfold dot
  rw [sumFin_split (left := m) (right := n)]
  apply congrArg₂ (· + ·)
  · exact (sumFin_congr fun k => congrArg (y (Fin.castAdd n k) * ·) ((P.row_cell k i j).trans (unit_symm k i))).trans
      (dot_unit_right (fun k => y (Fin.castAdd n k)) i)
  · exact (sumFin_congr fun l => congrArg (y (Fin.natAdd m l) * ·) ((P.col_cell l j i).trans (unit_symm l j))).trans
      (dot_unit_right (fun l => y (Fin.natAdd m l)) j)

private theorem cost_cell (i : Fin m) (j : Fin n) : P.program.cost (Fin.mkDivMod i j) = P.cost i j :=
  congrArg₂ P.cost (divNat_mkDivMod i j) (modNat_mkDivMod i j)

private theorem cost_value (x : Fin (m * n) → Rational) :
    dot P.program.cost x = sumFin (fun i => dot (P.cost i) (fun j => x (Fin.mkDivMod i j))) :=
  (sumFin_product m n _).trans (sumFin_congr fun i => sumFin_congr fun j =>
    congrArg (· * x (Fin.mkDivMod i j)) (P.cost_cell i j))

private theorem potential_value (y : Fin (m + n) → Rational) : dot y P.program.rhs =
    dot (fun i => y (Fin.castAdd n i)) P.mu.weight + dot (fun j => y (Fin.natAdd m j)) P.nu.weight :=
  dot_blocks_right y P.mu.weight P.nu.weight

private def plan (x : P.program.PrimalSolution) : TransportPlan P :=
  { pi := fun i j => x.point (Fin.mkDivMod i j), nonnegative := fun i j => x.feasible.1 (Fin.mkDivMod i j)
    rowSums := fun i => (P.row_action _ i).symm.trans ((x.feasible.2 _).trans (P.row_rhs i))
    colSums := fun j => (P.col_action _ j).symm.trans ((x.feasible.2 _).trans (P.col_rhs j)) }

private theorem plan_cost (x : P.program.PrimalSolution) : (P.plan x).totalCost = dot P.program.cost x.point :=
  (P.cost_value _).symm

private def potentials (y : P.program.DualSolution) : DualPotentials P :=
  { u := fun i => y.point (Fin.castAdd n i), v := fun j => y.point (Fin.natAdd m j)
    feasible := fun i j => (P.dual_column y.point i j).symm.trans_le
      ((y.feasible (Fin.mkDivMod i j)).trans_eq (P.cost_cell i j)) }

private theorem potentials_value (y : P.program.DualSolution) :
    (P.potentials y).dualValue = dot y.point P.program.rhs :=
  (P.potential_value _).symm

/-- Constant source potential at the attained least cost is feasible for arbitrary signed route costs. -/
def floorPotentials : DualPotentials P :=
  let floor := PayoffMinimum.find P.cost P.mu.size_pos P.nu.size_pos
  { u := fun _ => P.cost floor.row floor.column, v := fun _ => 0
    feasible := fun i j => (add_zero _).trans_le (floor.least i j) }

end TransportProblem

private def TransportPlan.primal {P : TransportProblem m n} (t : TransportPlan P) : P.program.PrimalSolution := by
  let x := fun e : Fin (m * n) => t.pi (divNat e) (modNat e)
  have cell (i : Fin m) (j : Fin n) : x (Fin.mkDivMod i j) = t.pi i j :=
    congrArg₂ t.pi (divNat_mkDivMod i j) (modNat_mkDivMod i j)
  refine ⟨x, fun e => t.nonnegative _ _, fun h => ?_⟩
  rcases Data.Fin.addCases_split h with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact (P.row_action x i).trans ((sumFin_congr (cell i)).trans ((t.rowSums i).trans (P.row_rhs i).symm))
  · exact (P.col_action x j).trans ((sumFin_congr fun i => cell i j).trans ((t.colSums j).trans (P.col_rhs j).symm))

private theorem TransportPlan.primal_cell {P : TransportProblem m n} (t : TransportPlan P) (i : Fin m) (j : Fin n) :
    t.primal.point (Fin.mkDivMod i j) = t.pi i j :=
  congrArg₂ t.pi (divNat_mkDivMod i j) (modNat_mkDivMod i j)

private theorem TransportPlan.primal_value {P : TransportProblem m n} (t : TransportPlan P) :
    dot P.program.cost t.primal.point = t.totalCost :=
  (P.cost_value _).trans (sumFin_congr fun i => sumFin_congr fun j => congrArg (P.cost i j * ·) (t.primal_cell i j))

private def DualPotentials.dual {P : TransportProblem m n} (d : DualPotentials P) : P.program.DualSolution := by
  let y := addCases d.u d.v
  refine ⟨y, fun e => ?_⟩
  let i := divNat e
  let j := modNat e
  have cell := P.dual_column y i j
  have cost := P.cost_cell i j
  have eq : Fin.mkDivMod i j = e := Data.Fin.mkDivMod_divNat_modNat e
  rw [eq] at cell cost
  exact cell.trans_le (((congrArg₂ (· + ·) (addCases_left d.u d.v i) (addCases_right d.u d.v j)).trans_le
    (d.feasible i j)).trans_eq cost.symm)

private theorem DualPotentials.dual_value {P : TransportProblem m n} (d : DualPotentials P) :
    dot d.dual.point P.program.rhs = d.dualValue :=
  (P.potential_value _).trans (congrArg₂ (· + ·)
    (sumFin_congr fun i => congrArg (· * P.mu.weight i) (addCases_left d.u d.v i))
    (sumFin_congr fun j => congrArg (· * P.nu.weight j) (addCases_right d.u d.v j)))

private theorem DualPotentials.dual_cell {P : TransportProblem m n} (d : DualPotentials P) (i : Fin m) (j : Fin n) :
    dot d.dual.point (fun h => P.program.matrix h (Fin.mkDivMod i j)) = d.u i + d.v j :=
  (P.dual_column _ i j).trans (congrArg₂ (· + ·) (addCases_left _ _ i) (addCases_right _ _ j))

/-- Solve the marginal equations at arbitrary rational costs and return attaining shipments and feasible potentials. -/
def solveOptimalTransport (P : TransportProblem m n) : OptimalTransportCertificate P :=
  let opt := P.program.solveFeasible ⟨P.productPlan.primal⟩ ⟨P.floorPotentials.dual⟩
  ⟨P.plan opt.primal, P.potentials opt.dual,
    (P.plan_cost opt.primal).trans (opt.matched.trans (P.potentials_value opt.dual).symm)⟩

/-- A feasible plan and potentials attain the same value exactly when each positively used route is tight. -/
theorem TransportPlan.totalCost_eq_iff {P : TransportProblem m n} (t : TransportPlan P) (d : DualPotentials P) :
    t.totalCost = d.dualValue ↔ ∀ i j, 0 < t.pi i j → d.u i + d.v j = P.cost i j := by
  constructor
  · intro equalCost i j positive
    have matched := t.primal_value.trans (equalCost.trans d.dual_value.symm)
    have slack := ((complementary_slackness_iff t.primal d.dual).mp matched) (Fin.mkDivMod i j)
    rw [t.primal_cell, P.cost_cell, d.dual_cell] at slack
    by_cases equal : d.u i + d.v j = P.cost i j
    · exact equal
    · have gap := Order.Arithmetic.sub_pos_direct (lt_of_le_of_ne (d.feasible i j) equal)
      exact ((Order.Arithmetic.mul_pos_direct positive gap).ne' slack).elim
  · intro tight
    refine Eq.trans (sumFin_congr fun i => sumFin_congr fun j => ?_) (d.pairing t)
    by_cases positive : 0 < t.pi i j
    · exact congrArg (· * t.pi i j) (tight i j positive).symm
    · have zero := le_antisymm (le_of_not_gt positive) (t.nonnegative i j)
      rw [zero, Purelib.Data.Rat.Fraction.Field.mul_zero_direct, Purelib.Data.Rat.Fraction.Field.mul_zero_direct]

/-- On every positively used shipment route, the two reported potentials add up to its exact cost. -/
theorem OptimalTransportCertificate.complementary_slackness {P : TransportProblem m n}
    (cert : OptimalTransportCertificate P) (i : Fin m) (j : Fin n) (positive : 0 < cert.plan.pi i j) :
    cert.potentials.u i + cert.potentials.v j = P.cost i j :=
  ((cert.plan.totalCost_eq_iff cert.potentials).mp cert.strong_duality) i j positive

end Purelib.Measure.OptimalTransport

end
