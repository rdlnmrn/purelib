module

public import Purelib.GameTheory.SimplexVector
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Finite rational transport plans, dual potentials, invariance laws, and optimality certificates. -/

public section

namespace Purelib.Measure.OptimalTransport

open Purelib.GameTheory
open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.LinearProgramming

variable {m n : Nat}

set_option genInjectivity false in
/-- Two displayed probability marginals and the cost of transporting mass between each pair of positions. -/
structure TransportProblem (m n : Nat) where
  /-- Required masses on the first support. -/ mu : SimplexVector m
  /-- Required masses on the second support. -/ nu : SimplexVector n
  /-- Unit cost at the original ordered pair. -/ cost : Fin m → Fin n → Rational

set_option genInjectivity false in
/-- A nonnegative shipping table with exactly the prescribed rational row and column masses. -/
structure TransportPlan (P : TransportProblem m n) where
  /-- Mass shipped along each ordered pair. -/ pi : Fin m → Fin n → Rational
  /-- Each shipment is nonnegative. -/ nonnegative : ∀ i j, 0 ≤ pi i j
  /-- Total shipments from each source. -/ rowSums : ∀ i, sumFin (pi i) = P.mu.weight i
  /-- Total receipts at each destination. -/ colSums : ∀ j, sumFin (fun i => pi i j) = P.nu.weight j

set_option genInjectivity false in
/-- Two potential functions whose sum bounds the cost of every individual route from below. -/
structure DualPotentials (P : TransportProblem m n) where
  /-- Source potentials in original row order. -/ u : Fin m → Rational
  /-- Destination potentials in original column order. -/ v : Fin n → Rational
  /-- The pointwise dual inequalities. -/ feasible : ∀ i j, u i + v j ≤ P.cost i j

variable {P : TransportProblem m n}

/-- Sum of unit costs weighted by the actual shipments. -/
@[expose] def TransportPlan.totalCost (t : TransportPlan P) : Rational := sumFin fun i => dot (P.cost i) (t.pi i)

/-- Sum of both potentials against their prescribed marginals. -/
@[expose] def DualPotentials.dualValue (d : DualPotentials P) : Rational := dot d.u P.mu.weight + dot d.v P.nu.weight

/-- Independent shipments realize every pair of displayed probability marginals. -/
def TransportProblem.productPlan (P : TransportProblem m n) : TransportPlan P :=
  { pi := fun i j => P.mu.weight i * P.nu.weight j
    nonnegative := fun i j => Order.Arithmetic.mul_nonneg_direct (P.mu.nonneg i) (P.nu.nonneg j)
    rowSums := fun i => (sumFin_mul_left _ _).trans ((congrArg (P.mu.weight i * ·) P.nu.sum_one).trans (mul_one _))
    colSums := fun j => (sumFin_mul_right _ _).trans
      ((congrArg (· * P.nu.weight j) P.mu.sum_one).trans (Purelib.Data.Rat.Fraction.one_mul _)) }

/-- Integrating an additive pair of functions over any transport plan depends only on its marginals. -/
theorem TransportPlan.pair_potentials (t : TransportPlan P) (a : Fin m → Rational) (b : Fin n → Rational) :
    sumFin (fun i => dot (fun j => a i + b j) (t.pi i)) = dot a P.mu.weight + dot b P.nu.weight := by
  have split (i : Fin m) : dot (fun j => a i + b j) (t.pi i) = a i * P.mu.weight i + dot b (t.pi i) := by
    calc
      _ = sumFin (fun j => a i * t.pi i j + b j * t.pi i j) := sumFin_congr fun j => _root_.add_mul _ _ _
      _ = _ := by rw [sumFin_add, sumFin_mul_left, t.rowSums]; rfl
  have cols : sumFin (fun i => dot b (t.pi i)) = dot b P.nu.weight :=
    (sumFin_swap _).trans (sumFin_congr fun j => (sumFin_mul_left _ _).trans (congrArg (b j * ·) (t.colSums j)))
  exact (sumFin_congr split).trans ((sumFin_add _ _).trans (congrArg (_ + ·) cols))

/-- Integrating both potentials over any transport plan gives their prescribed marginal value. -/
theorem DualPotentials.pairing (d : DualPotentials P) (t : TransportPlan P) :
    sumFin (fun i => dot (fun j => d.u i + d.v j) (t.pi i)) = d.dualValue :=
  t.pair_potentials d.u d.v

/-- Adding separable marginal potentials to the cost shifts every transport plan's cost by the same constant. -/
theorem TransportPlan.totalCost_shift (t : TransportPlan P) (a : Fin m → Rational) (b : Fin n → Rational) :
    sumFin (fun i => dot (fun j => P.cost i j + (a i + b j)) (t.pi i)) =
      t.totalCost + (dot a P.mu.weight + dot b P.nu.weight) := by
  have split (i : Fin m) : dot (fun j => P.cost i j + (a i + b j)) (t.pi i) =
      dot (P.cost i) (t.pi i) + dot (fun j => a i + b j) (t.pi i) :=
    (sumFin_congr fun j => _root_.add_mul _ _ _).trans (sumFin_add _ _)
  exact (sumFin_congr split).trans ((sumFin_add _ _).trans (congrArg (t.totalCost + ·) (t.pair_potentials a b)))

/-- Nonnegative route costs imply a nonnegative total transport cost. -/
theorem TransportPlan.totalCost_nonneg (t : TransportPlan P) (nn : ∀ i j, 0 ≤ P.cost i j) : 0 ≤ t.totalCost :=
  Purelib.Algebra.FiniteSum.Rational.Order.weight_sum_nonnegative _ fun i =>
    Purelib.Algebra.FiniteSum.Rational.Order.weight_sum_nonnegative _ fun j =>
      Order.Arithmetic.mul_nonneg_direct (nn i j) (t.nonnegative i j)

/-- Every feasible pair of potentials bounds the cost of every feasible shipping plan from below. -/
theorem dualValue_le_totalCost (d : DualPotentials P) (t : TransportPlan P) : d.dualValue ≤ t.totalCost :=
  (d.pairing t).symm.trans_le (Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le
    (fun i => dot_le (d.feasible i) (t.nonnegative i)))

set_option genInjectivity false in
/-- A transport plan and a pair of feasible potentials attaining exactly the same value. -/
structure OptimalTransportCertificate (P : TransportProblem m n) where
  /-- Original nonnegative shipments. -/ plan : TransportPlan P
  /-- Lower-bound witnesses for every original route. -/ potentials : DualPotentials P
  /-- The lower bound is attained. -/ strong_duality : plan.totalCost = potentials.dualValue

namespace OptimalTransportCertificate

/-- No competing plan for the same marginals has a smaller cost. -/
theorem optimal (cert : OptimalTransportCertificate P) (other : TransportPlan P) :
    cert.plan.totalCost ≤ other.totalCost :=
  cert.strong_duality.trans_le (dualValue_le_totalCost cert.potentials other)

/-- No competing pair of feasible potentials attains a larger dual value. -/
theorem dual_optimal (cert : OptimalTransportCertificate P) (other : DualPotentials P) :
    other.dualValue ≤ cert.potentials.dualValue :=
  (dualValue_le_totalCost other cert.plan).trans_eq cert.strong_duality

/-- Any two optimal transport certificates for the same problem attain the same optimal cost. -/
theorem value_eq (c₁ c₂ : OptimalTransportCertificate P) : c₁.plan.totalCost = c₂.plan.totalCost :=
  le_antisymm (c₁.optimal c₂.plan) (c₂.optimal c₁.plan)

/-- Pointwise smaller route costs on the same marginals yield a smaller or equal optimal transport cost. -/
theorem cost_mono {mu : SimplexVector m} {nu : SimplexVector n} {c₁ c₂ : Fin m → Fin n → Rational}
    (le : ∀ i j, c₁ i j ≤ c₂ i j)
    (cert₁ : OptimalTransportCertificate ⟨mu, nu, c₁⟩)
    (cert₂ : OptimalTransportCertificate ⟨mu, nu, c₂⟩) :
    cert₁.plan.totalCost ≤ cert₂.plan.totalCost := by
  let plan₁ : TransportPlan ⟨mu, nu, c₁⟩ :=
    ⟨cert₂.plan.pi, cert₂.plan.nonnegative, cert₂.plan.rowSums, cert₂.plan.colSums⟩
  have compare : plan₁.totalCost ≤ cert₂.plan.totalCost :=
    Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le fun i =>
      dot_le (le i) (cert₂.plan.nonnegative i)
  exact (cert₁.optimal plan₁).trans compare

end OptimalTransportCertificate

end Purelib.Measure.OptimalTransport

end
