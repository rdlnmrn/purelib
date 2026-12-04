module

public import Purelib.RootIsolation.Exact.Build
import Purelib.Data.Int.ToNat
import Purelib.Data.Nat.Division
import Purelib.Polynomial.Winding.Box.Region.Sum
import Purelib.Tactic.QuotientFreeOmega

/-!
# Four-divisibility of clear squarefree box winding

An extraction step removes exactly four from the total remaining winding.
Nonnegativity of every retained clear cell prevents a positive remainder
smaller than four, giving a finite constructive normalization argument.
-/

namespace Purelib.RootIsolation.Exact.Divisibility

open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

private theorem total_nonnegative
    {p : CoefficientPolynomial} {ambient : Box}
    (degree : 2 ≤ p.natDegree)
    (squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate p)
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    (state : State.IsolationState p ambient) :
    0 ≤ Winding.Box.Region.Sum.totalRaw state.regions := by
  apply Winding.Box.Region.Sum.totalRaw_nonnegative
  intro region _
  exact Winding.Box.Nonnegative.Squarefree.quadrupledBoxWinding_nonnegative
    degree squarefree elimination region.refinesAmbient region.proper region.clearance

/-- A bounded nonnegative partition total is four times a natural number.

The induction takes an actual isolation state. At a positive total, its
existing extraction step retains the original cells and subtracts four;
nonnegativity of the resulting state justifies the decreasing bound.
-/
private theorem total_eq_four_mul_bounded
    {p : CoefficientPolynomial} {ambient : Box}
    (degree : 2 ≤ p.natDegree)
    (squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate p)
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    (fuel : Nat) : ∀ (state : State.IsolationState p ambient),
      Winding.Box.Region.Sum.totalRaw state.regions ≤ (fuel : Int) →
      ∃ count : Nat, Winding.Box.Region.Sum.totalRaw state.regions = 4 * (count : Int) := by
  induction fuel with
  | zero =>
      intro state bound
      have nonnegative := total_nonnegative degree squarefree elimination state
      refine ⟨0, ?_⟩
      omega0
  | succ fuel ih =>
      intro state bound
      have nonnegative := total_nonnegative degree squarefree elimination state
      if positive : 0 < Winding.Box.Region.Sum.totalRaw state.regions then
        have regionsNonnegative : ∀ region ∈ state.regions,
            0 ≤ Winding.Box.Basic.quadrupledBoxWinding p region.box := by
          intro region _
          exact Winding.Box.Nonnegative.Squarefree.quadrupledBoxWinding_nonnegative
            degree squarefree elimination region.refinesAmbient region.proper region.clearance
        let first := Step.step degree squarefree elimination state regionsNonnegative positive
        have nextNonnegative := total_nonnegative degree squarefree elimination first.next
        have nextBound : Winding.Box.Region.Sum.totalRaw first.next.regions ≤ (fuel : Int) := by
          have change := first.totalRaw_next
          omega0
        obtain ⟨count, counted⟩ := ih first.next nextBound
        refine ⟨count + 1, ?_⟩
        have change := first.totalRaw_next
        omega0
      else
        refine ⟨0, ?_⟩
        omega0

/-- A squarefree polynomial's clear proper rectangle has raw winding divisible by four.

The original axis-elimination data and boundary clearance provide the actual
finite extraction argument; no winding count or root-count equality is
supplied by the caller. This does not identify the count with root owners.
-/
public theorem raw_eq_four_mul
    {p : CoefficientPolynomial} {ambient : Box}
    (degree : 2 ≤ p.natDegree)
    (squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate p)
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    (initial : Clearance.Box.Region.ClearRegion p ambient) :
    ∃ count : Nat, Winding.Box.Basic.quadrupledBoxWinding p initial.box = 4 * (count : Int) := by
  let state := State.IsolationState.initial initial
  let raw := Winding.Box.Region.Sum.totalRaw state.regions
  have nonnegative : 0 ≤ raw := total_nonnegative degree squarefree elimination state
  have bound : raw ≤ (raw.toNat : Int) := by
    if positive : 0 < raw then
      exact (Int.ToNat.toNat_of_pos positive).symm ▸ Int.Order.le_refl raw
    else
      have zero : raw = 0 := by omega0
      rw [zero]
      exact Int.Order.le_refl 0
  obtain ⟨count, counted⟩ := total_eq_four_mul_bounded degree squarefree elimination raw.toNat state bound
  refine ⟨count, ?_⟩
  change Winding.Box.Basic.quadrupledBoxWinding p initial.box + 0 = 4 * (count : Int) at counted
  rw [Int.add_zero] at counted
  exact counted

/-- Compute the normalized winding count from the original region's raw reading. -/
@[expose] public def regionCount
    {p : CoefficientPolynomial} {ambient : Box}
    (initial : Clearance.Box.Region.ClearRegion p ambient) : Nat :=
  (Winding.Box.Basic.quadrupledBoxWinding p initial.box).toNat / 4

/-- The computed region count exactly normalizes the independent raw winding. -/
public theorem regionCount_spec
    {p : CoefficientPolynomial} {ambient : Box}
    (degree : 2 ≤ p.natDegree)
    (squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate p)
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    (initial : Clearance.Box.Region.ClearRegion p ambient) :
    Winding.Box.Basic.quadrupledBoxWinding p initial.box = 4 * (regionCount initial : Int) := by
  obtain ⟨count, counted⟩ := raw_eq_four_mul degree squarefree elimination initial
  have countEq : regionCount initial = count := by
    unfold regionCount
    rw [counted]
    change (4 * count) / 4 = count
    exact Nat.Division.mul_div_cancel_left count (by decide)
  rw [countEq]
  exact counted

/-- Isolate from the original clear rectangle using its computed winding count.

The count comes from the rectangle's own raw winding. The output is the
existing exact isolation partition, retaining the same polynomial and ambient
box; relating these tracks to a separately isolated root family is a separate
ownership comparison.
-/
@[expose] public def isolateRegion
    {p : CoefficientPolynomial} {ambient : Box}
    (degree : 2 ≤ p.natDegree)
    (squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate p)
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    (initial : Clearance.Box.Region.ClearRegion p ambient)
    (request : Option Data.Rat.Fraction.Rational := none) :
    Exact.Basic.Output p ambient (regionCount initial) :=
  Build.isolateFromRegion degree squarefree elimination initial (regionCount initial)
    (regionCount_spec degree squarefree elimination initial) request

end Purelib.RootIsolation.Exact.Divisibility
