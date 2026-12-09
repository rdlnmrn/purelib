module

public import Purelib.Polynomial.Dense.Rational.Roots.Order
public import Purelib.Polynomial.Dense.Rational.RootCandidates.Ordered
import Purelib.Data.List.Membership
import Purelib.Polynomial.Dense.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Removing the full rational linear factors supported on a given interval. -/

public section

namespace Purelib.Polynomial.Dense.Rational.Roots

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Basic.DensePolynomial (isZero_false_of_eval_ne)
open Purelib.Data.List.Membership (mem_cons)

set_option genInjectivity false in
/-- Exact succession of full linear-factor divisions at the listed points. -/
inductive Removal : CoordinatePolynomial → List Rational → CoordinatePolynomial → Type where
  /-- Removing no factors retains the polynomial. -/
  | nil (p) : Removal p [] p
  /-- Retain the actual factor and continue with its cofactor. -/
  | cons {p r rs q} (f : FactorAt p r) (rest : Removal f.cofactor rs q) : Removal p (r :: rs) q

constructive_injectivity Removal

/-- Remove the full power at each listed coordinate by a single traversal. -/
def remove (p : CoordinatePolynomial) (nz : p.isZero = false) :
    (rs : List Rational) → (q : CoordinatePolynomial) × Removal p rs q
  | [] => ⟨p, .nil p⟩
  | r :: rs =>
    let f := factorAt p nz r
    let tail := remove f.cofactor (isZero_false_of_eval_ne f.regular) rs
    ⟨tail.1, .cons f tail.2⟩

namespace Removal

variable {p q : CoordinatePolynomial} {rs : List Rational}

/-- The residual vanishes exactly at original rational roots outside the removed list. -/
theorem zero_iff (removed : Removal p rs q) (x : Rational) :
    q.eval x = 0 ↔ p.eval x = 0 ∧ x ∉ rs := by
  induction removed with
  | nil => exact ⟨fun h => ⟨h, List.not_mem_nil⟩, And.left⟩
  | @cons p r rs q f rest ih =>
    constructor
    · intro zero
      obtain ⟨cofactor, absent⟩ := ih.mp zero
      have ne : x ≠ r := fun eq => f.regular (eq ▸ cofactor)
      exact ⟨(f.cofactor_zero_iff ne).mp cofactor, fun m => (mem_cons.mp m).elim ne absent⟩
    · rintro ⟨root, absent⟩
      have ne : x ≠ r := fun eq => absent (mem_cons.mpr (.inl eq))
      exact ih.mpr ⟨(f.cofactor_zero_iff ne).mpr root, fun m => absent (.tail _ m)⟩

/-- A complete rational-coordinate removal leaves the residual regular throughout the interval. -/
theorem residual_regular {cell : Interval.Bounds} {p q : CoordinatePolynomial} (nz : p.isZero = false)
    (removed : Removal p (RootCandidates.ordered p cell) q) {x : Rational} (inside : cell.Contains x) :
    q.eval x ≠ 0 := fun zero =>
  let h := (removed.zero_iff x).mp zero
  h.2 ((RootCandidates.mem_ordered nz cell x).mpr ⟨inside, h.1⟩)

end Removal

end Purelib.Polynomial.Dense.Rational.Roots

end
