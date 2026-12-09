module

public import Purelib.Data.Relation.Refinement
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Fibre
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Refinement
public import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Variation
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Parameter-path continuation and constructive Weyl Lipschitz bounds

Introduces the matrix-independent interval separation relation `IntervalDisjoint`
and `PathEigenvalueFibre A hA` so `Purelib.Data.Relation.Refinement`
operates directly across parameter-varying Hermitian matrices `H(t₀)` and `H(t₁)`.
Constructs separating rational threshold grids (`SeparatingGrid`), lifts
`IntervalClearance` into `Relation.Refinement` continuation morphisms
(`continueAcrossStep`, `regridAtSharedPoint`, `ContinuationChain`), and proves
the constructive ordered Weyl eigenvalue evaluator and Lipschitz inequality.
-/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Fraction.Cast.Order
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Relation
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix.Multiplication (scaleIdentity scaleIdentity_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.LinearAlgebra.SpectralFlow.Crossings

/-! ## 1. Parameter-varying eigenvalue fibre with matrix-independent separation -/

set_option genInjectivity false in
/-- Matrix-independent interval disjointness certificate between two eigenvalue enclosure
candidates via an explicit rational separator `separator`. -/
structure IntervalDisjoint (left right : EigenvalueCandidate) : Type where
  /-- Rational separating threshold between the two intervals. -/
  separator : Rational
  /-- Either `left.upper ≤ separator ≤ right.lower` or `right.upper ≤ separator ≤ left.lower`. -/
  disjoint : (left.upper ≤ separator ∧ separator ≤ right.lower) ∨
    (right.upper ≤ separator ∧ separator ≤ left.lower)

constructive_injectivity IntervalDisjoint

/-- Parameter-varying Hermitian eigenvalue fibre using matrix-independent `IntervalDisjoint`
separation so `Relation.Refinement` connects fibres at distinct parameters `t₀` and `t₁`. -/
abbrev PathEigenvalueFibre {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A) : Type :=
  Fibre EigenvalueCandidate IntervalDisjoint (EigenvalueWitness A hA)

/-- Every `EigenvalueSeparated A hA` witness forgets to `IntervalDisjoint`. -/
@[expose] def EigenvalueSeparated.toIntervalDisjoint {n : Nat} {A : SquareMatrix Canonical n}
    {hA : IsHermitian A} {a b : EigenvalueCandidate} (sep : EigenvalueSeparated A hA a b) :
    IntervalDisjoint a b :=
  ⟨sep.separator, sep.disjoint⟩

/-- Lift any `SpectralPartition A hA` to a `PathEigenvalueFibre A hA` compatible with
cross-parameter `Relation.Refinement` morphisms. -/
@[expose] def SpectralPartition.toPathFibre {n : Nat} {A : SquareMatrix Canonical n}
    {hA : IsHermitian A} (part : SpectralPartition A hA) : PathEigenvalueFibre A hA :=
  Fibre.ofPairwiseSeparated part.windows.length
    (fun i => (part.windows[i.val]).candidate)
    (fun i => (part.windows[i.val]).witness)
    (fun l r hNe => (part.separatedOfNe l r hNe).toIntervalDisjoint)

/-- Total-multiplicity conservation on `PathEigenvalueFibre`. -/
theorem SpectralPartition.totalMultiplicity_pathFibre {n : Nat} {A : SquareMatrix Canonical n}
    {hA : IsHermitian A} (part : SpectralPartition A hA) :
    sumFinNat (fun i : Fin part.toPathFibre.count => (part.toPathFibre.candidate i).multiplicity) = n :=
  (sumFinNat_windowListMultiplicity part.windows).trans part.totalMultiplicity

/-! ## 2. Threshold clearance invariance along a polynomial piece -/

/-- Along an interval where `H(t) - μ I` carries `IntervalClearance`, `negInertiaAt (H t) μ`
is constant and equals its value at the left endpoint `lower`. -/
theorem negInertiaAt_const_of_clearance {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {μ lower upper : Rational} {ordered : lower ≤ upper}
    (cert : IntervalClearance (shiftScalarPiece piece μ) (shiftScalarPiece_hermitian hermitian μ)
      lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) :
    negInertiaAt (piece.eval t) (piece.eval_hermitian hermitian t) μ =
      negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower) μ := by
  have hAt := cert.signCounts_at t inside
  have hT := signCounts_eq_of_matrix_eq (shiftScalarPiece_eval piece μ t)
    ((shiftScalarPiece piece μ).eval_hermitian (shiftScalarPiece_hermitian hermitian μ) t)
    (isHermitian_shiftHermitian (piece.eval_hermitian hermitian t) μ)
  have hL := signCounts_eq_of_matrix_eq (shiftScalarPiece_eval piece μ lower)
    ((shiftScalarPiece piece μ).eval_hermitian (shiftScalarPiece_hermitian hermitian μ) lower)
    (isHermitian_shiftHermitian (piece.eval_hermitian hermitian lower) μ)
  exact congrArg SignCounts.negative (hT.symm.trans (hAt.trans hL))

/-- Along an interval where `H(t) - μ I` carries `IntervalClearance`, `zeroInertiaAt (H t) μ = 0`. -/
theorem zeroInertiaAt_eq_zero_of_clearance {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {μ lower upper : Rational} {ordered : lower ≤ upper}
    (cert : IntervalClearance (shiftScalarPiece piece μ) (shiftScalarPiece_hermitian hermitian μ)
      lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) :
    zeroInertiaAt (piece.eval t) (piece.eval_hermitian hermitian t) μ = 0 := by
  have hZ := cert.zero_count_at t inside
  have hT := signCounts_eq_of_matrix_eq (shiftScalarPiece_eval piece μ t)
    ((shiftScalarPiece piece μ).eval_hermitian (shiftScalarPiece_hermitian hermitian μ) t)
    (isHermitian_shiftHermitian (piece.eval_hermitian hermitian t) μ)
  exact (congrArg SignCounts.zero hT.symm).trans hZ

/-! ## 3. Separating threshold grid and pointwise `SpectralPartition` -/

set_option genInjectivity false in
/-- A certified rational threshold grid `μ_0 < μ_1 < … < μ_bands` separating the spectrum of
a Hermitian polynomial piece `piece` throughout `[lower, upper]` via `IntervalClearance`. -/
structure SeparatingGrid {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) : Type where
  /-- Number of nonempty eigenvalue bands `(μ_j, μ_{j+1})`. -/
  bands : Nat
  /-- Strictly increasing separating thresholds `μ_0 < … < μ_bands`. -/
  threshold : Fin (bands + 1) → Rational
  /-- Adjacent thresholds are strictly ordered. -/
  strictMono : ∀ j : Fin bands,
    threshold ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ < threshold ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  /-- Each threshold carries `IntervalClearance` across `[lower, upper]`. -/
  clearance : ∀ j : Fin (bands + 1),
    IntervalClearance (shiftScalarPiece piece (threshold j))
      (shiftScalarPiece_hermitian hermitian (threshold j)) lower upper ordered
  /-- No eigenvalues lie below `μ_0` at `lower` (hence throughout `[lower, upper]`). -/
  belowAll : negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
    (threshold ⟨0, Nat.succ_pos bands⟩) = 0
  /-- All `n` eigenvalues lie below `μ_bands` at `lower` (hence throughout `[lower, upper]`). -/
  aboveAll : negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
    (threshold ⟨bands, Nat.lt_succ_self bands⟩) = n
  /-- Every band `(μ_j, μ_{j+1})` contains at least one eigenvalue. -/
  nonempty : ∀ j : Fin bands,
    0 < negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
        (threshold ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) -
      negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
        (threshold ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)

constructive_injectivity SeparatingGrid

namespace SeparatingGrid

/-- Monotonicity of `grid.threshold` over arbitrary indices `a ≤ b ≤ grid.bands`. -/
theorem threshold_mono {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered)
    {a b : Nat} (ha : a ≤ grid.bands) (hb : b ≤ grid.bands) (hab : a ≤ b) :
    grid.threshold ⟨a, Nat.lt_succ_of_le ha⟩ ≤ grid.threshold ⟨b, Nat.lt_succ_of_le hb⟩ := by
  induction b with
  | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha0; exact _root_.le_refl _
  | succ b' ih =>
      by_cases hEq : a = b' + 1
      · subst hEq; exact _root_.le_refl _
      · have hPrev := ih (Nat.le_of_succ_le hb) (by omega0)
        exact hPrev.trans (grid.strictMono ⟨b', hb⟩).le

/-- Multiplicity of band `j`, constant across the entire interval `[lower, upper]`. -/
@[expose] def bandMultiplicity {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered) (j : Fin grid.bands) : Nat :=
  negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
      (grid.threshold ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) -
    negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
      (grid.threshold ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)

/-- Candidate interval for band `j` (independent of `t ∈ [lower, upper]`). -/
@[expose] def bandCandidate {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered) (j : Fin grid.bands) :
    EigenvalueCandidate where
  lower := grid.threshold ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  upper := grid.threshold ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  multiplicity := grid.bandMultiplicity j

/-- Certified eigenvalue window for band `j` at any point `t ∈ [lower, upper]`. -/
@[expose] def bandWindowAt {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) (j : Fin grid.bands) :
    CertifiedWindow (piece.eval t) (piece.eval_hermitian hermitian t) where
  candidate := grid.bandCandidate j
  witness :=
    { ordered := grid.strictMono j
      multiplicity_pos := grid.nonempty j
      lowerClear := zeroInertiaAt_eq_zero_of_clearance (hermitian := hermitian)
        (grid.clearance ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) t inside
      upperClear := zeroInertiaAt_eq_zero_of_clearance (hermitian := hermitian)
        (grid.clearance ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) t inside
      count_eq := by
        have hHi := negInertiaAt_const_of_clearance (hermitian := hermitian)
          (grid.clearance ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) t inside
        have hLo := negInertiaAt_const_of_clearance (hermitian := hermitian)
          (grid.clearance ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) t inside
        change negInertiaAt (piece.eval t) (piece.eval_hermitian hermitian t)
            (grid.threshold ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) -
          negInertiaAt (piece.eval t) (piece.eval_hermitian hermitian t)
            (grid.threshold ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = grid.bandMultiplicity j
        rw [hHi, hLo]
        rfl }

/-- Build the tail list of grid band windows from starting index `grid.bands - rem` up to `grid.bands`. -/
@[expose] def windowsFrom {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) :
    (rem : Nat) → rem ≤ grid.bands →
    List (CertifiedWindow (piece.eval t) (piece.eval_hermitian hermitian t))
  | 0, _ => []
  | r + 1, hr =>
      grid.bandWindowAt t inside ⟨grid.bands - (r + 1), by omega0⟩ ::
        grid.windowsFrom t inside r (Nat.le_of_succ_le hr)

/-- Unfolding equation for `windowsFrom` at `r + 1`. -/
theorem windowsFrom_succ {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) (r : Nat) (hr : r + 1 ≤ grid.bands) :
    grid.windowsFrom t inside (r + 1) hr =
      grid.bandWindowAt t inside ⟨grid.bands - (r + 1), by omega0⟩ ::
        grid.windowsFrom t inside r (Nat.le_of_succ_le hr) := rfl

/-- Length of `windowsFrom rem` equals `rem`. -/
theorem windowsFrom_length {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) (rem : Nat) (hr : rem ≤ grid.bands) :
    (grid.windowsFrom t inside rem hr).length = rem := by
  induction rem with
  | zero => rfl
  | succ r ih =>
      rw [windowsFrom_succ, List.length_cons, ih (Nat.le_of_succ_le hr)]

/-- Indexing into `windowsFrom` reads the corresponding band window. -/
theorem windowsFrom_getElem {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) (rem : Nat) (hr : rem ≤ grid.bands)
    (i : Nat) (hi : i < (grid.windowsFrom t inside rem hr).length) :
    (grid.windowsFrom t inside rem hr)[i]'hi =
      grid.bandWindowAt t inside ⟨grid.bands - rem + i, by
        have hL := grid.windowsFrom_length t inside rem hr
        omega0⟩ := by
  induction rem generalizing i with
  | zero =>
      have hL := grid.windowsFrom_length t inside 0 hr
      exact False.elim (Nat.not_lt_zero i (hL ▸ hi))
  | succ r ih =>
      cases i with
      | zero =>
          change grid.bandWindowAt t inside ⟨grid.bands - (r + 1), _⟩ =
            grid.bandWindowAt t inside ⟨grid.bands - (r + 1) + 0, _⟩
          congr 1
      | succ k =>
          have hi' : k < (grid.windowsFrom t inside r (Nat.le_of_succ_le hr)).length := by
            have hL1 := grid.windowsFrom_length t inside (r + 1) hr
            have hL2 := grid.windowsFrom_length t inside r (Nat.le_of_succ_le hr)
            omega0
          have hSub := ih (Nat.le_of_succ_le hr) k hi'
          change (grid.windowsFrom t inside r (Nat.le_of_succ_le hr))[k]'hi' = _
          rw [hSub]
          congr 1
          exact Fin.ext (show grid.bands - r + k = grid.bands - (r + 1) + (k + 1) by omega0)

/-- `windowsFrom` is ordered between `threshold (bands - rem)` and `threshold bands`. -/
theorem windowsFrom_ordered {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) (rem : Nat) (hr : rem ≤ grid.bands) :
    OrderedInBounds (grid.threshold ⟨grid.bands - rem, by omega0⟩)
      (grid.threshold ⟨grid.bands, Nat.lt_succ_self _⟩)
      (grid.windowsFrom t inside rem hr) := by
  induction rem with
  | zero =>
      have hEq : (⟨grid.bands - 0, by omega0⟩ : Fin (grid.bands + 1)) =
          ⟨grid.bands, Nat.lt_succ_self _⟩ := Fin.ext (Nat.sub_zero _)
      change grid.threshold ⟨grid.bands - 0, _⟩ ≤ grid.threshold ⟨grid.bands, _⟩
      rw [hEq]
  | succ r ih =>
      have hTail := ih (Nat.le_of_succ_le hr)
      rw [windowsFrom_succ]
      refine ⟨_root_.le_refl _, ?_⟩
      have hIdxEq : (⟨grid.bands - (r + 1) + 1, by omega0⟩ : Fin (grid.bands + 1)) =
          ⟨grid.bands - r, by omega0⟩ :=
        Fin.ext (show grid.bands - (r + 1) + 1 = grid.bands - r by omega0)
      change OrderedInBounds (grid.threshold ⟨grid.bands - (r + 1) + 1, by omega0⟩)
        (grid.threshold ⟨grid.bands, Nat.lt_succ_self _⟩)
        (grid.windowsFrom t inside r (Nat.le_of_succ_le hr))
      rw [hIdxEq]
      exact hTail

/-- Total multiplicity of `windowsFrom rem` equals the inertia jump from `bands - rem` to `bands`. -/
theorem windowsFrom_multiplicity {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) (rem : Nat) (hr : rem ≤ grid.bands) :
    windowListMultiplicity (grid.windowsFrom t inside rem hr) =
      negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
          (grid.threshold ⟨grid.bands, Nat.lt_succ_self _⟩) -
        negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
          (grid.threshold ⟨grid.bands - rem, by omega0⟩) := by
  induction rem with
  | zero =>
      have hEq : (⟨grid.bands - 0, by omega0⟩ : Fin (grid.bands + 1)) =
          ⟨grid.bands, Nat.lt_succ_self _⟩ := Fin.ext (Nat.sub_zero _)
      change 0 = _
      rw [hEq, Nat.sub_self]
  | succ r ih =>
      have hTail := ih (Nat.le_of_succ_le hr)
      rw [windowsFrom_succ]
      change grid.bandMultiplicity ⟨grid.bands - (r + 1), by omega0⟩ +
          windowListMultiplicity (grid.windowsFrom t inside r (Nat.le_of_succ_le hr)) = _
      rw [hTail]
      unfold bandMultiplicity
      have hIdxEq : (⟨grid.bands - (r + 1) + 1, by omega0⟩ : Fin (grid.bands + 1)) =
          ⟨grid.bands - r, by omega0⟩ :=
        Fin.ext (show grid.bands - (r + 1) + 1 = grid.bands - r by omega0)
      dsimp only
      rw [hIdxEq]
      have hMono1 : negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
            (grid.threshold ⟨grid.bands - (r + 1), by omega0⟩) ≤
          negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
            (grid.threshold ⟨grid.bands - r, by omega0⟩) :=
        negInertiaAt_mono _ _ (grid.threshold_mono (by omega0) (by omega0) (by omega0))
      have hMono2 : negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
            (grid.threshold ⟨grid.bands - r, by omega0⟩) ≤
          negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
            (grid.threshold ⟨grid.bands, Nat.lt_succ_self _⟩) :=
        negInertiaAt_mono _ _ (grid.threshold_mono (by omega0) (Nat.le_refl _) (Nat.sub_le _ _))
      omega0

/-- Prefix multiplicity of the first `i` windows of `windowsFrom rem` equals the inertia jump
from `bands - rem` to `bands - rem + i`. -/
theorem windowsFrom_prefixMultiplicity {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) (rem : Nat) (hr : rem ≤ grid.bands)
    (i : Nat) (hi : i < rem) :
    prefixMultiplicity (grid.windowsFrom t inside rem hr) i =
      negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
          (grid.threshold ⟨grid.bands - rem + i, by omega0⟩) -
        negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
          (grid.threshold ⟨grid.bands - rem, by omega0⟩) := by
  induction rem generalizing i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ r ih =>
      cases i with
      | zero =>
          unfold prefixMultiplicity
          have hZ : sumFinNat (fun j : Fin (grid.windowsFrom t inside (r + 1) hr).length =>
              if j.val < 0 then ((grid.windowsFrom t inside (r + 1) hr)[j.val]).candidate.multiplicity
              else 0) = 0 :=
            (sumFinNat_congr fun j => ite_eq_right (Nat.not_lt_zero _)).trans sumFinNat_zero
          rw [hZ]
          have hEq : (⟨grid.bands - (r + 1) + 0, by omega0⟩ : Fin (grid.bands + 1)) =
              ⟨grid.bands - (r + 1), by omega0⟩ := Fin.ext (Nat.add_zero _)
          rw [hEq, Nat.sub_self]
      | succ k =>
          have hSub := ih (Nat.le_of_succ_le hr) k (Nat.lt_of_succ_lt_succ hi)
          rw [windowsFrom_succ]
          let w0 := grid.bandWindowAt t inside ⟨grid.bands - (r + 1), by omega0⟩
          let rest := grid.windowsFrom t inside r (Nat.le_of_succ_le hr)
          have hStep : prefixMultiplicity (w0 :: rest) (k + 1) =
              w0.candidate.multiplicity + prefixMultiplicity rest k := by
            unfold prefixMultiplicity
            change (if 0 < k + 1 then w0.candidate.multiplicity else 0) +
                sumFinNat (fun j : Fin rest.length =>
                  if j.succ.val < k + 1 then ((w0 :: rest)[j.succ.val]).candidate.multiplicity else 0) =
              w0.candidate.multiplicity +
                sumFinNat (fun j : Fin rest.length =>
                  if j.val < k then (rest[j.val]).candidate.multiplicity else 0)
            rw [ite_eq_left (Nat.succ_pos k)]
            congr 1
            apply sumFinNat_congr
            intro j
            match Nat.lt_or_ge j.val k with
            | Or.inl hlt =>
                have hltS : j.succ.val < k + 1 := by change j.val + 1 < k + 1; omega0
                rw [ite_eq_left hltS, ite_eq_left hlt]; rfl
            | Or.inr hge =>
                have hgeS : ¬ j.succ.val < k + 1 := by change ¬ j.val + 1 < k + 1; omega0
                rw [ite_eq_right hgeS, ite_eq_right (Nat.not_lt.mpr hge)]
          change prefixMultiplicity (w0 :: rest) (k + 1) = _
          rw [hStep, hSub]
          have hW0 : w0.candidate.multiplicity = grid.bandMultiplicity ⟨grid.bands - (r + 1), by omega0⟩ := rfl
          rw [hW0]
          unfold bandMultiplicity
          dsimp only
          have hIdx1 : (⟨grid.bands - (r + 1) + 1, by omega0⟩ : Fin (grid.bands + 1)) =
              ⟨grid.bands - r, by omega0⟩ :=
            Fin.ext (show grid.bands - (r + 1) + 1 = grid.bands - r by omega0)
          have hIdx2 : (⟨grid.bands - r + k, by omega0⟩ : Fin (grid.bands + 1)) =
              ⟨grid.bands - (r + 1) + (k + 1), by omega0⟩ :=
            Fin.ext (show grid.bands - r + k = grid.bands - (r + 1) + (k + 1) by omega0)
          rw [hIdx1, hIdx2]
          have hMono1 : negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
                (grid.threshold ⟨grid.bands - (r + 1), by omega0⟩) ≤
              negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
                (grid.threshold ⟨grid.bands - r, by omega0⟩) :=
            negInertiaAt_mono _ _ (grid.threshold_mono (by omega0) (by omega0) (by omega0))
          have hMono2 : negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
                (grid.threshold ⟨grid.bands - r, by omega0⟩) ≤
              negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower)
                (grid.threshold ⟨grid.bands - (r + 1) + (k + 1), by omega0⟩) :=
            negInertiaAt_mono _ _ (grid.threshold_mono (by omega0) (by omega0) (by omega0))
          omega0

/-- Pointwise `SpectralPartition (piece.eval t)` induced by `grid` at any `t ∈ [lower, upper]`. -/
@[expose] def partitionAt {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) :
    SpectralPartition (piece.eval t) (piece.eval_hermitian hermitian t) where
  outerLower := grid.threshold ⟨0, Nat.succ_pos grid.bands⟩
  outerUpper := grid.threshold ⟨grid.bands, Nat.lt_succ_self grid.bands⟩
  windows := grid.windowsFrom t inside grid.bands (Nat.le_refl _)
  ordered := by
    have hOrd := grid.windowsFrom_ordered t inside grid.bands (Nat.le_refl _)
    have hZero : (⟨grid.bands - grid.bands, by omega0⟩ : Fin (grid.bands + 1)) =
        ⟨0, Nat.succ_pos grid.bands⟩ := Fin.ext (Nat.sub_self _)
    rw [hZero] at hOrd
    exact hOrd
  totalMultiplicity := by
    have hMul := grid.windowsFrom_multiplicity t inside grid.bands (Nat.le_refl _)
    have hZero : (⟨grid.bands - grid.bands, by omega0⟩ : Fin (grid.bands + 1)) =
        ⟨0, Nat.succ_pos grid.bands⟩ := Fin.ext (Nat.sub_self _)
    rw [hZero, grid.aboveAll, grid.belowAll, Nat.sub_zero] at hMul
    exact hMul
  gapFree := fun i => by
    have hLen := grid.windowsFrom_length t inside grid.bands (Nat.le_refl _)
    have hiLt : i.val < grid.bands := by have hi := i.isLt; omega0
    have hGet := grid.windowsFrom_getElem t inside grid.bands (Nat.le_refl _) i.val i.isLt
    have hPref := grid.windowsFrom_prefixMultiplicity t inside grid.bands (Nat.le_refl _) i.val hiLt
    rw [hGet, hPref]
    have hZero : (⟨grid.bands - grid.bands, by omega0⟩ : Fin (grid.bands + 1)) =
        ⟨0, Nat.succ_pos grid.bands⟩ := Fin.ext (Nat.sub_self _)
    have hIdx : (⟨grid.bands - grid.bands + i.val, by omega0⟩ : Fin (grid.bands + 1)) =
        ⟨i.val, Nat.lt_succ_of_lt hiLt⟩ :=
      Fin.ext (show grid.bands - grid.bands + i.val = i.val by omega0)
    have hBand : (⟨grid.bands - grid.bands + i.val, by omega0⟩ : Fin grid.bands) =
        ⟨i.val, hiLt⟩ :=
      Fin.ext (show grid.bands - grid.bands + i.val = i.val by omega0)
    rw [hZero, hIdx, grid.belowAll, Nat.sub_zero, hBand]
    change negInertiaAt (piece.eval t) (piece.eval_hermitian hermitian t)
        (grid.threshold ⟨i.val, Nat.lt_succ_of_lt hiLt⟩) = _
    exact negInertiaAt_const_of_clearance (hermitian := hermitian)
      (grid.clearance ⟨i.val, Nat.lt_succ_of_lt hiLt⟩) t inside

/-- The number of windows in `grid.partitionAt t inside` equals `grid.bands`. -/
theorem partitionAt_count {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) :
    (grid.partitionAt t inside).toPathFibre.count = grid.bands :=
  grid.windowsFrom_length t inside grid.bands (Nat.le_refl _)

/-- Candidate `i` of `grid.partitionAt t inside` equals `grid.bandCandidate i`. -/
theorem partitionAt_candidate {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper)
    (i : Fin (grid.partitionAt t inside).toPathFibre.count) :
    (grid.partitionAt t inside).toPathFibre.candidate i =
      grid.bandCandidate ⟨i.val, (grid.partitionAt_count t inside) ▸ i.isLt⟩ := by
  have hiLen : i.val < (grid.windowsFrom t inside grid.bands (Nat.le_refl _)).length := i.isLt
  have hGet := grid.windowsFrom_getElem t inside grid.bands (Nat.le_refl _) i.val hiLen
  change ((grid.windowsFrom t inside grid.bands (Nat.le_refl _))[i.val]'hiLen).candidate = _
  rw [hGet]
  change grid.bandCandidate ⟨grid.bands - grid.bands + i.val, _⟩ = _
  congr 1
  exact Fin.ext (show grid.bands - grid.bands + i.val = i.val by omega0)

end SeparatingGrid

/-! ## 4. Stepwise parameter continuation and regridding `Relation.Refinement` -/

/-- Strong step continuation relation: identical separating band and conserved multiplicity. -/
@[expose] def SameBand (c₀ c₁ : EigenvalueCandidate) : Prop :=
  c₀ = c₁

/-- Reflexivity of `SameBand`. -/
theorem SameBand.refl (c : EigenvalueCandidate) : SameBand c c := rfl

/-- Transitivity of `SameBand`. -/
theorem SameBand.trans {a b c : EigenvalueCandidate} (h1 : SameBand a b) (h2 : SameBand b c) :
    SameBand a c := Eq.trans h1 h2

/-- Multiplicity-preserving continuation relation across parameter steps and regriddings. -/
@[expose] def SameMultiplicity (c₀ c₁ : EigenvalueCandidate) : Prop :=
  c₀.multiplicity = c₁.multiplicity

/-- Reflexivity of `SameMultiplicity`. -/
theorem SameMultiplicity.refl (c : EigenvalueCandidate) : SameMultiplicity c c := rfl

/-- Transitivity of `SameMultiplicity`. -/
theorem SameMultiplicity.trans {a b c : EigenvalueCandidate}
    (h1 : SameMultiplicity a b) (h2 : SameMultiplicity b c) : SameMultiplicity a c :=
  Eq.trans h1 h2

/-- Stepwise parameter continuation along a `SeparatingGrid` between any two points `t₀, t₁ ∈ [lower, upper]`,
realized as an explicit `Purelib.Data.Relation.Refinement` preserving exact bands. -/
@[expose] def continueAcrossStep {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered)
    (t₀ : Rational) (ht₀ : lower ≤ t₀ ∧ t₀ ≤ upper)
    (t₁ : Rational) (ht₁ : lower ≤ t₁ ∧ t₁ ≤ upper) :
    Refinement (grid.partitionAt t₀ ht₀).toPathFibre (grid.partitionAt t₁ ht₁).toPathFibre SameBand :=
  have hCnt : (grid.partitionAt t₀ ht₀).toPathFibre.count =
      (grid.partitionAt t₁ ht₁).toPathFibre.count :=
    (grid.partitionAt_count t₀ ht₀).trans (grid.partitionAt_count t₁ ht₁).symm
  Refinement.ofLabelEquivalence
    (fun i => ⟨i.val, hCnt ▸ i.isLt⟩)
    (fun j => ⟨j.val, hCnt.symm ▸ j.isLt⟩)
    (fun _ => Fin.ext rfl)
    (fun i => by
      rw [grid.partitionAt_candidate t₀ ht₀ i,
        grid.partitionAt_candidate t₁ ht₁ ⟨i.val, hCnt ▸ i.isLt⟩]
      rfl)

/-- Stepwise continuation weakened to `SameMultiplicity` for composition across regrids. -/
@[expose] def continueAcrossStepMult {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {lower upper : Rational} {ordered : lower ≤ upper}
    (grid : SeparatingGrid piece hermitian lower upper ordered)
    (t₀ : Rational) (ht₀ : lower ≤ t₀ ∧ t₀ ≤ upper)
    (t₁ : Rational) (ht₁ : lower ≤ t₁ ∧ t₁ ≤ upper) :
    Refinement (grid.partitionAt t₀ ht₀).toPathFibre (grid.partitionAt t₁ ht₁).toPathFibre
      SameMultiplicity :=
  have hCnt : (grid.partitionAt t₀ ht₀).toPathFibre.count =
      (grid.partitionAt t₁ ht₁).toPathFibre.count :=
    (grid.partitionAt_count t₀ ht₀).trans (grid.partitionAt_count t₁ ht₁).symm
  Refinement.ofLabelEquivalence
    (fun i => ⟨i.val, hCnt ▸ i.isLt⟩)
    (fun j => ⟨j.val, hCnt.symm ▸ j.isLt⟩)
    (fun _ => Fin.ext rfl)
    (fun i => by
      unfold SameMultiplicity
      rw [grid.partitionAt_candidate t₀ ht₀ i,
        grid.partitionAt_candidate t₁ ht₁ ⟨i.val, hCnt ▸ i.isLt⟩])

/-- Regrid morphism between two `SpectralPartition`s whose ordered cluster lists have matching
counts and multiplicities. -/
@[expose] def regridAtSharedPoint {n : Nat} {A B : SquareMatrix Canonical n}
    {hA : IsHermitian A} {hB : IsHermitian B}
    (pA : SpectralPartition A hA) (pB : SpectralPartition B hB)
    (hLen : pA.windows.length = pB.windows.length)
    (hMult : ∀ i : Fin pA.windows.length,
      (pA.windows[i.val]).candidate.multiplicity =
        (pB.windows[i.val]'(hLen ▸ i.isLt)).candidate.multiplicity) :
    Refinement pA.toPathFibre pB.toPathFibre SameMultiplicity :=
  have hCnt : pA.toPathFibre.count = pB.toPathFibre.count := hLen
  Refinement.ofLabelEquivalence
    (fun i => ⟨i.val, hCnt ▸ i.isLt⟩)
    (fun j => ⟨j.val, hCnt.symm ▸ j.isLt⟩)
    (fun _ => Fin.ext rfl)
    (fun i => hMult i)

/-- At a shared Hermitian matrix (`A = B`), matched clusters in two `SpectralPartition`s
with equal multiplicities necessarily have overlapping intervals (`lo_A < hi_B ∧ lo_B < hi_A`). -/
theorem regrid_intervals_overlap {n : Nat} {A B : SquareMatrix Canonical n}
    {hA : IsHermitian A} {hB : IsHermitian B} (hEq : A = B)
    (pA : SpectralPartition A hA) (pB : SpectralPartition B hB)
    (hLen : pA.windows.length = pB.windows.length)
    (hMult : ∀ i : Fin pA.windows.length,
      (pA.windows[i.val]).candidate.multiplicity =
        (pB.windows[i.val]'(hLen ▸ i.isLt)).candidate.multiplicity)
    (i : Fin pA.windows.length) :
    (pA.windows[i.val]).candidate.lower < (pB.windows[i.val]'(hLen ▸ i.isLt)).candidate.upper ∧
      (pB.windows[i.val]'(hLen ▸ i.isLt)).candidate.lower < (pA.windows[i.val]).candidate.upper := by
  subst hEq
  have hPrefEq : prefixMultiplicity pA.windows i.val = prefixMultiplicity pB.windows i.val := by
    unfold prefixMultiplicity
    have hCast : ∀ {m k : Nat} (h : m = k) (f : Fin m → Nat) (g : Fin k → Nat),
        (∀ j, f j = g ⟨j.val, h ▸ j.isLt⟩) → sumFinNat f = sumFinNat g := by
      intro m k h; cases h; intro f g hfg; exact sumFinNat_congr hfg
    exact hCast hLen _ _ fun j => by
      by_cases hLt : j.val < i.val
      · rw [ite_eq_left hLt, ite_eq_left hLt]; exact hMult j
      · rw [ite_eq_right hLt, ite_eq_right hLt]
  have hGapA := pA.gapFree i
  have hGapB := pB.gapFree ⟨i.val, hLen ▸ i.isLt⟩
  change negInertiaAt A hB (pB.windows[i.val]'(hLen ▸ i.isLt)).candidate.lower =
    prefixMultiplicity pB.windows i.val at hGapB
  have hLowEq : negInertiaAt A hA (pA.windows[i.val]).candidate.lower =
      negInertiaAt A hB (pB.windows[i.val]'(hLen ▸ i.isLt)).candidate.lower :=
    hGapA.trans (hPrefEq.trans hGapB.symm)
  have hCntA := (pA.windows[i.val]).witness.count_eq
  have hCntB := (pB.windows[i.val]'(hLen ▸ i.isLt)).witness.count_eq
  have hPosA := (pA.windows[i.val]).witness.multiplicity_pos
  have hMonoA := negInertiaAt_mono A hA (pA.windows[i.val]).witness.ordered.le
  have hMonoB := negInertiaAt_mono A hB (pB.windows[i.val]'(hLen ▸ i.isLt)).witness.ordered.le
  have hMI := hMult i
  constructor
  · by_cases hLt : (pA.windows[i.val]).candidate.lower < (pB.windows[i.val]'(hLen ▸ i.isLt)).candidate.upper
    · exact hLt
    · exfalso
      have hLe : (pB.windows[i.val]'(hLen ▸ i.isLt)).candidate.upper ≤ (pA.windows[i.val]).candidate.lower :=
        le_of_not_gt_direct hLt
      have hNegLe := negInertiaAt_mono A hB hLe
      have hCong := negInertiaAt_congr hA hB rfl (pA.windows[i.val]).candidate.lower
      omega0
  · by_cases hLt : (pB.windows[i.val]'(hLen ▸ i.isLt)).candidate.lower < (pA.windows[i.val]).candidate.upper
    · exact hLt
    · exfalso
      have hLe : (pA.windows[i.val]).candidate.upper ≤ (pB.windows[i.val]'(hLen ▸ i.isLt)).candidate.lower :=
        le_of_not_gt_direct hLt
      have hNegLe := negInertiaAt_mono A hA hLe
      have hCong := negInertiaAt_congr hA hB rfl (pB.windows[i.val]'(hLen ▸ i.isLt)).candidate.lower
      omega0

set_option genInjectivity false in
/-- Matching endpoint matrices, cluster counts, and cluster multiplicities at a join between
two `SpectralPartition`s. -/
structure PartitionJoin {n : Nat} {M₁ M₂ : SquareMatrix Canonical n}
    {hM₁ : IsHermitian M₁} {hM₂ : IsHermitian M₂}
    (pM₁ : SpectralPartition M₁ hM₁) (pM₂ : SpectralPartition M₂ hM₂) : Prop where
  /-- Endpoint matrices agree. -/
  matrixEq : M₁ = M₂
  /-- Cluster window counts agree. -/
  lengthEq : pM₁.windows.length = pM₂.windows.length
  /-- Corresponding cluster multiplicities agree at every index. -/
  multiplicityEq : ∀ i : Fin pM₁.windows.length,
    (pM₁.windows[i.val]).candidate.multiplicity =
      (pM₂.windows[i.val]'(lengthEq ▸ i.isLt)).candidate.multiplicity

set_option genInjectivity false in
/-- A finite sequence of contiguous `SeparatingGrid` steps covering a Hermitian path with
matching cluster counts and multiplicities at every join. -/
inductive ContinuationChain {n : Nat} :
    {A B : SquareMatrix Canonical n} → (hA : IsHermitian A) → (hB : IsHermitian B) →
    SpectralPartition A hA → SpectralPartition B hB → Type where
  /-- One single-piece separating grid step from `lower` to `upper`. -/
  | step {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
      {lower upper : Rational} {ordered : lower ≤ upper}
      (grid : SeparatingGrid piece hermitian lower upper ordered) :
      ContinuationChain (piece.eval_hermitian hermitian lower)
        (piece.eval_hermitian hermitian upper)
        (grid.partitionAt lower ⟨_root_.le_refl lower, ordered⟩)
        (grid.partitionAt upper ⟨ordered, _root_.le_refl upper⟩)
  /-- Concatenation of two continuation chains joined by matching endpoint matrices and multiplicities. -/
  | trans {A M₁ M₂ B : SquareMatrix Canonical n}
      {hA : IsHermitian A} {hM₁ : IsHermitian M₁} {hM₂ : IsHermitian M₂} {hB : IsHermitian B}
      {pA : SpectralPartition A hA} {pM₁ : SpectralPartition M₁ hM₁}
      {pM₂ : SpectralPartition M₂ hM₂} {pB : SpectralPartition B hB}
      (left : ContinuationChain hA hM₁ pA pM₁)
      (join : PartitionJoin pM₁ pM₂)
      (right : ContinuationChain hM₂ hB pM₂ pB) :
      ContinuationChain hA hB pA pB

constructive_injectivity ContinuationChain

namespace ContinuationChain

/-- Every `ContinuationChain` preserves the number of separated eigenvalue clusters. -/
theorem length_eq {n : Nat} {A B : SquareMatrix Canonical n}
    {hA : IsHermitian A} {hB : IsHermitian B}
    {pA : SpectralPartition A hA} {pB : SpectralPartition B hB}
    (chain : ContinuationChain hA hB pA pB) :
    pA.toPathFibre.count = pB.toPathFibre.count := by
  induction chain with
  | step grid =>
      exact (grid.partitionAt_count _ _).trans (grid.partitionAt_count _ _).symm
  | trans _ join _ ihL ihR =>
      exact ihL.trans (join.lengthEq.trans ihR)

/-- Compose a `ContinuationChain` into a single `Relation.Refinement` via `Refinement.compose`. -/
@[expose] def toRefinement {n : Nat} {A B : SquareMatrix Canonical n}
    {hA : IsHermitian A} {hB : IsHermitian B}
    {pA : SpectralPartition A hA} {pB : SpectralPartition B hB} :
    ContinuationChain hA hB pA pB →
    Refinement pA.toPathFibre pB.toPathFibre SameMultiplicity
  | @step _ _ _ lower upper ordered grid =>
      continueAcrossStepMult grid lower ⟨_root_.le_refl lower, ordered⟩
        upper ⟨ordered, _root_.le_refl upper⟩
  | .trans left join right =>
      Refinement.compose
        (Refinement.compose left.toRefinement
          (regridAtSharedPoint _ _ join.lengthEq join.multiplicityEq)
          SameMultiplicity.trans)
        right.toRefinement
        SameMultiplicity.trans

/-- Every label `i` continues through a `ContinuationChain` to the exact ordered singleton `[i]`. -/
theorem toRefinement_continues {n : Nat} {A B : SquareMatrix Canonical n}
    {hA : IsHermitian A} {hB : IsHermitian B}
    {pA : SpectralPartition A hA} {pB : SpectralPartition B hB}
    (chain : ContinuationChain hA hB pA pB) (i : Fin pA.toPathFibre.count) :
    chain.toRefinement.continues i = [⟨i.val, chain.length_eq ▸ i.isLt⟩] := by
  induction chain with
  | step grid => rfl
  | @trans _ _ _ _ _ _ _ _ _ pM₁ pM₂ _ left join right ihL ihR =>
      change (((left.toRefinement.continues i).flatMap
          (regridAtSharedPoint pM₁ pM₂ join.lengthEq join.multiplicityEq).continues).flatMap
          right.toRefinement.continues) = _
      rw [ihL]
      have hMid : i.val < pM₂.toPathFibre.count := by
        have h1 : i.val < pM₁.toPathFibre.count := left.length_eq ▸ i.isLt
        have h2 : pM₁.toPathFibre.count = pM₂.toPathFibre.count := join.lengthEq
        exact h2 ▸ h1
      change ([⟨i.val, hMid⟩].flatMap right.toRefinement.continues) = _
      change right.toRefinement.continues ⟨i.val, hMid⟩ ++ [] = _
      rw [ihR]
      rfl

end ContinuationChain

/-! ## 5. Ordered Weyl eigenvalue evaluator and constructive Lipschitz bound -/

/-- Executable ordered Weyl eigenvalue evaluator: returns the certified window containing the
`k`-th ordered eigenvalue `λ_k(A)` at bisection depth `depth`. -/
@[expose] def orderedEigenvalue {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (k : Fin n) (depth : Nat) : CertifiedWindow A hA :=
  let part := SpectralPartition.prepare A hA depth
  let sel := part.selectOrdinal k
  part.windows[sel.label.val]'sel.label.isLt

/-- The window returned by `orderedEigenvalue A hA k depth` contains the `k`-th eigenvalue `λ_k(A)`. -/
@[expose] def orderedEigenvalue_contains {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (k : Fin n) (depth : Nat) :
    ContainsOrdinal A hA (orderedEigenvalue A hA k depth).candidate k :=
  ((SpectralPartition.prepare A hA depth).selectOrdinal k).aligned

/-- Evaluate the `k`-th ordered eigenvalue enclosure of a polynomial Hermitian piece at parameter `t`. -/
@[expose] def orderedEigenvalueAt {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (k : Fin n) (t : Rational) (depth : Nat) :
    CertifiedWindow (piece.eval t) (piece.eval_hermitian hermitian t) :=
  orderedEigenvalue (piece.eval t) (piece.eval_hermitian hermitian t) k depth

/-- Shifted-shift algebraic identity: `(A - δ I) - μ I = A - (μ + δ) I`. -/
private theorem shiftHermitian_shiftHermitian {n : Nat} (A : SquareMatrix Canonical n)
    (δ μ : Rational) :
    shiftHermitian (shiftHermitian A δ) μ = shiftHermitian A (μ + δ) := by
  apply SquareMatrix.matrix_ext
  intro r c
  unfold shiftHermitian
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    scaleIdentity_apply, scaleIdentity_apply, scaleIdentity_apply]
  by_cases h : r = c
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    apply Gaussian.Basic.ext
    · change (A r c).re + -δ + -μ = (A r c).re + -(μ + δ); ring1
    · change (A r c).im + -0 + -0 = (A r c).im + -0; ring1
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    apply Gaussian.Basic.ext
    · change (A r c).re + -0 + -0 = (A r c).re + -0; ring1
    · change (A r c).im + -0 + -0 = (A r c).im + -0; ring1

/-- Loewner order is preserved by shifting both matrices by the same rational threshold `μ`. -/
private theorem loewnerLe_shiftHermitian {n : Nat} {A B : SquareMatrix Canonical n}
    (hLe : LoewnerLe A B) (μ : Rational) :
    LoewnerLe (shiftHermitian A μ) (shiftHermitian B μ) := by
  apply (loewnerLe_iff_quadraticForm_le _ _).mpr
  intro v
  have hQ := (loewnerLe_iff_quadraticForm_le A B).mp hLe v
  unfold shiftHermitian
  rw [quadraticForm_add, quadraticForm_neg, quadraticForm_add, quadraticForm_neg,
    Gaussian.Basic.add_re, Gaussian.Basic.neg_re, Gaussian.Basic.add_re, Gaussian.Basic.neg_re]
  exact add_le_add_right_direct hQ _

/-- Weyl negative-inertia upper comparison (dimension-free, `0 ≤ δ`): if `Norm.matrix (B - A) ≤ δ ^ 2`,
then `negInertiaAt B μ ≤ negInertiaAt A (μ + δ)`. -/
theorem weyl_negInertia_upper {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) {δ : Rational} (hδNonneg : 0 ≤ δ)
    (hBound : Norm.matrix (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)) ≤ δ ^ 2)
    (μ : Rational) :
    negInertiaAt B hB μ ≤ negInertiaAt A hA (μ + δ) := by
  have hL := (loewnerLe_of_matrixNorm A B hδNonneg hBound).1
  have hShift := loewnerLe_shiftHermitian hL μ
  have hAnti := negInertia_anti_of_loewnerLe
    (isHermitian_shiftHermitian (isHermitian_shiftHermitian hA δ) μ)
    (isHermitian_shiftHermitian hB μ) hShift
  have hEq := signCounts_eq_of_matrix_eq (shiftHermitian_shiftHermitian A δ μ)
    (isHermitian_shiftHermitian (isHermitian_shiftHermitian hA δ) μ)
    (isHermitian_shiftHermitian hA (μ + δ))
  exact hAnti.trans_eq (congrArg SignCounts.negative hEq)

/-- Weyl negative-inertia lower comparison (dimension-free, `0 ≤ δ`): if `Norm.matrix (B - A) ≤ δ ^ 2`,
then `negInertiaAt A (μ - δ) ≤ negInertiaAt B μ`. -/
theorem weyl_negInertia_lower {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) {δ : Rational} (hδNonneg : 0 ≤ δ)
    (hBound : Norm.matrix (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)) ≤ δ ^ 2)
    (μ : Rational) :
    negInertiaAt A hA (μ - δ) ≤ negInertiaAt B hB μ := by
  have hR := (loewnerLe_of_matrixNorm A B hδNonneg hBound).2
  have hShift := loewnerLe_shiftHermitian hR μ
  have hAnti := negInertia_anti_of_loewnerLe
    (isHermitian_shiftHermitian hB μ)
    (isHermitian_shiftHermitian (isHermitian_shiftHermitian hA (-δ)) μ) hShift
  have hEq := signCounts_eq_of_matrix_eq (shiftHermitian_shiftHermitian A (-δ) μ)
    (isHermitian_shiftHermitian (isHermitian_shiftHermitian hA (-δ)) μ)
    (isHermitian_shiftHermitian hA (μ + -δ))
  have hSub : μ + -δ = μ - δ := by ring1
  rw [hSub] at hEq
  exact (congrArg SignCounts.negative hEq).symm.trans_le hAnti

/-- Constructive Weyl eigenvalue Lipschitz theorem for certified ordinal enclosures (dimension-free, `0 ≤ δ`):
if `0 ≤ δ` and `Norm.matrix (B - A) ≤ δ ^ 2`, then any enclosures `candA` of `λ_k(A)`
and `candB` of `λ_k(B)` satisfy `candA.lower - δ < candB.upper` and `candB.lower - δ < candA.upper`. -/
theorem weyl_window_lipschitz {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) {δ : Rational} (hδNonneg : 0 ≤ δ)
    (hBound : Norm.matrix (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)) ≤ δ ^ 2)
    {k : Fin n} {candA candB : EigenvalueCandidate}
    (inA : ContainsOrdinal A hA candA k) (inB : ContainsOrdinal B hB candB k) :
    candA.lower - δ < candB.upper ∧ candB.lower - δ < candA.upper := by
  constructor
  · by_cases hLt : candA.lower - δ < candB.upper
    · exact hLt
    · exfalso
      have hLe : candB.upper ≤ candA.lower - δ := le_of_not_gt_direct hLt
      have hAdd : candB.upper + δ ≤ candA.lower := by
        have h1 := add_le_add_right_direct hLe δ
        have hR : candA.lower - δ + δ = candA.lower := by ring1
        rw [hR] at h1
        exact h1
      have h1 := weyl_negInertia_upper hA hB hδNonneg hBound candB.upper
      have h2 := negInertiaAt_mono A hA hAdd
      have hLo := inA.lower_le
      have hHi := inB.lt_upper
      omega0
  · by_cases hLt : candB.lower - δ < candA.upper
    · exact hLt
    · exfalso
      have hLe : candA.upper ≤ candB.lower - δ := le_of_not_gt_direct hLt
      have h1 := weyl_negInertia_lower hA hB hδNonneg hBound candB.lower
      have h2 := negInertiaAt_mono A hA hLe
      have hLo := inB.lower_le
      have hHi := inA.lt_upper
      omega0

/-- Midpoint Weyl Lipschitz inequality (dimension-free, `0 ≤ δ`): under `Norm.matrix (B - A) ≤ δ ^ 2`,
the midpoints of any enclosures of `λ_k(A)` and `λ_k(B)` differ by strictly less than
`δ + width(candA) / 2 + width(candB) / 2`. -/
theorem weyl_midpoint_lipschitz {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) {δ : Rational} (hδNonneg : 0 ≤ δ)
    (hBound : Norm.matrix (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)) ≤ δ ^ 2)
    {k : Fin n} {candA candB : EigenvalueCandidate}
    (inA : ContainsOrdinal A hA candA k) (inB : ContainsOrdinal B hB candB k) :
    let midA := (candA.lower + candA.upper) / 2
    let midB := (candB.lower + candB.upper) / 2
    let tol := δ + (candA.upper - candA.lower) / 2 + (candB.upper - candB.lower) / 2;
    (-tol) < midA - midB ∧ midA - midB < tol := by
  have hW := weyl_window_lipschitz hA hB hδNonneg hBound inA inB
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have h2Ne : (2 : Rational) ≠ 0 := ne_of_gt h2Pos
  have hMul2 : ∀ x y : Rational, x * 2 < y * 2 → x < y := fun x y h => by
    have hDiv := mul_lt_mul_of_pos_right_direct h (inv_pos_direct h2Pos)
    rw [_root_.mul_assoc, _root_.mul_assoc, Rat.Fraction.Field.mul_inv_cancel 2 h2Ne, mul_one, mul_one] at hDiv
    exact hDiv
  have hDiv2 (a : Rational) : (a / 2) * 2 = a := Rat.Fraction.Field.div_mul_cancel_of_ne a 2 h2Ne
  constructor
  · apply hMul2
    have hL : -((δ + (candA.upper - candA.lower) / 2 + (candB.upper - candB.lower) / 2)) * 2 =
        -(2 * δ + (candA.upper - candA.lower) + (candB.upper - candB.lower)) := by
      have h1 : (δ + (candA.upper - candA.lower) / 2 + (candB.upper - candB.lower) / 2) * 2 =
          2 * δ + ((candA.upper - candA.lower) / 2) * 2 + ((candB.upper - candB.lower) / 2) * 2 := by ring1
      rw [hDiv2, hDiv2] at h1
      calc
        -(δ + (candA.upper - candA.lower) / 2 + (candB.upper - candB.lower) / 2) * 2
            = -((δ + (candA.upper - candA.lower) / 2 + (candB.upper - candB.lower) / 2) * 2) := by ring1
        _ = -(2 * δ + (candA.upper - candA.lower) + (candB.upper - candB.lower)) := by rw [h1]
    have hR : ((candA.lower + candA.upper) / 2 - (candB.lower + candB.upper) / 2) * 2 =
        (candA.lower + candA.upper) - (candB.lower + candB.upper) := by
      calc
        ((candA.lower + candA.upper) / 2 - (candB.lower + candB.upper) / 2) * 2
            = ((candA.lower + candA.upper) / 2) * 2 - ((candB.lower + candB.upper) / 2) * 2 := by ring1
        _ = (candA.lower + candA.upper) - (candB.lower + candB.upper) := by rw [hDiv2, hDiv2]
    rw [hL, hR]
    have hStrict : 0 < 2 * (candA.upper - (candB.lower - δ)) :=
      mul_pos_direct h2Pos (sub_pos_direct hW.2)
    have hDiff : (candA.lower + candA.upper) - (candB.lower + candB.upper) -
        (-(2 * δ + (candA.upper - candA.lower) + (candB.upper - candB.lower))) =
        2 * (candA.upper - (candB.lower - δ)) := by ring1
    exact lt_of_sub_pos_direct (hDiff ▸ hStrict)
  · apply hMul2
    have hL : ((candA.lower + candA.upper) / 2 - (candB.lower + candB.upper) / 2) * 2 =
        (candA.lower + candA.upper) - (candB.lower + candB.upper) := by
      calc
        ((candA.lower + candA.upper) / 2 - (candB.lower + candB.upper) / 2) * 2
            = ((candA.lower + candA.upper) / 2) * 2 - ((candB.lower + candB.upper) / 2) * 2 := by ring1
        _ = (candA.lower + candA.upper) - (candB.lower + candB.upper) := by rw [hDiv2, hDiv2]
    have hR : (δ + (candA.upper - candA.lower) / 2 + (candB.upper - candB.lower) / 2) * 2 =
        2 * δ + (candA.upper - candA.lower) + (candB.upper - candB.lower) := by
      calc
        (δ + (candA.upper - candA.lower) / 2 + (candB.upper - candB.lower) / 2) * 2
            = 2 * δ + ((candA.upper - candA.lower) / 2) * 2 + ((candB.upper - candB.lower) / 2) * 2 := by ring1
        _ = 2 * δ + (candA.upper - candA.lower) + (candB.upper - candB.lower) := by rw [hDiv2, hDiv2]
    rw [hL, hR]
    have hStrict : 0 < 2 * (candB.upper - (candA.lower - δ)) :=
      mul_pos_direct h2Pos (sub_pos_direct hW.1)
    have hDiff : (2 * δ + (candA.upper - candA.lower) + (candB.upper - candB.lower)) -
        ((candA.lower + candA.upper) - (candB.lower + candB.upper)) =
        2 * (candB.upper - (candA.lower - δ)) := by ring1
    exact lt_of_sub_pos_direct (hDiff ▸ hStrict)

/-- Certified polynomial-piece Weyl Lipschitz theorem (dimension-free, symmetric in `t₁, t₂`, `0 ≤ L, δ`):
for any `t₁, t₂ ∈ [lower, upper]` and any `0 ≤ L` with `piece.variationSlope box ≤ L ^ 2`,
any `0 ≤ δ` with `(L * (t₂ - t₁)) ^ 2 ≤ δ ^ 2` bounds the shift of `λ_k(H(t))` by `δ`. -/
theorem weyl_piece_lipschitz {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) {lower upper : Rational} (ordered : lower ≤ upper)
    {L : Rational}
    (hSlope : piece.variationSlope (parameterBox lower upper ordered) ≤ L ^ 2)
    {t₁ t₂ : Rational} (ht₁ : lower ≤ t₁ ∧ t₁ ≤ upper) (ht₂ : lower ≤ t₂ ∧ t₂ ≤ upper)
    {δ : Rational} (hδNonneg : 0 ≤ δ) (hδSq : (L * (t₂ - t₁)) ^ 2 ≤ δ ^ 2)
    {k : Fin n} (depth₁ depth₂ : Nat) :
    let w₁ := orderedEigenvalueAt piece hermitian k t₁ depth₁
    let w₂ := orderedEigenvalueAt piece hermitian k t₂ depth₂
    w₁.candidate.lower - δ < w₂.candidate.upper ∧ w₂.candidate.lower - δ < w₁.candidate.upper := by
  have hDiffEq : SquareMatrix.Arithmetic.add (piece.eval t₂)
      (SquareMatrix.Arithmetic.neg (piece.eval t₁)) = piece.variationMatrix t₂ t₁ := by
    apply SquareMatrix.matrix_ext
    intro r c
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      RawPiece.variationMatrix, SquareMatrix.matrixOfFn_apply]
    rfl
  have hVar : Norm.matrix (piece.variationMatrix t₂ t₁) ≤
      piece.variationSlope (parameterBox lower upper ordered) * (t₂ - t₁) ^ 2 := by
    have hBox1 : (parameterBox lower upper ordered).Contains ⟨t₁, 0⟩ :=
      ⟨ht₁.1, ht₁.2, _root_.le_refl _, _root_.le_refl _⟩
    have hBox2 : (parameterBox lower upper ordered).Contains ⟨t₂, 0⟩ :=
      ⟨ht₂.1, ht₂.2, _root_.le_refl _, _root_.le_refl _⟩
    have hDist : Gaussian.Norm.Basic.normSq ((⟨t₂, 0⟩ : Canonical) - ⟨t₁, 0⟩) = (t₂ - t₁) ^ 2 := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      change (t₂ - t₁) * (t₂ - t₁) + (0 - 0) * (0 - 0) = (t₂ - t₁) ^ 2
      ring1
    unfold Norm.matrix Norm.vector RawPiece.variationMatrix RawPiece.variationSlope
    calc
      _ ≤ sumFin (fun row : Fin n =>
            sumFin fun col : Fin n =>
              denseLipschitzBound (piece.entries row col) (parameterBox lower upper ordered) *
                (t₂ - t₁) ^ 2) := by
          apply sumFin_le
          intro row
          apply sumFin_le
          intro col
          rw [SquareMatrix.matrixOfFn, Data.Vector.Basic.vectorOfFn_apply,
            Data.Vector.Basic.vectorOfFn_apply]
          change Gaussian.Norm.Basic.normSq
            (Evaluation.evalMatrix ⟨t₂, 0⟩ piece.entries row col -
             Evaluation.evalMatrix ⟨t₁, 0⟩ piece.entries row col) ≤ _
          rw [Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply, ← hDist]
          exact normSq_eval_sub_eval_le_denseLipschitzBound
            (piece.entries row col) hBox2 hBox1
      _ = sumFin (fun row : Fin n =>
            (sumFin fun col : Fin n =>
              denseLipschitzBound (piece.entries row col) (parameterBox lower upper ordered)) *
                (t₂ - t₁) ^ 2) := by
          apply sumFin_congr
          intro row
          exact sumFin_mul_right _ _
      _ = _ := sumFin_mul_right _ _
  have hBound : Norm.matrix (SquareMatrix.Arithmetic.add (piece.eval t₂)
        (SquareMatrix.Arithmetic.neg (piece.eval t₁))) ≤ δ ^ 2 := by
    rw [hDiffEq]
    have h3 : piece.variationSlope (parameterBox lower upper ordered) * (t₂ - t₁) ^ 2 ≤
        L ^ 2 * (t₂ - t₁) ^ 2 := mul_le_mul_of_nonneg_right_direct hSlope (sq_nonneg_direct _)
    have h4 : L ^ 2 * (t₂ - t₁) ^ 2 = (L * (t₂ - t₁)) ^ 2 := by ring1
    exact hVar.trans (h3.trans (h4.trans_le hδSq))
  exact weyl_window_lipschitz (piece.eval_hermitian hermitian t₁) (piece.eval_hermitian hermitian t₂)
    hδNonneg hBound (orderedEigenvalue_contains _ _ k depth₁) (orderedEigenvalue_contains _ _ k depth₂)

end Purelib.LinearAlgebra.SpectralFlow.Branches
