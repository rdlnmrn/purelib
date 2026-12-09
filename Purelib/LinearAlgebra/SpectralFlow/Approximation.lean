module

public import Purelib.Data.CCL.Name.RealBracket
import Purelib.Approximation.Gaussian.Sequence.Iteration
import Purelib.Data.CCL.Progressive.Cursor.Image
import Purelib.Data.CCL.Transducer.Mode.Semantics
public import Purelib.LinearAlgebra.SpectralFlow.Branches.OrdinalBracket
public import Purelib.LinearAlgebra.Matrix.Hermitian.SignIteration.Channel
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Projection
public import Purelib.LinearAlgebra.SpectralFlow.Deformation
public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Refinement
import Purelib.Approximation.Gaussian.Enclosure.Ball.Basic
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Progressively supplied (CCL) Hermitian paths and certified spectral flow

Bridges `SpectralFlow` and `Deformation` to non-polynomial Hermitian matrix
families supplied through certified rational-enclosure / CCL channels
(`CoherentNamed`). Derives sufficient entrywise accuracy directly from
endpoint Hermitian `ClearInverse.inertiaRadiusSq` gaps, constructs an exact
interpolating piecewise-linear Hermitian `Chain`, certifies straight-line
Hermitian homotopies via `Deformation.prepareDeformation`, proves well-definedness
across every compatible polynomial approximation and equality with the endpoint
negative-inertia jump, and returns typed unresolved diagnostics when endpoint
gap clearance fails at the requested precision budget.
-/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

/-- The projection channel samples exactly the spectral-flow projection of the displayed sign iterate. -/
theorem projectionSource_sample_eq_projectionApprox {n : Nat}
    (it : Matrix.Hermitian.SignIteration.CertifiedIterate n) (i j : Fin n) (k : Nat) :
    (it.projectionSource i j).sample k = projectionApprox (it.iterateFrom k).matrix i j :=
  it.projectionSource_sample i j k

end Purelib.LinearAlgebra.SpectralFlow.Branches

namespace Purelib.LinearAlgebra.SpectralFlow.Branches.OrdinalBracket

open Purelib.Data
open Purelib.Approximation.Gaussian.Sequence (Iteration)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian

/-- Read the successive inertia cuts as a real CCL channel with its persistent finite-stage cursor. -/
@[expose] def realBracket {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A} {k : Fin n}
    (b : OrdinalBracket A hA k) : CCL.Name.RealBracket :=
  CCL.Name.RealBracket.ofHalving (fun i => (b.stage i).interval)
    (fun i => (b.stage i).bisect_bounds.1) (fun i => (b.stage i).bisect_bounds.2.le)

/-- Retain both inertia cuts and their ordinal witnesses while advancing to the next requested depth. -/
@[expose] def iteration {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A} {k : Fin n}
    (b : OrdinalBracket A hA k) :
    Iteration b.realBracket.source.toApproximation (OrdinalBracket A hA k) where
  stage := b.stage
  advance := stage
  advance_stage := b.stage_add
  observe state := Gaussian.RationalEmbedding.realPoint state.interval.lower
  observe_stage _ := rfl

/-- Start the persistent eigenvalue cursor at the saved inertia bracket. -/
def cursor {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A} {k : Fin n}
    (b : OrdinalBracket A hA k) (saved : Iteration.Reading b.stage) :
    CCL.Progressive.Cursor.Request.State b.iteration.process saved :=
  CCL.Progressive.Cursor.Request.State.initial b.iteration.process saved

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra.Gaussian
open Purelib.Data.CCL.Progressive.Cursor
open Purelib.Data.CCL.Transducer.Mode.Semantics
open Purelib.Data.CCL.Progressive.Cursor.Image
open Purelib.Geometry.Projective.Line (Proj)

/-- Every tail admitted by a saved eigenvalue cursor realizes a later rational cut for the same ordinal.
The original inertia bracket contains that reading, even when a cut lands on a repeated eigenvalue. -/
theorem represents {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A} {k : Fin n}
    (b : OrdinalBracket A hA k) (s : Iteration.Reading b.stage)
    (reading : Request.State b.iteration.process s) {tail : Canonical}
    (possible : SemanticMode.possible reading.machine.mode tail) :
    ∃ j : Nat, s.depth ≤ j ∧ s.current.value.interval.Contains (b.stage j).interval.lower ∧
      (Machine.image reading.machine tail).Equivalent (Proj.affine (Gaussian.RationalEmbedding.realPoint
        (b.stage j).interval.lower)) := by
  obtain ⟨_, ⟨j, later, rfl⟩, same⟩ := reading.exact.exact possible
  exact ⟨j, later, s.current.eq.symm ▸ b.realBracket.sample_inside later, same⟩

private theorem reading_diff_le {a b : Interval.Bounds} {x y δ slack : Rational}
    (overlap : a.lower - δ < b.upper) (xIn : a.Contains x) (yIn : b.Contains y)
    (widths : a.width + b.width ≤ slack) : x - y ≤ δ + slack := by
  have cross := sub_le_iff_le_add_direct.mp overlap.le
  apply (sub_le_sub_direct xIn.2 yIn.1).trans
  calc a.upper - b.lower = (a.lower - b.upper) + (a.width + b.width) := by
         change _ = (a.lower - b.upper) + ((a.upper - a.lower) + (b.upper - b.lower))
         ring1
       _ ≤ δ + slack := add_le_add_direct (sub_le_iff_le_add_direct.mpr (by
         rwa [Fraction.Field.add_comm] at cross)) widths

/-- Weyl's bound holds for every possible pair of channel readings after paying any positive slack.

Each matrix starts at its own retained refinement floor. The finite width
requests spend half the slack per side and permit independent later readings. -/
theorem weyl_readings {n : Nat} {A B : SquareMatrix Canonical n} {hA : IsHermitian A} {hB : IsHermitian B}
    {k : Fin n} (a : OrdinalBracket A hA k) (b : OrdinalBracket B hB k) {δ : Rational}
    (nonnegative : 0 ≤ δ) (perturbation : Norm.matrix (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A))
      ≤ δ ^ 2) (leftStart rightStart : Nat) (epsilon : Rational) (positive : 0 < epsilon) :
    let i := a.realBracket.widthStage 1 leftStart (epsilon / 2)
    let j := b.realBracket.widthStage 1 rightStart (epsilon / 2)
    ∀ {x y}, a.realBracket.channel.name.process.Possible i x → b.realBracket.channel.name.process.Possible j y →
      x.re - y.re ≤ δ + epsilon ∧ y.re - x.re ≤ δ + epsilon := by
  intro i j x y hx hy
  have half := Fraction.Order.Field.div_pos_direct positive (by decide : (0 : Rational) < 2)
  have left := a.realBracket.widthStage_accurate 1 half (Nat.le_refl i)
  have right := b.realBracket.widthStage_accurate 1 half (Nat.le_refl j)
  rw [Fraction.Field.one_mul] at left right
  have paid := add_le_add_direct left right
  have swapped := add_le_add_direct right left
  rw [Fraction.half_add_half] at paid swapped
  have crossed := (a.stage i).weyl (b.stage j) nonnegative perturbation
  have xIn := (a.realBracket.contains i hx).2
  have yIn := (b.realBracket.contains j hy).2
  exact ⟨reading_diff_le crossed.1 xIn yIn paid, reading_diff_le crossed.2 yIn xIn swapped⟩

/-- Dimension-free Weyl separation for the two projective images of admitted cursor tails.

The two saved inertia brackets may have different depths. Their actual widths
pay the slack, and the witnesses are the original later cuts that the two prefixes represent. -/
theorem weyl_tails {n : Nat} {A B : SquareMatrix Canonical n} {hA : IsHermitian A} {hB : IsHermitian B}
    {k : Fin n} (a : OrdinalBracket A hA k) (b : OrdinalBracket B hB k) {δ : Rational}
    (nonnegative : 0 ≤ δ) (perturbation : Norm.matrix (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A))
      ≤ δ ^ 2) {s : Iteration.Reading a.stage}
    {t : Iteration.Reading b.stage}
    (left : Request.State a.iteration.process s) (right : Request.State b.iteration.process t)
    {x y : Canonical} (hx : SemanticMode.possible left.machine.mode x)
    (hy : SemanticMode.possible right.machine.mode y) :
    ∃ i j : Nat, s.depth ≤ i ∧ t.depth ≤ j ∧
      let u := (a.stage i).interval.lower
      let v := (b.stage j).interval.lower
      let slack := s.current.value.interval.width + t.current.value.interval.width
      (Machine.image left.machine x).Equivalent (Proj.affine (Gaussian.RationalEmbedding.realPoint u)) ∧
      (Machine.image right.machine y).Equivalent (Proj.affine (Gaussian.RationalEmbedding.realPoint v)) ∧
      u - v ≤ δ + slack ∧ v - u ≤ δ + slack := by
  obtain ⟨i, hi, inside, leftImage⟩ := a.represents s left hx
  obtain ⟨j, hj, within, rightImage⟩ := b.represents t right hy
  have cross := s.current.value.weyl t.current.value nonnegative perturbation
  exact ⟨i, j, hi, hj, leftImage, rightImage, reading_diff_le cross.1 inside within le_rfl,
    reading_diff_le cross.2 within inside (Fraction.Field.add_comm _ _).le⟩

end Purelib.LinearAlgebra.SpectralFlow.Branches.OrdinalBracket

namespace Purelib.LinearAlgebra.SpectralFlow.Approximation

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_le_direct)
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.Field
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
  (EndpointClear EndpointPreparation EndpointOutcome ClearInverse prepareEndpoint)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Extensionality (gaussian_normalized_eq_of_eval_eq)
open Purelib.LinearAlgebra.SpectralFlow.Suspension
  (suspensionWindingOfClear suspensionWindingOfClear_eq_inertia_diff)
open Purelib.LinearAlgebra.SpectralFlow.Deformation
  (RawDeformation RawDeformationStrip RawDeformationCell DeformationRequest DeformationOutcome
    prepareDeformation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Refinement (refined refined_error)

/-- A finite `n × n` Hermitian matrix family on `[tStart, tStop]` supplied by certified
progressive rational-enclosure / CCL entry channels with an explicit uniform continuity modulus. -/
structure HermitianChannelPath (n : Nat) where
  /-- Left parameter endpoint `a`. -/
  tStart : Rational
  /-- Right parameter endpoint `b`. -/
  tStop : Rational
  /-- Strict parameter ordering `a < b`. -/
  tOrdered : tStart < tStop
  /-- The original coherent entry at each matrix position and rational parameter. -/
  entries : Fin n → Fin n → Rational → CoherentNamed
  /-- Certified uniform squared Lipschitz modulus `L^2 ≥ 0` on `[tStart, tStop]`:
  compatible readings satisfy `normSq (M(t₁)_{r,c} - M(t₂)_{r,c}) ≤ lipschitzSq * (t₁ - t₂)^2`. -/
  lipschitzSq : Rational
  /-- Nonnegativity of the squared continuity modulus. -/
  lipschitzSq_nonneg : 0 ≤ lipschitzSq

namespace HermitianChannelPath

/-- Read the actual enclosure of the entry at its requested accuracy. -/
@[expose] def entryBall {n : Nat} (path : HermitianChannelPath n) (row col : Fin n)
    (t target : Rational) (positive : 0 < target) : Purelib.Approximation.Gaussian.Enclosure.Ball :=
  let output := refined (path.entries row col t).name target positive
  output.process.ball output.state

/-- The squared radius of the retained entry ball is strictly below the requested accuracy. -/
theorem entryBall_accurate {n : Nat} (path : HermitianChannelPath n) (row col : Fin n)
    (t target : Rational) (positive : 0 < target) : (path.entryBall row col t target positive).radiusSq < target :=
  refined_error (path.entries row col t).name target positive

/-- Exact Hermitian symmetrization of the observed channel matrix at `(t, target)`:
`(obs(r, c) + conj (obs(c, r))) / 2`. -/
@[expose] def symmetrizedObserve {n : Nat} (path : HermitianChannelPath n)
    (t target : Rational) (hPos : 0 < target) : SquareMatrix Canonical n :=
  matrixOfFn fun r c =>
    ((path.entryBall r c t target hPos).center +
      conj ((path.entryBall c r t target hPos).center)) / (⟨2, 0⟩ : Canonical)

/-- Helper: conjugation commutes with division by `2` in `Canonical`. -/
private theorem conj_div_two (z : Canonical) :
    conj (z / (⟨2, 0⟩ : Canonical)) = conj z / (⟨2, 0⟩ : Canonical) := by
  have h2Ne : (⟨2, 0⟩ : Canonical) ≠ 0 := by decide
  have hMul : conj (z / (⟨2, 0⟩ : Canonical)) * (⟨2, 0⟩ : Canonical) = conj z := by
    calc
      conj (z / (⟨2, 0⟩ : Canonical)) * (⟨2, 0⟩ : Canonical) =
          conj (z / (⟨2, 0⟩ : Canonical)) * conj (⟨2, 0⟩ : Canonical) := by rw [Crossings.conj_real]
      _ = conj ((z / (⟨2, 0⟩ : Canonical)) * (⟨2, 0⟩ : Canonical)) :=
            (Gaussian.Basic.conj_mul _ _).symm
      _ = conj z := by rw [ExplicitField.div_mul_cancel _ h2Ne]
  have hDiv := congrArg (fun x => x / (⟨2, 0⟩ : Canonical)) hMul
  rw [ExplicitField.mul_div_cancel_right _ _ h2Ne] at hDiv
  exact hDiv

/-- `symmetrizedObserve` is always an exact Hermitian matrix. -/
theorem symmetrizedObserve_hermitian {n : Nat} (path : HermitianChannelPath n)
    (t target : Rational) (hPos : 0 < target) :
    IsHermitian (path.symmetrizedObserve t target hPos) := by
  intro r c
  unfold symmetrizedObserve
  rw [matrixOfFn_apply, matrixOfFn_apply, conj_div_two,
    Gaussian.Basic.conj_add, Gaussian.Basic.conj_conj, add_comm]

/-- Exact Hermitian compatibility predicate at parameter `t` and accuracy target `target > 0`:
`M` is Hermitian and every entry lies inside its channel enclosure ball. -/
@[expose] def CompatibleAt {n : Nat} (path : HermitianChannelPath n)
    (t target : Rational) (hPos : 0 < target) (M : SquareMatrix Canonical n) : Prop :=
  IsHermitian M ∧
  ∀ r c : Fin n, (path.entryBall r c t target hPos).Contains (M r c)

/-- Parallelogram average inequality: `normSq ((u + v) / 2) ≤ (normSq u + normSq v) / 2`. -/
private theorem normSq_avg_le (u v : Canonical) :
    normSq ((u + v) / (⟨2, 0⟩ : Canonical)) ≤ (normSq u + normSq v) / 2 := by
  have h2Ne : (⟨2, 0⟩ : Canonical) ≠ 0 := by decide
  have hNorm2 : normSq (⟨2, 0⟩ : Canonical) = 4 := by decide
  have hMul4 : normSq ((u + v) / (⟨2, 0⟩ : Canonical)) * 4 = normSq (u + v) := by
    rw [← hNorm2, ← Gaussian.Norm.Basic.normSq_mul, ExplicitField.div_mul_cancel _ h2Ne]
  have hPar : 2 * (normSq u + normSq v) - normSq (u + v) = normSq (u - v) := by
    simp only [normSq, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  have hSubNonneg : 0 ≤ 2 * (normSq u + normSq v) - normSq (u + v) :=
    hPar.symm ▸ Gaussian.Norm.Basic.normSq_nonneg (u - v)
  have hSumLe : normSq (u + v) ≤ 2 * (normSq u + normSq v) := by
    have hAdd := add_le_add_right_direct hSubNonneg (normSq (u + v))
    calc
      normSq (u + v) = 0 + normSq (u + v) := by ring1
      _ ≤ (2 * (normSq u + normSq v) - normSq (u + v)) + normSq (u + v) := hAdd
      _ = 2 * (normSq u + normSq v) := by ring1
  apply le_of_mul_le_mul_right_direct (c := (4 : Rational)) _ (by decide)
  have hRhs : ((normSq u + normSq v) / 2) * 4 = 2 * (normSq u + normSq v) := by
    have h2 : (2 : Rational) ≠ 0 := by decide
    calc
      ((normSq u + normSq v) / 2) * 4 = (((normSq u + normSq v) / 2) * 2) * 2 := by ring1
      _ = (normSq u + normSq v) * 2 := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ h2]
      _ = 2 * (normSq u + normSq v) := by ring1
  rw [hMul4, hRhs]
  exact hSumLe

/-- Sum of a constant rational `c` over `Fin n` equals `(n : Rational) * c`. -/
private theorem sumFin_const_rat (n : Nat) (c : Rational) :
    sumFin (fun _ : Fin n => c) = (n : Rational) * c := by
  induction n with
  | zero =>
      change (0 : Rational) = (0 : Rational) * c
      ring1
  | succ k ih =>
      rw [sumFin_succ, ih]
      change c + (k : Rational) * c = ((k : Rational) + 1) * c
      ring1

/-- Every compatible Hermitian reading `M` at `(t, target)` lies within Frobenius squared distance
`n^2 * target` of `path.symmetrizedObserve t target hPos`. -/
theorem norm_sub_symmetrizedObserve_le {n : Nat} (path : HermitianChannelPath n)
    (t target : Rational) (hPos : 0 < target) {M : SquareMatrix Canonical n}
    (hCompat : path.CompatibleAt t target hPos M) :
    Norm.matrix (matrixOfFn fun r c => path.symmetrizedObserve t target hPos r c - M r c) ≤
      (n : Rational) ^ 2 * target := by
  have hEntry : ∀ r c : Fin n,
      normSq (path.symmetrizedObserve t target hPos r c - M r c) ≤ target := by
    intro r c
    have hHerm : M r c = conj (M c r) := hCompat.1 r c
    have h2Ne : (⟨2, 0⟩ : Canonical) ≠ 0 := by decide
    have hSplit : path.symmetrizedObserve t target hPos r c - M r c =
        (((path.entryBall r c t target hPos).center - M r c) +
          conj ((path.entryBall c r t target hPos).center - M c r)) / (⟨2, 0⟩ : Canonical) := by
      unfold symmetrizedObserve
      rw [matrixOfFn_apply]
      have hMul : ((((path.entryBall r c t target hPos).center +
            conj ((path.entryBall c r t target hPos).center)) / (⟨2, 0⟩ : Canonical)) - M r c) *
            (⟨2, 0⟩ : Canonical) =
          ((path.entryBall r c t target hPos).center - M r c) +
            conj ((path.entryBall c r t target hPos).center - M c r) := by
        calc
          ((((path.entryBall r c t target hPos).center +
                conj ((path.entryBall c r t target hPos).center)) / (⟨2, 0⟩ : Canonical)) - M r c) *
                (⟨2, 0⟩ : Canonical) =
              (((path.entryBall r c t target hPos).center +
                conj ((path.entryBall c r t target hPos).center)) / (⟨2, 0⟩ : Canonical)) *
                (⟨2, 0⟩ : Canonical) - M r c * (⟨2, 0⟩ : Canonical) := by ring1
          _ = ((path.entryBall r c t target hPos).center +
                conj ((path.entryBall c r t target hPos).center)) - M r c * (⟨2, 0⟩ : Canonical) := by
                rw [ExplicitField.div_mul_cancel _ h2Ne]
          _ = ((path.entryBall r c t target hPos).center - M r c) +
                (conj ((path.entryBall c r t target hPos).center) - conj (M c r)) := by
                have h2 : (⟨2, 0⟩ : Canonical) = 1 + 1 := by decide
                rw [h2, mul_add, mul_one]
                have hEq : M r c + M r c = M r c + conj (M c r) := by rw [← hHerm]
                calc
                  (path.entryBall r c t target hPos).center +
                      conj ((path.entryBall c r t target hPos).center) - (M r c + M r c) =
                    (path.entryBall r c t target hPos).center +
                      conj ((path.entryBall c r t target hPos).center) - (M r c + conj (M c r)) := by
                        rw [hEq]
                  _ = _ := by ring1
          _ = ((path.entryBall r c t target hPos).center - M r c) +
                conj ((path.entryBall c r t target hPos).center - M c r) := by
                exact congrArg (((path.entryBall r c t target hPos).center - M r c) + ·)
                  (Gaussian.Basic.Canonical.conj_sub _ _).symm
      have hDiv := congrArg (fun x => x / (⟨2, 0⟩ : Canonical)) hMul
      rw [ExplicitField.mul_div_cancel_right _ _ h2Ne] at hDiv
      exact hDiv
    rw [hSplit]
    have hAvg := normSq_avg_le ((path.entryBall r c t target hPos).center - M r c)
      (conj ((path.entryBall c r t target hPos).center - M c r))
    have hN1 : normSq ((path.entryBall r c t target hPos).center - M r c) ≤ target := by
      rw [Gaussian.Norm.Bounds.normSq_sub_symm]
      exact (hCompat.2 r c).trans (path.entryBall_accurate r c t target hPos).le
    have hN2 : normSq (conj ((path.entryBall c r t target hPos).center - M c r)) ≤ target := by
      have hConjNorm : normSq (conj ((path.entryBall c r t target hPos).center - M c r)) =
          normSq ((path.entryBall c r t target hPos).center - M c r) := by
        simp only [normSq, Gaussian.Basic.conj]; ring1
      rw [hConjNorm, Gaussian.Norm.Bounds.normSq_sub_symm]
      exact (hCompat.2 c r).trans (path.entryBall_accurate c r t target hPos).le
    have hSum : normSq ((path.entryBall r c t target hPos).center - M r c) +
        normSq (conj ((path.entryBall c r t target hPos).center - M c r)) ≤ 2 * target := by
      calc
        _ ≤ target + target := add_le_add_direct hN1 hN2
        _ = 2 * target := by ring1
    have hDivLe : (normSq ((path.entryBall r c t target hPos).center - M r c) +
        normSq (conj ((path.entryBall c r t target hPos).center - M c r))) / 2 ≤ target := by
      apply (div_le_iff_pos (by decide : (0 : Rational) < 2)).mpr
      calc
        _ ≤ 2 * target := hSum
        _ = target * 2 := by ring1
    exact hAvg.trans hDivLe
  unfold Norm.matrix Norm.vector
  calc
    sumFin (fun r : Fin n => sumFin fun c : Fin n =>
        normSq ((matrixOfFn fun r c => path.symmetrizedObserve t target hPos r c - M r c) r c)) ≤
        sumFin (fun _ : Fin n => sumFin fun _ : Fin n => target) := by
      apply sumFin_le; intro r
      apply sumFin_le; intro c
      rw [matrixOfFn_apply]
      exact hEntry r c
    _ = sumFin (fun _ : Fin n => (n : Rational) * target) := by
      apply sumFin_congr; intro _; exact sumFin_const_rat n target
    _ = (n : Rational) * ((n : Rational) * target) := sumFin_const_rat n _
    _ = (n : Rational) ^ 2 * target := by ring1

end HermitianChannelPath

/-! ## Interpolating piecewise-linear Hermitian polynomial paths -/

/-- Exact degree-1 Hermitian `RawPiece n` linearly interpolating `H₀` at `t₀` and `H₁` at `t₁`. -/
@[expose] def linearPiece {n : Nat} (t₀ t₁ : Rational)
    (H₀ H₁ : SquareMatrix Canonical n) : RawPiece n :=
  let invDt : Canonical := ⟨1 / (t₁ - t₀), 0⟩
  let entries : SquareMatrix (DensePolynomial Canonical) n := matrixOfFn fun r c =>
    let slope : Canonical := (H₁ r c - H₀ r c) * invDt
    let intercept : Canonical := H₀ r c - slope * ⟨t₀, 0⟩
    DensePolynomial.mk [slope, intercept]
  { start := t₀, stop := t₁, entries }

/-- Exact evaluation of `linearPiece t₀ t₁ H₀ H₁` at any parameter `t`. -/
theorem linearPiece_eval_apply {n : Nat} {t₀ t₁ : Rational}
    (H₀ H₁ : SquareMatrix Canonical n) (t : Rational) (r c : Fin n) :
    (linearPiece t₀ t₁ H₀ H₁).eval t r c =
      H₀ r c + (H₁ r c - H₀ r c) * (⟨1 / (t₁ - t₀), 0⟩ : Canonical) * (⟨t - t₀, 0⟩ : Canonical) := by
  unfold linearPiece RawPiece.eval
  rw [Evaluation.evalMatrix_apply, matrixOfFn_apply]
  change (0 * (⟨t, 0⟩ : Canonical) +
      (H₁ r c - H₀ r c) * (⟨1 / (t₁ - t₀), 0⟩ : Canonical)) * (⟨t, 0⟩ : Canonical) +
      (H₀ r c - (H₁ r c - H₀ r c) * (⟨1 / (t₁ - t₀), 0⟩ : Canonical) * (⟨t₀, 0⟩ : Canonical)) = _
  have hSub : (⟨t, 0⟩ : Canonical) - (⟨t₀, 0⟩ : Canonical) = ⟨t - t₀, 0⟩ := by
    apply Gaussian.Basic.ext
    · rfl
    · exact (by decide : (0 : Rational) - 0 = 0)
  rw [← hSub]
  ring1

/-- `linearPiece t₀ t₁ H₀ H₁` interpolates `H₀` exactly at `t₀`. -/
theorem linearPiece_eval_start {n : Nat} {t₀ t₁ : Rational}
    (H₀ H₁ : SquareMatrix Canonical n) :
    (linearPiece t₀ t₁ H₀ H₁).eval t₀ = H₀ := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [linearPiece_eval_apply]
  have h0 : (⟨t₀ - t₀, 0⟩ : Canonical) = 0 := by
    apply Gaussian.Basic.ext
    · change t₀ - t₀ = 0; ring1
    · rfl
  rw [h0, mul_zero, add_zero]

/-- `linearPiece t₀ t₁ H₀ H₁` interpolates `H₁` exactly at `t₁` whenever `t₀ < t₁`. -/
theorem linearPiece_eval_stop {n : Nat} {t₀ t₁ : Rational} (hOrd : t₀ < t₁)
    (H₀ H₁ : SquareMatrix Canonical n) :
    (linearPiece t₀ t₁ H₀ H₁).eval t₁ = H₁ := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [linearPiece_eval_apply]
  have hNe : t₁ - t₀ ≠ 0 := (sub_pos_direct hOrd).ne'
  have hOne : (⟨1 / (t₁ - t₀), 0⟩ : Canonical) * (⟨t₁ - t₀, 0⟩ : Canonical) = 1 := by
    apply Gaussian.Basic.ext
    · change (1 / (t₁ - t₀)) * (t₁ - t₀) - 0 * 0 = 1
      rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ hNe]; ring1
    · change (1 / (t₁ - t₀)) * 0 + 0 * (t₁ - t₀) = 0; ring1
  calc
    H₀ r c + (H₁ r c - H₀ r c) * (⟨1 / (t₁ - t₀), 0⟩ : Canonical) * (⟨t₁ - t₀, 0⟩ : Canonical) =
        H₀ r c + (H₁ r c - H₀ r c) * ((⟨1 / (t₁ - t₀), 0⟩ : Canonical) * (⟨t₁ - t₀, 0⟩ : Canonical)) := by ring1
    _ = H₀ r c + (H₁ r c - H₀ r c) * 1 := by rw [hOne]
    _ = H₁ r c := by ring1

/-- `linearPiece t₀ t₁ H₀ H₁` is `CoefficientHermitian` whenever `H₀` and `H₁` are Hermitian. -/
theorem linearPiece_hermitian {n : Nat} {t₀ t₁ : Rational}
    {H₀ H₁ : SquareMatrix Canonical n} (h₀ : IsHermitian H₀) (h₁ : IsHermitian H₁) :
    CoefficientHermitian (linearPiece t₀ t₁ H₀ H₁) := by
  intro r c
  apply gaussian_normalized_eq_of_eval_eq
    (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
  intro w
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, Conjugate.eval]
  unfold linearPiece
  rw [matrixOfFn_apply, matrixOfFn_apply]
  have hH0 : H₀ r c = conj (H₀ c r) := h₀ r c
  have hH1 : H₁ r c = conj (H₁ c r) := h₁ r c
  change (0 * w + (H₁ r c - H₀ r c) * (⟨1 / (t₁ - t₀), 0⟩ : Canonical)) * w +
      (H₀ r c - (H₁ r c - H₀ r c) * (⟨1 / (t₁ - t₀), 0⟩ : Canonical) * (⟨t₀, 0⟩ : Canonical)) =
    conj ((0 * conj w + (H₁ c r - H₀ c r) * (⟨1 / (t₁ - t₀), 0⟩ : Canonical)) * conj w +
      (H₀ c r - (H₁ c r - H₀ c r) * (⟨1 / (t₁ - t₀), 0⟩ : Canonical) * (⟨t₀, 0⟩ : Canonical)))
  have hConjSub (a b : Canonical) : conj (a - b) = conj a - conj b :=
    Gaussian.Basic.Canonical.conj_sub a b
  have hSlope : conj ((H₁ c r - H₀ c r) * (⟨1 / (t₁ - t₀), 0⟩ : Canonical)) =
      (H₁ r c - H₀ r c) * (⟨1 / (t₁ - t₀), 0⟩ : Canonical) := by
    rw [Gaussian.Basic.conj_mul, hConjSub, Crossings.conj_real, ← hH0, ← hH1]
  have hIntercept : conj (H₀ c r - (H₁ c r - H₀ c r) * (⟨1 / (t₁ - t₀), 0⟩ : Canonical) * (⟨t₀, 0⟩ : Canonical)) =
      H₀ r c - (H₁ r c - H₀ r c) * (⟨1 / (t₁ - t₀), 0⟩ : Canonical) * (⟨t₀, 0⟩ : Canonical) := by
    rw [hConjSub, Gaussian.Basic.conj_mul, hSlope, Crossings.conj_real, ← hH0]
  rw [Gaussian.Basic.conj_add, Gaussian.Basic.conj_mul, Gaussian.Basic.conj_add,
    Gaussian.Basic.conj_mul, Gaussian.Basic.conj_zero, Gaussian.Basic.conj_conj, hSlope, hIntercept]

/-- Sharp convex approximation error bound on one linear interpolation piece `[t₀, t₁]`:
if `M` is any matrix at `t ∈ [t₀, t₁]` satisfying `normSq (H₀ r c - M r c) ≤ E₀` and
`normSq (H₁ r c - M r c) ≤ E₁` at entry `(r, c)`, then
`normSq (P(t)_{r,c} - M_{r,c}) ≤ max E₀ E₁` (via exact convexity of `normSq`). -/
theorem linearPiece_uniform_error {n : Nat} {t₀ t₁ t : Rational}
    (hLo : t₀ ≤ t) (hHi : t ≤ t₁) (hOrd : t₀ < t₁)
    {H₀ H₁ M : SquareMatrix Canonical n} {E₀ E₁ : Rational}
    (r c : Fin n)
    (hE0 : normSq (H₀ r c - M r c) ≤ E₀)
    (hE1 : normSq (H₁ r c - M r c) ≤ E₁) :
    normSq ((linearPiece t₀ t₁ H₀ H₁).eval t r c - M r c) ≤ max E₀ E₁ := by
  let θ : Rational := (t - t₀) / (t₁ - t₀)
  have hDtPos : 0 < t₁ - t₀ := sub_pos_direct hOrd
  have hθNonneg : 0 ≤ θ := by
    apply (le_div_iff_pos hDtPos).mpr
    rw [Rat.Fraction.Field.zero_mul_direct]
    have h := add_le_add_right_direct hLo (-t₀)
    calc (0 : Rational) = t₀ + -t₀ := by ring1
      _ ≤ t + -t₀ := h
      _ = t - t₀ := by ring1
  have hθLe1 : θ ≤ 1 := by
    apply (div_le_iff_pos hDtPos).mpr
    rw [Rat.Fraction.Field.one_mul]
    have h := add_le_add_right_direct hHi (-t₀)
    calc t - t₀ = t + -t₀ := by ring1
      _ ≤ t₁ + -t₀ := h
      _ = t₁ - t₀ := by ring1
  have h1mNonneg : 0 ≤ 1 - θ := by
    have h := add_le_add_right_direct hθLe1 (-θ)
    calc (0 : Rational) = θ + -θ := by ring1
      _ ≤ 1 + -θ := h
      _ = 1 - θ := by ring1
  have hConvex : (linearPiece t₀ t₁ H₀ H₁).eval t r c - M r c =
      (⟨1 - θ, 0⟩ : Canonical) * (H₀ r c - M r c) + (⟨θ, 0⟩ : Canonical) * (H₁ r c - M r c) := by
    rw [linearPiece_eval_apply]
    have hProd : (⟨1 / (t₁ - t₀), 0⟩ : Canonical) * (⟨t - t₀, 0⟩ : Canonical) = ⟨θ, 0⟩ := by
      apply Gaussian.Basic.ext
      · change (1 / (t₁ - t₀)) * (t - t₀) - 0 * 0 = (t - t₀) / (t₁ - t₀)
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
        ring1
      · change (1 / (t₁ - t₀)) * 0 + 0 * (t - t₀) = 0; ring1
    have hSum1 : (⟨1 - θ, 0⟩ : Canonical) + (⟨θ, 0⟩ : Canonical) = 1 := by
      apply Gaussian.Basic.ext
      · change (1 - θ) + θ = 1; ring1
      · exact (by decide : (0 : Rational) + 0 = 0)
    calc
      H₀ r c + (H₁ r c - H₀ r c) * (⟨1 / (t₁ - t₀), 0⟩ : Canonical) * (⟨t - t₀, 0⟩ : Canonical) - M r c =
          H₀ r c + (H₁ r c - H₀ r c) * ((⟨1 / (t₁ - t₀), 0⟩ : Canonical) * (⟨t - t₀, 0⟩ : Canonical)) - M r c := by
            ring1
      _ = H₀ r c + (H₁ r c - H₀ r c) * (⟨θ, 0⟩ : Canonical) - M r c := by rw [hProd]
      _ = ((⟨1 - θ, 0⟩ : Canonical) + (⟨θ, 0⟩ : Canonical)) * (H₀ r c - M r c) +
            (H₁ r c - H₀ r c) * (⟨θ, 0⟩ : Canonical) := by rw [hSum1]; ring1
      _ = (⟨1 - θ, 0⟩ : Canonical) * (H₀ r c - M r c) + (⟨θ, 0⟩ : Canonical) * (H₁ r c - M r c) := by ring1
  rw [hConvex]
  let u := H₀ r c - M r c
  let v := H₁ r c - M r c
  have hConvId : (1 - θ) * normSq u + θ * normSq v -
      normSq ((⟨1 - θ, 0⟩ : Canonical) * u + (⟨θ, 0⟩ : Canonical) * v) =
      θ * (1 - θ) * normSq (u - v) := by
    simp only [normSq, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  have hDiffNonneg : 0 ≤ θ * (1 - θ) * normSq (u - v) :=
    mul_nonneg_direct (mul_nonneg_direct hθNonneg h1mNonneg) (Gaussian.Norm.Basic.normSq_nonneg _)
  have hConvLe : normSq ((⟨1 - θ, 0⟩ : Canonical) * u + (⟨θ, 0⟩ : Canonical) * v) ≤
      (1 - θ) * normSq u + θ * normSq v := by
    have hAdd := add_le_add_right_direct (hConvId.symm ▸ hDiffNonneg)
      (normSq ((⟨1 - θ, 0⟩ : Canonical) * u + (⟨θ, 0⟩ : Canonical) * v))
    calc
      normSq ((⟨1 - θ, 0⟩ : Canonical) * u + (⟨θ, 0⟩ : Canonical) * v) =
        0 + normSq ((⟨1 - θ, 0⟩ : Canonical) * u + (⟨θ, 0⟩ : Canonical) * v) := by ring1
      _ ≤ _ := hAdd
      _ = (1 - θ) * normSq u + θ * normSq v := by ring1
  have hComb : (1 - θ) * normSq u + θ * normSq v ≤ (1 - θ) * max E₀ E₁ + θ * max E₀ E₁ :=
    add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct (hE0.trans (Basic.le_max_left E₀ E₁)) h1mNonneg)
      (mul_le_mul_of_nonneg_left_direct (hE1.trans (Basic.le_max_right E₀ E₁)) hθNonneg)
  exact (hConvLe.trans hComb).trans_eq (by ring1)

/-- Grid node `tStart + (j / k) * (tStop - tStart)` for uniform subdivision into `k` segments. -/
@[expose] def gridNode (tStart tStop : Rational) (k j : Nat) : Rational :=
  if j = k then tStop
  else tStart + ((j : Rational) / (k : Rational)) * (tStop - tStart)

/-- Strict monotonicity `gridNode tStart tStop (m + 1) j < gridNode tStart tStop (m + 1) (j + 1)`
for `j ≤ m`. -/
private theorem gridNode_lt_succ {tStart tStop : Rational} (hOrd : tStart < tStop)
    (m j : Nat) (hj : j ≤ m) :
    gridNode tStart tStop (m + 1) j < gridNode tStart tStop (m + 1) (j + 1) := by
  have hKPos : (0 : Rational) < ((m + 1 : Nat) : Rational) :=
    add_pos_of_nonneg_of_pos_direct (natCast_le_direct (Nat.zero_le m)) (by decide)
  have hDtPos : 0 < tStop - tStart := sub_pos_direct hOrd
  have hNeJ : j ≠ m + 1 := by omega0
  unfold gridNode
  rw [ite_eq_right hNeJ]
  by_cases hEnd : j + 1 = m + 1
  · rw [ite_eq_left hEnd]
    have hJLt : (j : Rational) < ((m + 1 : Nat) : Rational) := by
      have hNat : j + 1 ≤ m + 1 := by omega0
      have hLe : ((j + 1 : Nat) : Rational) ≤ ((m + 1 : Nat) : Rational) := natCast_le_direct hNat
      have hStep : (j : Rational) < (j : Rational) + 1 := by
        have h := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (j : Rational)
        calc (j : Rational) = (j : Rational) + 0 := by ring1
          _ < (j : Rational) + 1 := h
      exact hStep.trans_le hLe
    have hFracLt : (j : Rational) / ((m + 1 : Nat) : Rational) < 1 := by
      apply (div_lt_iff_pos hKPos).mpr
      rw [Rat.Fraction.Field.one_mul]
      exact hJLt
    have hMul := mul_lt_mul_of_pos_right_direct hFracLt hDtPos
    rw [Rat.Fraction.Field.one_mul] at hMul
    have hAdd := add_lt_add_left_direct hMul tStart
    calc
      tStart + (j : Rational) / ((m + 1 : Nat) : Rational) * (tStop - tStart) <
          tStart + (tStop - tStart) := hAdd
      _ = tStop := by ring1
  · rw [ite_eq_right hEnd]
    have hJLt : (j : Rational) < ((j + 1 : Nat) : Rational) := by
      have h := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (j : Rational)
      calc (j : Rational) = (j : Rational) + 0 := by ring1
        _ < (j : Rational) + 1 := h
        _ = ((j + 1 : Nat) : Rational) := rfl
    have hFracLt : (j : Rational) / ((m + 1 : Nat) : Rational) <
        ((j + 1 : Nat) : Rational) / ((m + 1 : Nat) : Rational) := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
      exact mul_lt_mul_of_pos_right_direct hJLt (inv_pos_direct hKPos)
    exact add_lt_add_left_direct (mul_lt_mul_of_pos_right_direct hFracLt hDtPos) tStart

/-- Helper record retaining one interpolated suffix chain and its endpoint witnesses. -/
private structure InterpolatedSuffix {n : Nat} (path : HermitianChannelPath n)
    (target : Rational) (hPos : 0 < target) (subdivisions j : Nat) where
  head : RawPiece n
  tail : List (RawPiece n)
  start_eq : head.start = gridNode path.tStart path.tStop (subdivisions + 1) j
  start_eval : head.eval head.start = path.symmetrizedObserve
    (gridNode path.tStart path.tStop (subdivisions + 1) j) target hPos
  chain : Chain (head :: tail)
  stop_eq : chain.lastPiece.stop = path.tStop
  stop_eval : chain.lastPiece.eval chain.lastPiece.stop = path.symmetrizedObserve path.tStop target hPos

/-- Recursive suffix builder for uniform piecewise-linear Hermitian interpolation on `[tStart, tStop]`. -/
private def buildInterpolateTail {n : Nat} (path : HermitianChannelPath n)
    (target : Rational) (hPos : 0 < target) (subdivisions : Nat) :
    (rem j : Nat) → j + rem = subdivisions →
    InterpolatedSuffix path target hPos subdivisions j
  | 0, j, hEq =>
      let t₀ := gridNode path.tStart path.tStop (subdivisions + 1) j
      let t₁ := gridNode path.tStart path.tStop (subdivisions + 1) (j + 1)
      have hT1 : t₁ = path.tStop := by
        unfold t₁ gridNode
        exact ite_eq_left (by omega0)
      let H₀ := path.symmetrizedObserve t₀ target hPos
      let H₁ := path.symmetrizedObserve t₁ target hPos
      let p := linearPiece t₀ t₁ H₀ H₁
      have hOrd : p.start < p.stop := gridNode_lt_succ path.tOrdered subdivisions j (by omega0)
      have hHerm : CoefficientHermitian p :=
        linearPiece_hermitian (path.symmetrizedObserve_hermitian t₀ target hPos)
          (path.symmetrizedObserve_hermitian t₁ target hPos)
      let ch : Chain [p] := .single hOrd hHerm
      { head := p
        tail := []
        start_eq := rfl
        start_eval := linearPiece_eval_start H₀ H₁
        chain := ch
        stop_eq := hT1
        stop_eval := by
          have hPStop : p.eval p.stop = H₁ := linearPiece_eval_stop hOrd H₀ H₁
          change p.eval p.stop = path.symmetrizedObserve path.tStop target hPos
          rw [hPStop, ← hT1] }
  | rem + 1, j, hEq =>
      let t₀ := gridNode path.tStart path.tStop (subdivisions + 1) j
      let t₁ := gridNode path.tStart path.tStop (subdivisions + 1) (j + 1)
      let H₀ := path.symmetrizedObserve t₀ target hPos
      let H₁ := path.symmetrizedObserve t₁ target hPos
      let p := linearPiece t₀ t₁ H₀ H₁
      have hOrd : p.start < p.stop := gridNode_lt_succ path.tOrdered subdivisions j (by omega0)
      have hHerm : CoefficientHermitian p :=
        linearPiece_hermitian (path.symmetrizedObserve_hermitian t₀ target hPos)
          (path.symmetrizedObserve_hermitian t₁ target hPos)
      let rest := buildInterpolateTail path target hPos subdivisions rem (j + 1) (by omega0)
      have hJoinBounds : p.stop = rest.head.start := rest.start_eq.symm
      have hJoinEntries : ∀ r c, p.eval p.stop r c = rest.head.eval rest.head.start r c := by
        intro r c
        have hPStop : p.eval p.stop = H₁ := linearPiece_eval_stop hOrd H₀ H₁
        rw [hPStop, rest.start_eval]
      let ch : Chain (p :: rest.head :: rest.tail) :=
        .cons hOrd hHerm hJoinBounds hJoinEntries rest.chain
      { head := p
        tail := rest.head :: rest.tail
        start_eq := rfl
        start_eval := linearPiece_eval_start H₀ H₁
        chain := ch
        stop_eq := rest.stop_eq
        stop_eval := rest.stop_eval }

/-- Complete interpolated piecewise-linear Hermitian polynomial path on `[tStart, tStop]`
sampled from a `HermitianChannelPath` at accuracy `target > 0`. -/
structure InterpolatedPath {n : Nat} (path : HermitianChannelPath n)
    (target : Rational) (hPos : 0 < target) where
  /-- Leading polynomial piece. -/
  head : RawPiece n
  /-- Remaining polynomial pieces. -/
  tail : List (RawPiece n)
  /-- Validated Hermitian chain of all interpolated pieces. -/
  chain : Chain (head :: tail)
  /-- Exact left parameter endpoint `head.start = path.tStart`. -/
  start_eq : head.start = path.tStart
  /-- Exact right parameter endpoint `chain.lastPiece.stop = path.tStop`. -/
  stop_eq : chain.lastPiece.stop = path.tStop
  /-- Exact left endpoint matrix matches `path.symmetrizedObserve path.tStart target hPos`. -/
  start_eval : head.eval head.start = path.symmetrizedObserve path.tStart target hPos
  /-- Exact right endpoint matrix matches `path.symmetrizedObserve path.tStop target hPos`. -/
  stop_eval : chain.lastPiece.eval chain.lastPiece.stop = path.symmetrizedObserve path.tStop target hPos

/-- Construct an `InterpolatedPath` with `subdivisions + 1` uniform piecewise-linear Hermitian pieces. -/
def interpolatePath {n : Nat} (path : HermitianChannelPath n)
    (target : Rational) (hPos : 0 < target) (subdivisions : Nat) :
    InterpolatedPath path target hPos :=
  let built := buildInterpolateTail path target hPos subdivisions subdivisions 0 (by omega0)
  have hNode0 : gridNode path.tStart path.tStop (subdivisions + 1) 0 = path.tStart := by
    unfold gridNode
    rw [ite_eq_right (by omega0 : (0 : Nat) ≠ subdivisions + 1)]
    have h0Div : ((0 : Nat) : Rational) / ((subdivisions + 1 : Nat) : Rational) = 0 := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      exact Rat.Fraction.Field.zero_mul_direct _
    rw [h0Div, Rat.Fraction.Field.zero_mul_direct, add_zero]
  { head := built.head
    tail := built.tail
    chain := built.chain
    start_eq := built.start_eq.trans hNode0
    stop_eq := built.stop_eq
    start_eval := by rw [built.start_eval, hNode0]
    stop_eval := built.stop_eval }

/-! ## Linear Hermitian straight-line homotopy via `Deformation.prepareDeformation` -/

/-- Build the raw linear straight-line 2D Hermitian deformation `D(u, t) = (1 - u) P₁(t) + u P₂(t)`
on `[0, 1] × [tStart, tStop]` between two matched lists of `RawPiece n`. -/
@[expose] def linearHomotopyCells {n : Nat} : List (RawPiece n) → List (RawPiece n) → List (RawDeformationCell n)
  | p₁ :: r₁, p₂ :: r₂ =>
      let diff : SquareMatrix (DensePolynomial Canonical) n :=
        matrixOfFn fun r c => p₂.entries r c - p₁.entries r c
      { uStart := 0, uStop := 1, tStart := p₁.start, tStop := p₁.stop, uCoeffs := [diff, p₁.entries] } ::
        linearHomotopyCells r₁ r₂
  | _, _ => []

/-- Raw single-strip 2D straight-line Hermitian deformation between two compatible polynomial paths. -/
@[expose] def linearHomotopyRaw {n : Nat} (pieces₁ pieces₂ : List (RawPiece n)) : RawDeformation n :=
  { strips := [{ uStart := 0, uStop := 1, cells := linearHomotopyCells pieces₁ pieces₂ }] }

/-- Certify the linear Hermitian straight-line homotopy between two compatible polynomial paths
directly through `Deformation.prepareDeformation`. -/
@[expose] def certifyLinearHomotopy {n : Nat} (pieces₁ pieces₂ : List (RawPiece n))
    (req : DeformationRequest) :
    DeformationOutcome (linearHomotopyRaw pieces₁ pieces₂) req :=
  prepareDeformation (linearHomotopyRaw pieces₁ pieces₂) req

/-! ## Certified channel spectral flow, well-definedness, and executable preparation -/

/-- Certified Hermitian diagonalization and `EndpointClear` gap certificate at one parameter `t`
of a progressively supplied `HermitianChannelPath`. -/
structure PreparedChannelEndpoint {n : Nat} (path : HermitianChannelPath n)
    (t target : Rational) (targetPos : 0 < target) where
  /-- Endpoint Hermitian diagonalization at `t`. -/
  diag : Diagonalization (path.symmetrizedObserve t target targetPos)
  /-- `diag` is the standard `Diagonalization.build`. -/
  diag_eq : diag = Diagonalization.build _ (path.symmetrizedObserve_hermitian t target targetPos)
  /-- Endpoint gap certificate at `t`. -/
  clear : EndpointClear diag

/-- Complete certified preparation of a progressively supplied Hermitian channel path.

Retains the derived accuracy `target > 0`, both endpoint Hermitian diagonalizations
and `ClearInverse` gap certificates, the exact proof that `n^2 * target` falls strictly
inside `min start.clear.inverse.inertiaRadiusSq stop.clear.inverse.inertiaRadiusSq`, and the
constructed interpolating piecewise-linear Hermitian polynomial `Chain`. -/
structure PreparedChannelPath {n : Nat} (path : HermitianChannelPath n) where
  /-- Certified squared entrywise accuracy target `target > 0`. -/
  target : Rational
  /-- Positivity of `target`. -/
  targetPos : 0 < target
  /-- Certified Hermitian diagonalization and gap certificate at `tStart`. -/
  start : PreparedChannelEndpoint path path.tStart target targetPos
  /-- Certified Hermitian diagonalization and gap certificate at `tStop`. -/
  stop : PreparedChannelEndpoint path path.tStop target targetPos
  /-- Derived gap sufficiency: every compatible endpoint reading lies strictly within
  both `ClearInverse.inertiaRadiusSq` stability balls. -/
  sufficient : (n : Rational) ^ 2 * target <
    min start.clear.inverse.inertiaRadiusSq stop.clear.inverse.inertiaRadiusSq
  /-- Interpolated piecewise-linear Hermitian polynomial approximation on `[tStart, tStop]`. -/
  approx : InterpolatedPath path target targetPos

namespace PreparedChannelPath

variable {n : Nat} {path : HermitianChannelPath n}

/-- `EndpointClear` certificate for the interpolated path's left endpoint. -/
def approxStartClear (prep : PreparedChannelPath path) :
    EndpointClear (Diagonalization.build
      (prep.approx.head.eval prep.approx.head.start)
      (prep.approx.head.eval_hermitian prep.approx.chain.headHermitian prep.approx.head.start)) :=
  Crossings.endpointClearOfEq prep.approx.start_eval.symm (prep.start.diag_eq ▸ prep.start.clear)

/-- `EndpointClear` certificate for the interpolated path's right endpoint. -/
def approxEndClear (prep : PreparedChannelPath path) :
    EndpointClear (Diagonalization.build
      (prep.approx.chain.lastPiece.eval prep.approx.chain.lastPiece.stop)
      (prep.approx.chain.lastPiece.eval_hermitian prep.approx.chain.lastHermitian
        prep.approx.chain.lastPiece.stop)) :=
  Crossings.endpointClearOfEq prep.approx.stop_eval.symm (prep.stop.diag_eq ▸ prep.stop.clear)

/-- Certified spectral flow of the progressively supplied Hermitian channel path,
computed directly as the suspension winding of the interpolated polynomial Hermitian path. -/
def channelSpectralFlow (prep : PreparedChannelPath path) : Int :=
  suspensionWindingOfClear prep.approx.chain prep.approxStartClear prep.approxEndClear 1 (by decide)

/-- **Inertia-jump identity (`channelSpectralFlow_eq_inertia_diff`):**
the certified channel spectral flow equals the exact endpoint negative-inertia drop
`neg(H(a)) - neg(H(b))` (net upward eigenvalue crossings through zero). -/
theorem channelSpectralFlow_eq_inertia_diff (prep : PreparedChannelPath path) :
    prep.channelSpectralFlow =
      (prep.start.diag.signCounts.negative : Int) - (prep.stop.diag.signCounts.negative : Int) := by
  unfold channelSpectralFlow
  rw [suspensionWindingOfClear_eq_inertia_diff]
  have hS := Crossings.signCounts_eq_of_matrix_eq prep.approx.start_eval
    (prep.approx.head.eval_hermitian prep.approx.chain.headHermitian prep.approx.head.start)
    (path.symmetrizedObserve_hermitian path.tStart prep.target prep.targetPos)
  have hE := Crossings.signCounts_eq_of_matrix_eq prep.approx.stop_eval
    (prep.approx.chain.lastPiece.eval_hermitian prep.approx.chain.lastHermitian
      prep.approx.chain.lastPiece.stop)
    (path.symmetrizedObserve_hermitian path.tStop prep.target prep.targetPos)
  rw [prep.start.diag_eq, prep.stop.diag_eq, hS, hE]

/-- Every compatible Hermitian reading at `path.tStart` has the exact same `SignCounts`
as `prep.start.diag` (and in particular zero nullity). -/
theorem start_compatible_signCounts_eq (prep : PreparedChannelPath path)
    {M : SquareMatrix Canonical n} (hCompat : path.CompatibleAt path.tStart prep.target prep.targetPos M)
    (candDiag : Diagonalization M) :
    candDiag.signCounts = prep.start.diag.signCounts := by
  let obs := path.symmetrizedObserve path.tStart prep.target prep.targetPos
  let err : SquareMatrix Canonical n := matrixOfFn fun r c => obs r c - M r c
  have hSame : obs = SquareMatrix.add M err := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.add_apply, matrixOfFn_apply]
    ring1
  have hSmall : Norm.matrix err < prep.start.clear.inverse.inertiaRadiusSq :=
    (path.norm_sub_symmetrizedObserve_le path.tStart prep.target prep.targetPos hCompat).trans_lt
      (prep.sufficient.trans_le (Basic.min_le_left _ _))
  exact ClearInverse.signCounts_perturbation
    (path.symmetrizedObserve_hermitian path.tStart prep.target prep.targetPos)
    prep.start.clear.inverse M err hCompat.1 hSame hSmall candDiag

/-- Every compatible Hermitian reading at `path.tStop` has the exact same `SignCounts`
as `prep.stop.diag` (and in particular zero nullity). -/
theorem end_compatible_signCounts_eq (prep : PreparedChannelPath path)
    {M : SquareMatrix Canonical n} (hCompat : path.CompatibleAt path.tStop prep.target prep.targetPos M)
    (candDiag : Diagonalization M) :
    candDiag.signCounts = prep.stop.diag.signCounts := by
  let obs := path.symmetrizedObserve path.tStop prep.target prep.targetPos
  let err : SquareMatrix Canonical n := matrixOfFn fun r c => obs r c - M r c
  have hSame : obs = SquareMatrix.add M err := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.add_apply, matrixOfFn_apply]
    ring1
  have hSmall : Norm.matrix err < prep.stop.clear.inverse.inertiaRadiusSq :=
    (path.norm_sub_symmetrizedObserve_le path.tStop prep.target prep.targetPos hCompat).trans_lt
      (prep.sufficient.trans_le (Basic.min_le_right _ _))
  exact ClearInverse.signCounts_perturbation
    (path.symmetrizedObserve_hermitian path.tStop prep.target prep.targetPos)
    prep.stop.clear.inverse M err hCompat.1 hSame hSmall candDiag

/-- **Approximation-independence theorem (`channelSpectralFlow_wellDefined`):**
for EVERY compatible piecewise-polynomial Hermitian approximation `otherHead :: otherTail`
whose endpoints are compatible with the channel at `prep.target`, both endpoints are
automatically clear and its suspension spectral flow (for any positive `ε > 0`) equals
`prep.channelSpectralFlow` identically. -/
theorem channelSpectralFlow_wellDefined (prep : PreparedChannelPath path)
    {otherHead : RawPiece n} {otherTail : List (RawPiece n)}
    (otherChain : Chain (otherHead :: otherTail))
    (hStartCompat : path.CompatibleAt path.tStart prep.target prep.targetPos
      (otherHead.eval otherHead.start))
    (hEndCompat : path.CompatibleAt path.tStop prep.target prep.targetPos
      (otherChain.lastPiece.eval otherChain.lastPiece.stop))
    (ε : Rational) (hε : 0 < ε) :
    let hS := otherHead.eval_hermitian otherChain.headHermitian otherHead.start
    let hE := otherChain.lastPiece.eval_hermitian otherChain.lastHermitian otherChain.lastPiece.stop
    let sDiag := Diagonalization.build (otherHead.eval otherHead.start) hS
    let eDiag := Diagonalization.build (otherChain.lastPiece.eval otherChain.lastPiece.stop) hE
    have hSZero : sDiag.signCounts.zero = 0 := by
      rw [prep.start_compatible_signCounts_eq hStartCompat sDiag]
      exact Crossings.clearInverse_signCounts_zero_eq_zero
        (path.symmetrizedObserve_hermitian path.tStart prep.target prep.targetPos)
        prep.start.clear.inverse
    have hEZero : eDiag.signCounts.zero = 0 := by
      rw [prep.end_compatible_signCounts_eq hEndCompat eDiag]
      exact Crossings.clearInverse_signCounts_zero_eq_zero
        (path.symmetrizedObserve_hermitian path.tStop prep.target prep.targetPos)
        prep.stop.clear.inverse
    suspensionWindingOfClear otherChain
      (Crossings.endpointClearOfZeroNullity sDiag hSZero)
      (Crossings.endpointClearOfZeroNullity eDiag hEZero) ε hε =
      prep.channelSpectralFlow := by
  intro hS hE sDiag eDiag hSZero hEZero
  rw [suspensionWindingOfClear_eq_inertia_diff, prep.channelSpectralFlow_eq_inertia_diff]
  have hSC := prep.start_compatible_signCounts_eq hStartCompat sDiag
  have hEC := prep.end_compatible_signCounts_eq hEndCompat eDiag
  rw [hSC, hEC]

/-- **Cross-preparation invariance (`cross_preparation_agree`):**
any two `PreparedChannelPath`s certifying the same `HermitianChannelPath` (possibly at different
accuracy targets and subdivision counts) whose endpoint enclosure balls admit common compatible
Hermitian readings `MStart` and `MEnd` certify the exact same `channelSpectralFlow`. -/
theorem cross_preparation_agree (prep₁ prep₂ : PreparedChannelPath path)
    (MStart MEnd : SquareMatrix Canonical n)
    (hS₁ : path.CompatibleAt path.tStart prep₁.target prep₁.targetPos MStart)
    (hS₂ : path.CompatibleAt path.tStart prep₂.target prep₂.targetPos MStart)
    (hE₁ : path.CompatibleAt path.tStop prep₁.target prep₁.targetPos MEnd)
    (hE₂ : path.CompatibleAt path.tStop prep₂.target prep₂.targetPos MEnd) :
    prep₁.channelSpectralFlow = prep₂.channelSpectralFlow := by
  let dStart := Diagonalization.build MStart hS₁.1
  let dEnd := Diagonalization.build MEnd hE₁.1
  have hS1 := prep₁.start_compatible_signCounts_eq hS₁ dStart
  have hS2 := prep₂.start_compatible_signCounts_eq hS₂ dStart
  have hE1 := prep₁.end_compatible_signCounts_eq hE₁ dEnd
  have hE2 := prep₂.end_compatible_signCounts_eq hE₂ dEnd
  rw [prep₁.channelSpectralFlow_eq_inertia_diff, prep₂.channelSpectralFlow_eq_inertia_diff,
    ← hS1, ← hE1, hS2, hE2]

end PreparedChannelPath

/-! ## Executable bounded preparation with typed unresolved diagnostics -/

/-- Explicit finite execution budget for progressive Hermitian channel spectral flow. -/
structure ChannelPathRequest where
  /-- Initial squared entrywise accuracy target `target₀ > 0`. -/
  initialTarget : Rational
  /-- Positivity of `initialTarget`. -/
  initialTargetPos : 0 < initialTarget
  /-- Maximum number of quartering refinements `target_k = initialTarget / 4^k`. -/
  maxRefinements : Nat
  /-- Number of uniform interpolation subintervals minus one (`subdivisions + 1` pieces). -/
  subdivisions : Nat

constructive_injectivity ChannelPathRequest

/-- Typed unresolved diagnostics when bounded progressive preparation cannot certify endpoint gaps. -/
inductive ChannelPathUnresolvedReason {n : Nat} (path : HermitianChannelPath n) (req : ChannelPathRequest) where
  /-- Observed symmetrized matrix at `tStart` was exactly singular at the final refinement stage. -/
  | startEndpointSingular (stage : Nat) (target : Rational) (hPos : 0 < target)
      (ep : EndpointPreparation (path.symmetrizedObserve path.tStart target hPos)
        (path.symmetrizedObserve_hermitian path.tStart target hPos))
      (index : Fin n) (zeroDiag : ep.diagonalization.diagonal index index = 0)
  /-- Observed symmetrized matrix at `tStop` was exactly singular at the final refinement stage. -/
  | endEndpointSingular (stage : Nat) (target : Rational) (hPos : 0 < target)
      (ep : EndpointPreparation (path.symmetrizedObserve path.tStop target hPos)
        (path.symmetrizedObserve_hermitian path.tStop target hPos))
      (index : Fin n) (zeroDiag : ep.diagonalization.diagonal index index = 0)
  /-- Both endpoints were invertible, but `n^2 * target` still exceeded the derived stability radius
  at the final refinement stage. -/
  | insufficientEndpointGap (stage : Nat) (target : Rational) (hPos : 0 < target)
      (startRadius endRadius : Rational)
      (notSmall : ¬ ((n : Rational) ^ 2 * target < min startRadius endRadius))

/-- Typed outcome of bounded progressive Hermitian channel spectral flow preparation. -/
inductive ChannelPathOutcome {n : Nat} (path : HermitianChannelPath n) (req : ChannelPathRequest) where
  /-- Certified endpoint gaps, interpolating polynomial Hermitian path, and invariant spectral flow. -/
  | certified (prep : PreparedChannelPath path)
  /-- Finite refinement budget exhausted without endpoint gap certification. -/
  | unresolved (reason : ChannelPathUnresolvedReason path req)

/-- Check one concrete accuracy stage `(stage, target, hPos)` and attempt to build `PreparedChannelPath`. -/
private def checkChannelStage {n : Nat} (path : HermitianChannelPath n) (req : ChannelPathRequest)
    (stage : Nat) (target : Rational) (hPos : 0 < target) : ChannelPathOutcome path req :=
  let epStart := prepareEndpoint (path.symmetrizedObserve path.tStart target hPos)
    (path.symmetrizedObserve_hermitian path.tStart target hPos)
  match epStart.outcome with
  | .singular idx zDiag =>
      .unresolved (.startEndpointSingular stage target hPos epStart idx zDiag)
  | .clear startClear =>
      let epEnd := prepareEndpoint (path.symmetrizedObserve path.tStop target hPos)
        (path.symmetrizedObserve_hermitian path.tStop target hPos)
      match epEnd.outcome with
      | .singular idx zDiag =>
          .unresolved (.endEndpointSingular stage target hPos epEnd idx zDiag)
      | .clear endClear =>
          let rStart := startClear.inverse.inertiaRadiusSq
          let rEnd := endClear.inverse.inertiaRadiusSq
          if hSuff : (n : Rational) ^ 2 * target < min rStart rEnd then
            let approx := interpolatePath path target hPos req.subdivisions
            .certified
              { target
                targetPos := hPos
                start :=
                  { diag := epStart.diagonalization
                    diag_eq := epStart.diagonalization_eq
                    clear := startClear }
                stop :=
                  { diag := epEnd.diagonalization
                    diag_eq := epEnd.diagonalization_eq
                    clear := endClear }
                sufficient := hSuff
                approx }
          else
            .unresolved (.insufficientEndpointGap stage target hPos rStart rEnd hSuff)

/-- Structural recursion scanning quartered accuracy targets `target / 4^k`. -/
private def scanChannelStages {n : Nat} (path : HermitianChannelPath n) (req : ChannelPathRequest) :
    (fuel stage : Nat) → (target : Rational) → (0 < target) → ChannelPathOutcome path req
  | 0, stage, target, hPos =>
      checkChannelStage path req stage target hPos
  | fuel + 1, stage, target, hPos =>
      match checkChannelStage path req stage target hPos with
      | .certified prep => .certified prep
      | .unresolved _ =>
          scanChannelStages path req fuel (stage + 1) (target / 4)
            (div_pos_direct hPos (by decide))

/-- Executable bounded preparation of a progressively supplied Hermitian channel path. -/
def prepareChannelPath {n : Nat} (path : HermitianChannelPath n) (req : ChannelPathRequest) :
    ChannelPathOutcome path req :=
  scanChannelStages path req req.maxRefinements 0 req.initialTarget req.initialTargetPos

end Purelib.LinearAlgebra.SpectralFlow.Approximation
