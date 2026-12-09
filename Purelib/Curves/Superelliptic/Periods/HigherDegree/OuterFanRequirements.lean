module

public import Purelib.Curves.Superelliptic.Branches.Collars
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Pullback.Residual
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Pullback
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.BranchDensity
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord.Increment.Payment
public import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Geometry.Rational.Box.Bounds
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Pullback.Observation
import Purelib.Curves.Superelliptic.Charts.Branch.Samples
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Power
import Purelib.Data.Gaussian.Norm.Reciprocal
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Uniform non-circular pre-stage requirements and scalar bounds for outer-fan contacts -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_mul)
open Purelib.Data.Gaussian.Norm.Power (normSq_pow)
open Purelib.Data.Gaussian.Norm.Reciprocal
open Purelib.Data.Gaussian.Power.Bounds.ApproximationQuotientVariation (powerSlope powerSlope_nonnegative)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_eq_mul_pow quarterRadius_nonneg)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_zero)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed (FixedSlopeFrame)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport
  (residualCoefficient stepBaseAllowance)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon

section ScalarHelpers

/-- Maximum of a natural-valued family over a finite index set, starting from a floor. -/
public def finMaxNat (floor : Nat) : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => floor
  | _ + 1, f => max (finMaxNat floor (fun i => f i.castSucc)) (f (Fin.last _))

/-- The finite maximum is at least the supplied floor. -/
public theorem floor_le_finMaxNat (floor : Nat) :
    ∀ {n : Nat} (f : Fin n → Nat), floor ≤ finMaxNat floor f
  | 0, _ => Nat.le_refl _
  | _ + 1, f => (floor_le_finMaxNat floor (fun i => f i.castSucc)).trans (Nat.Order.le_max_left _ _)

/-- Every entry is bounded above by the finite maximum. -/
public theorem le_finMaxNat (floor : Nat) :
    ∀ {n : Nat} (f : Fin n → Nat) (i : Fin n), f i ≤ finMaxNat floor f
  | 0, _, i => i.elim0
  | n + 1, f, i => by
    by_cases last : i.val = n
    · have same : i = Fin.last n := Fin.ext last
      rw [same]
      exact Nat.Order.le_max_right _ _
    · have lt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) last
      have same : i = (⟨i.val, lt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [same]
      exact (le_finMaxNat floor (fun j => f j.castSucc) ⟨i.val, lt⟩).trans (Nat.Order.le_max_left _ _)

/-- Three-level nested natural maximum over dependent `Fin` families. -/
public def finMaxNat3 {n1 : Nat} {n2 : Fin n1 → Nat} {n3 : (i : Fin n1) → Fin (n2 i) → Nat}
    (floor : Nat) (f : (i : Fin n1) → (j : Fin (n2 i)) → Fin (n3 i j) → Nat) : Nat :=
  finMaxNat floor fun i => finMaxNat floor fun j => finMaxNat floor fun k => f i j k

/-- Every entry is bounded above by the three-level finite natural maximum. -/
public theorem le_finMaxNat3 {n1 : Nat} {n2 : Fin n1 → Nat} {n3 : (i : Fin n1) → Fin (n2 i) → Nat}
    (floor : Nat) (f : (i : Fin n1) → (j : Fin (n2 i)) → Fin (n3 i j) → Nat)
    (i : Fin n1) (j : Fin (n2 i)) (k : Fin (n3 i j)) : f i j k ≤ finMaxNat3 floor f :=
  (le_finMaxNat floor (fun k => f i j k) k).trans
    ((le_finMaxNat floor (fun j => finMaxNat floor fun k => f i j k) j).trans
      (le_finMaxNat floor (fun i => finMaxNat floor fun j => finMaxNat floor fun k => f i j k) i))

/-- Maximum of a rational-valued family over a finite index set, starting from a floor. -/
public def finMaxRat (floor : Rational) : {n : Nat} → (Fin n → Rational) → Rational
  | 0, _ => floor
  | _ + 1, f => max (finMaxRat floor (fun i => f i.castSucc)) (f (Fin.last _))

/-- The finite rational maximum is at least the supplied floor. -/
public theorem floor_le_finMaxRat (floor : Rational) :
    ∀ {n : Nat} (f : Fin n → Rational), floor ≤ finMaxRat floor f
  | 0, _ => Basic.le_refl _
  | _ + 1, f => (floor_le_finMaxRat floor (fun i => f i.castSucc)).trans (Basic.le_max_left _ _)

/-- Every entry is bounded above by the finite rational maximum. -/
public theorem le_finMaxRat (floor : Rational) :
    ∀ {n : Nat} (f : Fin n → Rational) (i : Fin n), f i ≤ finMaxRat floor f
  | 0, _, i => i.elim0
  | n + 1, f, i => by
    by_cases last : i.val = n
    · have same : i = Fin.last n := Fin.ext last
      rw [same]
      exact Basic.le_max_right _ _
    · have lt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) last
      have same : i = (⟨i.val, lt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [same]
      exact (le_finMaxRat floor (fun j => f j.castSucc) ⟨i.val, lt⟩).trans (Basic.le_max_left _ _)

/-- Three-level nested rational maximum over dependent `Fin` families. -/
public def finMaxRat3 {n1 : Nat} {n2 : Fin n1 → Nat} {n3 : (i : Fin n1) → Fin (n2 i) → Nat}
    (floor : Rational) (f : (i : Fin n1) → (j : Fin (n2 i)) → Fin (n3 i j) → Rational) : Rational :=
  finMaxRat floor fun i => finMaxRat floor fun j => finMaxRat floor fun k => f i j k

/-- Every entry is bounded above by the three-level finite rational maximum. -/
public theorem le_finMaxRat3 {n1 : Nat} {n2 : Fin n1 → Nat} {n3 : (i : Fin n1) → Fin (n2 i) → Nat}
    (floor : Rational) (f : (i : Fin n1) → (j : Fin (n2 i)) → Fin (n3 i j) → Rational)
    (i : Fin n1) (j : Fin (n2 i)) (k : Fin (n3 i j)) : f i j k ≤ finMaxRat3 floor f :=
  (le_finMaxRat floor (fun k => f i j k) k).trans
    ((le_finMaxRat floor (fun j => finMaxRat floor fun k => f i j k) j).trans
      (le_finMaxRat floor (fun i => finMaxRat floor fun j => finMaxRat floor fun k => f i j k) i))

/-- Minimum of a rational-valued family over a finite index set, capped by a ceiling. -/
public def finMinRat (ceiling : Rational) : {n : Nat} → (Fin n → Rational) → Rational
  | 0, _ => ceiling
  | _ + 1, f => min (finMinRat ceiling (fun i => f i.castSucc)) (f (Fin.last _))

/-- The finite minimum is at most every entry. -/
public theorem finMinRat_le (ceiling : Rational) :
    ∀ {n : Nat} (f : Fin n → Rational) (i : Fin n), finMinRat ceiling f ≤ f i
  | 0, _, i => i.elim0
  | n + 1, f, i => by
    by_cases last : i.val = n
    · have same : i = Fin.last n := Fin.ext last
      rw [same]
      exact Basic.min_le_right _ _
    · have lt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) last
      have same : i = (⟨i.val, lt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [same]
      exact (Basic.min_le_left _ _).trans (finMinRat_le ceiling (fun j => f j.castSucc) ⟨i.val, lt⟩)

/-- The finite minimum is positive whenever the ceiling and all entries are positive. -/
public theorem finMinRat_pos {ceiling : Rational} (ceilingPos : 0 < ceiling) :
    ∀ {n : Nat} {f : Fin n → Rational}, (∀ i, 0 < f i) → 0 < finMinRat ceiling f
  | 0, _, _ => ceilingPos
  | _ + 1, _, pos =>
    Basic.lt_min (finMinRat_pos ceilingPos (fun i => pos i.castSucc)) (pos (Fin.last _))

/-- Positivity of `32` in `Rational`, proved via kernel reduction. -/
public theorem pos32 : (0 : Rational) < 32 := by decide +kernel

/-- Positivity of `128` in `Rational`, proved via kernel reduction. -/
public theorem pos128 : (0 : Rational) < 128 := by decide +kernel

/-- Cancel a positive right factor from `b * (t / (d * b)) = t / d`. -/
private theorem mul_div_mul_right {b t d : Rational} (bPos : 0 < b) (dPos : 0 < d) :
    b * (t / (d * b)) = t / d := by
  have dbNe : d * b ≠ 0 := (Arithmetic.mul_pos_direct dPos bPos).ne'
  apply Rat.Fraction.Field.mul_right_cancel_of_ne dPos.ne'
  calc
    (b * (t / (d * b))) * d = (t / (d * b)) * (d * b) := by ring1
    _ = t := Rat.Fraction.Field.div_mul_cancel_of_ne t (d * b) dbNe
    _ = (t / d) * d := (Rat.Fraction.Field.div_mul_cancel_of_ne t d dPos.ne').symm

/-- Doubling `t / (4 * d)` twice gives `t / d` for positive `d`. -/
private theorem two_mul_add_div_four {t d : Rational} (dPos : 0 < d) :
    2 * (t / (4 * d) + t / (4 * d)) = t / d := by
  have fdNe : 4 * d ≠ 0 := (Arithmetic.mul_pos_direct (by decide) dPos).ne'
  apply Rat.Fraction.Field.mul_right_cancel_of_ne dPos.ne'
  calc
    (2 * (t / (4 * d) + t / (4 * d))) * d = (t / (4 * d)) * (4 * d) := by ring1
    _ = t := Rat.Fraction.Field.div_mul_cancel_of_ne t (4 * d) fdNe
    _ = (t / d) * d := (Rat.Fraction.Field.div_mul_cancel_of_ne t d dPos.ne').symm

/-- Adding two halves `t / 2 + t / 2 = t`. -/
public theorem half_add_half (t : Rational) : t / 2 + t / 2 = t := by
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
  have h := Rat.Fraction.Field.div_mul_cancel_of_ne t 2 (by decide)
  calc
    (t / 2 + t / 2) * 2 = (t / 2) * 2 + (t / 2) * 2 := by ring1
    _ = t + t := by rw [h]
    _ = t * 2 := by ring1

/-- `powerSlope` is monotone in nonnegative `radiusSq`. -/
private theorem powerSlope_mono {r1 r2 : Rational} (r1Nonneg : 0 ≤ r1) (h : r1 ≤ r2) :
    ∀ n : Nat, powerSlope r1 n ≤ powerSlope r2 n
  | 0 => Basic.le_refl 0
  | n + 1 => by
    change 2 * (powerSlope r1 n * r1 + r1 ^ n) ≤ 2 * (powerSlope r2 n * r2 + r2 ^ n)
    have psNonneg := powerSlope_nonnegative r1Nonneg n
    have term1 := Arithmetic.mul_le_mul_direct (powerSlope_mono r1Nonneg h n) h r1Nonneg
      (psNonneg.trans (powerSlope_mono r1Nonneg h n))
    have term2 := Arithmetic.pow_le_pow_direct r1Nonneg h n
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct term1 term2) (by decide)

/-- `rows.reciprocalVariationBound` is monotone in nonnegative `radius`. -/
public theorem reciprocalVariationBound_mono
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (box : Box) {r1 r2 : Rational}
    (r1Nonneg : 0 ≤ r1) (h : r1 ≤ r2) :
    rows.reciprocalVariationBound box r1 ≤ rows.reciprocalVariationBound box r2 := by
  unfold Curve.RowPolynomials.reciprocalVariationBound Purelib.Polynomial.Dense.Gaussian.PowerSum.variationBound
  refine Arithmetic.mul_le_mul_of_nonneg_left_direct (sumFin_le fun index => ?_)
    (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (powerSlope_mono r1Nonneg h (index.val + 1))
    (Purelib.Polynomial.Dense.Gaussian.Bounds.Box.denseEvalNormMajorant_pos (rows.val index) box).le

/-- The base-slope multiplier is monotone in nonnegative `radius`. -/
public theorem baseSlope_mono
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (box : Box) {r1 r2 : Rational}
    (r1Nonneg : 0 ≤ r1) (h : r1 ≤ r2) :
    ((sheets - 1 : Nat) : Rational) *
      sumFin (fun row => denseLipschitzBound (rows.val row) box * r1 ^ (row.val + 1)) ≤
    ((sheets - 1 : Nat) : Rational) *
      sumFin (fun row => denseLipschitzBound (rows.val row) box * r2 ^ (row.val + 1)) := by
  refine Arithmetic.mul_le_mul_of_nonneg_left_direct (sumFin_le fun row => ?_)
    (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.pow_le_pow_direct r1Nonneg h (row.val + 1))
    (denseLipschitzBound_pos (rows.val row) box).le

/-- Multiplying a nonnegative scale by a unit subinterval width does not increase its square. -/
public theorem scaled_subinterval_sq_le {scale a b : Rational}
    (scaleNonneg : 0 ≤ scale) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (scale * (b - a)) ^ 2 ≤ scale ^ 2 := by
  have diffNonneg : 0 ≤ b - a := Arithmetic.sub_nonneg_direct hab
  have diffLeOne : b - a ≤ 1 := by
    have h1 : b - a ≤ 1 - 0 := Arithmetic.sub_le_sub_direct hb ha
    exact h1.trans_eq (by ring1)
  have prodLe : scale * (b - a) ≤ scale :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct diffLeOne scaleNonneg).trans_eq
      (Rat.Fraction.Field.mul_one_direct scale)
  exact Arithmetic.pow_le_pow_direct (Arithmetic.mul_nonneg_direct scaleNonneg diffNonneg) prodLe 2

/-- Step base allowance is bounded above by a quarter-rate multiple of the word target. -/
public theorem stepBaseAllowance_incrementObservation_le (ordinaryBound target : Rational)
    (targetPos : 0 < target) (depth : Nat) :
    stepBaseAllowance ordinaryBound (Subdivision.EndpointWord.incrementObservationAllowance depth target) ≤
      quarterRadius (target / 32) depth := by
  unfold stepBaseAllowance Subdivision.EndpointWord.incrementObservationAllowance
  have coeffOne : (1 : Rational) ≤ residualCoefficient ordinaryBound := Basic.le_max_left _ _
  have powPos : (0 : Rational) < (4 : Rational) ^ depth :=
    Arithmetic.pow_pos_direct (by decide) depth
  have numPos : (0 : Rational) < (target / 2) / (4 : Rational) ^ depth :=
    Field.div_pos_direct (Field.div_pos_direct targetPos (by decide)) powPos
  have denLe : (16 : Rational) ≤ 16 * residualCoefficient ordinaryBound := by
    calc
      (16 : Rational) = 16 * 1 := by ring1
      _ ≤ 16 * residualCoefficient ordinaryBound :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct coeffOne (by decide +kernel)
  have step1 : ((target / 2) / (4 : Rational) ^ depth) / (16 * residualCoefficient ordinaryBound) ≤
      ((target / 2) / (4 : Rational) ^ depth) / 16 := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Field.inv_le_inv_of_pos_direct (by decide +kernel) denLe) numPos.le
  refine step1.trans_eq ?_
  rw [quarterRadius_eq_mul_pow, show (1 / 4 : Rational) ^ depth = ((4 : Rational) ^ depth)⁻¹ by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.one_mul,
      Rat.Fraction.Field.inv_pow_direct]]
  have c32 : (2 : Rational)⁻¹ * (16 : Rational)⁻¹ = (32 : Rational)⁻¹ := by decide +kernel
  simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
  calc
    target * (2 : Rational)⁻¹ * ((4 : Rational) ^ depth)⁻¹ * (16 : Rational)⁻¹ =
        target * ((2 : Rational)⁻¹ * (16 : Rational)⁻¹) * ((4 : Rational) ^ depth)⁻¹ := by ring1
    _ = target * (32 : Rational)⁻¹ * ((4 : Rational) ^ depth)⁻¹ := by rw [c32]

/-- The quadratic term in the outer fan bound is at most `target` under uniform upper bounds. -/
public theorem outerFan_quadratic_le_of_bounds
    {widthError baseSlope baseBound baseTarget variation varBound ordTol recTarget
      slopeSq slopeBound sourceScale sourceBound target : Rational}
    (targetPos : 0 < target) (baseSlopeNonneg : 0 ≤ baseSlope) (varNonneg : 0 ≤ variation)
    (slopeSqNonneg : 0 ≤ slopeSq) (sourceScaleNonneg : 0 ≤ sourceScale)
    (ordTolPos : 0 < ordTol) (recTargetPos : 0 < recTarget) (baseTargetPos : 0 < baseTarget)
    (baseGe : baseSlope ≤ baseBound) (varGe : variation ≤ varBound)
    (slopeGe : slopeSq ≤ slopeBound) (sourceGe : sourceScale ≤ sourceBound) :
    let sSource := max 1 sourceBound
    let sSlope := max 1 slopeBound
    let sBase := max 1 baseBound
    let sVar := max 1 varBound
    widthError ≤ target / (8 * sSource) →
    baseTarget ≤ target / (32 * sSource * sSlope * sBase) →
    ordTol ≤ target / (128 * sSource * sSlope * sVar) →
    recTarget ≤ target / (128 * sSource * sSlope * sVar) →
    4 * (widthError + 2 * (baseSlope * baseTarget + variation * (2 * (ordTol + recTarget))) * slopeSq) *
      sourceScale ≤ target := by
  intro sSource sSlope sBase sVar hWidth hBase hOrd hRec
  have sSourcePos : (0 : Rational) < sSource := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have sSlopePos : (0 : Rational) < sSlope := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have sBasePos : (0 : Rational) < sBase := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have sVarPos : (0 : Rational) < sVar := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have d32Pos : (0 : Rational) < 32 * sSource * sSlope :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct pos32 sSourcePos) sSlopePos
  have d32vPos : (0 : Rational) < 32 * sSource * sSlope * sVar :=
    Arithmetic.mul_pos_direct d32Pos sVarPos
  have basePart : baseSlope * baseTarget ≤ target / (32 * sSource * sSlope) :=
    (Arithmetic.mul_le_mul_direct (baseGe.trans (Basic.le_max_right _ _)) hBase baseTargetPos.le sBasePos.le).trans_eq
      (mul_div_mul_right sBasePos d32Pos)
  have tolSum : 2 * (ordTol + recTarget) ≤ target / (32 * sSource * sSlope * sVar) := by
    have h1 : 2 * (ordTol + recTarget) ≤
        2 * (target / (128 * sSource * sSlope * sVar) + target / (128 * sSource * sSlope * sVar)) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct hOrd hRec) (by decide)
    have h128 : (128 * sSource * sSlope * sVar : Rational) = 4 * (32 * sSource * sSlope * sVar) := by ring1
    rw [h128] at h1
    exact h1.trans_eq (two_mul_add_div_four d32vPos)
  have varPart : variation * (2 * (ordTol + recTarget)) ≤ target / (32 * sSource * sSlope) := by
    have sumPos : (0 : Rational) < 2 * (ordTol + recTarget) :=
      Arithmetic.mul_pos_direct (by decide) (Arithmetic.add_pos_of_nonneg_of_pos_direct ordTolPos.le recTargetPos)
    exact (Arithmetic.mul_le_mul_direct (varGe.trans (Basic.le_max_right _ _)) tolSum sumPos.le sVarPos.le).trans_eq
      (mul_div_mul_right sVarPos d32Pos)
  have innerNonneg : (0 : Rational) ≤ baseSlope * baseTarget + variation * (2 * (ordTol + recTarget)) :=
    add_nonneg (Arithmetic.mul_nonneg_direct baseSlopeNonneg baseTargetPos.le)
      (Arithmetic.mul_nonneg_direct varNonneg
        (Arithmetic.mul_nonneg_direct (by decide) (add_nonneg ordTolPos.le recTargetPos.le)))
  have tangentPart : 2 * (baseSlope * baseTarget + variation * (2 * (ordTol + recTarget))) * slopeSq ≤
      target / (8 * sSource) := by
    have hSum : baseSlope * baseTarget + variation * (2 * (ordTol + recTarget)) ≤
        target / (32 * sSource * sSlope) + target / (32 * sSource * sSlope) :=
      Arithmetic.add_le_add_direct basePart varPart
    have h1 : 2 * (baseSlope * baseTarget + variation * (2 * (ordTol + recTarget))) * slopeSq ≤
        2 * (target / (32 * sSource * sSlope) + target / (32 * sSource * sSlope)) * sSlope :=
      Arithmetic.mul_le_mul_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hSum (by decide))
        (slopeGe.trans (Basic.le_max_right _ _))
        slopeSqNonneg
        (Arithmetic.mul_nonneg_direct (by decide) (innerNonneg.trans hSum))
    have h32 : (32 * sSource * sSlope : Rational) = 4 * (8 * sSource * sSlope) := by ring1
    have d8Pos : (0 : Rational) < 8 * sSource := Arithmetic.mul_pos_direct (by decide) sSourcePos
    have d8sPos : (0 : Rational) < 8 * sSource * sSlope := Arithmetic.mul_pos_direct d8Pos sSlopePos
    rw [h32] at h1
    refine h1.trans_eq ?_
    rw [two_mul_add_div_four d8sPos, Rat.Fraction.Field.mul_comm]
    exact mul_div_mul_right sSlopePos d8Pos
  have totalSum : widthError + 2 * (baseSlope * baseTarget + variation * (2 * (ordTol + recTarget))) * slopeSq ≤
      target / (8 * sSource) + target / (8 * sSource) :=
    Arithmetic.add_le_add_direct hWidth tangentPart
  have d8Pos : (0 : Rational) < 8 * sSource := Arithmetic.mul_pos_direct (by decide) sSourcePos
  have rhsNonneg : (0 : Rational) ≤ 4 * (target / (8 * sSource) + target / (8 * sSource)) :=
    Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg (Field.div_pos_direct targetPos d8Pos).le (Field.div_pos_direct targetPos d8Pos).le)
  have final : 4 * (widthError + 2 * (baseSlope * baseTarget + variation * (2 * (ordTol + recTarget))) * slopeSq) *
      sourceScale ≤ 4 * (target / (8 * sSource) + target / (8 * sSource)) * sSource :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct totalSum (by decide)) sourceScaleNonneg).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (sourceGe.trans (Basic.le_max_right _ _)) rhsNonneg)
  refine final.trans_eq ?_
  have h8 : (8 * sSource : Rational) = 4 * (2 * sSource) := by ring1
  have d2sPos : (0 : Rational) < 2 * sSource := Arithmetic.mul_pos_direct (by decide) sSourcePos
  rw [h8]
  calc
    4 * (target / (4 * (2 * sSource)) + target / (4 * (2 * sSource))) * sSource =
        2 * (2 * (target / (4 * (2 * sSource)) + target / (4 * (2 * sSource)))) * sSource := by ring1
    _ = 2 * (target / (2 * sSource)) * sSource := by rw [two_mul_add_div_four d2sPos]
    _ = 2 * (sSource * (target / (2 * sSource))) := by ring1
    _ = 2 * (target / 2) := by rw [mul_div_mul_right sSourcePos (by decide : (0 : Rational) < 2)]
    _ = (target / 2) * 2 := by ring1
    _ = target := Rat.Fraction.Field.div_mul_cancel_of_ne target 2 (by decide)

/-- Uniform squared-norm bound on the branch chart derivative slope over its retained box. -/
public theorem branch_paidSlope_normSq_le
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {higher : 1 < curve.polynomial.natDegree}
    {neighborhoods : Neighborhoods curve} {branch : Fin curve.polynomial.natDegree}
    {point : Canonical} {inside : (neighborhoods.box branch).Contains point}
    (coordinate : Coordinate neighborhoods branch point inside) (stage : Nat) :
    normSq (coordinate.paidSlope.sample stage) ≤
      normSq (sheets : Canonical) * (neighborhoods.box branch).normSqBound ^ (sheets - 1) *
        ((neighborhoods.separation higher).margin / 8)⁻¹ := by
  rw [coordinate.paidSlope_sample stage, normSq_mul, normSq_mul, normSq_pow]
  have marginPos : 0 < (neighborhoods.separation higher).margin :=
    (neighborhoods.separation higher).margin_pos
  have floorPos : 0 < (neighborhoods.separation higher).margin / 8 :=
    Field.div_pos_direct marginPos (by decide)
  have lowerEq : coordinate.apart.certificate.lowerSq = (neighborhoods.separation higher).margin / 8 := by
    cases neighborhoods with
    | mk positive roots preparation realization =>
      cases roots with
      | terminal _ deg => exact (Nat.ne_of_gt higher deg).elim
      | higher _ _ =>
        exact Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood.Coordinate.lowerSq_eq
          (inside := (realization.get branch).fibre.power_inside ⟨sheets, positive⟩ point inside)
          coordinate.original
  have derivLower : (neighborhoods.separation higher).margin / 8 ≤
      normSq ((Purelib.Polynomial.Dense.Gaussian.GCD.derivative curve.polynomial).eval
        (coordinate.paidReading stage)) := by
    have paid := coordinate.paidDerivative_lower stage
    rw [coordinate.paidDerivative_sample stage, lowerEq] at paid
    exact paid
  have invBound := normSq_le floorPos derivLower
  have ptBound : normSq point ≤ (neighborhoods.box branch).normSqBound :=
    Purelib.Geometry.Rational.Box.normSq_le_normSqBound inside
  have powBound : normSq point ^ (sheets - 1) ≤ (neighborhoods.box branch).normSqBound ^ (sheets - 1) :=
    Arithmetic.pow_le_pow_direct (normSq_nonneg point) ptBound (sheets - 1)
  have numBound : normSq (sheets : Canonical) * normSq point ^ (sheets - 1) ≤
      normSq (sheets : Canonical) * (neighborhoods.box branch).normSqBound ^ (sheets - 1) :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct powBound (normSq_nonneg _)
  have numNonneg : 0 ≤ normSq (sheets : Canonical) * normSq point ^ (sheets - 1) :=
    Arithmetic.mul_nonneg_direct (normSq_nonneg _) (Arithmetic.pow_nonneg_direct (normSq_nonneg _) _)
  exact Arithmetic.mul_le_mul_direct numBound invBound (normSq_nonneg _) (numNonneg.trans numBound)

/-- Select a depth floor bounding the fixed-slope branch density error at all later depths and stages. -/
public def polynomialDensityError_le_of_ge
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    {ambient : Box} {track : RootIsolation.Track.Basic.WindingOneTrack curve.polynomial ambient}
    {separation : Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic.Certificate
      curve.polynomial ambient}
    {neighborhood : RootIsolation.Track.Inverse.Neighborhood track separation}
    {zeroInside : neighborhood.fibre.box.Contains 0}
    {center : RootIsolation.Owner.Local.Fibre.Neighborhood.Coordinate neighborhood.fibre 0 zeroInside}
    (rows : curve.RowPolynomials coefficients)
    (anchor : RootIsolation.Track.Inverse.Neighborhood.FixedSlopeAnchor center)
    (region : Box) (target : Rational) (targetPos : 0 < target) :
    { depthFloor : Nat // ∀ depth stage, depthFloor ≤ depth → depth ≤ stage →
      rows.polynomialDensityError anchor region (2 * depth) depth stage ≤ target } := by
  let err0 := rows.polynomialDensityError anchor region 0 0 0
  let scale := max 1 err0
  have scaleNonneg : 0 ≤ scale := (by decide : (0 : Rational) ≤ 1).trans (Basic.le_max_left _ _)
  let sel := Selection.build scale scaleNonneg 0 target targetPos
  refine ⟨sel.stage, ?_⟩
  intro depth stage depthGe stageGe
  have step1 := rows.polynomialDensityError_le_quarter anchor region stageGe
  have step2 := Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right (1 : Rational) err0)
    (quarterRadius_nonneg (by decide : (0 : Rational) ≤ 1) depth)
  have step3 : scale * quarterRadius 1 depth < target := by
    have acc := sel.later_accurate depthGe
    rw [quarterRadius_eq_mul_pow] at acc
    rw [quarterRadius_eq_mul_pow, Rat.Fraction.Field.one_mul]
    exact acc
  exact (step1.trans step2).trans step3.le

/-- `baseSlope` appearing in `ordinaryTangentCoefficientError` is nonnegative. -/
public theorem baseSlope_nonneg
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (box : Box) {radius : Rational} (radNonneg : 0 ≤ radius) :
    0 ≤ ((sheets - 1 : Nat) : Rational) *
      sumFin (fun row => denseLipschitzBound (rows.val row) box * radius ^ (row.val + 1)) := by
  have wNonneg (row : Fin (sheets - 1)) :
      0 ≤ denseLipschitzBound (rows.val row) box * radius ^ (row.val + 1) :=
    Arithmetic.mul_nonneg_direct (denseLipschitzBound_pos (rows.val row) box).le
      (Arithmetic.pow_nonneg_direct radNonneg (row.val + 1))
  have sNonneg : 0 ≤ sumFin (fun row => denseLipschitzBound (rows.val row) box * radius ^ (row.val + 1)) :=
    (sumFin_zero (n := sheets - 1) (K := Rational)).symm.trans_le
      (sumFin_le (left := fun _ => 0) wNonneg)
  exact Arithmetic.mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) sNonneg

/-- The reciprocal radius of a saved leaf model is nonnegative. -/
public theorem leafRadius_nonneg {bound : Rational} (boundPos : 0 < bound) :
    0 ≤ max (1 + 4 / bound) ((min 1 (bound / 4)) / 4)⁻¹ := by
  have h1 : (0 : Rational) ≤ 1 + 4 / bound :=
    add_nonneg (by decide) (Field.div_pos_direct (by decide) boundPos).le
  exact h1.trans (Basic.le_max_left _ _)

/-- Combine a saved-host reciprocal radius identity with its lower floor and uniform ceiling. -/
public theorem radius_bound_of_eq {r b lo radBound : Rational} (bPos : 0 < b)
    (hEq : r = max (1 + 4 / b) (lo / 4)⁻¹) (hLo : lo = min 1 (b / 4))
    (hLe : max (1 + 4 / b) ((min 1 (b / 4)) / 4)⁻¹ ≤ radBound) :
    0 ≤ r ∧ r ≤ radBound := by
  rw [hEq, hLo]
  exact ⟨leafRadius_nonneg bPos, hLe⟩

/-- Transport a rational upper bound across two scalar equalities without `rw` unfolding. -/
public theorem transport_le_two {a b c d bound : Rational} (ha : a = b) (hc : c = d)
    (f : Rational → Rational → Rational) (h : f b d ≤ bound) : f a c ≤ bound := by
  cases ha
  cases hc
  exact h

/-- Reorder the host and cap increments and rewrite the cap increment without tactic `rw`. -/
public theorem combine_increment_bound {a b c : Canonical} {r bound : Rational}
    (capEq : a = b) (measured : normSq (b + c) < r) (rhsLe : r ≤ bound) :
    normSq (c + a) ≤ bound := by
  have same : c + a = b + c := (Purelib.Data.Gaussian.Basic.add_comm c a).trans (congrArg (· + c) capEq)
  exact ((congrArg normSq same).trans_lt measured).le.trans rhsLe

/-- An endpoint word from `0` to `1` has unit squared span. -/
public theorem unit_endpoint_span :
    (Subdivision.Endpoint.last.parameter - Subdivision.Endpoint.first.parameter) ^ 2 = 1 := by
  decide +kernel

/-- Strict ordering of the standard unit endpoints `0 < 1`. -/
public theorem unit_endpoint_lt :
    Subdivision.Endpoint.first.parameter < Subdivision.Endpoint.last.parameter := by
  decide +kernel

/-- Zero lies inside `[0, 1]`. -/
public theorem zero_unit : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1 := ⟨by decide, by decide⟩

/-- Positive width-error target `(allowance / 2) / (8 * max 1 sourceBound)`. -/
@[expose] public def outerFanWidthTarget (sourceBound allowance : Rational) (allowancePos : 0 < allowance) :
    { value : Rational // 0 < value } :=
  let targetPos : 0 < allowance / 2 := Field.div_pos_direct allowancePos (by decide)
  let sSourcePos : (0 : Rational) < max 1 sourceBound :=
    (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  ⟨(allowance / 2) / (8 * max 1 sourceBound),
    Field.div_pos_direct targetPos (Arithmetic.mul_pos_direct (by decide) sSourcePos)⟩

set_option genInjectivity false in
/-- Uniform scalar ceilings covering every outer-fan mixed contact of one row family. -/
public structure OuterFanCeilings where
  /-- Uniform upper bound on every outer-fan squared secant width. -/
  sourceBound : Rational
  /-- Uniform upper bound on every saved leaf model reciprocal radius. -/
  radBound : Rational
  /-- Uniform upper bound on every branch chart derivative slope quadrance. -/
  slopeBound : Rational
  /-- Uniform upper bound on `baseSlope` at `radBound`. -/
  baseBound : Rational
  /-- Uniform upper bound on `reciprocalVariationBound` at `radBound`. -/
  varBound : Rational

set_option genInjectivity false in
/-- Uniform pre-stage requirements covering every outer-fan mixed contact of one row family. -/
public structure OuterFanRequirements where
  /-- Uniform scalar ceilings on secant widths, radii, slopes and variations. -/
  ceilings : OuterFanCeilings
  /-- Uniform upper bound on the ordinary leaf-refinement tolerance. -/
  ordTol : Rational
  /-- Positivity of the ordinary tolerance bound. -/
  ordTolPos : 0 < ordTol
  /-- Target passed to every outer-fan reciprocal observation. -/
  recTarget : Rational
  /-- Positivity of the reciprocal observation target. -/
  recTargetPos : 0 < recTarget
  /-- Starting depth of every outer-fan dyadic word. -/
  wordStart : Nat
  /-- Uniform lower bound on the fixed-slope cap primitive depth. -/
  capDepthFloor : Nat

namespace OuterFanRequirements

/-- Uniform upper bound on every outer-fan squared secant width. -/
public abbrev sourceBound (req : OuterFanRequirements) : Rational := req.ceilings.sourceBound

/-- Uniform upper bound on every saved leaf model reciprocal radius. -/
public abbrev radBound (req : OuterFanRequirements) : Rational := req.ceilings.radBound

/-- Uniform upper bound on every branch chart derivative slope quadrance. -/
public abbrev slopeBound (req : OuterFanRequirements) : Rational := req.ceilings.slopeBound

/-- Uniform upper bound on `baseSlope` at `radBound`. -/
public abbrev baseBound (req : OuterFanRequirements) : Rational := req.ceilings.baseBound

/-- Uniform upper bound on `reciprocalVariationBound` at `radBound`. -/
public abbrev varBound (req : OuterFanRequirements) : Rational := req.ceilings.varBound

end OuterFanRequirements

/-- Build `OuterFanRequirements` purely from its five uniform scalar ceilings and depth floor. -/
@[expose] public def requirementsOfScalars
    (sourceBound radBound slopeBound baseBound varBound allowance : Rational)
    (allowancePos : 0 < allowance) (depthFloor : Nat) : OuterFanRequirements :=
  let target := allowance / 2
  let targetPos : 0 < target := Field.div_pos_direct allowancePos (by decide)
  let sSource := max 1 sourceBound
  let sSlope := max 1 slopeBound
  let sBase := max 1 baseBound
  let sVar := max 1 varBound
  let sSourcePos : (0 : Rational) < sSource := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  let sSlopePos : (0 : Rational) < sSlope := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  let sBasePos : (0 : Rational) < sBase := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  let sVarPos : (0 : Rational) < sVar := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  let baseBudget := target / (32 * sSource * sSlope * sBase)
  let baseBudgetPos : 0 < baseBudget :=
    Field.div_pos_direct targetPos
      (Arithmetic.mul_pos_direct
        (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct pos32 sSourcePos) sSlopePos) sBasePos)
  let wordSel := Selection.build (target / 32) (Field.div_pos_direct targetPos pos32).le 0
    baseBudget baseBudgetPos
  let tolBudget := target / (128 * sSource * sSlope * sVar)
  let tolPos : 0 < tolBudget :=
    Field.div_pos_direct targetPos
      (Arithmetic.mul_pos_direct
        (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct pos128 sSourcePos) sSlopePos) sVarPos)
  ⟨⟨sourceBound, radBound, slopeBound, baseBound, varBound⟩, tolBudget, tolPos, tolBudget, tolPos,
    wordSel.stage, depthFloor⟩

/-- Uniform quadratic bound for one outer-fan word vertex directly in terms of `ordinaryTangentCoefficientError`. -/
public theorem outerFan_quad_le_target
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (ambient : Box)
    {sourceBound radBound slopeBound allowance radius widthError sourceScale targetBound ordTol : Rational}
    {slope : Canonical} {wordStage depthFloor : Nat}
    (allowancePos : 0 < allowance) (radNonneg : 0 ≤ radius) (radLe : radius ≤ radBound)
    (slopeLe : normSq slope ≤ slopeBound) (sourceNonneg : 0 ≤ sourceScale) (sourceLe : sourceScale ≤ sourceBound)
    (ordTolPos : 0 < ordTol) :
    let baseBound := ((sheets - 1 : Nat) : Rational) *
      sumFin (fun r => denseLipschitzBound (rows.val r) ambient * radBound ^ (r.val + 1))
    let varBound := rows.reciprocalVariationBound ambient radBound
    let req := requirementsOfScalars sourceBound radBound slopeBound baseBound varBound
      allowance allowancePos depthFloor
    let baseTarget := stepBaseAllowance targetBound
      (Subdivision.EndpointWord.incrementObservationAllowance wordStage (allowance / 2))
    req.wordStart ≤ wordStage →
    widthError ≤ (allowance / 2) / (8 * max 1 sourceBound) →
    ordTol ≤ req.ordTol →
    4 * (widthError + Cap.FixedSlopeSupport.ordinaryTangentCoefficientError rows ambient radius baseTarget
      (2 * (ordTol + req.recTarget)) slope) * sourceScale ≤ allowance / 2 := by
  intro baseBound varBound req baseTarget wordGe widthGe ordLe
  let target := allowance / 2
  have targetPos : 0 < target := Field.div_pos_direct allowancePos (by decide)
  have wordAllowPos : 0 < Subdivision.EndpointWord.incrementObservationAllowance wordStage target :=
    Subdivision.EndpointWord.incrementObservationAllowance_positive wordStage targetPos
  have basePos : 0 < baseTarget := Cap.FixedSlopeSupport.stepBaseAllowance_positive targetBound wordAllowPos
  let baseSlope := ((sheets - 1 : Nat) : Rational) *
    sumFin (fun r => denseLipschitzBound (rows.val r) ambient * radius ^ (r.val + 1))
  let variation := rows.reciprocalVariationBound ambient radius
  have baseSlopeNonneg : 0 ≤ baseSlope := baseSlope_nonneg rows ambient radNonneg
  have varNonneg : 0 ≤ variation := rows.reciprocalVariationBound_nonnegative ambient radius radNonneg
  have baseGe : baseSlope ≤ baseBound := baseSlope_mono rows ambient radNonneg radLe
  have varGe : variation ≤ varBound := reciprocalVariationBound_mono rows ambient radNonneg radLe
  let sSource := max 1 sourceBound
  let sSlope := max 1 slopeBound
  let sBase := max 1 baseBound
  have sSourcePos : (0 : Rational) < sSource := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have sSlopePos : (0 : Rational) < sSlope := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have sBasePos : (0 : Rational) < sBase := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have baseBudgetPos : 0 < target / (32 * sSource * sSlope * sBase) :=
    Field.div_pos_direct targetPos
      (Arithmetic.mul_pos_direct
        (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct pos32 sSourcePos) sSlopePos) sBasePos)
  have baseBoundPaid : baseTarget ≤ target / (32 * sSource * sSlope * sBase) :=
    (stepBaseAllowance_incrementObservation_le targetBound target targetPos wordStage).trans
      ((Selection.build (target / 32) (Field.div_pos_direct targetPos pos32).le 0
        (target / (32 * sSource * sSlope * sBase)) baseBudgetPos).later_accurate wordGe).le
  exact outerFan_quadratic_le_of_bounds targetPos baseSlopeNonneg varNonneg (normSq_nonneg _)
    sourceNonneg ordTolPos req.recTargetPos basePos baseGe varGe slopeLe sourceLe
    widthGe baseBoundPaid ordLe (Basic.le_refl _)

end ScalarHelpers

section CollarMax

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {frame : FixedSlopeFrame original}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}

set_option cleanup.letToHave false in
/-- Squared outer secant scale on one hole and collar row. -/
private def rowOuterSecantSq (saved : realized.Collars start requested squareAt)
    (hole : Fin prepared.faces.holes.length)
    (row : Fin (saved.2.2.get hole).geometry.polygon.joinedReadings.length) : Rational :=
  (BoundaryCurve.Preparation.StripCoordinate.outerSecantScale (saved.2.2.get hole).geometry row) ^ 2

set_option cleanup.letToHave false in
/-- Maximum squared outer secant scale on one saved hole collar. -/
private def holeOuterSecantSq (saved : realized.Collars start requested squareAt)
    (hole : Fin prepared.faces.holes.length) : Rational :=
  finMaxRat 0 (rowOuterSecantSq saved hole)

set_option cleanup.letToHave false in
/-- Uniform upper bound on the squared outer secant scale across all saved collars. -/
public def maxOuterSecantSq (saved : realized.Collars start requested squareAt) : Rational :=
  finMaxRat 0 (holeOuterSecantSq saved)

set_option cleanup.letToHave false in
/-- Every collar row's squared outer secant scale is bounded by `maxOuterSecantSq`. -/
public theorem outerSecantSq_le_maxOuterSecantSq (saved : realized.Collars start requested squareAt)
    (hole : Fin prepared.faces.holes.length)
    (row : Fin (saved.2.2.get hole).geometry.polygon.joinedReadings.length) :
    (BoundaryCurve.Preparation.StripCoordinate.outerSecantScale (saved.2.2.get hole).geometry row) ^ 2 ≤
      maxOuterSecantSq saved :=
  (le_finMaxRat 0 (rowOuterSecantSq saved hole) row).trans (le_finMaxRat 0 (holeOuterSecantSq saved) hole)

end CollarMax

section BranchMax

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}

set_option cleanup.letToHave false in
/-- Derivative slope quadrance ceiling for one branch. -/
private def branchSlopeBoundAt (frame : FixedSlopeFrame original)
    (branch : Fin curve.polynomial.natDegree) : Rational :=
  let model := (frame.get branch).support.cap.neighborhoods
  let margin := (model.separation higher).margin
  normSq (sheets : Canonical) * (model.box branch).normSqBound ^ (sheets - 1) * (margin / 8)⁻¹

set_option cleanup.letToHave false in
/-- Uniform upper bound on the branch derivative slope quadrance across all branches. -/
public def maxBranchSlopeBound (frame : FixedSlopeFrame original) : Rational :=
  finMaxRat 0 (branchSlopeBoundAt frame)

set_option cleanup.letToHave false in
/-- Every branch's derivative slope quadrance ceiling is bounded by `maxBranchSlopeBound`. -/
public theorem branchSlopeBound_le_maxBranchSlopeBound (frame : FixedSlopeFrame original)
    (branch : Fin curve.polynomial.natDegree) :
    let model := (frame.get branch).support.cap.neighborhoods
    let margin := (model.separation higher).margin
    normSq (sheets : Canonical) * (model.box branch).normSqBound ^ (sheets - 1) * (margin / 8)⁻¹ ≤
      maxBranchSlopeBound frame :=
  le_finMaxRat 0 (branchSlopeBoundAt frame) branch

set_option cleanup.letToHave false in
/-- Depth floor paying the fixed-slope density error on one branch. -/
public def branchWidthDepth (frame : FixedSlopeFrame original)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (target : Rational) (targetPos : 0 < target)
    (branch : Fin curve.polynomial.natDegree) : Nat :=
  let support := (frame.get branch).support
  (polynomialDensityError_le_of_ge rows support.anchor support.cap.box target targetPos).val

end BranchMax

section FamilyBounds

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}

set_option cleanup.letToHave false in
/-- Uniform upper bound on the reciprocal radius across every saved leaf model. -/
public def maxLeafRadius
    {frame : FixedSlopeFrame original}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {coordinates : Refinement.Coordinates fine.2.val}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {inverse : PuncturedFaces.CellMeshes.InverseSources prepared.cells savedPolynomial constants ceiling}
    {current ordinaryStart : Nat}
    (models : Coordinates.LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      coordinates inverse current ordinaryStart) : Rational :=
  finMaxRat3 0 fun (cell : Fin prepared.faces.regulars.length)
      (row : Fin (coordinates.get cell).count) (sheet : Fin sheets) =>
    let b := (((models.get cell).get row).get sheet).2.val.region.bound
    max (1 + 4 / b) ((min 1 (b / 4)) / 4)⁻¹

set_option cleanup.letToHave false in
/-- Every saved leaf model's reciprocal radius is bounded by `maxLeafRadius`. -/
public theorem leafRadius_le_maxLeafRadius
    {frame : FixedSlopeFrame original}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {coordinates : Refinement.Coordinates fine.2.val}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {inverse : PuncturedFaces.CellMeshes.InverseSources prepared.cells savedPolynomial constants ceiling}
    {current ordinaryStart : Nat}
    (models : Coordinates.LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      coordinates inverse current ordinaryStart)
    (cell : Fin prepared.faces.regulars.length)
    (row : Fin (coordinates.get cell).count) (sheet : Fin sheets) :
    let b := (((models.get cell).get row).get sheet).2.val.region.bound
    max (1 + 4 / b) ((min 1 (b / 4)) / 4)⁻¹ ≤ maxLeafRadius models :=
  le_finMaxRat3 0 (fun (cell : Fin prepared.faces.regulars.length)
      (row : Fin (coordinates.get cell).count) (sheet : Fin sheets) =>
    let b := (((models.get cell).get row).get sheet).2.val.region.bound
    max (1 + 4 / b) ((min 1 (b / 4)) / 4)⁻¹) cell row sheet

set_option cleanup.letToHave false in
/-- Compute uniform non-circular outer-fan requirements covering all caps and leaf models. -/
@[expose] public def prepareOuterFanRequirements
    (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    (saved : realized.Collars start requested squareAt) {fine : saved.Refinement}
    {coordinates : Refinement.Coordinates fine.2.val}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {inverse : PuncturedFaces.CellMeshes.InverseSources prepared.cells savedPolynomial constants ceiling}
    {current ordinaryStart : Nat}
    (models : Coordinates.LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      coordinates inverse current ordinaryStart)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (allowance : Rational) (allowancePos : 0 < allowance) : OuterFanRequirements :=
  let sourceBound := maxOuterSecantSq saved
  let radBound := maxLeafRadius models
  let slopeBound := maxBranchSlopeBound frame
  let ambient := frame.domains.val.bank.ambient
  let baseBound := ((sheets - 1 : Nat) : Rational) *
    sumFin (fun r => denseLipschitzBound (rows.val r) ambient * radBound ^ (r.val + 1))
  let varBound := rows.reciprocalVariationBound ambient radBound
  let wt := outerFanWidthTarget sourceBound allowance allowancePos
  let depthFloor := finMaxNat 0 (branchWidthDepth frame rows wt.val wt.property)
  requirementsOfScalars sourceBound radBound slopeBound baseBound varBound allowance allowancePos depthFloor

set_option cleanup.letToHave false in
/-- `prepareOuterFanRequirements.ordTol` equals the depth-zero `requirementsOfScalars.ordTol`. -/
public theorem prepareOuterFanRequirements_ordTol_eq
    (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    (saved : realized.Collars start requested squareAt) {fine : saved.Refinement}
    {coordinates : Refinement.Coordinates fine.2.val}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {inverse : PuncturedFaces.CellMeshes.InverseSources prepared.cells savedPolynomial constants ceiling}
    {current ordinaryStart : Nat}
    (models : Coordinates.LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      coordinates inverse current ordinaryStart)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (allowance : Rational) (allowancePos : 0 < allowance) :
    (prepareOuterFanRequirements frame saved models rows allowance allowancePos).ordTol =
      let sourceBound := maxOuterSecantSq saved
      let radBound := maxLeafRadius models
      let slopeBound := maxBranchSlopeBound frame
      let ambient := frame.domains.val.bank.ambient
      let baseBound := ((sheets - 1 : Nat) : Rational) *
        sumFin (fun r => denseLipschitzBound (rows.val r) ambient * radBound ^ (r.val + 1))
      let varBound := rows.reciprocalVariationBound ambient radBound
      (requirementsOfScalars sourceBound radBound slopeBound baseBound varBound allowance allowancePos 0).ordTol := by
  rfl

set_option cleanup.letToHave false in
/-- Every branch's density error is bounded by `outerFanWidthTarget` above `capDepthFloor`. -/
public theorem outerFanRequirements_widthError_le
    (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    (saved : realized.Collars start requested squareAt) {fine : saved.Refinement}
    {coordinates : Refinement.Coordinates fine.2.val}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {inverse : PuncturedFaces.CellMeshes.InverseSources prepared.cells savedPolynomial constants ceiling}
    {current ordinaryStart : Nat}
    (models : Coordinates.LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      coordinates inverse current ordinaryStart)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (allowance : Rational) (allowancePos : 0 < allowance)
    (branch : Fin curve.polynomial.natDegree) {depth stage : Nat}
    (depthGe : (prepareOuterFanRequirements frame saved models rows allowance allowancePos).capDepthFloor ≤ depth)
    (stageGe : depth ≤ stage) :
    let support := (frame.get branch).support
    rows.polynomialDensityError support.anchor support.cap.box (2 * depth) depth stage ≤
      (allowance / 2) / (8 * max 1 (maxOuterSecantSq saved)) := by
  let wt := outerFanWidthTarget (maxOuterSecantSq saved) allowance allowancePos
  let support := (frame.get branch).support
  have brGe : branchWidthDepth frame rows wt.val wt.property branch ≤ depth :=
    (le_finMaxNat 0 (branchWidthDepth frame rows wt.val wt.property) branch).trans depthGe
  exact (polynomialDensityError_le_of_ge rows support.anchor support.cap.box wt.val wt.property).property
    depth stage brGe stageGe

end FamilyBounds

end Purelib.Curves.Superelliptic.Periods.HigherDegree
