module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Separation
import Purelib.LinearAlgebra.Gaussian.QuadraticForm
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
public import Purelib.Curves.Hyperelliptic.Periods.FastStandardCycles
public import Purelib.Curves.Hyperelliptic.Periods.FastTaylorEquivalence
public import Purelib.Curves.Hyperelliptic.Periods.PeriodCurves
import Purelib.Roots.State.WindingOne.Admission
import Purelib.Roots.State.WindingOne.Basic
import Purelib.Roots.Track.AdmissionAccelerated
import Purelib.Roots.Track.Basic

/-!
# Certified computational Riemann period examples (quartic through septic)

Applies the certified fast Taylor-antiderivative period method (`FastStandardCycles` and
`FastTaylorEquivalence`) to the four higher-degree cyclic hyperelliptic curves in
`PeriodCurves`:

* `quarticCurve` (`y² = x⁴ - 1`, genus 1),
* `quinticCurve` (`y² = x⁵ - 1`, genus 2),
* `sexticCurve` (`y² = x⁶ - 1`, genus 2),
* `septicCurve` (`y² = x⁷ - 1`, genus 3).

Each example constructs certified branch isolation via `Admission.check` +
`accelerateByAdmission`, builds a one-pass `FramedPuncturedGrid`, extracts the exact
standard cycles matching `PairedPeriodBank`, computes certified rational-ball enclosures
for `(A, B, Ω = A⁻¹ B)` with `radOmega < 2 × 10⁻⁶`, checks symmetry and Riemann
positivity on the all-ones and basis vectors, and cross-checks exact algebraic relations.
-/

namespace Purelib.Examples.Curves.Hyperelliptic.Periods.Computational

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid
  (BasedBranchBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms (prepare)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational normalize)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (GaussianMatrix RationalVector imaginaryQuadraticForm)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Periods.FastStandardCycles
  (BaseStandardCycles CertifiedOmegaBall DirectPositivityCert TourBankCert certifyOmegaFromAB
   certifyTourBank framedPuncturedGridFast)
open Purelib.Curves.Hyperelliptic.Periods.FastTaylorEquivalence
  (aWalk_eq_prepared anchor_coord_eq bWalk_eq_prepared castWalk omega_entry_close
   omega_imaginaryQuadraticForm_positive)
open Purelib.Curves.Hyperelliptic.Periods.PeriodCurves
  (quarticCurve quinticCurve sexticCurve septicCurve)
open Purelib.Roots.State.WindingOne
open Purelib.Roots.Track.AdmissionAccelerated (accelerateByAdmission admissionData)
open Purelib.Roots.Track.Basic (WindingOneTrack)

/-! ## Helper vectors and pure structural checkers -/

/-- All-ones rational vector of dimension `n`. -/
@[expose] public def onesVector (n : Nat) : RationalVector n :=
  vectorOfFn fun _ => 1

/-- Standard `i`-th coordinate basis vector of dimension `n`. -/
@[expose] public def basisVector {n : Nat} (i : Fin n) : RationalVector n :=
  vectorOfFn fun j => if j = i then 1 else 0

/-- Construct a closed rational box around `(cx, cy)` with half-width `r`. -/
private def makeBox (cx cy r : Rational) : Option Box :=
  if hx : cx - r ≤ cx + r then
    if hy : cy - r ≤ cy + r then
      some { xLower := cx - r, xUpper := cx + r, yLower := cy - r, yUpper := cy + r,
             x_valid := hx, y_valid := hy }
    else none
  else none

/-- Structural-recursion helper to admit every proposed root box into `Fin n → WindingOneState`. -/
private def admitAllStates {f : Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {n : Nat} (centers : Fin n → Rational × Rational) (r : Rational) :
    (k : Nat) → (hk : k ≤ n) →
    Option (∀ i : Fin n, i.val < k → Basic.WindingOneState f (largeSquareBox f))
  | 0, _ => some (fun i hi => (Nat.not_lt_zero i.val hi).elim)
  | k + 1, hk =>
      match admitAllStates centers r k (Nat.le_of_succ_le hk) with
      | none => none
      | some prev =>
          let pr := centers ⟨k, hk⟩
          match makeBox pr.1 pr.2 r with
          | none => none
          | some box =>
              match Admission.check f (largeSquareBox f) box (admissionData f box) 10 with
              | .accepted acc =>
                  some (fun i _ =>
                    if hlt : i.val < k then prev i hlt
                    else acc.state)
              | _ => none

/-- Structural-recursion check for a decidable predicate on `Fin n`. -/
private def checkAllFin {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    (k : Nat) → (hk : k ≤ n) → Option (PLift (∀ i : Fin n, i.val < k → p i))
  | 0, _ => some ⟨fun i hi => (Nat.not_lt_zero i.val hi).elim⟩
  | k + 1, hk =>
      match checkAllFin p k (Nat.le_of_succ_le hk) with
      | none => none
      | some prev =>
          if hcur : p ⟨k, hk⟩ then
            some ⟨fun i hi => by
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
              | inl hlt => exact prev.down i hlt
              | inr heq =>
                  have hFin : i = ⟨k, hk⟩ := Fin.ext heq
                  rw [hFin]
                  exact hcur⟩
          else none

/-- Structural-recursion check for a decidable binary predicate on `Fin n × Fin n`. -/
private def checkAllFin2 {n : Nat} (p : Fin n → Fin n → Prop) [∀ i j, Decidable (p i j)] :
    Option (PLift (∀ i j : Fin n, p i j)) :=
  match checkAllFin (fun i => ∀ j : Fin n, p i j) n (Nat.le_refl n) with
  | none => none
  | some all => some ⟨fun i j => all.down i i.isLt j⟩

/-- Structural-recursion builder for `∀ i : Fin n, Option (α i) → Option (∀ i, α i)`. -/
private def collectFin {n : Nat} {α : Fin n → Type} (f : ∀ i : Fin n, Option (α i)) :
    (k : Nat) → (hk : k ≤ n) → Option (∀ i : Fin n, i.val < k → α i)
  | 0, _ => some (fun i hi => (Nat.not_lt_zero i.val hi).elim)
  | k + 1, hk =>
      match collectFin f k (Nat.le_of_succ_le hk) with
      | none => none
      | some prev =>
          match f ⟨k, hk⟩ with
          | none => none
          | some v =>
              some (fun i hi =>
                if hlt : i.val < k then prev i hlt
                else
                  have heq : i = ⟨k, hk⟩ :=
                    Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.not_lt.mp hlt))
                  heq ▸ v)

/-! ## Certified period package for a concrete curve -/

/-- Complete certified computational period result for a curve `curve : HyperellipticCurve (g + 1)`.

Retains the fast branch isolation, one-pass `FramedPuncturedGrid`, certified `TourBankCert`,
certified normalized period-matrix ball `CertifiedOmegaBall`, symmetry verification, and
Riemann positivity certificates on the all-ones and standard basis vectors. -/
public structure ComputedCurvePeriods {g : Nat} (curve : HyperellipticCurve (g + 1))
    (delta : Rational) where
  /-- Certified fast branch isolation. -/
  branches : BranchIsolation.Data curve
  /-- Degree greater than one witness. -/
  higher : 1 < curve.polynomial.natDegree
  /-- One-pass framed punctured grid built on `branches`. -/
  base : FramedPuncturedGrid curve branches higher
  /-- Certified Taylor single-branch tour bank and unnormalized period matrices `(centerA, centerB)`. -/
  tour : TourBankCert base delta
  /-- Certified rational-ball enclosure for `Ω = A⁻¹ B`. -/
  ball : CertifiedOmegaBall tour.centerA tour.centerB tour.errSqA tour.errSqB
  /-- Symmetry residual of `ball.centerOmega` is within the certified `2 * radOmega` bound. -/
  symmetry_ok : ball.maxSymmetryResidualSq < 4 * ball.radOmega ^ 2
  /-- Certified Riemann positivity `Im(1^T Ω 1) > epsilon > 0`. -/
  positivityOnes : DirectPositivityCert ball.centerOmega ball.radOmega (onesVector (g + 1))
  /-- Certified Riemann positivity `Im(e_i^T Ω e_i) > epsilon > 0` for every basis vector `e_i`. -/
  positivityBasis : ∀ i : Fin (g + 1),
    DirectPositivityCert ball.centerOmega ball.radOmega (basisVector i)

constructive_injectivity ComputedCurvePeriods

namespace ComputedCurvePeriods

variable {g : Nat} {curve : HyperellipticCurve (g + 1)} {delta : Rational}

/-- Exact standard A-cycle walk identity between `computed.base`'s fast cycles and
`PairedPeriodBank` / `PeriodPrograms.Prepared` on ANY `LiftedPuncturedGrid computed.base`. -/
public theorem aWalk_matches_prepared (computed : ComputedCurvePeriods curve delta)
    (lifted : LiftedPuncturedGrid computed.base) (sheet : Fin 2) (index : Fin (g + 1)) :
    let bank := BasedBranchBank.build lifted
    let ordered := bank.ordered sheet
    let paired := OrderedBranchPairs.Ordered.paired ordered
    let prepared := prepare paired
    castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
      (prepared.aWalk index).closed.walk = (BaseStandardCycles.build computed.base).aWalk index :=
  aWalk_eq_prepared lifted sheet index

/-- Exact standard B-cycle walk identity between `computed.base`'s fast cycles and
`PairedPeriodBank` / `PeriodPrograms.Prepared` on ANY `LiftedPuncturedGrid computed.base`. -/
public theorem bWalk_matches_prepared (computed : ComputedCurvePeriods curve delta)
    (lifted : LiftedPuncturedGrid computed.base) (sheet : Fin 2) (index : Fin (g + 1)) :
    let bank := BasedBranchBank.build lifted
    let ordered := bank.ordered sheet
    let paired := OrderedBranchPairs.Ordered.paired ordered
    let prepared := prepare paired
    castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
      (prepared.bWalk index).closed.walk = (BaseStandardCycles.build computed.base).bWalk index :=
  bWalk_eq_prepared lifted sheet index

/-- Every true normalized period matrix `omegaTrue` solving `aTrue * omegaTrue = bTrue` inside
the certified `(errSqA, errSqB)` ball lies strictly within `computed.ball.radOmega` of
`computed.ball.centerOmega` at every entry. -/
public theorem omega_close (computed : ComputedCurvePeriods curve delta)
    {aTrue bTrue omegaTrue : GaussianMatrix (g + 1)}
    (hCloseA : ∀ r c, normSq (aTrue r c - computed.tour.centerA r c) ≤ computed.tour.errSqA)
    (hCloseB : ∀ r c, normSq (bTrue r c - computed.tour.centerB r c) ≤ computed.tour.errSqB)
    (hEq : mul aTrue omegaTrue = bTrue) :
    ∀ r c, normSq (omegaTrue r c - computed.ball.centerOmega r c) < computed.ball.radOmega ^ 2 :=
  omega_entry_close computed.ball hCloseA hCloseB hEq

/-- Every true normalized period matrix `omegaTrue` in the certified ball has strictly positive
imaginary quadratic form on the all-ones vector. -/
public theorem omega_ones_positive (computed : ComputedCurvePeriods curve delta)
    {aTrue bTrue omegaTrue : GaussianMatrix (g + 1)}
    (hCloseA : ∀ r c, normSq (aTrue r c - computed.tour.centerA r c) ≤ computed.tour.errSqA)
    (hCloseB : ∀ r c, normSq (bTrue r c - computed.tour.centerB r c) ≤ computed.tour.errSqB)
    (hEq : mul aTrue omegaTrue = bTrue) :
    computed.positivityOnes.epsilon < imaginaryQuadraticForm (onesVector (g + 1)) omegaTrue :=
  omega_imaginaryQuadraticForm_positive computed.ball computed.positivityOnes hCloseA hCloseB hEq

/-- Every true normalized period matrix `omegaTrue` in the certified ball has strictly positive
imaginary quadratic form on every standard basis vector `e_i`. -/
public theorem omega_basis_positive (computed : ComputedCurvePeriods curve delta)
    (i : Fin (g + 1))
    {aTrue bTrue omegaTrue : GaussianMatrix (g + 1)}
    (hCloseA : ∀ r c, normSq (aTrue r c - computed.tour.centerA r c) ≤ computed.tour.errSqA)
    (hCloseB : ∀ r c, normSq (bTrue r c - computed.tour.centerB r c) ≤ computed.tour.errSqB)
    (hEq : mul aTrue omegaTrue = bTrue) :
    (computed.positivityBasis i).epsilon < imaginaryQuadraticForm (basisVector i) omegaTrue :=
  omega_imaginaryQuadraticForm_positive computed.ball (computed.positivityBasis i) hCloseA hCloseB hEq

end ComputedCurvePeriods

/-- End-to-end pure certified builder: admits `centers` with radius `r`, accelerates tracks, builds
`FramedPuncturedGrid` in one pass, certifies all single-branch tours, inverts `(centerA, centerB)`,
and verifies symmetry and Riemann positivity. -/
public def certifyFromCenters {g : Nat} (curve : HyperellipticCurve (g + 1))
    (centers : Fin curve.polynomial.natDegree → Rational × Rational) (r : Rational)
    (delta : Rational) (order bits maxDepth : Nat) :
    Option (ComputedCurvePeriods curve delta) :=
  match admitAllStates (f := curve.polynomial) centers r curve.polynomial.natDegree (Nat.le_refl _) with
  | none => none
  | some statesAll =>
      let f : Fin curve.polynomial.natDegree →
          Basic.WindingOneState curve.polynomial (largeSquareBox curve.polynomial) :=
        fun i => statesAll i i.isLt
      match checkAllFin2 (fun i j : Fin curve.polynomial.natDegree =>
          i ≠ j → (f i).box.Separated (f j).box) with
      | none => none
      | some hSepAll =>
          have hHigher : 1 < curve.polynomial.natDegree :=
            BranchCutLifts.degreeGtOne_of_cycleIndex curve ⟨0, Nat.zero_lt_succ g⟩
          let tracks : Fin curve.polynomial.natDegree →
              WindingOneTrack curve.polynomial (largeSquareBox curve.polynomial) :=
            fun i => accelerateByAdmission (BranchIsolation.trackOfState curve hHigher (f i))
          let branches := BranchIsolation.Data.ofTracks curve hHigher tracks hSepAll.down
          match checkAllFin (fun i : BranchIsolation.Data.Index branches =>
              (Cuts.Ambient curve).xLower < (branches.track hHigher i).initial.box.xLower ∧
              (branches.track hHigher i).initial.box.xUpper < (Cuts.Ambient curve).xUpper ∧
              (Cuts.Ambient curve).yLower < (branches.track hHigher i).initial.box.yLower ∧
              (branches.track hHigher i).initial.box.yUpper < (Cuts.Ambient curve).yUpper)
              branches.siteCount (Nat.le_refl _) with
          | none => none
          | some hIntAll =>
              let hInterior : ∀ i : BranchIsolation.Data.Index branches,
                  (branches.track hHigher i).initial.box.StrictInterior (Cuts.Ambient curve) :=
                fun i =>
                  let h := hIntAll.down i i.isLt
                  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
              let base := framedPuncturedGridFast curve branches hHigher hInterior
              match certifyTourBank base delta order bits maxDepth with
              | none => none
              | some tour =>
                  match certifyOmegaFromAB tour.centerA tour.centerB tour.errSqA tour.errSqB with
                  | none => none
                  | some ball =>
                      if hSym : ball.maxSymmetryResidualSq < 4 * ball.radOmega ^ 2 then
                        match ball.checkPositivity (onesVector (g + 1)) with
                        | none => none
                        | some posOnes =>
                            match collectFin (fun i : Fin (g + 1) =>
                                ball.checkPositivity (basisVector i)) (g + 1) (Nat.le_refl _) with
                            | none => none
                            | some posBasisAll =>
                                some
                                  { branches := branches
                                    higher := hHigher
                                    base := base
                                    tour := tour
                                    ball := ball
                                    symmetry_ok := hSym
                                    positivityOnes := posOnes
                                    positivityBasis := fun i => posBasisAll i i.isLt }
                      else none

/-! ## Concrete certified examples: quartic, quintic, sextic, septic -/

/-- Default residual target `2⁻⁶⁴` for certified ~`10⁻⁶` period-matrix enclosures. -/
@[expose] public def defaultDelta : Rational :=
  normalize ⟨1, 2 ^ 64, Nat.pow_pos (by decide)⟩

/-- Helper to index a small list of centers safely, returning `(0, 0)` out of bounds. -/
private def centerAt (xs : List (Rational × Rational)) (i : Nat) : Rational × Rational :=
  match xs[i]? with
  | some p => p
  | none => (0, 0)

/-- Proposed root centers for `quarticCurve` (`x⁴ - 1`). -/
public def quarticCenters : Fin quarticCurve.polynomial.natDegree → Rational × Rational :=
  fun i => centerAt [(1, 0), (0, 1), (-1, 0), (0, -1)] i.val

/-- Proposed root centers for `quinticCurve` (`x⁵ - 1`). -/
public def quinticCenters : Fin quinticCurve.polynomial.natDegree → Rational × Rational :=
  fun i => centerAt
    [(1, 0), (5 / 16, 15 / 16), (-13 / 16, 9 / 16), (-13 / 16, -9 / 16), (5 / 16, -15 / 16)] i.val

/-- Proposed root centers for `sexticCurve` (`x⁶ - 1`). -/
public def sexticCenters : Fin sexticCurve.polynomial.natDegree → Rational × Rational :=
  fun i => centerAt
    [(1, 0), (1 / 2, 7 / 8), (-1 / 2, 7 / 8), (-1, 0), (-1 / 2, -7 / 8), (1 / 2, -7 / 8)] i.val

/-- Proposed root centers for `septicCurve` (`x⁷ - 1`). -/
public def septicCenters : Fin septicCurve.polynomial.natDegree → Rational × Rational :=
  fun i => centerAt
    [(1, 0), (5 / 8, 25 / 32), (-7 / 32, 31 / 32), (-29 / 32, 7 / 16),
     (-29 / 32, -7 / 16), (-7 / 32, -31 / 32), (5 / 8, -25 / 32)] i.val

/-- Compute certified periods for `quarticCurve` (`y² = x⁴ - 1`, genus 1). -/
public def quarticComputed (delta : Rational := defaultDelta)
    (order : Nat := 24) (bits : Nat := 96) (maxDepth : Nat := 16) :
    Option (ComputedCurvePeriods quarticCurve delta) :=
  certifyFromCenters quarticCurve quarticCenters (1 / 4) delta order bits maxDepth

/-- Compute certified periods for `quinticCurve` (`y² = x⁵ - 1`, genus 2). -/
public def quinticComputed (delta : Rational := defaultDelta)
    (order : Nat := 24) (bits : Nat := 96) (maxDepth : Nat := 16) :
    Option (ComputedCurvePeriods quinticCurve delta) :=
  certifyFromCenters quinticCurve quinticCenters (1 / 8) delta order bits maxDepth

/-- Compute certified periods for `sexticCurve` (`y² = x⁶ - 1`, genus 2). -/
public def sexticComputed (delta : Rational := defaultDelta)
    (order : Nat := 24) (bits : Nat := 96) (maxDepth : Nat := 16) :
    Option (ComputedCurvePeriods sexticCurve delta) :=
  certifyFromCenters sexticCurve sexticCenters (1 / 8) delta order bits maxDepth

/-- Compute certified periods for `septicCurve` (`y² = x⁷ - 1`, genus 3). -/
public def septicComputed (delta : Rational := defaultDelta)
    (order : Nat := 24) (bits : Nat := 96) (maxDepth : Nat := 16) :
    Option (ComputedCurvePeriods septicCurve delta) :=
  certifyFromCenters septicCurve septicCenters (1 / 8) delta order bits maxDepth

/-! ## Mathematical cross-checks against exact cyclotomic period matrices -/

/-- Check `|x - target| < tol` cleanly via squared inequality `(x - target)^2 < tol^2`. -/
private def ratNear (x target tol : Rational) : Bool :=
  decide ((x - target) * (x - target) < tol * tol)

/-- Fast constant `1 / 10000` without unary `Nat.cast`. -/
private def tol1e4 : Rational :=
  normalize ⟨1, 10000, by decide⟩

/-- Fast constant `1 / 100000` without unary `Nat.cast`. -/
private def tol1e5 : Rational :=
  normalize ⟨1, 100000, by decide⟩

/-- Certified execution and exact cross-check for `quarticCurve` (`Ω = i`). -/
public def quarticCheckPassed (_ : Unit := ()) : Bool :=
  match quarticComputed with
  | none => false
  | some c =>
      let w00 := c.ball.centerOmega ⟨0, by decide⟩ ⟨0, by decide⟩
      let r := c.ball.radOmega
      decide (normSq (w00 - ⟨0, 1⟩) < r * r) &&
      decide (r < tol1e5)

/-- Certified execution and exact cyclotomic cross-check for `quinticCurve` (`y² = x⁵ - 1`). -/
public def quinticCheckPassed (_ : Unit := ()) : Bool :=
  match quinticComputed with
  | none => false
  | some c =>
      let i0 : Fin 2 := ⟨0, by decide⟩
      let i1 : Fin 2 := ⟨1, by decide⟩
      let w00 := c.ball.centerOmega i0 i0
      let w01 := c.ball.centerOmega i0 i1
      let w10 := c.ball.centerOmega i1 i0
      let w11 := c.ball.centerOmega i1 i1
      let r := c.ball.radOmega
      ratNear w00.re (3 / 2) r &&
      ratNear w01.re 1 r &&
      ratNear w10.re 1 r &&
      ratNear w11.re (3 / 2) r &&
      -- Exact ζ₅ identities: Im(Ω₀₀) = Im(Ω₀₁) + Im(Ω₁₁) and
      -- exact quartic polynomial 80 * (Im Ω₁₁)^4 - 40 * (Im Ω₁₁)^2 + 1 = 0 (since 2 Im Ω₁₁ = cot(π/5))
      ratNear (w00.im - w01.im - w11.im) 0 (3 * r) &&
      ratNear (80 * w11.im ^ 4 - 40 * w11.im ^ 2 + 1) 0 tol1e4 &&
      decide (r < tol1e5)

/-- Certified execution and exact cyclotomic cross-check for `sexticCurve` (`y² = x⁶ - 1`). -/
public def sexticCheckPassed (_ : Unit := ()) : Bool :=
  match sexticComputed with
  | none => false
  | some c =>
      let i0 : Fin 2 := ⟨0, by decide⟩
      let i1 : Fin 2 := ⟨1, by decide⟩
      let w00 := c.ball.centerOmega i0 i0
      let w01 := c.ball.centerOmega i0 i1
      let w10 := c.ball.centerOmega i1 i0
      let w11 := c.ball.centerOmega i1 i1
      let r := c.ball.radOmega
      ratNear w00.re 2 r &&
      ratNear w01.re (3 / 2) r &&
      ratNear w10.re (3 / 2) r &&
      ratNear w11.re 2 r &&
      -- Exact √3 identities: Im(Ω₀₀)² = 3, Im(Ω₀₁)² = 3/4, Im(Ω₁₁)² = 3/4
      ratNear (w00.im * w00.im) 3 tol1e4 &&
      ratNear (w01.im * w01.im) (3 / 4) tol1e4 &&
      ratNear (w11.im * w11.im) (3 / 4) tol1e4 &&
      decide (r < tol1e5)

/-- Certified execution and exact cyclotomic cross-check for `septicCurve` (`y² = x⁷ - 1`). -/
public def septicCheckPassed (_ : Unit := ()) : Bool :=
  match septicComputed with
  | none => false
  | some c =>
      let i0 : Fin 3 := ⟨0, by decide⟩
      let i1 : Fin 3 := ⟨1, by decide⟩
      let i2 : Fin 3 := ⟨2, by decide⟩
      let w00 := c.ball.centerOmega i0 i0
      let w01 := c.ball.centerOmega i0 i1
      let w02 := c.ball.centerOmega i0 i2
      let w10 := c.ball.centerOmega i1 i0
      let w11 := c.ball.centerOmega i1 i1
      let w12 := c.ball.centerOmega i1 i2
      let w20 := c.ball.centerOmega i2 i0
      let w21 := c.ball.centerOmega i2 i1
      let w22 := c.ball.centerOmega i2 i2
      let r := c.ball.radOmega
      ratNear w00.re (1 / 2) r &&
      ratNear w01.re 1 r &&
      ratNear w02.re 1 r &&
      ratNear w10.re 1 r &&
      ratNear w11.re (1 / 2) r &&
      ratNear w12.re 1 r &&
      ratNear w20.re 1 r &&
      ratNear w21.re 1 r &&
      ratNear w22.re (1 / 2) r &&
      -- Exact ζ₇ linear imaginary-part relations:
      ratNear (w00.im - w01.im - w22.im) 0 (3 * r) &&
      ratNear (w11.im - w22.im - w02.im) 0 (3 * r) &&
      ratNear (w01.im - w02.im - w12.im) 0 (3 * r) &&
      decide (r < tol1e5)

/-- Combined executable check running and cross-checking all four curves (`quartic`–`septic`). -/
public def allFourExamplesCertified (_ : Unit := ()) : Bool :=
  quarticCheckPassed () && quinticCheckPassed () && sexticCheckPassed () && septicCheckPassed ()

end Purelib.Examples.Curves.Hyperelliptic.Periods.Computational
