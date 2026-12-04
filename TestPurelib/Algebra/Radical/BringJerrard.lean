module

import Purelib.Algebra.Radical.AbelRuffini
import Purelib.Algebra.Radical.BallValue
import Purelib.Algebra.Radical.BringJerrard
import Purelib.Algebra.Radical.CurveMonodromy
import Purelib.Algebra.Radical.Elimination
import Purelib.Algebra.Radical.Syntax
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Derived
import Purelib.Data.Fin.Bijection.Generated
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Sparse

/-!
# Regressions for One-Parameter Curve Monodromy and Bring–Jerrard Unsolvability
-/

namespace TestPurelib.Algebra.Radical.BringJerrard

open Purelib.Algebra.Radical
open Purelib.Algebra.Radical.AbelRuffini (branchOutput)
open Purelib.Algebra.Radical.BallValue (ApproxEq IsZero NormSqGe ofGaussian mul ringEval)
open Purelib.Algebra.Radical.BringJerrard
open Purelib.Algebra.Radical.CurveMonodromy
open Purelib.Algebra.Radical.Elimination (BasePoly AlgElem IntegralTower AllDegGeTwo ValidIntegral)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)

/-- `denseOfBasePoly1` agrees with `Sparse.eval` on the concrete polynomial `t^2 + 1` at `1 + 2i`. -/
private theorem test_denseOfBasePoly1_eval :
    let P : BasePoly 1 := Sparse.atom (0 : Fin 1) * Sparse.atom (0 : Fin 1) + Sparse.constant 1
    (denseOfBasePoly1 P).eval ⟨1, 2⟩ = P.eval (fun _ => ⟨1, 2⟩) :=
  eval_denseOfBasePoly1 _ ⟨1, 2⟩

/-- `curveFormulaExceptionalPoly Phi bringJerrardCoeffs` is nonzero for every 1-parameter formula. -/
private theorem test_curveFormulaExceptionalPoly_ne_zero {h : Nat} (Phi : RadicalFormula 1 h) :
    curveFormulaExceptionalPoly Phi bringJerrardCoeffs ≠ 0 :=
  curveFormulaExceptionalPoly_ne_zero Phi bringJerrardCoeffs

/-- Analytic continuation transports any integral-tower branch of a 1-parameter curve family to any
other Gaussian-rational nonroot `tEnd`. -/
private theorem test_transport_curve_branch_to_nonroot {d h r : Nat}
    (T : IntegralTower 1 h r) (hDeg : AllDegGeTwo T) (P : CurveFamily d)
    (outNum : AlgElem 1 r) (outDen : BasePoly 1)
    {tStart tEnd : Canonical}
    (hStart : (curveLoopExceptionalPoly T P outNum outDen).eval (fun _ => tStart) ≠ 0)
    (hEnd : (curveLoopExceptionalPoly T P outNum outDen).eval (fun _ => tEnd) ≠ 0)
    (vStart : Fin h → BallValue) (hVStart : ValidIntegral ringEval T (fun _ => tStart) vStart)
    (hRootStart : IsZero (evalCurveMonic ringEval P tStart
      (branchOutput T outNum outDen (fun _ => tStart) vStart))) :
    ∃ vEnd : Fin h → BallValue,
      ValidIntegral ringEval T (fun _ => tEnd) vEnd ∧
      IsZero (evalCurveMonic ringEval P tEnd
        (branchOutput T outNum outDen (fun _ => tEnd) vEnd)) :=
  transport_curve_branch_to_nonroot T hDeg P outNum outDen hStart hEnd vStart hVStart hRootStart

/-- Specialization of an integral-tower branch at a fixed point yields a valid constant
`RadicalFormula 0 h` evaluating to the scaled branch output. -/
private theorem test_specializeIntegralTowerFormula {n h r : Nat}
    (T : IntegralTower n h r) (hDeg : AllDegGeTwo T)
    (outNum : AlgElem n r) (outDen : BasePoly n)
    (a : Fin n → Canonical) (scale : Canonical)
    (v : Fin h → BallValue) (hVal : ValidIntegral ringEval T a v) :
    let F := specializeIntegralTowerFormula T hDeg outNum outDen a scale
    F.tower.ValidIn ringEval.toEvalStructure Fin.elim0 v ∧
    F.output.EvalIn ringEval.toEvalStructure (combineEnv Fin.elim0 v)
      (mul (ofGaussian scale) (branchOutput T outNum outDen a v)) :=
  ⟨validIn_specializeIntegralTower T hDeg a v hVal,
    evalIn_specializeIntegralTowerFormula T hDeg outNum outDen a scale v⟩

/-- Positive curve-monodromy root-fixing theorem (no transitivity, nonsolvability, separation, or
base-fiber factorization hypotheses required). -/
private theorem test_curve_radical_formula_monodromy_fixes_root {d h m : Nat} (hm : 0 < m)
    (Phi : RadicalFormula 1 h) (P : CurveFamily d)
    (t0 : Canonical) (roots0 : Fin d → Canonical)
    (hEp : (curveFormulaExceptionalPoly Phi P).eval (fun _ => t0) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian t0) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun _ => ofGaussian t0) u0) val0)
    (hRoot0 : IsZero (evalCurveMonic ringEval P t0 val0))
    (perms : Fin m → Bijection d d)
    (hLoops : ∀ (Eloop : BasePoly 1), Eloop.eval (fun _ => t0) ≠ 0 →
      ∃ (aBound excMin sepMin : Rational), 1 ≤ aBound ∧ 0 < excMin ∧ 0 < sepMin ∧
        ∀ (coeffStep : Rational), 0 < coeffStep →
          ∀ g : Fin m, Nonempty (CertifiedCurveLoop P t0 roots0 Eloop aBound excMin sepMin coeffStep (perms g))) :
    ∃ k0 : Fin d, ApproxEq val0 (ofGaussian (roots0 k0)) ∧
      ∀ ⦃perm⦄, (derivedAt (Action.generated perms) h).contains perm → perm.forward k0 = k0 :=
  curve_radical_formula_monodromy_fixes_root hm Phi P t0 roots0 hEp u0 val0 hVal0 hOut0 hRoot0
    perms hLoops

/-- Plane-curve monodromy obstruction without transitivity, base-fiber separation, or base-fiber
factorization hypotheses. -/
private theorem test_plane_curve_radical_obstruction_of_no_fixed_point {d h m : Nat}
    (Phi : RadicalFormula 1 h) (F : CurveFamily d)
    (x0 : Canonical) (y0 : Fin d → Canonical)
    (hEp : (curveFormulaExceptionalPoly Phi F).eval (fun _ => x0) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian x0) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun _ => ofGaussian x0) u0) val0)
    (hRoot0 : IsZero (evalCurveMonic ringEval F x0 val0))
    (perms : Fin m → Bijection d d)
    (hLoops : ∀ (Eloop : BasePoly 1), Eloop.eval (fun _ => x0) ≠ 0 →
      ∃ (aBound excMin sepMin : Rational), 1 ≤ aBound ∧ 0 < excMin ∧ 0 < sepMin ∧
        ∀ (coeffStep : Rational), 0 < coeffStep →
          ∀ g : Fin m, Nonempty (CertifiedCurveLoop F x0 y0 Eloop aBound excMin sepMin coeffStep (perms g)))
    (hNoFixed : ∀ k : Fin d, ∃ perm, (derivedAt (Action.generated perms) h).contains perm ∧
      perm.forward k ≠ k) :
    False :=
  plane_curve_radical_obstruction_of_no_fixed_point Phi F x0 y0 hEp u0 val0 hVal0 hOut0 hRoot0
    perms hLoops hNoFixed

/-- Reusable 1-parameter curve and plane-curve monodromy obstruction theorems (with `hSep0` and
`hFiber0` dropped). -/
private theorem test_plane_curve_radical_obstruction {d h m : Nat}
    (Phi : RadicalFormula 1 h) (F : CurveFamily d)
    (x0 : Canonical) (y0 : Fin d → Canonical)
    (hEp : (curveFormulaExceptionalPoly Phi F).eval (fun _ => x0) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian x0) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun _ => ofGaussian x0) u0) val0)
    (hRoot0 : IsZero (evalCurveMonic ringEval F x0 val0))
    (perms : Fin m → Bijection d d)
    (hLoops : ∀ (Eloop : BasePoly 1), Eloop.eval (fun _ => x0) ≠ 0 →
      ∃ (aBound excMin sepMin : Rational), 1 ≤ aBound ∧ 0 < excMin ∧ 0 < sepMin ∧
        ∀ (coeffStep : Rational), 0 < coeffStep →
          ∀ g : Fin m, Nonempty (CertifiedCurveLoop F x0 y0 Eloop aBound excMin sepMin coeffStep (perms g)))
    (hTrans : ∀ i j : Fin d, ∃ perm, (Action.generated perms).contains perm ∧ perm.forward i = j)
    (hNonsolv : ¬ Action.Trivial (derivedAt (Action.generated perms) h)) :
    False :=
  plane_curve_radical_obstruction Phi F x0 y0 hEp u0 val0 hVal0 hOut0 hRoot0
    perms hLoops hTrans hNonsolv

/-- Quantitative apartness lower bound for the Bring–Jerrard quintic at every regular parameter. -/
private def test_bring_jerrard_apartness {h : Nat} (Phi : RadicalFormula 1 h)
    (tStart : Canonical)
    (hEp : (curveFormulaExceptionalPoly Phi bringJerrardCoeffs).eval (fun _ => tStart) ≠ 0) :
    { eta : Rational // 0 < eta ∧
        ∀ (uStart : Fin h → BallValue) (valStart : BallValue),
          Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian tStart) uStart →
          Phi.output.EvalIn ringEval.toEvalStructure
            (combineEnv (fun _ => ofGaussian tStart) uStart) valStart →
          NormSqGe (evalBringJerrard ringEval tStart valStart) eta } :=
  bring_jerrard_apartness Phi tStart hEp

/-- No 1-parameter radical formula solves `z^5 + z + t = 0` pointwise outside its exceptional
locus, on any Zariski-open subset, or on the concrete unit disk `B(0, 1)`. -/
private theorem test_bring_jerrard_unsolvable {h : Nat} (Phi : RadicalFormula 1 h) :
    (∀ (tStart : Canonical),
      (curveFormulaExceptionalPoly Phi bringJerrardCoeffs).eval (fun _ => tStart) ≠ 0 →
      ∀ (u : Fin h → BallValue) (val : BallValue),
        Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian tStart) u →
        Phi.output.EvalIn ringEval.toEvalStructure (combineEnv (fun _ => ofGaussian tStart) u) val →
        ¬ IsZero (evalBringJerrard ringEval tStart val)) ∧
    (¬ ∃ E : BasePoly 1, E ≠ 0 ∧
      ∀ t : Canonical, E.eval (fun _ => t) ≠ 0 →
        ∃ (u : Fin h → BallValue) (val : BallValue),
          Phi.tower.ValidIn ringEval.toEvalStructure (fun _ => ofGaussian t) u ∧
          Phi.output.EvalIn ringEval.toEvalStructure (combineEnv (fun _ => ofGaussian t) u) val ∧
          IsZero (evalBringJerrard ringEval t val)) ∧
    ¬ RepresentsLocalBringJerrardBranch Phi 0 1 :=
  ⟨fun tStart hEp u val hVal hOut =>
      bring_jerrard_pointwise_unsolvable Phi tStart hEp u val hVal hOut,
    bring_jerrard_no_zariski_root_branch Phi,
    bring_jerrard_unsolvable_by_radicals Phi 0 (by decide +kernel)⟩

end TestPurelib.Algebra.Radical.BringJerrard
