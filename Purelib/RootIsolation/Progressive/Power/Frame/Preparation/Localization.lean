module

public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation
public import Purelib.RootIsolation.Residual.Global.Assignment

/-!
# Root localization using a retained power-frame preparation

The original frame already owns its actual squarefree input, elimination and
complete isolation. Their exact readbacks give the existing global residual
preparation without another isolation or elimination construction.
-/

public section

namespace Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Prepared

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation

variable {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
  {degree : Nat.Positive.RootDegree} {degreeTwo : 2 ≤ degree.value}

/-- View the actual frame's saved elimination and isolation as their same original global residual preparation.

The input equality transports only the elimination's dependent degree.
Both numerical caches are the fields already retained by the original frame;
no complete frame, input, elimination or isolation producer is executed.
-/
@[expose] def localization (prepared : Prepared nonzero degree degreeTwo) :
    Residual.Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree degreeTwo) :=
  let elimination := Eq.mp
    (congrArg (fun input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial parameter degree) =>
      Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate
        (Power.Gaussian.rootPolynomial parameter degree) input.eliminationDegree) prepared.input_eq)
    prepared.elimination
  ⟨elimination, prepared.isolation, by
    rcases prepared with ⟨frame, isolation, input, actualElimination,
      ⟨frameEq, isolationEq, inputEq, eliminationEq⟩⟩
    cases inputEq
    exact eliminationEq,
    prepared.isolation_eq⟩

/-- The localization view retains the actual complete isolation stored by its original frame. -/
theorem localization_output (prepared : Prepared nonzero degree degreeTwo) :
    prepared.localization.output = prepared.isolation := rfl

/-- The localization view retains the frame's actual elimination with only its original dependent degree transport. -/
theorem localization_elimination (prepared : Prepared nonzero degree degreeTwo) :
    prepared.localization.elimination = Eq.mp
      (congrArg (fun input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial parameter degree) =>
        Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate
          (Power.Gaussian.rootPolynomial parameter degree) input.eliminationDegree) prepared.input_eq)
      prepared.elimination := rfl

end Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Prepared
