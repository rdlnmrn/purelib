module

import Purelib.Curves.Hyperelliptic.PicardLefschetz
import Purelib.Curves.Legendre.PicardLefschetz
import Purelib.Curves.Legendre.Monodromy
import Purelib.Curves.Legendre.PicardFuchs.Connection
import Purelib.Curves.Legendre.PicardFuchs.Clearance.Path
import Purelib.Curves.Legendre.Paths.Frame.Clearance
import Purelib.RootIsolation.Progressive.Braid.Power.Torus
import Purelib.RootIsolation.Exact.Ownership.Reambient
import Purelib.RootIsolation.Track.Refinement
import Purelib.RootIsolation.Progressive.Chamber.Frame
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Path

/-! Import isolation and pure-rational contract checks for monodromy, clearance, and exact root ownership. -/

meta section

run_cmd do
  let forbidden := (← Lean.getEnv).allImportedModuleNames.filter fun name =>
    let path := name.toString
    path.startsWith "Purelib." &&
      (path.splitOn ".").any (fun component => ["Approximation", "Integration", "CCL", "Calculus"].contains component)
  unless forbidden.isEmpty do
    throwError "Exact modules imported approximation or analysis: {forbidden}"

end

/-- Retain the public entry points checked by the import-isolation test. -/
private theorem entry_points : True := by
  let _ := @Purelib.Curves.Hyperelliptic.PicardLefschetz.picardLefschetzTheorem
  let _ := @Purelib.Curves.Legendre.PicardLefschetz.legendrePicardLefschetzTheorem
  let _ := @Purelib.Curves.Legendre.Monodromy.StandardLoops
  let _ := @Purelib.Curves.Legendre.PicardFuchs.Clearance.ParameterClearance
  let _ := @Purelib.Curves.Legendre.PicardFuchs.Clearance.ParameterClearance.ofFrame
  let _ := @Purelib.Curves.Legendre.Paths.Frame.ofClearance
  let _ := @Purelib.RootIsolation.Exact.Ownership.Reambient.AttemptCache.prepare
  let _ := @Purelib.RootIsolation.Exact.Ownership.Reambient.ownerMap
  let _ := @Purelib.Riemann.RootContinuation.CoherentRoot.StateCache.TrackCaches.prepare
  let _ := @Purelib.RootIsolation.Progressive.Chamber.Frame.ChamberFrame
  let _ := @Purelib.RootIsolation.Progressive.Power.Unit.Move.Path.unitSmallMovePath
  trivial

/-- Exact parameter clearance computes positive lower bounds at `lambda = 1/2`. -/
example :
    let clearance := Purelib.Curves.Legendre.PicardFuchs.Clearance.ParameterClearance.ofParameter
      ⟨1 / 2, 0⟩ (by decide +kernel) (by decide +kernel)
    0 < clearance.connectionLowerSq ∧
      clearance.connectionLowerSq ≤
        Purelib.Data.Gaussian.Norm.Basic.normSq
          (Purelib.Curves.Legendre.PicardFuchs.Clearance.connectionDenominator ⟨1 / 2, 0⟩) :=
  let clearance := Purelib.Curves.Legendre.PicardFuchs.Clearance.ParameterClearance.ofParameter
    ⟨1 / 2, 0⟩ (by decide +kernel) (by decide +kernel)
  ⟨clearance.connectionLowerSq_positive, clearance.connectionLowerSq_le_normSq⟩

/-- `ownerMap` resolves the empty index table and preserves complete readbacks. -/
example {p : Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {target : Purelib.Geometry.Rational.Box} {count : Nat}
    {output : Purelib.RootIsolation.Exact.Basic.Output p target count} :
    Purelib.RootIsolation.Exact.Ownership.Reambient.ownerMap (output := output) (size := 0) Fin.elim0 =
      .complete Fin.elim0 (fun index => Fin.elim0 index) := rfl
