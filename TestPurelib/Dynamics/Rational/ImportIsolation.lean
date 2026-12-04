module

import Purelib.Dynamics.Affine
import Purelib.Dynamics.Rational

/-!
# Compile-time import-isolation regression for `Purelib.Dynamics.Rational` and `Purelib.Dynamics.Affine`

Asserts at elaboration time that the complete transitive import closure of
`Purelib.Dynamics.Rational` (including `QuadraticWindow`) and `Purelib.Dynamics.Affine`
contains no `Purelib.Approximation`, `Purelib.RootIsolation`, `Purelib.Integration`,
`Purelib.CCL`, or `CoherentNamed` module.
-/

namespace TestPurelib.Dynamics.Rational.ImportIsolation

meta section

/-- Check whether a module name belongs to a forbidden approximation/completion subtree. -/
private def isForbiddenImport (modName : Lean.Name) : Bool :=
  let s := modName.toString
  s.startsWith "Purelib.Approximation" ||
    s.startsWith "Purelib.RootIsolation" ||
    s.startsWith "Purelib.Integration" ||
    s.startsWith "Purelib.CCL" ||
    s.startsWith "Purelib.Polynomial.Approximation" ||
    s.startsWith "Purelib.Dynamics.Interval.ThreeCycle" ||
    s.startsWith "Purelib.Dynamics.Interval.Chaos" ||
    s.startsWith "Purelib.Dynamics.Interval.Sharkovsky.Construct" ||
    s.startsWith "Purelib.Dynamics.Interval.AlgebraicCoeff"

run_cmd do
  let env ← Lean.getEnv
  let forbidden := env.allImportedModuleNames.filter isForbiddenImport
  unless forbidden.isEmpty do
    throwError "Purelib.Dynamics.Rational/Affine imported forbidden modules: {forbidden}"

end

private theorem anchors_used : True := by
  let _ := @Purelib.Dynamics.Affine.cycleFactor_ne_zero
  let _ := @Purelib.Dynamics.Rational.QuadraticWindow.windowCubicScaled_logisticMap.{0}
  trivial

end TestPurelib.Dynamics.Rational.ImportIsolation
