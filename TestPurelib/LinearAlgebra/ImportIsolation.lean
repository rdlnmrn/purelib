module

import Purelib.LinearAlgebra.Matrix.Inverse.ActionPivot
import Purelib.LinearAlgebra.Matrix.Inverse.ExactPivotInverse
import Purelib.LinearAlgebra.Matrix.Inverse.InverseScalarLower
import Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse
import Purelib.LinearAlgebra.Matrix.Inverse.SchurActionLower
import Purelib.Polynomial.Dense.Bivariate.Resultant.Inverse

/-!
# Compile-time import-isolation regression for decoupled linear algebra and resultants

Asserts at elaboration time that exact matrix inversion (`PivotedScaledInverse`,
`ExactPivotInverse`), action/Schur/scalar lower bounds (`ActionPivot`, `SchurActionLower`,
`InverseScalarLower`), and bivariate resultant inversion (`Bivariate.Resultant.Inverse`)
carry zero `Purelib.Approximation`, `Purelib.Integration`, or `Purelib.CCL` transitive imports.
-/

namespace TestPurelib.LinearAlgebra.ImportIsolation

meta section

private def isForbiddenImport (modName : Lean.Name) : Bool :=
  let s := modName.toString
  s.startsWith "Purelib.Approximation" ||
    s.startsWith "Purelib.Integration" ||
    s.startsWith "Purelib.CCL"

run_cmd do
  let env ← Lean.getEnv
  let forbidden := env.allImportedModuleNames.filter isForbiddenImport
  unless forbidden.isEmpty do
    throwError "Decoupled LinearAlgebra/Resultant modules imported forbidden analytic modules: {forbidden}"

end

private theorem anchors_used : True := by
  let _ := @Purelib.LinearAlgebra.Matrix.Inverse.ActionPivot.exists_first_row_pivot
  let _ := @Purelib.LinearAlgebra.Matrix.Inverse.ExactPivotInverse.invert
  let _ := @Purelib.LinearAlgebra.Matrix.Inverse.InverseScalarLower.scalarNormLower_positive
  let _ := @Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse.completeScaledInverse_left_identity
  let _ := @Purelib.LinearAlgebra.Matrix.Inverse.SchurActionLower.schur_action_lower
  let _ := @Purelib.Polynomial.Dense.Bivariate.Resultant.inverseOfNonzero
  trivial

end TestPurelib.LinearAlgebra.ImportIsolation
