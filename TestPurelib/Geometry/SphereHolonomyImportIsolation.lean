module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Holonomy

/-!
# Compile-time import-isolation regression for algebraic sphere parallel-transport holonomy

Asserts at elaboration time that `Purelib.Geometry.Space.Sphere.Stereographic.Sector.Holonomy`
carries zero `Purelib.Approximation`, analytic `Purelib.Integration` (`Quadrature`, `QuarterPeriod`,
`Program`, `Cell`), or `Purelib.CCL` transitive imports.
-/

namespace TestPurelib.Geometry.SphereHolonomyImportIsolation

meta section

private def isForbiddenImport (modName : Lean.Name) : Bool :=
  let s := modName.toString
  s.startsWith "Purelib.Approximation" ||
    s.startsWith "Purelib.Integration.Quadrature" ||
    s.startsWith "Purelib.Integration.QuarterPeriod" ||
    s.startsWith "Purelib.Integration.Program" ||
    s.startsWith "Purelib.Integration.Cell" ||
    s.startsWith "Purelib.CCL"

run_cmd do
  let env ← Lean.getEnv
  let forbidden := env.allImportedModuleNames.filter isForbiddenImport
  unless forbidden.isEmpty do
    throwError "Algebraic sphere holonomy imported forbidden analytic modules: {forbidden}"

end

private theorem anchor_holonomy : True := by
  let _ := @Purelib.Geometry.Space.Sphere.Stereographic.Sector.Holonomy.holonomy_lifted_direction
  trivial

end TestPurelib.Geometry.SphereHolonomyImportIsolation
