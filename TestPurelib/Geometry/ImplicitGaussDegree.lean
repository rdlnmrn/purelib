module

import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.GaussDegree
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Degree

/-! Import isolation for the original rational section mesh and its Gauss degree. -/

meta section

run_cmd do
  let forbidden := (← Lean.getEnv).allImportedModuleNames.filter fun name =>
    let path := name.toString
    path.startsWith "Purelib." &&
      (path.splitOn ".").any (fun component =>
        ["Approximation", "Integration", "CCL", "Calculus", "QuarterPeriod"].contains component)
  unless forbidden.isEmpty do
    throwError "The exact Gauss degree imported analytic modules: {forbidden}"

end

/-- Contract check: the nominal Gauss-degree outcome and antipodal Euler theorem stay publicly reachable. -/
example := @Purelib.Geometry.Surfaces.Implicit.SectionInput.inspectGaussDegree

/-- Contract check: the oriented Euler identity needs no orientation sign hypothesis on the chart. -/
example := @Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.HeightReceipt.twice_orientedDegree_eq_euler_of_path
