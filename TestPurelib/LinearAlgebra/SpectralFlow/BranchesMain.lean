module

import TestPurelib.LinearAlgebra.SpectralFlow.Branches
import TestPurelib.LinearAlgebra.SpectralFlow.SpectralInequalities
import TestPurelib.LinearAlgebra.SpectralFlow.JacobiOscillation

/-!
# Executable entrypoint for SpectralFlow eigenvalue-branch regressions

Invokes `TestPurelib.LinearAlgebra.SpectralFlow.Branches.run`,
`SpectralInequalities.check`, and `JacobiOscillation.check`.
-/

/-- Executable regression entrypoint for constructive eigenvalue branches, spectral inequalities,
and discrete Sturm–Liouville / Jacobi oscillation. -/
public def main : IO Unit := do
  TestPurelib.LinearAlgebra.SpectralFlow.Branches.run
  TestPurelib.LinearAlgebra.SpectralFlow.SpectralInequalities.check
  TestPurelib.LinearAlgebra.SpectralFlow.JacobiOscillation.check
