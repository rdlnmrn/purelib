module

import TestPurelib.LinearAlgebra.SpectralFlow.Branches

/-!
# Executable entrypoint for SpectralFlow eigenvalue-branch regressions

Invokes `TestPurelib.LinearAlgebra.SpectralFlow.Branches.run`.
-/

/-- Executable regression entrypoint for constructive eigenvalue branches and Rellich splitting. -/
public def main : IO Unit :=
  TestPurelib.LinearAlgebra.SpectralFlow.Branches.run
