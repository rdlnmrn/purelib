module

import TestPurelib.Polynomial.Laurent.WienerHopf
import TestPurelib.Polynomial.Laurent.RationalAndProgressive
import TestPurelib.LinearAlgebra.SpectralFlow.Approximation
import Purelib.System.IO

/-!
# Executable regression runner for Laurent–Toeplitz extensions and CCL spectral flow
-/

/-- Entry point executing the Laurent–Toeplitz extension and CCL spectral-flow regression suites. -/
public def main : IO Unit := do
  TestPurelib.Polynomial.Laurent.WienerHopf.run
  TestPurelib.Polynomial.Laurent.RationalAndProgressive.run
  TestPurelib.LinearAlgebra.SpectralFlow.Approximation.run
  Purelib.System.IO.println "ALL LAURENT-TOEPLITZ EXTENSION AND CCL SPECTRAL FLOW REGRESSIONS PASSED."
