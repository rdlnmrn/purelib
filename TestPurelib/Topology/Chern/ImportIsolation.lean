module

import Purelib.Polynomial.Laurent.Matrix.Toeplitz
import Purelib.Topology.Chern

/-! Import isolation for the rational Chern and Laurent Toeplitz entry points. -/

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
  let _ := @Purelib.Topology.Chern.BulkBoundary.CayleySuspension.multiband_chern_eq_edgeSpectralFlow
  let _ := @Purelib.Polynomial.Laurent.Matrix.MatrixWienerHopf.index_eq_neg_winding_det
  trivial
