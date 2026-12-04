module

import Purelib.Algebra.Galois.Constructible
import Purelib.Algebra.Galois.Correspondence
import Purelib.Algebra.Galois.Criterion
import Purelib.Algebra.Galois.Dedekind
import Purelib.Algebra.Galois.OrderedExtension
import Purelib.Algebra.Galois.RealRadical
import Purelib.Algebra.Galois.UnsolvableQuintic

/-!
# Compile-time import-isolation regression for purely algebraic Galois theory

Asserts at elaboration time that the complete transitive import closure of the core
Galois library (`Criterion`, `UnsolvableQuintic`, `OrderedExtension`, `Correspondence`,
`Constructible`, `RealRadical`, `Dedekind`) contains no `Purelib.Approximation`,
`Purelib.Integration`, `Purelib.CCL`, `BallValue`, or `ComplexConjugation` module.
-/

namespace TestPurelib.Algebra.Galois.ImportIsolation

meta section

private def isForbiddenImport (modName : Lean.Name) : Bool :=
  let s := modName.toString
  s.startsWith "Purelib.Approximation" ||
    s.startsWith "Purelib.Integration" ||
    s.startsWith "Purelib.CCL" ||
    s.startsWith "Purelib.Algebra.Radical.BallValue" ||
    s.startsWith "Purelib.Algebra.Galois.ComplexConjugation" ||
    s.startsWith "Purelib.Algebra.Galois.BallValue"

run_cmd do
  let env ← Lean.getEnv
  let forbidden := env.allImportedModuleNames.filter isForbiddenImport
  unless forbidden.isEmpty do
    throwError "Purelib.Algebra.Galois core imported forbidden analytic modules: {forbidden}"

end

private theorem anchors_used : True := by
  let _ := @Purelib.Algebra.Galois.doublingCubePoly_irred
  let _ := @Purelib.Algebra.Galois.enumFiltered_mem
  let _ := @Purelib.Algebra.Galois.irred_radical_solvability_iff.{0}
  let _ := @Purelib.Algebra.Galois.dedekind_frobenius_lift.{0}
  let _ := @Purelib.Algebra.Galois.depressed_quintic_algebraic_transposition
  let _ := @Purelib.Algebra.Galois.casus_irreducibilis_no_real_radical_tower
  let _ := @Purelib.Algebra.Galois.x5Sub4XAdd2_galois_is_S5
  trivial

end TestPurelib.Algebra.Galois.ImportIsolation
