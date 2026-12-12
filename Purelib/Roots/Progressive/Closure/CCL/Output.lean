module

import Purelib.Data.CCL.Transducer.Machine.Advance
public import Purelib.Data.CCL.Transducer.Machine.Semantics.Basic
import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table
import Purelib.Roots.Progressive.Chamber.Basic
public import Purelib.Roots.Progressive.Closure.Basic
import Purelib.Tactic.Ring
public import Purelib.Approximation.Gaussian.Name.CCL.Output
import Purelib.Roots.Progressive.Continuation.CCL.Output
import Purelib.Data.CCL.Transducer.Machine.Basic
import Purelib.Roots.Progressive.Continuation.Approximation
import Purelib.Roots.Progressive.Continuation.Basic

/-! CCL output realizations for progressive chamber algebraic closure. -/

public section

open Purelib.Data.CCL.Transducer (Machine)
open Purelib
open Purelib.Polynomial
open Purelib.Roots

namespace Purelib.Roots.Progressive.Closure.Basic
namespace EffectiveAlgebraicClosure

open Purelib.Data.Gaussian

/-- Every finite prefix of a retained root name has exact raw-parser semantics for the same continuation process. -/
theorem roots_exact
    {reference : Dense.Gaussian.Coefficient.Progressive.Table.CoefficientTable} {chamber :
      Progressive.Chamber.Basic.SimpleRootChamber reference}
    (closure : Progressive.Closure.Basic.EffectiveAlgebraicClosure chamber)
    (index : Fin reference.degree) (count : Nat) :
    Data.CCL.Transducer.Machine.Semantics.Basic.ExactCursor
      (closure.continuation.toProcess index) closure.continuation.initial
      (Machine.Advance.advance
        (closure.roots index).machine count) := by
  rw [closure.roots_eq]
  exact closure.continuation.rootNameAt_exact index count

/-- Every retained root name emits exactly the requested number of bits extending its initial word. -/
theorem roots_productive
    {reference : Dense.Gaussian.Coefficient.Progressive.Table.CoefficientTable} {chamber :
      Progressive.Chamber.Basic.SimpleRootChamber reference}
    (closure : Progressive.Closure.Basic.EffectiveAlgebraicClosure chamber)
    (index : Fin reference.degree) (count : Nat) :
    (closure.roots index).machine.emitted.IsPrefix
        (Machine.Advance.advance
          (closure.roots index).machine count).emitted ∧
      (Machine.Advance.advance
          (closure.roots index).machine count).emitted.length = count := by
  rw [closure.roots_eq]
  exact closure.continuation.rootNameAt_productive index count

/-- Larger finite bit requests on a retained root name extend the emitted word of smaller requests. -/
theorem roots_prefix_mono
    {reference : Dense.Gaussian.Coefficient.Progressive.Table.CoefficientTable} {chamber :
      Progressive.Chamber.Basic.SimpleRootChamber reference}
    (closure : Progressive.Closure.Basic.EffectiveAlgebraicClosure chamber)
    (index : Fin reference.degree) {first second : Nat} (ordered : first ≤ second) :
    (Machine.Advance.advance (closure.roots index).machine first).emitted.IsPrefix
      (Machine.Advance.advance (closure.roots index).machine second).emitted :=
  Machine.Advance.advance_prefix_mono (closure.roots index).machine ordered

end EffectiveAlgebraicClosure
end Purelib.Roots.Progressive.Closure.Basic

end
