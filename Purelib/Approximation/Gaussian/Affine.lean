module

public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic

/-! # Affine rows on coherent Gaussian names -/

namespace Purelib.Approximation.Gaussian.Affine

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Name.Coherent

/-- Evaluate a constant plus a scalar multiple on the supplied coherent name. -/
@[expose] public def row (constant slope : Canonical) (input : CoherentNamed) : CoherentNamed :=
  (CoherentNamed.Coherence.exact constant).add ((CoherentNamed.Coherence.exact slope).mul input)

end Purelib.Approximation.Gaussian.Affine
