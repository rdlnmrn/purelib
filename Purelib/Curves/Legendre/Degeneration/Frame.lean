module

public import Purelib.Curves.Legendre.Degeneration
public import Purelib.Curves.Legendre.Paths.Frame
import Purelib.Data.Fin.Two

/-! Regular Legendre root frames over the computed collision patch. -/

public section

namespace Purelib.Curves.Legendre.Degeneration

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Construct the original regular Legendre frame on the computed collision-parameter patch.

Intrinsic exclusion of the selected critical value and patch admission
derive both original zero/one exclusions. The existing original frame
constructor computes all three owners and their chart internally.
-/
def frameOnPatch (site : Fin 2) (parameter : Canonical)
    (regular : parameter ≠ criticalValue site) (inside : (parameterBox site).Contains parameter) :
    Paths.Frame parameter := by
  have other := parameter_ne_remaining site inside
  by_cases zero : site = 0
  · subst site
    exact Paths.Frame.ofParameter parameter regular other
  · have one := (Fin.Two.finTwo_cases site).resolve_left zero
    subst site
    exact Paths.Frame.ofParameter parameter other regular

end Purelib.Curves.Legendre.Degeneration

end
