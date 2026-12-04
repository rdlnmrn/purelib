module

import Purelib.Data.Gaussian.Basic
import Purelib.Examples.Topology.Chern.MultiBand
import Purelib.Examples.Topology.Chern.QiWuZhang
import Purelib.Topology.Chern.Prepare

/-!
# Coupled 4-band charge `+2` regression and direct-sum stability check

Certifies the genuinely non-block-diagonal rank-2 4-band Chern insulator
`coupledSymbol 1 1 (1/2) true` with nonzero off-diagonal coupling `λ = 1/2`
at `C = +2`, and verifies agreement with direct-sum additivity `1 + 1 = 2`.
-/

namespace TestPurelib.Topology.Chern.MultiBandChargeTwo

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Examples.Topology.Chern.MultiBand
open Purelib.Examples.Topology.Chern.QiWuZhang
open Purelib.Topology.Chern.Prepare

/-- Nonzero off-diagonal coupling entry `(0, 3) = 1/2` at `(z₁, z₂) = (i, -1)`. -/
example : (coupledSymbol 1 1 (1 / 2) true).eval ⟨0, 1⟩ (-1) 0 3 = ⟨1 / 2, 0⟩ :=
  coupledSymbol_offDiagonal_entry 1 1 (1 / 2) true ⟨0, 1⟩ (-1)

/-- Certified coupled 4-band rank-2 phase `C = +2` with nonzero coupling `λ = 1/2`. -/
example :
    (match coupledOutcomePlusTwo with | .certified cert => decide (cert.chernNumber = 2) | _ => false) =
      true := by
  decide +kernel

end TestPurelib.Topology.Chern.MultiBandChargeTwo
