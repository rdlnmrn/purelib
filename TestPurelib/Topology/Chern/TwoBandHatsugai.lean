module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Chern.BulkBoundary.TwoBandHatsugai
import Purelib.Topology.Chern.TwoBandDegree

/-!
# Regressions for 2-band algebraic Hatsugai bulk–boundary correspondence

Verifies the half-plane Toeplitz eigenstate equation `T_{H(·, z₂)} ψ = E_edge(z₂) ψ`,
bulk characteristic pencil annihilation, rational geometric decay, `qwzEdgeSpectralFlow`
at `m = 3, 1, -1, -3` and fractional masses, and `twoBand_chern_eq_edgeSpectralFlow`.
-/

namespace TestPurelib.Topology.Chern.TwoBandHatsugai

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Chern.BulkBoundary.TwoBandHatsugai
open Purelib.Topology.Chern.TwoBandDegree

/-- Verify exact half-plane eigenstate equation for QWZ at `m = 1`, `z₂ = -3/5 + 4i/5`
(where `E_edge = 4/5` and `λ = -(1 - 3/5) = -2/5`, `|λ|² = 4/25 < 1`). -/
example :
    let z₂ : Canonical := ⟨-3 / 5, 4 / 5⟩
    let ψ := fun x => TwoBandNN.vecScale ((qwzEdgeDecay 1 z₂) ^ x) qwzLeftSpinor
    (qwzNN 1).halfPlaneAction z₂ ψ 0 = TwoBandNN.vecScale ⟨qwzEdgeEnergy z₂, 0⟩ (ψ 0) ∧
    (qwzNN 1).halfPlaneAction z₂ ψ 3 = TwoBandNN.vecScale ⟨qwzEdgeEnergy z₂, 0⟩ (ψ 3) :=
  let z₂ : Canonical := ⟨-3 / 5, 4 / 5⟩
  ⟨(qwz_halfPlane_edge_mode 1 z₂).1 0, (qwz_halfPlane_edge_mode 1 z₂).1 3⟩

/-- Verify geometric norm decay `(4/25)^x` at `m = 1`, `z₂ = -3/5 + 4i/5`. -/
example : Purelib.Data.Gaussian.Norm.Basic.normSq (qwzEdgeDecay 1 ⟨-3 / 5, 4 / 5⟩) = 4 / 25 := by
  decide +kernel

/-- Verify bulk characteristic pencil annihilates `qwzLeftSpinor` at the Hatsugai root. -/
example :
    Purelib.LinearAlgebra.Matrix.Multiplication.matrixVector
      ((qwzNN 1).bulkPencil ⟨-3 / 5, 4 / 5⟩ (qwzEdgeDecay 1 ⟨-3 / 5, 4 / 5⟩)
        (qwzEdgeEnergy ⟨-3 / 5, 4 / 5⟩)) qwzLeftSpinor = TwoBandNN.vecZero :=
  (qwzNN 1).bulkPencil_eigenmode_zero ⟨-3 / 5, 4 / 5⟩ (qwzEdgeDecay 1 ⟨-3 / 5, 4 / 5⟩)
    (qwzEdgeEnergy ⟨-3 / 5, 4 / 5⟩) qwzLeftSpinor
    (qwzNN_aNeg1_spinor 1 _) (qwzNN_boundary_eq 1 _)

/-- Verify `twoBand_chern_eq_edgeSpectralFlow` at `m = 3, 1, -1, -3` and fractional masses. -/
example : qwzRayDegree 3 = qwzEdgeSpectralFlow 3 :=
  twoBand_chern_eq_edgeSpectralFlow (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : qwzRayDegree 1 = qwzEdgeSpectralFlow 1 :=
  twoBand_chern_eq_edgeSpectralFlow (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : qwzRayDegree (-1) = qwzEdgeSpectralFlow (-1) :=
  twoBand_chern_eq_edgeSpectralFlow (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : qwzRayDegree (-3) = qwzEdgeSpectralFlow (-3) :=
  twoBand_chern_eq_edgeSpectralFlow (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : qwzRayDegree (3 / 2) = qwzEdgeSpectralFlow (3 / 2) ∧ qwzEdgeSpectralFlow (3 / 2) = 1 :=
  ⟨twoBand_chern_eq_edgeSpectralFlow (by decide +kernel) (by decide +kernel) (by decide +kernel),
   by decide +kernel⟩

example : qwzRayDegree (-1 / 2) = qwzEdgeSpectralFlow (-1 / 2) ∧ qwzEdgeSpectralFlow (-1 / 2) = -1 :=
  ⟨twoBand_chern_eq_edgeSpectralFlow (by decide +kernel) (by decide +kernel) (by decide +kernel),
   by decide +kernel⟩

end TestPurelib.Topology.Chern.TwoBandHatsugai
