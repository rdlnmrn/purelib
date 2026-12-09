module

public import Purelib.LinearAlgebra.SpectralFlow.Approximation
import Purelib.Examples.LinearAlgebra.SpectralFlow
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.System.IO

/-!
# Regressions for progressively supplied (CCL) Hermitian path spectral flow

Checks compile-time contracts and executable certification on real `Purelib`
trigonometric (`cos`, `sin`) and exponential (`exp`) CCL Hermitian matrix paths,
linear straight-line Hermitian homotopy certification via `Deformation.prepareDeformation`,
and typed unresolved outcomes for singular endpoints and insufficient gap precision.
-/

public section

namespace TestPurelib.LinearAlgebra.SpectralFlow.Approximation

open Purelib.Data
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence (exact)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (pow_pos_direct)
open Purelib.Data.Rat.Fraction.Order.Field (div_pos_direct)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.SpectralFlow.Crossings
  (clearInverse_signCounts_zero_eq_zero endpointClearOfZeroNullity)
open Purelib.LinearAlgebra.SpectralFlow.Suspension (suspensionWindingOfClear)
open Purelib.LinearAlgebra.SpectralFlow.Deformation (DeformationRequest)
open Purelib.LinearAlgebra.SpectralFlow.Approximation
open Purelib.Examples.LinearAlgebra.SpectralFlow

/-- Exact integer equality helper for runtime assertions. -/
local instance (priority := high) : BEq Int :=
  ⟨fun left right => @decide _ (Int.decEq left right)⟩

/-- Assert a Boolean check with a descriptive error message. -/
private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [{label}]")

/-- Compile-time contract check for Milestone A3 progressive CCL Hermitian spectral flow. -/
theorem a3_ccl_channel_spectral_flow_contracts {n : Nat} {path : HermitianChannelPath n}
    (prep : PreparedChannelPath path)
    {otherHead : RawPiece n} {otherTail : List (RawPiece n)}
    (otherChain : Chain (otherHead :: otherTail))
    (hStartCompat : path.CompatibleAt path.tStart prep.target prep.targetPos
      (otherHead.eval otherHead.start))
    (hEndCompat : path.CompatibleAt path.tStop prep.target prep.targetPos
      (otherChain.lastPiece.eval otherChain.lastPiece.stop)) :
    prep.channelSpectralFlow =
      (prep.start.diag.signCounts.negative : Int) - (prep.stop.diag.signCounts.negative : Int) ∧
    IsHermitian (path.symmetrizedObserve path.tStart prep.target prep.targetPos) ∧
    (let hS := otherHead.eval_hermitian otherChain.headHermitian otherHead.start
     let hE := otherChain.lastPiece.eval_hermitian otherChain.lastHermitian otherChain.lastPiece.stop
     let sDiag := Diagonalization.build (otherHead.eval otherHead.start) hS
     let eDiag := Diagonalization.build (otherChain.lastPiece.eval otherChain.lastPiece.stop) hE
     have hSZero : sDiag.signCounts.zero = 0 := by
       rw [prep.start_compatible_signCounts_eq hStartCompat sDiag]
       exact clearInverse_signCounts_zero_eq_zero
         (path.symmetrizedObserve_hermitian path.tStart prep.target prep.targetPos)
         prep.start.clear.inverse
     have hEZero : eDiag.signCounts.zero = 0 := by
       rw [prep.end_compatible_signCounts_eq hEndCompat eDiag]
       exact clearInverse_signCounts_zero_eq_zero
         (path.symmetrizedObserve_hermitian path.tStop prep.target prep.targetPos)
         prep.stop.clear.inverse
     suspensionWindingOfClear otherChain
       (endpointClearOfZeroNullity sDiag hSZero)
       (endpointClearOfZeroNullity eDiag hEZero) 1 (by decide) =
       prep.channelSpectralFlow) :=
  ⟨prep.channelSpectralFlow_eq_inertia_diff,
   path.symmetrizedObserve_hermitian path.tStart prep.target prep.targetPos,
   prep.channelSpectralFlow_wellDefined otherChain hStartCompat hEndCompat 1 (by decide)⟩

/-- Executable Milestone A3 regression suite on real CCL trigonometric and exponential paths. -/
def run : IO Unit := do
  -- a3-1: Diagonal CCL trigonometric path diag(cos t, sin t) on [1/2, 2]
  let reqTrig : ChannelPathRequest :=
    { initialTarget := (1 : Rational) / (2 : Rational) ^ 6
      initialTargetPos := div_pos_direct (by decide) (pow_pos_direct (by decide) 6)
      maxRefinements := 8
      subdivisions := 1 }
  match prepareChannelPath trigDiagChannelPath reqTrig with
  | .certified prep =>
      let sf := prep.channelSpectralFlow
      assertTrue s!"a3-1: diag(cos t, sin t) sf={sf} expected=-1" (sf == -1)
      assertTrue "a3-1: start neg=0, end neg=1"
        (prep.start.diag.signCounts.negative == 0 && prep.stop.diag.signCounts.negative == 1)
      Purelib.System.IO.println s!"PASS [a3-1]: CCL diag(cos t, sin t) on [1/2,2] sf={sf}"
  | .unresolved _ =>
      throw (IO.userError "FAIL [a3-1]: expected certified on trigDiagChannelPath")

  -- a3-2: Coupled 2x2 CCL trigonometric path [[cos t, (1/4) sin t], [(1/4) sin t, sin t]] on [1/2, 2]
  -- plus Deformation.prepareDeformation straight-line homotopy certification across two precisions
  match prepareChannelPath trigCoupledChannelPath reqTrig with
  | .certified prep =>
      let sf := prep.channelSpectralFlow
      assertTrue s!"a3-2: coupled cos/sin sf={sf} expected=-1" (sf == -1)
      let approxFine := interpolatePath trigCoupledChannelPath (prep.target / 4)
        (div_pos_direct prep.targetPos (by decide)) 1
      let piecesCoarse := prep.approx.head :: prep.approx.tail
      let piecesFine := approxFine.head :: approxFine.tail
      match certifyLinearHomotopy piecesCoarse piecesFine DeformationRequest.default with
      | .certified defCert =>
          let wSrc := suspensionWindingOfClear
            defCert.grid.sourceChain defCert.grid.sourceStartClear defCert.grid.sourceEndClear 1 (by decide)
          let wTgt := suspensionWindingOfClear
            defCert.grid.targetChain defCert.grid.targetStartClear defCert.grid.targetEndClear 1 (by decide)
          assertTrue s!"a3-2: linear homotopy wSrc={wSrc} wTgt={wTgt}" (wSrc == -1 && wTgt == -1)
          Purelib.System.IO.println
            s!"PASS [a3-2]: CCL coupled cos/sin sf={sf} + certified Deformation linear homotopy"
      | .invalid _ =>
          throw (IO.userError "FAIL [a3-2]: linear homotopy returned invalid")
      | .inconclusive .. =>
          throw (IO.userError "FAIL [a3-2]: linear homotopy returned inconclusive")
  | .unresolved _ =>
      throw (IO.userError "FAIL [a3-2]: expected certified on trigCoupledChannelPath")

  -- a3-3: Shifted CCL exponential path diag(exp(t) - 2, exp(-t) - 2) on [0, 1]
  let reqExp : ChannelPathRequest :=
    { initialTarget := (1 : Rational) / (2 : Rational) ^ 6
      initialTargetPos := div_pos_direct (by decide) (pow_pos_direct (by decide) 6)
      maxRefinements := 8
      subdivisions := 1 }
  match prepareChannelPath expShiftChannelPath reqExp with
  | .certified prep =>
      let sf := prep.channelSpectralFlow
      assertTrue s!"a3-3: diag(exp(t)-2, exp(-t)-2) sf={sf} expected=1" (sf == 1)
      assertTrue "a3-3: start neg=2, end neg=1"
        (prep.start.diag.signCounts.negative == 2 && prep.stop.diag.signCounts.negative == 1)
      Purelib.System.IO.println s!"PASS [a3-3]: CCL diag(exp(t)-2, exp(-t)-2) on [0,1] sf={sf}"
  | .unresolved _ =>
      throw (IO.userError "FAIL [a3-3]: expected certified on expShiftChannelPath")

  -- a3-4a: Typed startEndpointSingular unresolved return on singular-endpoint channel path
  let singularPath : HermitianChannelPath 2 :=
    { tStart := 0
      tStop := 1
      tOrdered := by decide
      entries := fun r c =>
        match r, c with
        | ⟨0, _⟩, ⟨0, _⟩ => fun t => exact ⟨t, 0⟩
        | ⟨1, _⟩, ⟨1, _⟩ => fun _ => exact 1
        | _, _ => fun _ => exact 0
      lipschitzSq := 1
      lipschitzSq_nonneg := by decide }
  let reqSing : ChannelPathRequest :=
    { initialTarget := (1 : Rational) / (2 : Rational) ^ 4
      initialTargetPos := div_pos_direct (by decide) (pow_pos_direct (by decide) 4)
      maxRefinements := 1
      subdivisions := 0 }
  match prepareChannelPath singularPath reqSing with
  | .unresolved (.startEndpointSingular stage _ _ _ _ _) =>
      assertTrue "a3-4a: startEndpointSingular at stage=1" (stage == 1)
      Purelib.System.IO.println s!"PASS [a3-4a]: singular endpoint typed startEndpointSingular at stage={stage}"
  | _ =>
      throw (IO.userError "FAIL [a3-4a]: expected startEndpointSingular")

  -- a3-4b: Typed insufficientEndpointGap unresolved return with coarse target and 0 refinements
  let reqCoarse : ChannelPathRequest :=
    { initialTarget := 1
      initialTargetPos := by decide
      maxRefinements := 0
      subdivisions := 0 }
  match prepareChannelPath trigDiagChannelPath reqCoarse with
  | .unresolved (.insufficientEndpointGap stage _ _ _ _ _) =>
      assertTrue "a3-4b: insufficientEndpointGap at stage=0" (stage == 0)
      Purelib.System.IO.println s!"PASS [a3-4b]: coarse target typed insufficientEndpointGap at stage={stage}"
  | _ =>
      throw (IO.userError "FAIL [a3-4b]: expected insufficientEndpointGap")

end TestPurelib.LinearAlgebra.SpectralFlow.Approximation
