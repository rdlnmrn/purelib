module

import Purelib.Examples.LinearAlgebra.SpectralFlow
import TestPurelib.LinearAlgebra.SpectralFlow
import TestPurelib.LinearAlgebra.SpectralFlow.AlgebraicMatrix
import TestPurelib.LinearAlgebra.SpectralFlow.MaslovAlgebraic
import TestPurelib.Polynomial.Laurent.Crossing
import Purelib.System.IO

/-!
# Executable regression suite for constructive finite spectral flow and Laurent crossings

Runs the production spectral-flow, higher-order crossing, algebraic/Weyl,
sufficiency, Cayley winding, Laurent boundary-index, 2D deformation, and scalar
Laurent boundary-crossing constructors and checks every returned certificate,
obstruction, and inconclusivity record.
-/

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.SpectralFlow
open Purelib.LinearAlgebra.SpectralFlow.Crossings
open Purelib.LinearAlgebra.SpectralFlow.Suspension (suspensionWindingOfClear unitBoxBot)
open Purelib.LinearAlgebra.SpectralFlow.Index
open Purelib.LinearAlgebra.SpectralFlow.Index.Direct
open Purelib.LinearAlgebra.SpectralFlow.BulkBoundary
open Purelib.LinearAlgebra.SpectralFlow.Deformation
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.LinearAlgebra.Symplectic hiding PolyMatrix
open Purelib.LinearAlgebra.SpectralFlow.Maslov
open Purelib.Polynomial.Laurent.Matrix hiding PolyMatrix
open Purelib.Examples.LinearAlgebra.SpectralFlow
open TestPurelib.LinearAlgebra.SpectralFlow
open Purelib.Polynomial.Laurent (Path)
open Purelib.Polynomial.Laurent.Crossing (CrossingRequest)
open TestPurelib.Polynomial.Laurent.Crossing (outwardCrossingPath inwardCrossingPath
  doubleOutwardCrossingPath poleShiftedOutwardPath tangentTouchPath
  outerTangencyPath innerTangencyPath outwardInflectionPath inwardInflectionPath
  mixedHigherOrderPath)

/-- Compare the retained signed readings by exact integer equality. -/
local instance (priority := high) : BEq Int :=
  ⟨fun left right => @decide _ (Int.decEq left right)⟩

/-- Assert a Boolean check with a descriptive error message. -/
private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [{label}]")

/-- Run a single-case check expecting `FlowOutcome.success` and verify flow, counts,
suspension winding, and geometrically compared Laurent boundary index. -/
private def checkSuccess {n : Nat} (label : String) (pieces : List (RawPiece n))
    (expectedFlow : Int) (expectedEvents expectedUp expectedDown : Nat)
    (request : FlowRequest := FlowRequest.default) : IO Unit := do
  match prepare pieces request with
  | .success (piece := piece) chain _ _ startClear _ _ endClear _ inv =>
      let flow := inv.signedFlow
      let events := inv.eventCount
      let up := inv.totalUpward
      let down := inv.totalDownward
      let sStart := (Diagonalization.build (piece.eval piece.start)
        (piece.eval_hermitian chain.headHermitian piece.start)).signCounts
      let sEnd := (Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
        (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)).signCounts
      let inertiaDiff : Int := (sStart.negative : Int) - (sEnd.negative : Int)
      let winding := suspensionWindingOfClear chain startClear endClear 1 (by decide)
      let laurent := SuspensionLaurentModel.prepareOfClear chain
      let bIndex := laurent.boundaryIndex
      let rawWinding := laurent.toeplitz.circle.reading.winding
      assertTrue s!"{label}: signedFlow={flow} expected={expectedFlow}" (flow == expectedFlow)
      assertTrue s!"{label}: events={events} expected={expectedEvents}" (events == expectedEvents)
      assertTrue s!"{label}: up={up} expected={expectedUp}" (up == expectedUp)
      assertTrue s!"{label}: down={down} expected={expectedDown}" (down == expectedDown)
      assertTrue s!"{label}: inertiaDiff={inertiaDiff} == flow={flow}" (inertiaDiff == flow)
      assertTrue s!"{label}: suspensionWinding={winding} == flow={flow}" (winding == flow)
      assertTrue s!"{label}: laurentBoundaryIndex={bIndex} == -flow={-flow}" (bIndex == -flow)
      assertTrue s!"{label}: laurentCircleWinding={rawWinding} == flow={flow}" (rawWinding == flow)
      Purelib.System.IO.println
        s!"PASS [{label}]: flow={flow} events={events} up={up} down={down} winding={winding} index={bIndex}"
  | .invalidPath _ _ => throw (IO.userError s!"FAIL [{label}]: unexpected invalidPath")
  | .singularStart .. => throw (IO.userError s!"FAIL [{label}]: unexpected singularStart")
  | .singularEnd .. => throw (IO.userError s!"FAIL [{label}]: unexpected singularEnd")
  | .identicallySingular .. => throw (IO.userError s!"FAIL [{label}]: unexpected identicallySingular")
  | .obstructedInterior .. => throw (IO.userError s!"FAIL [{label}]: unexpected obstructedInterior")
  | .obstructedJoin .. => throw (IO.userError s!"FAIL [{label}]: unexpected obstructedJoin")
  | .inconclusive _ _ unres _ =>
      throw (IO.userError s!"FAIL [{label}]: unexpected inconclusive ({unres.length} unresolved)")

/-- Entry point executing all 13 `SF-6` regression suites. -/
public def main : IO Unit := do
  AlgebraicMatrix.check
  MaslovAlgebraic.check
  -- 1. Upward [t] and downward [-t] on [-1, 1]
  checkSuccess "1a-upward-t" linearUpPath 1 1 1 0
  checkSuccess "1b-downward-neg-t" linearDownPath (-1) 1 0 1

  -- 2. Dimension-generic family (n = 0, 1, 2, 3)
  checkSuccess "2a-dim-0" dimZeroPath 0 0 0 0
  checkSuccess "2b-dim-2-generic" [diagLinearPiece 2] 2 1 2 0
  checkSuccess "2c-dim-3-generic" [diagLinearPiece 3] 3 1 3 0

  -- 3. Simultaneous diag(t, t, -t) (mult 3, up 2, down 1, flow 1) and diag(t, -t) (mult 2, flow 0)
  checkSuccess "3a-simultaneous-t-t-neg-t" simultaneousMixedPath 1 1 2 1
  checkSuccess "3b-simultaneous-t-neg-t" simultaneousCancelPath 0 1 1 1

  -- 4. Nearby distinct events + multi-eigenvalue cluster: diag(t+1/10, t-1/10, t-1/10)
  checkSuccess "4-nearby-and-cluster" nearbyClusterPath 3 2 3 0

  -- 5. Nondiagonal [[t, 1], [1, 0]] (zero pivot at 0, invertible) and [[t+1, 1], [1, t+1]]
  checkSuccess "5a-nondiag-zero-pivot-control" nondiagonalPivotZeroPath 0 0 0 0
  checkSuccess "5b-nondiag-shift-crossing" nondiagonalShiftPath 1 1 1 0

  -- 6. Irrational zero time [t^2 - 2] on [1, 2]
  checkSuccess "6-irrational-sqrt2" irrationalRootPath 1 1 1 0

  -- 7. Two pieces: nonzero join and deduplicated transverse zero at join
  checkSuccess "7a-two-piece-nonzero-join" nonzeroJoinPath 1 1 1 0
  checkSuccess "7b-two-piece-transverse-join" singularJoinPath 1 1 1 0

  -- 8. Nontransverse [t^2], identically singular [0], singular endpoints
  match prepare nontransverseSquarePath FlowRequest.default with
  | .obstructedInterior .. => Purelib.System.IO.println "PASS [8a-nontransverse-t2]: obstructedInterior"
  | _ => throw (IO.userError "FAIL [8a-nontransverse-t2]: expected obstructedInterior")

  match prepare identicallySingularPath FlowRequest.default with
  | .identicallySingular .. => Purelib.System.IO.println "PASS [8b-identically-singular]: identicallySingular"
  | _ => throw (IO.userError "FAIL [8b-identically-singular]: expected identicallySingular")

  match prepare singularStartPath FlowRequest.default with
  | .singularStart .. => Purelib.System.IO.println "PASS [8c-singular-start]: singularStart"
  | _ => throw (IO.userError "FAIL [8c-singular-start]: expected singularStart")

  match prepare singularEndPath FlowRequest.default with
  | .singularEnd .. => Purelib.System.IO.println "PASS [8d-singular-end]: singularEnd"
  | _ => throw (IO.userError "FAIL [8d-singular-end]: expected singularEnd")

  -- 9. Insufficient budget + raw Hermitian/join validation failures
  match prepare nearbyClusterPath ⟨0, 0, 0⟩ with
  | .inconclusive _ _ unres _ =>
      assertTrue "9a-insufficient-budget: unresolved nonempty" (!unres.isEmpty)
      Purelib.System.IO.println s!"PASS [9a-insufficient-budget]: inconclusive ({unres.length} unresolved)"
  | _ => throw (IO.userError "FAIL [9a-insufficient-budget]: expected inconclusive")

  match prepare invalidNonHermitianPath FlowRequest.default with
  | .invalidPath (.nonHermitian ..) _ =>
      Purelib.System.IO.println "PASS [9b-invalid-nonhermitian]: invalidPath.nonHermitian"
  | _ => throw (IO.userError "FAIL [9b-invalid-nonhermitian]: expected invalidPath.nonHermitian")

  match prepare invalidJoinMismatchPath FlowRequest.default with
  | .invalidPath (.entryMismatch ..) _ =>
      Purelib.System.IO.println "PASS [9c-invalid-join]: invalidPath.entryMismatch"
  | _ => throw (IO.userError "FAIL [9c-invalid-join]: expected invalidPath.entryMismatch")

  -- 10. Nondiagonal unipotent congruence deformation with nonconstant endpoint gaps + end comparisons
  match prepareDeformation unipotentCongruenceDeformation DeformationRequest.default with
  | .certified cert =>
      let srcPieces := cert.headStrip.evalSlice cert.headStrip.uStart
      let dstPieces := cert.grid.lastStrip.evalSlice cert.grid.lastStrip.uStop
      checkSuccess "10a-unipotent-source-u0" srcPieces 1 1 1 0
      checkSuccess "10b-unipotent-target-u1" dstPieces 1 1 1 0
      let srcIdx := (SuspensionLaurentModel.prepareOfClear cert.grid.sourceChain).boundaryIndex
      let dstIdx := (SuspensionLaurentModel.prepareOfClear cert.grid.targetChain).boundaryIndex
      assertTrue "10c-unipotent-index-invariant" (srcIdx == dstIdx && srcIdx == -1)
      Purelib.System.IO.println s!"PASS [10-unipotent-deformation]: certified index={srcIdx}=={dstIdx}"
  | .invalid _ => throw (IO.userError "FAIL [10-unipotent-deformation]: unexpected invalid")
  | .inconclusive _ _ _ => throw (IO.userError "FAIL [10-unipotent-deformation]: unexpected inconclusive")

  -- 11. Internal creation/annihilation: diag(t^2 + u - 1/4, 1), u ∈ [0, 1/2], middle u = 1/4 nontransverse
  match prepareDeformation annihilationDeformation DeformationRequest.default with
  | .certified cert =>
      let srcPieces := cert.headStrip.evalSlice 0
      let midPieces := cert.headStrip.evalSlice ((1 : Rational) / 4)
      let dstPieces := cert.headStrip.evalSlice ((1 : Rational) / 2)
      checkSuccess "11a-annihilation-u0" srcPieces 0 2 1 1
      match prepare midPieces FlowRequest.default with
      | .obstructedInterior .. =>
          Purelib.System.IO.println "PASS [11b-annihilation-mid-u1/4]: obstructedInterior"
      | _ => throw (IO.userError "FAIL [11b-annihilation-mid-u1/4]: expected obstructedInterior")
      checkSuccess "11c-annihilation-u1/2" dstPieces 0 0 0 0
      let srcIdx := (SuspensionLaurentModel.prepareOfClear cert.grid.sourceChain).boundaryIndex
      let dstIdx := (SuspensionLaurentModel.prepareOfClear cert.grid.targetChain).boundaryIndex
      assertTrue "11d-annihilation-index-invariant" (srcIdx == dstIdx && srcIdx == 0)
      Purelib.System.IO.println s!"PASS [11-annihilation-deformation]: certified index={srcIdx}=={dstIdx}"
  | .invalid _ => throw (IO.userError "FAIL [11-annihilation-deformation]: unexpected invalid")
  | .inconclusive _ _ _ => throw (IO.userError "FAIL [11-annihilation-deformation]: unexpected inconclusive")

  -- 12. Unresolved deformation request (zero clearance budget on nonconstant-gap unipotent deformation)
  match prepareDeformation unipotentCongruenceDeformation ⟨0⟩ with
  | .inconclusive unres budget .clearanceBudgetExhausted =>
      assertTrue "12-unresolved-deformation: nonempty unresolved & budget=0" (!unres.isEmpty && budget == 0)
      Purelib.System.IO.println
        s!"PASS [12-unresolved-deformation]: inconclusive ({unres.length} unresolved ends, budget={budget})"
  | .certified _ => throw (IO.userError "FAIL [12-unresolved-deformation]: unexpected certified")
  | .invalid _ => throw (IO.userError "FAIL [12-unresolved-deformation]: unexpected invalid")
  | .inconclusive .. => throw (IO.userError "FAIL [12-unresolved-deformation]: unexpected stop reason")

  -- 13. Laurent model negative-index sign & geometric comparison (rank 1 up, rank 2 up, rank 1 down)
  let mUp1 := SuspensionLaurentModel.prepareOfClear (diagLinearChain 1)
  let mUp2 := SuspensionLaurentModel.prepareOfClear (diagLinearChain 2)
  assertTrue "13a-laurent-up1-neg-index" (mUp1.boundaryIndex == -1)
  assertTrue "13b-laurent-up2-neg-index" (mUp2.boundaryIndex == -2)
  let dotSample := realDot ((unitBoxBot true false).evalAt ((1 : Rational) / 2))
    ((factorSymbol true false).eval (circleArcBot ((1 : Rational) / 2)))
  assertTrue "13c-laurent-geometric-positive-dot" (decide ((1 : Rational) ≤ dotSample))
  Purelib.System.IO.println
    s!"PASS [13-laurent-negative-index]: up1={mUp1.boundaryIndex} up2={mUp2.boundaryIndex}"

  -- 14. M8: Direct sum diag(t) ⊕ diag(-t, t), negation, non-unipotent congruence, closed loop,
  --         rational threshold λ-flow, window-flux identity, and Weyl monotonicity
  checkSuccess "14a-m8-direct-sum" directSumExamplePath 1 1 2 1
  checkSuccess "14b-m8-negated-shift" negatedShiftPath (-1) 1 0 1
  checkSuccess "14c-m8-nonunipotent-congruence" nonUnipotentCongruencePath 1 1 1 0
  checkSuccess "14d-m8-closed-loop" closedLoopPath 0 0 0 0

  -- Threshold shifts λ ∈ {-1, -1/2, 0, 1/2, 2, 3} on diag(t, t + 2) over [-1, 3/4]
  -- (at t=-1 eigenvalues are {-1, 1}; at t=3/4 eigenvalues are {3/4, 11/4})
  let thresholdPath : List (RawPiece 2) :=
    [⟨-1, (3 : Rational) / 4, polyDiag2 (polyLinear 1 0) (polyLinear 1 2)⟩]
  let lamNeg1 := thresholdPath.map (fun p => shiftScalarPiece p (-1))
  let lamNegHalf := thresholdPath.map (fun p => shiftScalarPiece p (-(1 : Rational) / 2))
  let lamZero := thresholdPath.map (fun p => shiftScalarPiece p 0)
  let lamHalf := thresholdPath.map (fun p => shiftScalarPiece p ((1 : Rational) / 2))
  let lamTwo := thresholdPath.map (fun p => shiftScalarPiece p 2)
  let lamThree := thresholdPath.map (fun p => shiftScalarPiece p 3)
  let nondiagHalf := nondiagonalShiftPath.map (fun p => shiftScalarPiece p ((1 : Rational) / 2))
  -- λ = -1/2, 0, 1/2: eigenvalue t crosses λ -> flow 1; λ = 2: eigenvalue t+2 crosses 2 -> flow 1; λ = 3: flow 0
  checkSuccess "14e-m8-threshold-neg-half" lamNegHalf 1 1 1 0
  checkSuccess "14f-m8-threshold-0" lamZero 1 1 1 0
  checkSuccess "14g-m8-threshold-half" lamHalf 1 1 1 0
  checkSuccess "14g2-m8-nondiag-threshold-half" nondiagHalf 1 1 1 0
  checkSuccess "14h-m8-threshold-2" lamTwo 1 1 1 0
  checkSuccess "14h2-m8-threshold-3" lamThree 0 0 0 0
  -- Window flux on (-1/2, 2) (flux 0 = 1 - 1) and (-1/2, 3) (flux +1 = 1 - 0):
  -- t=-1 has {-1, 1} -> 1 eigenvalue in (-1/2, 3); t=3/4 has {3/4, 11/4} -> 2 eigenvalues in (-1/2, 3)
  match prepare thresholdPath FlowRequest.default with
  | .success (piece := p) chain .. =>
      let wA := windowCount (p.eval p.start) (p.eval_hermitian chain.headHermitian p.start)
        (-(1 : Rational) / 2) 2
      let wB := windowCount (chain.lastPiece.eval chain.lastPiece.stop)
        (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop) (-(1 : Rational) / 2) 2
      assertTrue s!"14i-m8-window-flux-0: wA={wA} wB={wB}" (wA == 1 && wB == 1 && wB - wA == 0)
      let wA3 := windowCount (p.eval p.start) (p.eval_hermitian chain.headHermitian p.start)
        (-(1 : Rational) / 2) 3
      let wB3 := windowCount (chain.lastPiece.eval chain.lastPiece.stop)
        (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop) (-(1 : Rational) / 2) 3
      assertTrue s!"14i-m8-window-flux-1: wA3={wA3} wB3={wB3}" (wA3 == 1 && wB3 == 2 && wB3 - wA3 == 1)
      Purelib.System.IO.println
        s!"PASS [14i-m8-window-flux]: (-1/2,2) diff={wB - wA}, (-1/2,3) diff={wB3 - wA3}"
  | _ => throw (IO.userError "FAIL [14i-m8-window-flux]: unexpected prepare outcome")
  -- Also check λ = -1 (singular start on thresholdPath) returns singularStart cleanly
  match prepare lamNeg1 FlowRequest.default with
  | .singularStart .. => Purelib.System.IO.println "PASS [14j-m8-threshold-singular-start]: singularStart at λ=-1"
  | _ => throw (IO.userError "FAIL [14j-m8-threshold-singular-start]: expected singularStart")

  -- Weyl monotonicity on [-1/4, 1]: diag(t, 1) ⪯ diag(t+1/2, 2)
  checkSuccess "14k-m8-weyl-lower" weylLowerPath 1 1 1 0
  checkSuccess "14l-m8-weyl-upper" weylUpperPath 0 0 0 0

  -- 15. M9: Higher-order isolated crossings and mixed-order Schur peeling (`prepareIsolated`)
  let checkIsolated {n : Nat} (label : String) (pieces : List (RawPiece n))
      (expFlow : Int) (expEvents expUp expDown expDetOrder : Nat) : IO Unit := do
    match prepareIsolated pieces FlowRequest.default with
    | .success (piece := _) chain _ _ _ _ _ _ _ inv =>
        let flow := inv.signedFlow
        let evs := inv.eventCount
        let up := inv.totalUpward
        let dn := inv.totalDownward
        let detOrd := inv.totalDetVanishingOrder
        assertTrue s!"{label}: flow={flow} expected={expFlow}" (flow == expFlow)
        assertTrue s!"{label}: events={evs} expected={expEvents}" (evs == expEvents)
        assertTrue s!"{label}: up={up} expected={expUp}" (up == expUp)
        assertTrue s!"{label}: down={dn} expected={expDown}" (dn == expDown)
        assertTrue s!"{label}: detOrder={detOrd} expected={expDetOrder}" (detOrd == expDetOrder)
        let bIdx := (SuspensionLaurentModel.prepareOfClear chain).boundaryIndex
        assertTrue s!"{label}: boundaryIndex={bIdx} expected={-expFlow}" (bIdx == -expFlow)
        Purelib.System.IO.println
          s!"PASS [{label}]: flow={flow} events={evs} up={up} down={dn} detOrder={detOrd} index={bIdx}"
    | .invalidPath _ _ => throw (IO.userError s!"FAIL [{label}]: unexpected invalidPath")
    | .singularStart .. => throw (IO.userError s!"FAIL [{label}]: unexpected singularStart")
    | .singularEnd .. => throw (IO.userError s!"FAIL [{label}]: unexpected singularEnd")
    | .identicallySingular .. => throw (IO.userError s!"FAIL [{label}]: unexpected identicallySingular")
    | .obstructedJoin .. => throw (IO.userError s!"FAIL [{label}]: unexpected obstructedJoin")
    | .inconclusive _ _ unres _ =>
        throw (IO.userError s!"FAIL [{label}]: unexpected inconclusive ({unres.length} unresolved)")

  checkIsolated "15a-m9-order2-tangency" evenOrder2Path 0 1 0 0 2
  checkIsolated "15b-m9-order3-up" oddOrder3UpPath 1 1 1 0 3
  checkIsolated "15c-m9-order3-down" oddOrder3DownPath (-1) 1 0 1 3
  checkIsolated "15d-m9-order4-tangency" evenOrder4Path 0 1 0 0 4
  checkIsolated "15e-m9-mixed-diag-t-t2-t3" mixedOrderPeelPath 2 1 2 0 6

  -- 16. M10 algebraic-root completeness, enclosing-box winding, and sufficiency depth sizing
  let checkSingleInv {n : Nat} (label : String) (expEvents : Nat) :
      {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
      {sP : Rational} → {sGe : piece.start ≤ sP} → {sLt : sP < piece.stop} →
      PathInventoryFrom chain sP sGe sLt → IO Unit
    | _, _, _, _, _, _, inv@(.single _ _ seg) =>
        match Crossings.PieceStripSegment.ofPieceSegment 8 16 seg with
        | none => throw (IO.userError s!"FAIL [{label}]: PieceStripSegment.ofPieceSegment returned none")
        | some stripSeg => do
            let windings := stripSeg.events.map fun ev => ev.enclosingBoxLoop.winding
            assertTrue s!"{label}: enclosing windings all 1" (windings.all (· == 1))
            assertTrue s!"{label}: strip events={stripSeg.events.length} expected={expEvents}"
              (stripSeg.events.length == expEvents)
            Purelib.System.IO.println
              s!"PASS [{label}]: flow={inv.signedFlow} events={stripSeg.events.length} windingsAllOne=true"
    | _, _, _, _, _, _, _ => throw (IO.userError s!"FAIL [{label}]: expected single-piece inventory")

  let checkM10Strip {n : Nat} (label : String) (pieces : List (RawPiece n)) (req : FlowRequest)
      (expFlow : Int) (expEvents : Nat) : IO Unit := do
    match prepare pieces req with
    | .success (piece := _) _ _ _ _ _ _ _ _ inv =>
        assertTrue s!"{label}: flow={inv.signedFlow} expected={expFlow}" (inv.signedFlow == expFlow)
        assertTrue s!"{label}: events={inv.eventCount} expected={expEvents}" (inv.eventCount == expEvents)
        checkSingleInv label expEvents inv
    | _ => throw (IO.userError s!"FAIL [{label}]: expected prepare success")

  checkM10Strip "16a-m10-irrational-sqrt2-strip" irrationalSqrt2StripPath FlowRequest.default 1 1
  let clusterDepth := sufficientSearchDepth 2 2 ((1 : Rational) / 4)
  assertTrue s!"16b-m10-cluster-depth positive ({clusterDepth})" (clusterDepth != 0)
  checkM10Strip "16b-m10-nearby-cluster-sufficiency" twoRootClusterPath ⟨12, clusterDepth, 6⟩ 0 2

  -- 17. M11 1D unitary Cayley-transform winding regressions
  let checkCayley {n : Nat} (label : String) (pieces : List (RawPiece n)) (expFlow : Int) : IO Unit := do
    match prepare pieces FlowRequest.default with
    | .success (piece := p) chain _ _ startClear _ _ endClear _ inv =>
        let flow := inv.signedFlow
        let suspW := suspensionWindingOfClear chain startClear endClear 1 (by decide)
        let cayleyW := Cayley.cayleyWindingOfClear chain startClear endClear
        let hStart := p.eval_hermitian chain.headHermitian p.start
        let uStart := Cayley.cayleyMatrix (p.eval p.start) hStart
        let detUStart := Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant n uStart
        let normDet := Purelib.Data.Gaussian.Norm.Basic.normSq detUStart
        assertTrue s!"{label}: normSq(det U) != 1" (normDet == 1)
        assertTrue s!"{label}: cayleyW={cayleyW} expected={expFlow}" (cayleyW == expFlow)
        assertTrue s!"{label}: cayleyW={cayleyW} suspW={suspW}" (cayleyW == suspW)
        assertTrue s!"{label}: cayleyW={cayleyW} flow={flow}" (cayleyW == flow)
        Purelib.System.IO.println
          s!"PASS [{label}]: cayleyW={cayleyW} suspW={suspW} flow={flow} normSqDet=1"
    | _ => throw (IO.userError s!"FAIL [{label}]: expected prepare success")

  checkCayley "17a-m11-cayley-t" linearUpPath 1
  checkCayley "17b-m11-cayley-neg-t" linearDownPath (-1)
  checkCayley "17c-m11-cayley-nondiag-shift" nondiagonalShiftPath 1
  checkCayley "17d-m11-cayley-diag-t-t-neg-t" simultaneousMixedPath 1
  checkCayley "17e-m11-cayley-dim-0" dimZeroPath 0

  -- 18. M12 scalar Laurent boundary-crossing index-jump regressions (`future.md` §9.4)
  let checkLaurentCrossing (label : String) (path : Path)
      (expInit expTerm expJump : Int) (expEvents expOut expIn : Nat) : IO Unit := do
    match Purelib.Polynomial.Laurent.Crossing.prepare path CrossingRequest.default with
    | .success initEp termEp inv =>
        let initIdx := initEp.ledger.index
        let termIdx := termEp.ledger.index
        let jump := inv.signedCrossings
        let evs := inv.eventCount
        let outC := inv.totalOutward
        let inC := inv.totalInward
        assertTrue s!"{label}: initIdx={initIdx} expected={expInit}" (initIdx == expInit)
        assertTrue s!"{label}: termIdx={termIdx} expected={expTerm}" (termIdx == expTerm)
        assertTrue s!"{label}: jump={jump} expected={expJump}" (jump == expJump)
        assertTrue s!"{label}: diff={termIdx - initIdx} jump={jump}" (termIdx - initIdx == jump)
        assertTrue s!"{label}: events={evs} expected={expEvents}" (evs == expEvents)
        assertTrue s!"{label}: outward={outC} expected={expOut}" (outC == expOut)
        assertTrue s!"{label}: inward={inC} expected={expIn}" (inC == expIn)
        Purelib.System.IO.println
          s!"PASS [{label}]: initIdx={initIdx} termIdx={termIdx} jump={jump} events={evs}"
    | .singularStart .. => throw (IO.userError s!"FAIL [{label}]: unexpected singularStart")
    | .singularEnd .. => throw (IO.userError s!"FAIL [{label}]: unexpected singularEnd")
    | .obstructedTangent .. => throw (IO.userError s!"FAIL [{label}]: unexpected obstructedTangent")
    | .inconclusive unres _ _ =>
        throw (IO.userError s!"FAIL [{label}]: unexpected inconclusive ({unres.length} unresolved)")

  checkLaurentCrossing "18a-m12-laurent-outward" outwardCrossingPath (-1) 0 1 1 1 0
  checkLaurentCrossing "18b-m12-laurent-inward" inwardCrossingPath 0 (-1) (-1) 1 0 1
  checkLaurentCrossing "18c-m12-laurent-double" doubleOutwardCrossingPath (-2) 0 2 1 2 0
  checkLaurentCrossing "18d-m12-laurent-pole-shifted" poleShiftedOutwardPath 0 1 1 1 1 0

  match Purelib.Polynomial.Laurent.Crossing.prepare tangentTouchPath CrossingRequest.default with
  | .obstructedTangent _ _ _ _ _ _ m _ _ =>
      assertTrue s!"18e-m12-laurent-tangent: mult={m} expected=1" (m == 1)
      Purelib.System.IO.println s!"PASS [18e-m12-laurent-tangent]: obstructedTangent mult={m}"
  | _ => throw (IO.userError "FAIL [18e-m12-laurent-tangent]: expected obstructedTangent")

  match Purelib.Polynomial.Laurent.Crossing.prepare outwardCrossingPath ⟨0, 4⟩ with
  | .inconclusive unres _ _ =>
      assertTrue "18f-m12-laurent-zero-budget: unresolved nonempty" (!unres.isEmpty)
      Purelib.System.IO.println
        s!"PASS [18f-m12-laurent-zero-budget]: inconclusive ({unres.length} unresolved)"
  | _ => throw (IO.userError "FAIL [18f-m12-laurent-zero-budget]: expected inconclusive")

  -- 19. A1 higher-order isolated Laurent crossing and tangency regressions
  let checkLaurentIsolated (label : String) (path : Path)
      (expInit expTerm expJump : Int) (expEvents expOut expIn expTang : Nat) : IO Unit := do
    match Purelib.Polynomial.Laurent.Crossing.prepareIsolated path ⟨6, 5⟩ with
    | .success initEp termEp inv =>
        let initIdx := initEp.ledger.index
        let termIdx := termEp.ledger.index
        let jump := inv.signedCrossings
        let evs := inv.eventCount
        let outC := inv.totalOutward
        let inC := inv.totalInward
        let tangC := inv.tangencyCount
        assertTrue s!"{label}: initIdx={initIdx} expected={expInit}" (initIdx == expInit)
        assertTrue s!"{label}: termIdx={termIdx} expected={expTerm}" (termIdx == expTerm)
        assertTrue s!"{label}: jump={jump} expected={expJump}" (jump == expJump)
        assertTrue s!"{label}: diff={termIdx - initIdx} jump={jump}" (termIdx - initIdx == jump)
        assertTrue s!"{label}: events={evs} expected={expEvents}" (evs == expEvents)
        assertTrue s!"{label}: outward={outC} expected={expOut}" (outC == expOut)
        assertTrue s!"{label}: inward={inC} expected={expIn}" (inC == expIn)
        assertTrue s!"{label}: tangencies={tangC} expected={expTang}" (tangC == expTang)
        Purelib.System.IO.println
          s!"PASS [{label}]: initIdx={initIdx} termIdx={termIdx} jump={jump} events={evs} tang={tangC}"
    | .singularStart .. => throw (IO.userError s!"FAIL [{label}]: unexpected singularStart")
    | .singularEnd .. => throw (IO.userError s!"FAIL [{label}]: unexpected singularEnd")
    | .inconclusive unres _ _ =>
        throw (IO.userError s!"FAIL [{label}]: unexpected inconclusive ({unres.length} unresolved)")

  checkLaurentIsolated "19a-a1-laurent-outer-tangency-t2" outerTangencyPath 0 0 0 1 0 0 1
  checkLaurentIsolated "19b-a1-laurent-inner-tangency-neg-t2" innerTangencyPath (-1) (-1) 0 1 0 0 1
  checkLaurentIsolated "19c-a1-laurent-geom-tangency-it" tangentTouchPath 0 0 0 1 0 0 1
  checkLaurentIsolated "19d-a1-laurent-outward-inflection-t3" outwardInflectionPath (-1) 0 1 1 1 0 0
  checkLaurentIsolated "19e-a1-laurent-inward-inflection-neg-t3" inwardInflectionPath 0 (-1) (-1) 1 0 1 0
  checkLaurentIsolated "19f-a1-laurent-mixed-transverse-and-tangency" mixedHigherOrderPath (-1) 0 1 2 1 0 1

  -- 20. A2 constructive Maslov index, closed loops, symplectic shear, and Robbin–Salamon crossing regressions
  let m1D := maslovIndex maslov1DRotationPath
    1 1 (by decide) (by decide) maslov1DRotation_startGap maslov1DRotation_stopGap
  assertTrue s!"20a-a2-maslov-1d-rotation: idx={m1D} expected=1" (m1D == 1)
  Purelib.System.IO.println s!"PASS [20a-a2-maslov-1d-rotation]: maslovIndex={m1D}"

  let m2DShear := maslovIndex maslov2DCoupledShearPath
    1 1 (by decide) (by decide)
    (by unfold maslov2DCoupledShearPath; rw [startX_applyLowerShear]; exact maslov2DBase_startGap)
    (by unfold maslov2DCoupledShearPath; rw [stopX_applyLowerShear]; exact maslov2DBase_stopGap)
  assertTrue s!"20b-a2-maslov-2d-coupled-shear: idx={m2DShear} expected=2" (m2DShear == 2)
  let shearQRaw : List (RawPiece 2) :=
    [crossingFormPiece
      (LagrangianPiece.applySymplectic
        (SymplecticBlock.lowerShear coupledShearMatrix coupledShearMatrix_hermitian)
        (ofHermitianHead (diagLinearChain 2)))]
  match prepare shearQRaw FlowRequest.default with
  | .success _ _ _ _ _ _ _ _ inv =>
      assertTrue s!"20b-a2-maslov-2d-coupled-shear: crossingFlow={inv.signedFlow} maslov={m2DShear}"
        (inv.signedFlow == m2DShear)
      Purelib.System.IO.println
        s!"PASS [20b-a2-maslov-2d-coupled-shear]: maslovIndex={m2DShear} crossingFlow={inv.signedFlow}"
  | _ => throw (IO.userError "FAIL [20b-a2-maslov-2d-coupled-shear]: crossingForm prepare failed")

  let mU1 := closedMaslovIndex maslovU1ClosedLoop maslovU1ClosedLoop_closed
  assertTrue s!"20c-a2-maslov-u1-closed-loop: idx={mU1} expected=1" (mU1 == 1)
  Purelib.System.IO.println s!"PASS [20c-a2-maslov-u1-closed-loop]: closedMaslovIndex={mU1}"

  let mU2 := closedMaslovIndex maslovU2ClosedLoop maslovU2ClosedLoop_closed
  assertTrue s!"20d-a2-maslov-u2-closed-loop: idx={mU2} expected=2" (mU2 == 2)
  Purelib.System.IO.println s!"PASS [20d-a2-maslov-u2-closed-loop]: closedMaslovIndex={mU2}"

  match prepare [maslovHomotopyRawPiece 0] FlowRequest.default,
      prepare [maslovHomotopyRawPiece 1] FlowRequest.default with
  | .success _ _ _ _ _ _ _ _ inv0, .success _ _ _ _ _ _ _ _ inv1 =>
      assertTrue s!"20e-a2-maslov-homotopy-slices: flow0={inv0.signedFlow} flow1={inv1.signedFlow}"
        (inv0.signedFlow == 2 && inv1.signedFlow == 2)
      Purelib.System.IO.println
        s!"PASS [20e-a2-maslov-homotopy-slices]: u=0 flow={inv0.signedFlow} u=1 flow={inv1.signedFlow}"
  | _, _ => throw (IO.userError "FAIL [20e-a2-maslov-homotopy-slices]: prepare failed")

  let mHoriz := maslovIndex (maslov1DRotationPath.applySymplectic (SymplecticBlock.jMatrix 1))
    1 1 (by decide) (by decide)
    (fun v => by
      have h : (maslov1DRotationPath.applySymplectic (SymplecticBlock.jMatrix 1)).startX =
          maslov1DRotationPath.startX := by
        clear v; apply Purelib.LinearAlgebra.Matrix.matrix_ext; decide +kernel
      rw [h]; exact maslov1DRotation_startGap v)
    (fun v => by
      have h : (maslov1DRotationPath.applySymplectic (SymplecticBlock.jMatrix 1)).stopX =
          maslov1DRotationPath.startX := by
        clear v; apply Purelib.LinearAlgebra.Matrix.matrix_ext; decide +kernel
      rw [h]; exact maslov1DRotation_startGap v)
  assertTrue s!"20f-a2-maslov-rel-horizontal: idx={mHoriz} expected=0" (mHoriz == 0)
  Purelib.System.IO.println s!"PASS [20f-a2-maslov-rel-horizontal]: maslovIndex(J * rot)={mHoriz}"

  -- 21. B2 matrix Laurent–Toeplitz coupled recurrence, direct-sum, unimodular, and direct suspension regressions
  let recDiag := diagZInvRecurrence
  let compDiag := MatrixComparison.ofBlockRecurrence recDiag
  assertTrue s!"21a-b2-diag-z-zinv: ker={recDiag.kernelDim} coker={recDiag.cokerDim}"
    (recDiag.kernelDim == 1 && recDiag.cokerDim == 1 && recDiag.index == 0 && compDiag.detWinding == 0)
  let compDiagAuto := MatrixComparison.prepare diagZInvSymbol recDiag.detPolyCertificate
  assertTrue s!"21a-b2-diag-z-zinv-auto: idx={compDiagAuto.index} detW={compDiagAuto.detWinding}"
    (compDiagAuto.index == 0 && compDiagAuto.detWinding == 0)
  Purelib.System.IO.println
    s!"PASS [21a-b2-diag-z-zinv]: ker={recDiag.kernelDim} coker={recDiag.cokerDim} idx={recDiag.index}"

  let recCoup := coupledSingularEndRecurrence
  let compCoup := MatrixComparison.ofBlockRecurrence recCoup
  assertTrue s!"21b-b2-coupled-singular-ends: ker={recCoup.kernelDim} coker={recCoup.cokerDim}"
    (recCoup.kernelDim == 0 && recCoup.cokerDim == 0 && recCoup.index == 0 && compCoup.detWinding == 0)
  let compCoupAuto := MatrixComparison.prepare coupledSingularEndSymbol recCoup.detPolyCertificate
  assertTrue s!"21b-b2-coupled-auto: idx={compCoupAuto.index} detW={compCoupAuto.detWinding}"
    (compCoupAuto.index == 0 && compCoupAuto.detWinding == 0)
  Purelib.System.IO.println
    s!"PASS [21b-b2-coupled-singular-ends]: ker={recCoup.kernelDim} coker={recCoup.cokerDim} idx={recCoup.index}"

  let recRep := coupledRepeatedRootRecurrence
  let compRep := MatrixComparison.ofBlockRecurrence recRep
  assertTrue s!"21c-b2-coupled-repeated-root: ker={recRep.kernelDim} coker={recRep.cokerDim} idx={recRep.index}"
    (recRep.kernelDim == 0 && recRep.cokerDim == 1 && recRep.index == -1 && compRep.detWinding == 1)
  let compRepAdj := compRep.adjoint
  assertTrue s!"21c-b2-adjoint-negation: adjIdx={compRepAdj.index} expected=1" (compRepAdj.index == 1)
  let compRepSum := compRep.directSum compCoup
  assertTrue s!"21c-b2-direct-sum-additivity: sumIdx={compRepSum.index} expected=-1" (compRepSum.index == -1)
  Purelib.System.IO.println
    s!"PASS [21c-b2-coupled-repeated]: ker={recRep.kernelDim} coker={recRep.cokerDim} idx={recRep.index}"

  let compU := shearUnimodularComparison
  let compURep := compU.mul compRep
  assertTrue s!"21d-b2-unimodular-left-invariance: uIdx={compU.index} uRepIdx={compURep.index}"
    (compU.index == 0 && compURep.index == -1)
  Purelib.System.IO.println
    s!"PASS [21d-b2-unimodular-left-invariance]: idx(U)={compU.index} idx(U*F)={compURep.index}"

  match prepare nondiagonalShiftPath FlowRequest.default with
  | .success _ _ _ _ _ _ _ _ inv =>
      let dModel := DirectSuspensionModel.prepareOfInventory inv
      assertTrue s!"21e-b2-direct-bridge-coupled: idx={dModel.boundaryIndex} flow={inv.signedFlow}"
        (dModel.boundaryIndex == -inv.signedFlow && dModel.boundaryIndex == -1 && dModel.detWinding == 1)
      Purelib.System.IO.println
        s!"PASS [21e-b2-direct-bridge-coupled]: directIndex={dModel.boundaryIndex} flow={inv.signedFlow}"
  | _ => throw (IO.userError "FAIL [21e-b2-direct-bridge-coupled]: prepare failed")

  match prepareIsolated oddOrder3UpPath FlowRequest.default with
  | .success _ _ _ _ _ _ _ _ inv =>
      let dModel := DirectSuspensionModel.prepareOfIsolatedInventory inv
      assertTrue s!"21f-b2-direct-bridge-isolated-odd: idx={dModel.boundaryIndex} flow={inv.signedFlow}"
        (dModel.boundaryIndex == -inv.signedFlow && dModel.boundaryIndex == -1 && dModel.detWinding == 1)
      Purelib.System.IO.println
        s!"PASS [21f-b2-direct-bridge-isolated-odd]: directIndex={dModel.boundaryIndex} flow={inv.signedFlow}"
  | _ => throw (IO.userError "FAIL [21f-b2-direct-bridge-isolated-odd]: prepareIsolated failed")

  match prepareIsolated evenOrder2Path FlowRequest.default with
  | .success _ _ _ _ _ _ _ _ inv =>
      let dModel := DirectSuspensionModel.prepareOfIsolatedInventory inv
      assertTrue s!"21g-b2-direct-bridge-isolated-even: idx={dModel.boundaryIndex} flow={inv.signedFlow}"
        (dModel.boundaryIndex == -inv.signedFlow && dModel.boundaryIndex == 0 && dModel.detWinding == 0)
      Purelib.System.IO.println
        s!"PASS [21g-b2-direct-bridge-isolated-even]: directIndex={dModel.boundaryIndex} flow={inv.signedFlow}"
  | _ => throw (IO.userError "FAIL [21g-b2-direct-bridge-isolated-even]: prepareIsolated failed")

  -- 22. B3 constructive 1D bulk–boundary correspondence (SSH trivial/topological, coupled 2×2 NNN, phase transition)
  let rTriv := sshTrivialRecurrence
  assertTrue s!"22a-b3-ssh-trivial: A={rTriv.sublatticeAEdgeDim} B={rTriv.sublatticeBEdgeDim} w={rTriv.bulkWinding}"
    (rTriv.sublatticeAEdgeDim == 0 && rTriv.sublatticeBEdgeDim == 0 &&
     rTriv.bulkWinding == 0 && rTriv.model.chiralEdgeIndex == 0)
  Purelib.System.IO.println
    s!"PASS [22a-b3-ssh-trivial]: kerA={rTriv.sublatticeAEdgeDim} kerB={rTriv.sublatticeBEdgeDim} w={rTriv.bulkWinding}"

  let rTopo := sshTopologicalRecurrence
  let mTopoAdj : ChiralBlochModel (sshSymbol ((1 : Rational) / 2) 1).adjointSymbol :=
    ⟨rTopo.model.comparison.adjoint⟩
  assertTrue s!"22b-b3-ssh-topological: A={rTopo.sublatticeAEdgeDim} B={rTopo.sublatticeBEdgeDim} w={rTopo.bulkWinding}"
    (rTopo.sublatticeAEdgeDim == 1 && rTopo.sublatticeBEdgeDim == 0 &&
     rTopo.bulkWinding == -1 && rTopo.model.chiralEdgeIndex == 1 && mTopoAdj.chiralEdgeIndex == -1)
  Purelib.System.IO.println
    s!"PASS [22b-b3-ssh-topological]: A={rTopo.sublatticeAEdgeDim} B={rTopo.sublatticeBEdgeDim} w={rTopo.bulkWinding}"

  let rNnn := coupledNnnRecurrence
  let mNnnAdj : ChiralBlochModel coupledNnnSymbol.adjointSymbol := ⟨rNnn.model.comparison.adjoint⟩
  assertTrue s!"22c-b3-coupled-2x2-nnn: A={rNnn.sublatticeAEdgeDim} B={rNnn.sublatticeBEdgeDim} w={rNnn.bulkWinding}"
    (rNnn.sublatticeAEdgeDim == 2 && rNnn.sublatticeBEdgeDim == 0 &&
     rNnn.bulkWinding == -2 && rNnn.model.chiralEdgeIndex == 2 && mNnnAdj.chiralEdgeIndex == -2)
  Purelib.System.IO.println
    s!"PASS [22c-b3-coupled-2x2-nnn]: A={rNnn.sublatticeAEdgeDim} B={rNnn.sublatticeBEdgeDim} w={rNnn.bulkWinding}"

  match Purelib.Polynomial.Laurent.Crossing.prepare sshPhaseTransitionPath CrossingRequest.default with
  | .success initEp termEp inv =>
      let eInit := initEp.ledger.index
      let eTerm := termEp.ledger.index
      let jump := inv.signedCrossings
      assertTrue s!"22d-b3-ssh-phase-transition: init={eInit} term={eTerm} jump={jump}"
        (eInit == 1 && eTerm == 0 && jump == -1 && eTerm - eInit == jump)
      Purelib.System.IO.println
        s!"PASS [22d-b3-ssh-phase-transition]: edgeIdx {eInit} -> {eTerm}, jump={jump}, events={inv.eventCount}"
  | _ => throw (IO.userError "FAIL [22d-b3-ssh-phase-transition]: Laurent.Crossing.prepare failed")

  Purelib.System.IO.println "ALL SPECTRAL FLOW AND LAURENT CROSSING REGRESSION SUITES PASSED."
