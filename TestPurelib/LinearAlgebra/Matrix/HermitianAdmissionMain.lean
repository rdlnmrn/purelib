module

import TestPurelib.LinearAlgebra.SpectralFlow.SturmMesh
import TestPurelib.LinearAlgebra.SpectralFlow.AlgebraicMatrix

import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Inventory
import TestPurelib.LinearAlgebra.Matrix.RootCellCheck

import TestPurelib.LinearAlgebra.Matrix.HermitianAdmission.Harness
import TestPurelib.LinearAlgebra.Matrix.HermitianAdmission.Run
import TestPurelib.LinearAlgebra.Matrix.HermitianAdmission.Spectrum
import TestPurelib.LinearAlgebra.Matrix.HermitianAdmission.Counts
import TestPurelib.LinearAlgebra.Matrix.HermitianAdmission.Fibre
import TestPurelib.LinearAlgebra.Matrix.HermitianAdmission.Boundary
import TestPurelib.LinearAlgebra.Matrix.HermitianAdmission.Moving

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational.Geometric
open Purelib.LinearAlgebra.Matrix (matrixOfFn)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Polynomial
open Purelib.Polynomial.Clearance.Box.Boundary.Basic (BoundaryClearance)
open Purelib.RootIsolation
open Purelib.RootIsolation.Multiplicity
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.SpectralFlow.Clusters
open Purelib.Riemann.RootContinuation.CoherentRoot
open TestPurelib.LinearAlgebra.Matrix

universe u
open TestPurelib.LinearAlgebra.Matrix.HermitianAdmission

private def checkNondiagonalEvent (checkCandidate : Bool := false) (checkSource : Bool := false)
    (checkEvaluation : Bool := false) (checkResidual : Bool := false)
    (checkIndexedResidual : Bool := false) (checkExactCandidate : Bool := false) : IO Unit := do
  let piece : RawPiece 2 := ⟨1, 2, matrixOfFn fun row column =>
    if row = 0 ∧ column = 0 then ⟨[1, 0, -1]⟩ else ⟨[1]⟩⟩
  let inventory := PieceDeterminantInventory.prepare piece
  match observed : inventory.isolation.result with
  | .zero _ => throw (IO.userError "nondiagonal determinant isolation returned zero")
  | .constant _ _ => throw (IO.userError "nondiagonal determinant isolation returned constant")
  | .positive _ factors _ _ =>
    match checkChain [piece] with
    | .error _ => throw (IO.userError "nondiagonal event chain validation failed")
    | .ok chain =>
      match RootIndex.enumerate factors with
      | [negative, positive] =>
        unless negative.factor.val == 0 && negative.root.val == 0 &&
            positive.factor.val == 0 && positive.root.val == 1 do
          throw (IO.userError "nondiagonal event lost its original factor index")
        RootCellCheck.checkTrackedDeflation piece inventory observed positive chain
        RootCellCheck.checkTrackedQuadratic piece inventory observed positive chain
          checkCandidate checkSource checkEvaluation checkResidual checkIndexedResidual checkExactCandidate
      | _ => throw (IO.userError "unexpected nondiagonal determinant root inventory")

/-- Check whether an original higher-factor root's initial box lies in the piece. -/
private def initialRootInPiece (piece : RawPiece 2) (inventory : PieceDeterminantInventory piece)
    {preprocessing : Dense.Gaussian.Squarefree.Decomposition.Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation
        (Dense.Gaussian.Squarefree.Part.Factor.toPart left.factor)
        (Dense.Gaussian.Squarefree.Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (wanted : RootIndex factors) : Bool :=
  let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
  match branch : (factors.get wanted.factor).result with
  | .linear _ _ => false
  | .higher boxes degree =>
    let root := FactorRootCaches.higherRoot (roots.get wanted.factor) boxes degree branch wanted.root
    decide (piece.start ≤ (root.stateAt 0).box.xLower ∧ (root.stateAt 0).box.xUpper ≤ piece.stop)

/-- Exercise the computed linear residual root at an irrational determinant event. -/
private def checkLinearEventResidual (reobserve : Bool := false) (requested : Bool := false)
    (requestedSample : Bool := true) : IO Unit := do
  let piece : RawPiece 2 := ⟨1, 2, matrixOfFn fun row column =>
    if row = column then if row.val = 0 then ⟨[1, 0, -2]⟩ else ⟨[1, 0]⟩ else ⟨[]⟩⟩
  let inventory := PieceDeterminantInventory.prepare piece
  match observed : inventory.isolation.result with
  | .zero _ => throw (IO.userError "linear residual determinant isolation returned zero")
  | .constant _ _ => throw (IO.userError "linear residual determinant isolation returned constant")
  | .positive _ factors _ _ =>
    match checkChain [piece] with
    | .error _ => throw (IO.userError "linear residual path validation failed")
    | .ok chain =>
      match (RootIndex.enumerate factors).find? (initialRootInPiece piece inventory observed) with
      | none => throw (IO.userError "no original determinant root box fits the piece")
      | some wanted =>
        RootCellCheck.checkTrackedQuadratic piece inventory observed wanted chain
          false false false false false false true false reobserve requested requestedSample

/-- Classify candidate roots from both conjugate events of a nondiagonal path. -/
private def checkConjugateCandidateInventory (bounded : Bool := false) (refine : Bool := false)
    (phase : Bool := false) (complete : Bool := false) : IO Unit := do
  let piece : RawPiece 2 := ⟨0, 1, matrixOfFn fun row column =>
    if row = column then if row.val = 0 then ⟨[1, 0]⟩ else ⟨[2, 0]⟩ else ⟨[1]⟩⟩
  let inventory := PieceDeterminantInventory.prepare piece
  match observed : inventory.isolation.result with
  | .zero _ => throw (IO.userError "conjugate event determinant isolation returned zero")
  | .constant _ _ => throw (IO.userError "conjugate event determinant isolation returned constant")
  | .positive _ factors _ _ =>
    match checkChain [piece] with
    | .error _ => throw (IO.userError "conjugate event path validation failed")
    | .ok _ =>
      match RootIndex.enumerate factors with
      | [negative, positive] =>
        unless negative.factor.val == 0 && negative.root.val == 0 &&
            positive.factor.val == 0 && positive.root.val == 1 do
          throw (IO.userError "conjugate event lost its original factor index")
        RootCellCheck.checkConjugateCandidates piece inventory observed positive bounded refine phase complete
      | _ => throw (IO.userError "unexpected conjugate event root inventory")

/-- Check two retained spectral indices at an actual repeated determinant event. -/
private def checkRepeatedEvent : IO Unit := do
  let piece : RawPiece 2 := ⟨1, 2, matrixOfFn fun row column =>
    if row = column then ⟨[1, 0, -2]⟩ else ⟨[]⟩⟩
  let inventory := PieceDeterminantInventory.prepare piece
  match observed : inventory.isolation.result with
  | .zero _ => throw (IO.userError "repeated determinant isolation returned zero")
  | .constant _ _ => throw (IO.userError "repeated determinant isolation returned constant")
  | .positive _ factors _ _ =>
    match checkChain [piece] with
    | .error _ => throw (IO.userError "repeated event chain validation failed")
    | .ok chain =>
      match RootIndex.enumerate factors with
      | [negative, positive] =>
        unless negative.factor.val == 0 && negative.root.val == 0 &&
            positive.factor.val == 0 && positive.root.val == 1 &&
            (factors.get positive.factor).occurrenceCount == 2 do
          throw (IO.userError "repeated event lost its original factor multiplicity or index")
        RootCellCheck.checkTrackedQuadratic piece inventory observed positive chain
          false false false false false false false true
        report "stage: repeated determinant factor retains multiplicity two"
      | _ => throw (IO.userError "unexpected repeated determinant root inventory")

/-- Check two trailing zero coefficients at an original three-dimensional algebraic event. -/
private def checkThreeEvent : IO Unit := do
  let piece : RawPiece 3 := ⟨1, 2, matrixOfFn fun row column =>
    if row = column then if row.val = 2 then ⟨[1]⟩ else ⟨[1, 0, -2]⟩ else ⟨[]⟩⟩
  let inventory := PieceDeterminantInventory.prepare piece
  match observed : inventory.isolation.result with
  | .zero _ => throw (IO.userError "three-dimensional determinant isolation returned zero")
  | .constant _ _ => throw (IO.userError "three-dimensional determinant isolation returned constant")
  | .positive _ factors _ _ =>
    match checkChain [piece] with
    | .error _ => throw (IO.userError "three-dimensional event chain validation failed")
    | .ok chain =>
      match RootIndex.enumerate factors with
      | [negative, positive] =>
        unless negative.factor.val == 0 && negative.root.val == 0 &&
            positive.factor.val == 0 && positive.root.val == 1 &&
            (factors.get positive.factor).occurrenceCount == 2 do
          throw (IO.userError "three-dimensional event lost its original factor multiplicity or index")
        RootCellCheck.checkTrackedZeros piece inventory observed positive chain 2
      | _ => throw (IO.userError "unexpected three-dimensional determinant root inventory")

/-- Run the fixed quadratic input through the staged admission diagnostic. -/
public def main (arguments : List String) : IO Unit := do
  let : BEq String := ⟨fun left right => @decide _ (String.decEq left right)⟩
  match arguments with
  | ["sturm-mesh"] =>
    TestPurelib.LinearAlgebra.SpectralFlow.SturmMesh.check
    TestPurelib.LinearAlgebra.SpectralFlow.AlgebraicMatrix.check
  | ["path-mesh"] => checkPathMesh
  | ["mesh"] => checkMesh
  | ["two-cell"] => checkTwoCells
  | ["indexed-site"] => checkIndexedSite
  | ["spectrum"] => checkSpectrum
  | ["nondiagonal-event"] => checkNondiagonalEvent
  | ["candidate-event"] => checkNondiagonalEvent true
  | ["candidate-source"] => checkNondiagonalEvent false true
  | ["candidate-residual"] => checkNondiagonalEvent false true false true
  | ["candidate-indexed-residual"] => checkNondiagonalEvent false true false false true
  | ["candidate-exact"] => checkNondiagonalEvent false true false false false true
  | ["linear-event-residual"] => checkLinearEventResidual
  | ["linear-event-reobserve"] => checkLinearEventResidual true
  | ["linear-event-request"] => checkLinearEventResidual false true
  | ["linear-event-payment"] => checkLinearEventResidual false true false
  | ["candidate-evaluation"] => checkNondiagonalEvent false true true
  | ["candidate-classification"] => checkConjugateCandidateInventory
  | ["candidate-attempt"] => checkConjugateCandidateInventory true
  | ["candidate-refine"] => checkConjugateCandidateInventory true true
  | ["candidate-complete"] => checkConjugateCandidateInventory true true false true
  | ["candidate-phase"] => checkConjugateCandidateInventory true false true
  | ["repeated-event"] => checkRepeatedEvent
  | ["three-event"] => checkThreeEvent
  | ["source-count"] => checkSourceCount
  | ["source-map"] => checkSourceMap
  | ["cell-count"] => checkCellCountExample
  | ["empty-cell-count"] => checkEmptyCellCount
  | ["cell-fibre"] => checkCellFibreExample
  | ["moving-cell"] => checkMovingCellCount
  | ["moving-corridor"] => checkMovingCorridor
  | ["residual"] => checkResidual
  | ["boundary"] => checkBoundary
  | ["moving"] => checkMovingCluster
  | [value, mode] =>
    if value == "2" && mode == "location" then run 2 true false false false false
    else if value == "2" && mode == "second" then run 2 false true false false false
    else if value == "2" && mode == "matrix" then run 2 false true true false false
    else if value == "2" && mode == "subdivided-root" then run 2 false true true true false
    else if value == "2" && mode == "paid-root" then run 2 false true true false true
    else throw (IO.userError "expected quadratic input 2 and a supported regression mode")
  | [value] =>
    if value == "2" then run 2 false false false false false
    else throw (IO.userError "expected quadratic input 2")
  | _ => throw (IO.userError "expected quadratic input 2")
