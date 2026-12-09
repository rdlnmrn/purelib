module

import Purelib.Examples.LinearAlgebra.SpectralFlow
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Chain

/-! Exact matrix jumps at irrational roots, including coupled tangencies and a singular join. -/

namespace TestPurelib.LinearAlgebra.SpectralFlow.AlgebraicMatrix

open Purelib.Examples.LinearAlgebra.SpectralFlow
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.SpectralFlow.Algebraic
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

local instance (priority := high) : BEq Int := ⟨fun a b => @decide _ (Int.decEq a b)⟩

private def checkEvents {n : Nat} (p : RawPiece n) (expected : List (Nat × Int)) : IO Unit := do
  match checkPiece p with
  | .valid ordered h =>
    if clear : (detPoly p).eval p.start ≠ 0 ∧ (detPoly p).eval p.stop ≠ 0 then
      let inv := matrixInventory p h ⟨⟨p.start, p.stop, ordered.le⟩, ordered⟩ clear.1 clear.2
      unless inv.events.map (fun e => (e.detOrder, e.jump)) == expected do
        throw (IO.userError "wrong matrix multiplicities or jumps")
      for e in inv.events do
        match e.bisect with
        | .exact .. => throw (IO.userError "irrational matrix event hit a rational midpoint")
        | .narrowed f .. =>
          unless f.detOrder == e.detOrder && f.jump == e.jump do
            throw (IO.userError "matrix event changed under bisection")
    else throw (IO.userError "singular matrix fixture endpoint")
  | _ => throw (IO.userError "invalid Hermitian matrix fixture")

/-- Check a two-piece path with one irrational event per piece and one upward crossing at their join. -/
private def checkJoinFlow : IO Unit := do
  let entries := polyDiag2 (polyQuad 1 0 (-2)) (polyLinear 1 0)
  let a : RawPiece 2 := ⟨-2, 0, entries⟩
  let b : RawPiece 2 := ⟨0, 2, entries⟩
  match checkChain [a, b], za : (detPoly a).isZero, zb : (detPoly b).isZero with
  | .ok (.cons oa ha joined same (.single ob hb)), false, false =>
    let chain := Chain.cons oa ha joined same (.single ob hb)
    let nz : ∀ p ∈ [a, b], (detPoly p).isZero = false := by
      intro p member
      cases member with
      | head => exact za
      | tail _ m =>
        cases m with
        | head => exact zb
        | tail _ m => cases m
    let left := fullMatrixInventory a ha oa za
    let right := fullMatrixInventory b hb ob zb
    let j : MatrixJoin left right := ⟨joined, same⟩
    unless (left.inventory.events.map MatrixEvent.jump == [-1]) &&
        (right.inventory.events.map MatrixEvent.jump == [1]) &&
        left.boundary.upperFactor.order == 1 && right.boundary.lowerFactor.order == 1 && j.jump == 1 &&
        chainMatrixTotal chain nz == 1 && chainMatrixEventCount chain nz == 3 do
      throw (IO.userError "singular matrix join or its adjacent irrational crossings were miscounted")
  | _, _, _ => throw (IO.userError "invalid matrix chain fixture")

/-- A negative interior direction reaching zero at both ends gives opposite nonzero endpoint contributions. -/
private def checkSingularEndpoints : IO Unit := do
  let p : RawPiece 2 := ⟨0, 1, polyDiag2 (polyQuad 1 (-1) 0) (polyConst 1)⟩
  match checkPiece p, z : (detPoly p).isZero with
  | .valid ordered h, false =>
    let c := Chain.single ordered h
    let nz : ∀ q ∈ [p], (detPoly q).isZero = false := by
      intro q mem
      cases mem with
      | head => exact z
      | tail _ m => cases m
    let inv := matrixChainInventory c nz
    unless c.prepareStart.diagonalization.signCounts.negative == 0 && inv.first.enter == 1 &&
        inv.events == 0 && inv.jumps == 0 && inv.last.leave == 1 &&
        c.prepareEnd.diagonalization.signCounts.negative == 0 do
      throw (IO.userError "wrong inward or endpoint inertia at a singular outer endpoint")
  | _, _ => throw (IO.userError "invalid singular endpoint fixture")

/-- Run the signed determinant inventory on simple, tangent, simultaneous, and joined matrix crossings. -/
public def check : IO Unit := do
  let p := polyQuad 1 0 (-2)
  checkEvents (⟨1, 2, polyDiag2 p (polyLinear 1 5)⟩ : RawPiece 2) [(1, 1)]
  let t := p * p
  let q := polyQuad 1 0 (-3)
  let mixed := DensePolynomial.scale (⟨0, 1⟩ : Canonical) t
  checkEvents (⟨1, 2, polyMat2 t mixed (-mixed) (t + q)⟩ : RawPiece 2) [(2, 0), (1, 1)]
  checkEvents (⟨1, 2, polyDiag3 p p (polyConst 1)⟩ : RawPiece 3) [(2, 2)]
  checkJoinFlow
  checkSingularEndpoints

end TestPurelib.LinearAlgebra.SpectralFlow.AlgebraicMatrix
