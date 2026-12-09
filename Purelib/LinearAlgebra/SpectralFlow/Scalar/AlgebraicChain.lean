module

public import Purelib.LinearAlgebra.SpectralFlow.Scalar.BoundaryAlgebraic
public import Purelib.LinearAlgebra.SpectralFlow.Scalar.Join
import Purelib.Tactic.QuotientFreeOmega

/-! Complete scalar algebraic spectral flow on Hermitian pieces and finite chains. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Scalar

open Purelib.Data.Rat
open Sign.Basic (sign)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.Polynomial.Dense.Basic.DensePolynomial (isZero_false_of_eval_ne)
open Purelib.Polynomial.Dense.Rational
open Roots
open FactorAt (negativeInertia)

/-- Compute the full interior inventory and both boundary factors of a nonzero scalar piece. -/
def pieceAlgebraicInventory (piece : RawPiece 1) (ordered : piece.start < piece.stop)
    (nz : (polynomial piece).isZero = false) :
    FullAlgebraicInventory (polynomial piece) ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩ :=
  fullAlgebraicInventory (polynomial piece) nz _

/-- Exact flow including both endpoint contacts, with arbitrary algebraic roots in the interior. -/
theorem piece_algebraic_flow_with_endpoints_eq (piece : RawPiece 1) (h : CoefficientHermitian piece)
    (ordered : piece.start < piece.stop) (nz : (polynomial piece).isZero = false) :
    let inv := pieceAlgebraicInventory piece ordered nz
    inv.boundary.lowerFactor.initialJump + inv.interiorTotal + inv.boundary.upperFactor.terminalJump =
      ((piece.prepareAt h piece.start).diagonalization.signCounts.negative : Int) -
        ((piece.prepareAt h piece.stop).diagonalization.signCounts.negative : Int) := by
  rw [negative_eq, negative_eq]
  exact (pieceAlgebraicInventory piece ordered nz).total_with_endpoints_eq

/-- With regular endpoints the full interior inventory alone gives the matrix inertia drop. -/
theorem piece_algebraic_flow_eq (piece : RawPiece 1) (h : CoefficientHermitian piece)
    (ordered : piece.start < piece.stop) (lo : (polynomial piece).eval piece.start ≠ 0)
    (hi : (polynomial piece).eval piece.stop ≠ 0) :
    (pieceAlgebraicInventory piece ordered (isZero_false_of_eval_ne lo)).interiorTotal =
      ((piece.prepareAt h piece.start).diagonalization.signCounts.negative : Int) -
        ((piece.prepareAt h piece.stop).diagonalization.signCounts.negative : Int) := by
  let inv := pieceAlgebraicInventory piece ordered (isZero_false_of_eval_ne lo)
  rw [inv.interiorTotal_eq, (inv.boundary.lowerFactor.signs_of_regular lo).2,
    (inv.boundary.upperFactor.signs_of_regular hi).1, negative_eq, negative_eq]

/-- The single join accounts for both one-sided inertias, including unequal orders and unequal join values. -/
theorem joined_algebraic_flow_with_endpoints_eq (left right : RawPiece 1)
    (lh : CoefficientHermitian left) (rh : CoefficientHermitian right)
    (ordL : left.start < left.stop) (ordR : right.start < right.stop) (joined : left.stop = right.start)
    (pn : (polynomial left).isZero = false) (qn : (polynomial right).isZero = false) :
    let invL := pieceAlgebraicInventory left ordL pn
    let invR := pieceAlgebraicInventory right ordR qn
    let j := joinAt (polynomial left) (polynomial right) pn qn left.stop
    invL.boundary.lowerFactor.initialJump + invL.interiorTotal + j.jump + invR.interiorTotal +
      invR.boundary.upperFactor.terminalJump =
      ((left.prepareAt lh left.start).diagonalization.signCounts.negative : Int) -
        ((right.prepareAt rh right.stop).diagonalization.signCounts.negative : Int) := by
  intro invL invR j
  have incoming := (invL.boundary.upperFactor.signs_eq (factorAt _ pn left.stop)).1
  have outgoing := (invR.boundary.lowerFactor.signs_eq (factorAt _ qn right.start)).2
  have middle : j.jump = negativeInertia invL.boundary.upperFactor.leftSign -
      negativeInertia invR.boundary.lowerFactor.rightSign := by
    rw [incoming, outgoing, show j.jump = _ from joinAt_jump _ _ pn qn left.stop]
    exact congrArg (fun t => negativeInertia (factorAt _ pn left.stop).leftSign -
      negativeInertia (factorAt _ qn t).rightSign) joined
  rw [middle, invL.interiorTotal_eq, invR.interiorTotal_eq, negative_eq, negative_eq]
  unfold FactorAt.initialJump FactorAt.terminalJump
  dsimp only
  omega0

/-- With regular outer endpoints, the two algebraic interior sums and single join give the matrix inertia drop. -/
theorem joined_algebraic_flow_eq (left right : RawPiece 1)
    (lh : CoefficientHermitian left) (rh : CoefficientHermitian right)
    (ordL : left.start < left.stop) (ordR : right.start < right.stop) (joined : left.stop = right.start)
    (lo : (polynomial left).eval left.start ≠ 0) (hi : (polynomial right).eval right.stop ≠ 0) :
    let pn := isZero_false_of_eval_ne lo
    let qn := isZero_false_of_eval_ne hi
    let invL := pieceAlgebraicInventory left ordL pn
    let invR := pieceAlgebraicInventory right ordR qn
    let j := joinAt (polynomial left) (polynomial right) pn qn left.stop
    invL.interiorTotal + j.jump + invR.interiorTotal =
      ((left.prepareAt lh left.start).diagonalization.signCounts.negative : Int) -
        ((right.prepareAt rh right.stop).diagonalization.signCounts.negative : Int) := by
  intro pn qn invL invR j
  have full := joined_algebraic_flow_with_endpoints_eq left right lh rh ordL ordR joined pn qn
  change invL.boundary.lowerFactor.initialJump + invL.interiorTotal + j.jump + invR.interiorTotal +
    invR.boundary.upperFactor.terminalJump = _ at full
  rw [(invL.boundary.lowerFactor.endpoint_jumps_of_regular lo).1,
    (invR.boundary.upperFactor.endpoint_jumps_of_regular hi).2, Int.zero_add, Int.add_zero] at full
  exact full

set_option genInjectivity false in
/-- Cached inward inertias and the sum of all event and join jumps between them. -/
private structure Reading (a b : Int) where
  enter : Int
  leave : Int
  jumps : Int
  enter_eq : enter = a
  leave_eq : leave = b
  telescopes : jumps = enter - leave

private abbrev startInertia (p : RawPiece 1) (nz : (polynomial p).isZero = false) :=
  negativeInertia (factorAt (polynomial p) nz p.start).rightSign

private abbrev stopInertia (p : RawPiece 1) (nz : (polynomial p).isZero = false) :=
  negativeInertia (factorAt (polynomial p) nz p.stop).leftSign

private def pieceReading (p : RawPiece 1) (h : p.start < p.stop) (nz : (polynomial p).isZero = false) :
    Reading (startInertia p nz) (stopInertia p nz) :=
  let inv := pieceAlgebraicInventory p h nz
  ⟨_, _, inv.interiorTotal, congrArg negativeInertia (inv.boundary.lowerFactor.signs_eq (factorAt _ nz p.start)).2,
    congrArg negativeInertia (inv.boundary.upperFactor.signs_eq (factorAt _ nz p.stop)).1, inv.interiorTotal_eq⟩

private def Reading.join {a b c d : Int} (l : Reading a b) (r : Reading c d) : Reading a d :=
  ⟨l.enter, r.leave, l.jumps + (l.leave - r.enter) + r.jumps, l.enter_eq, r.leave_eq,
    by rw [l.telescopes, r.telescopes]; omega0⟩

private def chainReading : {head : RawPiece 1} → {tail : List (RawPiece 1)} → (chain : Chain (head :: tail)) →
    (nz : ∀ p ∈ head :: tail, (polynomial p).isZero = false) →
    Reading (startInertia head (nz _ (.head _))) (stopInertia chain.lastPiece (nz _ (chain_last_mem chain)))
  | p, [], .single h _, nz => pieceReading p h (nz _ (.head _))
  | p, _ :: _, .cons h _ _ _ rest, nz =>
    (pieceReading p h (nz _ (.head _))).join (chainReading rest (fun q m => nz q (.tail _ m)))

/-- Sum actual algebraic-event jumps on each piece, charging each intermediate join exactly once. -/
def chainAlgebraicTotal : {pieces : List (RawPiece 1)} → (chain : Chain pieces) →
    (∀ p ∈ pieces, (polynomial p).isZero = false) → Int
  | [], chain, _ => nomatch chain
  | _ :: _, chain, nz => (chainReading chain nz).jumps

/-- On a single piece, `chainAlgebraicTotal` equals the piece's full algebraic interior sum. -/
theorem chainAlgebraicTotal_single {p : RawPiece 1} (ord : p.start < p.stop) (h : CoefficientHermitian p)
    (nz : ∀ q ∈ [p], (polynomial q).isZero = false) :
    chainAlgebraicTotal (.single ord h) nz =
      (pieceAlgebraicInventory p ord (nz p (.head _))).interiorTotal := by
  rfl

/-- On a multi-piece chain, `chainAlgebraicTotal` decomposes into head interior sum, join jump, and tail sum. -/
theorem chainAlgebraicTotal_cons {p q : RawPiece 1} {tail : List (RawPiece 1)}
    (ord : p.start < p.stop) (h : CoefficientHermitian p) (joined : p.stop = q.start)
    (same : ∀ i j, p.eval p.stop i j = q.eval q.start i j) (rest : Chain (q :: tail))
    (nz : ∀ a ∈ p :: q :: tail, (polynomial a).isZero = false) :
    let pn := nz p (.head _)
    let qn := nz q (.tail p (.head _))
    chainAlgebraicTotal (.cons ord h joined same rest) nz =
      (pieceAlgebraicInventory p ord pn).interiorTotal +
        (joinAt (polynomial p) (polynomial q) pn qn p.stop).jump +
        chainAlgebraicTotal rest (fun a m => nz a (.tail p m)) := by
  intro pn qn
  change (pieceReading p ord pn).jumps +
      ((pieceReading p ord pn).leave - (chainReading rest (fun a m => nz a (.tail p m))).enter) +
      (chainReading rest (fun a m => nz a (.tail p m))).jumps = _
  rw [(pieceReading p ord pn).leave_eq, (chainReading rest (fun a m => nz a (.tail p m))).enter_eq,
    joinAt_jump]
  exact congrArg (fun t => (pieceAlgebraicInventory p ord pn).interiorTotal +
    (negativeInertia (factorAt (polynomial p) pn p.stop).leftSign -
      negativeInertia (factorAt (polynomial q) qn t).rightSign) +
    chainAlgebraicTotal rest (fun a m => nz a (.tail p m))) joined.symm

/-- The full finite-chain sum with both outer half-jumps gives the original matrix inertia drop. -/
theorem chain_algebraic_flow_with_endpoints_eq {head : RawPiece 1} {tail : List (RawPiece 1)}
    (chain : Chain (head :: tail)) (nz : ∀ p ∈ head :: tail, (polynomial p).isZero = false) :
    (factorAt (polynomial head) (nz head (.head _)) head.start).initialJump + chainAlgebraicTotal chain nz +
      (factorAt (polynomial chain.lastPiece) (nz chain.lastPiece (chain_last_mem chain))
        chain.lastPiece.stop).terminalJump =
      ((chain.prepareStart.diagonalization.signCounts.negative : Int) -
       (chain.prepareEnd.diagonalization.signCounts.negative : Int)) := by
  let reading := chainReading chain nz
  have total : chainAlgebraicTotal chain nz = _ := reading.telescopes
  rw [total, reading.enter_eq, reading.leave_eq, Chain.prepareStart, Chain.prepareEnd, negative_eq, negative_eq]
  unfold FactorAt.initialJump FactorAt.terminalJump startInertia stopInertia
  omega0

/-- Regular outer endpoints leave just the sum of the interior events and the intermediate joins. -/
theorem chain_algebraic_flow_eq {head : RawPiece 1} {tail : List (RawPiece 1)}
    (chain : Chain (head :: tail)) (nz : ∀ p ∈ head :: tail, (polynomial p).isZero = false)
    (lo : (polynomial head).eval head.start ≠ 0) (hi : (polynomial chain.lastPiece).eval chain.lastPiece.stop ≠ 0) :
    chainAlgebraicTotal chain nz = ((chain.prepareStart.diagonalization.signCounts.negative : Int) -
      (chain.prepareEnd.diagonalization.signCounts.negative : Int)) := by
  have h := chain_algebraic_flow_with_endpoints_eq chain nz
  rwa [((factorAt _ _ _).endpoint_jumps_of_regular lo).1, ((factorAt _ _ _).endpoint_jumps_of_regular hi).2,
    Int.zero_add, Int.add_zero] at h

/-- The rational and full algebraic sums agree whenever each rational-deflated residual keeps its interior sign. -/
theorem chainAlgebraicTotal_eq_chainTotal {head : RawPiece 1} {tail : List (RawPiece 1)}
    (chain : Chain (head :: tail)) (nz : ∀ p ∈ head :: tail, (polynomial p).isZero = false)
    (constant : ∀ p (m : p ∈ head :: tail),
      let bounds : Interval.Bounds := ⟨p.start, p.stop, (chain_mem_ordered chain m).le⟩
      let residual := (remove (polynomial p) (nz p m) (RootCandidates.ordered (polynomial p) bounds)).1
      ∀ x y, p.start < x → x < p.stop → p.start < y → y < p.stop →
        sign (residual.eval x) = sign (residual.eval y)) : chainAlgebraicTotal chain nz = chainTotal chain nz := by
  have algebraic := chain_algebraic_flow_with_endpoints_eq chain nz
  have rational := chain_flow_with_endpoints_eq_of_constant_sign chain nz constant
  omega0

end Purelib.LinearAlgebra.SpectralFlow.Scalar

end
