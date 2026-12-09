module

public import Purelib.LinearAlgebra.SpectralFlow.Scalar.Piece
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Chain
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Scalar inventories across adjacent pieces and arbitrary finite chains with singular joins. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Scalar

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.Polynomial.Dense.Basic.DensePolynomial (isZero_false_of_eval_ne)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Rational.Roots
open Purelib.RootIsolation.Sturm.Count.Basic (sturmRootCount2)
open FactorAt (negativeInertia)
open Purelib.Data.Rat.Sign.Basic (sign)

set_option genInjectivity false in
/-- The left and right orders at a single scalar join, each on its original polynomial. -/
structure Join (left right : CoordinatePolynomial) (r : Rational) where
  /-- The incoming factor at the join. -/
  incoming : FactorAt left r
  /-- The outgoing factor at the same coordinate. -/
  outgoing : FactorAt right r

constructive_injectivity Join

/-- Read the join's contribution once from the actual incoming and outgoing signs. -/
def Join.jump {p q : CoordinatePolynomial} {r : Rational} (j : Join p q r) : Int :=
  j.incoming.joinJump j.outgoing

/-- Compute both orders at a shared parameter without choosing a common order or common derivative. -/
def joinAt (p q : CoordinatePolynomial) (pn : p.isZero = false) (qn : q.isZero = false) (r : Rational) : Join p q r :=
  ⟨factorAt p pn r, factorAt q qn r⟩

/-- The computed join reads the original two factorizations at the shared coordinate. -/
theorem joinAt_jump (p q : CoordinatePolynomial) (pn : p.isZero = false) (qn : q.isZero = false) (r : Rational) :
    (joinAt p q pn qn r).jump =
      negativeInertia (factorAt p pn r).leftSign - negativeInertia (factorAt q qn r).rightSign := by
  unfold joinAt Join.jump FactorAt.joinJump
  rfl

/-- Both orders are positive exactly when both scalar values vanish at the shared coordinate. -/
theorem Join.orders_pos_iff {p q : CoordinatePolynomial} {r : Rational} (j : Join p q r) :
    (0 < j.incoming.order ∧ 0 < j.outgoing.order) ↔ p.eval r = 0 ∧ q.eval r = 0 :=
  and_congr j.incoming.order_pos_iff j.outgoing.order_pos_iff

private theorem Join.jump_through_values {p q : CoordinatePolynomial} {r : Rational} (j : Join p q r) :
    j.jump = j.incoming.terminalJump + (negativeInertia (sign (p.eval r)) - negativeInertia (sign (q.eval r))) +
      j.outgoing.initialJump := by
  unfold Join.jump FactorAt.joinJump FactorAt.terminalJump FactorAt.initialJump
  omega0

/-- The endpoint contributions combine exactly when the two values have the same negative inertia. -/
theorem Join.jump_eq_endpoint_sum_iff {p q : CoordinatePolynomial} {r : Rational} (j : Join p q r) :
    j.jump = j.incoming.terminalJump + j.outgoing.initialJump ↔
      negativeInertia (sign (p.eval r)) = negativeInertia (sign (q.eval r)) := by
  rw [j.jump_through_values]
  constructor <;> intro same <;> omega0

/-- Matching scalar values give the sum of the two endpoint contributions. -/
theorem Join.jump_eq_endpoint_sum {p q : CoordinatePolynomial} {r : Rational} (j : Join p q r)
    (same : p.eval r = q.eval r) : j.jump = j.incoming.terminalJump + j.outgoing.initialJump :=
  j.jump_eq_endpoint_sum_iff.mpr (congrArg (fun x => negativeInertia (sign x)) same)

/-- At two regular ends the jump is the difference of negative inertias, even for unequal values. -/
theorem Join.jump_eq_of_regular {p q : CoordinatePolynomial} {r : Rational} (j : Join p q r)
    (left : p.eval r ≠ 0) (right : q.eval r ≠ 0) :
    j.jump = negativeInertia (sign (p.eval r)) - negativeInertia (sign (q.eval r)) := by
  unfold Join.jump FactorAt.joinJump
  rw [(j.incoming.signs_of_regular left).1, (j.outgoing.signs_of_regular right).2]

/-- Matching regular values at the join contribute zero. -/
theorem Join.jump_of_regular {p q : CoordinatePolynomial} {r : Rational} (j : Join p q r)
    (same : p.eval r = q.eval r) (regular : p.eval r ≠ 0) : j.jump = 0 := by
  rw [j.jump_eq_of_regular regular (same ▸ regular), same, sub_self]

/-- On adjoining pieces, constant open-interior residual signs suffice for the full inertia change
with outer endpoint contributions (including algebraic tangencies and unequal join values). -/
theorem joined_flow_with_endpoints_eq_of_constant_sign (left right : RawPiece 1)
    (lh : CoefficientHermitian left) (rh : CoefficientHermitian right)
    (ordL : left.start < left.stop) (ordR : right.start < right.stop) (joined : left.stop = right.start)
    (pn : (polynomial left).isZero = false) (qn : (polynomial right).isZero = false)
    {s t : CoordinatePolynomial}
    (remL : Removal (polynomial left) (RootCandidates.ordered (polynomial left)
      ⟨left.start, left.stop, ordL.le⟩) s)
    (constL : ∀ x y, left.start < x → x < left.stop → left.start < y → y < left.stop →
      sign (s.eval x) = sign (s.eval y))
    (remR : Removal (polynomial right) (RootCandidates.ordered (polynomial right)
      ⟨right.start, right.stop, ordR.le⟩) t)
    (constR : ∀ x y, right.start < x → x < right.stop → right.start < y → y < right.stop →
      sign (t.eval x) = sign (t.eval y)) :
    let j := joinAt (polynomial left) (polynomial right) pn qn left.stop
    (factorAt _ pn left.start).initialJump +
      total (events (polynomial left) pn ⟨left.start, left.stop, ordL.le⟩) + j.jump +
      total (events (polynomial right) qn ⟨right.start, right.stop, ordR.le⟩) +
      (factorAt _ qn right.stop).terminalJump =
      ((left.prepareAt lh left.start).diagonalization.signCounts.negative : Int) -
        ((right.prepareAt rh right.stop).diagonalization.signCounts.negative : Int) := by
  intro j
  have first := flow_with_endpoints_eq_of_constant_sign left lh ordL pn remL constL
  have last := flow_with_endpoints_eq_of_constant_sign right rh ordR qn remR constR
  rw [negative_eq left lh left.stop] at first
  rw [negative_eq right rh right.start] at last
  have middle : j.jump = (factorAt _ pn left.stop).terminalJump +
      (negativeInertia (sign ((polynomial left).eval left.stop)) -
       negativeInertia (sign ((polynomial right).eval right.start))) + (factorAt _ qn right.start).initialJump := by
    rw [← joined]
    exact j.jump_through_values
  omega0

/-- The two interior sums, single join and outer endpoint contributions account for the full inertia change,
including singular outer endpoints and pieces with different values at the join. -/
theorem joined_flow_with_endpoints_eq (left right : RawPiece 1)
    (lh : CoefficientHermitian left) (rh : CoefficientHermitian right)
    (ordL : left.start < left.stop) (ordR : right.start < right.stop) (joined : left.stop = right.start)
    (pn : (polynomial left).isZero = false) (qn : (polynomial right).isZero = false)
    {s t : CoordinatePolynomial}
    (remL : Removal (polynomial left) (RootCandidates.ordered (polynomial left)
      ⟨left.start, left.stop, ordL.le⟩) s) (clearL : sturmRootCount2 s left.start left.stop = 0)
    (remR : Removal (polynomial right) (RootCandidates.ordered (polynomial right)
      ⟨right.start, right.stop, ordR.le⟩) t) (clearR : sturmRootCount2 t right.start right.stop = 0) :
    let j := joinAt (polynomial left) (polynomial right) pn qn left.stop
    (factorAt _ pn left.start).initialJump +
      total (events (polynomial left) pn ⟨left.start, left.stop, ordL.le⟩) + j.jump +
      total (events (polynomial right) qn ⟨right.start, right.stop, ordR.le⟩) +
      (factorAt _ qn right.stop).terminalJump =
      ((left.prepareAt lh left.start).diagonalization.signCounts.negative : Int) -
        ((right.prepareAt rh right.stop).diagonalization.signCounts.negative : Int) :=
  joined_flow_with_endpoints_eq_of_constant_sign left right lh rh ordL ordR joined pn qn
    remL (residual_sign_constant_of_sturm_zero pn ⟨⟨left.start, left.stop, ordL.le⟩, ordL⟩ remL clearL)
    remR (residual_sign_constant_of_sturm_zero qn ⟨⟨right.start, right.stop, ordR.le⟩, ordR⟩ remR clearR)

/-- On adjoining pieces with regular outer endpoints and constant open-interior residual signs, the two open sums
and single join telescope to the negative-inertia drop at the outer endpoints. -/
theorem joined_flow_eq_of_constant_sign (left right : RawPiece 1)
    (lh : CoefficientHermitian left) (rh : CoefficientHermitian right)
    (ordL : left.start < left.stop) (ordR : right.start < right.stop) (joined : left.stop = right.start)
    (lo : (polynomial left).eval left.start ≠ 0) (hi : (polynomial right).eval right.stop ≠ 0)
    {s t : CoordinatePolynomial}
    (remL : Removal (polynomial left) (RootCandidates.ordered (polynomial left)
      ⟨left.start, left.stop, ordL.le⟩) s)
    (constL : ∀ x y, left.start < x → x < left.stop → left.start < y → y < left.stop →
      sign (s.eval x) = sign (s.eval y))
    (remR : Removal (polynomial right) (RootCandidates.ordered (polynomial right)
      ⟨right.start, right.stop, ordR.le⟩) t)
    (constR : ∀ x y, right.start < x → x < right.stop → right.start < y → y < right.stop →
      sign (t.eval x) = sign (t.eval y)) :
    let pn := isZero_false_of_eval_ne lo
    let qn := isZero_false_of_eval_ne hi
    let j := joinAt (polynomial left) (polynomial right) pn qn left.stop
    total (events (polynomial left) pn ⟨left.start, left.stop, ordL.le⟩) + j.jump +
      total (events (polynomial right) qn ⟨right.start, right.stop, ordR.le⟩) =
      ((left.prepareAt lh left.start).diagonalization.signCounts.negative : Int) -
        ((right.prepareAt rh right.stop).diagonalization.signCounts.negative : Int) := by
  intro pn qn j
  have result := joined_flow_with_endpoints_eq_of_constant_sign left right lh rh ordL ordR joined pn qn
    remL constL remR constR
  change (factorAt _ pn left.start).initialJump + _ + j.jump + _ + (factorAt _ qn right.stop).terminalJump = _ at result
  rw [((factorAt _ pn _).endpoint_jumps_of_regular lo).1,
    ((factorAt _ qn _).endpoint_jumps_of_regular hi).2, Int.zero_add, Int.add_zero] at result
  exact result

/-- On adjoining pieces with complete residual counts the two open sums and the single join
telescope to the negative-inertia drop at the original outer endpoints. -/
theorem joined_flow_eq (left right : RawPiece 1) (lh : CoefficientHermitian left) (rh : CoefficientHermitian right)
    (ordL : left.start < left.stop) (ordR : right.start < right.stop) (joined : left.stop = right.start)
    (lo : (polynomial left).eval left.start ≠ 0) (hi : (polynomial right).eval right.stop ≠ 0)
    {s t : CoordinatePolynomial}
    (remL : Removal (polynomial left) (RootCandidates.ordered (polynomial left)
      ⟨left.start, left.stop, ordL.le⟩) s) (clearL : sturmRootCount2 s left.start left.stop = 0)
    (remR : Removal (polynomial right) (RootCandidates.ordered (polynomial right)
      ⟨right.start, right.stop, ordR.le⟩) t) (clearR : sturmRootCount2 t right.start right.stop = 0) :
    let pn := isZero_false_of_eval_ne lo
    let qn := isZero_false_of_eval_ne hi
    let j := joinAt (polynomial left) (polynomial right) pn qn left.stop
    total (events (polynomial left) pn ⟨left.start, left.stop, ordL.le⟩) + j.jump +
      total (events (polynomial right) qn ⟨right.start, right.stop, ordR.le⟩) =
      ((left.prepareAt lh left.start).diagonalization.signCounts.negative : Int) -
        ((right.prepareAt rh right.stop).diagonalization.signCounts.negative : Int) :=
  joined_flow_eq_of_constant_sign left right lh rh ordL ordR joined lo hi
    remL (residual_sign_constant_of_sturm_zero (isZero_false_of_eval_ne lo)
      ⟨⟨left.start, left.stop, ordL.le⟩, ordL⟩ remL clearL)
    remR (residual_sign_constant_of_sturm_zero (isZero_false_of_eval_ne hi)
      ⟨⟨right.start, right.stop, ordR.le⟩, ordR⟩ remR clearR)

/-- Sum of interior crossing jumps and single-counted intermediate join jumps across an arbitrary finite chain. -/
def chainTotal : {pieces : List (RawPiece 1)} → (chain : Chain pieces) →
    (∀ p ∈ pieces, (polynomial p).isZero = false) → Int
  | [_], .single ord _, nz =>
    total (events (polynomial _) (nz _ (.head _)) ⟨_, _, ord.le⟩)
  | piece :: next :: _, .cons ord _ _ _ rest, nz =>
    let pn := nz piece (.head _)
    let qn := nz next (.tail _ (.head _))
    total (events (polynomial piece) pn ⟨piece.start, piece.stop, ord.le⟩) +
      (joinAt (polynomial piece) (polynomial next) pn qn piece.stop).jump +
      chainTotal rest (fun p m => nz p (.tail _ m))

/-- The selected last piece of a checked chain is a member of the chain's piece list. -/
theorem chain_last_mem {pieces : List (RawPiece 1)} (chain : Chain pieces) :
    chain.lastPiece ∈ pieces := by
  induction chain with
  | single _ _ => exact .head _
  | cons _ _ _ _ _ ih => exact .tail _ ih

/-- Every piece belonging to a checked chain has strictly ordered endpoints. -/
theorem chain_mem_ordered {pieces : List (RawPiece 1)} (chain : Chain pieces)
    {p : RawPiece 1} (m : p ∈ pieces) : p.start < p.stop := by
  induction chain with
  | single ord _ =>
    cases m with
    | head => exact ord
    | tail _ impossible => cases impossible
  | cons ord _ _ _ _ ih =>
    cases m with
    | head => exact ord
    | tail _ restMem => exact ih restMem

/-- Across any finite scalar chain where each piece's rational-deflated residual has constant open-interior sign,
the outer endpoint jumps plus `chainTotal` equal the full negative-inertia drop from start to end. -/
theorem chain_flow_with_endpoints_eq_of_constant_sign :
    {head : RawPiece 1} → {tail : List (RawPiece 1)} →
    (chain : Chain (head :: tail)) →
    (nz : ∀ p ∈ head :: tail, (polynomial p).isZero = false) →
    (constant : ∀ p (m : p ∈ head :: tail),
      let bounds : Interval.Bounds := ⟨p.start, p.stop, (chain_mem_ordered chain m).le⟩
      let residual := (remove (polynomial p) (nz p m) (RootCandidates.ordered (polynomial p) bounds)).1
      ∀ x y, p.start < x → x < p.stop → p.start < y → y < p.stop →
        sign (residual.eval x) = sign (residual.eval y)) →
    (factorAt (polynomial head) (nz head (.head _)) head.start).initialJump +
      chainTotal chain nz +
      (factorAt (polynomial chain.lastPiece) (nz chain.lastPiece (chain_last_mem chain))
        chain.lastPiece.stop).terminalJump =
      ((chain.prepareStart.diagonalization.signCounts.negative : Int) -
        (chain.prepareEnd.diagonalization.signCounts.negative : Int))
  | head, [], .single ord herm, nz, constant => by
    let pn := nz head (.head _)
    let rem := remove (polynomial head) pn (RootCandidates.ordered (polynomial head) ⟨head.start, head.stop, ord.le⟩)
    exact flow_with_endpoints_eq_of_constant_sign head herm ord pn rem.2 (constant head (.head _))
  | head, next :: rest, .cons ord herm bounds _ tailChain, nz, constant => by
    let pn := nz head (.head _)
    let qn := nz next (.tail _ (.head _))
    let remHead := remove (polynomial head) pn
      (RootCandidates.ordered (polynomial head) ⟨head.start, head.stop, ord.le⟩)
    have first := flow_with_endpoints_eq_of_constant_sign head herm ord pn remHead.2 (constant head (.head _))
    have tailEq := chain_flow_with_endpoints_eq_of_constant_sign tailChain (fun p m => nz p (.tail _ m))
      (fun p m => constant p (.tail _ m))
    have joinEq : (joinAt (polynomial head) (polynomial next) pn qn head.stop).jump =
        (factorAt _ pn head.stop).terminalJump +
          (negativeInertia (sign ((polynomial head).eval head.stop)) -
            negativeInertia (sign ((polynomial next).eval next.start))) +
          (factorAt _ qn next.start).initialJump := by
      rw [← bounds]
      exact (joinAt (polynomial head) (polynomial next) pn qn head.stop).jump_through_values
    rw [negative_eq head herm head.stop] at first
    change _ = ((next.prepareAt tailChain.headHermitian next.start).diagonalization.signCounts.negative : Int) - _
      at tailEq
    rw [negative_eq next tailChain.headHermitian next.start] at tailEq
    change _ + (total _ + _ + chainTotal tailChain _) + _ = _
    change _ = ((head.prepareAt herm head.start).diagonalization.signCounts.negative : Int) -
      ((tailChain.prepareEnd.diagonalization.signCounts.negative : Int))
    dsimp only [Chain.lastPiece]
    omega0

/-- Across any finite scalar chain with regular outer endpoints and constant open-interior residual signs,
`chainTotal` directly equals the negative-inertia drop between the original outer endpoints. -/
theorem chain_flow_eq_of_constant_sign {head : RawPiece 1} {tail : List (RawPiece 1)}
    (chain : Chain (head :: tail))
    (nz : ∀ p ∈ head :: tail, (polynomial p).isZero = false)
    (lo : (polynomial head).eval head.start ≠ 0)
    (hi : (polynomial chain.lastPiece).eval chain.lastPiece.stop ≠ 0)
    (constant : ∀ p (m : p ∈ head :: tail),
      let bounds : Interval.Bounds := ⟨p.start, p.stop, (chain_mem_ordered chain m).le⟩
      let residual := (remove (polynomial p) (nz p m) (RootCandidates.ordered (polynomial p) bounds)).1
      ∀ x y, p.start < x → x < p.stop → p.start < y → y < p.stop →
        sign (residual.eval x) = sign (residual.eval y)) :
    chainTotal chain nz =
      ((chain.prepareStart.diagonalization.signCounts.negative : Int) -
        (chain.prepareEnd.diagonalization.signCounts.negative : Int)) := by
  have full := chain_flow_with_endpoints_eq_of_constant_sign chain nz constant
  rw [((factorAt _ (nz head (.head _)) _).endpoint_jumps_of_regular lo).1,
    ((factorAt _ (nz chain.lastPiece (chain_last_mem chain)) _).endpoint_jumps_of_regular hi).2,
    Int.zero_add, Int.add_zero] at full
  exact full

/-- Across any finite scalar chain where each piece's rational-deflated residual has zero Sturm count,
the outer endpoint jumps plus `chainTotal` equal the full negative-inertia drop from start to end. -/
theorem chain_flow_with_endpoints_eq {head : RawPiece 1} {tail : List (RawPiece 1)}
    (chain : Chain (head :: tail))
    (nz : ∀ p ∈ head :: tail, (polynomial p).isZero = false)
    (clear : ∀ p (m : p ∈ head :: tail),
      let bounds : Interval.Bounds := ⟨p.start, p.stop, (chain_mem_ordered chain m).le⟩
      let residual := (remove (polynomial p) (nz p m) (RootCandidates.ordered (polynomial p) bounds)).1
      sturmRootCount2 residual p.start p.stop = 0) :
    (factorAt (polynomial head) (nz head (.head _)) head.start).initialJump +
      chainTotal chain nz +
      (factorAt (polynomial chain.lastPiece) (nz chain.lastPiece (chain_last_mem chain))
        chain.lastPiece.stop).terminalJump =
      ((chain.prepareStart.diagonalization.signCounts.negative : Int) -
        (chain.prepareEnd.diagonalization.signCounts.negative : Int)) :=
  chain_flow_with_endpoints_eq_of_constant_sign chain nz fun p m =>
    residual_sign_constant_of_sturm_zero (nz p m) ⟨⟨p.start, p.stop, (chain_mem_ordered chain m).le⟩,
      chain_mem_ordered chain m⟩ (remove _ (nz p m) _).2 (clear p m)

/-- Across any finite scalar chain with regular outer endpoints and zero residual Sturm counts on every piece,
`chainTotal` directly equals the negative-inertia drop between the original outer endpoints. -/
theorem chain_flow_eq {head : RawPiece 1} {tail : List (RawPiece 1)}
    (chain : Chain (head :: tail))
    (nz : ∀ p ∈ head :: tail, (polynomial p).isZero = false)
    (lo : (polynomial head).eval head.start ≠ 0)
    (hi : (polynomial chain.lastPiece).eval chain.lastPiece.stop ≠ 0)
    (clear : ∀ p (m : p ∈ head :: tail),
      let bounds : Interval.Bounds := ⟨p.start, p.stop, (chain_mem_ordered chain m).le⟩
      let residual := (remove (polynomial p) (nz p m) (RootCandidates.ordered (polynomial p) bounds)).1
      sturmRootCount2 residual p.start p.stop = 0) :
    chainTotal chain nz =
      ((chain.prepareStart.diagonalization.signCounts.negative : Int) -
        (chain.prepareEnd.diagonalization.signCounts.negative : Int)) :=
  chain_flow_eq_of_constant_sign chain nz lo hi fun p m =>
    residual_sign_constant_of_sturm_zero (nz p m) ⟨⟨p.start, p.stop, (chain_mem_ordered chain m).le⟩,
      chain_mem_ordered chain m⟩ (remove _ (nz p m) _).2 (clear p m)

end Purelib.LinearAlgebra.SpectralFlow.Scalar

end
