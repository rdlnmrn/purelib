module

public import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Piece
public import Purelib.LinearAlgebra.SpectralFlow.Scalar.BoundaryAlgebraic
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Chain
public import Purelib.RootIsolation.Sturm.Count.RationalRoot
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.GapConstancy
import Purelib.Algebra.Ring.Normalization
import Purelib.Data.Rat.Interval.Bisection
import Purelib.RootIsolation.Sturm.Count.Interior
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Negative
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Algebraic matrix crossings on pieces with singular boundaries and on finite Hermitian chains. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Algebraic

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian (SignCounts IsHermitian Diagonalization)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.RootIsolation.Sturm.Count (RegularInterior regularInterior)

set_option genInjectivity false in
/-- The two original boundary factors, a regular cut covering all interior roots, and its matrix events. -/
structure FullMatrixInventory {n : Nat} (piece : RawPiece n) (h : CoefficientHermitian piece) where
  /-- Strict ordering of the original piece bounds. -/
  ordered : piece.start < piece.stop
  /-- Determinant factors removed at the original piece boundaries. -/
  boundary : Scalar.BoundaryDeflation (detPoly piece) ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩
  /-- Inward parameters, clear at both ends, retaining every original interior determinant root. -/
  interior : RegularInterior (detPoly piece) ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩
  /-- Matrix events of the original determinant, with the original multiplicities and jumps. -/
  inventory : MatrixInventory piece h interior.cell

constructive_injectivity FullMatrixInventory

/-- Compute all interior matrix events, including on a piece with singular outer parameters. -/
def fullMatrixInventory {n : Nat} (piece : RawPiece n) (h : CoefficientHermitian piece)
    (ordered : piece.start < piece.stop) (nz : (detPoly piece).isZero = false) : FullMatrixInventory piece h :=
  let outer : Interval.Proper.Cell := ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩
  let boundary := Scalar.deflateEndpoints (detPoly piece) nz outer
  let interior := regularInterior (detPoly piece) boundary.lowerFactor.nonzero outer
  ⟨ordered, boundary, interior, matrixInventory piece h interior.cell interior.lowerClear interior.upperClear⟩

namespace FullMatrixInventory

variable {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p} (inv : FullMatrixInventory p h)

/-- Negative inertia just inside the original start, read at its certified regular parameter. -/
def enter : Nat := (p.prepareAt h inv.interior.cell.interval.lower).diagonalization.signCounts.negative

/-- Negative inertia just inside the original stop, read at its certified regular parameter. -/
def leave : Nat := (p.prepareAt h inv.interior.cell.interval.upper).diagonalization.signCounts.negative

/-- The interior jumps sum to the negative inertia lost between the two inward samples. -/
theorem sum_jumps : (inv.inventory.events.map MatrixEvent.jump).sum = (inv.enter : Int) - inv.leave :=
  inv.inventory.total

/-- Sampling closer to the start gives the same inward inertia. -/
theorem enter_eq {t : Rational} (after : p.start < t) (before : t ≤ inv.interior.cell.interval.lower) :
    inv.enter = (p.prepareAt h t).diagonalization.signCounts.negative := by
  have gap := inv.interior.lower_gap after before
  exact (congrArg SignCounts.negative
    (inertia_eq_of_sturm_count_zero p h before (.inr inv.interior.lowerClear) gap.2)).symm

/-- Sampling closer to the stop gives the same inward inertia. -/
theorem leave_eq {t : Rational} (after : inv.interior.cell.interval.upper ≤ t) (before : t < p.stop) :
    inv.leave = (p.prepareAt h t).diagonalization.signCounts.negative := by
  have gap := inv.interior.upper_gap after before
  exact congrArg SignCounts.negative
    (inertia_eq_of_sturm_count_zero p h after (.inl inv.interior.upperClear) gap.2)

/-- At a regular original start the inward count reads that exact endpoint. -/
theorem enter_of_regular (clear : (detPoly p).eval p.start ≠ 0) :
    inv.enter = (p.prepareAt h p.start).diagonalization.signCounts.negative :=
  congrArg (fun t => (p.prepareAt h t).diagonalization.signCounts.negative) (inv.interior.lower_of_regular clear)

/-- At a regular original stop the inward count reads that exact endpoint. -/
theorem leave_of_regular (clear : (detPoly p).eval p.stop ≠ 0) :
    inv.leave = (p.prepareAt h p.stop).diagonalization.signCounts.negative :=
  congrArg (fun t => (p.prepareAt h t).diagonalization.signCounts.negative) (inv.interior.upper_of_regular clear)

private theorem negative_congr {n : Nat} {p q : RawPiece n} {h : CoefficientHermitian p}
    {k : CoefficientHermitian q} {x y : Rational} (eq : p.eval x = q.eval y) :
    (p.prepareAt h x).diagonalization.signCounts.negative = (q.prepareAt k y).diagonalization.signCounts.negative := by
  have aux {A B : Purelib.LinearAlgebra.Matrix Purelib.Data.Gaussian.Basic.Canonical n} (e : A = B)
      (ha : IsHermitian A) (hb : IsHermitian B) :
      (Diagonalization.prepareEndpoint A ha).diagonalization.signCounts.negative =
        (Diagonalization.prepareEndpoint B hb).diagonalization.signCounts.negative := by
    cases e
    rfl
  exact aux eq _ _

/-- Pointwise equal matrix paths have the same outgoing inertia at a shared start. -/
theorem enter_congr {q : RawPiece n} {k : CoefficientHermitian q} (other : FullMatrixInventory q k)
    (bound : p.start = q.start) (same : ∀ t, p.eval t = q.eval t) : inv.enter = other.enter := by
  have detEq : (detPoly p).eval p.start = (detPoly q).eval q.start := by
    rw [detPoly_eval, detPoly_eval, same, bound]
  by_cases z : (detPoly p).eval p.start = 0
  · have zz := detEq.symm.trans z
    have strict {r : RawPiece n} {g : CoefficientHermitian r} (v : FullMatrixInventory r g)
        (zero : (detPoly r).eval r.start = 0) :
        r.start < v.interior.cell.interval.lower :=
      lt_of_le_of_ne v.interior.fits.1 (fun eq => v.interior.lowerClear (eq ▸ zero))
    let u := min inv.interior.cell.interval.lower other.interior.cell.interval.lower
    have left : p.start < u := Fraction.Order.Basic.lt_min (strict inv z) (bound.symm ▸ strict other zz)
    have right : q.start < u := bound ▸ left
    rw [inv.enter_eq left (Fraction.Order.Basic.min_le_left _ _),
      other.enter_eq right (Fraction.Order.Basic.min_le_right _ _)]
    exact negative_congr (same u)
  · rw [inv.enter_of_regular z, other.enter_of_regular (fun zero => z (detEq.trans zero))]
    exact negative_congr ((same p.start).trans (congrArg q.eval bound))

/-- Pointwise equal matrix paths have the same incoming inertia at a shared stop. -/
theorem leave_congr {q : RawPiece n} {k : CoefficientHermitian q} (other : FullMatrixInventory q k)
    (bound : p.stop = q.stop) (same : ∀ t, p.eval t = q.eval t) : inv.leave = other.leave := by
  have detEq : (detPoly p).eval p.stop = (detPoly q).eval q.stop := by
    rw [detPoly_eval, detPoly_eval, same, bound]
  by_cases z : (detPoly p).eval p.stop = 0
  · have zz := detEq.symm.trans z
    have strict {r : RawPiece n} {g : CoefficientHermitian r} (v : FullMatrixInventory r g)
        (zero : (detPoly r).eval r.stop = 0) :
        v.interior.cell.interval.upper < r.stop :=
      lt_of_le_of_ne v.interior.fits.2 (fun eq => v.interior.upperClear (eq.symm ▸ zero))
    let u := max inv.interior.cell.interval.upper other.interior.cell.interval.upper
    have left : u < p.stop := Fraction.Order.Basic.max_lt (strict inv z) (bound.symm ▸ strict other zz)
    have right : u < q.stop := bound ▸ left
    rw [inv.leave_eq (Fraction.Order.Basic.le_max_left _ _) left,
      other.leave_eq (Fraction.Order.Basic.le_max_right _ _) right]
    exact negative_congr (same u)
  · rw [inv.leave_of_regular z, other.leave_of_regular (fun zero => z (detEq.trans zero))]
    exact negative_congr ((same p.stop).trans (congrArg q.eval bound))

/-- On a strict one-sided neighborhood of the start, every rational sample gives the cached inward inertia. -/
theorem enter_regular_on_interval :
    ∃ u : Rational, p.start < u ∧ ∀ t, p.start < t → t < u →
      (detPoly p).eval t ≠ 0 ∧ inv.enter = (p.prepareAt h t).diagonalization.signCounts.negative := by
  let a := p.start
  by_cases zero : (detPoly p).eval a = 0
  · refine ⟨inv.interior.cell.interval.lower, lt_of_le_of_ne inv.interior.fits.1
      (fun eq => inv.interior.lowerClear (eq ▸ zero)), ?_⟩
    exact fun _ above below => ⟨(inv.interior.lower_gap above below.le).1, inv.enter_eq above below.le⟩
  · obtain ⟨d, pos, noLeft, noRight⟩ := Purelib.RootIsolation.Sturm.Count.exists_punctured_radius
      (detPoly p) (Purelib.Polynomial.Dense.Basic.DensePolynomial.isZero_false_of_eval_ne zero) a
    refine ⟨a + d, (add_zero a).symm.trans_lt (Fraction.Order.Arithmetic.add_lt_add_left_direct pos a), ?_⟩
    intro t above below
    have regular : (detPoly p).eval t ≠ 0 := fun z =>
      noRight ⟨Purelib.Algebra.Galois.RationalOrderedRoot.of_rational _ above below z⟩
    have empty := (Purelib.RootIsolation.Sturm.Count.zero_iff_no_root
      ⟨⟨a, t, above.le⟩, above⟩ zero regular).mpr
      (fun ⟨root⟩ => noRight ⟨root.widen le_rfl below.le⟩)
    refine ⟨regular, ?_⟩
    rw [inv.enter_of_regular zero]
    exact (congrArg SignCounts.negative (inertia_eq_of_sturm_count_zero p h
      above.le (.inl zero) empty))

/-- On a strict one-sided neighborhood of the stop, every rational sample gives the cached inward inertia. -/
theorem leave_regular_on_interval :
    ∃ u : Rational, u < p.stop ∧ ∀ t, u < t → t < p.stop →
      (detPoly p).eval t ≠ 0 ∧ inv.leave = (p.prepareAt h t).diagonalization.signCounts.negative := by
  let a := p.stop
  by_cases zero : (detPoly p).eval a = 0
  · refine ⟨inv.interior.cell.interval.upper, lt_of_le_of_ne inv.interior.fits.2
      (fun eq => inv.interior.upperClear (eq.symm ▸ zero)), ?_⟩
    exact fun _ above below => ⟨(inv.interior.upper_gap above.le below).1, inv.leave_eq above.le below⟩
  · obtain ⟨d, pos, noLeft, noRight⟩ := Purelib.RootIsolation.Sturm.Count.exists_punctured_radius
      (detPoly p) (Purelib.Polynomial.Dense.Basic.DensePolynomial.isZero_false_of_eval_ne zero) a
    refine ⟨a - d, (Fraction.Order.Arithmetic.sub_lt_sub_left_direct pos a).trans_eq
      (Purelib.Algebra.Ring.Normalization.sub_zero a), ?_⟩
    intro t above below
    have regular : (detPoly p).eval t ≠ 0 := fun z =>
      noLeft ⟨Purelib.Algebra.Galois.RationalOrderedRoot.of_rational _ above below z⟩
    have empty := (Purelib.RootIsolation.Sturm.Count.zero_iff_no_root
      ⟨⟨t, a, below.le⟩, below⟩ regular zero).mpr
      (fun ⟨root⟩ => noLeft ⟨root.widen above.le le_rfl⟩)
    refine ⟨regular, ?_⟩
    rw [inv.leave_of_regular zero]
    exact (congrArg SignCounts.negative (inertia_eq_of_sturm_count_zero p h
      below.le (.inr zero) empty)).symm

/-- The entering count agrees with every rational sample in a strict neighborhood of the start. -/
theorem enter_on_interval :
    ∃ u : Rational, p.start < u ∧ ∀ t, p.start < t → t < u →
      inv.enter = (p.prepareAt h t).diagonalization.signCounts.negative := by
  obtain ⟨u, hu, read⟩ := inv.enter_regular_on_interval
  exact ⟨u, hu, fun t lo hi => (read t lo hi).2⟩

/-- The leaving count agrees with every rational sample in a strict neighborhood of the stop. -/
theorem leave_on_interval :
    ∃ u : Rational, u < p.stop ∧ ∀ t, u < t → t < p.stop →
      inv.leave = (p.prepareAt h t).diagonalization.signCounts.negative := by
  obtain ⟨u, hu, read⟩ := inv.leave_regular_on_interval
  exact ⟨u, hu, fun t lo hi => (read t lo hi).2⟩

open Fraction.Order

/-- If pointwise negative inertia adds, it also adds in a common inward sample at the left boundary. -/
theorem enter_add {m l : Nat} {q : RawPiece m} {r : RawPiece l} {hq : CoefficientHermitian q}
    {hr : CoefficientHermitian r} (b : FullMatrixInventory q hq) (c : FullMatrixInventory r hr)
    (ab : p.start = q.start) (ac : p.start = r.start)
    (add : ∀ t, (p.prepareAt h t).diagonalization.signCounts.negative =
      (q.prepareAt hq t).diagonalization.signCounts.negative +
        (r.prepareAt hr t).diagonalization.signCounts.negative) :
    inv.enter = b.enter + c.enter := by
  obtain ⟨u, au, first⟩ := inv.enter_on_interval
  obtain ⟨v, bv, second⟩ := b.enter_on_interval
  obtain ⟨w, cw, third⟩ := c.enter_on_interval
  let hi := min u (min v w)
  have good : p.start < hi := Basic.lt_min au (Basic.lt_min (ab.symm ▸ bv) (ac.symm ▸ cw))
  let span : Interval.Bounds := ⟨p.start, hi, good.le⟩
  let t := Interval.Bisection.midpoint span
  have low : p.start < t := Interval.Bisection.lower_lt_midpoint span good
  have high : t < hi := Interval.Bisection.midpoint_lt_upper span good
  rw [first t low (high.trans_le (Basic.min_le_left _ _)),
    second t (ab ▸ low) ((high.trans_le (Basic.min_le_right _ _)).trans_le (Basic.min_le_left _ _)),
    third t (ac ▸ low) ((high.trans_le (Basic.min_le_right _ _)).trans_le (Basic.min_le_right _ _))]
  exact add t

/-- Pointwise additivity persists at a common right boundary, also with different nullities in the three pieces. -/
theorem leave_add {m l : Nat} {q : RawPiece m} {r : RawPiece l} {hq : CoefficientHermitian q}
    {hr : CoefficientHermitian r} (b : FullMatrixInventory q hq) (c : FullMatrixInventory r hr)
    (ab : p.stop = q.stop) (ac : p.stop = r.stop)
    (add : ∀ t, (p.prepareAt h t).diagonalization.signCounts.negative =
      (q.prepareAt hq t).diagonalization.signCounts.negative +
        (r.prepareAt hr t).diagonalization.signCounts.negative) :
    inv.leave = b.leave + c.leave := by
  obtain ⟨u, au, first⟩ := inv.leave_on_interval
  obtain ⟨v, bv, second⟩ := b.leave_on_interval
  obtain ⟨w, cw, third⟩ := c.leave_on_interval
  let lo := max u (max v w)
  have good : lo < p.stop := Basic.max_lt au (Basic.max_lt (ab.symm ▸ bv) (ac.symm ▸ cw))
  let span : Interval.Bounds := ⟨lo, p.stop, good.le⟩
  let t := Interval.Bisection.midpoint span
  have low : lo < t := Interval.Bisection.lower_lt_midpoint span good
  have high : t < p.stop := Interval.Bisection.midpoint_lt_upper span good
  rw [first t ((Basic.le_max_left _ _).trans_lt low) high,
    second t (((Basic.le_max_left _ _).trans (Basic.le_max_right _ _)).trans_lt low) (ab ▸ high),
    third t (((Basic.le_max_right _ _).trans (Basic.le_max_right _ _)).trans_lt low) (ac ▸ high)]
  exact add t

end FullMatrixInventory

set_option genInjectivity false in
/-- The incoming and outgoing inventories at an actual join of two original Hermitian pieces. -/
structure MatrixJoin {n : Nat} {p q : RawPiece n} {h : CoefficientHermitian p} {g : CoefficientHermitian q}
    (incoming : FullMatrixInventory p h) (outgoing : FullMatrixInventory q g) : Prop where
  /-- The parameter of the join. -/
  bounds : p.stop = q.start
  /-- The two original endpoint matrices agree there. -/
  entries : ∀ i j, p.eval p.stop i j = q.eval q.start i j

/-- Signed change of the two one-sided inertias at the join, including a singular join. -/
@[expose] def MatrixJoin.jump {n : Nat} {p q : RawPiece n} {h : CoefficientHermitian p} {g : CoefficientHermitian q}
    {incoming : FullMatrixInventory p h} {outgoing : FullMatrixInventory q g} (_join : MatrixJoin incoming outgoing) :
    Int := (incoming.leave : Int) - outgoing.enter

/-- A continuous join whose shared endpoint matrix is nonsingular contributes zero signed jump. -/
theorem MatrixJoin.jump_of_regular {n : Nat} {p q : RawPiece n} {h : CoefficientHermitian p}
    {g : CoefficientHermitian q} {incoming : FullMatrixInventory p h} {outgoing : FullMatrixInventory q g}
    (join : MatrixJoin incoming outgoing) (regular : (detPoly p).eval p.stop ≠ 0) : join.jump = 0 := by
  have matEq : p.eval p.stop = q.eval q.start := Purelib.LinearAlgebra.Matrix.matrix_ext join.entries
  have regularQ : (detPoly q).eval q.start ≠ 0 := by
    rw [detPoly_eval, ← matEq, ← detPoly_eval]
    exact regular
  have eqCounts : (p.prepareAt h p.stop).diagonalization.signCounts =
      (q.prepareAt g q.start).diagonalization.signCounts := by
    have aux {A B : Purelib.LinearAlgebra.Matrix Purelib.Data.Gaussian.Basic.Canonical n}
        (eq : A = B) (hA : IsHermitian A) (dA : Diagonalization A) (dB : Diagonalization B) :
        dA.signCounts = dB.signCounts := by
      subst eq
      exact Diagonalization.signCounts_eq hA dA dB
    exact aux matEq (p.eval_hermitian h p.stop) _ _
  unfold MatrixJoin.jump
  rw [incoming.leave_of_regular regular, outgoing.enter_of_regular regularQ,
    congrArg SignCounts.negative eqCounts, Int.sub_self]

set_option genInjectivity false in
/-- Cached endpoint inventories and the sum of all interior events and intervening joins of a nonempty chain. -/
structure MatrixChainInventory {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)} (c : Chain (p :: tail)) where
  /-- Inventory of the original first piece. -/
  first : FullMatrixInventory p c.headHermitian
  /-- Inventory of the original last piece. -/
  last : FullMatrixInventory c.lastPiece c.lastHermitian
  /-- Number of interior crossings, including singular joins. -/
  events : Nat
  /-- Sum of the signed interior crossings and join contributions. -/
  jumps : Int
  /-- The signed interior flow equals the difference of the two inward inertias. -/
  total : jumps = (first.enter : Int) - last.leave

constructive_injectivity MatrixChainInventory

/-- Prepare the endpoint inventories, distinct crossing count and signed flow in a single traversal. -/
def matrixChainInventory {n : Nat} : {head : RawPiece n} → {tail : List (RawPiece n)} → (c : Chain (head :: tail)) →
    (∀ p ∈ head :: tail, (detPoly p).isZero = false) → MatrixChainInventory c
  | p, [], .single ordered h, nz =>
    let inv := fullMatrixInventory p h ordered (nz _ (.head _))
    ⟨inv, inv, inv.inventory.events.length, (inv.inventory.events.map MatrixEvent.jump).sum, inv.inventory.total⟩
  | p, _ :: _, .cons ordered h joined same rest, nz =>
    let inv := fullMatrixInventory p h ordered (nz _ (.head _))
    let r := matrixChainInventory rest (fun q m => nz q (.tail p m))
    let j : MatrixJoin inv r.first := ⟨joined, same⟩
    let joins := if (detPoly p).eval p.stop = 0 then 1 else 0
    ⟨inv, r.last, inv.inventory.events.length + joins + r.events,
      (inv.inventory.events.map MatrixEvent.jump).sum + j.jump + r.jumps, by
      have localTotal : (inv.inventory.events.map MatrixEvent.jump).sum = (inv.enter : Int) - inv.leave :=
        inv.inventory.total
      rw [localTotal, MatrixJoin.jump, r.total]
      change _ = (inv.enter : Int) - r.last.leave
      omega0⟩

/-- The first cached inventory belongs to the head piece, at the original bounds. -/
theorem matrixChainInventory_first {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    (c : Chain (p :: tail)) (nz : ∀ q ∈ p :: tail, (detPoly q).isZero = false) (ordered : p.start < p.stop) :
    (matrixChainInventory c nz).first = fullMatrixInventory p c.headHermitian ordered (nz p (.head _)) := by
  cases c <;> rfl

/-- Prepending a piece preserves the last inventory of the original tail. -/
theorem matrixChainInventory_last_cons {n : Nat} {p q : RawPiece n} {tail : List (RawPiece n)}
    (ord : p.start < p.stop) (h : CoefficientHermitian p) (bound : p.stop = q.start)
    (same : ∀ i j, p.eval p.stop i j = q.eval q.start i j) (rest : Chain (q :: tail))
    (nz : ∀ r ∈ p :: q :: tail, (detPoly r).isZero = false) :
    (matrixChainInventory (.cons ord h bound same rest) nz).last =
      (matrixChainInventory rest (fun r mem => nz r (.tail p mem))).last := (rfl)

/-- Sum the actual event jumps and charge the inward inertia change at each intermediate join exactly once. -/
@[expose] def chainMatrixTotal {n : Nat} : {pieces : List (RawPiece n)} → (chain : Chain pieces) →
    (∀ p ∈ pieces, (detPoly p).isZero = false) → Int
  | [], c, _ => nomatch c
  | _ :: _, c, nz => (matrixChainInventory c nz).jumps

/-- Matching the first and last matrix paths preserves the sum of signed interior jumps,
including when the common outer endpoints are singular. -/
theorem chainMatrixTotal_congr {n : Nat} {p q : RawPiece n} {ps qs : List (RawPiece n)}
    (c : Chain (p :: ps)) (d : Chain (q :: qs))
    (nc : ∀ r ∈ p :: ps, (detPoly r).isZero = false) (nd : ∀ r ∈ q :: qs, (detPoly r).isZero = false)
    (start : p.start = q.start) (stop : c.lastPiece.stop = d.lastPiece.stop)
    (head : ∀ t, p.eval t = q.eval t) (last : ∀ t, c.lastPiece.eval t = d.lastPiece.eval t) :
    chainMatrixTotal c nc = chainMatrixTotal d nd := by
  let a := matrixChainInventory c nc
  let b := matrixChainInventory d nd
  exact a.total.trans ((congrArg₂ (fun l r : Nat => (l : Int) - r)
    (a.first.enter_congr b.first start head) (a.last.leave_congr b.last stop last)).trans b.total.symm)

/-- On a single piece, `chainMatrixTotal` equals the sum of its interior matrix event jumps. -/
theorem chainMatrixTotal_single {n : Nat} {p : RawPiece n} (ordered : p.start < p.stop)
    (h : CoefficientHermitian p) (nz : ∀ q ∈ [p], (detPoly q).isZero = false) :
    chainMatrixTotal (.single ordered h) nz =
      ((fullMatrixInventory p h ordered (nz _ (.head _))).inventory.events.map MatrixEvent.jump).sum := by
  rw [chainMatrixTotal, matrixChainInventory]

/-- On a multi-piece chain, `chainMatrixTotal` decomposes into head interior jumps, join jump, and tail sum. -/
theorem chainMatrixTotal_cons {n : Nat} {p q : RawPiece n} {tail : List (RawPiece n)}
    (ordered : p.start < p.stop) (h : CoefficientHermitian p) (joined : p.stop = q.start)
    (same : ∀ i j, p.eval p.stop i j = q.eval q.start i j) (rest : Chain (q :: tail))
    (nz : ∀ a ∈ p :: q :: tail, (detPoly a).isZero = false) :
    let inv := fullMatrixInventory p h ordered (nz _ (.head _))
    let r := matrixChainInventory rest (fun a m => nz a (.tail p m))
    let j : MatrixJoin inv r.first := ⟨joined, same⟩
    chainMatrixTotal (.cons ordered h joined same rest) nz =
      (inv.inventory.events.map MatrixEvent.jump).sum + j.jump +
        chainMatrixTotal rest (fun a m => nz a (.tail p m)) := by
  rw [chainMatrixTotal, matrixChainInventory]
  rfl

/-- Count all distinct interior determinant crossings, charging each singular interior join once. -/
@[expose] def chainMatrixEventCount {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)} (c : Chain (p :: tail))
    (nz : ∀ q ∈ p :: tail, (detPoly q).isZero = false) : Nat := (matrixChainInventory c nz).events

/-- A single piece contributes exactly its interior event-list length. -/
theorem chainMatrixEventCount_single {n : Nat} {p : RawPiece n} (ordered : p.start < p.stop)
    (h : CoefficientHermitian p) (nz : ∀ q ∈ [p], (detPoly q).isZero = false) :
    chainMatrixEventCount (.single ordered h) nz =
      (fullMatrixInventory p h ordered (nz _ (.head _))).inventory.events.length := by
  rw [chainMatrixEventCount, matrixChainInventory]

/-- Read the first piece's interior count and the common join before continuing with the remaining chain. -/
theorem chainMatrixEventCount_cons {n : Nat} {p q : RawPiece n} {tail : List (RawPiece n)}
    (ordered : p.start < p.stop) (h : CoefficientHermitian p) (joined : p.stop = q.start)
    (same : ∀ i j, p.eval p.stop i j = q.eval q.start i j) (rest : Chain (q :: tail))
    (nz : ∀ a ∈ p :: q :: tail, (detPoly a).isZero = false) :
    chainMatrixEventCount (.cons ordered h joined same rest) nz =
      (fullMatrixInventory p h ordered (nz _ (.head _))).inventory.events.length +
        (if (detPoly p).eval p.stop = 0 then 1 else 0) + chainMatrixEventCount rest (fun a m => nz a (.tail p m)) := by
  rw [chainMatrixEventCount, matrixChainInventory]
  rfl

/-- Including the outer endpoint contributions gives the endpoint inertia drop even when either endpoint is singular. -/
theorem chain_matrix_algebraic_flow_with_endpoints_eq {n : Nat} {head : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (head :: tail)) (nz : ∀ p ∈ head :: tail, (detPoly p).isZero = false) :
    let inv := matrixChainInventory chain nz
    ((chain.prepareStart.diagonalization.signCounts.negative : Int) - inv.first.enter) + chainMatrixTotal chain nz +
      ((inv.last.leave : Int) - chain.prepareEnd.diagonalization.signCounts.negative) =
      (chain.prepareStart.diagonalization.signCounts.negative : Int) -
        chain.prepareEnd.diagonalization.signCounts.negative := by
  intro inv
  have total : chainMatrixTotal chain nz = (inv.first.enter : Int) - inv.last.leave := inv.total
  rw [total]
  omega0

/-- With regular outer endpoints, the finite sum of interior crossings and joins equals the endpoint inertia drop. -/
theorem chain_matrix_algebraic_flow_eq {n : Nat} {head : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (head :: tail)) (nz : ∀ p ∈ head :: tail, (detPoly p).isZero = false)
    (lo : (detPoly head).eval head.start ≠ 0) (hi : (detPoly chain.lastPiece).eval chain.lastPiece.stop ≠ 0) :
    chainMatrixTotal chain nz = (chain.prepareStart.diagonalization.signCounts.negative : Int) -
      chain.prepareEnd.diagonalization.signCounts.negative := by
  let r := matrixChainInventory chain nz
  exact r.total.trans (congrArg₂ (fun a b : Nat => (a : Int) - b) (r.first.enter_of_regular lo)
    (r.last.leave_of_regular hi))

end Purelib.LinearAlgebra.SpectralFlow.Algebraic

end
