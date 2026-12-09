module

public import Purelib.LinearAlgebra.Symplectic.CrossingForm
public import Purelib.LinearAlgebra.Symplectic.HermitianGraph
public import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Chain
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.MultiplicityBound
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
import Purelib.LinearAlgebra.Matrix.Determinant.Block
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.List.Map
import Purelib.Tactic.QuotientFreeOmega

/-! Signed algebraic crossing inventories of polynomial Lagrangian paths. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval
open Purelib.LinearAlgebra.Symplectic
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.SpectralFlow.Algebraic

/-- An isolated determinant crossing of the Hermitian polynomial of the original frame. -/
abbrev MaslovEvent {n : Nat} (p : LagrangianPiece n) :=
  MatrixEvent (crossingFormPiece p) (crossingFormPiece_hermitian p)

/-- Interior crossings and the one-sided inertias of the original frame. -/
abbrev MaslovPieceInventory {n : Nat} (p : LagrangianPiece n) :=
  FullMatrixInventory (crossingFormPiece p) (crossingFormPiece_hermitian p)

/-- Prepare the interior events, including multiple roots, at either kind of endpoint. -/
def maslovPieceInventory {n : Nat} (p : LagrangianPiece n)
    (nz : (detPoly (crossingFormPiece p)).isZero = false) : MaslovPieceInventory p :=
  fullMatrixInventory _ _ p.ordered nz

/-- Each frame in the path has a nonzero crossing determinant polynomial. -/
@[expose] def CrossingDeterminantsNonzero {n : Nat} (pieces : List (LagrangianPiece n)) : Prop :=
  ∀ q ∈ pieces, (detPoly (crossingFormPiece q)).isZero = false

/-- Transport the determinant tests to the matching Hermitian pieces in their original order. -/
theorem CrossingDeterminantsNonzero.onChain {n : Nat} {ps : List (LagrangianPiece n)}
    (nz : CrossingDeterminantsNonzero ps) :
    ∀ q ∈ ps.map crossingFormPiece, (detPoly q).isZero = false := by
  intro q member
  obtain ⟨p, hp, rfl⟩ := Purelib.Data.List.Map.mem_map.mp member
  exact nz p hp

/-- Appending two lists of pieces with nonzero crossing determinants preserves nonvanishing. -/
theorem CrossingDeterminantsNonzero.append {n : Nat} {ps qs : List (LagrangianPiece n)}
    (left : CrossingDeterminantsNonzero ps) (right : CrossingDeterminantsNonzero qs) :
    CrossingDeterminantsNonzero (ps ++ qs) := by
  induction ps with
  | nil => exact right
  | cons a rest ih =>
    intro r mem
    cases mem with
    | head => exact left a (.head _)
    | tail _ mem => exact ih (fun x hx => left x (.tail a hx)) r mem

variable {n : Nat} {p : LagrangianPiece n} {tail : List (LagrangianPiece n)}
  (path : LagrangianPath (p :: tail)) (nz : CrossingDeterminantsNonzero (p :: tail))

/-- Original endpoint inventories, signed jumps and event count of the crossing-form chain. -/
abbrev MaslovChainInventory := MatrixChainInventory (crossingFormChain path)

/-- Traverse the path, charging a singular internal join exactly once. -/
@[expose] def maslovChainInventory : MaslovChainInventory path :=
  matrixChainInventory (crossingFormChain path) nz.onChain

/-- Total signed interior flow, including the jumps at internal joins. -/
@[expose] def maslovAlgebraicTotal : Int := (maslovChainInventory path nz).jumps

/-- Number of distinct interior events, including singular joins. -/
@[expose] def maslovAlgebraicEventCount : Nat := (maslovChainInventory path nz).events

/-- For regular outer endpoints the signed total is their negative-inertia drop. -/
theorem maslovAlgebraicTotal_eq_inertia_diff
    (lo : (detPoly (crossingFormPiece p)).eval p.start ≠ 0)
    (hi : (detPoly (crossingFormPiece path.lastPiece)).eval path.lastPiece.stop ≠ 0) :
    maslovAlgebraicTotal path nz =
      ((crossingFormChain path).prepareStart.diagonalization.signCounts.negative : Int) -
        (crossingFormChain path).prepareEnd.diagonalization.signCounts.negative := by
  apply chain_matrix_algebraic_flow_eq (crossingFormChain path) nz.onChain lo
  rw [crossingFormChain_lastPiece]
  exact hi

/-- Adding the two outer one-sided corrections telescopes even at singular endpoints. -/
theorem maslovAlgebraicTotal_with_endpoints_eq :
    let inv := maslovChainInventory path nz
    let chain := crossingFormChain path
    ((chain.prepareStart.diagonalization.signCounts.negative : Int) - inv.first.enter) +
      maslovAlgebraicTotal path nz + ((inv.last.leave : Int) - chain.prepareEnd.diagonalization.signCounts.negative) =
      (chain.prepareStart.diagonalization.signCounts.negative : Int) -
        chain.prepareEnd.diagonalization.signCounts.negative :=
  chain_matrix_algebraic_flow_with_endpoints_eq (crossingFormChain path) nz.onChain

namespace MaslovEvent

variable {n : Nat} {p : LagrangianPiece n} (e : MaslovEvent p)

/-- The determinant multiplicity bounds the absolute crossing jump. -/
theorem abs_jump_le_detOrder : e.jump.natAbs ≤ e.detOrder := MatrixEvent.abs_jump_le_detOrder e

/-- The dimension also bounds the absolute change in negative inertia. -/
theorem abs_jump_le_dimension : e.jump.natAbs ≤ n := MatrixEvent.abs_jump_le_dimension e

/-- Determinant order and signed Maslov jump have the same parity. -/
theorem jump_mod_two : e.jump % 2 = (e.detOrder : Int) % 2 := MatrixEvent.jump_mod_two e

/-- Excess determinant multiplicity is even. -/
theorem detOrder_eq_abs_jump_add_twice : ∃ k : Nat, e.detOrder = e.jump.natAbs + 2 * k :=
  MatrixEvent.detOrder_eq_abs_jump_add_twice e

/-- A simple crossing contributes one signed unit. -/
theorem jump_unit_of_simple (one : e.detOrder = 1) : e.jump = 1 ∨ e.jump = -1 :=
  MatrixEvent.jump_unit_of_simple e one

/-- A crossing contributing zero must have determinant order at least two. -/
theorem detOrder_ge_two_of_jump_zero (zero : e.jump = 0) : 2 ≤ e.detOrder :=
  MatrixEvent.detOrder_ge_two_of_jump_zero e zero

/-- Bisect the original isolating cell, retaining determinant order and jump on a narrowed cell. -/
def bisect : MatrixEvent.BisectStep e := MatrixEvent.bisect e

end MaslovEvent

/-- The sum of the interior orders bounds the absolute total interior jump. -/
theorem MaslovPieceInventory.abs_interior_le_sum_detOrders {n : Nat} {p : LagrangianPiece n}
    (inv : MaslovPieceInventory p) :
    ((inv.inventory.events.map MatrixEvent.jump).sum).natAbs ≤ (inv.inventory.events.map MatrixEvent.detOrder).sum :=
  inv.inventory.abs_total_le_sum_detOrders

/-- A single frame piece contributes precisely the jumps of its interior roots. -/
theorem maslovAlgebraicTotal_single {n : Nat} (p : LagrangianPiece n) (nz : CrossingDeterminantsNonzero [p]) :
    maslovAlgebraicTotal (.single p) nz =
      ((maslovPieceInventory p (nz p (.head []))).inventory.events.map MatrixEvent.jump).sum :=
  chainMatrixTotal_single p.ordered (crossingFormPiece_hermitian p) nz.onChain

/-- Prepending a frame piece contributes its interior flow and the inward inertia drop at its join. -/
theorem maslovAlgebraicTotal_cons {n : Nat} (p q : LagrangianPiece n) {tail : List (LagrangianPiece n)}
    (bounds : p.stop = q.start) (hx : p.evalX p.stop = q.evalX q.start) (hy : p.evalY p.stop = q.evalY q.start)
    (rest : LagrangianPath (q :: tail)) (nz : CrossingDeterminantsNonzero (p :: q :: tail)) :
    let left := maslovPieceInventory p (nz p (.head _))
    let right := maslovChainInventory rest (fun z h => nz z (.tail p h))
    maslovAlgebraicTotal (.cons p q bounds hx hy rest) nz =
      (left.inventory.events.map MatrixEvent.jump).sum + ((left.leave : Int) - right.first.enter) + right.jumps := by
  exact chainMatrixTotal_cons (q := crossingFormPiece q) p.ordered (crossingFormPiece_hermitian p) bounds
    (fun i j => by
      change (crossingFormPiece p).eval p.stop i j = (crossingFormPiece q).eval q.start i j
      rw [crossingFormPiece_eval, crossingFormPiece_eval, hx, hy])
    (crossingFormChain rest) nz.onChain

private theorem first_eq_piece {n : Nat} {p : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: tail)) (nz : CrossingDeterminantsNonzero (p :: tail)) :
    (maslovChainInventory path nz).first = maslovPieceInventory p (nz _ (.head _)) := by
  exact matrixChainInventory_first (crossingFormChain path) nz.onChain p.ordered

private theorem concat_first {n : Nat} {p q : LagrangianPiece n} {t s : List (LagrangianPiece n)}
    (left : LagrangianPath (p :: t)) (right : LagrangianPath (q :: s))
    (bound : left.stopParam = right.startParam) (hx : left.stopX = right.startX) (hy : left.stopY = right.startY)
    (nl : CrossingDeterminantsNonzero (p :: t)) (both : CrossingDeterminantsNonzero ((p :: t) ++ (q :: s))) :
    (maslovChainInventory (left.concat right bound hx hy) both).first.enter =
      (maslovChainInventory left nl).first.enter := by
  rw [first_eq_piece, first_eq_piece]

private theorem cons_leave {n : Nat} {p q : LagrangianPiece n} {s : List (LagrangianPiece n)}
    (bounds : p.stop = q.start) (hx : p.evalX p.stop = q.evalX q.start) (hy : p.evalY p.stop = q.evalY q.start)
    (right : LagrangianPath (q :: s)) (valid : CrossingDeterminantsNonzero (p :: q :: s)) :
    (maslovChainInventory (.cons p q bounds hx hy right) valid).last.leave =
      (maslovChainInventory right (fun r m => valid r (.tail p m))).last.leave := by
  exact congrArg FullMatrixInventory.leave (matrixChainInventory_last_cons
    (p := crossingFormPiece p) (q := crossingFormPiece q) p.ordered _ bounds
    (fun i j => by
      change (crossingFormPiece p).eval p.stop i j = (crossingFormPiece q).eval q.start i j
      rw [crossingFormPiece_eval, crossingFormPiece_eval, hx, hy])
    (crossingFormChain right) valid.onChain)

private theorem concat_leave {n : Nat} {q : LagrangianPiece n} {s : List (LagrangianPiece n)}
    (right : LagrangianPath (q :: s)) (nr : CrossingDeterminantsNonzero (q :: s)) :
    ∀ {p : LagrangianPiece n} {t : List (LagrangianPiece n)} (left : LagrangianPath (p :: t))
      (bound : left.stopParam = right.startParam) (hx : left.stopX = right.startX) (hy : left.stopY = right.startY)
      (both : CrossingDeterminantsNonzero ((p :: t) ++ (q :: s))),
      (maslovChainInventory (left.concat right bound hx hy) both).last.leave =
        (maslovChainInventory right nr).last.leave
  | _, _, .single _, bound, hx, hy, both => cons_leave bound hx hy right both
  | _, _, .cons _ _ _ _ _ rest, bound, hx, hy, both =>
    (cons_leave _ _ _ (rest.concat right bound hx hy) both).trans
      (concat_leave right nr rest bound hx hy (fun r h => both r (.tail _ h)))

/-- Concatenation counts both original flows and the jump between the inward inertias at their common endpoint. -/
theorem maslovAlgebraicTotal_concat {q : LagrangianPiece n} {s : List (LagrangianPiece n)}
    (right : LagrangianPath (q :: s)) (nr : CrossingDeterminantsNonzero (q :: s))
    (bound : path.stopParam = right.startParam) (hx : path.stopX = right.startX) (hy : path.stopY = right.startY) :
    maslovAlgebraicTotal (path.concat right bound hx hy) (nz.append nr) =
      maslovAlgebraicTotal path nz +
        (((maslovChainInventory path nz).last.leave : Int) - (maslovChainInventory right nr).first.enter) +
        maslovAlgebraicTotal right nr := by
  let both := nz.append nr
  unfold maslovAlgebraicTotal
  rw [(maslovChainInventory (path.concat right bound hx hy) both).total,
    (maslovChainInventory path nz).total, (maslovChainInventory right nr).total,
    concat_first path right bound hx hy nz both, concat_leave right nr path bound hx hy both]
  omega0

/-- The graph crossing form evaluates to the original Hermitian matrix at every rational parameter. -/
theorem crossingFormPiece_ofHermitian_eval (piece : RawPiece n) (ordered : piece.start < piece.stop)
    (herm : CoefficientHermitian piece) (t : Purelib.Data.Rat.Fraction.Rational) :
    (crossingFormPiece (ofHermitianPiece piece ordered herm)).eval t = piece.eval t := by
  rw [crossingFormPiece_eval]
  unfold LagrangianPiece.evalY
  rw [show (ofHermitianPiece piece ordered herm).yEntries = constPolyMatrix Matrix.Multiplication.identity from rfl,
    eval_constPolyMatrix, adjoint_identity, identity_mul]
  rfl

private theorem detPoly_nonzero_of_eval_eq {m : Nat} {a b : RawPiece m}
    (ha : CoefficientHermitian a) (hb : CoefficientHermitian b) (ord : a.start < a.stop)
    (same : ∀ t, b.eval t = a.eval t) (nz : (detPoly a).isZero = false) :
    (detPoly b).isZero = false := by
  let inv := fullMatrixInventory a ha ord nz
  obtain ⟨u, hu, read⟩ := inv.enter_regular_on_interval
  let span : Bounds := ⟨a.start, u, hu.le⟩
  let t := Bisection.midpoint span
  have regA : (detPoly a).eval t ≠ 0 :=
    (read t (Bisection.lower_lt_midpoint span hu) (Bisection.midpoint_lt_upper span hu)).1
  have regB : (detPoly b).eval t ≠ 0 := by
    intro zero
    apply regA
    exact (detPoly_zero_iff a ha t).2 (same t ▸ (detPoly_zero_iff b hb t).1 zero)
  exact Purelib.Polynomial.Dense.Basic.DensePolynomial.isZero_false_of_eval_ne regB

/-- Lifting a chain with nonzero determinant polynomials yields nonzero crossing determinants. -/
theorem CrossingDeterminantsNonzero.ofHermitianChain : {piece : RawPiece n} → {ps : List (RawPiece n)} →
    (chain : Chain (piece :: ps)) → (∀ r ∈ piece :: ps, (detPoly r).isZero = false) →
    CrossingDeterminantsNonzero (ofHermitianHead chain :: ofHermitianTail chain)
  | p, [], .single ord herm, valid => by
    intro r mem
    cases mem with
    | head =>
      exact detPoly_nonzero_of_eval_eq herm (crossingFormPiece_hermitian _) ord
        (crossingFormPiece_ofHermitian_eval p ord herm) (valid p (.head _))
    | tail _ h => cases h
  | p, _ :: _, .cons ord herm _ _ rest, valid => by
    intro r mem
    cases mem with
    | head =>
      exact detPoly_nonzero_of_eval_eq herm (crossingFormPiece_hermitian _) ord
        (crossingFormPiece_ofHermitian_eval p ord herm) (valid p (.head _))
    | tail _ h =>
      exact CrossingDeterminantsNonzero.ofHermitianChain rest (fun s hs => valid s (.tail p hs)) r h

/-- The graph construction preserves algebraic spectral flow, including singular outer endpoints. -/
theorem maslovAlgebraicTotal_hermitianGraph {piece : RawPiece n} {ps : List (RawPiece n)}
    (chain : Chain (piece :: ps)) (valid : ∀ r ∈ piece :: ps, (detPoly r).isZero = false) :
    maslovAlgebraicTotal (ofHermitianChain chain) (CrossingDeterminantsNonzero.ofHermitianChain chain valid) =
      chainMatrixTotal chain valid := by
  let graphs := CrossingDeterminantsNonzero.ofHermitianChain chain valid
  let graph := ofHermitianChain chain
  obtain ⟨stop, x, y⟩ := ofHermitianChain_lastPiece chain
  apply chainMatrixTotal_congr (crossingFormChain graph) chain graphs.onChain valid
  · cases chain <;> rfl
  · rw [crossingFormChain_lastPiece]
    exact stop
  · intro t
    cases chain <;> apply crossingFormPiece_ofHermitian_eval <;> assumption
  · intro t
    rw [crossingFormChain_lastPiece, crossingFormPiece_eval]
    unfold LagrangianPiece.evalX LagrangianPiece.evalY
    dsimp only [graph]
    rw [x, y, eval_constPolyMatrix, adjoint_identity, identity_mul]
    rfl

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Matrix (Rectangular)
open Purelib.LinearAlgebra.Matrix.Blocks (block)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.PolynomialMatrix

private theorem block_negatives {m n : Nat} {a : Purelib.LinearAlgebra.Matrix Canonical m}
    {b : Purelib.LinearAlgebra.Matrix Canonical n} {ab : Purelib.LinearAlgebra.Matrix Canonical (m + n)}
    (eq : ab = block a (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) b)
    (ha : IsHermitian a) (hb : IsHermitian b)
    (da : Diagonalization a) (db : Diagonalization b) (both : Diagonalization ab) :
    both.signCounts.negative = da.signCounts.negative + db.signCounts.negative := by
  subst ab
  exact congrArg SignCounts.negative (Diagonalization.signCounts_blockDiagonal ha hb da db both)

private theorem directSum_eval {m n : Nat} (a : LagrangianPiece m) (b : LagrangianPiece n)
    (ab : LagrangianPiece (m + n)) (x : ab.xEntries = directSumPolyMatrix a.xEntries b.xEntries)
    (y : ab.yEntries = directSumPolyMatrix a.yEntries b.yEntries) (t : Purelib.Data.Rat.Fraction.Rational) :
    (crossingFormPiece ab).eval t = block ((crossingFormPiece a).eval t) (Rectangular.ofFn fun _ _ => 0)
      (Rectangular.ofFn fun _ _ => 0) ((crossingFormPiece b).eval t) := by
  rw [crossingFormPiece_eval, crossingFormPiece_eval, crossingFormPiece_eval]
  unfold LagrangianPiece.evalX LagrangianPiece.evalY
  rw [x, y, eval_directSumPolyMatrix, eval_directSumPolyMatrix, adjoint_blockDiagonal, mul_blockDiagonal]

private theorem directSum_negative {m n : Nat} (a : LagrangianPiece m) (b : LagrangianPiece n)
    (ab : LagrangianPiece (m + n)) (x : ab.xEntries = directSumPolyMatrix a.xEntries b.xEntries)
    (y : ab.yEntries = directSumPolyMatrix a.yEntries b.yEntries) (t : Purelib.Data.Rat.Fraction.Rational) :
    ((crossingFormPiece ab).prepareAt (crossingFormPiece_hermitian _) t).diagonalization.signCounts.negative =
      ((crossingFormPiece a).prepareAt (crossingFormPiece_hermitian _) t).diagonalization.signCounts.negative +
      ((crossingFormPiece b).prepareAt (crossingFormPiece_hermitian _) t).diagonalization.signCounts.negative := by
  apply block_negatives _ ((crossingFormPiece a).eval_hermitian (crossingFormPiece_hermitian _) t)
    ((crossingFormPiece b).eval_hermitian (crossingFormPiece_hermitian _) t)
  exact directSum_eval a b ab x y t

private theorem directSum_detPoly_nonzero {m l : Nat} (a : LagrangianPiece m) (b : LagrangianPiece l)
    (hS : a.start = b.start) (hE : a.stop = b.stop)
    (na : (detPoly (crossingFormPiece a)).isZero = false) (nb : (detPoly (crossingFormPiece b)).isZero = false) :
    (detPoly (crossingFormPiece (a.directSum b hS hE))).isZero = false := by
  obtain ⟨u, hu, ra⟩ := (maslovPieceInventory a na).enter_regular_on_interval
  obtain ⟨v, hv, rb⟩ := (maslovPieceInventory b nb).enter_regular_on_interval
  let hi := min u v
  have good : a.start < hi := Basic.lt_min hu (hS.symm ▸ hv)
  let span : Bounds := ⟨a.start, hi, good.le⟩
  let t := Bisection.midpoint span
  have low : a.start < t := Bisection.lower_lt_midpoint span good
  have high : t < hi := Bisection.midpoint_lt_upper span good
  have regA : (detPoly (crossingFormPiece a)).eval t ≠ 0 :=
    (ra t low (high.trans_le (Basic.min_le_left _ _))).1
  have regB : (detPoly (crossingFormPiece b)).eval t ≠ 0 :=
    (rb t (by change b.start < t; rw [← hS]; exact low) (high.trans_le (Basic.min_le_right _ _))).1
  have detA : Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant m ((crossingFormPiece a).eval t) ≠ 0 :=
    fun z => regA ((detPoly_zero_iff _ (crossingFormPiece_hermitian a) t).2 z)
  have detB : Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant l ((crossingFormPiece b).eval t) ≠ 0 :=
    fun z => regB ((detPoly_zero_iff _ (crossingFormPiece_hermitian b) t).2 z)
  have regBoth : (detPoly (crossingFormPiece (a.directSum b hS hE))).eval t ≠ 0 := by
    intro zero
    have detBoth := (detPoly_zero_iff _ (crossingFormPiece_hermitian _) t).1 zero
    rw [directSum_eval a b (a.directSum b hS hE) rfl rfl t,
      Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant_blockUpper] at detBoth
    exact Purelib.Data.Gaussian.Basic.Canonical.mul_ne_zero detA detB detBoth
  exact Purelib.Polynomial.Dense.Basic.DensePolynomial.isZero_false_of_eval_ne regBoth

/-- Synchronized direct sums of paths with nonzero crossing determinants retain nonzero crossing determinants. -/
theorem CrossingDeterminantsNonzero.directSum {m l : Nat} {a : LagrangianPiece m} {ta : List (LagrangianPiece m)}
    {b : LagrangianPiece l} {tb : List (LagrangianPiece l)}
    {left : LagrangianPath (a :: ta)} {right : LagrangianPath (b :: tb)}
    (mesh : LagrangianPath.SameMesh left right)
    (nl : CrossingDeterminantsNonzero (a :: ta)) (nr : CrossingDeterminantsNonzero (b :: tb)) :
    CrossingDeterminantsNonzero (LagrangianPath.directSumHead mesh :: LagrangianPath.directSumTail mesh) := by
  match mesh with
  | .single hS hE =>
    intro r mem
    cases mem with
    | head => exact directSum_detPoly_nonzero a b hS hE (nl a (.head _)) (nr b (.head _))
    | tail _ h => cases h
  | .cons hS hE tailMesh =>
    intro r mem
    cases mem with
    | head => exact directSum_detPoly_nonzero a b hS hE (nl a (.head _)) (nr b (.head _))
    | tail _ h =>
      exact CrossingDeterminantsNonzero.directSum tailMesh
        (fun x hx => nl x (.tail _ hx)) (fun x hx => nr x (.tail _ hx)) r h

/-- Synchronized block sums add the two signed jump totals, also for singular joins and outer endpoints. -/
theorem maslovAlgebraicTotal_directSum {m : Nat} {q : LagrangianPiece m} {rest : List (LagrangianPiece m)}
    (right : LagrangianPath (q :: rest)) (nr : CrossingDeterminantsNonzero (q :: rest))
    (mesh : LagrangianPath.SameMesh path right) :
    maslovAlgebraicTotal (LagrangianPath.directSum mesh) (CrossingDeterminantsNonzero.directSum mesh nz nr) =
      maslovAlgebraicTotal path nz + maslovAlgebraicTotal right nr := by
  let ns := CrossingDeterminantsNonzero.directSum mesh nz nr
  let a := maslovChainInventory path nz
  let b := maslovChainInventory right nr
  let both := maslovChainInventory (LagrangianPath.directSum mesh) ns
  have head : both.first.enter = a.first.enter + b.first.enter := by
    apply FullMatrixInventory.enter_add
    · cases mesh <;> rfl
    · cases mesh <;> assumption
    · intro t
      cases mesh <;> apply directSum_negative <;> rfl
  have last : both.last.leave = a.last.leave + b.last.leave := by
    obtain ⟨s, s', x, y⟩ := directSum_lastPiece mesh
    apply FullMatrixInventory.leave_add
    · rw [crossingFormChain_lastPiece, crossingFormChain_lastPiece]
      exact s
    · rw [crossingFormChain_lastPiece, crossingFormChain_lastPiece]
      exact s.trans s'
    · intro t
      let ca := crossingFormChain path
      let cb := crossingFormChain right
      apply block_negatives _ (ca.lastPiece.eval_hermitian ca.lastHermitian t)
        (cb.lastPiece.eval_hermitian cb.lastHermitian t)
      dsimp only [ca, cb]
      rw [crossingFormChain_lastPiece, crossingFormChain_lastPiece, crossingFormChain_lastPiece]
      exact directSum_eval _ _ _ x y t
  change both.jumps = a.jumps + b.jumps
  rw [both.total, a.total, b.total, head, last]
  omega0

end Purelib.LinearAlgebra.SpectralFlow.Maslov
