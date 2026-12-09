module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventBrackets
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Mesh
public import Purelib.LinearAlgebra.SpectralFlow.Sufficiency
public import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.List.Membership
import Purelib.Polynomial.Dense.Rational.Nonzero.Search.Central

/-! Sufficient central-third Sturm subdivision for isolated Hermitian spectral flow. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
open Purelib.Polynomial.Dense
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.SpectralFlow.Crossings
open Purelib.Data.List.Membership (mem_append)

namespace SturmMesh

open Purelib.Polynomial.Dense.Rational.SignedRemainder.SafeCut (chainGuard chainGuard_isZero_false)
open Purelib.Polynomial.Dense.Rational.Nonzero.Search.Central
open Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Cut (SafeSplit)

variable {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}

/-- Split inside the central third, avoiding both the original determinant and its reduced Sturm chain. -/
private def split (p : Rational.Basic.CoordinatePolynomial) (nonzero : p.isZero = false)
    : (cell : Interval.Proper.Cell) → {s : SafeSplit (Derivative.derivative p) p cell // p.eval s.cut ≠ 0} := by
  let guard := chainGuard (Derivative.derivative p) p
  let joint := guard * p
  have nz : joint.isZero = false := Basic.DensePolynomial.isZero_mul_eq_false
    (chainGuard_isZero_false nonzero) nonzero
  intro cell
  let cut := centralSearchValue joint joint.natDegree cell.proper nz (Nat.le_refl _)
  have ready := centralSearchValue_spec joint joint.natDegree cell.proper nz (Nat.le_refl _)
  have shrink := centralSearchValue_contraction joint joint.natDegree cell.proper nz (Nat.le_refl _)
  have clear : guard.eval cut * p.eval cut ≠ 0 := by
    rw [← Basic.DensePolynomial.eval_mul]
    exact ready.1
  exact ⟨⟨cut, ready.2.1, ready.2.2, fun h => clear (by rw [h, zero_mul]), shrink.1, shrink.2⟩,
    fun h => clear (by rw [h, mul_zero])⟩

private def join {l m u : Rational} (lm : l ≤ m) (mu : m ≤ u)
    (left : IsolatedSegmentOutcome piece hermitian l m lm)
    (right : IsolatedSegmentOutcome piece hermitian m u mu) :
    IsolatedSegmentOutcome piece hermitian l u (lm.trans mu) :=
  match left, right with
  | .certified a, .certified b => .certified (.append _ lm mu a b)
  | .inconclusive cells budget reason, .inconclusive rest _ _ => .inconclusive (cells ++ rest) budget reason
  | .inconclusive cells budget reason, _ | _, .inconclusive cells budget reason => .inconclusive cells budget reason

private def accepted {p : RawPiece n} {h : CoefficientHermitian p} {cell : Interval.Proper.Cell}
    (bracket : EventBracket p cell)
    (attempt : IsolatedSegmentOutcome p h cell.interval.lower cell.interval.upper cell.proper.le) :
    Option (IsolatedSegment p h cell.interval.lower cell.interval.upper cell.proper.le) :=
  match bracket, attempt with
  | .empty .., .certified seg | .single .., .certified seg => some seg
  | _, _ => none

private def finish {l u : Rational} {ord : l ≤ u}
    (early : Option (IsolatedSegment piece hermitian l u ord))
    (subdivide : Unit → IsolatedSegmentOutcome piece hermitian l u ord) :=
  match early with
  | some seg => IsolatedSegmentOutcome.certified seg
  | none => subdivide ()

private theorem finish_succeeds {l u : Rational} {ord : l ≤ u}
    (early : Option (IsolatedSegment piece hermitian l u ord))
    (subdivide : Unit → IsolatedSegmentOutcome piece hermitian l u ord)
    (resolved : ∃ seg, subdivide () = .certified seg) :
    ∃ seg, finish early subdivide = .certified seg := by
  cases early with
  | some seg => exact ⟨seg, rfl⟩
  | none => exact resolved

private def visit (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (budget : Nat) (det : Crossings.Poly)
    (factors : List Crossings.Poly)
    (read : (cell : Interval.Proper.Cell) → EventBracket piece cell)
    (cuts : (cell : Interval.Proper.Cell) →
      {s : SafeSplit (Derivative.derivative (realEventPolynomial piece)) (realEventPolynomial piece) cell //
        (realEventPolynomial piece).eval s.cut ≠ 0}) :
    (depth : Nat) → (cell : Interval.Proper.Cell) →
      IsolatedSegmentOutcome piece hermitian cell.interval.lower cell.interval.upper cell.proper.le
  | depth, cell =>
    let localAttempt := resolveIsolatedSegment piece hermitian det factors budget 0
      cell.interval.lower cell.interval.upper cell.proper.le
    match depth with
    | 0 => localAttempt
    | next + 1 =>
      finish (accepted (read cell) localAttempt) fun _ =>
        let cut := (cuts cell).val
        join cut.lowerLt.le cut.upperLt.le (visit piece hermitian budget det factors read cuts next cut.leftCell)
          (visit piece hermitian budget det factors read cuts next cut.rightCell)

private theorem visit_factor_mem (p : RawPiece n) (h : CoefficientHermitian p) (b : Nat) (det : Crossings.Poly)
    (fs : List Crossings.Poly) (read : (c : Interval.Proper.Cell) → EventBracket p c)
    (cuts : (c : Interval.Proper.Cell) →
      {s : SafeSplit (Derivative.derivative (realEventPolynomial p)) (realEventPolynomial p) c //
        (realEventPolynomial p).eval s.cut ≠ 0}) (depth : Nat) (c : Interval.Proper.Cell)
    {seg : IsolatedSegment p h c.interval.lower c.interval.upper c.proper.le}
    (found : visit p h b det fs read cuts depth c = .certified seg)
    {event : IsolatedCrossing p h} (mem : event ∈ seg.events) : event.factor ∈ fs := by
  induction depth generalizing c with
  | zero => exact resolveIsolatedSegment_zero_factor_mem found mem
  | succ depth ih =>
    let attempt := resolveIsolatedSegment p h det fs b 0 c.interval.lower c.interval.upper c.proper.le
    let cut := (cuts c).val
    rw [visit] at found
    change finish (accepted (read c) attempt) _ = _ at found
    unfold finish at found
    split at found
    · rename_i early cert
      cases found
      unfold accepted at cert
      split at cert <;> cases cert
      all_goals exact resolveIsolatedSegment_zero_factor_mem (by assumption) mem
    · change join cut.lowerLt.le cut.upperLt.le
        (visit p h b det fs read cuts depth cut.leftCell) (visit p h b det fs read cuts depth cut.rightCell) =
        .certified seg at found
      cases hl : visit p h b det fs read cuts depth cut.leftCell <;>
        cases hr : visit p h b det fs read cuts depth cut.rightCell <;> rw [hl, hr] at found <;> cases found
      rcases mem_append.mp mem with lm | rm
      · exact ih cut.leftCell (by assumption) lm
      · exact ih cut.rightCell (by assumption) rm

/-- Try the isolated-crossing test on each cell and subdivide inconclusive cells at regular Sturm cuts.
The determinant, its candidate factors and the polynomial cut guard are shared across the subdivision. -/
def prepare (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (budget : Nat) (nz : (realEventPolynomial piece).isZero = false) :=
  let det := piece.determinant
  let polynomial := realEventPolynomial piece
  visit piece hermitian budget det (extractRealSquarefreeFactors det)
    (fun cell => EventBracket.inspect piece cell polynomial rfl) (split polynomial nz)

attribute [local irreducible] realEventPolynomial RawPiece.determinant split accepted EventBracket.inspect finish

private theorem succeeds {budget : Nat} (w : IsolatedPieceWitness budget piece hermitian)
    (read : (cell : Interval.Proper.Cell) → EventBracket piece cell)
    (cuts : (cell : Interval.Proper.Cell) →
      {s : SafeSplit (Derivative.derivative (realEventPolynomial piece)) (realEventPolynomial piece) cell //
        (realEventPolynomial piece).eval s.cut ≠ 0}) (depth : Nat) (cell : Interval.Proper.Cell)
    (lo : piece.start ≤ cell.interval.lower) (hi : cell.interval.upper ≤ piece.stop)
    (lc : scalarDeterminant n (piece.eval cell.interval.lower) ≠ 0)
    (uc : scalarDeterminant n (piece.eval cell.interval.upper) ≠ 0)
    (bound : (2 / 3 : Rational) ^ depth * Interval.Bounds.width cell.interval ≤ w.cellWidth) :
    ∃ seg, visit piece hermitian budget piece.determinant (extractRealSquarefreeFactors piece.determinant)
      read cuts depth cell = .certified seg := by
  induction depth generalizing cell with
  | zero =>
    rw [pow_zero, one_mul] at bound
    exact w.resolve_of_contraction 0 _ _ cell.proper.le lo hi lc uc (by rw [pow_zero, one_mul]; exact bound)
  | succ depth ih =>
    rw [visit]
    dsimp only
    apply finish_succeeds
    let cut := cuts cell
    have regular := fun h => cut.property ((realEventPolynomial_zero piece cut.val.cut).mpr h)
    obtain ⟨left, hl⟩ := ih cut.val.leftCell lo (cut.val.upperLt.le.trans hi) lc regular
      ((Geometric.Depth.contracted_width_le (by decide) depth cut.val.leftContracts.le).trans bound)
    obtain ⟨right, hr⟩ := ih cut.val.rightCell (lo.trans cut.val.lowerLt.le) hi regular uc
      ((Geometric.Depth.contracted_width_le (by decide) depth cut.val.rightContracts.le).trans bound)
    change ∃ seg, join cut.val.lowerLt.le cut.val.upperLt.le
      (visit piece hermitian budget piece.determinant (extractRealSquarefreeFactors piece.determinant)
        read cuts depth cut.val.leftCell)
      (visit piece hermitian budget piece.determinant (extractRealSquarefreeFactors piece.determinant)
        read cuts depth cut.val.rightCell) = .certified seg
    rw [hl, hr]
    exact ⟨_, rfl⟩

/-- Any depth contracting a proper subcell inside `piece` below `w.cellWidth` certifies `prepare` on that subcell
with exact endpoint inertia drop. -/
theorem prepare_succeeds_of_contraction {budget : Nat} (w : IsolatedPieceWitness budget piece hermitian)
    (nz : (realEventPolynomial piece).isZero = false) (depth : Nat) (cell : Interval.Proper.Cell)
    (lo : piece.start ≤ cell.interval.lower) (hi : cell.interval.upper ≤ piece.stop)
    (lc : scalarDeterminant n (piece.eval cell.interval.lower) ≠ 0)
    (uc : scalarDeterminant n (piece.eval cell.interval.upper) ≠ 0)
    (bound : (2 / 3 : Rational) ^ depth * Interval.Bounds.width cell.interval ≤ w.cellWidth) :
    ∃ seg, prepare piece hermitian budget nz depth cell = .certified seg ∧
      seg.signedFlow = ((Diagonalization.build
        (piece.eval cell.interval.lower)
        (piece.eval_hermitian hermitian cell.interval.lower)).signCounts.negative : Int) -
        ((Diagonalization.build
          (piece.eval cell.interval.upper)
          (piece.eval_hermitian hermitian cell.interval.upper)).signCounts.negative : Int) := by
  obtain ⟨seg, ok⟩ := succeeds w (fun leaf => EventBracket.inspect piece leaf (realEventPolynomial piece) rfl)
    (split (realEventPolynomial piece) nz) depth cell lo hi lc uc bound
  exact ⟨seg, ok, seg.signedFlow_eq_inertia_diff⟩

/-- Every depth at least the geometric depth computed from a subcell's width certifies `prepare` on that subcell. -/
theorem prepare_succeeds_on_cell {budget : Nat} (w : IsolatedPieceWitness budget piece hermitian)
    (nz : (realEventPolynomial piece).isZero = false) (cell : Interval.Proper.Cell)
    (lo : piece.start ≤ cell.interval.lower) (hi : cell.interval.upper ≤ piece.stop)
    (lc : scalarDeterminant n (piece.eval cell.interval.lower) ≠ 0)
    (uc : scalarDeterminant n (piece.eval cell.interval.upper) ≠ 0)
    {depth : Nat}
    (hd : Geometric.Depth.geometricDepth (Interval.Bounds.width cell.interval) w.cellWidth ≤ depth) :
    ∃ seg, prepare piece hermitian budget nz depth cell = .certified seg ∧
      seg.signedFlow = ((Diagonalization.build
        (piece.eval cell.interval.lower)
        (piece.eval_hermitian hermitian cell.interval.lower)).signCounts.negative : Int) -
        ((Diagonalization.build
          (piece.eval cell.interval.upper)
          (piece.eval_hermitian hermitian cell.interval.upper)).signCounts.negative : Int) := by
  have widthNonneg : 0 ≤ Interval.Bounds.width cell.interval := sub_nonneg_direct cell.proper.le
  have mono := Geometric.Depth.power_antitone (by decide : (0 : Rational) ≤ 2 / 3)
    (by decide : (2 / 3 : Rational) ≤ 1) hd
  have bound := (mul_le_mul_of_nonneg_right_direct mono widthNonneg).trans
    (Geometric.Depth.geometricDepth_sufficient widthNonneg w.cellWidth_pos)
  exact prepare_succeeds_of_contraction w nz depth cell lo hi lc uc bound

/-- Starting on the whole piece, any depth at least its geometric depth certifies `prepare` with exact inertia drop. -/
theorem prepare_succeeds_ge {budget : Nat} (w : IsolatedPieceWitness budget piece hermitian)
    (ordered : piece.start < piece.stop)
    (nz : (realEventPolynomial piece).isZero = false)
    (lc : scalarDeterminant n (piece.eval piece.start) ≠ 0)
    (uc : scalarDeterminant n (piece.eval piece.stop) ≠ 0)
    {depth : Nat} (hd : Geometric.Depth.geometricDepth (piece.stop - piece.start) w.cellWidth ≤ depth) :
    let cell : Interval.Proper.Cell := ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩
    ∃ seg, prepare piece hermitian budget nz depth cell = .certified seg ∧
      seg.signedFlow = ((Diagonalization.build (piece.eval piece.start)
        (piece.eval_hermitian hermitian piece.start)).signCounts.negative : Int) -
        ((Diagonalization.build (piece.eval piece.stop)
          (piece.eval_hermitian hermitian piece.stop)).signCounts.negative : Int) :=
  prepare_succeeds_on_cell w nz ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩ (le_refl _) (le_refl _) lc uc hd

/-- Starting on the whole piece, the geometric depth computed from its local regularity width suffices.
The returned isolated segment records each signed crossing and its signed sum equals the endpoint inertia drop. -/
theorem prepare_succeeds {budget : Nat} (w : IsolatedPieceWitness budget piece hermitian)
    (ordered : piece.start < piece.stop)
    (lc : scalarDeterminant n (piece.eval piece.start) ≠ 0)
    (uc : scalarDeterminant n (piece.eval piece.stop) ≠ 0) :
    let cell : Interval.Proper.Cell := ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩
    let nz := Basic.DensePolynomial.isZero_false_of_eval_ne (fun h => lc ((realEventPolynomial_zero piece _).mp h))
    let depth := Geometric.Depth.geometricDepth (piece.stop - piece.start) w.cellWidth
    ∃ seg, prepare piece hermitian budget nz depth cell = .certified seg ∧
      seg.signedFlow = ((Diagonalization.build (piece.eval piece.start)
        (piece.eval_hermitian hermitian piece.start)).signCounts.negative : Int) -
        ((Diagonalization.build (piece.eval piece.stop)
          (piece.eval_hermitian hermitian piece.stop)).signCounts.negative : Int) :=
  prepare_succeeds_ge w ordered _ lc uc (Nat.le_refl _)

end SturmMesh

/-- The mesh of the actual certified segment retains each clearance or crossing cell in order. -/
@[expose] def meshOfIsolatedSegment {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {l u : Rational} {ord : l ≤ u} (seg : IsolatedSegment piece hermitian l u ord)
    (lo : piece.start ≤ l) (hi : u ≤ piece.stop) : CellMesh piece l u :=
  match seg with
  | .clear ord _ | .crossing ord _ _ _ => .single ⟨_, _, ord, lo, hi⟩
  | .append _ lm mu a b =>
    (meshOfIsolatedSegment a lo (mu.trans hi)).append (meshOfIsolatedSegment b (lo.trans lm) hi)

/-- Every isolated crossing event of `seg` appears verbatim as a cell of `meshOfIsolatedSegment`. -/
theorem meshOfIsolatedSegment_event_mem {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {l u : Rational} {ord : l ≤ u} (seg : IsolatedSegment piece hermitian l u ord)
    (lo : piece.start ≤ l) (hi : u ≤ piece.stop)
    {ev : IsolatedCrossing piece hermitian} (mem : ev ∈ seg.events) :
    ∃ cell ∈ (meshOfIsolatedSegment seg lo hi).cells, cell.lower = ev.lower ∧ cell.upper = ev.upper := by
  induction seg with
  | clear _ _ => cases mem
  | crossing ord event lEq uEq =>
    cases mem with
    | head => exact ⟨⟨_, _, ord, lo, hi⟩, List.Mem.head _, lEq.symm, uEq.symm⟩
    | tail _ h => cases h
  | append _ lm mu a b iha ihb =>
    change ev ∈ a.events ++ b.events at mem
    change ∃ cell ∈ ((meshOfIsolatedSegment a lo (mu.trans hi)).append
      (meshOfIsolatedSegment b (lo.trans lm) hi)).cells, _
    rw [CellMesh.append_cells]
    rcases mem_append.mp mem with hl | hr
    · obtain ⟨cell, cmem, bds⟩ := iha lo (mu.trans hi) hl
      exact ⟨cell, mem_append.mpr (.inl cmem), bds⟩
    · obtain ⟨cell, cmem, bds⟩ := ihb (lo.trans lm) hi hr
      exact ⟨cell, mem_append.mpr (.inr cmem), bds⟩

/-- Every cell of `meshOfIsolatedSegment` is either nonsingular throughout or an exact isolated crossing cell. -/
theorem meshOfIsolatedSegment_cell_clear_or_event {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {l u : Rational} {ord : l ≤ u}
    (seg : IsolatedSegment piece hermitian l u ord) (lo : piece.start ≤ l) (hi : u ≤ piece.stop)
    {cell : ParameterCell piece} (mem : cell ∈ (meshOfIsolatedSegment seg lo hi).cells) :
    (∀ t : Rational, cell.lower ≤ t ∧ t ≤ cell.upper → scalarDeterminant n (piece.eval t) ≠ 0) ∨
      ∃ ev ∈ seg.events, cell.lower = ev.lower ∧ cell.upper = ev.upper := by
  induction seg with
  | clear _ cert =>
    cases mem with
    | head => exact Or.inl fun t inside => cert.determinant_ne_zero_at t inside
    | tail _ h => cases h
  | crossing _ event lEq uEq =>
    cases mem with
    | head => exact Or.inr ⟨event, List.Mem.head _, lEq.symm, uEq.symm⟩
    | tail _ h => cases h
  | append _ lm mu a b iha ihb =>
    change cell ∈ ((meshOfIsolatedSegment a lo (mu.trans hi)).append
      (meshOfIsolatedSegment b (lo.trans lm) hi)).cells at mem
    rw [CellMesh.append_cells] at mem
    rcases mem_append.mp mem with hl | hr
    · rcases iha lo (mu.trans hi) hl with hClear | ⟨ev, emem, bds⟩
      · exact Or.inl hClear
      · exact Or.inr ⟨ev, mem_append.mpr (.inl emem), bds⟩
    · rcases ihb (lo.trans lm) hi hr with hClear | ⟨ev, emem, bds⟩
      · exact Or.inl hClear
      · exact Or.inr ⟨ev, mem_append.mpr (.inr emem), bds⟩

/-- The generated mesh has at least as many cells as isolated crossing events. -/
theorem meshOfIsolatedSegment_events_le_cells {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {l u : Rational} {ord : l ≤ u}
    (seg : IsolatedSegment piece hermitian l u ord) (lo : piece.start ≤ l) (hi : u ≤ piece.stop) :
    seg.events.length ≤ (meshOfIsolatedSegment seg lo hi).cells.length := by
  induction seg with
  | clear _ _ => exact Nat.zero_le _
  | crossing _ _ _ _ => exact Nat.le_refl 1
  | append _ lm mu a b iha ihb =>
    change (a.events ++ b.events).length ≤ ((meshOfIsolatedSegment a lo (mu.trans hi)).append
      (meshOfIsolatedSegment b (lo.trans lm) hi)).cells.length
    rw [CellMesh.append_cells, List.length_append, List.length_append]
    exact Nat.add_le_add (iha lo (mu.trans hi)) (ihb (lo.trans lm) hi)

/-- Every singular rational parameter in `[l, u]` lies in an isolated crossing cell of `meshOfIsolatedSegment`. -/
theorem meshOfIsolatedSegment_singular_in_event_cell {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {l u : Rational} {ord : l ≤ u}
    (seg : IsolatedSegment piece hermitian l u ord) (lo : piece.start ≤ l) (hi : u ≤ piece.stop)
    {t : Rational} (inside : l ≤ t ∧ t ≤ u) (detZero : scalarDeterminant n (piece.eval t) = 0) :
    ∃ ev ∈ seg.events, ∃ cell ∈ (meshOfIsolatedSegment seg lo hi).cells,
      cell.lower = ev.lower ∧ cell.upper = ev.upper ∧
        cell.lower ≤ t ∧ t ≤ cell.upper ∧ ev.factor.eval ⟨t, 0⟩ = 0 := by
  obtain ⟨ev, emem, ltT, tLe, fZero⟩ := seg.completeness t inside detZero
  obtain ⟨cell, cmem, lEq, uEq⟩ := meshOfIsolatedSegment_event_mem seg lo hi emem
  exact ⟨ev, emem, cell, cmem, lEq, uEq, lEq.symm ▸ ltT, uEq.symm ▸ tLe, fZero⟩

namespace SturmMesh

variable {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}

/-- Compute the certified isolated segment on any proper subcell inside `piece` at its sufficient geometric depth. -/
def segmentOn {budget : Nat} (w : IsolatedPieceWitness budget piece hermitian)
    (cell : Interval.Proper.Cell)
    (lo : piece.start ≤ cell.interval.lower) (hi : cell.interval.upper ≤ piece.stop)
    (lc : scalarDeterminant n (piece.eval cell.interval.lower) ≠ 0)
    (uc : scalarDeterminant n (piece.eval cell.interval.upper) ≠ 0) :
    IsolatedSegment piece hermitian cell.interval.lower cell.interval.upper cell.proper.le := by
  let nz := Basic.DensePolynomial.isZero_false_of_eval_ne (fun h => lc ((realEventPolynomial_zero piece _).mp h))
  let depth := Geometric.Depth.geometricDepth (Interval.Bounds.width cell.interval) w.cellWidth
  match h : prepare piece hermitian budget nz depth cell with
  | .certified seg => exact seg
  | .inconclusive _ _ _ =>
    exfalso
    obtain ⟨_, observed, _⟩ := prepare_succeeds_on_cell w nz cell lo hi lc uc (Nat.le_refl _)
    rw [h] at observed
    contradiction

/-- Exact readback: `segmentOn` is the certified output returned by `prepare` at the cell's geometric depth. -/
theorem segmentOn_eq_prepare {budget : Nat} (w : IsolatedPieceWitness budget piece hermitian)
    (cell : Interval.Proper.Cell)
    (lo : piece.start ≤ cell.interval.lower) (hi : cell.interval.upper ≤ piece.stop)
    (lc : scalarDeterminant n (piece.eval cell.interval.lower) ≠ 0)
    (uc : scalarDeterminant n (piece.eval cell.interval.upper) ≠ 0) :
    let nz := Basic.DensePolynomial.isZero_false_of_eval_ne (fun h => lc ((realEventPolynomial_zero piece _).mp h))
    let depth := Geometric.Depth.geometricDepth (Interval.Bounds.width cell.interval) w.cellWidth
    prepare piece hermitian budget nz depth cell = .certified (segmentOn w cell lo hi lc uc) := by
  intro nz depth
  unfold segmentOn
  dsimp only
  split
  · rename_i seg h; exact h
  · rename_i _ _ _ h
    exfalso
    obtain ⟨_, observed, _⟩ := prepare_succeeds_on_cell w nz cell lo hi lc uc (Nat.le_refl _)
    rw [h] at observed
    contradiction

/-- Each crossing of the computed segment uses an actual factor of the original piece determinant. -/
theorem segmentOn_factor_mem {budget : Nat} (w : IsolatedPieceWitness budget piece hermitian)
    (c : Interval.Proper.Cell) (lo : piece.start ≤ c.interval.lower) (hi : c.interval.upper ≤ piece.stop)
    (lc : scalarDeterminant n (piece.eval c.interval.lower) ≠ 0)
    (uc : scalarDeterminant n (piece.eval c.interval.upper) ≠ 0) {event : IsolatedCrossing piece hermitian}
    (mem : event ∈ (segmentOn w c lo hi lc uc).events) :
    event.factor ∈ extractRealSquarefreeFactors piece.determinant := by
  have result := segmentOn_eq_prepare w c lo hi lc uc
  unfold prepare at result
  exact visit_factor_mem _ _ _ _ _ _ _ _ _ result mem

/-- The signed flow of `segmentOn` equals the exact endpoint negative-inertia drop across the subcell. -/
theorem segmentOn_signedFlow {budget : Nat} (w : IsolatedPieceWitness budget piece hermitian)
    (cell : Interval.Proper.Cell)
    (lo : piece.start ≤ cell.interval.lower) (hi : cell.interval.upper ≤ piece.stop)
    (lc : scalarDeterminant n (piece.eval cell.interval.lower) ≠ 0)
    (uc : scalarDeterminant n (piece.eval cell.interval.upper) ≠ 0) :
    (segmentOn w cell lo hi lc uc).signedFlow =
      ((Diagonalization.build (piece.eval cell.interval.lower)
        (piece.eval_hermitian hermitian cell.interval.lower)).signCounts.negative : Int) -
      ((Diagonalization.build (piece.eval cell.interval.upper)
        (piece.eval_hermitian hermitian cell.interval.upper)).signCounts.negative : Int) :=
  (segmentOn w cell lo hi lc uc).signedFlow_eq_inertia_diff

/-- Every singular rational parameter in `cell` lies in an isolated crossing event of `segmentOn`. -/
theorem segmentOn_completeness {budget : Nat} (w : IsolatedPieceWitness budget piece hermitian)
    (cell : Interval.Proper.Cell)
    (lo : piece.start ≤ cell.interval.lower) (hi : cell.interval.upper ≤ piece.stop)
    (lc : scalarDeterminant n (piece.eval cell.interval.lower) ≠ 0)
    (uc : scalarDeterminant n (piece.eval cell.interval.upper) ≠ 0)
    (t : Rational) (inside : cell.interval.lower ≤ t ∧ t ≤ cell.interval.upper)
    (detZero : scalarDeterminant n (piece.eval t) = 0) :
    ∃ ev ∈ (segmentOn w cell lo hi lc uc).events,
      ev.lower ≤ t ∧ t ≤ ev.upper ∧ ev.factor.eval ⟨t, 0⟩ = 0 :=
  (segmentOn w cell lo hi lc uc).completeness t inside detZero

/-- Compute the successful full-piece segment at the sufficient depth. -/
def segment {budget : Nat} (w : IsolatedPieceWitness budget piece hermitian)
    (ordered : piece.start < piece.stop)
    (lc : scalarDeterminant n (piece.eval piece.start) ≠ 0)
    (uc : scalarDeterminant n (piece.eval piece.stop) ≠ 0) :
    IsolatedSegment piece hermitian piece.start piece.stop ordered.le :=
  segmentOn w ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩ le_rfl le_rfl lc uc

/-- Exact readback: `segment` is the certified output returned by `prepare` on the whole piece. -/
theorem segment_eq_prepare {budget : Nat} (w : IsolatedPieceWitness budget piece hermitian)
    (ordered : piece.start < piece.stop)
    (lc : scalarDeterminant n (piece.eval piece.start) ≠ 0)
    (uc : scalarDeterminant n (piece.eval piece.stop) ≠ 0) :
    let cell : Interval.Proper.Cell := ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩
    let nz := Basic.DensePolynomial.isZero_false_of_eval_ne (fun h => lc ((realEventPolynomial_zero piece _).mp h))
    let depth := Geometric.Depth.geometricDepth (piece.stop - piece.start) w.cellWidth
    prepare piece hermitian budget nz depth cell = .certified (segment w ordered lc uc) :=
  segmentOn_eq_prepare w ⟨⟨piece.start, piece.stop, ordered.le⟩, ordered⟩ le_rfl le_rfl lc uc

/-- The signed flow of `segment` equals the piece's endpoint negative-inertia drop. -/
theorem segment_signedFlow {budget : Nat} (w : IsolatedPieceWitness budget piece hermitian)
    (ordered : piece.start < piece.stop)
    (lc : scalarDeterminant n (piece.eval piece.start) ≠ 0)
    (uc : scalarDeterminant n (piece.eval piece.stop) ≠ 0) :
    (segment w ordered lc uc).signedFlow =
      ((Diagonalization.build (piece.eval piece.start)
        (piece.eval_hermitian hermitian piece.start)).signCounts.negative : Int) -
      ((Diagonalization.build (piece.eval piece.stop)
        (piece.eval_hermitian hermitian piece.stop)).signCounts.negative : Int) :=
  (segment w ordered lc uc).signedFlow_eq_inertia_diff

/-- Every singular rational parameter on `piece` lies in an isolated crossing event of `segment`. -/
theorem segment_completeness {budget : Nat} (w : IsolatedPieceWitness budget piece hermitian)
    (ordered : piece.start < piece.stop)
    (lc : scalarDeterminant n (piece.eval piece.start) ≠ 0)
    (uc : scalarDeterminant n (piece.eval piece.stop) ≠ 0)
    (t : Rational) (inside : piece.start ≤ t ∧ t ≤ piece.stop)
    (detZero : scalarDeterminant n (piece.eval t) = 0) :
    ∃ ev ∈ (segment w ordered lc uc).events,
      ev.lower ≤ t ∧ t ≤ ev.upper ∧ ev.factor.eval ⟨t, 0⟩ = 0 :=
  (segment w ordered lc uc).completeness t inside detZero

/-- Compute the full-piece mesh using only a uniform lower bound for the inverse gap.
All subdivision and clearance budgets are derived from the path data; zero-width pieces use a single cell. -/
def meshOfUniformGap (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (ordered : piece.start ≤ piece.stop) (gap : Rational) (positive : 0 < gap)
    (uniform : ∀ t, piece.start ≤ t ∧ t ≤ piece.stop →
      ∃ clear : Diagonalization.EndpointClear (piece.prepareAt hermitian t).diagonalization,
        gap ≤ clear.inverse.inertiaRadiusSq) : PieceCellMesh piece :=
  if hLt : piece.start < piece.stop then
    let w := IsolatedPieceWitness.ofUniformClearance 0 piece hermitian ordered gap positive uniform
    have regular (t : Rational) (inside : piece.start ≤ t ∧ t ≤ piece.stop) :
        scalarDeterminant n (piece.eval t) ≠ 0 := by
      obtain ⟨clear, _⟩ := uniform t inside
      exact determinant_ne_zero_of_endpointClear t clear
    meshOfIsolatedSegment
      (segment w hLt (regular _ ⟨le_rfl, ordered⟩) (regular _ ⟨ordered, le_rfl⟩)) le_rfl le_rfl
  else
    .single ⟨piece.start, piece.stop, ordered, le_rfl, le_rfl⟩

/-- Every rational parameter in every cell of `meshOfUniformGap` is nonsingular. -/
theorem meshOfUniformGap_all_clear (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (ordered : piece.start ≤ piece.stop) (gap : Rational) (positive : 0 < gap)
    (uniform : ∀ t, piece.start ≤ t ∧ t ≤ piece.stop →
      ∃ clear : Diagonalization.EndpointClear (piece.prepareAt hermitian t).diagonalization,
        gap ≤ clear.inverse.inertiaRadiusSq)
    {cell : ParameterCell piece}
    (_mem : cell ∈ (meshOfUniformGap piece hermitian ordered gap positive uniform).cells)
    {t : Rational} (inside : cell.lower ≤ t ∧ t ≤ cell.upper) :
    scalarDeterminant n (piece.eval t) ≠ 0 := by
  obtain ⟨clear, _⟩ := uniform t ⟨cell.lower_in_piece.trans inside.1, inside.2.trans cell.upper_in_piece⟩
  exact determinant_ne_zero_of_endpointClear t clear

/-- Under a uniform gap lower bound, the full-piece signed spectral flow vanishes. -/
theorem segment_ofUniformGap_signedFlow_zero (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (ordered : piece.start < piece.stop) (gap : Rational) (positive : 0 < gap)
    (uniform : ∀ t, piece.start ≤ t ∧ t ≤ piece.stop →
      ∃ clear : Diagonalization.EndpointClear (piece.prepareAt hermitian t).diagonalization,
        gap ≤ clear.inverse.inertiaRadiusSq)
    (lc : scalarDeterminant n (piece.eval piece.start) ≠ 0)
    (uc : scalarDeterminant n (piece.eval piece.stop) ≠ 0) :
    (segment (IsolatedPieceWitness.ofUniformClearance 0 piece hermitian ordered.le gap positive uniform)
      ordered lc uc).signedFlow = 0 := by
  rw [segment_signedFlow, signCounts_eq_of_uniformClearance piece hermitian ordered.le positive uniform
    ⟨le_rfl, ordered.le⟩ ⟨ordered.le, le_rfl⟩]
  exact Int.sub_self _

end SturmMesh

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
