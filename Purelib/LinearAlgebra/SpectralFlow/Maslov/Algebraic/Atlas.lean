module

public import Purelib.LinearAlgebra.Symplectic.CrossingForm
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.Inventory
public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.Kashiwara
public import Purelib.LinearAlgebra.Symplectic.FrameClosure
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Local symplectic charts and the endpoint signature corrections of a finite Maslov atlas. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.Symplectic
open Purelib.LinearAlgebra.SpectralFlow.Algebraic
open Purelib.LinearAlgebra.Matrix.Hermitian.Path

set_option genInjectivity false in
/-- A polynomial frame piece and a constant symplectic chart clearing its vertical block. -/
structure ChartSegment (n : Nat) where
  /-- The piece in the original coordinates. -/ piece : LagrangianPiece n
  /-- The symplectic change of coordinates used throughout this piece. -/ chart : SymplecticBlock n
  /-- A Sturm check certifying nonsingularity of the transformed vertical block. -/
  clear : VerticalSturmClear (piece.applySymplectic chart)
  /-- The transformed crossing determinant is a nonzero polynomial. -/
  nonzero : (detPoly (crossingFormPiece (piece.applySymplectic chart))).isZero = false

constructive_injectivity ChartSegment

/-- The inertia signature of a polynomial crossing form evaluates the Wall index against the coordinate axes,
including at singular frames. -/
theorem crossingForm_signature_eq_wall {n : Nat} (q : LagrangianPiece n) (t : Rational)
    (inside : q.start ≤ t ∧ t ≤ q.stop) :
    let d := ((crossingFormPiece q).prepareAt (crossingFormPiece_hermitian q) t).diagonalization
    (d.signCounts.positive : Int) - d.signCounts.negative =
      kashiwaraIndex (LagrangianFrame.vertical n) (LagrangianFrame.horizontal n) (q.frameAt t inside) := by
  let F := q.frameAt t inside
  let p := crossingFormPiece q
  let h := crossingFormPiece_hermitian q
  have coordinates := q.frameAt_blocks t inside
  have eq : Matrix.Multiplication.mul (Matrix.Hermitian.adjoint F.y) F.x = p.eval t := by
    rw [coordinates.1, coordinates.2, crossingFormPiece_eval]
  rw [kashiwaraIndex_vertical_horizontal F]
  have eqSig {A B : Matrix Data.Gaussian.Basic.Canonical n} (e : A = B)
      (hA : Matrix.Hermitian.IsHermitian A) (hB : Matrix.Hermitian.IsHermitian B) :
      Matrix.Hermitian.signature A hA = Matrix.Hermitian.signature B hB := by cases e; rfl
  rw [eqSig eq (frameCrossingForm_hermitian F) (p.eval_hermitian h t)]
  exact (Matrix.Hermitian.signature_eq_counts _ (p.prepareAt h t).diagonalization).symm

namespace ChartSegment

variable {n : Nat} (seg : ChartSegment n)

/-- Signature of the chart crossing form at the actual parameter, including its nullity. -/
def signatureAt (t : Rational) : Int :=
  let p := seg.piece.applySymplectic seg.chart
  let counts := ((crossingFormPiece p).prepareAt (crossingFormPiece_hermitian p) t).diagonalization.signCounts
  (counts.positive : Int) - counts.negative

/-- The vertical chart reference pulled back to the original ambient coordinates. -/
@[expose] def reference : LagrangianFrame n := (LagrangianFrame.vertical n).applySymplectic seg.chart.inverse

/-- The horizontal chart axis pulled back to the original coordinates. It is transverse along this segment. -/
@[expose] def complement : LagrangianFrame n := (LagrangianFrame.horizontal n).applySymplectic seg.chart.inverse

/-- The chart crossing signature is exactly the Wall index against its two coordinate axes. -/
theorem signatureAt_eq_wall (t : Rational) (inside : seg.piece.start ≤ t ∧ t ≤ seg.piece.stop) :
    seg.signatureAt t = kashiwaraIndex seg.reference seg.complement (seg.piece.frameAt t inside) := by
  have geometry := kashiwaraIndex_symplectic seg.chart seg.reference seg.complement (seg.piece.frameAt t inside)
  dsimp only [reference, complement] at geometry
  rw [LagrangianFrame.inverse_applySymplectic, LagrangianFrame.inverse_applySymplectic,
    ← seg.piece.frameAt_applySymplectic] at geometry
  exact (crossingForm_signature_eq_wall (seg.piece.applySymplectic seg.chart) t inside).trans geometry

/-- Wall correction from a reference in the ambient coordinates to this segment's chart reference. -/
def wallAtRel (ref : LagrangianFrame n) (t : Rational) (inside : seg.piece.start ≤ t ∧ t ≤ seg.piece.stop) : Int :=
  kashiwaraIndex ref seg.reference (seg.piece.frameAt t inside)

/-- Endpoint correction between the original vertical reference and the chart reference. -/
def wallAt (t : Rational) (inside : seg.piece.start ≤ t ∧ t ≤ seg.piece.stop) : Int :=
  seg.wallAtRel (LagrangianFrame.vertical n) t inside

/-- Twice the signed local count, with half-signature contributions at singular endpoints. -/
def localTwice : Int :=
  let p := seg.piece.applySymplectic seg.chart
  let inv := maslovPieceInventory p seg.nonzero
  let flow := (inv.inventory.events.map MatrixEvent.jump).sum
  let inward (negative : Nat) := (n : Int) - 2 * negative
  2 * flow + (seg.signatureAt seg.piece.stop - inward inv.leave) -
    (seg.signatureAt seg.piece.start - inward inv.enter)

/-- The event jumps and the two one-sided corrections telescope to the endpoint signature change. -/
theorem localTwice_eq : seg.localTwice = seg.signatureAt seg.piece.stop - seg.signatureAt seg.piece.start := by
  unfold localTwice
  dsimp only
  rw [FullMatrixInventory.sum_jumps]
  omega0

/-- Twice the signed count relative to a reference in the original ambient space. -/
def correctedTwiceRel (ref : LagrangianFrame n) : Int :=
  let p := seg.piece
  seg.localTwice + seg.wallAtRel ref p.stop ⟨p.ordered.le, le_rfl⟩ - seg.wallAtRel ref p.start ⟨le_rfl, p.ordered.le⟩

/-- The corrected count is the change of a single Wall index against the transverse chart complement. -/
theorem correctedTwiceRel_eq_complement (P : LagrangianFrame n) :
    seg.correctedTwiceRel P =
      kashiwaraIndex P seg.complement (seg.piece.frameAt seg.piece.stop ⟨seg.piece.ordered.le, le_rfl⟩) -
      kashiwaraIndex P seg.complement (seg.piece.frameAt seg.piece.start ⟨le_rfl, seg.piece.ordered.le⟩) := by
  let p := seg.piece
  let lo : p.start ≤ p.start ∧ p.start ≤ p.stop := ⟨le_rfl, p.ordered.le⟩
  let hi : p.start ≤ p.stop ∧ p.stop ≤ p.stop := ⟨p.ordered.le, le_rfl⟩
  have start := kashiwaraIndex_cocycle P seg.reference seg.complement (p.frameAt p.start lo)
  have stop := kashiwaraIndex_cocycle P seg.reference seg.complement (p.frameAt p.stop hi)
  unfold correctedTwiceRel wallAtRel
  dsimp only
  rw [seg.localTwice_eq, seg.signatureAt_eq_wall _ hi, seg.signatureAt_eq_wall _ lo]
  dsimp only [p, lo, hi] at start stop ⊢
  omega0

/-- Twice the segment count relative to the vertical frame. -/
@[expose] def correctedTwice : Int := seg.correctedTwiceRel (LagrangianFrame.vertical n)

/-- Changing the reference adds the endpoint difference of the Wall index, even at singular chart endpoints. -/
theorem correctedTwiceRel_change (P Q : LagrangianFrame n) :
    seg.correctedTwiceRel P - seg.correctedTwiceRel Q =
      kashiwaraIndex P Q (seg.piece.frameAt seg.piece.stop ⟨seg.piece.ordered.le, le_rfl⟩) -
      kashiwaraIndex P Q (seg.piece.frameAt seg.piece.start ⟨le_rfl, seg.piece.ordered.le⟩) := by
  have lo := kashiwaraIndex_cocycle P Q seg.reference (seg.piece.frameAt seg.piece.start ⟨le_rfl, seg.piece.ordered.le⟩)
  have hi := kashiwaraIndex_cocycle P Q seg.reference (seg.piece.frameAt seg.piece.stop ⟨seg.piece.ordered.le, le_rfl⟩)
  unfold correctedTwiceRel wallAtRel
  dsimp only
  omega0

end ChartSegment

set_option genInjectivity false in
/-- Nonempty finite list of charts whose original frame pieces form a matched path. -/
structure SymplecticAtlas (n : Nat) where
  /-- The chart on the first piece. -/ first : ChartSegment n
  /-- The remaining charts, in traversal order. -/ tail : List (ChartSegment n)
  /-- Endpoint matching is checked in the original coordinates of the path. -/
  path : LagrangianPath (first.piece :: tail.map ChartSegment.piece)

constructive_injectivity SymplecticAtlas

/-- Twice the corrected chart count for a displayed reference frame in the original ambient space. -/
@[expose] def atlasMaslovTotalTwiceRel {n : Nat} (atlas : SymplecticAtlas n) (P : LagrangianFrame n) : Int :=
  atlas.first.correctedTwiceRel P + (atlas.tail.map (fun s => s.correctedTwiceRel P)).sum

private theorem chart_changes_telescope {n : Nat} (P Q : LagrangianFrame n) (first : ChartSegment n)
    (tail : List (ChartSegment n)) (path : LagrangianPath (first.piece :: tail.map ChartSegment.piece)) :
    (first.correctedTwiceRel P + (tail.map (fun s => s.correctedTwiceRel P)).sum) -
      (first.correctedTwiceRel Q + (tail.map (fun s => s.correctedTwiceRel Q)).sum) =
      kashiwaraIndex P Q path.stopFrame - kashiwaraIndex P Q path.startFrame := by
  induction tail generalizing first with
  | nil =>
    cases path
    rw [List.map_nil, List.map_nil, List.sum_nil, add_zero, add_zero]
    exact first.correctedTwiceRel_change P Q
  | cons next tail ih =>
    cases path with
    | cons p q bounds matchX matchY rest =>
      have join : first.piece.frameAt first.piece.stop ⟨first.piece.ordered.le, le_rfl⟩ = rest.startFrame :=
        LagrangianFrame.eq_of_blocks
          (((first.piece.frameAt_blocks _ _).1.trans matchX).trans (next.piece.frameAt_blocks _ _).1.symm)
          (((first.piece.frameAt_blocks _ _).2.trans matchY).trans (next.piece.frameAt_blocks _ _).2.symm)
      have head := first.correctedTwiceRel_change P Q
      rw [join] at head
      have remaining := ih next rest
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      change (first.correctedTwiceRel P + (next.correctedTwiceRel P + _)) -
        (first.correctedTwiceRel Q + (next.correctedTwiceRel Q + _)) =
        kashiwaraIndex P Q rest.stopFrame - kashiwaraIndex P Q
          (first.piece.frameAt first.piece.start ⟨le_rfl, first.piece.ordered.le⟩)
      omega0

/-- Only the two outer endpoint frames contribute to a change of reference over an entire matched atlas. -/
theorem atlasMaslovTotalTwiceRel_change {n : Nat} (atlas : SymplecticAtlas n) (P Q : LagrangianFrame n) :
    atlasMaslovTotalTwiceRel atlas P - atlasMaslovTotalTwiceRel atlas Q =
      kashiwaraIndex P Q atlas.path.stopFrame - kashiwaraIndex P Q atlas.path.startFrame :=
  chart_changes_telescope P Q atlas.first atlas.tail atlas.path

/-- Relating the endpoint frames by any right change of basis makes the doubled atlas index
independent of the reference, with no determinant-norm restriction on the basis change. -/
theorem atlasMaslovTotalTwiceRel_eq_of_rightMul {n : Nat} (atlas : SymplecticAtlas n)
    (R : Matrix Data.Gaussian.Basic.Canonical n)
    (hx : atlas.path.stopX = Matrix.Multiplication.mul atlas.path.startX R)
    (hy : atlas.path.stopY = Matrix.Multiplication.mul atlas.path.startY R)
    (P Q : LagrangianFrame n) :
    atlasMaslovTotalTwiceRel atlas P = atlasMaslovTotalTwiceRel atlas Q := by
  let p := atlas.first.piece
  let q := atlas.path.lastPiece
  have start := p.frameAt_blocks p.start ⟨le_rfl, p.ordered.le⟩
  have stop := q.frameAt_blocks q.stop ⟨q.ordered.le, le_rfl⟩
  have bx : atlas.path.stopFrame.x = Matrix.Multiplication.mul atlas.path.startFrame.x R :=
    stop.1.trans (hx.trans (congrArg (fun M => Matrix.Multiplication.mul M R) start.1.symm))
  have by' : atlas.path.stopFrame.y = Matrix.Multiplication.mul atlas.path.startFrame.y R :=
    stop.2.trans (hy.trans (congrArg (fun M => Matrix.Multiplication.mul M R) start.2.symm))
  have equal := kashiwaraIndex_rightMul P Q atlas.path.startFrame atlas.path.stopFrame R bx by'
  have change := atlasMaslovTotalTwiceRel_change atlas P Q
  rw [equal, sub_self] at change
  omega0

/-- Closing up to a right change of frame makes the doubled atlas index independent of the reference. -/
theorem atlasMaslovTotalTwiceRel_eq_of_closed {n : Nat} (atlas : SymplecticAtlas n)
    (closed : LagrangianPath.FrameClosure atlas.path) (P Q : LagrangianFrame n) :
    atlasMaslovTotalTwiceRel atlas P = atlasMaslovTotalTwiceRel atlas Q :=
  atlasMaslovTotalTwiceRel_eq_of_rightMul atlas closed.basis closed.horizontal closed.vertical P Q

/-- Sum exact doubled contributions before dividing, so half-signatures at switches combine. -/
@[expose] def atlasMaslovTotalTwice {n : Nat} (atlas : SymplecticAtlas n) : Int :=
  atlasMaslovTotalTwiceRel atlas (LagrangianFrame.vertical n)

/-- The doubled vertical index sums the corrected contributions in their original chart order. -/
theorem atlasMaslovTotalTwice_eq_sum {n : Nat} (atlas : SymplecticAtlas n) :
    atlasMaslovTotalTwice atlas = atlas.first.correctedTwice + (atlas.tail.map ChartSegment.correctedTwice).sum := by
  unfold atlasMaslovTotalTwice atlasMaslovTotalTwiceRel ChartSegment.correctedTwice
  rfl

/-- Integer Maslov count of a charted path with endpoints transverse to the vertical reference.

The doubled count retains the separate half-signature corrections until all charts have contributed. -/
@[expose] def atlasMaslovTotal {n : Nat} (atlas : SymplecticAtlas n)
    (_start : scalarDeterminant n atlas.path.startX ≠ 0) (_stop : scalarDeterminant n atlas.path.stopX ≠ 0) : Int :=
  atlasMaslovTotalTwice atlas / 2

end Purelib.LinearAlgebra.SpectralFlow.Maslov
