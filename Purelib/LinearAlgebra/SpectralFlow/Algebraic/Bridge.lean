module

public import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Chain
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.SturmMesh.Path
import Purelib.LinearAlgebra.SpectralFlow.Clusters.SturmMesh.EventCount
import Purelib.LinearAlgebra.SpectralFlow.Clusters.SturmMesh.Peeling
import Purelib.Tactic.QuotientFreeOmega
import Purelib.RootIsolation.Sturm.Count.Comparison
import Purelib.Polynomial.Dense.Rational.Divisibility
import Purelib.Polynomial.Dense.Rational.Nonzero.Witness

/-! Comparison of algebraic matrix inventories with isolated Sturm mesh segments and paths. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Algebraic

open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.Data.Rat.Fraction (Rational)
open Clusters (realEventPolynomial)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Divisibility (natDegree_eq_add_of_eval_mul)
open Purelib.Polynomial.Dense.Rational.Nonzero.Witness (isZero_of_all_zero)

/-- The mesh event polynomial reads the square of the signed determinant on the rational axis. -/
theorem realEventPolynomial_eq_square_eval {n : Nat} (piece : RawPiece n) (h : CoefficientHermitian piece)
    (t : Rational) : (realEventPolynomial piece).eval t = (detPoly piece).eval t * (detPoly piece).eval t := by
  rw [Clusters.realEventPolynomial_eval, detPoly_eval, Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical]
  change _ * _ + (scalarDeterminant n (piece.eval t)).im * _ = _
  rw [hermitian_determinant_im_zero (piece.eval_hermitian h t), zero_mul, add_zero]

/-- The mesh event polynomial has twice the signed determinant's natural degree, even on identically singular pieces. -/
theorem realEventPolynomial_degree {n : Nat} (piece : RawPiece n) (h : CoefficientHermitian piece) :
    (realEventPolynomial piece).natDegree = (detPoly piece).natDegree + (detPoly piece).natDegree := by
  have square := realEventPolynomial_eq_square_eval piece h
  cases z : (detPoly piece).isZero with
  | false => exact natDegree_eq_add_of_eval_mul z z square
  | true =>
    have meshZero := isZero_of_all_zero (realEventPolynomial piece)
      (fun x => (square x).trans (by rw [DensePolynomial.eval_eq_zero_of_isZero z, zero_mul]))
    unfold DensePolynomial.natDegree
    rw [DensePolynomial.degreeCount_eq_zero_of_isZero meshZero,
      DensePolynomial.degreeCount_eq_zero_of_isZero z]

/-- The signed determinant and the mesh event polynomial count the same distinct algebraic crossing parameters. -/
theorem detPoly_count_eq_realEventPolynomial {n : Nat} (p : RawPiece n) (h : CoefficientHermitian p)
    (c : Purelib.Data.Rat.Interval.Proper.Cell) (lo : (detPoly p).eval c.interval.lower ≠ 0)
    (hi : (detPoly p).eval c.interval.upper ≠ 0) :
    Purelib.RootIsolation.Sturm.Count.Basic.cellCount2 (detPoly p) c =
      Purelib.RootIsolation.Sturm.Count.Basic.cellCount2 (realEventPolynomial p) c :=
  Purelib.RootIsolation.Sturm.Count.count_eq_of_eval_square (realEventPolynomial_eq_square_eval p h) c lo hi

/-- On a regular subinterval the algebraic event sum agrees with the isolated Sturm mesh segment. -/
theorem matrixInventory_signedFlow_eq_segmentOn {n budget : Nat} {p : RawPiece n} {h : CoefficientHermitian p}
    (w : IsolatedPieceWitness budget p h) (c : Purelib.Data.Rat.Interval.Proper.Cell)
    (left : p.start ≤ c.interval.lower) (right : c.interval.upper ≤ p.stop)
    (lo : (detPoly p).eval c.interval.lower ≠ 0) (hi : (detPoly p).eval c.interval.upper ≠ 0) :
    ((matrixInventory p h c lo hi).events.map MatrixEvent.jump).sum =
      (Clusters.SturmMesh.segmentOn w c left right (fun z => lo ((detPoly_zero_iff p h _).mpr z))
        (fun z => hi ((detPoly_zero_iff p h _).mpr z))).signedFlow :=
  (matrixInventory p h c lo hi).total.trans (Clusters.SturmMesh.segmentOn_signedFlow w c left right _ _).symm

/-- On each checked subinterval both algorithms return exactly the same number of isolated crossings. -/
theorem matrixInventory_eventCount_eq_segmentOn {n budget : Nat} {p : RawPiece n} {h : CoefficientHermitian p}
    (w : IsolatedPieceWitness budget p h) (c : Purelib.Data.Rat.Interval.Proper.Cell)
    (left : p.start ≤ c.interval.lower) (right : c.interval.upper ≤ p.stop)
    (lo : (detPoly p).eval c.interval.lower ≠ 0) (hi : (detPoly p).eval c.interval.upper ≠ 0) :
    (matrixInventory p h c lo hi).events.length =
      (Clusters.SturmMesh.segmentOn w c left right (fun z => lo ((detPoly_zero_iff p h _).mpr z))
        (fun z => hi ((detPoly_zero_iff p h _).mpr z))).events.length := by
  have a := (matrixInventory p h c lo hi).count
  have b := Clusters.SturmMesh.segmentOn_eventCount w c left right
    (fun z => lo ((detPoly_zero_iff p h _).mpr z)) (fun z => hi ((detPoly_zero_iff p h _).mpr z))
  have eq := detPoly_count_eq_realEventPolynomial p h c lo hi
  omega0

private theorem signed_nonzero {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p} {b : Nat}
    (w : IsolatedPieceWitness b p h) : (detPoly p).isZero = false := by
  obtain ⟨s, _⟩ := Crossings.findClearCut_eq_some_of_nonzero p.determinant w.detNonzero 0 1 (by decide)
  exact DensePolynomial.isZero_false_of_eval_ne
    (fun z => s.property.2.2 ((p.eval_determinant s.val).trans ((detPoly_zero_iff p h _).mp z)))

/-- Each piece of an isolated path has a nonzero signed determinant polynomial. -/
theorem detPoly_nonzero_of_isolatedPath {n b : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    {c : Chain (p :: tail)} (w : IsolatedPathWitnessFrom b c) :
    ∀ q ∈ p :: tail, (detPoly q).isZero = false := by
  induction w with
  | single pw =>
    intro q m
    cases m with
    | head => exact signed_nonzero pw
    | tail _ m => cases m
  | clearJoin pw _ _ _ ih | singularJoin pw _ _ _ _ _ ih =>
    intro q m
    cases m with
    | head => exact signed_nonzero pw
    | tail _ m => exact ih _ m

/-- On a checked isolated path, summing algebraic matrix crossings and joins recovers the Sturm mesh flow. -/
theorem chainMatrixTotal_eq_prepareInventory {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    {c : Chain (p :: tail)} (w : IsolatedPathWitness c) :
    chainMatrixTotal c (detPoly_nonzero_of_isolatedPath w.path) = (Clusters.SturmMesh.prepareInventory w).signedFlow :=
  (chain_matrix_algebraic_flow_eq c _
    (fun z => determinant_ne_zero_of_endpointClear p.start w.startClear ((detPoly_zero_iff p c.headHermitian _).mp z))
    (fun z => determinant_ne_zero_of_endpointClear c.lastPiece.stop w.endClear
      ((detPoly_zero_iff c.lastPiece c.lastHermitian _).mp z))).trans
      (Clusters.SturmMesh.prepareInventory_signedFlow w).symm

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Purelib.RootIsolation.Sturm.Count.Basic (cellCount2)
open Clusters.SturmMesh (prepareInventoryFrom segmentOn)

/-- The same ordered point realizes the mesh determinant quadrance when it realizes the signed determinant. -/
private def normRoot {n : Nat} (p : RawPiece n) (h : CoefficientHermitian p) {a b : Rational}
    (r : RationalOrderedRoot (detPoly p) a b) : RationalOrderedRoot (realEventPolynomial p) a b :=
  r.of_equation (q := realEventPolynomial p) (by
    change evalPolyRing r.embedding.ringMap (realEventPolynomial p) r.point = 0
    have eq (t : Rational) : (realEventPolynomial p).eval t = (detPoly p * detPoly p).eval t :=
      (realEventPolynomial_eq_square_eval p h t).trans (DensePolynomial.eval_mul _ _ _).symm
    rw [evalPolyRing_eval_congr charZero_rational r.embedding.ringMap r.point eq, evalPolyRing_mul charZero_rational,
      show evalPolyRing r.embedding.ringMap (detPoly p) r.point = 0 from r.is_root, zero_mul])

private theorem full_eventCount_eq_segmentOn {n budget : Nat} {p : RawPiece n} {h : CoefficientHermitian p}
    (w : IsolatedPieceWitness budget p h) (ordered : p.start < p.stop) (c : Interval.Proper.Cell)
    (left : p.start ≤ c.interval.lower) (right : c.interval.upper ≤ p.stop)
    (lc : scalarDeterminant n (p.eval c.interval.lower) ≠ 0)
    (uc : scalarDeterminant n (p.eval c.interval.upper) ≠ 0)
    (covers : ∀ r : RationalOrderedRoot (detPoly p) p.start p.stop,
      r.order.Lt (r.embedding.ringMap.toFun c.interval.lower) r.point ∧
      r.order.Lt r.point (r.embedding.ringMap.toFun c.interval.upper)) :
    (fullMatrixInventory p h ordered (signed_nonzero w)).inventory.events.length =
      (segmentOn w c left right lc uc).events.length := by
  let inv := fullMatrixInventory p h ordered (signed_nonzero w)
  have lo := fun z => lc ((detPoly_zero_iff p h _).mp z)
  have hi := fun z => uc ((detPoly_zero_iff p h _).mp z)
  have same := inv.interior.count_eq_of_covers c ⟨left, right⟩ lo hi covers
  have counts := inv.inventory.count
  have target := (matrixInventory p h c lo hi).count
  have actual := matrixInventory_eventCount_eq_segmentOn w c left right lo hi
  change inv.inventory.events.length = _
  omega0

private theorem count_from_eq_prepareInventoryFrom {n budget : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    {c : Chain (p :: tail)} (w : IsolatedPathWitnessFrom budget c) (start : Rational) (ge : p.start ≤ start)
    (lt : start < p.stop) (lc : scalarDeterminant n (p.eval start) ≠ 0)
    (uc : scalarDeterminant n (c.lastPiece.eval c.lastPiece.stop) ≠ 0)
    (covers : ∀ r : RationalOrderedRoot (detPoly p) p.start p.stop,
      r.order.Lt (r.embedding.ringMap.toFun start) r.point) :
    chainMatrixEventCount c (detPoly_nonzero_of_isolatedPath w) =
      (prepareInventoryFrom w start ge lt lc uc).eventCount := by
  induction w generalizing start with
  | @single p ordered h pw =>
    rw [chainMatrixEventCount_single, prepareInventoryFrom]
    exact full_eventCount_eq_segmentOn pw ordered ⟨⟨start, p.stop, lt.le⟩, lt⟩ ge le_rfl lc uc
      (fun r => ⟨covers r, r.below⟩)
  | @clearJoin p q tail ordered h joined entries rest pw clear _ tw ih =>
    have endClear := determinant_ne_zero_of_endpointClear p.stop clear
    have clearQ : scalarDeterminant n (q.eval q.start) ≠ 0 := by
      rw [← Purelib.LinearAlgebra.Matrix.matrix_ext entries]
      exact endClear
    rw [chainMatrixEventCount_cons, prepareInventoryFrom, IsolatedPathInventoryFrom.eventCount,
      ite_eq_right (fun z => endClear ((detPoly_zero_iff p h _).mp z)), Nat.add_zero]
    exact congrArg₂ Nat.add
      (full_eventCount_eq_segmentOn pw ordered ⟨⟨start, p.stop, lt.le⟩, lt⟩ ge le_rfl lc endClear
        (fun r => ⟨covers r, r.below⟩))
      (ih q.start le_rfl _ clearQ uc (fun r => r.above))
  | @singularJoin p q tail ordered h joined entries rest pw idx zero eq jw tw ih =>
    obtain ⟨L, leftOk, _⟩ := Crossings.findClearCut_eq_some_of_nonzero p.determinant pw.detNonzero start p.stop lt
    obtain ⟨R, rightOk, _⟩ := Crossings.findClearCut_eq_some_of_nonzero q.determinant tw.headDetNonzero
      q.start q.stop (chainHeadOrdered rest)
    rw [prepareInventoryFrom]
    split
    · rename_i miss
      rw [leftOk] at miss
      cases miss
    rename_i left leftLtStart leftLtStop leftReg leftHit
    split
    · rename_i miss
      rw [rightOk] at miss
      cases miss
    rename_i right rightGtStart rightLtStop rightReg rightHit
    obtain ⟨cert, ok, fitsL, fitsR⟩ := jw.resolve_cuts (Nat.le_refl _) left right
      (ge.trans leftLtStart.le) leftLtStop rightGtStart rightLtStop.le
    split
    · rename_i miss
      rw [ok] at miss
      cases miss
    · rename_i miss
      rw [ok] at miss
      cases miss
    rename_i model hit
    rw [hit] at ok
    cases ok.symm
    rw [IsolatedPathInventoryFrom.eventCount]
    have atJoin := cert.left.singular_at_join ⟨cert.cuts.leftCut_lt.le, le_rfl⟩
    rw [chainMatrixEventCount_cons, ite_eq_left ((detPoly_zero_iff p h _).mpr atJoin)]
    obtain ⟨lowClear, highClear⟩ := cert.cuts_regular
    have leftLt := leftLtStart.trans_le fitsL
    have rightLt := fitsR.trans_lt rightLtStop
    have first := full_eventCount_eq_segmentOn pw ordered ⟨⟨start, cert.cuts.leftCut, leftLt.le⟩, leftLt⟩
      ge cert.cuts.leftCut_lt.le lc lowClear (fun r => by
        refine ⟨covers r, ?_⟩
        rcases r.side_of_clear (fun z => lowClear ((detPoly_zero_iff p h _).mp z)) with good | bad
        · exact good
        · let sub : RationalOrderedRoot (realEventPolynomial p) cert.cuts.leftCut p.stop :=
            { normRoot p h r with above := bad }
          have atStop := cert.left.point_eq_of_root (c := ⟨⟨_, _, cert.cuts.leftCut_lt.le⟩, cert.cuts.leftCut_lt⟩)
            ⟨le_rfl, le_rfl⟩ (DensePolynomial.isZero_false_of_eval_ne
              (fun z => lowClear ((Clusters.realEventPolynomial_zero _ _).mp z))) sub
          exact (r.ne_endpoints.2 atStop).elim)
    have last := ih cert.cuts.rightCut cert.cuts.rightCut_gt.le rightLt highClear uc (fun r => by
      rcases r.side_of_clear (fun z => highClear ((detPoly_zero_iff q rest.headHermitian _).mp z)) with bad | good
      · let sub : RationalOrderedRoot (realEventPolynomial q) q.start cert.cuts.rightCut :=
          { normRoot q rest.headHermitian r with below := bad }
        have nz : (realEventPolynomial q).isZero = false := DensePolynomial.isZero_false_of_eval_ne
          (fun z => highClear ((Clusters.realEventPolynomial_zero q _).mp z))
        have atStart := cert.right.point_eq_of_root (c := ⟨⟨_, _, cert.cuts.rightCut_gt.le⟩, cert.cuts.rightCut_gt⟩)
          ⟨le_rfl, le_rfl⟩ nz sub
        exact (r.ne_endpoints.1 atStart).elim
      · exact good)
    exact congrArg₂ Nat.add (congrArg (· + 1) first) last

/-- Across a checked chain the actual algebraic and Sturm inventories count the same distinct events,
including a single event at each singular join. -/
theorem chainMatrixEventCount_eq_prepareInventory {n : Nat} {p : RawPiece n} {tail : List (RawPiece n)}
    {c : Chain (p :: tail)} (w : IsolatedPathWitness c) :
    chainMatrixEventCount c (detPoly_nonzero_of_isolatedPath w.path) =
      (Clusters.SturmMesh.prepareInventory w).eventCount :=
  count_from_eq_prepareInventoryFrom w.path _ le_rfl _ _ _ (fun r => r.above)

end Purelib.LinearAlgebra.SpectralFlow.Algebraic

end
