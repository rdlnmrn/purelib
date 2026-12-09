module

public import Purelib.LinearAlgebra.SpectralFlow.Branches.Inertia
public import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Piece
public import Purelib.RootIsolation.Sturm.Cut.Relation
import Purelib.LinearAlgebra.SpectralFlow.Scalar.Algebraic.Degree
import Purelib.LinearAlgebra.SpectralFlow.Branches.InertiaShift
import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.GapConstancy
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.MultiplicityBound
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.ActionGap
import Purelib.RootIsolation.Sturm.Count.RationalRoot
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Coefficients
import Purelib.LinearAlgebra.PolynomialMatrix.Pencil
import Purelib.LinearAlgebra.PolynomialMatrix.Determinant.Leading
import Purelib.Data.List.Map
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Characteristic root cuts of a rational Hermitian matrix and their exact multiplicities. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RootIsolation.Sturm.Cut
open Purelib.Data.List.Map
open Algebraic

variable {n : Nat}

/-- The polynomial matrix path whose value at `t` is the Hermitian shift `H - t I`. -/
def spectralPencil (H : SquareMatrix Canonical n) : RawPiece n :=
  ⟨-strictSpectralRadius H, strictSpectralRadius H, matrixOfFn fun r c => -(Pencil.coefficients H r c)⟩

namespace spectralPencil

/-- Evaluating the polynomial pencil gives the same matrix used by the inertia count. -/
theorem eval (H : SquareMatrix Canonical n) (t : Rational) : (spectralPencil H).eval t = shiftHermitian H t := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [RawPiece.eval, Evaluation.evalMatrix_apply, shiftHermitian, SquareMatrix.Arithmetic.add_apply,
    SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Multiplication.scaleIdentity_apply]
  change ((matrixOfFn fun r c => -((Pencil.coefficients H) r c)) i j).eval _ = _
  rw [matrixOfFn_apply, DensePolynomial.eval_neg, Pencil.eval_entry]
  ring1

/-- Coefficientwise Hermiticity follows from the real scalar shifts. -/
theorem hermitian {H : SquareMatrix Canonical n} (h : IsHermitian H) : CoefficientHermitian (spectralPencil H) :=
  (spectralPencil H).coefficientHermitian_of_eval fun t => eval H t ▸ isHermitian_shiftHermitian h t

/-- The signed characteristic determinant has degree at most the dimension. -/
theorem degree (H : SquareMatrix Canonical n) : (detPoly (spectralPencil H)).natDegree ≤ n := by
  let p := spectralPencil H
  have bound := Determinant.degreeAtMost n p.entries (by
    intro i j
    change Purelib.Polynomial.Dense.Leading.DegreeAtMost
      ((matrixOfFn fun r c => -((Pencil.coefficients H) r c)) i j) 1
    rw [matrixOfFn_apply]
    exact ⟨DensePolynomial.normalize_neg _, (DensePolynomial.degreeCount_neg _).le.trans
      ((Pencil.leading H).atMost i j).count_le⟩)
  have re := detPoly_degreeCount_le p
  have norm : p.determinant.normalize = p.determinant := bound.normalized
  have slots : p.determinant.coeffs.length ≤ n + 1 := by
    have count := bound.count_le
    change p.determinant.normalize.coeffs.length ≤ n + 1 at count
    rwa [norm] at count
  change (detPoly p).degreeCount - 1 ≤ n
  omega0

private theorem readings {H : SquareMatrix Canonical n} (h : IsHermitian H) (t : Rational) :
    ((spectralPencil H).prepareAt (hermitian h) t).diagonalization.signCounts =
      (Diagonalization.build (shiftHermitian H t) (isHermitian_shiftHermitian h t)).signCounts := by
  change (Diagonalization.build ((spectralPencil H).eval t) _).signCounts = _
  exact Crossings.signCounts_eq_of_matrix_eq (eval H t) _ _

private theorem regular {H : SquareMatrix Canonical n} (h : IsHermitian H) (t : Rational)
    (clear : zeroInertiaAt H h t = 0) : (detPoly (spectralPencil H)).eval t ≠ 0 := by
  intro root
  have det := (detPoly_zero_iff _ (hermitian h) t).mp root
  rw [eval] at det
  exact Crossings.scalarDeterminant_ne_zero_of_zero_eq_zero _ clear det

/-- A regular outer cell containing the full inertia change from zero to the matrix dimension. -/
def cell (H : SquareMatrix Canonical n) : Interval.Proper.Cell := by
  have pos := strictSpectralRadius_pos H
  have neg := Fraction.Order.Arithmetic.neg_lt_neg_direct pos
  rw [neg_zero] at neg
  exact ⟨⟨_, _, (neg.trans pos).le⟩, neg.trans pos⟩

end spectralPencil

/-- The ordered determinant inventory for the full spectral interval. -/
def spectralCuts (H : SquareMatrix Canonical n) (h : IsHermitian H) :
    MatrixInventory (spectralPencil H) (spectralPencil.hermitian h) (spectralPencil.cell H) :=
  matrixInventory _ _ _ (spectralPencil.regular h _ (inertiaAt_neg_strictRadius H h).2)
    (spectralPencil.regular h _ (inertiaAt_pos_strictRadius H h).2)

namespace spectralCuts

variable (H : SquareMatrix Canonical n) (h : IsHermitian H)

/-- The actual singleton cuts of the signed characteristic polynomial in increasing spectral order. -/
def cuts : List SingletonCut := (spectralCuts H h).detInventory.cuts

/-- Every cut listed in `spectralCuts.cuts H h` has defining polynomial `detPoly (spectralPencil H)`. -/
theorem cuts_poly {c : SingletonCut} (m : c ∈ cuts H h) : c.poly = detPoly (spectralPencil H) := by
  unfold cuts Scalar.AlgebraicInventory.cuts at m
  rcases mem_map.mp m with ⟨_, _, hEq⟩
  rw [← hEq]; rfl

/-- Successive distinct characteristic roots are strictly ordered by rational separators. -/
theorem ordered : (cuts H h).Pairwise CutLt :=
  (spectralCuts H h).detInventory.separated.imp fun {a b} le =>
    ⟨a.cell.interval.upper, a.inside_self.2, SingletonCut.gt_of_le le b.inside_self.1⟩

/-- The retained determinant orders in the same order as the distinct cuts. -/
@[expose] def multiplicities : List Nat := (spectralCuts H h).events.map MatrixEvent.detOrder

/-- Each cached determinant order is the exact multiplicity of the corresponding scalar cut. -/
theorem multiplicities_eq : multiplicities H h = (cuts H h).map SingletonCut.multiplicity := by
  let inv := spectralCuts H h
  have scalar := congrArg (List.map Scalar.AlgebraicEvent.order) inv.events_det
  rw [map_map] at scalar
  change inv.events.map (Scalar.AlgebraicEvent.order ∘ MatrixEvent.detEvent) = _
  rw [scalar, cuts, Scalar.AlgebraicInventory.cuts, map_map]
  apply map_congr_left
  intro e _
  obtain ⟨r⟩ := e.inhabited
  exact (e.factor r).2.2.unique r.order.charZero (e.toCut.multiplicity_spec r).2.2

private theorem orders :
    ((spectralCuts H h).events.map MatrixEvent.detOrder).sum = ((cuts H h).map SingletonCut.multiplicity).sum :=
  congrArg List.sum (multiplicities_eq H h)

private theorem total_jump : ((spectralCuts H h).events.map MatrixEvent.jump).sum = -(n : Int) := by
  rw [(spectralCuts H h).total]
  have lower := (congrArg SignCounts.negative (spectralPencil.readings h (-strictSpectralRadius H))).trans
    (inertiaAt_neg_strictRadius H h).1
  have upper := (congrArg SignCounts.negative (spectralPencil.readings h (strictSpectralRadius H))).trans
    (inertiaAt_pos_strictRadius H h).1
  change (((spectralPencil H).prepareAt _ (-strictSpectralRadius H)).diagonalization.signCounts.negative : Int) -
    (((spectralPencil H).prepareAt _ (strictSpectralRadius H)).diagonalization.signCounts.negative : Int) = _
  rw [lower, upper, Int.natCast_zero, Int.zero_sub]

/-- The exact characteristic root multiplicities sum to the matrix dimension, including in dimension zero. -/
theorem sum_eq : ((cuts H h).map SingletonCut.multiplicity).sum = n := by
  have lower := (spectralCuts H h).abs_total_le_sum_detOrders
  rw [total_jump H h, Int.natAbs_neg, Int.natAbs_natCast, orders H h] at lower
  have upper := (spectralCuts H h).detInventory.sum_multiplicity_le_degree
  exact Nat.le_antisymm (upper.trans (spectralPencil.degree H)) lower

/-- Every characteristic root in any finite ordered extension lies in a listed spectral cut,
regardless of the rational interval supplied with the root. -/
theorem covers {a b : Rational}
    (r : Purelib.Algebra.Galois.RationalOrderedRoot (detPoly (spectralPencil H))
      a b) :
    ∃ c ∈ cuts H h, r.order.Lt (r.embedding.ringMap.toFun c.cell.interval.lower) r.point ∧
      r.order.Lt r.point (r.embedding.ringMap.toFun c.cell.interval.upper) := by
  apply (spectralCuts H h).detInventory.covers_of_full_degree
    (.inl (spectralPencil.regular h _ (inertiaAt_neg_strictRadius H h).2)) _ r
  exact (spectralPencil.degree H).trans_eq (sum_eq H h).symm

/-- Each spectral crossing gains exactly its algebraic multiplicity in negative inertia.
The endpoint gain exhausts the degree bound, so every local jump bound is sharp. -/
theorem jump_eq_neg_order {e : MatrixEvent (spectralPencil H) (spectralPencil.hermitian h)}
    (m : e ∈ (spectralCuts H h).events) : e.jump = -(e.detOrder : Int) := by
  let inv := spectralCuts H h
  let E := MatrixEvent (spectralPencil H) (spectralPencil.hermitian h)
  have bound (x : E) : -(x.detOrder : Int) ≤ x.jump := by
    have magnitude := x.abs_jump_le_detOrder
    generalize x.jump = j at magnitude ⊢
    cases j with
    | ofNat k => exact Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.natCast_nonneg k)
    | negSucc k =>
      change k + 1 ≤ x.detOrder at magnitude
      exact Int.neg_le_neg (Int.ofNat_le.mpr magnitude)
  have totalBound (xs : List E) : -((xs.map MatrixEvent.detOrder).sum : Int) ≤ (xs.map MatrixEvent.jump).sum := by
    induction xs with
    | nil => exact Int.le_refl 0
    | cons x xs ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Int.natCast_add]
      have step := bound x
      omega0
  have tight (xs : List E) (eq : (xs.map MatrixEvent.jump).sum = -((xs.map MatrixEvent.detOrder).sum : Int))
      (em : e ∈ xs) : e.jump = -(e.detOrder : Int) := by
    induction xs with
    | nil => cases em
    | cons x xs ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Int.natCast_add] at eq
      have left := bound x
      have right := totalBound xs
      cases em with
      | head => omega0
      | tail _ t => exact ih (by omega0) t
  apply tight inv.events _ m
  rw [total_jump H h, orders H h, sum_eq H h]

open Purelib.RootIsolation.Sturm
open Purelib.Algebra.Galois

private theorem neg_eq_on_gap {a b : Rational} (ab : a ≤ b)
    (clear : (detPoly (spectralPencil H)).eval a ≠ 0 ∨ (detPoly (spectralPencil H)).eval b ≠ 0)
    (empty : Count.Basic.sturmRootCount2 (detPoly (spectralPencil H)) a b = 0) :
    negInertiaAt H h a = negInertiaAt H h b := by
  have eq := inertia_eq_of_sturm_count_zero _ (spectralPencil.hermitian h) ab clear empty
  exact congrArg SignCounts.negative
    ((spectralPencil.readings h a).symm.trans (eq.trans (spectralPencil.readings h b)))

private theorem inertia_sides (e : Scalar.AlgebraicEvent (detPoly (spectralPencil H))) (x : Rational) :
    (e.toCut.compareRat x = .lt → negInertiaAt H h e.cell.interval.upper ≤ negInertiaAt H h x) ∧
    (e.toCut.compareRat x = .gt → negInertiaAt H h x ≤ negInertiaAt H h e.cell.interval.lower) := by
  let c := e.toCut
  obtain ⟨r⟩ := c.inhabited
  constructor
  · intro cmp
    by_cases after : e.cell.interval.upper ≤ x
    · exact negInertiaAt_mono _ _ after
    have lower : e.cell.interval.lower < x := by
      apply lt_of_not_ge
      intro le
      cases cmp.symm.trans (SingletonCut.gt_of_le le c.inside_self.1)
    let left : Interval.Proper.Cell := ⟨⟨_, x, lower.le⟩, lower⟩
    let w : RationalOrderedRoot c.poly left.interval.lower x :=
      { r with below := (c.compareRat_lt_iff x r).mp cmp }
    have upper := (lt_of_not_ge after).le
    have split := Count.singleton_subcell (c := left) c.singleton (.inl c.lowerClear) ⟨le_rfl, upper⟩ w
    exact (neg_eq_on_gap H h upper (.inr e.upperClear) split.2.2.2.2).symm.le
  · intro cmp
    by_cases before : x ≤ e.cell.interval.lower
    · exact negInertiaAt_mono _ _ before
    have upper : x < e.cell.interval.upper := by
      apply lt_of_not_ge
      intro le
      cases cmp.symm.trans (SingletonCut.lt_of_le c.inside_self.2 le)
    let right : Interval.Proper.Cell := ⟨⟨x, _, upper.le⟩, upper⟩
    let w : RationalOrderedRoot c.poly x right.interval.upper :=
      { r with above := (c.compareRat_gt_iff x r).mp cmp }
    have lower := (lt_of_not_ge before).le
    have split := Count.singleton_subcell (c := right) c.singleton (.inl c.lowerClear) ⟨lower, le_rfl⟩ w
    exact (neg_eq_on_gap H h lower (.inl e.lowerClear) split.2.2.2.1).symm.le

/-- Sum the cached determinant orders of the characteristic roots strictly below a rational threshold. -/
def below (x : Rational) : Nat :=
  ((spectralCuts H h).events.map fun e => if e.detEvent.toCut.compareRat x = .lt then e.detOrder else 0).sum

private theorem below_eq_of_equal_side (x : Rational)
    (atRoot : ∀ e : Scalar.AlgebraicEvent (detPoly (spectralPencil H)), e.toCut.compareRat x = .eq →
      negInertiaAt H h x ≤ negInertiaAt H h e.cell.interval.lower) : below H h x = negInertiaAt H h x := by
  let inv := spectralCuts H h
  let N := negInertiaAt H h
  let cap (t : Rational) : Int := -((min (N t) (N x) : Nat) : Int)
  let weight (e : MatrixEvent (spectralPencil H) (spectralPencil.hermitian h)) : Nat :=
    if e.detEvent.toCut.compareRat x = .lt then e.detOrder else 0
  have gain (e) (em : e ∈ inv.events) : (weight e : Int) =
      cap e.detEvent.cell.interval.lower - cap e.detEvent.cell.interval.upper := by
    let l := e.detEvent.cell.interval.lower
    let u := e.detEvent.cell.interval.upper
    have mono : N l ≤ N u := negInertiaAt_mono _ _ e.detEvent.cell.proper.le
    have localOrder := jump_eq_neg_order H h em
    change (e.lowerNeg : Int) - e.upperNeg = _ at localOrder
    have low : e.lowerNeg = N l := e.lowerNeg_eq.trans (congrArg SignCounts.negative (spectralPencil.readings h l))
    have high : e.upperNeg = N u := e.upperNeg_eq.trans (congrArg SignCounts.negative (spectralPencil.readings h u))
    rw [low, high] at localOrder
    change ((if e.detEvent.toCut.compareRat x = .lt then e.detOrder else 0 : Nat) : Int) =
      -((min (N l) (N x) : Nat) : Int) - -((min (N u) (N x) : Nat) : Int)
    by_cases lt : e.detEvent.toCut.compareRat x = .lt
    · have le := (inertia_sides H h e.detEvent x).1 lt
      have belowUpper : N u ≤ N x := le
      rw [ite_eq_left lt, Nat.min_eq_left (mono.trans belowUpper), Nat.min_eq_left belowUpper]
      have flip {a b d : Int} (eq : a - b = -d) : d = -a - -b := by omega0
      exact flip localOrder
    · have le : N x ≤ N l := by
        cases cmp : e.detEvent.toCut.compareRat x with
        | lt => exact (lt cmp).elim
        | eq => exact atRoot _ cmp
        | gt => exact (inertia_sides H h e.detEvent x).2 cmp
      rw [ite_eq_right lt, Nat.min_eq_right le, Nat.min_eq_right (le.trans mono)]
      omega0
  let delta := fun (e : Scalar.AlgebraicEvent (detPoly (spectralPencil H))) =>
    cap e.cell.interval.lower - cap e.cell.interval.upper
  have castSum (es : List (MatrixEvent (spectralPencil H) (spectralPencil.hermitian h))) :
      ((es.map weight).sum : Int) = (es.map (fun e => (weight e : Int))).sum := by
    induction es with
    | nil => rfl
    | cons e es ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Int.natCast_add, ih]
  have eq : ((inv.events.map weight).sum : Int) = (inv.detInventory.events.map delta).sum := by
    rw [castSum, ← inv.events_det, map_map]
    exact congrArg List.sum (map_congr_left gain)
  have low := inertiaAt_neg_strictRadius H h
  have high := inertiaAt_pos_strictRadius H h
  have telescope := inv.detInventory.sum_drops (spectralPencil.regular h _ low.2)
    (spectralPencil.regular h _ high.2) cap (fun le l _ z =>
      congrArg (fun k : Nat => -((min k (N x) : Nat) : Int)) (neg_eq_on_gap H h le (.inl l) z))
  have result := eq.trans telescope
  have bounded : N x ≤ n := by have total := inertiaAt_total H h x; dsimp only [N]; omega0
  change ((below H h x : Nat) : Int) = -((min (negInertiaAt H h (-strictSpectralRadius H)) (N x) : Nat) : Int) -
    -((min (negInertiaAt H h (strictSpectralRadius H)) (N x) : Nat) : Int) at result
  rw [low.1, high.1, Nat.min_eq_left (Nat.zero_le _), Nat.min_eq_right bounded] at result
  change below H h x = N x
  omega0

/-- The total multiplicity strictly below any rational threshold equals the negative inertia of the shifted matrix.
A root at the threshold is excluded, with its entire multiplicity. -/
theorem below_eq (x : Rational) : below H h x = negInertiaAt H h x := by
  obtain ⟨t, less, same⟩ := exists_left_same_negInertiaAt H h x
  apply below_eq_of_equal_side
  intro e eq
  obtain ⟨r⟩ := e.inhabited
  have after : e.toCut.compareRat t = .gt := by
    apply (e.toCut.compareRat_gt_iff t r).mpr
    rw [(e.toCut.compareRat_eq_iff x r).mp eq]
    exact r.embedding.lt ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff _ _).mpr less)
  exact same ▸ (inertia_sides H h e t).2 after

/-- The characteristic roots strictly below zero account for exactly the negative inertia of the original matrix. -/
theorem negative_eq : below H h 0 = (Diagonalization.build H h).signCounts.negative :=
  (below_eq H h 0).trans (negInertiaAt_zero_eq H h)

private theorem count_eq_cuts_sum (ord : Ordering) (x : Rational) :
    ((spectralCuts H h).events.map fun e => if e.detEvent.toCut.compareRat x = ord then e.detOrder else 0).sum =
      ((cuts H h).map fun c => if c.compareRat x = ord then c.multiplicity else 0).sum := by
  let inv := spectralCuts H h
  unfold cuts
  rw [Scalar.AlgebraicInventory.cuts, map_map, ← inv.events_det, map_map]
  apply congrArg List.sum
  apply map_congr_left
  intro e _
  obtain ⟨r⟩ := e.detEvent.inhabited
  have hOrd : e.detOrder = e.detEvent.toCut.multiplicity :=
    (e.detEvent.factor r).2.2.unique r.order.charZero (e.detEvent.toCut.multiplicity_spec r).2.2
  change (if e.detEvent.toCut.compareRat x = ord then e.detOrder else 0) =
    if e.detEvent.toCut.compareRat x = ord then e.detEvent.toCut.multiplicity else 0
  rw [hOrd]

/-- `below H h x` equals the sum of multiplicities of distinct spectral cuts strictly below `x`. -/
theorem below_eq_cuts_sum (x : Rational) :
    below H h x = ((cuts H h).map fun c => if c.compareRat x = .lt then c.multiplicity else 0).sum :=
  count_eq_cuts_sum H h .lt x

/-- Sum the cached determinant orders of the characteristic roots equal to a rational threshold. -/
def atThreshold (x : Rational) : Nat :=
  ((spectralCuts H h).events.map fun e => if e.detEvent.toCut.compareRat x = .eq then e.detOrder else 0).sum

/-- Sum the cached determinant orders of the characteristic roots strictly above a rational threshold. -/
def above (x : Rational) : Nat :=
  ((spectralCuts H h).events.map fun e => if e.detEvent.toCut.compareRat x = .gt then e.detOrder else 0).sum

/-- The three threshold-partitioned multiplicity sums recover the full matrix dimension. -/
theorem total_eq (x : Rational) : below H h x + atThreshold H h x + above H h x = n := by
  have split (es : List (MatrixEvent (spectralPencil H) (spectralPencil.hermitian h))) :
      (es.map fun e => if e.detEvent.toCut.compareRat x = .lt then e.detOrder else 0).sum +
      (es.map fun e => if e.detEvent.toCut.compareRat x = .eq then e.detOrder else 0).sum +
      (es.map fun e => if e.detEvent.toCut.compareRat x = .gt then e.detOrder else 0).sum =
      (es.map MatrixEvent.detOrder).sum := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons,
        List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons]
      cases e.detEvent.toCut.compareRat x
      · rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide)]; omega0
      · rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide)]; omega0
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; omega0
  exact (split (spectralCuts H h).events).trans ((orders H h).trans (sum_eq H h))

/-- The total multiplicity at any rational threshold equals the geometric nullity of the shifted matrix. -/
theorem atThreshold_eq (x : Rational) : atThreshold H h x = zeroInertiaAt H h x := by
  let p := detPoly (spectralPencil H)
  have nz : p.isZero = false :=
    DensePolynomial.isZero_false_of_eval_ne (spectralPencil.regular h _ (inertiaAt_neg_strictRadius H h).2)
  have zeroOfRegular (t : Rational) (clear : p.eval t ≠ 0) : zeroInertiaAt H h t = 0 := by
    apply Diagonalization.zeroCount_eq_zero_of_det_ne_zero (isHermitian_shiftHermitian h t)
    intro detZero
    apply clear
    exact (detPoly_zero_iff (spectralPencil H) (spectralPencil.hermitian h) t).mpr
      ((congrArg (Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant n)
        (spectralPencil.eval H t)).trans detZero)
  by_cases atRoot : p.eval x = 0
  · obtain ⟨s, xs, posEq⟩ := exists_right_same_posInertiaAt H h x
    let w := Count.rationalRootNeighborhood p nz x (s - x) atRoot
      (Fraction.Order.Arithmetic.sub_pos_direct xs)
    let half := w.radius / 2
    have halfPos : 0 < half := Fraction.Order.Field.div_pos_direct w.positive (by decide)
    have halfLt : half < w.radius := Fraction.Order.Field.half_lt_self w.positive
    let t := x + half
    have xt : x < t := (add_zero x).symm.trans_lt (Fraction.Order.Arithmetic.add_lt_add_left_direct halfPos x)
    have tLtRad : t < x + w.radius := Fraction.Order.Arithmetic.add_lt_add_left_direct halfLt x
    have ts : t < s := tLtRad.trans ((Fraction.Order.Arithmetic.add_lt_add_left_direct w.belowLimit x).trans_eq
      (by ring1))
    have tClear : p.eval t ≠ 0 := fun zero =>
      w.right_empty ⟨RationalOrderedRoot.of_rational p xt tLtRad zero⟩
    have tZero : zeroInertiaAt H h t = 0 := zeroOfRegular t tClear
    have tPos : posInertiaAt H h t = posInertiaAt H h x :=
      Nat.le_antisymm (posInertiaAt_anti H h xt.le) (posEq ▸ posInertiaAt_anti H h ts.le)
    have negJump : negInertiaAt H h t = negInertiaAt H h x + zeroInertiaAt H h x := by
      have totT := inertiaAt_total H h t
      have totX := inertiaAt_total H h x
      omega0
    have sumBelow : below H h t = below H h x + atThreshold H h x := by
      have each (e : MatrixEvent (spectralPencil H) (spectralPencil.hermitian h)) :
          (if e.detEvent.toCut.compareRat t = .lt then e.detOrder else 0) =
          (if e.detEvent.toCut.compareRat x = .lt then e.detOrder else 0) +
          (if e.detEvent.toCut.compareRat x = .eq then e.detOrder else 0) := by
        obtain ⟨r⟩ := e.detEvent.toCut.inhabited
        cases hcmp : e.detEvent.toCut.compareRat x with
        | lt =>
          have tLt : e.detEvent.toCut.compareRat t = .lt := SingletonCut.lt_of_le hcmp xt.le
          rw [tLt, ite_eq_left rfl, ite_eq_right (by decide)]; omega0
        | eq =>
          have tLt : e.detEvent.toCut.compareRat t = .lt := by
            apply (e.detEvent.toCut.compareRat_lt_iff t r).mpr
            rw [(e.detEvent.toCut.compareRat_eq_iff x r).mp hcmp]
            exact r.embedding.lt ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff _ _).mpr xt)
          rw [tLt, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]; omega0
        | gt =>
          have tGt : e.detEvent.toCut.compareRat t = .gt := by
            have aboveX := (e.detEvent.toCut.compareRat_gt_iff x r).mp hcmp
            cases hT : e.detEvent.toCut.compareRat t with
            | gt => rfl
            | eq =>
              have eqT := (e.detEvent.toCut.compareRat_eq_iff t r).mp hT
              have belowRad : r.order.Lt r.point (r.embedding.ringMap.toFun (x + w.radius)) := by
                rw [eqT]
                exact r.embedding.lt ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff _ _).mpr tLtRad)
              exact (w.right_empty ⟨{ r with above := aboveX, below := belowRad }⟩).elim
            | lt =>
              have ltT := (e.detEvent.toCut.compareRat_lt_iff t r).mp hT
              have belowRad : r.order.Lt r.point (r.embedding.ringMap.toFun (x + w.radius)) :=
                r.order.lt_trans ltT
                  (r.embedding.lt ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff _ _).mpr tLtRad))
              exact (w.right_empty ⟨{ r with above := aboveX, below := belowRad }⟩).elim
          rw [tGt, ite_eq_right (by decide), ite_eq_right (by decide)]
      have sumAdd (es : List (MatrixEvent (spectralPencil H) (spectralPencil.hermitian h))) :
          (es.map fun e => if e.detEvent.toCut.compareRat t = .lt then e.detOrder else 0).sum =
          (es.map fun e => if e.detEvent.toCut.compareRat x = .lt then e.detOrder else 0).sum +
          (es.map fun e => if e.detEvent.toCut.compareRat x = .eq then e.detOrder else 0).sum := by
        induction es with
        | nil => rfl
        | cons e es ih =>
          rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, each e, ih]
          omega0
      exact sumAdd (spectralCuts H h).events
    have bt := below_eq H h t
    have bx := below_eq H h x
    omega0
  · have noneEq (es : List (MatrixEvent (spectralPencil H) (spectralPencil.hermitian h))) :
        (es.map fun e => if e.detEvent.toCut.compareRat x = .eq then e.detOrder else 0).sum = 0 := by
      induction es with
      | nil => rfl
      | cons e es ih =>
        have neq : e.detEvent.toCut.compareRat x ≠ .eq := by
          intro eq
          obtain ⟨r⟩ := e.detEvent.toCut.inhabited
          have z := r.is_root
          change evalPolyRing r.embedding.ringMap p r.point = 0 at z
          rw [(e.detEvent.toCut.compareRat_eq_iff x r).mp eq] at z
          exact atRoot ((evalPolyRing_at_scalar_zero_iff _ r.embedding_injective p x).mp z)
        rw [List.map_cons, List.sum_cons, ite_eq_right neq, Nat.zero_add, ih]
    exact (noneEq (spectralCuts H h).events).trans (zeroOfRegular x atRoot).symm

/-- The total multiplicity strictly above any rational threshold equals the positive inertia of the shifted matrix. -/
theorem above_eq (x : Rational) : above H h x = posInertiaAt H h x := by
  have totCut := total_eq H h x
  have totIn := inertiaAt_total H h x
  have lo := below_eq H h x
  have eq := atThreshold_eq H h x
  omega0

/-- The characteristic roots equal to zero account for exactly the nullity of the original matrix. -/
theorem zero_eq : atThreshold H h 0 = (Diagonalization.build H h).signCounts.zero :=
  (atThreshold_eq H h 0).trans (zeroInertiaAt_zero_eq H h)

/-- `atThreshold H h x` equals the sum of multiplicities of distinct spectral cuts equal to `x`. -/
theorem atThreshold_eq_cuts_sum (x : Rational) :
    atThreshold H h x = ((cuts H h).map fun c => if c.compareRat x = .eq then c.multiplicity else 0).sum :=
  count_eq_cuts_sum H h .eq x

/-- The characteristic roots strictly above zero account for exactly the positive inertia of the original matrix. -/
theorem positive_eq : above H h 0 = (Diagonalization.build H h).signCounts.positive :=
  (above_eq H h 0).trans (posInertiaAt_zero_eq H h)

end spectralCuts

end Purelib.LinearAlgebra.SpectralFlow.Branches

end
