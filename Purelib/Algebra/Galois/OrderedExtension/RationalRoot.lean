module

public import Purelib.Algebra.Galois.OrderedExtension.Taylor
public import Purelib.Algebra.Galois.PolyNorm
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Map.Ring
import Purelib.Polynomial.Dense.Power
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Group.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Realization of a rational sign-changing cut in an explicit ordered field. -/

namespace Purelib.Algebra.Galois

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (sq_nonneg_direct sub_pos_direct)
open Purelib.Polynomial.Dense
open Basic (DensePolynomial)
open ArchimedeanOrderedField
  (OrderEmbedding rationalArchimedeanOrderedField rationalArchimedeanOrderedField_pos_iff
   rationalArchimedeanOrderedField_le_iff rationalArchimedeanOrderedField_neg_pos_iff)

public section

set_option genInjectivity false in
/-- An exact root inside the displayed rational endpoints, with its ordered field retained. -/
structure RationalOrderedRoot (polynomial : DensePolynomial Rational) (lower upper : Rational) where
  /-- The finite extension degree. -/
  dim : Nat
  /-- The explicit coefficient field of the root. -/
  field : FinFieldExt Rational dim
  /-- Its executable strict order. -/
  order : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)
  /-- Rational scalar inclusion preserves the order. -/
  scalar_pos : ∀ {q}, 0 < q → order.Pos (AlgElem.scalar q)
  /-- The adjoined value. -/
  point : AlgElem field.toFinAlgebra
  /-- The defining polynomial vanishes there. -/
  is_root : evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) polynomial point = 0
  /-- The point lies strictly above the embedded lower endpoint. -/
  above : order.Lt (AlgElem.scalar lower) point
  /-- The point lies strictly below the embedded upper endpoint. -/
  below : order.Lt point (AlgElem.scalar upper)

constructive_injectivity RationalOrderedRoot

namespace RationalOrderedRoot

/-- The retained rational scalar map as an order embedding. -/
@[expose] def embedding {polynomial : DensePolynomial Rational} {lower upper : Rational}
    (root : RationalOrderedRoot polynomial lower upper) :
    OrderEmbedding rationalArchimedeanOrderedField root.order :=
  ⟨AlgElem.scalarRingMap root.field.toFinAlgebra,
    fun h => root.scalar_pos (rationalArchimedeanOrderedField_pos_iff _ |>.mp h)⟩

/-- The retained scalar inclusion reflects equality of rational coordinates. -/
theorem embedding_injective {p : DensePolynomial Rational} {a b : Rational} (root : RationalOrderedRoot p a b) :
    Function.Injective root.embedding.ringMap.toFun := fun _ _ h => root.field.scalar_injective h

/-- The isolated point differs from both rational endpoints in its retained ordered field. -/
theorem ne_endpoints {p : DensePolynomial Rational} {a b : Rational} (root : RationalOrderedRoot p a b) :
    root.point ≠ root.embedding.ringMap.toFun a ∧ root.point ≠ root.embedding.ringMap.toFun b :=
  ⟨fun eq => root.order.pos_ne_zero root.above ((congrArg (· - root.embedding.ringMap.toFun a) eq).trans (sub_self _)),
   fun eq => root.order.pos_ne_zero root.below ((congrArg (root.embedding.ringMap.toFun b - ·) eq).trans (sub_self _))⟩

/-- A rational root strictly inside a cut already realizes it in the degree-one base field. -/
def of_rational (p : DensePolynomial Rational) {lower x upper : Rational}
    (above : lower < x) (below : x < upper) (zero : p.eval x = 0) : RationalOrderedRoot p lower upper := by
  let base := baseFieldExt Rational Purelib.Data.Rat.Fraction.Field.zero_ne_one.symm
  let φ := AlgElem.scalarRingMap base.toFinAlgebra
  have positive {q : Rational} (h : 0 < q) :=
    baseRationalArchimedeanField_scalar_pos ((rationalArchimedeanOrderedField_pos_iff q).mpr h)
  have preserves {a b : Rational} (h : a < b) : baseRationalArchimedeanField.Lt (φ.toFun a) (φ.toFun b) := by
    change baseRationalArchimedeanField.Pos (φ.toFun b - φ.toFun a)
    rw [← φ.map_sub]
    exact positive (sub_pos_direct h)
  exact ⟨1, base, baseRationalArchimedeanField, positive, φ.toFun x,
    (evalPolyRing_at_scalar φ p x).trans ((congrArg φ.toFun zero).trans φ.map_zero), preserves above, preserves below⟩

/-- The point of a degree-one rational witness is the original embedded rational value. -/
theorem of_rational_point (p : DensePolynomial Rational) {lower x upper : Rational}
    (above : lower < x) (below : x < upper) (zero : p.eval x = 0) :
    let root := of_rational p above below zero
    root.point = root.embedding.ringMap.toFun x := by
  unfold of_rational
  rfl

/-- Adjoin an exact root of a rational polynomial with opposed endpoint signs.

The strict crossing ensures that the endpoints are distinct and the polynomial is nonzero.
-/
def of_crossing (polynomial : DensePolynomial Rational)
    {lower upper : Rational} (ordered : lower ≤ upper) (crosses : polynomial.eval lower * polynomial.eval upper < 0) :
    RationalOrderedRoot polynomial lower upper := by
  have nonzero : polynomial.isZero = false := DensePolynomial.isZero_false_of_eval_ne (x := lower) (fun zero => by
    rw [zero, zero_mul] at crosses
    exact lt_irrefl 0 crosses)
  have proper : lower < upper := lt_of_le_of_ne ordered (fun same => by
    rw [same, ← pow_two] at crosses
    exact not_lt_of_ge (sq_nonneg_direct (polynomial.eval upper)) crosses)
  let base := baseFieldExt Rational Purelib.Data.Rat.Fraction.Field.zero_ne_one.symm
  let source := AlgElem.scalarRingMap base.toFinAlgebra
  let mapped := Map.map source.toFun polynomial
  have injective : Function.Injective source.toFun := fun _ _ same => base.scalar_injective same
  have mappedNonzero : mapped.isZero = false :=
    (Map.map_isZero source.toFun source.map_zero injective polynomial).trans nonzero
  have reads (x : Rational) : mapped.eval (source.toFun x) = source.toFun (polynomial.eval x) := by
    change evalPolyRing source polynomial (source.toFun x) = _
    exact evalPolyRing_at_scalar source polynomial x
  have separated : baseRationalArchimedeanField.Pos (source.toFun upper - source.toFun lower) := by
    rw [← source.map_sub]
    exact baseRationalArchimedeanField_scalar_pos
      ((rationalArchimedeanOrderedField_pos_iff _).mpr (sub_pos_direct proper))
  have opposite : baseRationalArchimedeanField.Pos (-(mapped.eval (source.toFun lower) *
      mapped.eval (source.toFun upper))) := by
    rw [reads, reads, ← source.map_mul, ← source.map_neg]
    exact baseRationalArchimedeanField_scalar_pos
      ((rationalArchimedeanOrderedField_neg_pos_iff _).mpr crosses)
  let extension := adjoinOrderedRoot base baseRationalArchimedeanField mapped mappedNonzero
    (source.toFun lower) (source.toFun upper) separated opposite
  let scalar := AlgElem.scalarRingMap extension.field.toFinAlgebra
  have mappedScalar (q : Rational) : extension.incl.toFun (source.toFun q) = scalar.toFun q :=
    extension.incl.map_scalar q
  have atRoot : evalPolyRing scalar polynomial extension.root = 0 := by
    have original := extension.is_root
    change evalPolyRing extension.incl.ringMap (mapDensePoly source.toFun polynomial) extension.root = 0 at original
    rw [evalPolyRing_mapDensePoly source extension.incl.ringMap polynomial] at original
    change evalRingCoeffs (polynomial.coeffs.map (extension.incl.ringMap.comp source).toFun)
      extension.root = 0 at original
    have same : polynomial.coeffs.map (extension.incl.ringMap.comp source).toFun =
        polynomial.coeffs.map scalar.toFun :=
      Purelib.Data.List.Map.map_congr_left (fun q _ => mappedScalar q)
    rw [same] at original
    exact original
  refine ⟨extension.dim, extension.field, extension.ord, ?_, extension.root, atRoot, ?_, ?_⟩
  · intro q positive
    have result := extension.incl_pos
      (baseRationalArchimedeanField_scalar_pos ((rationalArchimedeanOrderedField_pos_iff _).mpr positive))
    change extension.ord.Pos (extension.incl.toFun (source.toFun q)) at result
    rwa [mappedScalar q] at result
  · have result := extension.gt_lower
    rwa [mappedScalar lower] at result
  · have result := extension.lt_upper
    rwa [mappedScalar upper] at result

/-- Reinterpret the same field element as a root of another polynomial. -/
@[expose] def of_equation {p q : DensePolynomial Rational} {lower upper : Rational}
    (root : RationalOrderedRoot p lower upper)
    (equation : evalPolyRing (AlgElem.scalarRingMap root.field.toFinAlgebra) q root.point = 0) :
    RationalOrderedRoot q lower upper :=
  ⟨root.dim, root.field, root.order, root.scalar_pos, root.point, equation, root.above, root.below⟩

/-- A rational cut where the polynomial is nonzero lies strictly on one side of the retained root. -/
theorem side_of_clear {p : DensePolynomial Rational} {a b t : Rational} (root : RationalOrderedRoot p a b)
    (clear : p.eval t ≠ 0) :
    root.order.Lt root.point (root.embedding.ringMap.toFun t) ∨
      root.order.Lt (root.embedding.ringMap.toFun t) root.point := by
  let φ := root.embedding.ringMap
  rcases root.order.trichotomy (root.point - φ.toFun t) with zero | above | below
  · have h : evalPolyRing φ p root.point = 0 := root.is_root
    rw [Purelib.Algebra.Group.eq_of_sub_eq_zero zero] at h
    exact (clear ((evalPolyRing_at_scalar_zero_iff φ root.embedding_injective p t).mp h)).elim
  · exact .inr above
  · left
    change root.order.Pos (φ.toFun t - root.point)
    rwa [show φ.toFun t - root.point = -(root.point - φ.toFun t) by ring1]

/-- Rebase an ordered root witness to any enclosing rational interval. -/
@[expose] def widen {p : DensePolynomial Rational} {lower upper lower' upper' : Rational}
    (root : RationalOrderedRoot p lower upper)
    (lowerLe : lower' ≤ lower) (upperLe : upper ≤ upper') :
    RationalOrderedRoot p lower' upper' :=
  ⟨root.dim, root.field, root.order, root.scalar_pos, root.point, root.is_root,
    root.order.lt_of_le_of_lt (root.embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr lowerLe)) root.above,
    root.order.lt_of_lt_of_le root.below (root.embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr upperLe))⟩

/-- Sign reflection for a rational scalar in the field of an ordered root. -/
theorem scalar_pos_iff {p : DensePolynomial Rational} {lower upper : Rational}
    (root : RationalOrderedRoot p lower upper) (q : Rational) :
    root.order.Pos (AlgElem.scalar q) ↔ 0 < q :=
  (root.embedding.pos_iff q).trans (rationalArchimedeanOrderedField_pos_iff q)

/-- Negated positivity of an embedded rational scalar characterizes strict negativity in `ℚ`. -/
theorem scalar_neg_lt {p : DensePolynomial Rational} {lower upper : Rational}
    (root : RationalOrderedRoot p lower upper) (q : Rational) :
    root.order.Pos (-(AlgElem.scalar q)) ↔ q < 0 := by
  change root.order.Pos (-(root.embedding.ringMap.toFun q)) ↔ q < 0
  rw [← root.embedding.ringMap.map_neg]
  exact (root.embedding.pos_iff (-q)).trans (rationalArchimedeanOrderedField_neg_pos_iff q)

/-- A sign change between the lower rational boundary and the given algebraic point realizes a root
of the queried rational polynomial strictly inside the original interval. -/
theorem exists_root_left_of_crossing {p q : DensePolynomial Rational} {lower upper : Rational}
    (r : RationalOrderedRoot p lower upper)
    (opposite : r.order.Pos (-(r.embedding.ringMap.toFun (q.eval lower) *
      evalPolyRing r.embedding.ringMap q r.point))) : Nonempty (RationalOrderedRoot q lower upper) := by
  let φ := r.embedding.ringMap
  let g := Map.map φ.toFun q
  have atLower : g.eval (φ.toFun lower) = φ.toFun (q.eval lower) := evalPolyRing_at_scalar φ q lower
  have cross : r.order.Pos (-(g.eval (φ.toFun lower) * g.eval r.point)) := by
    rw [atLower]
    exact opposite
  have nz : g.isZero = false := DensePolynomial.isZero_false_of_eval_ne (fun z => by
    rw [show g.eval r.point = 0 from z, mul_zero, neg_zero] at cross
    exact r.order.not_pos_zero cross)
  let ext := adjoinOrderedRoot r.field r.order g nz (φ.toFun lower) r.point r.above cross
  let scalar := AlgElem.scalarRingMap ext.field.toFinAlgebra
  have scalar_eq (c : Rational) : ext.incl.toFun (φ.toFun c) = scalar.toFun c := ext.incl.map_scalar c
  have lift : evalPolyRing ext.incl.ringMap g ext.root = evalPolyRing scalar q ext.root := by
    change evalPolyRing ext.incl.ringMap (mapDensePoly φ.toFun q) ext.root = _
    rw [evalPolyRing_mapDensePoly φ ext.incl.ringMap q]
    change evalRingCoeffs (q.coeffs.map (ext.incl.ringMap.comp φ).toFun) ext.root = _
    rw [show q.coeffs.map (ext.incl.ringMap.comp φ).toFun = q.coeffs.map scalar.toFun from
      Purelib.Data.List.Map.map_congr_left (fun c _ => scalar_eq c)]
    rfl
  let emb : OrderEmbedding r.order ext.ord := ⟨ext.incl.ringMap, ext.incl_pos⟩
  have liftedPos {c : Rational} (hc : 0 < c) : ext.ord.Pos (scalar.toFun c) := by
    rw [← scalar_eq]
    exact ext.incl_pos (r.scalar_pos hc)
  have above := ext.gt_lower
  have below := ext.ord.lt_trans ext.lt_upper (emb.lt r.below)
  change ext.ord.Lt (ext.incl.toFun (φ.toFun lower)) ext.root at above
  change ext.ord.Lt ext.root (ext.incl.toFun (φ.toFun upper)) at below
  rw [scalar_eq] at above below
  exact ⟨⟨ext.dim, ext.field, ext.ord, liftedPos, ext.root, lift.symm.trans ext.is_root, above, below⟩⟩

/-- A sign change between the given algebraic point and the upper rational boundary realizes a root
of the queried rational polynomial strictly inside the original interval. -/
theorem exists_root_right_of_crossing {p q : DensePolynomial Rational} {lower upper : Rational}
    (r : RationalOrderedRoot p lower upper)
    (opposite : r.order.Pos (-(evalPolyRing r.embedding.ringMap q r.point *
      r.embedding.ringMap.toFun (q.eval upper)))) : Nonempty (RationalOrderedRoot q lower upper) := by
  let φ := r.embedding.ringMap
  let g := Map.map φ.toFun q
  have atUpper : g.eval (φ.toFun upper) = φ.toFun (q.eval upper) := evalPolyRing_at_scalar φ q upper
  have cross : r.order.Pos (-(g.eval r.point * g.eval (φ.toFun upper))) := by
    rw [atUpper]
    exact opposite
  have nz : g.isZero = false := DensePolynomial.isZero_false_of_eval_ne (fun z => by
    rw [show g.eval r.point = 0 from z, zero_mul, neg_zero] at cross
    exact r.order.not_pos_zero cross)
  let ext := adjoinOrderedRoot r.field r.order g nz r.point (φ.toFun upper) r.below cross
  let scalar := AlgElem.scalarRingMap ext.field.toFinAlgebra
  have scalar_eq (c : Rational) : ext.incl.toFun (φ.toFun c) = scalar.toFun c := ext.incl.map_scalar c
  have lift : evalPolyRing ext.incl.ringMap g ext.root = evalPolyRing scalar q ext.root := by
    change evalPolyRing ext.incl.ringMap (mapDensePoly φ.toFun q) ext.root = _
    rw [evalPolyRing_mapDensePoly φ ext.incl.ringMap q]
    change evalRingCoeffs (q.coeffs.map (ext.incl.ringMap.comp φ).toFun) ext.root = _
    rw [show q.coeffs.map (ext.incl.ringMap.comp φ).toFun = q.coeffs.map scalar.toFun from
      Purelib.Data.List.Map.map_congr_left (fun c _ => scalar_eq c)]
    rfl
  let emb : OrderEmbedding r.order ext.ord := ⟨ext.incl.ringMap, ext.incl_pos⟩
  have liftedPos {c : Rational} (hc : 0 < c) : ext.ord.Pos (scalar.toFun c) := by
    rw [← scalar_eq]
    exact ext.incl_pos (r.scalar_pos hc)
  have above := ext.ord.lt_trans (emb.lt r.above) ext.gt_lower
  have below := ext.lt_upper
  change ext.ord.Lt (ext.incl.toFun (φ.toFun lower)) ext.root at above
  change ext.ord.Lt ext.root (ext.incl.toFun (φ.toFun upper)) at below
  rw [scalar_eq] at above below
  exact ⟨⟨ext.dim, ext.field, ext.ord, liftedPos, ext.root, lift.symm.trans ext.is_root, above, below⟩⟩

/-- If `p` factors over `root.field` as `(x - root.point)^m * q(x)` with `q(root.point) ≠ 0`
and `q` changes sign between `lower` and `upper`, then an ordered extension of `root.field`
contains both the embedded `root` and a distinct second root `y` of `p` strictly inside `(lower, upper)`. -/
theorem exists_distinct_root_of_cofactor_crossing {p : DensePolynomial Rational} {lower upper : Rational}
    (root : RationalOrderedRoot p lower upper) {m : Nat}
    {q : DensePolynomial (AlgElem root.field.toFinAlgebra)}
    (regular : q.eval root.point ≠ 0)
    (factored : ∀ x, evalPolyRing root.embedding.ringMap p x = (x - root.point) ^ m * q.eval x)
    (opposite : root.order.Pos (-(q.eval (AlgElem.scalar lower) * q.eval (AlgElem.scalar upper)))) :
    ∃ (lifted : RationalOrderedRoot p lower upper) (y : AlgElem lifted.field.toFinAlgebra),
      evalPolyRing lifted.embedding.ringMap p y = 0 ∧
      lifted.order.Lt (AlgElem.scalar lower) y ∧
      lifted.order.Lt y (AlgElem.scalar upper) ∧
      y ≠ lifted.point := by
  have qNz : q.isZero = false := DensePolynomial.isZero_false_of_eval_ne regular
  have separated : root.order.Pos (AlgElem.scalar upper - AlgElem.scalar lower) :=
    root.order.lt_trans root.above root.below
  let ext := adjoinOrderedRoot root.field root.order q qNz
    (AlgElem.scalar lower) (AlgElem.scalar upper) separated opposite
  let source := AlgElem.scalarRingMap root.field.toFinAlgebra
  let scalar := AlgElem.scalarRingMap ext.field.toFinAlgebra
  have mappedScalar (c : Rational) : ext.incl.toFun (source.toFun c) = scalar.toFun c :=
    ext.incl.map_scalar c
  have liftEval (x : AlgElem ext.field.toFinAlgebra) :
      evalPolyRing ext.incl.ringMap (Map.map source.toFun p) x = evalPolyRing scalar p x := by
    change evalPolyRing ext.incl.ringMap (mapDensePoly source.toFun p) x = _
    rw [evalPolyRing_mapDensePoly source ext.incl.ringMap p]
    change evalRingCoeffs (p.coeffs.map (ext.incl.ringMap.comp source).toFun) x = _
    have same : p.coeffs.map (ext.incl.ringMap.comp source).toFun = p.coeffs.map scalar.toFun :=
      Purelib.Data.List.Map.map_congr_left (fun c _ => mappedScalar c)
    rw [same]
    rfl
  have liftedRoot : evalPolyRing scalar p (ext.incl.toFun root.point) = 0 := by
    rw [← liftEval]
    change evalPolyRing ext.incl.ringMap (Map.map source.toFun p) (ext.incl.ringMap.toFun root.point) = 0
    rw [evalPolyRing_at_scalar ext.incl.ringMap]
    have z : (Map.map source.toFun p).eval root.point = 0 := root.is_root
    rw [z, ext.incl.ringMap.map_zero]
  have liftedPos : ∀ {c : Rational}, 0 < c → ext.ord.Pos (AlgElem.scalar c) := by
    intro c hc
    have h := ext.incl_pos (root.scalar_pos hc)
    change ext.ord.Pos (ext.incl.toFun (source.toFun c)) at h
    rwa [mappedScalar c] at h
  have liftedAbove : ext.ord.Lt (AlgElem.scalar lower) (ext.incl.toFun root.point) := by
    have h : ext.ord.Pos (ext.incl.ringMap.toFun (root.point - source.toFun lower)) := ext.incl_pos root.above
    rw [ext.incl.ringMap.map_sub] at h
    change ext.ord.Pos (ext.incl.toFun root.point - ext.incl.toFun (source.toFun lower)) at h
    rwa [mappedScalar lower] at h
  have liftedBelow : ext.ord.Lt (ext.incl.toFun root.point) (AlgElem.scalar upper) := by
    have h : ext.ord.Pos (ext.incl.ringMap.toFun (source.toFun upper - root.point)) := ext.incl_pos root.below
    rw [ext.incl.ringMap.map_sub] at h
    change ext.ord.Pos (ext.incl.toFun (source.toFun upper) - ext.incl.toFun root.point) at h
    rwa [mappedScalar upper] at h
  let lifted : RationalOrderedRoot p lower upper :=
    ⟨ext.dim, ext.field, ext.ord, liftedPos, ext.incl.toFun root.point, liftedRoot, liftedAbove, liftedBelow⟩
  let linear : DensePolynomial (AlgElem root.field.toFinAlgebra) := ⟨[1, -root.point]⟩
  have linearEval (t : AlgElem root.field.toFinAlgebra) : linear.eval t = t - root.point := by
    change (0 * t + 1) * t + -root.point = t - root.point
    ring1
  have yZero : evalPolyRing lifted.embedding.ringMap p ext.root = 0 := by
    change evalPolyRing scalar p ext.root = 0
    rw [← liftEval]
    have h := evalPolyRing_eval_congr root.order.charZero ext.incl.ringMap
      (p := Map.map source.toFun p)
      (q := Power.power linear m * q) ext.root (fun t => by
        rw [DensePolynomial.eval_mul, Power.eval_power, linearEval]
        exact factored t)
    rw [evalPolyRing_mul root.order.charZero, ext.is_root, mul_zero] at h
    exact h
  have yLo : lifted.order.Lt (AlgElem.scalar lower) ext.root := by
    have h := ext.gt_lower
    change ext.ord.Lt (ext.incl.toFun (source.toFun lower)) ext.root at h
    rwa [mappedScalar lower] at h
  have yHi : lifted.order.Lt ext.root (AlgElem.scalar upper) := by
    have h := ext.lt_upper
    change ext.ord.Lt ext.root (ext.incl.toFun (source.toFun upper)) at h
    rwa [mappedScalar upper] at h
  have yNe : ext.root ≠ lifted.point := by
    intro eq
    have h := ext.is_root
    change evalPolyRing ext.incl.ringMap q ext.root = 0 at h
    rw [eq] at h
    change evalPolyRing ext.incl.ringMap q (ext.incl.ringMap.toFun root.point) = 0 at h
    rw [evalPolyRing_at_scalar] at h
    have inj : Function.Injective ext.incl.ringMap.toFun := fun _ _ same =>
      ext.incl.ringMap.injective_of_field (one_ne_zero_of_charZero ext.ord.charZero) same
    exact regular (inj (h.trans ext.incl.ringMap.map_zero.symm))
  exact ⟨lifted, ext.root, yZero, yLo, yHi, yNe⟩

end RationalOrderedRoot

end

end Purelib.Algebra.Galois
