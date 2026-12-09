module

public import Purelib.Algebra.Galois.OrderedExtension.RationalRoot
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery
import Purelib.Algebra.Galois.RealRadical
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Interval.Width
import Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Resolution
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Parity
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Reduced
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Index
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Residue
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Subdivision
import Purelib.Tactic.Ring

/-! The exact sign at the isolated algebraic root of a rational polynomial. -/

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex

open Purelib.Algebra.Galois
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Basic
  renaming lt_min → rat_min_pos, min_le_left → rat_min_left, min_le_right → rat_min_right
open Dense.Basic (DensePolynomial)
open Dense.Rational.Basic (CoordinatePolynomial)
open Dense.Derivative (derivative)
open EventPartition.Index (cellIndex2)
open Reduced (reducedCauchyIndex2 reducedCauchyIndex2_refl)
open Events.Resolution.Basic (CauchyEventResolution)
open Basic.Sturm (cauchyIndex2)

public section

/-- The queried sign in the explicit ordered field of the selected exact root. -/
@[expose] def RootSign.HoldsAtRoot (sign : RootSign) (queried : CoordinatePolynomial)
    {defining : CoordinatePolynomial} {lower upper : Rational}
    (root : RationalOrderedRoot defining lower upper) : Prop :=
  let value := evalPolyRing root.embedding.ringMap queried root.point
  match sign with
  | .negative => root.order.Pos (-value)
  | .zero => value = 0
  | .positive => root.order.Pos value

end

/-- The local orientation and exact signed index for one reduced logarithmic pair. -/
private theorem read_at_root {defining weight numerator : CoordinatePolynomial}
    (nonzero : defining.isZero = false) {ambient : Interval.Proper.Cell} {cell : Interval.Proper.Cell}
    (represents : ∀ x, numerator.eval x = (derivative defining).eval x * weight.eval x)
    (squarefree : Bezout.Basic.CoprimeCertificate (Pair.Reduction.reducedDenominator numerator defining)
      (derivative (Pair.Reduction.reducedDenominator numerator defining)))
    (refines : cell.interval.Refines ambient.interval)
    (width : cell.interval.width <
      poleWidth (Pair.Reduction.reducedPairCoprime numerator defining) squarefree (poleRadius ambient.interval))
    (resolution : CauchyEventResolution (Pair.Reduction.reducedNumerator numerator defining)
      (Pair.Reduction.reducedDenominator numerator defining) cell.interval)
    (root : RationalOrderedRoot defining cell.interval.lower cell.interval.upper) :
    (RootSign.HoldsAtRoot .positive weight root → cellIndex2 numerator defining cell = 2) ∧
      (RootSign.HoldsAtRoot .negative weight root → cellIndex2 numerator defining cell = -2) := by
  let top := Pair.Reduction.reducedNumerator numerator defining
  let bottom := Pair.Reduction.reducedDenominator numerator defining
  let φ := root.embedding.ringMap
  let value := evalPolyRing φ weight root.point
  let ord := root.order
  obtain ⟨m, positive, _, _, survives, residue⟩ :=
    weightedResidueAtRootFor ord.charZero φ represents nonzero root.is_root
  have mPos : ord.Pos (m : AlgElem root.field.toFinAlgebra) := ord.pos_natCast positive
  have orientation (clear : value ≠ 0) :=
    let denominatorRoot := survives.mpr clear
    let witness := root.of_equation denominatorRoot
    index_at_pole witness refines (Pair.Reduction.reducedPairCoprime numerator defining)
      squarefree width resolution
  let slope := evalPolyRing φ (derivative bottom) root.point
  let product := evalPolyRing φ top root.point * slope
  have agreement (clear : value ≠ 0) : ord.Pos (product * value) := by
    have pole := residue (survives.mpr clear)
    change ord.Pos ((evalPolyRing φ top root.point * slope) * value)
    rw [pole.2]
    change ord.Pos (((m : AlgElem root.field.toFinAlgebra) * value * slope * slope) * value)
    rw [show ((m : AlgElem root.field.toFinAlgebra) * value * slope * slope) * value =
      (m : AlgElem root.field.toFinAlgebra) * ((value * value) * (slope * slope)) by ring1]
    exact ord.pos_mul mPos (ord.pos_mul (ord.pos_sq clear) (ord.pos_sq pole.1))
  constructor
  · intro (pos : ord.Pos value)
    have clear := ord.pos_ne_zero pos
    exact (orientation clear).1 (ord.pos_of_pos_mul_right pos (agreement clear))
  · intro (neg : ord.Pos (-value))
    have clear : value ≠ 0 := fun zero => ord.pos_ne_zero neg (by rw [zero]; ring1)
    exact (orientation clear).2 (ord.neg_of_pos_mul_right neg (agreement clear))

/-- The ordinary logarithmic derivative counts a root positively, including at a multiple root. -/
public theorem ordinary_at_root {defining : CoordinatePolynomial} (nonzero : defining.isZero = false)
    {ambient cell : Interval.Proper.Cell}
    (squarefree : Bezout.Basic.CoprimeCertificate
      (Pair.Reduction.reducedDenominator (derivative defining) defining)
      (derivative (Pair.Reduction.reducedDenominator (derivative defining) defining)))
    (refines : cell.interval.Refines ambient.interval)
    (width : cell.interval.width <
      poleWidth (Pair.Reduction.reducedPairCoprime (derivative defining) defining)
        squarefree (poleRadius ambient.interval))
    (resolution : CauchyEventResolution (Pair.Reduction.reducedNumerator (derivative defining) defining)
      (Pair.Reduction.reducedDenominator (derivative defining) defining) cell.interval)
    (root : RationalOrderedRoot defining cell.interval.lower cell.interval.upper) :
    cellIndex2 (derivative defining) defining cell = 2 := by
  apply (read_at_root nonzero (derivative_eval_eq_unit_query defining) squarefree refines width resolution root).1
  change root.order.Pos (evalPolyRing root.embedding.ringMap (DensePolynomial.constant 1) root.point)
  rw [evalPolyRing_constant, root.embedding.ringMap.map_one]
  exact root.order.pos_one

public section

namespace RootSign

/-- On an interval of even doubled Sturm count, clearance of either endpoint certifies both. -/
theorem endpoints_of_even {defining : CoordinatePolynomial} (cut : Interval.Bounds)
    (evenIndex : Even (reducedCauchyIndex2 (derivative defining) defining cut.lower cut.upper))
    (endpointClear : defining.eval cut.lower ≠ 0 ∨ defining.eval cut.upper ≠ 0) :
    defining.eval cut.lower ≠ 0 ∧ defining.eval cut.upper ≠ 0 := by
  let ordinary := derivative defining
  have nonzero := endpointClear.elim DensePolynomial.isZero_false_of_eval_ne DensePolynomial.isZero_false_of_eval_ne
  let top := Pair.Reduction.reducedNumerator ordinary defining
  let bottom := Pair.Reduction.reducedDenominator ordinary defining
  have even : Even (cauchyIndex2 top bottom cut.lower cut.upper) := evenIndex
  have bothEndpoints := Parity.endpoint_clear_iff_of_even
    (p := top) (q := bottom) (fun x => ((Pair.Reduction.reducedPairCoprime ordinary defining).eval_ne_zero x).symm) even
  have originalClear {point : Rational} (clear : bottom.eval point ≠ 0) : defining.eval point ≠ 0 := by
    intro root
    obtain ⟨_, _, reducedRoot, _, _⟩ := reducedDerivative_residue nonzero root
    exact clear reducedRoot
  rcases endpointClear with left | right
  · exact ⟨left, originalClear (bothEndpoints.mp (Pair.Reduction.reducedDenominator_eval_ne_zero left))⟩
  · exact ⟨originalClear (bothEndpoints.mpr (Pair.Reduction.reducedDenominator_eval_ne_zero right)), right⟩

/-- The doubled Sturm–Tarski query on a singleton rational cut gives the sign of
the queried polynomial at its exact ordered algebraic root.

Both reduced chains resolve on one finite coefficient-controlled subdivision.
Every ordinary pole contributes two, and a weighted event forces an
ordinary root. The even count transports clearance to the other endpoint.
-/
theorem singleton_read {defining queried : CoordinatePolynomial}
    (cut : Interval.Bounds) (isolates : reducedCauchyIndex2 (derivative defining) defining cut.lower cut.upper = 2)
    (endpointClear : defining.eval cut.lower ≠ 0 ∨ defining.eval cut.upper ≠ 0) :
    (∃ (root : RationalOrderedRoot defining cut.lower cut.upper) (sign : RootSign),
      Certificate defining queried cut sign ∧ HoldsAtRoot sign queried root) ∧
    ∀ root : RationalOrderedRoot defining cut.lower cut.upper,
      (root.order.Pos (evalPolyRing root.embedding.ringMap queried root.point) → signQuery2 defining queried cut = 2) ∧
      (root.order.Pos (-(evalPolyRing root.embedding.ringMap queried root.point)) →
        signQuery2 defining queried cut = -2) := by
  let ordinary := derivative defining
  let weighted := signQueryNumerator defining queried
  have nonzero : defining.isZero = false := endpointClear.elim
    DensePolynomial.isZero_false_of_eval_ne DensePolynomial.isZero_false_of_eval_ne
  have distinct : cut.lower ≠ cut.upper := by
    intro same
    have count := isolates
    rw [same, reducedCauchyIndex2_refl] at count
    cases count
  let ambient : Interval.Proper.Cell := ⟨cut, lt_of_le_of_ne cut.valid distinct⟩
  obtain ⟨lowerClear, upperClear⟩ := endpoints_of_even cut ⟨1, isolates⟩ endpointClear
  have weightedRead (x : Rational) : weighted.eval x = (derivative defining).eval x * queried.eval x :=
    DensePolynomial.eval_mul _ _ _
  let ordinarySquarefree := weightedDenominatorCoprime (derivative_eval_eq_unit_query defining) nonzero
  let weightedSquarefree := weightedDenominatorCoprime weightedRead nonzero
  let radius := poleRadius ambient.interval
  let ordinaryPoleWidth :=
    poleWidth (Pair.Reduction.reducedPairCoprime ordinary defining) ordinarySquarefree radius
  let weightedPoleWidth :=
    poleWidth (Pair.Reduction.reducedPairCoprime weighted defining) weightedSquarefree radius
  let ordinaryEventWidth := EventPartition.Resolution.eventLeafWidth ordinary defining ambient
  let weightedEventWidth := EventPartition.Resolution.eventLeafWidth weighted defining ambient
  let width := min (min ordinaryPoleWidth weightedPoleWidth) (min ordinaryEventWidth weightedEventWidth)
  let depth := Purelib.Data.Rat.Geometric.Depth.geometricDepth ambient.interval.width (width / 2)
  let unit : CoordinatePolynomial := DensePolynomial.constant 1
  let leaves := (EventPartition.Subdivision.build unit defining nonzero depth ambient).leaves
  have radiusNonnegative := poleRadius_nonneg ambient.interval
  have positive : 0 < width := rat_min_pos
    (rat_min_pos (poleWidth_pos _ _ radiusNonnegative) (poleWidth_pos _ _ radiusNonnegative))
    (rat_min_pos (EventPartition.Resolution.eventLeafWidth_pos _ _ _)
      (EventPartition.Resolution.eventLeafWidth_pos _ _ _))
  have atPoint (cell : Interval.Proper.Cell) (member : cell ∈ leaves)
      (root : RationalOrderedRoot defining cell.interval.lower cell.interval.upper) :
      cellIndex2 ordinary defining cell = 2 ∧
      (HoldsAtRoot .positive queried root → signQuery2 defining queried cell.interval = 2) ∧
      (HoldsAtRoot .negative queried root → signQuery2 defining queried cell.interval = -2) := by
    have refines := EventPartition.Subdivision.build_leaf_refines unit defining nonzero depth ambient member
    have small := EventPartition.Resolution.build_leaf_width_lt unit defining nonzero ambient positive member
    have smallPole := small.trans_le (rat_min_left _ _)
    have smallEvent := small.trans_le (rat_min_right _ _)
    have ordinarySmall : cell.interval.width < ordinaryPoleWidth := smallPole.trans_le (rat_min_left _ _)
    have weightedSmall : cell.interval.width < weightedPoleWidth := smallPole.trans_le (rat_min_right _ _)
    let ordinaryResolution := EventPartition.Resolution.resolveLeaf refines
      (show cell.interval.width < ordinaryEventWidth from smallEvent.trans_le (rat_min_left _ _))
    let weightedResolution := EventPartition.Resolution.resolveLeaf refines
      (show cell.interval.width < weightedEventWidth from smallEvent.trans_le (rat_min_right _ _))
    exact ⟨ordinary_at_root nonzero ordinarySquarefree refines ordinarySmall ordinaryResolution root,
      read_at_root nonzero weightedRead weightedSquarefree refines weightedSmall weightedResolution root⟩
  have classify (cell : Interval.Proper.Cell) (member : cell ∈ leaves) :
      (cellIndex2 ordinary defining cell = 0 ∧ signQuery2 defining queried cell.interval = 0) ∨
        ∃ sign, Certificate defining queried cell.interval sign ∧
          ∃ root : RationalOrderedRoot defining cell.interval.lower cell.interval.upper,
            HoldsAtRoot sign queried root := by
    have refines := EventPartition.Subdivision.build_leaf_refines unit defining nonzero depth ambient member
    have small := EventPartition.Resolution.build_leaf_width_lt unit defining nonzero ambient positive member
    have smallEvent := small.trans_le (rat_min_right _ _)
    let ordinaryResolution := EventPartition.Resolution.resolveLeaf refines
      (show cell.interval.width < ordinaryEventWidth from smallEvent.trans_le (rat_min_left _ _))
    let weightedResolution := EventPartition.Resolution.resolveLeaf refines
      (show cell.interval.width < weightedEventWidth from smallEvent.trans_le (rat_min_right _ _))
    obtain ⟨left, right⟩ := query_leaf_clear nonzero depth ambient member lowerClear upperClear
    by_cases neutral : cellIndex2 ordinary defining cell = 0 ∧ signQuery2 defining queried cell.interval = 0
    · exact .inl neutral
    have located : ∃ root : RationalOrderedRoot defining cell.interval.lower cell.interval.upper,
        signQuery2 defining queried cell.interval = 0 ∨
          evalPolyRing root.embedding.ringMap (Pair.Reduction.reducedDenominator weighted defining) root.point = 0 := by
      by_cases weightedZero : signQuery2 defining queried cell.interval = 0
      · let pole := rootOfNonzeroIndex ordinaryResolution
          (Pair.Reduction.reducedDenominator_eval_ne_zero left) (Pair.Reduction.reducedDenominator_eval_ne_zero right)
          (fun ordinaryZero => neutral ⟨ordinaryZero, weightedZero⟩)
        exact ⟨pole.of_equation (reducedDenominator_root pole.embedding.ringMap pole.is_root), .inl weightedZero⟩
      · let pole := rootOfNonzeroIndex weightedResolution
          (Pair.Reduction.reducedDenominator_eval_ne_zero left) (Pair.Reduction.reducedDenominator_eval_ne_zero right)
          weightedZero
        exact ⟨pole.of_equation (reducedDenominator_root pole.embedding.ringMap pole.is_root), .inr pole.is_root⟩
    obtain ⟨root, event⟩ := located
    obtain ⟨ordinaryResult, signs⟩ := atPoint cell member root
    rcases root.order.trichotomy (evalPolyRing root.embedding.ringMap queried root.point) with zero | pos | neg
    · have queryZero : signQuery2 defining queried cell.interval = 0 := by
        apply event.resolve_right
        intro pole
        obtain ⟨_, _, survives, _⟩ := weightedResidueAtRoot root.order.charZero root.embedding.ringMap
          nonzero root.is_root
        exact survives.mp pole zero
      exact .inr ⟨.zero, Certificate.of_query ordinaryResult left right queryZero, root, zero⟩
    · exact .inr ⟨.positive, Certificate.of_query ordinaryResult left right (signs.1 pos), root, pos⟩
    · exact .inr ⟨.negative, Certificate.of_query ordinaryResult left right (signs.2 neg), root, neg⟩
  obtain ⟨cell, member, sign, ⟨root, holds⟩, certificate⟩ :=
    of_witnessed_subdivision (guardNumerator := unit) nonzero depth ambient isolates lowerClear upperClear classify
  have refines := EventPartition.Subdivision.build_leaf_refines unit defining nonzero depth ambient member
  refine ⟨⟨root.widen refines.1 refines.2, sign, certificate, holds⟩, ?_⟩
  intro original
  obtain ⟨leaf, mem, above, below⟩ := leaf_with_root nonzero depth ambient original
  let localRoot : RationalOrderedRoot defining leaf.interval.lower leaf.interval.upper :=
    { original with above := above, below := below }
  obtain ⟨full, up, down⟩ := atPoint leaf mem localRoot
  have counts := EventPartition.Index.build_cellIndex2_sum_for ordinary defining unit defining nonzero depth ambient
  have query := EventPartition.Index.build_cellIndex2_sum_for weighted defining unit defining nonzero depth ambient
  have same := query.trans ((query_sum_at_member leaves classify mem full).2 (counts.symm.trans isolates))
  exact ⟨fun h => same.trans (up h), fun h => same.trans (down h)⟩

/-- A singleton cut realizes its computed sign in an explicit ordered extension. -/
theorem of_singleton_cut {defining queried : CoordinatePolynomial}
    (cut : Interval.Bounds) (isolates : reducedCauchyIndex2 (derivative defining) defining cut.lower cut.upper = 2)
    (endpointClear : defining.eval cut.lower ≠ 0 ∨ defining.eval cut.upper ≠ 0) :
    ∃ (root : RationalOrderedRoot defining cut.lower cut.upper) (sign : RootSign),
      Certificate defining queried cut sign ∧ HoldsAtRoot sign queried root :=
  (singleton_read cut isolates endpointClear).1

/-- Any singleton sign certificate guarantees that its exact certified sign holds
at an ordered algebraic root inside the cut. -/
theorem Certificate.holdsAtRoot {defining queried : CoordinatePolynomial} {cut : Interval.Bounds}
    {sign : RootSign} (certificate : Certificate defining queried cut sign) :
    ∃ root : RationalOrderedRoot defining cut.lower cut.upper, HoldsAtRoot sign queried root := by
  obtain ⟨root, actual, certified, holds⟩ :=
    of_singleton_cut cut certificate.isolates (.inl certificate.lowerClear)
  exact ⟨root, (certified.unique certificate) ▸ holds⟩

end RootSign

end

end Purelib.Polynomial.Dense.Rational.CauchyIndex
