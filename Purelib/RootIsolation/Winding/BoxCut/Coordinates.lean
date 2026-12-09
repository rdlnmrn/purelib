module

public import Purelib.RootIsolation.Sturm.Cut.Basic
public import Purelib.RootIsolation.Winding.BoxCut.Basic
import Purelib.RootIsolation.Exact.Residual
import Purelib.RootIsolation.Sturm.Count.Clearance
public import Purelib.Polynomial.Elimination.Axis.Separated.Eliminant
public import Purelib.Polynomial.Elimination.Separated.Scalar
import Purelib.Polynomial.Elimination.Axis.Separated.Residual
import Purelib.RootIsolation.Sturm.Count.Interior
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Dense.Rational.Nonzero.Search.Interval
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Subdivision
import Purelib.Polynomial.Winding.Box.Subdivision
import Purelib.Geometry.Rational.Box.Subdivision.Coordinate
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.List.Membership

/-! Real and imaginary Sturm cuts localized by the winding of the original complex rectangle. -/

public section

namespace Purelib.RootIsolation.Winding.BoxCut

open Purelib.Data
open Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic Fraction.Order.Field
open Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Rational.Basic (CoordinatePolynomial)
open Dense.Rational.CauchyIndex
open Dense.Rational.Nonzero.Search.Interval
open EventPartition (Subdivision)
open Purelib.Polynomial.Winding.Box.Basic (quadrupledBoxWinding)
open Clearance.Box.Boundary.Basic (BoundaryClearance)
open Sturm.Count.Basic (cellCount2)

private def coordinate (imaginary : Bool) (z : Canonical) : Rational := if imaginary then z.im else z.re
private def lower (imaginary : Bool) (box : Box) : Rational := if imaginary then box.yLower else box.xLower
private def upper (imaginary : Bool) (box : Box) : Rational := if imaginary then box.yUpper else box.xUpper

private theorem coordinate_mem {box : Box} {z : Canonical} (imaginary : Bool) (inside : box.Contains z) :
    lower imaginary box ≤ coordinate imaginary z ∧ coordinate imaginary z ≤ upper imaginary box := by
  cases imaginary
  · exact ⟨inside.1, inside.2.1⟩
  · exact inside.2.2

private def axisCut {box : Box} (imaginary : Bool) (s : Rational)
    (h : lower imaginary box ≤ s ∧ s ≤ upper imaginary box) : box.CoordinateCut :=
  match imaginary with
  | false => .vertical s h
  | true => .horizontal s h

private theorem split_winding (p : CoefficientPolynomial) {box : Box} (imaginary : Bool) (s : Rational)
    (h : lower imaginary box ≤ s ∧ s ≤ upper imaginary box) :
    let c := axisCut imaginary s h
    quadrupledBoxWinding p box = quadrupledBoxWinding p (c.child 0) + quadrupledBoxWinding p (c.child 1) := by
  cases imaginary
  · exact Purelib.Polynomial.Winding.Box.Subdivision.quadrupledBoxWinding_vertical_split p box s h
  · exact Purelib.Polynomial.Winding.Box.Subdivision.quadrupledBoxWinding_horizontal_split p box s h

private def childIndex (high : Bool) : Fin 2 := if high then 1 else 0

private theorem child_boundary {box : Box} (im high : Bool) {s : Rational}
    (h : lower im box ≤ s ∧ s ≤ upper im box) {z : Canonical}
    (edge : Box.Boundary.OnBoxBoundary ((axisCut im s h).child (childIndex high)) z) :
    Box.Boundary.OnBoxBoundary box z ∨ coordinate im z = s := by
  have inside := ((axisCut im s h).child_refines (childIndex high)).contains edge.1
  by_cases onLine : coordinate im z = s
  · exact .inr onLine
  apply Or.inl
  refine ⟨inside, ?_⟩
  cases im <;> cases high <;>
    rcases edge.2 with left | right | bottom | top
  all_goals first
    | exact (onLine left).elim
    | exact (onLine right).elim
    | exact (onLine bottom).elim
    | exact (onLine top).elim
    | exact .inl left
    | exact .inr (.inl right)
    | exact .inr (.inr (.inl bottom))
    | exact .inr (.inr (.inr top))

private theorem child_proper {box : Box} (proper : box.Proper) (im high : Bool) {s : Rational}
    (l : lower im box < s) (u : s < upper im box) :
    ((axisCut im s ⟨l.le, u.le⟩).child (childIndex high)).Proper := by
  cases im <;> cases high
  · exact ⟨l, proper.2⟩
  · exact ⟨u, proper.2⟩
  · exact ⟨proper.1, l⟩
  · exact ⟨proper.1, u⟩

private theorem child_span {box : Box} (im high : Bool) {s : Rational}
    (h : lower im box ≤ s ∧ s ≤ upper im box) :
    let child := (axisCut im s h).child (childIndex high)
    lower im child = (if high then s else lower im box) ∧
      upper im child = (if high then upper im box else s) := by
  cases im <;> cases high <;> exact ⟨rfl, rfl⟩

/-- A nested positive-winding rectangle and its projected containment in the current Sturm cell. -/
private structure Located {p : CoefficientPolynomial} (ambient : Box) (im : Bool) (cell : Interval.Proper.Cell)
    (box : Box) : Prop where
  nested : box.Refines ambient
  proper : box.Proper
  clear : Nonempty (BoundaryClearance p box)
  winding : quadrupledBoxWinding p box ≠ 0
  span : cell.interval.lower ≤ lower im box ∧ upper im box ≤ cell.interval.upper

private theorem child_clear {p : CoefficientPolynomial} {box : Box} (im high : Bool) {s floor : Rational}
    (h : lower im box ≤ s ∧ s ≤ upper im box) (clear : Nonempty (BoundaryClearance p box))
    (pos : 0 < floor) (line : ∀ z, box.Contains z → coordinate im z = s → floor ≤ (p.eval z).normSq) :
    Nonempty (BoundaryClearance p ((axisCut im s h).child (childIndex high))) := by
  obtain ⟨c⟩ := clear
  refine ⟨⟨min c.bound floor, Fraction.Order.Basic.lt_min c.positive pos, fun z edge => ?_⟩⟩
  rcases child_boundary im high h edge with outer | wall
  · exact (Fraction.Order.Basic.min_le_left _ _).trans (c.lower z outer)
  · exact (Fraction.Order.Basic.min_le_right _ _).trans
      (line z (((axisCut im s h).child_refines _).contains edge.1) wall)

private def ResidualBound (p : CoefficientPolynomial) (q : CoordinatePolynomial) (ambient : Box) (im : Bool) : Prop :=
  ∃ M : Rational, 0 < M ∧ ∀ z, ambient.Contains z →
    (q.eval (coordinate im z)) ^ 2 ≤ M * (p.eval z).normSq

private theorem child_located {p : CoefficientPolynomial} {q : CoordinatePolynomial} {ambient box : Box}
    {im : Bool} {cell : Interval.Proper.Cell} (located : Located (p := p) ambient im cell box)
    (bound : ResidualBound p q ambient im) {s : Rational} (regular : q.eval s ≠ 0)
    (l : lower im box < s) (u : s < upper im box) (high : Bool) (target : Interval.Proper.Cell)
    (span : target.interval.lower ≤ (if high then s else lower im box) ∧
      (if high then upper im box else s) ≤ target.interval.upper)
    (w : quadrupledBoxWinding p ((axisCut im s ⟨l.le, u.le⟩).child (childIndex high)) ≠ 0) :
    Located (p := p) ambient im target ((axisCut im s ⟨l.le, u.le⟩).child (childIndex high)) := by
  obtain ⟨M, mp, majorize⟩ := bound
  let cut := axisCut im s ⟨l.le, u.le⟩
  have cs := child_span im high ⟨l.le, u.le⟩
  refine ⟨(cut.child_refines _).trans located.nested, child_proper located.proper im high l u,
    child_clear im high _ located.clear (div_pos_direct (exact_rational_sq_pos regular) mp) ?_, w, ?_⟩
  · intro z hz onLine
    apply (div_le_iff_pos mp).mpr
    have estimate := majorize z (located.nested.contains hz)
    rw [onLine, mul_comm M _] at estimate
    exact estimate
  · exact ⟨span.1.trans_eq cs.1.symm, cs.2.trans_le span.2⟩

private theorem occupied {p : CoefficientPolynomial} {q : CoordinatePolynomial} {ambient box : Box}
    {im : Bool} {cell : Interval.Proper.Cell} (located : Located (p := p) ambient im cell box)
    (bound : ResidualBound p q ambient im) (lo : q.eval cell.interval.lower ≠ 0) : cellCount2 q cell ≠ 0 := by
  intro zero
  obtain ⟨M, mp, majorize⟩ := bound
  obtain ⟨floor, fp, away⟩ := Sturm.Count.abs_eval_lower_bound_of_count_zero cell (.inl lo) zero
  obtain ⟨c⟩ := located.clear
  obtain ⟨z, hz, small⟩ := Exact.exists_small_residual located.proper c located.winding
    (div_pos_direct (pow_pos_direct fp 2) mp)
  have inside := hz.contains
  have mem := coordinate_mem im inside
  have floorBound := away (coordinate im z) ⟨located.span.1.trans mem.1, mem.2.trans located.span.2⟩
  have squares := pow_le_pow_direct fp.le floorBound 2
  rw [Rat.Bounds.Abs.abs_sq_direct] at squares
  have upperBound := majorize z (located.nested.contains inside)
  rw [mul_comm M _] at upperBound
  exact (not_lt_of_ge (squares.trans upperBound)) ((lt_div_iff_pos mp).mp small)

private def Found (p : CoefficientPolynomial) (q : CoordinatePolynomial) (ambient : Box) (im : Bool) :=
  {cell : Interval.Proper.Cell // q.eval cell.interval.lower ≠ 0 ∧ q.eval cell.interval.upper ≠ 0 ∧
    cellCount2 q cell = 2 ∧ ∃ box, Located (p := p) ambient im cell box}

/-- Follow only the winding-carrying half of each regular scalar split. -/
private def selectCell {p : CoefficientPolynomial} {q : CoordinatePolynomial} {ambient : Box} {im : Bool}
    (nz : q.isZero = false) (majorant : ResidualBound p q ambient im) (depth : Nat)
    (cell : Interval.Proper.Cell) (box : Box) (located : Located (p := p) ambient im cell box)
    (lo : q.eval cell.interval.lower ≠ 0) (hi : q.eval cell.interval.upper ≠ 0)
    (resolved : ∀ c ∈ (Subdivision.build (.constant 1) q nz depth cell).leaves,
      cellCount2 q c = 0 ∨ cellCount2 q c = 2) : Found p q ambient im :=
  if singleton : cellCount2 q cell = 2 then ⟨cell, lo, hi, singleton, box, located⟩
  else match depth with
  | 0 => False.elim ((resolved cell (.head _)).elim (occupied located majorant lo) singleton)
  | n + 1 =>
    let cut := EventPartition.Cut.safeSplit (.constant 1) q nz cell
    have mid := query_cut_clear nz cell
    have visitLeft (region : Box) (fits : Located (p := p) ambient im cut.leftCell region) :=
      selectCell nz majorant n cut.leftCell region fits lo mid
        (fun c m => resolved c (List.Membership.mem_append.mpr (.inl m)))
    have visitRight (region : Box) (fits : Located (p := p) ambient im cut.rightCell region) :=
      selectCell nz majorant n cut.rightCell region fits mid hi
        (fun c m => resolved c (List.Membership.mem_append.mpr (.inr m)))
    if below : upper im box ≤ cut.cut then
      visitLeft box { located with span := ⟨located.span.1, below⟩ }
    else if above : cut.cut ≤ lower im box then
      visitRight box { located with span := ⟨above, located.span.2⟩ }
    else
      let l := lt_of_not_ge above
      let u := lt_of_not_ge below
      let split := axisCut im cut.cut ⟨l.le, u.le⟩
      if first : quadrupledBoxWinding p (split.child 0) = 0 then
        have second : quadrupledBoxWinding p (split.child 1) ≠ 0 := fun zero => located.winding
          ((split_winding p im cut.cut ⟨l.le, u.le⟩).trans (by rw [first, zero]; rfl))
        visitRight (split.child 1)
          (child_located located majorant mid l u true cut.rightCell ⟨le_rfl, located.span.2⟩ second)
      else
        visitLeft (split.child 0)
          (child_located located majorant mid l u false cut.leftCell ⟨located.span.1, le_rfl⟩ first)

private def eliminant (im : Bool) (p : CoefficientPolynomial) : CoordinatePolynomial :=
  if im then Elimination.Axis.Separated.Eliminant.horizontalEliminant p else
    Elimination.Separated.Scalar.scalarEliminant p

private def coordinateCell (b : SingletonBox) (im : Bool) :
    Found b.squarefree (eliminant im b.squarefree) b.box im := by
  let p := b.squarefree
  let q := eliminant im p
  have w : quadrupledBoxWinding p b.box ≠ 0 := b.winding_ne_zero
  have pnz : p.isZero = false := b.squarefree_nonzero
  have deg : 0 < p.natDegree := b.squarefree_degree_pos
  have nz : q.isZero = false := by
    cases im
    · exact Elimination.Separated.Scalar.scalarEliminant_nonzero p pnz
    · exact Elimination.Axis.Separated.Eliminant.horizontalEliminant_nonzero p pnz
  have bound : ResidualBound p q b.box im := by
    unfold ResidualBound
    cases im
    · obtain ⟨M, mp, h⟩ := Elimination.Axis.Separated.verticalResidualBound p deg b.box
      exact ⟨M, mp, fun z hz => (h z hz).trans_eq (congrArg (M * ·) (Gaussian.Norm.Basic.normSq_eq_canonical _))⟩
    · obtain ⟨M, mp, h⟩ := Elimination.Axis.Separated.horizontalResidualBound p deg b.box
      exact ⟨M, mp, fun z hz => (h z hz).trans_eq (congrArg (M * ·) (Gaussian.Norm.Basic.normSq_eq_canonical _))⟩
  let a := lower im b.box
  let d := upper im b.box
  have ad : a ≤ d := by cases im; exact b.box.x_valid; exact b.box.y_valid
  have previous : a - 1 < a := ((add_lt_add_left_direct (by decide : (-1 : Rational) < 0) a).trans_eq (add_zero a))
  have next : d < d + 1 := (add_zero d).symm.trans_lt (add_lt_add_left_direct (by decide : (0 : Rational) < 1) d)
  let left := interiorSearchValue q q.natDegree previous nz (Nat.le_refl _)
  let right := interiorSearchValue q q.natDegree next nz (Nat.le_refl _)
  have hl := interiorSearchValue_spec q q.natDegree previous nz (Nat.le_refl _)
  have hr := interiorSearchValue_spec q q.natDegree next nz (Nat.le_refl _)
  let cell : Interval.Proper.Cell := ⟨⟨left, right, (hl.2.2.le.trans ad).trans hr.2.1.le⟩,
    (hl.2.2.trans_le ad).trans hr.2.1⟩
  have located : Located (p := p) b.box im cell b.box :=
    ⟨Box.refines_refl _, b.proper, ⟨b.owner.clearance⟩, w, hl.2.2.le, hr.2.1.le⟩
  exact selectCell nz bound (Sturm.Count.isolationDepth q nz cell) cell b.box located hl.1 hr.1
    fun c m => (Sturm.Count.resolved cell hl.1 hr.1 (Nat.le_refl _) c m).imp And.left And.left

private def projectedCut (b : SingletonBox) (im : Bool) : Sturm.Cut.SingletonCut :=
  let c := coordinateCell b im
  ⟨eliminant im b.squarefree, c.val, c.property.1, c.property.2.1, c.property.2.2.1⟩

/-- Isolate the real and imaginary coordinates of one complex root using two finite Sturm cuts.
Each scalar search follows the nonzero winding through regular lines of its coordinate eliminant. -/
def toCoordinateCuts (b : SingletonBox) : Sturm.Cut.SingletonCut × Sturm.Cut.SingletonCut :=
  (projectedCut b false, projectedCut b true)

/-- The projected defining polynomials are the real and quarter-turned imaginary eliminants of the retained radical. -/
theorem toCoordinateCuts_polynomials (b : SingletonBox) :
    (toCoordinateCuts b).1.poly = Elimination.Separated.Scalar.scalarEliminant b.squarefree ∧
      (toCoordinateCuts b).2.poly = Elimination.Axis.Separated.Eliminant.horizontalEliminant b.squarefree :=
  ⟨rfl, rfl⟩

private theorem projection_localizes (b : SingletonBox) (im : Bool) :
    ∃ ε : Rational, 0 < ε ∧ ∀ z : Canonical, b.box.Contains z → (b.squarefree.eval z).normSq < ε →
      (projectedCut b im).cell.interval.lower < coordinate im z ∧
        coordinate im z < (projectedCut b im).cell.interval.upper := by
  obtain ⟨box, located⟩ := (coordinateCell b im).property.2.2.2
  obtain ⟨clear⟩ := located.clear
  let original := b.owner.clearance
  refine ⟨min clear.bound original.bound, Fraction.Order.Basic.lt_min clear.positive original.positive, ?_⟩
  intro z hz small
  have inside := Exact.inside_nested_of_small_residual located.proper clear original located.nested
    located.winding b.singleton hz (small.trans_le (Fraction.Order.Basic.min_le_left _ _))
      (small.trans_le (Fraction.Order.Basic.min_le_right _ _))
  have strict : lower im box < coordinate im z ∧ coordinate im z < upper im box := by
    cases im
    · exact ⟨inside.1, inside.2.1⟩
    · exact inside.2.2
  exact ⟨located.span.1.trans_lt strict.1, strict.2.trans_le located.span.2⟩

/-- Sufficiently small residuals in the original box place both coordinates strictly inside their projected cuts.
One common positive rational tolerance controls the two readings of the same Gaussian point. -/
theorem toCoordinateCuts_localizes (b : SingletonBox) :
    ∃ ε : Rational, 0 < ε ∧ ∀ z : Canonical, b.box.Contains z → (b.squarefree.eval z).normSq < ε →
      (toCoordinateCuts b).1.cell.interval.lower < z.re ∧ z.re < (toCoordinateCuts b).1.cell.interval.upper ∧
      (toCoordinateCuts b).2.cell.interval.lower < z.im ∧ z.im < (toCoordinateCuts b).2.cell.interval.upper := by
  obtain ⟨x, xp, real⟩ := projection_localizes b false
  obtain ⟨y, yp, imag⟩ := projection_localizes b true
  refine ⟨min x y, Fraction.Order.Basic.lt_min xp yp, fun z hz small => ?_⟩
  have h := real z hz (small.trans_le (Fraction.Order.Basic.min_le_left _ _))
  exact ⟨h.1, h.2, imag z hz (small.trans_le (Fraction.Order.Basic.min_le_right _ _))⟩

end Purelib.RootIsolation.Winding.BoxCut

end
