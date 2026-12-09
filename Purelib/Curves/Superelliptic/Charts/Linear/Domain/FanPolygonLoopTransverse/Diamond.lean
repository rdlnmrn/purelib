module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.FanPolygonLoopTransverse.Subdivision
import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side.Angular
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Tactic.Ring

/-!
# The four original straight edges of a reciprocal diamond

Its axis vertices are in the interiors of their own fan sectors.
Each original straight edge crosses one true radial contact at the
interior midpoint. The retained two-child programs join at the
original axis vertices and close through those four actual cuts.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanPolygonLoop.Transverse.Diamond

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_pos normSq_zero)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts (crossings)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RationalFunctions.Curve.Canonical.Line
open Purelib.Topology.Surface.Sewing.SewingRetraction (WordRoute)
open Polygon (next previous next_previous)
open ReciprocalSector (diagonalCoordinates)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- The four unit axis points follow the original fan-side order in reciprocal coordinates. -/
private def unitVertex (index : Fin 4) : Canonical :=
  if index.val = 0 then ⟨0, 1⟩ else if index.val = 1 then ⟨1, 0⟩
  else if index.val = 2 then ⟨0, -1⟩ else ⟨-1, 0⟩

/-- The actual reciprocal diamond uses the positive radius of the admitted square. -/
def vertex (saved : LinearCharts curve degree) (index : Fin 4) : Canonical :=
  scale (reciprocalDomainRadius saved.radius) (unitVertex index)

/-- Scaling a nonzero Gaussian by a positive rational keeps its nonzero original point. -/
private theorem scaled_nonzero {radius : Rational} (positive : 0 < radius) {point : Canonical}
    (nonzero : point ≠ 0) : scale radius point ≠ 0 := by
  intro vanishes
  have original := (Gaussian.Scale.normSq_scale radius point).symm.trans
    ((congrArg normSq vanishes).trans normSq_zero)
  exact (mul_pos_direct (pow_pos_direct positive 2) (normSq_pos nonzero)).ne' original

/-- Every original diamond vertex lies in the same actual admitted reciprocal square. -/
theorem vertex_inside (saved : LinearCharts curve degree) (index : Fin 4) :
    (domain saved).Contains (vertex saved index) := by
  let radius := reciprocalDomainRadius saved.radius
  let point := unitVertex index
  have paid := (reciprocalDomainRadius_positive saved.radius_positive).le
  have all : ∀ index : Fin 4,
      (-1 : Rational) ≤ (unitVertex index).re ∧ (unitVertex index).re ≤ 1 ∧
      (-1 : Rational) ≤ (unitVertex index).im ∧ (unitVertex index).im ≤ 1 := by decide
  have low {value : Rational} (bound : -1 ≤ value) : -radius ≤ radius * value :=
    (show -radius = radius * (-1) by ring1).trans_le (mul_le_mul_of_nonneg_left_direct bound paid)
  have high {value : Rational} (bound : value ≤ 1) : radius * value ≤ radius :=
    (mul_le_mul_of_nonneg_left_direct bound paid).trans_eq (by ring1)
  change -radius ≤ radius * point.re ∧ radius * point.re ≤ radius ∧
    -radius ≤ radius * point.im ∧ radius * point.im ≤ radius
  exact ⟨low (all index).1, high (all index).2.1, low (all index).2.2.1, high (all index).2.2.2⟩

/-- The signed diagonal coordinates commute with the original positive dilation. -/
private theorem diagonal_scale (radius : Rational) (point : Canonical) :
    diagonalCoordinates (scale radius point) = scale radius (diagonalCoordinates point) := by
  apply Gaussian.Basic.ext
  · change radius * point.re + radius * point.im = radius * (point.re + point.im)
    ring1
  · change radius * point.re - radius * point.im = radius * (point.re - point.im)
    ring1

/-- A common nonzero dilation leaves the actual single-coordinate zero cuts unchanged. -/
private theorem crossings_scale {radius : Rational} (nonzero : radius ≠ 0) (start velocity : Rational) :
    crossings (radius * start) (radius * velocity) [0] = crossings start velocity [0] := by
  unfold crossings
  by_cases stationary : velocity = 0
  · rw [stationary, show radius * 0 = 0 by ring1, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (Rat.Fraction.Field.mul_ne_zero_direct nonzero stationary), ite_eq_right stationary]
    change [(0 - radius * start) / (radius * velocity)] = [(0 - start) / velocity]
    have read : 0 - radius * start = radius * (0 - start) := by ring1
    rw [read, Rat.Fraction.Field.mul_div_mul_left_direct radius _ _ nonzero]

/-- The original two diagonal zero-cut lists commute with positive dilation of a whole original arc. -/
private theorem cuts_scale {radius : Rational} (nonzero : radius ≠ 0) (first last : Canonical) :
    Radial.cuts (scale radius first) (scale radius last) = Radial.cuts first last := by
  unfold Radial.cuts
  have real : radius * last.re - radius * first.re = radius * (last.re - first.re) := by ring1
  have imag : radius * last.im - radius * first.im = radius * (last.im - first.im) := by ring1
  change crossings (radius * first.re) (radius * last.re - radius * first.re) [0] ++
      crossings (radius * first.im) (radius * last.im - radius * first.im) [0] = _
  rw [real, imag, crossings_scale nonzero, crossings_scale nonzero]

/-- The exact original radial cut bank requests the single midpoint of each actual diamond arc. -/
theorem radial_cuts (saved : LinearCharts curve degree) (index : Fin 4) :
    Radial.cuts (diagonalCoordinates (vertex saved index)) (diagonalCoordinates (vertex saved (next index))) =
      [1 / 2] := by
  have unit : ∀ index : Fin 4,
      Radial.cuts (diagonalCoordinates (unitVertex index)) (diagonalCoordinates (unitVertex (next index))) = [1 / 2] :=
    by decide
  unfold vertex
  rw [diagonal_scale, diagonal_scale, cuts_scale (reciprocalDomainRadius_positive saved.radius_positive).ne']
  exact unit index

/-- The original square pays the unchanged input edge and its actual diagonal cut partition. -/
def edge (saved : LinearCharts curve degree) (index : Fin 4) :
    FanSegment.Prepared saved (vertex saved index) (vertex saved (next index)) :=
  ⟨Radial.partition (diagonalCoordinates (vertex saved index)) (diagonalCoordinates (vertex saved (next index))),
    vertex_inside saved index, vertex_inside saved (next index)⟩

/-- The retained partition of a segment with one strict midpoint cut has exactly two cells. -/
private theorem two_intervals (partition : AxisPartition 0 1 [1 / 2]) : partition.intervals.length = 2 := by
  let half : Rational := 1 / 2
  let quarter : Rational := 1 / 4
  let threeQuarters : Rational := 3 / 4
  have middle : half ∈ partition.coordinates :=
    partition.cut_mem (List.Mem.head []) ⟨by decide, by decide⟩
  have ends (point : Rational) (member : point ∈ partition.coordinates) :
      point = 0 ∨ point = 1 ∨ point = half := by
    rcases (partition.coordinates_spec point).mp member with low | high | cut
    · exact .inl low
    · exact .inr (.inl high)
    · exact .inr (.inr (Purelib.Data.List.Membership.mem_singleton.mp cut.1))
  let left := partition.locate quarter ⟨by decide, by decide⟩
  let right := partition.locate threeQuarters ⟨by decide, by decide⟩
  have leftGap (point : Rational) (member : point ∈ partition.coordinates) : point ≤ 0 ∨ half ≤ point := by
    rcases ends point member with rfl | rfl | rfl
    · exact .inl (by decide)
    · exact .inr (by decide)
    · exact .inr (by decide)
  have rightGap (point : Rational) (member : point ∈ partition.coordinates) : point ≤ half ∨ 1 ≤ point := by
    rcases ends point member with rfl | rfl | rfl
    · exact .inl (by decide)
    · exact .inr (by decide)
    · exact .inl (by decide)
  have leftEnds := partition.interval_endpoints_of_gap 0 half quarter partition.lower_mem middle leftGap
    ⟨by decide, by decide⟩ left.member left.inside
  have rightEnds := partition.interval_endpoints_of_gap half 1 threeQuarters middle partition.upper_mem rightGap
    ⟨by decide, by decide⟩ right.member right.inside
  have distinct : left.interval ≠ right.interval := by
    intro same
    have lower := congrArg (fun cell => cell.lower) same
    exact (show (0 : Rational) ≠ half by decide) (leftEnds.1.symm.trans (lower.trans rightEnds.1))
  have lowerBound : 2 ≤ partition.intervals.length := by
    cases actual : partition.intervals with
    | nil => exact (List.not_mem_nil (actual ▸ left.member)).elim
    | cons first rest =>
      cases rest with
      | nil =>
        have l := Purelib.Data.List.Membership.mem_singleton.mp (actual ▸ left.member)
        have r := Purelib.Data.List.Membership.mem_singleton.mp (actual ▸ right.member)
        exact (distinct (l.trans r.symm)).elim
      | cons second tail => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le tail.length))
  exact Nat.le_antisymm (partition.count_eq ▸ partition.count_le) lowerBound

/-- Exactly two actual intervals cover the original diamond edge. -/
theorem edge_length (saved : LinearCharts curve degree) (index : Fin 4) :
    (edge saved index).val.intervals.length = 2 := by
  have two (cuts : List Rational) (same : cuts = [1 / 2]) (partition : AxisPartition 0 1 cuts) :
      partition.intervals.length = 2 := by
    cases same
    exact two_intervals partition
  exact two _ (radial_cuts saved index) (edge saved index).val

/-- The original two ordered cells preserve zero, the actual cut and one. -/
def cells (saved : LinearCharts curve degree) (index : Fin 4) :
    FanSegment.Prepared.TwoCells (edge saved index) 0 1 :=
  FanSegment.Prepared.twoCells (edge saved index) (edge_length saved index)

/-- The shared time of both actual children is the original physical half time. -/
theorem midpoint (saved : LinearCharts curve degree) (index : Fin 4) :
    (cells saved index).left.val.upper = 1 / 2 := by
  let prepared := edge saved index
  let actual := cells saved index
  let half : Rational := 1 / 2
  have required : half ∈ Radial.cuts (diagonalCoordinates (vertex saved index))
      (diagonalCoordinates (vertex saved (next index))) :=
    (radial_cuts saved index).symm ▸ List.Mem.head []
  have present : half ∈ prepared.val.coordinates := prepared.val.cut_mem required ⟨by decide, by decide⟩
  have leHalf : actual.left.val.upper ≤ half := by
    rcases prepared.val.coordinate_outside actual.left.property present with before | after
    · exact ((lt_irrefl (0 : Rational)) ((by decide : (0 : Rational) < half).trans_le
        (before.trans_eq actual.start))).elim
    · exact after
  have halfLe : half ≤ actual.left.val.upper := by
    rcases prepared.val.coordinate_outside actual.right.property present with before | after
    · exact before.trans_eq actual.shared.symm
    · exact ((lt_irrefl (1 : Rational)) ((by decide : half < (1 : Rational)).trans_le
        (actual.finish.symm.trans_le after))).elim
  exact Rat.Fraction.Order.Basic.le_antisymm _ _ leHalf halfLe

/-- Conjugation commutes with real scaling of the same original point. -/
private theorem conj_scale (radius : Rational) (point : Canonical) :
    (scale radius point).conj = scale radius point.conj :=
  Gaussian.Basic.ext rfl (by change -(radius * point.im) = radius * -point.im; ring1)

/-- An actual sector containing the nonzero axis vertex has the corresponding unique original side. -/
theorem vertex_side (saved : LinearCharts curve degree) (index side : Fin 4)
    (contains : ReciprocalSector side (vertex saved index)) : side = index := by
  let radius := reciprocalDomainRadius saved.radius
  let point := vertex saved index
  have positive := reciprocalDomainRadius_positive saved.radius_positive
  have unitNonzero : ∀ index : Fin 4, unitVertex index ≠ 0 := by decide
  have nonzero : point ≠ 0 := scaled_nonzero positive (unitNonzero index)
  have limit := (ReciprocalSector.line_signed_lower point point side contains contains nonzero nonzero
    ⟨0, by decide, by decide⟩).1
  have paid : 0 < sideWeight point.conj side :=
    limit.trans_le (Rat.Fraction.Order.Basic.min_le_left _ _)
  by_cases same : side = index
  · exact same
  · have outside : ∀ index side : Fin 4, side ≠ index → sideWeight (unitVertex index).conj side ≤ 0 := by decide
    have read : sideWeight point.conj side = radius * sideWeight (unitVertex index).conj side :=
      (congrArg (fun value => sideWeight value side) (conj_scale radius (unitVertex index))).trans
        (sideWeight_scale radius _ side)
    have impossible := read.trans_le ((mul_le_mul_of_nonneg_left_direct (outside index side same) positive.le).trans_eq
      (show radius * 0 = 0 by ring1))
    exact (paid.2 impossible).elim

/-- Positive scaling of both original endpoints scales their unchanged affine segment. -/
private theorem affine_scale (radius : Rational) (first last : Canonical) (time : Rational) :
    Affine.line (scale radius first) (scale radius last - scale radius first) time =
      scale radius (Affine.line first (last - first) time) := by
  apply Gaussian.Basic.ext <;>
    simp only [Affine.line, Gaussian.Scale.scale_re, Gaussian.Scale.scale_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;>
    ring1

/-- The actual interior cut lies away from the collapsed apex. -/
theorem midpoint_nonzero (saved : LinearCharts curve degree) (index : Fin 4) :
    (cells saved index).left.lastPoint ≠ 0 := by
  have unit : ∀ i : Fin 4,
      Affine.line (unitVertex i) (unitVertex (next i) - unitVertex i) (1 / 2) ≠ 0 := by decide
  unfold FanSegment.Prepared.Cell.lastPoint
  rw [midpoint]
  unfold vertex
  rw [affine_scale]
  exact scaled_nonzero (reciprocalDomainRadius_positive saved.radius_positive) (unit index)

/-- Prepare the two actual original child programs at their nonzero shared interior contact. -/
def prepareEdge (saved : LinearCharts curve degree) (index : Fin 4) :
    {result : (prepared : FanSegment.Prepared saved (vertex saved index) (vertex saved (next index))) ×
        FanSegment.Prepared.Subdivision saved prepared //
      result.2.leftSide = index ∧ result.2.rightSide = next index ∧ result.2.cells.left.val.upper = 1 / 2} := by
  let prepared := edge saved index
  let retained := FanSegment.Prepared.twoCells prepared (edge_length saved index)
  let before := FanSegment.side (vertex saved index) (vertex saved (next index)) retained.left.val
  let after := FanSegment.side (vertex saved index) (vertex saved (next index)) retained.right.val
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  let one : UnitParameter := ⟨1, by decide, by decide⟩
  have start : Affine.line retained.left.firstPoint (retained.left.lastPoint - retained.left.firstPoint) 0 =
      vertex saved index := (Affine.line_zero _ _).trans retained.firstPoint
  have finish : Affine.line retained.right.firstPoint (retained.right.lastPoint - retained.right.firstPoint) 1 =
      vertex saved (next index) := (Affine.line_one _ _).trans retained.lastPoint
  have beforeSector : ReciprocalSector before (vertex saved index) :=
    (congrArg (ReciprocalSector before) start).mp (retained.left.sector zero)
  have afterSector : ReciprocalSector after (vertex saved (next index)) :=
    (congrArg (ReciprocalSector after) finish).mp (retained.right.sector one)
  have beforeRead : before = index := vertex_side saved index before beforeSector
  have afterRead : after = next index := vertex_side saved (next index) after afterSector
  have nextDistinct : ∀ i : Fin 4, i ≠ next i := by decide
  have different : before ≠ after := fun same => nextDistinct index (beforeRead.symm.trans (same.trans afterRead))
  let split := FanSegment.Prepared.subdivide saved prepared retained (midpoint_nonzero saved index) different
  have same : split.cells = retained :=
    FanSegment.Prepared.subdivide_cells saved prepared retained (midpoint_nonzero saved index) different
  have leftSide : split.leftSide = index := by
    change FanSegment.side _ _ split.cells.left.val = index
    exact (congrArg (fun cells => FanSegment.side _ _ cells.left.val) same).trans beforeRead
  have rightSide : split.rightSide = next index := by
    change FanSegment.side _ _ split.cells.right.val = next index
    exact (congrArg (fun cells => FanSegment.side _ _ cells.right.val) same).trans afterRead
  have shared : split.cells.left.val.upper = 1 / 2 :=
    (congrArg (fun cells => cells.left.val.upper) same).trans (midpoint saved index)
  exact ⟨⟨prepared, split⟩, leftSide, rightSide, shared⟩

/-- The actual four directed edge subdivisions retain their original side order and exact midpoint clocks. -/
def prepareBank (saved : LinearCharts curve degree) :
    {bank : SubdivisionBank saved (vertex saved) // ∀ index,
      (bank.get index).2.leftSide = index ∧ (bank.get index).2.rightSide = next index ∧
        (bank.get index).2.cells.left.val.upper = 1 / 2} := by
  let original := DependentVector.ofFn (prepareEdge saved)
  let actual := fun index candidate (_ : candidate = original.get index) => candidate.val
  let bank := original.map actual
  refine ⟨bank, fun index => ?_⟩
  have read := DependentVector.map_get original actual index
  rewrite [read]
  exact (original.get index).property

/-- All four raw axis turns join the adjacent child restrictions inside their actual original sector. -/
theorem compatible (saved : LinearCharts curve degree) : (prepareBank saved).val.Compatible := fun index =>
  ((prepareBank saved).property (previous index)).2.1.trans
    ((next_previous index).trans ((prepareBank saved).property index).1.symm)

/-- The full nondegenerate raw diamond closes through the original four paid transverse contacts. -/
def prepare (saved : LinearCharts curve degree) :
    (bank : SubdivisionBank saved (vertex saved)) ×
      (prepared : bank.trajectory.Prepared saved) × bank.trajectory.Cycle prepared :=
  let bank := (prepareBank saved).val
  ⟨bank, bank.nativeCycle saved (compatible saved)⟩

/-- Fill the actual signed word of the same original subdivided diamond. -/
def fill (saved : LinearCharts curve degree)
    (diamond : (bank : SubdivisionBank saved (vertex saved)) ×
      (prepared : bank.trajectory.Prepared saved) × bank.trajectory.Cycle prepared) :
    WordRoute saved.face [] (ChartPath.word saved diamond.2.2.val) :=
  Polygon.Trajectory.fillCycle saved diamond.2.2

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanPolygonLoop.Transverse.Diamond
