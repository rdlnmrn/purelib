module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCutKeptWallTraceBoundary
public import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Geometry.Triangles.AffineCut
import Purelib.Geometry.Plane.Point.Dot
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Fin.Check
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Move the kept wall endpoint to its retained root representative -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.WallTrace

namespace OriginalChord

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (mul_right_cancel_of_ne)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin (Check)
open Purelib.Data.List (Path)
open Purelib.Data renaming Vector → VertexVector
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Affine (line line_one line_zero)
open Purelib.Geometry.Rational.Box (coordinate_between)
open Purelib.Geometry.Triangles.AffineCut (level level_eq)
open Purelib.Geometry.Plane.Point.Dot (pointVectorDot)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Triangulation

variable {model : Sparse Rational 2} {source}
variable {cell lowCell highCell : ClipCell model source} {axis : Axis} {depth childDepth : Nat}
variable {parent : ContactArc cell axis depth}
variable {low : ContactTurn.AtDepth lowCell childDepth} {high : ContactTurn.AtDepth highCell childDepth}
variable {cut : parent.PivotCut low high} {wall : cut.KeptWall}
variable {vertices faces : Nat} {original : Triangulation vertices faces}
variable {current : Fan.State original} {entry exit : Fin current.owner.boundary.length}
variable {trace : wall.WallTrace current.checked current.points.get entry exit}
variable (chord : OriginalChord current trace)

/-- The actual ordered directed interior wall occurrences returned by the side checker. -/
public abbrev SidePath :=
  Path (Side chord.state.owner) (fun _ => True) chord.first (chord.interior ++ [chord.last])

/-- Move only the original contour endpoint along the supporting wall.

Clock zero reads the original affine chord. Clock one reads the
actual root representative retained by the original pivot cut.
-/
public def pointAt (clock : Rational) (vertex : Fin chord.state.vertexCount) : Canonical :=
  if vertex.val = chord.last.val then
    let old := chord.state.points.get chord.last
    line old (cut.joint - old) clock
  else chord.state.points.get vertex

/-- The actual chosen endpoint follows the affine path from its original position to the retained joint. -/
public theorem pointAt_terminal (clock : Rational) :
    chord.pointAt clock chord.last = line trace.span.last.point (cut.joint - trace.span.last.point) clock := by
  unfold pointAt
  rw [ite_eq_left rfl, chord.ends.2]

/-- Every other vertex keeps its exact original coordinate at every clock. -/
public theorem pointAt_other (clock : Rational) (vertex : Fin chord.state.vertexCount)
    (different : vertex ≠ chord.last) : chord.pointAt clock vertex = chord.state.points.get vertex := by
  unfold pointAt
  exact ite_eq_right (fun equal => different (Fin.ext equal))

/-- Clock zero reads the exact original point bank. -/
public theorem pointAt_zero (vertex : Fin chord.state.vertexCount) :
    chord.pointAt 0 vertex = chord.state.points.get vertex := by
  unfold pointAt
  split
  · rename_i same
    rw [line_zero, show vertex = chord.last from Fin.ext same]
  · rfl

/-- Clock one places the original endpoint at the actual retained representative. -/
public theorem pointAt_joint : chord.pointAt 1 chord.last = cut.joint :=
  (chord.pointAt_terminal 1).trans (line_one _ _)

private def flag (vertex : Fin chord.state.vertexCount) : Rational :=
  if vertex.val = chord.last.val then 1 else 0

private theorem pointAt_shift (clock : Rational) (vertex : Fin chord.state.vertexCount) :
    chord.pointAt clock vertex =
      line (chord.state.points.get vertex) (cut.joint - chord.state.points.get chord.last)
        (clock * chord.flag vertex) := by
  unfold pointAt flag
  by_cases same : vertex.val = chord.last.val
  · rw [ite_eq_left same, ite_eq_left same, mul_one, show vertex = chord.last from Fin.ext same]
  · rw [ite_eq_right same, ite_eq_right same, mul_zero, line_zero]

private theorem observeAt (read : Canonical → Rational)
    (affine : ∀ a b t, read (line a (b - a) t) = read a + t * (read b - read a))
    (clock : Rational) (vertex : Fin chord.state.vertexCount) :
    read (chord.pointAt clock vertex) =
      read (chord.pointAt 0 vertex) + clock * (read (chord.pointAt 1 vertex) - read (chord.pointAt 0 vertex)) := by
  by_cases same : vertex = chord.last
  · rw [same, chord.pointAt_terminal, chord.pointAt_zero, chord.pointAt_joint, chord.ends.2]
    exact affine _ _ _
  · rw [chord.pointAt_other clock vertex same, chord.pointAt_other 0 vertex same, chord.pointAt_other 1 vertex same]
    ring1

/-- The oriented doubled area of three original vertex labels at a motion clock. -/
public def areaAt (clock : Rational) (center first last : Fin chord.state.vertexCount) : Rational :=
  level (chord.pointAt clock center) (chord.pointAt clock first) (chord.pointAt clock last)

/-- Read the signed doubled area of the actual original face at the supplied clock. -/
public def faceAt (clock : Rational) (index : Fin (chord.state.facePredecessor + 1)) : Rational :=
  let face := chord.state.owner.faces index
  chord.areaAt clock face.first face.second face.third

private theorem commonShift_affine (a b c change : Canonical) (i j k t : Rational) :
    level (line a change (t * i)) (line b change (t * j)) (line c change (t * k)) =
      level a b c + t * (level (line a change i) (line b change j) (line c change k) - level a b c) := by
  simp only [level_eq, line, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
    Cast.ofCoordinate_re, Cast.ofCoordinate_im]
  ring1

/-- The same three original labels have an affine signed area under the one-vertex displacement. -/
public theorem areaAt_affine (clock : Rational) (center first last : Fin chord.state.vertexCount) :
    chord.areaAt clock center first last = chord.areaAt 0 center first last +
      clock * (chord.areaAt 1 center first last - chord.areaAt 0 center first last) := by
  unfold areaAt
  simp only [chord.pointAt_zero, chord.pointAt_shift, one_mul]
  exact commonShift_affine ..

/-- Each triangle's signed area is affine during the original one-vertex displacement. -/
public theorem faceAt_affine (clock : Rational) (index : Fin (chord.state.facePredecessor + 1)) :
    chord.faceAt clock index = chord.faceAt 0 index + clock * (chord.faceAt 1 index - chord.faceAt 0 index) :=
  chord.areaAt_affine clock _ _ _

private def rayDot (center first last : Canonical) : Rational :=
  pointVectorDot ⟨center.re, center.im⟩ ⟨first.re, first.im⟩ ⟨last.re, last.im⟩

/-- The dot product between the two original rays away from their shared vertex at a motion clock. -/
public def dotAt (clock : Rational) (center first last : Fin chord.state.vertexCount) : Rational :=
  rayDot (chord.pointAt clock center) (chord.pointAt clock first) (chord.pointAt clock last)

private theorem dotShift (a b c displacement : Canonical) (i j k t : Rational) :
    rayDot (line a displacement (t * i)) (line b displacement (t * j)) (line c displacement (t * k)) +
      (t * (1 - t)) * ((j - i) * (k - i)) * (displacement.re * displacement.re +
        displacement.im * displacement.im) =
      rayDot a b c + t * (rayDot (line a displacement i) (line b displacement j) (line c displacement k) -
        rayDot a b c) := by
  simp only [rayDot, pointVectorDot, line, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
    Cast.ofCoordinate_re, Cast.ofCoordinate_im]
  ring1

private theorem dotFactor_nonnegative (center first last : Fin chord.state.vertexCount) :
    0 ≤ (chord.flag first - chord.flag center) * (chord.flag last - chord.flag center) := by
  have limits (vertex : Fin chord.state.vertexCount) : (0 : Rational) ≤ chord.flag vertex ∧ chord.flag vertex ≤ 1 := by
    unfold flag
    split
    · exact ⟨by decide +kernel, le_rfl⟩
    · exact ⟨le_rfl, by decide +kernel⟩
  by_cases selected : center.val = chord.last.val
  · have one : chord.flag center = 1 := ite_eq_left selected
    rw [one]
    have lowerFirst := Arithmetic.sub_nonneg_direct (limits first).2
    have lowerLast := Arithmetic.sub_nonneg_direct (limits last).2
    have factored :
        (chord.flag first - 1) * (chord.flag last - 1) =
          (1 - chord.flag first) * (1 - chord.flag last) := by ring1
    rw [factored]
    exact Arithmetic.mul_nonneg_direct lowerFirst lowerLast
  · have zero : chord.flag center = 0 := ite_eq_right selected
    rw [zero]
    exact (Arithmetic.mul_nonneg_direct (limits first).1 (limits last).1).trans_eq (by ring1)

/-- The dot product during the move is bounded above by the larger endpoint reading.

Changing the shared vertex gives a nonnegative squared-displacement
coefficient. Changing either other vertex gives an affine product.
-/
public theorem dotAt_ceiling (clock : Rational) (inside : 0 ≤ clock ∧ clock ≤ 1)
    (center first last : Fin chord.state.vertexCount) :
    chord.dotAt clock center first last ≤ max (chord.dotAt 0 center first last) (chord.dotAt 1 center first last) := by
  let offset := cut.joint - chord.state.points.get chord.last
  let correction := (clock * (1 - clock)) *
    ((chord.flag first - chord.flag center) * (chord.flag last - chord.flag center)) *
      (offset.re * offset.re + offset.im * offset.im)
  have nonnegative : 0 ≤ correction := by
    have squared (value : Rational) : 0 ≤ value * value :=
      (Arithmetic.sq_nonneg_direct value).trans_eq (by ring1)
    exact Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct inside.1 (Arithmetic.sub_nonneg_direct inside.2))
        (chord.dotFactor_nonnegative center first last))
      (Arithmetic.add_le_add_direct (squared offset.re) (squared offset.im) |>.trans_eq (by ring1))
  have blend : chord.dotAt clock center first last + correction =
      chord.dotAt 0 center first last +
        clock * (chord.dotAt 1 center first last - chord.dotAt 0 center first last) := by
    unfold dotAt
    simp only [chord.pointAt_zero, chord.pointAt_shift, one_mul]
    exact dotShift ..
  have calculation : chord.dotAt clock center first last ≤ chord.dotAt clock center first last + correction :=
    (show chord.dotAt clock center first last = chord.dotAt clock center first last + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct le_rfl nonnegative)
  exact (calculation.trans_eq blend).trans (coordinate_between
    ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩
    ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩ inside).2

private theorem scaled_coordinates {center first last : Canonical} {u v : Rational}
    (coincide : line center (first - center) u = line center (last - center) v) :
    u * (first.re - center.re) = v * (last.re - center.re) ∧
      u * (first.im - center.im) = v * (last.im - center.im) := by
  have lineRe (point : Canonical) (time : Rational) :
      (line center (point - center) time).re = center.re + time * (point.re - center.re) := by
    change center.re + (time * (point.re - center.re) - 0 * (point.im - center.im)) = _
    ring1
  have lineIm (point : Canonical) (time : Rational) :
      (line center (point - center) time).im = center.im + time * (point.im - center.im) := by
    change center.im + (time * (point.im - center.im) + 0 * (point.re - center.re)) = _
    ring1
  have horizontal := (lineRe first u).symm.trans ((congrArg Canonical.re coincide).trans (lineRe last v))
  have vertical := (lineIm first u).symm.trans ((congrArg Canonical.im coincide).trans (lineIm last v))
  constructor
  · calc
      _ = (center.re + u * (first.re - center.re)) - center.re := by ring1
      _ = (center.re + v * (last.re - center.re)) - center.re := congrArg (fun value => value - center.re) horizontal
      _ = _ := by ring1
  · calc
      _ = (center.im + u * (first.im - center.im)) - center.im := by ring1
      _ = (center.im + v * (last.im - center.im)) - center.im := congrArg (fun value => value - center.im) vertical
      _ = _ := by ring1

private theorem scale_cross_zero {center first last : Canonical} {u v : Rational}
    (coincide : line center (first - center) u = line center (last - center) v) :
    u * level center first last = 0 := by
  have equal := scaled_coordinates coincide
  calc
    _ = (u * (first.re - center.re)) * (last.im - center.im) -
        (u * (first.im - center.im)) * (last.re - center.re) := by rw [level_eq]; ring1
    _ = _ := by rw [equal.1, equal.2]; ring1

private theorem rayCross_swap (center first last : Canonical) :
    level center first last = -level center last first := by
  simp only [level_eq]
  ring1

private theorem rayDot_swap (center first last : Canonical) :
    rayDot center first last = rayDot center last first := by
  simp only [rayDot, pointVectorDot]
  ring1

private theorem scale_dot_nonnegative {center first last : Canonical} {u v : Rational}
    (coincide : line center (first - center) u = line center (last - center) v) (nonnegative : 0 ≤ v) :
    0 ≤ u * rayDot center first last := by
  have equal := scaled_coordinates coincide
  have square (value : Rational) : 0 ≤ value * value :=
    (Arithmetic.sq_nonneg_direct value).trans_eq (by ring1)
  have read : u * rayDot center first last =
      v * ((last.re - center.re) * (last.re - center.re) + (last.im - center.im) * (last.im - center.im)) := by
    calc
      _ = (u * (first.re - center.re)) * (last.re - center.re) +
          (u * (first.im - center.im)) * (last.im - center.im) := by simp only [rayDot, pointVectorDot]; ring1
      _ = _ := by rw [equal.1, equal.2]; ring1
  rw [read]
  apply Arithmetic.mul_nonneg_direct nonnegative
  exact (Arithmetic.add_le_add_direct (square (last.re - center.re))
    (square (last.im - center.im))).trans_eq (by ring1)

private theorem dot_forces_zero {center first last : Canonical} {u v : Rational}
    (opposite : rayDot center first last < 0) (uNonnegative : 0 ≤ u) (vNonnegative : 0 ≤ v)
    (coincide : line center (first - center) u = line center (last - center) v) : u = 0 := by
  by_cases zero : u = 0
  · exact zero
  · have positive : 0 < u := ⟨uNonnegative, fun bound => zero (Basic.le_antisymm _ _ bound uNonnegative)⟩
    have negative := Arithmetic.mul_lt_mul_of_pos_left_direct positive opposite
    rw [mul_zero] at negative
    exact (lt_irrefl _ (negative.trans_le (scale_dot_nonnegative coincide vNonnegative))).elim

/-- Two actual rays can meet only at their common vertex when their area is nonzero or their dot product is negative. -/
public theorem rays_meet_at_center (clock : Rational) (center first last : Fin chord.state.vertexCount)
    (apart : chord.areaAt clock center first last ≠ 0 ∨ chord.dotAt clock center first last < 0)
    {u v : Rational} (uNonnegative : 0 ≤ u) (vNonnegative : 0 ≤ v) :
    let p := chord.pointAt clock center
    let a := chord.pointAt clock first
    let b := chord.pointAt clock last
    line p (a - p) u = line p (b - p) v → u = 0 ∧ v = 0 := by
  let p := chord.pointAt clock center
  let a := chord.pointAt clock first
  let b := chord.pointAt clock last
  change line p (a - p) u = line p (b - p) v → u = 0 ∧ v = 0
  intro coincide
  rcases apart with oriented | opposite
  · have firstNonzero : level p a b ≠ 0 := oriented
    have secondNonzero : level p b a ≠ 0 := fun zero =>
      firstNonzero ((rayCross_swap p a b).trans (by rw [zero, neg_zero]))
    exact ⟨mul_right_cancel_of_ne firstNonzero ((scale_cross_zero coincide).trans (zero_mul _).symm),
      mul_right_cancel_of_ne secondNonzero ((scale_cross_zero coincide.symm).trans (zero_mul _).symm)⟩
  · have firstNegative : rayDot p a b < 0 := opposite
    have secondNegative : rayDot p b a < 0 := (rayDot_swap p a b) ▸ firstNegative
    exact ⟨dot_forces_zero firstNegative uNonnegative vNonnegative coincide,
      dot_forces_zero secondNegative vNonnegative uNonnegative coincide.symm⟩

private theorem affine_floor (first last value clock : Rational)
    (equation : value = first + clock * (last - first)) (inside : 0 ≤ clock ∧ clock ≤ 1) :
    min first last ≤ value :=
  equation ▸ (coordinate_between ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩
    ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩ inside).1

private theorem level_cycle (first next last : Canonical) :
    level first next last = level next last first := by
  simp only [level_eq]
  ring1

private theorem level_flip (first next last : Canonical) :
    level first next last = -level next first last := by
  simp only [level_eq]
  ring1

private theorem corner_level (clock : Rational) (corner : Corner chord.state.owner) :
    level (chord.pointAt clock corner.vertex) (chord.pointAt clock corner.next.vertex)
      (chord.pointAt clock corner.previous.vertex) = chord.faceAt clock corner.face := by
  rcases corner with ⟨face, ⟨position, small⟩⟩
  cases position with
  | zero => rfl
  | succ rest =>
    cases rest with
    | zero => exact (level_cycle _ _ _).symm
    | succ rest =>
      cases rest with
      | zero => exact level_cycle _ _ _
      | succ rest =>
        exact (Nat.not_lt_zero rest
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ small)))).elim

/-- The signed side reading of the third vertex of an actual incident wall triangle.

Both signs use the same actual directed wall side. Choosing the opposite
occurrence changes only which incident triangle provides the third vertex.
-/
public def sideAreaAt (sides : chord.SidePath) (clock : Rational)
    (index : Fin (chord.interior ++ [chord.last]).length) (opposite : Bool) : Rational :=
  let side := (sides.step index).val
  let corner := chord.state.checked.corner (.interior side.1 (if opposite then !side.2 else side.2))
  level (chord.pointAt clock (sides.sourceIndex index)) (chord.pointAt clock (sides.targetIndex index))
    (chord.pointAt clock corner.previous.vertex)

/-- The wall side has both endpoints on its original line, in its original directed order. -/
public def SideAt (sides : chord.SidePath) (clock : Rational)
    (index : Fin (chord.interior ++ [chord.last]).length) : Prop :=
  let first := chord.pointAt clock (sides.sourceIndex index)
  let last := chord.pointAt clock (sides.targetIndex index)
  wall.wallLevel first = 0 ∧ wall.wallLevel last = 0 ∧ wall.wallClock first < wall.wallClock last

private def decideSideAt (sides : chord.SidePath) (clock : Rational)
    (index : Fin (chord.interior ++ [chord.last]).length) : Decidable (chord.SideAt sides clock index) := by
  unfold SideAt
  dsimp only
  exact inferInstance

private theorem sideAt_of_ends (sides : chord.SidePath) (index : Fin (chord.interior ++ [chord.last]).length)
    (earlier : chord.SideAt sides 0 index) (later : chord.SideAt sides 1 index)
    (clock : Rational) (inside : 0 ≤ clock ∧ clock ≤ 1) : chord.SideAt sides clock index := by
  unfold SideAt at earlier later ⊢
  dsimp only at earlier later ⊢
  let first := sides.sourceIndex index
  let last := sides.targetIndex index
  have fixed (vertex : Fin chord.state.vertexCount)
      (old : wall.wallLevel (chord.pointAt 0 vertex) = 0) (fresh : wall.wallLevel (chord.pointAt 1 vertex) = 0) :
      wall.wallLevel (chord.pointAt clock vertex) = 0 := by
    rw [chord.observeAt wall.wallLevel wall.wallLevel_line clock vertex, old, fresh]
    ring1
  let gap (t : Rational) := wall.wallClock (chord.pointAt t last) - wall.wallClock (chord.pointAt t first)
  have blend : gap clock = gap 0 + clock * (gap 1 - gap 0) := by
    unfold gap
    rw [chord.observeAt wall.wallClock wall.wallClock_line clock last,
      chord.observeAt wall.wallClock wall.wallClock_line clock first]
    ring1
  have floor := affine_floor _ _ _ _ blend inside
  have positive := (Basic.lt_min (Arithmetic.sub_pos_direct earlier.2.2)
    (Arithmetic.sub_pos_direct later.2.2)).trans_le floor
  exact ⟨fixed first earlier.1 later.1, fixed last earlier.2.1 later.2.1, Arithmetic.lt_of_sub_pos_direct positive⟩

set_option genInjectivity false in
/-- Exact orientation certificate for the retained endpoint move.

The endpoints of every wall-side comparison and every original
triangle are checked before the new point bank is materialized.
The whole straight rational move follows from these same endpoint
observations.
-/
public structure Motion (sides : chord.SidePath) where
  /-- The actual final point bank with just the root representative moved. -/
  points : VertexVector Canonical chord.state.vertexCount
  /-- All final points come from the same certified affine motion. -/
  reads : ∀ vertex, points.get vertex = chord.pointAt 1 vertex
  /-- The actual oriented wall occurrences are supported and ordered at both ends. -/
  sidesEnds : ∀ index, chord.SideAt sides 0 index ∧ chord.SideAt sides 1 index
  /-- Every original face has positive doubled signed area at both ends. -/
  facesEnds : ∀ index, 0 < chord.faceAt 0 index ∧ 0 < chord.faceAt 1 index

/-- Every intermediate triangle retains the smaller of its two checked positive endpoint areas as a floor. -/
public theorem face_floor (clock : Rational) (inside : 0 ≤ clock ∧ clock ≤ 1)
    (index : Fin (chord.state.facePredecessor + 1)) :
    min (chord.faceAt 0 index) (chord.faceAt 1 index) ≤ chord.faceAt clock index :=
  affine_floor _ _ _ _ (chord.faceAt_affine clock index) inside

namespace Motion

variable {chord} {sides : chord.SidePath} (moved : chord.Motion sides)

include moved in
/-- Every intermediate triangle remains strictly positively oriented. -/
public theorem face_positive (clock : Rational) (inside : 0 ≤ clock ∧ clock ≤ 1)
    (index : Fin (chord.state.facePredecessor + 1)) : 0 < chord.faceAt clock index :=
  (Basic.lt_min (moved.facesEnds index).1 (moved.facesEnds index).2).trans_le
    (chord.face_floor clock inside index)

include moved in
/-- Every retained wall side stays on its supporting line in its checked directed order. -/
public theorem side_directed (clock : Rational) (inside : 0 ≤ clock ∧ clock ≤ 1)
    (index : Fin (chord.interior ++ [chord.last]).length) : chord.SideAt sides clock index :=
  chord.sideAt_of_ends sides index (moved.sidesEnds index).1 (moved.sidesEnds index).2 clock inside

include moved in
/-- The two actual incident triangles stay strictly on opposite sides of each directed wall occurrence. -/
public theorem side_neighbors (clock : Rational) (inside : 0 ≤ clock ∧ clock ≤ 1)
    (index : Fin (chord.interior ++ [chord.last]).length) :
    0 < chord.sideAreaAt sides clock index false ∧ chord.sideAreaAt sides clock index true < 0 := by
  let side := sides.step index
  let near := chord.state.checked.corner (.interior side.val.1 side.val.2)
  let far := chord.state.checked.corner (.interior side.val.1 (!side.val.2))
  have same := endpoints side.property
  have nearRead : near.edge = ⟨sides.sourceIndex index, sides.targetIndex index⟩ :=
    (chord.state.checked.corner_edge _).trans same
  have farRead : far.edge = ⟨sides.targetIndex index, sides.sourceIndex index⟩ :=
    (chord.state.checked.corner_edge _).trans
      ((Slot.opposite_edge side.val.1 side.val.2).trans (congrArg OrientedEdge.reverse same))
  have nearFirst : near.vertex = sides.sourceIndex index := congrArg OrientedEdge.start nearRead
  have nearLast : near.next.vertex = sides.targetIndex index := congrArg OrientedEdge.finish nearRead
  have farFirst : far.vertex = sides.targetIndex index := congrArg OrientedEdge.start farRead
  have farLast : far.next.vertex = sides.sourceIndex index := congrArg OrientedEdge.finish farRead
  constructor
  · change 0 < level (chord.pointAt clock (sides.sourceIndex index))
      (chord.pointAt clock (sides.targetIndex index)) (chord.pointAt clock near.previous.vertex)
    rw [← nearFirst, ← nearLast]
    rw [chord.corner_level clock near]
    exact moved.face_positive clock inside near.face
  · have negative := Arithmetic.neg_lt_neg_direct (moved.face_positive clock inside far.face)
    rw [neg_zero] at negative
    change level (chord.pointAt clock (sides.sourceIndex index))
      (chord.pointAt clock (sides.targetIndex index)) (chord.pointAt clock far.previous.vertex) < 0
    rw [← farLast, ← farFirst, level_flip]
    rw [chord.corner_level clock far]
    exact negative

/-- The new vertex bank uses the exact same original subdivision, incidence, and boundary words. -/
@[expose] public def target : Fan.State original := {chord.state with points := moved.points}

/-- The moved terminal vertex is precisely the actual retained cut representative. -/
public theorem joint_read : moved.target.points.get chord.last = cut.joint :=
  (moved.reads chord.last).trans chord.pointAt_joint

/-- All other target vertices read the exact original data. -/
public theorem other_read (vertex : Fin chord.state.vertexCount) (different : vertex ≠ chord.last) :
    moved.target.points.get vertex = chord.state.points.get vertex :=
  (moved.reads vertex).trans (chord.pointAt_other 1 vertex different)

end Motion

set_option genInjectivity false in
/-- A bounded terminal move either succeeds or retains the actual failed side or face observation. -/
public inductive MotionCheck (sides : chord.SidePath)
  | ready (receipt : chord.Motion sides)
  | sideUnresolved (index : Fin (chord.interior ++ [chord.last]).length)
      (failed : ¬ (chord.SideAt sides 0 index ∧ chord.SideAt sides 1 index))
  | faceUnresolved (sidesEnds : ∀ index, chord.SideAt sides 0 index ∧ chord.SideAt sides 1 index)
      (face : Fin (chord.state.facePredecessor + 1))
      (failed : ¬ (0 < chord.faceAt 0 face ∧ 0 < chord.faceAt 1 face))

/-- Check the actual terminal move against the exact retained wall word and all original faces. -/
public def checkMotion (sides : chord.SidePath) : chord.MotionCheck sides :=
  letI (index : Fin (chord.interior ++ [chord.last]).length) :
      Decidable (chord.SideAt sides 0 index ∧ chord.SideAt sides 1 index) :=
    haveI := chord.decideSideAt sides 0 index
    haveI := chord.decideSideAt sides 1 index
    inferInstance
  match Check.check (fun index => chord.SideAt sides 0 index ∧ chord.SideAt sides 1 index) with
  | .invalid index failed => .sideUnresolved index failed
  | .valid directed =>
    match Check.check (fun index => 0 < chord.faceAt 0 index ∧ 0 < chord.faceAt 1 index) with
    | .invalid index failed => .faceUnresolved directed index failed
    | .valid positive => .ready ⟨vectorOfFn (chord.pointAt 1), vectorOfFn_apply _, directed, positive⟩

end OriginalChord

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.WallTrace
