module

public import Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction.Reading
public import Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic
public import Purelib.Data.CCL.Progressive.Cursor.Request
import Purelib.Approximation.Gaussian.Name.Coherent.Based
public import Purelib.Approximation.Rational.Request.Square
public import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Bounds.Abs
public import Purelib.Data.Rat.Interval.Radius
public import Purelib.Geometry.Surfaces.Implicit.ValueRange
public import Purelib.Data.CCL.Name.Boxed.Low
public import Purelib.Geometry.CCL.Prefix.RealInterval
public import Purelib.Data.CCL.Name.Boxed.Basic
import Purelib.Data.CCL.Progressive.Cursor.Image
import Purelib.Data.CCL.Transducer.Mode.Semantics
public import Purelib.Data.Rat.Interval.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Persistent CCL coordinate readings of a three-dimensional contracting polynomial correction. -/

public section
namespace Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction.MapCertificate

open Purelib.Approximation.Gaussian
open Name.Coherent (CoherentNamed)
open Name.Coherent.Law.Basic (BitLaw)
open Purelib.Approximation.Rational.Request.Square (gapTarget gapTarget_pos gapTarget_sq_lt_target)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data.CCL.Progressive.Cursor.Request (State)

variable {system : Vector3 (Sparse Rational 3)} {box : Box} {correction : Matrix3 Rational}
variable {map : MapCertificate system box correction}

/-- The original coordinate of the retained point embedded on the real Gaussian axis. -/
@[expose] def Reading.coordinate (s : map.Reading) (axis : Fin 3) : Canonical :=
  realPoint (spatialCoordinate s.point.val axis)

/-- Retained coordinates from independent seeds differ by at most the diameter at any shared depth. -/
theorem Reading.coordinate_gap (s t : map.Reading) (axis : Fin 3) {depth : Nat}
    (hs : depth ≤ s.depth) (ht : depth ≤ t.depth) :
    Fraction.abs (spatialCoordinate s.point.val axis - spatialCoordinate t.point.val axis) ≤
      map.tailDiameter depth := by
  obtain ⟨a, ha⟩ := s.reached
  obtain ⟨b, hb⟩ := t.reached
  have close := map.tail_close b a depth (t.depth - depth) (s.depth - depth) axis
  rwa [Nat.sub_add_cancel hs, Nat.sub_add_cancel ht, ha, hb] at close

/-- The certified diameter bounds the squared Gaussian displacement of the two rational readings. -/
theorem Reading.coordinate_close (s t : map.Reading) (axis : Fin 3) {depth : Nat}
    (hs : depth ≤ s.depth) (ht : depth ≤ t.depth) :
    Purelib.Data.Gaussian.Norm.Basic.normSq (s.coordinate axis - t.coordinate axis) ≤ map.tailDiameter depth ^ 2 := by
  unfold coordinate
  rw [realPoint_sub, normSq_realPoint]
  exact (Bounds.Abs.abs_sq_direct _).symm.trans_le
    (pow_le_pow_direct (abs_nonneg_direct _) (s.coordinate_gap t axis hs ht) 2)

/-- The retained coordinate and its tail diameter enclose all coordinates reached at this depth or later. -/
@[expose] def Reading.range (s : map.Reading) (axis : Fin 3) : Interval.Bounds :=
  Interval.Radius.centered (spatialCoordinate s.point.val axis) (map.tailDiameter s.depth) (map.tailDiameter_nonneg _)

variable (map)

/-- The coordinate enclosure has the stored point as its centre and the original tail diameter as its radius.

All later readings from any seed are possible. Each accuracy request continues the stored three-coordinate
correction from its current depth, using the same depth for the position and polynomial residual bounds. -/
@[expose] def coordinateProcess (axis : Fin 3) : Process where
  State := map.Reading
  ball s := ⟨s.coordinate axis, map.tailDiameter s.depth ^ 2, sq_nonneg_direct _⟩
  Possible s value := ∃ t : map.Reading, s.depth ≤ t.depth ∧ value = t.coordinate axis
  witness s := ⟨s.coordinate axis, s, Nat.le_refl _, rfl⟩
  refine s target _ := s.seek (map.requestDepth (gapTarget target))
  centerBound := (box.axis axis).squareBound
  laws := {
    possible_inside := by
      rintro s value ⟨t, later, rfl⟩
      exact t.coordinate_close s axis later (Nat.le_refl _)
    refine_persists := by
      rintro s target pos value ⟨t, later, rfl⟩
      exact ⟨t, (s.depth_le_seek _).trans later, rfl⟩
    accurate := by
      intro s target pos
      change map.tailDiameter (s.seek _).depth ^ 2 < target
      have paid := map.tailDiameter_le_request (gapTarget_pos pos) (s.floor_le_seek _)
      exact (pow_le_pow_direct (map.tailDiameter_nonneg _) paid 2).trans_lt (gapTarget_sq_lt_target pos)
    centerBound_nonneg := (box.axis axis).squareBound_nonneg
    center_bounded := by
      intro s
      change Purelib.Data.Gaussian.Norm.Basic.normSq (realPoint _) ≤ _
      rw [normSq_realPoint]
      exact Interval.Bounds.sq_le_squareBound (s.point.property axis) }

private theorem allowance_le {x y : Rational} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ≤ 4 * (x + y) := by
  have add : x ≤ x + y := (show x = x + 0 by ring1).trans_le (add_le_add_direct (le_refl x) hy)
  exact add.trans ((show x + y = 1 * (x + y) by ring1).trans_le
    (mul_le_mul_of_nonneg_right_direct (by decide : (1 : Rational) ≤ 4) (add_nonneg hx hy)))

/-- The contraction diameter compares possible coordinate readings at independently refined states. -/
def coordinateCoherent (axis : Fin 3) : Process.Coherence.Basic.Coherent (map.coordinateProcess axis) where
  allowance s := map.tailDiameter s.depth ^ 2
  allowance_nonneg _ := sq_nonneg_direct _
  ball_radius_le _ := le_rfl
  possible_close := by
    rintro l r _ _ ⟨s, ls, rfl⟩ ⟨t, rt, rfl⟩
    by_cases h : l.depth ≤ r.depth
    · exact (s.coordinate_close t axis ls (h.trans rt)).trans (allowance_le (sq_nonneg_direct _) (sq_nonneg_direct _))
    · have paid := (s.coordinate_close t axis ((Nat.le_of_not_ge h).trans ls) rt).trans
        (allowance_le (sq_nonneg_direct _) (sq_nonneg_direct (map.tailDiameter l.depth)))
      exact paid.trans_eq (congrArg ((4 : Rational) * ·) (add_comm _ _))
  accuracyRequest target := target
  accuracyRequest_pos positive := positive
  refine_accurate s _ _ request positive small :=
    ((map.coordinateProcess axis).accurate s request positive).trans small

variable {map}

/-- Start a coherent coordinate channel at the actual retained point and depth. -/
@[expose] def Reading.channel (s : map.Reading) (axis : Fin 3) : CoherentNamed :=
  ⟨⟨map.coordinateProcess axis, s⟩, map.coordinateCoherent axis⟩

/-- Changing the original seed or the retained depth preserves every finite-bit coordinate comparison. -/
def Reading.coordinateLaw (s t : map.Reading) (axis : Fin 3) : BitLaw (s.channel axis) (t.channel axis) :=
  BitLaw.ofEquivalent ((s.channel axis).rebaseEquivalent t)

/-- Begin persistent bit emission and chordal requests from the same retained contraction state. -/
def Reading.cursor (s : map.Reading) (axis : Fin 3) : State (map.coordinateProcess axis) s :=
  State.initial (map.coordinateProcess axis) s

open Purelib.Data.CCL.Progressive.Cursor.Image
open Purelib.Data.CCL.Transducer.Mode.Semantics
open Purelib.Geometry.Projective
open Purelib.Data.CCL.Name.Boxed.Low (IntervalCheck checkInterval)

open Purelib.Geometry.CCL.Prefix (RealInterval)
open Purelib.Data.CCL.Encoding.Parser.Semantics.Prefix (Represented)

/-- Request canonical raw bits common to the full coordinate range at the saved contraction depth. -/
def Reading.canonicalPrefix (s : map.Reading) (axis : Fin 3) (count : Nat) :
    RealInterval.Result (RealInterval.initial (s.range axis)) count :=
  (RealInterval.initial (s.range axis)).request count

/-- Every later admissible coordinate has the exact raw word of the retained interval cursor. -/
theorem Reading.prefix_represents (s : map.Reading) (axis : Fin 3) (cursor : RealInterval (s.range axis))
    {value : Canonical} (possible : (map.coordinateProcess axis).Possible s value) :
    Represented cursor.sample.word value := by
  obtain ⟨t, later, rfl⟩ := possible
  exact cursor.represented (Interval.Radius.centered_contains (map.tailDiameter_nonneg _)
    (t.coordinate_gap s axis later (Nat.le_refl _)))

/-- A paid cylinder for a common coordinate prefix encloses every later correction on that axis. -/
theorem Reading.coordinate_mem_box (s : map.Reading) (axis : Fin 3) (cursor : RealInterval (s.range axis))
    {target : Purelib.Geometry.Rational.Box} (cover : Purelib.Data.CCL.Name.Boxed.Cover cursor.sample.word target)
    {value : Canonical} (possible : (map.coordinateProcess axis).Possible s value) : target.Contains value :=
  cover.contains (s.prefix_represents axis cursor possible)

/-- Check a canonical low-unary prefix for all possible coordinates of a saved iterate.
A failed radial test displays the offending endpoint of its rational enclosure. -/
@[expose] def Reading.checkLow (s : map.Reading) (axis : Fin 3) (depth : Nat) :
    IntervalCheck (s.range axis) depth ((map.coordinateProcess axis).Possible s) :=
  checkInterval _ depth _ (by
    rintro _ ⟨t, later, rfl⟩
    exact ⟨_, Interval.Radius.centered_contains (map.tailDiameter_nonneg _)
      (t.coordinate_gap s axis later (Nat.le_refl _)), rfl⟩)

/-- Every admissible prefix tail represents the coordinate of an actual later iterate inside the saved range.
The realizing iterate may come from any original seed. Its full point and depth remain available. -/
theorem Reading.represents (s : map.Reading) (axis : Fin 3) (reading : State (map.coordinateProcess axis) s)
    {tail : Canonical} (possible : SemanticMode.possible reading.machine.mode tail) :
    ∃ t : map.Reading, s.depth ≤ t.depth ∧ (s.range axis).Contains (spatialCoordinate t.point.val axis) ∧
      (Machine.image reading.machine tail).Equivalent (Line.Proj.affine (t.coordinate axis)) := by
  obtain ⟨value, ⟨t, later, rfl⟩, same⟩ := reading.exact.exact possible
  exact ⟨t, later, Interval.Radius.centered_contains (map.tailDiameter_nonneg _)
    (t.coordinate_gap s axis later (Nat.le_refl _)), same⟩

/-- A strict sign paid at a retained reading supplies its positive margin on every later admitted prefix tail. -/
theorem Reading.represents_apart (s : map.Reading) (axis : Fin 3) (sign : StrictSign (s.range axis))
    (reading : State (map.coordinateProcess axis) s) {tail : Canonical}
    (possible : SemanticMode.possible reading.machine.mode tail) :
    ∃ t : map.Reading, s.depth ≤ t.depth ∧ sign.margin ≤ Fraction.abs (spatialCoordinate t.point.val axis) ∧
      (Machine.image reading.machine tail).Equivalent (Line.Proj.affine (t.coordinate axis)) := by
  obtain ⟨t, later, inside, same⟩ := s.represents axis reading possible
  exact ⟨t, later, sign.margin_le_abs inside, same⟩

end Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction.MapCertificate
