module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Tangent
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.List.Fold
import Purelib.Data.List.Permutation
import Purelib.Data.List.Zip
import Purelib.Data.Sign.Pair.Cut
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.HalfPlane
import Purelib.Tactic.Ring

/-! # Exact signed corners between original rational polygon velocities -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Sign.Pair
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (orientedValue)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

/-- Use the fixed unit parameter of the original planar velocity pairs. -/
public theorem unitPositive : (0 : Rational) < 1 := by decide +kernel

/-- Read the signed port coordinate of one actual rational planar velocity. -/
@[expose] public def portCoordinate (axis : Axis) (forward : Bool) (ray : Pair Rational 1) : Rational :=
  orientedValue forward (axis.read ⟨ray.re, ray.im⟩)

/-- A ray with a strict port coordinate is nonzero. -/
public theorem port_nonzero (axis : Axis) (forward : Bool) {ray : Pair Rational 1}
    (positive : 0 < portCoordinate axis forward ray) : ray ≠ 0 := by
  intro zero
  rw [zero] at positive
  cases axis <;> cases forward <;> exact (by decide +kernel : ¬ (0 : Rational) < 0) positive

/-- Scaling the actual signed coordinate is rational multiplication. -/
private theorem portCoordinate_scale (axis : Axis) (forward : Bool) (factor : Rational) (ray : Pair Rational 1) :
    portCoordinate axis forward (Pair.scale factor ray) = factor * portCoordinate axis forward ray := by
  cases axis <;> cases forward
  · change -(factor * ray.re) = factor * (-ray.re)
    ring1
  · rfl
  · change -(factor * ray.im) = factor * (-ray.im)
    ring1
  · rfl

/-- Positive normalization preserves the strict sign of the original port coordinate. -/
private theorem direction_positive (axis : Axis) (forward : Bool) {ray : Pair Rational 1}
    (nonzero : ray ≠ 0) (positive : 0 < portCoordinate axis forward ray) :
    0 < portCoordinate axis forward (Direction.ofPair ray nonzero).value := by
  have signed := (congrArg (portCoordinate axis forward) (Direction.ofPair_rescale ray nonzero)).trans
    (portCoordinate_scale axis forward ray.l1Norm (Direction.ofPair ray nonzero).value)
  exact Arithmetic.pos_of_mul_pos_right_direct (positive.trans_eq signed) (ray.l1Norm_pos nonzero).le

/-- Two rays in one strict port half-plane cannot be opposite. -/
public theorem port_nonopposite (axis : Axis) (forward : Bool) {first last : Pair Rational 1}
    (firstPositive : 0 < portCoordinate axis forward first) (lastPositive : 0 < portCoordinate axis forward last) :
    (Direction.ofPair first (port_nonzero axis forward firstPositive)).opposite ≠
      Direction.ofPair last (port_nonzero axis forward lastPositive) := by
  intro same
  let a := Direction.ofPair first (port_nonzero axis forward firstPositive)
  let b := Direction.ofPair last (port_nonzero axis forward lastPositive)
  have before : 0 < portCoordinate axis forward a.value :=
    direction_positive axis forward _ firstPositive
  have after : 0 < portCoordinate axis forward b.value :=
    direction_positive axis forward _ lastPositive
  have opposite : portCoordinate axis forward b.value = -portCoordinate axis forward a.value := by
    have ray : b.value = -a.value := congrArg Direction.value same.symm
    rw [ray]
    cases axis <;> cases forward <;> rfl
  have impossible := Arithmetic.add_lt_add_direct before after
  rw [opposite, add_neg_cancel, zero_add] at impossible
  exact lt_irrefl _ impossible

/-- The endpoint phase of a retained coordinate pair. -/
private def rayPhase (ray : Pair Rational 1) : Lifted 1 :=
  if nonzero : ray = 0 then Lifted.zero unitPositive
  else Lifted.positiveTurn unitPositive (Direction.ofPair ray nonzero)

/-- The signed cut uses its scalar real-axis formula on both actual endpoint coordinates. -/
@[expose] public def chordCut (pair : Pair Rational 1 × Pair Rational 1) : Int :=
  portCut .x ⟨pair.1.re, pair.1.im⟩ ⟨pair.2.re, pair.2.im⟩

/-- Read the signed endpoint and integer terms of one directed original chord transition. -/
public def chordTurn (pair : Pair Rational 1 × Pair Rational 1) : Lifted 1 :=
  Lifted.compose (Lifted.compose (rayPhase pair.1).inverse (rayPhase pair.2))
    (Lifted.integerTurns unitPositive (chordCut pair))

/-- Repeating the same directed ray adds no corner. -/
public theorem chordTurn_same (ray : Pair Rational 1) : chordTurn (ray, ray) = Lifted.zero unitPositive := by
  have cut : chordCut (ray, ray) = 0 := Cut.crossing_self _ _ _
  unfold chordTurn
  rw [cut, Lifted.inverse_compose, Lifted.zero_compose]
  rfl

/-- Read an admitted whole affine corner on its actual two directed rays.

The total fold uses zero for inadmissible pairs. Consumers identify the
actual nonzero and nonopposite rays before comparing it to any source.
-/
public def affineCornerTurn (pair : Pair Rational 1 × Pair Rational 1) : Lifted 1 :=
  if first : pair.1 ≠ 0 then
    if last : pair.2 ≠ 0 then
      if distinct : (Direction.ofPair pair.1 first).opposite ≠ Direction.ofPair pair.2 last then
        (Comparison.ofNonoppositeRays unitPositive pair.1 pair.2 first last distinct).traversal.turn
      else Lifted.zero unitPositive
    else Lifted.zero unitPositive
  else Lifted.zero unitPositive

/-- An admitted reference is the exact full turn of the same whole affine corner. -/
public theorem affineCornerTurn_eq {first last : Pair Rational 1}
    (before : first ≠ 0) (after : last ≠ 0)
    (distinct : (Direction.ofPair first before).opposite ≠ Direction.ofPair last after)
    (reference : Comparison (Comparison.raySegment first last) 1) :
    affineCornerTurn (first, last) = reference.traversal.turn := by
  unfold affineCornerTurn
  rw [dite_eq_left before, dite_eq_left after, dite_eq_left distinct]
  exact Comparison.turn_eq _ _

/-- Equal directed velocities contribute zero at an internal split of their original side. -/
public theorem affineCornerTurn_same (ray : Pair Rational 1) :
    affineCornerTurn (ray, ray) = Lifted.zero unitPositive := by
  unfold affineCornerTurn
  by_cases nonzero : ray ≠ 0
  · rw [dite_eq_left nonzero, dite_eq_left nonzero]
    by_cases distinct : (Direction.ofPair ray nonzero).opposite ≠ Direction.ofPair ray nonzero
    · rw [dite_eq_left distinct]
      let scan := Comparison.ofNonoppositeRays unitPositive ray ray nonzero nonzero distinct
      exact scan.turn_of_positive_ray ray (fun _ => 1) (fun _ _ => unitPositive) (fun time _ => by
        rw [Comparison.raySegment_value]
        apply Pair.ext <;> change _ + time * (_ - _) = 1 * _ <;> ring1)
    · rw [dite_eq_right distinct]
  · rw [dite_eq_right nonzero]

/-- An exact shared-port comparison reads the same lifted turn as its scalar endpoint formula. -/
public theorem portComparison_turn (axis : Axis) (forward : Bool) (first last : Canonical)
    (firstPositive : 0 < orientedValue forward (axis.read first))
    (lastPositive : 0 < orientedValue forward (axis.read last)) :
    (portComparison axis forward first last firstPositive lastPositive).val.traversal.turn =
      chordTurn (⟨first.re, first.im⟩, ⟨last.re, last.im⟩) := by
  let firstRay : Pair Rational 1 := ⟨first.re, first.im⟩
  let lastRay : Pair Rational 1 := ⟨last.re, last.im⟩
  let scan := portComparison axis forward first last firstPositive lastPositive
  have firstNonzero := port_nonzero axis forward (ray := firstRay) firstPositive
  have lastNonzero := port_nonzero axis forward (ray := lastRay) lastPositive
  have endpoints := Comparison.raySegment_directions firstRay lastRay firstNonzero lastNonzero scan.val
  have cut : scan.val.traversal.crossings = chordCut (firstRay, lastRay) :=
    scan.property.trans ((portCut_real_eq axis forward first last firstPositive lastPositive).symm)
  change Lifted.compose
    (Lifted.compose (Lifted.positiveTurn unitPositive scan.val.traversal.initial.direction).inverse
      (Lifted.positiveTurn unitPositive scan.val.traversal.terminal.direction))
    (Lifted.integerTurns unitPositive scan.val.traversal.crossings) = chordTurn (firstRay, lastRay)
  unfold chordTurn rayPhase
  rw [endpoints.1, endpoints.2, cut, dite_eq_right firstNonzero, dite_eq_right lastNonzero]

/-- On a closed velocity word the endpoint phases cancel, leaving its signed integer cut sum. -/
public theorem cyclic_turn (word : List (Pair Rational 1)) :
    let returning := word.tail ++ word.take 1
    let corners := word.zip returning
    Lifted.sum unitPositive chordTurn corners =
      Lifted.integerTurns unitPositive (corners.map chordCut).sum := by
  let returning := word.tail ++ word.take 1
  let corners := word.zip returning
  have order : List.Perm word returning := by
    cases word with
    | nil => exact .nil
    | cons first rest =>
      change List.Perm (first :: rest) (rest ++ [first])
      have rotated := Permutation.move_head first rest []
      rw [List.append_nil] at rotated
      exact rotated
  have size : word.length = returning.length := Permutation.length_eq order
  have first := Lifted.sum_map unitPositive rayPhase Prod.fst corners
  have last := Lifted.sum_map unitPositive rayPhase Prod.snd corners
  have firstWord : corners.map Prod.fst = word := Zip.map_fst_zip size.le
  have lastWord : corners.map Prod.snd = returning := Zip.map_snd_zip size.ge
  rw [firstWord] at first
  rw [lastWord] at last
  change Lifted.sum unitPositive (fun pair => Lifted.compose
    (Lifted.compose (rayPhase pair.1).inverse (rayPhase pair.2))
    (Lifted.integerTurns unitPositive (chordCut pair))) corners = _
  rw [Lifted.sum_compose, Lifted.sum_compose, ← Lifted.inverse_sum,
    ← first, ← last, Lifted.sum_permutation unitPositive rayPhase order,
    Lifted.inverse_compose, Lifted.zero_compose, Lifted.sum_integerTurns, Fold.int_foldl_add, Int.zero_add]
  rfl

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop
