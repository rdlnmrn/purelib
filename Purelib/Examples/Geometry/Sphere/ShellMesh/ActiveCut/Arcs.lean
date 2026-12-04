module

public import Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Geometry
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CutFan
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Whole rational curve arcs on either side of the original cut endpoint

Both triangular fans use the same physical clock on their common ray.
Each has an ordered parameter on its own opposite edge. The three
endpoint brackets separate the two arc intervals and their shared end.
-/

namespace Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut

open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (SegmentPiece)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index)
open Purelib.Geometry.Space.Sphere (equation)
open Purelib.Geometry.Surfaces.Implicit (SectionInput)
open Purelib.Geometry.Surfaces.Implicit.SectionInput (Prepared)
open Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared (CutFan CutSeam)

/-- The original common radial coordinate at the beginning of either consecutive arc. -/
private def firstEdge (adjacent : Bool) : Rational := if adjacent then 1 else 0

/-- Use an increasing unit parameter on either consecutive interval of the original radial coordinate. -/
public def arcEdge (adjacent : Bool) (parameter : Rational) : Rational := firstEdge adjacent + parameter

/-- Both consecutive arcs lie within the common checked radial interval from zero to two. -/
public theorem arcEdge_within (adjacent : Bool) {parameter : Rational} (within : 0 ≤ parameter ∧ parameter ≤ 1) :
    0 ≤ arcEdge adjacent parameter ∧ arcEdge adjacent parameter ≤ 2 := by
  cases adjacent
  · change 0 ≤ (0 : Rational) + parameter ∧ (0 : Rational) + parameter ≤ 2
    rw [zero_add]
    exact ⟨within.1, within.2.trans (by decide +kernel)⟩
  · change 0 ≤ (1 : Rational) + parameter ∧ (1 : Rational) + parameter ≤ 2
    have lower := Arithmetic.add_le_add_direct (by decide +kernel : 0 ≤ (1 : Rational)) within.1
    have upper := Arithmetic.add_le_add_direct (le_refl (1 : Rational)) within.2
    rw [zero_add] at lower
    exact ⟨lower, upper.trans (by decide +kernel)⟩

/-- The retained apex and shortened opposite edge of either consecutive original cut fan. -/
public def arcCorners (adjacent : Bool) : Fin 3 → Fin 3 → Rational :=
  Fin.cases (ray (firstEdge adjacent) 0)
    (Fin.cases (ray (firstEdge adjacent) (1 / 2)) (fun _ => ray (firstEdge adjacent + 1) (1 / 2)))

/-- The three exact displayed original corners all lie in the ambient cut plane. -/
public theorem arcCorners_onCut (adjacent : Bool) (corner : Fin 3) : arcCorners adjacent corner 0 = coordinate := by
  have choices : ∀ corner : Fin 3, corner = 0 ∨ corner = 1 ∨ corner = 2 := by decide +kernel
  rcases choices corner with rfl | rfl | rfl <;> rfl

/-- Interpolating two opposite-edge parameters at the same radial clock preserves that physical clock. -/
private theorem edge_affine (first last edge time : Rational) (axis : Fin 3) :
    Box.segmentPoint (ray first time) (ray last time) edge axis = ray (first + (last - first) * edge) time axis := by
  unfold Box.segmentPoint ray
  have choices : ∀ axis : Fin 3, axis = 0 ∨ axis = 1 ∨ axis = 2 := by decide +kernel
  rcases choices axis with rfl | rfl | rfl
  · change coordinate + (coordinate - coordinate) * edge = coordinate
    ring1
  · change (1 / 2 + (19 / 8) * time) +
      ((1 / 2 + (19 / 8) * time) - (1 / 2 + (19 / 8) * time)) * edge = _
    change _ = 1 / 2 + (19 / 8) * time
    ring1
  · change (-1 / 2 + (19 / 20) * first * time) +
      ((-1 / 2 + (19 / 20) * last * time) - (-1 / 2 + (19 / 20) * first * time)) * edge =
        -1 / 2 + (19 / 20) * (first + (last - first) * edge) * time
    ring1

/-- The whole affine radial fan is the same original physical ray at the shortened clock. -/
public theorem fanPoint_eq (adjacent : Bool) (edge time : Rational) (axis : Fin 3) :
    SegmentPiece.fanPoint (arcCorners adjacent) edge time axis = ray (arcEdge adjacent edge) (time / 2) axis := by
  have edgeEnd : SegmentPiece.fanEnd (arcCorners adjacent) edge axis = ray (arcEdge adjacent edge) (1 / 2) axis := by
    change Box.segmentPoint (ray (firstEdge adjacent) (1 / 2))
      (ray (firstEdge adjacent + 1) (1 / 2)) edge axis = _
    rw [edge_affine, show firstEdge adjacent + 1 - firstEdge adjacent = 1 by ring1, one_mul]
    rfl
  unfold SegmentPiece.fanPoint Box.segmentPoint
  rw [edgeEnd]
  change ray (firstEdge adjacent) 0 axis +
    (ray (arcEdge adjacent edge) (1 / 2) axis - ray (firstEdge adjacent) 0 axis) * time = _
  rw [Field.div_eq_mul_inv_direct]
  have half : (2 : Rational)⁻¹ = 1 / 2 := by decide +kernel
  rw [half]
  have choices : ∀ axis : Fin 3, axis = 0 ∨ axis = 1 ∨ axis = 2 := by decide +kernel
  rcases choices axis with rfl | rfl | rfl
  · change coordinate + (coordinate - coordinate) * time = coordinate
    ring1
  · change (1 / 2 + (19 / 8) * 0) + ((1 / 2 + (19 / 8) * (1 / 2)) - (1 / 2 + (19 / 8) * 0)) * time =
      1 / 2 + (19 / 8) * (time * (1 / 2))
    ring1
  · change (-1 / 2 + (19 / 20) * firstEdge adjacent * 0) +
      ((-1 / 2 + (19 / 20) * arcEdge adjacent edge * (1 / 2)) -
        (-1 / 2 + (19 / 20) * firstEdge adjacent * 0)) * time =
      -1 / 2 + (19 / 20) * arcEdge adjacent edge * (time * (1 / 2))
    ring1

/-- The end ray of the original arc and the start ray of its neighbor share the exact same physical segment. -/
public theorem join_ray (time : Rational) (axis : Fin 3) :
    SegmentPiece.fanPoint (arcCorners false) 1 time axis = SegmentPiece.fanPoint (arcCorners true) 0 time axis := by
  have same : arcEdge false 1 = arcEdge true 0 := by
    unfold arcEdge firstEdge
    decide +kernel
  rw [fanPoint_eq, fanPoint_eq, same]

/-- The original ordered edge parameters of the two outer endpoints and their common middle endpoint. -/
@[expose] public def endpointEdge : Fin 3 → Rational := Fin.cases 0 (Fin.cases 1 (fun _ => 2))

/-- The exact disjoint shorter-clock isolates in the order of the two arcs' endpoints. -/
private def endpointClock : Fin 3 → Bounds :=
  Fin.cases ⟨41 / 500, 42 / 500, by decide +kernel⟩
    (Fin.cases ⟨3 / 25, 61 / 500, by decide +kernel⟩ (fun _ => ⟨43 / 250, 87 / 500, by decide +kernel⟩))

/-- The original ordered endpoint rays retain signed brackets with explicit disjoint rational clocks. -/
public def endpointBracket (endpoint : Fin 3) : Bracket (halfLevel (endpointEdge endpoint)) 0 := by
  have positions : ∀ endpoint : Fin 3, endpoint = 0 ∨ endpoint = 1 ∨ endpoint = 2 := by decide +kernel
  have negative : halfLevel (endpointEdge endpoint) (endpointClock endpoint).lower ≤ 0 := by
    rcases positions endpoint with rfl | rfl | rfl <;> decide +kernel
  have positive : 0 ≤ halfLevel (endpointEdge endpoint) (endpointClock endpoint).upper := by
    rcases positions endpoint with rfl | rfl | rfl <;> decide +kernel
  exact Bracket.ofInterval _ 0 (endpointClock endpoint) negative positive

/-- The endpoint constructor retains the exact requested radial bounds. -/
private theorem endpointBracket_interval (endpoint : Fin 3) :
    (endpointBracket endpoint).interval = endpointClock endpoint := by
  unfold endpointBracket Bracket.ofInterval Bracket.ofValues
  rfl

/-- The shorter radial clock separates both outside endpoints from the shared middle endpoint. -/
public theorem endpoints_ordered :
    (endpointBracket 0).interval.upper < (endpointBracket 1).interval.lower ∧
      (endpointBracket 1).interval.upper < (endpointBracket 2).interval.lower := by
  rw [endpointBracket_interval 0, endpointBracket_interval 1, endpointBracket_interval 2]
  change (42 / 500 : Rational) < 3 / 25 ∧ (61 / 500 : Rational) < 43 / 250
  decide +kernel

/-- Any clocks inside the three endpoint brackets have the same strict order in the original second coordinate. -/
public theorem endpoints_ordered_coordinate {first middle last : Rational}
    (firstWithin : (endpointBracket 0).interval.Contains first)
    (middleWithin : (endpointBracket 1).interval.Contains middle)
    (lastWithin : (endpointBracket 2).interval.Contains last) :
    ray (endpointEdge 0) (first / 2) 1 < ray (endpointEdge 1) (middle / 2) 1 ∧
      ray (endpointEdge 1) (middle / 2) 1 < ray (endpointEdge 2) (last / 2) 1 := by
  have first_lt := firstWithin.2.trans_lt (endpoints_ordered.1.trans_le middleWithin.1)
  have last_lt := middleWithin.2.trans_lt (endpoints_ordered.2.trans_le lastWithin.1)
  have coordinate_lt : ∀ a b : Rational, a < b →
      (1 / 2 + (19 / 8) * (a / 2) : Rational) < 1 / 2 + (19 / 8) * (b / 2) := by
    intro a b smaller
    rw [Field.div_eq_mul_inv_direct a 2, Field.div_eq_mul_inv_direct b 2]
    exact Arithmetic.add_lt_add_left_direct
      (Arithmetic.mul_lt_mul_of_pos_left_direct
        (by decide +kernel : 0 < (19 / 8 : Rational))
        (Arithmetic.mul_lt_mul_of_pos_right_direct smaller (by decide +kernel))) _
  exact ⟨coordinate_lt first middle first_lt, coordinate_lt middle last last_lt⟩

/-- Both neighboring arcs compute the exact same retained bracket on their joined ray at a shared margin. -/
private theorem join_sample_interval (margin : Rational) (positive : 0 < margin) :
    (halfSample (arcEdge false 1) (arcEdge_within false (by decide +kernel)) margin positive).val.interval =
      (halfSample (arcEdge true 0) (arcEdge_within true (by decide +kernel)) margin positive).val.interval := by
  let first : { edge : Rational // 0 ≤ edge ∧ edge ≤ 2 } :=
    ⟨arcEdge false 1, arcEdge_within false (by decide +kernel)⟩
  let last : { edge : Rational // 0 ≤ edge ∧ edge ≤ 2 } :=
    ⟨arcEdge true 0, arcEdge_within true (by decide +kernel)⟩
  have same : first = last := Subtype.ext (by unfold first last arcEdge firstEdge; decide +kernel)
  exact congrArg (fun entry => (halfSample entry.val entry.property margin positive).val.interval) same

/-- The finite lower-bracket sample retains its actual original residual and unit clock. -/
public abbrev ArcSample (adjacent : Bool) (parameter margin : Rational) :=
  { saved : Bracket (halfLevel (arcEdge adjacent parameter)) 0 //
    (0 ≤ saved.interval.lower ∧ saved.interval.lower ≤ 1) ∧ ratAbs saved.lowerValue < margin }

/-- Compute an original bracket sample at any rational parameter of either cut arc. -/
public def sampleArc (adjacent : Bool) (parameter : Rational) (within : 0 ≤ parameter ∧ parameter ≤ 1)
    (margin : Rational) (positive : 0 < margin) : ArcSample adjacent parameter margin :=
  halfSample (arcEdge adjacent parameter) (arcEdge_within adjacent within) margin positive

/-- Both neighboring arc samples retain the same radial bounds on their joined ray. -/
public theorem sampleArc_join (margin : Rational) (positive : 0 < margin) :
    (sampleArc false 1 (by decide +kernel) margin positive).val.interval =
      (sampleArc true 0 (by decide +kernel) margin positive).val.interval :=
  join_sample_interval margin positive

variable {box : Box} {input : SectionInput box} {left right : Index input.partition}

/-- Read any original bracket sample of either enclosed arc in both incident cells.

The retained whole-fan geometry contains both original segments. The
two original sides read the same bracket clock, and their projected
coordinates agree exactly.
-/
public def locateArc (prepared : Prepared input equation) {adjacent : Bool} {parameter margin : Rational}
    (fan : CutFan input 0 coordinate (arcCorners adjacent) left right)
    (within : 0 ≤ parameter ∧ parameter ≤ 1) (retained : ArcSample adjacent parameter margin)
    (sufficient : margin ≤ prepared.clearance.margin) :
    CutSeam prepared 0 coordinate (arcCorners adjacent 0) (SegmentPiece.fanEnd (arcCorners adjacent) parameter)
      left right retained.val.interval.lower := by
  let time := retained.val.interval.lower
  have actual : equation.eval (SegmentPiece.fanPoint (arcCorners adjacent) parameter time) =
      retained.val.lowerValue :=
    (equation.eval_congr _ _ (fanPoint_eq adjacent parameter time)).trans retained.val.lower_eq.symm
  have covered := Eq.mp (congrArg (fun value => ratAbs value < prepared.clearance.margin) actual.symm)
    (retained.property.2.trans_le sufficient)
  exact fan.locate prepared parameter time within retained.property.1 covered

/-- The adjacent arcs read the same projected seam point at their common retained endpoint clock. -/
public theorem joinedProjection {prepared : Prepared input equation}
    {otherLeft otherRight : Index input.partition} {firstTime lastTime : Rational}
    (first : CutSeam prepared 0 coordinate (arcCorners false 0) (SegmentPiece.fanEnd (arcCorners false) 1)
      left right firstTime)
    (last : CutSeam prepared 0 coordinate (arcCorners true 0) (SegmentPiece.fanEnd (arcCorners true) 0)
      otherLeft otherRight lastTime)
    (sameClock : firstTime = lastTime) (axis : Fin 3) :
    first.first.val.projectedCoordinate axis = last.first.val.projectedCoordinate axis :=
  first.sharedProjection last
    (fun i => (join_ray firstTime i).trans (congrArg (fun time =>
      SegmentPiece.fanPoint (arcCorners true) 0 time i) sameClock)) axis

end Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut
