module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Continuation
public import Purelib.Geometry.Triangles.Containment
import Purelib.Data.List.Membership
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-! # Original point support of selected polygon fans

Every selected vertex or fan corner follows the same retained intersection
data and original ordered polygon through the actual affine cuts.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Data.List
open Purelib.Geometry.Triangles
open Purelib.Data.Gaussian.Basic (Canonical add_re add_im sub_re sub_im mul_re mul_im)
open Purelib.Geometry.Plane.Point
open ClippedTriangle

/-- The three coordinate occurrences satisfy the same point property. -/
@[expose] def Corners (P : Point Rational → Prop) (triangle : CoordinateTriangle) : Prop :=
  P (toPoint triangle.first) ∧ P (toPoint triangle.second) ∧ P (toPoint triangle.third)

private theorem vertices_property (P : Point Rational → Prop) (triangle : CoordinateTriangle)
    (inside : Corners P triangle) : ∀ point ∈ vertices triangle, P (toPoint point) := by
  intro point member
  rcases Membership.mem_cons.mp member with equal | member
  · cases equal; exact inside.1
  · rcases Membership.mem_cons.mp member with equal | member
    · cases equal; exact inside.2.1
    · rcases Membership.mem_cons.mp member with equal | member
      · cases equal; exact inside.2.2
      · exact (List.not_mem_nil member).elim

private theorem rotate_property (P : Point Rational → Prop) (triangle : CoordinateTriangle)
    (inside : Corners P triangle) (turn : Fin 3) : Corners P (AffineCut.rotate triangle turn) := by
  have h0 : P (toPoint (AffineCut.corner triangle 0)) := by rw [AffineCut.corner_zero]; exact inside.1
  have h1 : P (toPoint (AffineCut.corner triangle 1)) := by rw [AffineCut.corner_one]; exact inside.2.1
  have h2 : P (toPoint (AffineCut.corner triangle 2)) := by rw [AffineCut.corner_two]; exact inside.2.2
  have corners : ∀ i : Fin 3, P (toPoint (AffineCut.corner triangle i)) :=
    Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (fun impossible => nomatch impossible)))
  have rotated (i : Fin 3) : P (toPoint (AffineCut.corner (AffineCut.rotate triangle turn) i)) := by
    rw [AffineCut.rotate_corners]
    exact corners _
  have h0 := rotated 0
  have h1 := rotated 1
  have h2 := rotated 2
  rw [AffineCut.corner_zero] at h0
  rw [AffineCut.corner_one] at h1
  rw [AffineCut.corner_two] at h2
  exact ⟨h0, h1, h2⟩

private theorem line_property (P : Point Rational → Prop)
    (segment : ∀ (p q : Point Rational) (time : Rational), P p → P q → 0 ≤ time → time ≤ 1 →
      P (Affine.affineCombination (1 - time) p time q))
    (start finish : Canonical) (time : Rational) (hp : P (toPoint start)) (hq : P (toPoint finish))
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    P (toPoint (Purelib.Geometry.Rational.Affine.line start (finish - start) time)) := by
  have equal : toPoint (Purelib.Geometry.Rational.Affine.line start (finish - start) time) =
      Affine.affineCombination (1 - time) (toPoint start) time (toPoint finish) := by
    apply Point.ext <;>
      simp only [toPoint, Purelib.Geometry.Rational.Affine.line, Affine.affineCombination,
        add_re, add_im,
        sub_re, sub_im,
        mul_re, mul_im,
        Purelib.Data.Gaussian.Cast.ofCoordinate_re, Purelib.Data.Gaussian.Cast.ofCoordinate_im] <;> ring1
  rw [equal]
  exact segment _ _ _ hp hq lower upper

private theorem crossing_property {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cache : AffineCut.CrossingCache first last triangle apex)
    (P : Point Rational → Prop)
    (segment : ∀ (p q : Point Rational) (time : Rational), P p → P q → 0 ≤ time → time ≤ 1 →
      P (Affine.affineCombination (1 - time) p time q))
    (inside : Corners P triangle) :
    (∀ point ∈ [cache.original.first, cache.points.1, cache.points.2], P (toPoint point)) ∧
    (∀ point ∈ [cache.points.1, cache.original.second, cache.original.third, cache.points.2], P (toPoint point)) := by
  have rotated := rotate_property P triangle inside apex.1
  rw [← cache.original_eq] at rotated
  have points : P (toPoint cache.points.1) ∧ P (toPoint cache.points.2) := by
    rw [cache.points_eq]
    exact ⟨line_property P segment _ _ _ rotated.1 rotated.2.1 cache.bounds.1.1.le cache.bounds.1.2,
      line_property P segment _ _ _ rotated.1 rotated.2.2 cache.bounds.2.1.le cache.bounds.2.2⟩
  constructor
  · exact vertices_property P ⟨cache.original.first, cache.points.1, cache.points.2⟩
      ⟨rotated.1, points.1, points.2⟩
  · intro point member
    rcases Membership.mem_cons.mp member with equal | member
    · cases equal; exact points.1
    · rcases Membership.mem_cons.mp member with equal | member
      · cases equal; exact rotated.2.1
      · rcases Membership.mem_cons.mp member with equal | member
        · cases equal; exact rotated.2.2
        · rcases Membership.mem_cons.mp member with equal | member
          · cases equal; exact points.2
          · exact (List.not_mem_nil member).elim

private theorem polygonsFromWork_property (first last : Canonical) (triangle : CoordinateTriangle)
    (branch : AffineCut.Classification first last triangle)
    (work : AffineCut.Classification.Work first last triangle branch) (P : Point Rational → Prop)
    (segment : ∀ (p q : Point Rational) (time : Rational), P p → P q → 0 ≤ time → time ≤ 1 →
      P (Affine.affineCombination (1 - time) p time q))
    (inside : Corners P triangle) :
    (∀ point ∈ (polygonsFromWork first last triangle branch work).1, P (toPoint point)) ∧
    (∀ point ∈ (polygonsFromWork first last triangle branch work).2, P (toPoint point)) := by
  have originalInside := inside
  have original := vertices_property P triangle originalInside
  have boundaryInside : ∀ point ∈ boundary first last triangle, P (toPoint point) := by
    intro point member
    exact original point (Filter.mem_filter.mp member).1
  have halves : (∀ point ∈ (polygonsFromWork first last triangle branch work).1,
        P (toPoint point)) ∧
      (∀ point ∈ (polygonsFromWork first last triangle branch work).2,
        P (toPoint point)) := by
    cases branch with
    | inl line => exact ⟨original, original⟩
    | inr branch =>
      cases branch with
      | inl side =>
        rcases side with ⟨flag, certificate⟩
        cases flag with
        | false => exact ⟨boundaryInside, original⟩
        | true => exact ⟨original, boundaryInside⟩
      | inr apex =>
        rcases apex with ⟨turn, flag, readings⟩
        cases flag with
        | false =>
          have lists := crossing_property work.val P segment originalInside
          exact ⟨lists.2, lists.1⟩
        | true => exact crossing_property work.val P segment originalInside
  exact halves

/-- Selected polygon vertices preserve any supplied affine-segment-closed point property. -/
theorem polygons_property {first last : Canonical} {triangle : CoordinateTriangle}
    (cache : AffineCut.Cut first last triangle) (P : Point Rational → Prop)
    (segment : ∀ (p q : Point Rational) (time : Rational), P p → P q → 0 ≤ time → time ≤ 1 →
      P (Affine.affineCombination (1 - time) p time q))
    (inside : Corners P triangle) :
    (∀ point ∈ (polygons cache).1, P point) ∧ (∀ point ∈ (polygons cache).2, P point) := by
  have originalInside : Corners P cache.original := by rw [cache.original_eq]; exact inside
  have halves := polygonsFromWork_property first last cache.original cache.classification cache.work
    P segment originalInside
  constructor
  · intro point member
    obtain ⟨original, present, equal⟩ := Map.mem_map.mp member
    cases equal
    exact halves.1 original present
  · intro point member
    obtain ⟨original, present, equal⟩ := Map.mem_map.mp member
    cases equal
    exact halves.2 original present

private theorem fanAux_corners (center first current : Point Rational) (rest : List (Point Rational))
    (P : Point Rational → Prop) (centerP : P center) (firstP : P first) (currentP : P current)
    (restP : ∀ point ∈ rest, P point) :
    ∀ triangle ∈ CoordinateFan.trianglesAux center first current rest,
      P (ClippedTriangle.toPoint triangle.first) ∧ P (ClippedTriangle.toPoint triangle.second) ∧
        P (ClippedTriangle.toPoint triangle.third) := by
  induction rest generalizing current with
  | nil =>
      intro triangle member
      change triangle ∈ [CoordinateFan.triangle center current first] at member
      have equal := Membership.mem_singleton.mp member
      cases equal
      exact ⟨centerP, currentP, firstP⟩
  | cons next rest ih =>
      have nextP := restP next (List.Mem.head rest)
      have tailP : ∀ point ∈ rest, P point := by
        intro point member
        exact restP point (List.Mem.tail next member)
      intro triangle member
      change triangle ∈ CoordinateFan.triangle center current next ::
        CoordinateFan.trianglesAux center first next rest at member
      cases member with
      | head => exact ⟨centerP, currentP, nextP⟩
      | tail _ member => exact ih next nextP tailP triangle member

/-- Every corner of an actual first-vertex fan inherits its original polygon's point property. -/
theorem fan_corners (polygon : List (Point Rational)) (P : Point Rational → Prop)
    (inside : ∀ point ∈ polygon, P point) :
    ∀ triangle ∈ CoordinateFan.triangles (fanCenter polygon) polygon,
      P (ClippedTriangle.toPoint triangle.first) ∧ P (ClippedTriangle.toPoint triangle.second) ∧
        P (ClippedTriangle.toPoint triangle.third) := by
  cases polygon with
  | nil =>
      intro triangle member
      exact (List.not_mem_nil member).elim
  | cons first rest =>
      have firstP := inside first (List.Mem.head rest)
      have restP : ∀ point ∈ rest, P point := by
        intro point member
        exact inside point (List.Mem.tail first member)
      exact fanAux_corners first first first rest P firstP firstP firstP restP

/-- Every selected fan triangle has all three corners in one actual selected polygon.

The polygon is read from the same retained cut work. The result includes empty,
repeated, on-line and degenerate inputs, without identifying equal occurrences.
-/
theorem selectedTriangle_polygon_corners {axis cut ts} (side : Bool) (work : Cuts axis cut ts)
    (triangle : CoordinateTriangle) (member : triangle ∈ selectedTriangles side work) :
    ∃ polygon ∈ selectedPolygons side work,
      ClippedTriangle.toPoint triangle.first ∈ polygon ∧
      ClippedTriangle.toPoint triangle.second ∈ polygon ∧
      ClippedTriangle.toPoint triangle.third ∈ polygon := by
  induction work with
  | nil => exact (List.not_mem_nil member).elim
  | @cons t cache rest tail ih =>
      change triangle ∈ CoordinateFan.triangles (fanCenter (selected side (ClippedTriangle.polygons cache)))
        (selected side (ClippedTriangle.polygons cache)) ++ selectedTriangles side tail at member
      rcases Membership.mem_append.mp member with member | member
      · refine ⟨selected side (ClippedTriangle.polygons cache), List.Mem.head _, ?_⟩
        exact fan_corners _ (fun point => point ∈ selected side (ClippedTriangle.polygons cache))
          (fun _ proof => proof) triangle member
      · obtain ⟨polygon, polygonMember, corners⟩ := ih member
        exact ⟨polygon, List.Mem.tail _ polygonMember, corners⟩

/-- Each vertex lies in the closed triangle of the same three original vertex occurrences. -/
theorem self_corners (triangle : CoordinateTriangle) :
    Corners (fun point => LiesOnTriangle point (toPoint triangle.first)
      (toPoint triangle.second) (toPoint triangle.third)) triangle := by
  constructor
  · refine LiesOnTriangle.ofWeights _ _ _ _ 1 0 0 (by decide) (by decide) (by decide) (by ring1) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  constructor
  · refine LiesOnTriangle.ofWeights _ _ _ _ 0 1 0 (by decide) (by decide) (by decide) (by ring1) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  · refine LiesOnTriangle.ofWeights _ _ _ _ 0 0 1 (by decide) (by decide) (by decide) (by ring1) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

private theorem selected_corners {axis cut ts} (side : Bool) (work : Cuts axis cut ts)
    (P : Point Rational → Prop)
    (segment : ∀ (p q : Point Rational) (time : Rational), P p → P q → 0 ≤ time → time ≤ 1 →
      P (Affine.affineCombination (1 - time) p time q))
    (inside : ∀ triangle ∈ ts, Corners P triangle) :
    ∀ triangle ∈ selectedTriangles side work, Corners P triangle := by
  induction work with
  | nil => intro triangle member; exact (List.not_mem_nil member).elim
  | @cons t cache rest tail ih =>
    have halves := polygons_property cache P segment (inside t (List.Mem.head rest))
    have polygonInside : ∀ point ∈ selected side (polygons cache), P point := by
      cases side with
      | false => exact halves.2
      | true => exact halves.1
    intro triangle member
    change triangle ∈ CoordinateFan.triangles (fanCenter (selected side (polygons cache)))
      (selected side (polygons cache)) ++ selectedTriangles side tail at member
    rcases Membership.mem_append.mp member with member | member
    · exact fan_corners _ P polygonInside triangle member
    · exact ih (fun triangle present => inside triangle (List.Mem.tail t present)) triangle member

private theorem continue_corners (steps : List (Axis × Rational × Bool))
    (triangles : List CoordinateTriangle) (P : Point Rational → Prop)
    (segment : ∀ (p q : Point Rational) (time : Rational), P p → P q → 0 ≤ time → time ≤ 1 →
      P (Affine.affineCombination (1 - time) p time q))
    (inside : ∀ triangle ∈ triangles, Corners P triangle) :
    ∀ triangle ∈ continueCuts steps triangles, Corners P triangle := by
  induction steps generalizing triangles with
  | nil => exact inside
  | cons step rest ih =>
    rcases step with ⟨axis, cut, side⟩
    change ∀ triangle ∈ continueCuts rest (selectedTriangles side (cutAll axis cut triangles)), _
    exact ih _ (selected_corners side (cutAll axis cut triangles) P segment inside)

/-- Each triangle in an ordered cut continuation has all corners in its original triangle.

The continuation starts with the supplied original occurrence and retains
every selected fan at each stage, including repeated and degenerate faces.
-/
theorem continueCuts_original_corners (steps : List (Axis × Rational × Bool))
    (original triangle : CoordinateTriangle) (member : triangle ∈ continueCuts steps [original]) :
    Corners (fun point => LiesOnTriangle point (toPoint original.first)
      (toPoint original.second) (toPoint original.third)) triangle := by
  let inside := fun point => LiesOnTriangle point (toPoint original.first)
    (toPoint original.second) (toPoint original.third)
  exact continue_corners steps [original] inside
    (fun _ _ time hp hq lower upper => LiesOnTriangle.segment time lower upper hp hq)
    (fun source member => by
      have same := Membership.mem_singleton.mp member
      cases same
      exact self_corners original) triangle member

end Purelib.Geometry.Triangles.ClippedTriangle.Fan
