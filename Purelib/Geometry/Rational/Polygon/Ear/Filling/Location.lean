module

public import Purelib.Geometry.Rational.Polygon.Ear.Filling
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Polygon.Ear.Winding
import Purelib.Polynomial.Winding.Polygon.Triangle
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
public import Purelib.Polynomial.Dense.Gaussian.Path.Segment
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
public import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Search
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Point location in an original positive ear filling -/

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling.Certificate

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.OfFn.Basic (mem_ofFn ofFn_succ)
open Purelib.Data.List.Search (find?_eq_none find?_eq_some_accepts_certificate)
open Purelib.Data.Rat
open Purelib.Geometry.Rational.Affine
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Winding.Polygon.Coordinate
  (triangle_winding_translated triangle_winding_zero_of_outside)
open Purelib.Topology.Polygon.Stokes

/-- Zero readings on all bounded indices have total zero. -/
private theorem ofFn_sum_zero {count : Nat} (read : Fin count → Int)
    (zero : ∀ index, read index = 0) : (List.ofFn read).sum = 0 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rewrite [ofFn_succ, List.sum_cons, zero 0, ih (fun index => read index.succ)
      (fun index => zero index.succ)]
    rfl

/-- The original positive triangle's three side tests decide closed affine membership. -/
private def containsDecision (first second third query : Canonical)
    (positive : 0 < Triangle.determinant first second third) :
    Decidable (Triangle.Contains first second third query) :=
  decidable_of_iff _ (Triangle.contains_iff_determinants_nonnegative first second third query positive).symm

/-- A triangle contributes zero winding when the query is outside its closed affine image. -/
private theorem face_winding_zero (first second third query : Canonical)
    (outside : ¬Triangle.Contains first second third query) :
    (Path.Segment.segment (Translated.translatedCoordinate query) first second).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate query) second third).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate query) third first).doubledWinding = 0 := by
  have shiftedOutside : ¬Triangle.Contains (first - query) (second - query) (third - query) 0 := by
    intro member
    have membership := Triangle.contains_sub_right_iff first second third query query
    rewrite [Purelib.Data.Gaussian.Basic.sub_self] at membership
    exact outside (membership.mp member)
  exact (triangle_winding_translated query first second third).trans
    (triangle_winding_zero_of_outside _ _ _ shiftedOutside)

/-- A location in the retained mesh consists of its original bounded face and two unit parameters.

The parameters recover the query by the original ordered triangle's affine reader.
Closed edges and vertices are eligible at the same bounded face positions.
-/
@[expose] public def Location {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (remaining + 3)} (filled : Certificate coordinates vertices)
    (query : Canonical) :=
  (face : Fin (remaining + 1)) ×
    {times : Fraction.Rational × Fraction.Rational //
      (0 ≤ times.1 ∧ times.1 ≤ 1) ∧ (0 ≤ times.2 ∧ times.2 ≤ 1) ∧
      Triangle.point (coordinates (filled.val.faces face).first)
        (coordinates (filled.val.faces face).second) (coordinates (filled.val.faces face).third)
        times.1 times.2 = query}

/-- Affine membership at an original bounded position in the filling. -/
private abbrev Inside {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (remaining + 3)} (filled : Certificate coordinates vertices)
    (query : Canonical) (face : Fin (remaining + 1)) : Prop :=
  let original := filled.val.faces face
  Triangle.Contains (coordinates original.first) (coordinates original.second) (coordinates original.third) query

/-- Three side readings compute the unit affine parameters at a checked face. -/
private def locationOfInside {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (remaining + 3)} (filled : Certificate coordinates vertices)
    (query : Canonical) (face : Fin (remaining + 1)) (member : Inside filled query face) :
    filled.Location query := by
  let original := filled.val.faces face
  let first := coordinates original.first
  let second := coordinates original.second
  let third := coordinates original.third
  have positive : 0 < Triangle.determinant first second third := filled.property.2 face
  have sides := (Triangle.contains_iff_determinants_nonnegative first second third query positive).mp member
  let times := Triangle.parameters (Triangle.determinant first second third)
    (Triangle.determinant first second query) (Triangle.determinant third first query)
  exact ⟨face, ⟨times, Triangle.parameters_spec first second third query positive sides.1 sides.2.1 sides.2.2⟩⟩

/-- If no retained triangle contains the query, the original total winding is zero. -/
private theorem winding_eq_zero {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (remaining + 3)} (filled : Certificate coordinates vertices)
    (query : Canonical) (outside : ∀ face, ¬Inside filled query face) :
    ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0 := by
  let contribution (face : Fin (remaining + 1)) : Int :=
    let original := filled.val.faces face
    let first := coordinates original.first
    let second := coordinates original.second
    let third := coordinates original.third
    let polynomial := Translated.translatedCoordinate query
    (Path.Segment.segment polynomial first second).doubledWinding +
      (Path.Segment.segment polynomial second third).doubledWinding +
      (Path.Segment.segment polynomial third first).doubledWinding
  have faceZero (face : Fin (remaining + 1)) : contribution face = 0 := by
    let original := filled.val.faces face
    exact face_winding_zero (coordinates original.first) (coordinates original.second)
      (coordinates original.third) query (outside face)
  have total := filled.winding_sum (Translated.translatedCoordinate query)
  change (List.ofFn contribution).sum = _ at total
  exact total.symm.trans (ofFn_sum_zero contribution faceZero)

/-- Find the first original triangle containing a query of nonzero original boundary winding.

The search uses the certificate's retained face order and exact directed side determinants.
If every face rejected the query, their contributions would all be zero, contradicting
the winding of the same saved boundary. The selected face gives executable unit parameters.
-/
public def locate {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) (remaining + 3)} (filled : Certificate coordinates vertices)
    (query : Canonical)
    (nonzero : ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum ≠ 0) :
    filled.Location query := by
  let tests (face : Fin (remaining + 1)) : Decidable (Inside filled query face) :=
    containsDecision _ _ _ query (filled.property.2 face)
  let accepted (face : Fin (remaining + 1)) : Bool :=
    @decide (Inside filled query face) (tests face)
  let indices := List.ofFn fun face : Fin (remaining + 1) => face
  match found : indices.find? accepted with
  | some face =>
    have selected : accepted face = true := find?_eq_some_accepts_certificate found
    have member : Inside filled query face :=
      @of_decide_eq_true (Inside filled query face) (tests face) selected
    exact locationOfInside filled query face member
  | none =>
    have rejected := find?_eq_none.mp found
    have outside (face : Fin (remaining + 1)) : ¬Inside filled query face := by
      intro member
      have listed : face ∈ indices := mem_ofFn.mpr ⟨face, rfl⟩
      have no : accepted face = false := rejected face listed
      have yes : accepted face = true := @decide_eq_true (Inside filled query face) (tests face) member
      exact Bool.noConfusion (no.symm.trans yes)
    exact (nonzero (winding_eq_zero filled query outside)).elim

end Purelib.Geometry.Rational.Polygon.Ear.Filling.Certificate
