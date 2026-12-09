module

public import Purelib.Geometry.Rational.Polygon.Ear.Filling
public import Purelib.Geometry.Rational.Polygon.Boundary.Arc
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
public import Purelib.Polynomial.Dense.Gaussian.Path.Segment
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Geometry.Rational.Polygon.Ear.Winding
import Purelib.Polynomial.Winding.Polygon.Coordinate.Arcs
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Vector.Basic
import Purelib.Data.Nat.Subtraction

/-! # Original search entries inherited from retained complementary boundary arcs -/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear.Candidate

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Polygon
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Winding.Polygon

variable {vertexCount size : Nat} {base : Fin (size + 1)}

/-- A subword's empty corner identifies the original accepted row when every omitted vertex is excluded.

Three coordinate readbacks retain the original triangle and area at the
parent occurrence. Represented vertices use the child's existing outside
certificates; omitted vertices use their displayed geometric exclusion.
The parent search row supplies the actual returned candidate payload.
-/
private theorem selected_of_subword {parentSize childSize : Nat}
    {coordinates : Fin vertexCount → Canonical}
    {parent : Vec (Fin vertexCount) parentSize} {child : Vec (Fin vertexCount) childSize}
    {tip : Fin childSize} (candidate : Candidate coordinates child tip)
    (positive : 0 < parentSize)
    (embedded : Boundary.Embedded positive (fun index => coordinates (parent index)))
    (prepared : Filling.Prepared coordinates parent) (originalTip : Fin parentSize)
    (first : candidate.corner.triangle.first = coordinates (parent
      (Predecessor.cyclicPredecessor positive originalTip)))
    (second : candidate.corner.triangle.second = coordinates (parent originalTip))
    (third : candidate.corner.triangle.third = coordinates (parent
      (Successor.cyclicSuccessor positive originalTip)))
    (coverage : ∀ original,
      (∃ index, coordinates (child index) = coordinates (parent original)) ∨
        ¬Triangle.Contains candidate.corner.triangle.first candidate.corner.triangle.second
          candidate.corner.triangle.third (coordinates (parent original))) :
    ∃ selected : Filling.Selected prepared, selected.1 = originalTip := by
  let corner := candidate.corner.reindex parent originalTip first second third
  have retained : corner.triangle = candidate.corner.triangle :=
    candidate.corner.reindex_triangle parent originalTip first second third
  have area : corner.area = candidate.corner.area :=
    candidate.corner.reindex_area parent originalTip first second third
  apply prepared.selected_of_empty_corner originalTip corner
    (Eq.mpr (congrArg (fun value => (0 : Fraction.Rational) < value) area) candidate.positive)
  intro original unprotected member
  have childMember := Eq.mp (congrArg (fun triangle =>
    Triangle.Contains triangle.first triangle.second triangle.third (coordinates (parent original))) retained) member
  rcases coverage original with represented | outside
  · obtain ⟨index, reading⟩ := represented
    have notCorner : ¬IsCorner tip index := by
      intro atCorner
      rcases atCorner with previous | selected | next
      · have same := reading.symm.trans
          ((congrArg (fun index => coordinates (child index)) previous).trans
            (candidate.corner.first_eq.symm.trans first))
        exact unprotected (.inl (embedded.vertex_injective same))
      · have same := reading.symm.trans
          ((congrArg (fun index => coordinates (child index)) selected).trans
            (candidate.corner.second_eq.symm.trans second))
        exact unprotected (.inr (.inl (embedded.vertex_injective same)))
      · have same := reading.symm.trans
          ((congrArg (fun index => coordinates (child index)) next).trans
            (candidate.corner.third_eq.symm.trans third))
        exact unprotected (.inr (.inr (embedded.vertex_injective same)))
    exact candidate.excludes index notCorner (Eq.mpr (congrArg
      (Triangle.Contains candidate.corner.triangle.first candidate.corner.triangle.second
        candidate.corner.triangle.third) reading) childMember)
  · exact outside childMember

/-- A complementary arc occurrence lies in the original orbit extended by its closing base. -/
private theorem arcPosition_bound {cut count step : Nat} (cutInside : cut ≤ count)
    (stepInside : step < count - cut + 1) : cut + step < count + 1 :=
  (Nat.add_lt_add_left stepInside cut).trans_eq
    ((Nat.add_assoc cut (count - cut) 1).symm.trans
      (congrArg (· + 1) (Subtraction.add_sub_of_le cutInside)))

/-- An interior first-arc ear occurs as an accepted row of the original retained search bank.

The original embedded positive word and its excluded splitting chord
construct all child winding references internally. Every omitted original
vertex has child winding zero and therefore misses the closed ear.
Both ordinary neighbors retain the original tip's coordinate readings.
-/
theorem selected_of_arcTo (values : Vec (Fin vertexCount) (size + 1))
    (coordinates : Fin vertexCount → Canonical)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size) (fun index => coordinates (values index)))
    (prepared : Filling.Prepared coordinates values)
    (orbit : (Successor.bijection (Nat.zero_lt_succ size)).Orbit base) (cut : Fin orbit.labels.length)
    (apart : ∀ (edge : Fin (size + 1)) (edgeTime chordTime : Fraction.Rational),
      (0 ≤ edgeTime ∧ edgeTime ≤ 1) → (0 < chordTime ∧ chordTime < 1) →
        Boundary.point (Nat.zero_lt_succ size) (fun index => coordinates (values index)) edge edgeTime ≠
          line (coordinates (values base))
            (coordinates (values (orbit.get cut)) - coordinates (values base)) chordTime)
    (time : Fraction.Rational) (interior : 0 < time ∧ time < 1)
    (known : ((Stokes.VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate
        (line (coordinates (values base))
          (coordinates (values (orbit.get cut)) - coordinates (values base)) time))
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (tip : Fin (cut.val + 1)) (tipPositive : 0 < tip.val) (tipBefore : tip.val < cut.val)
    (candidate : Candidate coordinates (Stokes.VertexWord.arcTo (Nat.zero_lt_succ size) values orbit cut) tip) :
    ∃ selected : Filling.Selected prepared,
      selected.1 = orbit.get ⟨tip.val, Nat.lt_of_lt_of_le tip.isLt (Nat.succ_le_of_lt cut.isLt)⟩ := by
  let positive := Nat.zero_lt_succ size
  let toPosition (index : Fin (cut.val + 1)) : Fin (size + 1) :=
    orbit.get ⟨index.val, Nat.lt_of_lt_of_le index.isLt (Nat.succ_le_of_lt cut.isLt)⟩
  let fromPosition (index : Fin (orbit.labels.length - cut.val + 1)) : Fin (size + 1) :=
    Stokes.VertexWord.arcPosition positive orbit orbit.labels.length rfl ⟨cut.val + index.val,
      arcPosition_bound (Nat.le_of_lt cut.isLt) index.isLt⟩
  let toWord := Stokes.VertexWord.arcTo positive values orbit cut
  let originalTip := toPosition tip
  have neighbors := Stokes.VertexWord.arcTo_neighbors positive values orbit cut tip tipPositive tipBefore
  have first := candidate.corner.first_eq.trans (congrArg coordinates neighbors.1)
  have second := candidate.corner.second_eq.trans
    (congrArg coordinates (Stokes.VertexWord.arcTo_apply positive values orbit cut tip))
  have third := candidate.corner.third_eq.trans (congrArg coordinates neighbors.2)
  have children := Boundary.Embedded.arcs positive coordinates values embedded orbit cut apart
  obtain ⟨⟨reference, referenceOff, four⟩, _⟩ :=
    Coordinate.vertexWordSum_arcs_positive values coordinates embedded orbit cut apart time interior known
  have atLeastThree : 3 ≤ cut.val + 1 :=
    Nat.succ_le_succ (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt tipPositive tipBefore))
  apply selected_of_subword candidate positive embedded prepared originalTip first second third
  intro original
  have represented (index : Fin (cut.val + 1)) (reading : toPosition index = original) :
      ∃ index, coordinates (toWord index) = coordinates (values original) :=
    ⟨index, (congrArg coordinates (Stokes.VertexWord.arcTo_apply positive values orbit cut index)).trans
      (congrArg (fun index => coordinates (values index)) reading)⟩
  rcases Stokes.VertexWord.arc_positions_cover positive orbit cut original with toMember | fromMember
  · obtain ⟨index, reading⟩ := toMember
    exact .inl (represented index reading)
  · obtain ⟨index, reading⟩ := fromMember
    change fromPosition index = original at reading
    by_cases atCut : index.val = 0
    · have indexZero : index = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext atCut
      have start : fromPosition ⟨0, Nat.zero_lt_succ _⟩ = toPosition (Fin.last cut.val) :=
        Stokes.VertexWord.arcPosition_before positive orbit _ cut.isLt
      exact .inl (represented (Fin.last cut.val)
        (start.symm.trans ((congrArg fromPosition indexZero).symm.trans reading)))
    by_cases atBase : index.val = orbit.labels.length - cut.val
    · have indexLast : index = Fin.last (orbit.labels.length - cut.val) := Fin.ext atBase
      have lastIndex : (⟨cut.val + (orbit.labels.length - cut.val),
          arcPosition_bound (Nat.le_of_lt cut.isLt) (Nat.lt_succ_self _)⟩ :
          Fin (orbit.labels.length + 1)) = Fin.last orbit.labels.length :=
        Fin.ext (Subtraction.add_sub_of_le (Nat.le_of_lt cut.isLt))
      have finish : fromPosition (Fin.last (orbit.labels.length - cut.val)) = base :=
        (congrArg (Stokes.VertexWord.arcPosition positive orbit orbit.labels.length rfl) lastIndex).trans
          (Stokes.VertexWord.arcPosition_last positive orbit)
      exact .inl (represented ⟨0, Nat.zero_lt_succ _⟩
        (orbit.first.trans (finish.symm.trans ((congrArg fromPosition indexLast).symm.trans reading))))
    have outside (other : Fin (cut.val + 1)) : toPosition other ≠ original := by
      intro same
      have contact := Stokes.VertexWord.arc_positions_meeting positive orbit cut other index
        (same.trans reading.symm)
      rcases contact with atCutEndpoint | atBaseEndpoint
      · exact atCut atCutEndpoint.2
      · exact atBase atBaseEndpoint.2
    have off := Boundary.Embedded.vertex_off_arcTo positive coordinates values embedded orbit cut apart
      original outside
    have zero := (Coordinate.vertexWordSum_arcs_zero_at_original_vertex values coordinates embedded
      orbit cut apart time interior known original).1 off
    exact .inr (candidate.not_contains_of_winding_zero atLeastThree children.1 reference referenceOff four
      (coordinates (values original)) off zero)

/-- An interior complementary-arc ear occurs as an accepted row of the original retained search bank.

The same original orbit retains the tip and both ordinary neighbors.
Represented parent vertices reuse the child's actual outside evidence;
vertices interior to the other arc have child winding zero and miss the
closed ear. The parent bank supplies the unchanged accepted payload.
-/
theorem selected_of_arcFrom (values : Vec (Fin vertexCount) (size + 1))
    (coordinates : Fin vertexCount → Canonical)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size) (fun index => coordinates (values index)))
    (prepared : Filling.Prepared coordinates values)
    (orbit : (Successor.bijection (Nat.zero_lt_succ size)).Orbit base) (cut : Fin orbit.labels.length)
    (apart : ∀ (edge : Fin (size + 1)) (edgeTime chordTime : Fraction.Rational),
      (0 ≤ edgeTime ∧ edgeTime ≤ 1) → (0 < chordTime ∧ chordTime < 1) →
        Boundary.point (Nat.zero_lt_succ size) (fun index => coordinates (values index)) edge edgeTime ≠
          line (coordinates (values base))
            (coordinates (values (orbit.get cut)) - coordinates (values base)) chordTime)
    (time : Fraction.Rational) (interior : 0 < time ∧ time < 1)
    (known : ((Stokes.VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate
        (line (coordinates (values base))
          (coordinates (values (orbit.get cut)) - coordinates (values base)) time))
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (tip : Fin (orbit.labels.length - cut.val + 1))
    (tipPositive : 0 < tip.val) (tipBefore : tip.val < orbit.labels.length - cut.val)
    (candidate : Candidate coordinates (Stokes.VertexWord.arcFrom (Nat.zero_lt_succ size) values orbit cut) tip) :
    ∃ selected : Filling.Selected prepared,
      selected.1 = Stokes.VertexWord.arcPosition (Nat.zero_lt_succ size) orbit orbit.labels.length rfl
        ⟨cut.val + tip.val, (Nat.add_lt_add_left tip.isLt cut.val).trans_eq
          ((Nat.add_assoc cut.val (orbit.labels.length - cut.val) 1).symm.trans
            (congrArg (· + 1) (Nat.add_sub_of_le (Nat.le_of_lt cut.isLt))))⟩ := by
  let positive := Nat.zero_lt_succ size
  let toPosition (index : Fin (cut.val + 1)) : Fin (size + 1) :=
    orbit.get ⟨index.val, Nat.lt_of_lt_of_le index.isLt (Nat.succ_le_of_lt cut.isLt)⟩
  let fromPosition (index : Fin (orbit.labels.length - cut.val + 1)) : Fin (size + 1) :=
    Stokes.VertexWord.arcPosition positive orbit orbit.labels.length rfl ⟨cut.val + index.val,
      arcPosition_bound (Nat.le_of_lt cut.isLt) index.isLt⟩
  let fromWord := Stokes.VertexWord.arcFrom positive values orbit cut
  let originalTip := fromPosition tip
  have neighbors := Stokes.VertexWord.arcFrom_neighbors positive values orbit cut tip tipPositive tipBefore
  have first := candidate.corner.first_eq.trans (congrArg coordinates neighbors.1)
  have second := candidate.corner.second_eq.trans
    (congrArg coordinates (Stokes.VertexWord.arcFrom_apply positive values orbit cut tip))
  have third := candidate.corner.third_eq.trans (congrArg coordinates neighbors.2)
  have children := Boundary.Embedded.arcs positive coordinates values embedded orbit cut apart
  obtain ⟨_, ⟨reference, referenceOff, four⟩⟩ :=
    Coordinate.vertexWordSum_arcs_positive values coordinates embedded orbit cut apart time interior known
  have atLeastThree : 3 ≤ orbit.labels.length - cut.val + 1 :=
    Nat.succ_le_succ (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt tipPositive tipBefore))
  apply selected_of_subword candidate positive embedded prepared originalTip first second third
  intro original
  have represented (index : Fin (orbit.labels.length - cut.val + 1)) (reading : fromPosition index = original) :
      ∃ index, coordinates (fromWord index) = coordinates (values original) :=
    ⟨index, (congrArg coordinates (Stokes.VertexWord.arcFrom_apply positive values orbit cut index)).trans
      (congrArg (fun index => coordinates (values index)) reading)⟩
  rcases Stokes.VertexWord.arc_positions_cover positive orbit cut original with toMember | fromMember
  · obtain ⟨index, reading⟩ := toMember
    change toPosition index = original at reading
    by_cases atBase : index.val = 0
    · have indexZero : index = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext atBase
      have lastIndex : (⟨cut.val + (orbit.labels.length - cut.val),
          arcPosition_bound (Nat.le_of_lt cut.isLt) (Nat.lt_succ_self _)⟩ :
          Fin (orbit.labels.length + 1)) = Fin.last orbit.labels.length :=
        Fin.ext (Subtraction.add_sub_of_le (Nat.le_of_lt cut.isLt))
      have finish : fromPosition (Fin.last (orbit.labels.length - cut.val)) = base :=
        (congrArg (Stokes.VertexWord.arcPosition positive orbit orbit.labels.length rfl) lastIndex).trans
          (Stokes.VertexWord.arcPosition_last positive orbit)
      exact .inl (represented (Fin.last (orbit.labels.length - cut.val))
        (finish.trans (orbit.first.symm.trans ((congrArg toPosition indexZero).symm.trans reading))))
    by_cases atCut : index.val = cut.val
    · have indexLast : index = Fin.last cut.val := Fin.ext atCut
      have start : fromPosition ⟨0, Nat.zero_lt_succ _⟩ = toPosition (Fin.last cut.val) :=
        Stokes.VertexWord.arcPosition_before positive orbit _ cut.isLt
      exact .inl (represented ⟨0, Nat.zero_lt_succ _⟩
        (start.trans ((congrArg toPosition indexLast).symm.trans reading)))
    have outside (other : Fin (orbit.labels.length - cut.val + 1)) : fromPosition other ≠ original := by
      intro same
      have contact := Stokes.VertexWord.arc_positions_meeting positive orbit cut index other
        (reading.trans same.symm)
      rcases contact with atCutEndpoint | atBaseEndpoint
      · exact atCut atCutEndpoint.1
      · exact atBase atBaseEndpoint.1
    have off := Boundary.Embedded.vertex_off_arcFrom positive coordinates values embedded orbit cut apart
      original outside
    have zero := (Coordinate.vertexWordSum_arcs_zero_at_original_vertex values coordinates embedded
      orbit cut apart time interior known original).2 off
    exact .inr (candidate.not_contains_of_winding_zero atLeastThree children.2 reference referenceOff four
      (coordinates (values original)) off zero)
  · obtain ⟨index, reading⟩ := fromMember
    exact .inl (represented index reading)

end Purelib.Geometry.Rational.Polygon.Ear.Candidate
