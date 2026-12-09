module

public import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Arcs
public import Purelib.Geometry.Rational.Polygon.Boundary.Arc
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets.Local
import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets.Exterior
import Purelib.Polynomial.Winding.Polygon.Coordinate.Homotopy
import Purelib.Polynomial.Winding.Polygon.Coordinate.Ray.Word
import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets
import Purelib.Polynomial.Winding.Polygon.Erase
import Purelib.Geometry.Rational.Polygon.Boundary.Separation
import Purelib.Geometry.Rational.Polygon.Boundary.Offsets
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Tactic.Ring

/-! # Positive query references on complementary retained boundary arcs -/

public section

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon
open Purelib.Topology.Polygon.Stokes
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Winding.Polygon.Basic (edgeSum_eq_cyclicSum edgeSum_arcs)

variable {vertexCount size : Nat} {base : Fin (size + 1)}

/-- An excluded original chord with winding four gives positive references for both retained arc words.

One paid query left of the complementary closing edge keeps the parent's
winding four. It reads that child's left side and the first child's
right side. Exact boundary accounting and their two possible oriented
side pairs force positive orientation for both. Each child's own retained
left offset then supplies its off-boundary winding-four reference.
-/
theorem vertexWordSum_arcs_positive (values : Vec (Fin vertexCount) (size + 1))
    (coordinates : Fin vertexCount → Canonical)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size) (fun index => coordinates (values index)))
    (orbit : (Successor.bijection (Nat.zero_lt_succ size)).Orbit base) (cut : Fin orbit.labels.length)
    (apart : ∀ (edge : Fin (size + 1)) (edgeTime chordTime : Fraction.Rational),
      (0 ≤ edgeTime ∧ edgeTime ≤ 1) → (0 < chordTime ∧ chordTime < 1) →
        Boundary.point (Nat.zero_lt_succ size) (fun index => coordinates (values index)) edge edgeTime ≠
          line (coordinates (values base))
            (coordinates (values (orbit.get cut)) - coordinates (values base)) chordTime)
    (time : Fraction.Rational) (interior : 0 < time ∧ time < 1)
    (known : ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate
        (line (coordinates (values base))
          (coordinates (values (orbit.get cut)) - coordinates (values base)) time))
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4) :
    (∃ query : Canonical,
      (∀ (edge : Fin (cut.val + 1)) (parameter : Fraction.Rational),
        (0 ≤ parameter ∧ parameter ≤ 1) → Boundary.point (Nat.zero_lt_succ cut.val)
          (fun index => coordinates (VertexWord.arcTo (Nat.zero_lt_succ size) values orbit cut index))
          edge parameter ≠ query) ∧
      ((VertexWord.boundary (VertexWord.arcTo (Nat.zero_lt_succ size) values orbit cut)).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate query)
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4) ∧
    (∃ query : Canonical,
      (∀ (edge : Fin (orbit.labels.length - cut.val + 1)) (parameter : Fraction.Rational),
        (0 ≤ parameter ∧ parameter ≤ 1) → Boundary.point (Nat.zero_lt_succ (orbit.labels.length - cut.val))
          (fun index => coordinates (VertexWord.arcFrom (Nat.zero_lt_succ size) values orbit cut index))
          edge parameter ≠ query) ∧
      ((VertexWord.boundary (VertexWord.arcFrom (Nat.zero_lt_succ size) values orbit cut)).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate query)
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4) := by
  let positive := Nat.zero_lt_succ size
  let original := fun index => coordinates (values index)
  let toWord := VertexWord.arcTo positive values orbit cut
  let fromWord := VertexWord.arcFrom positive values orbit cut
  let toPositive := Nat.zero_lt_succ cut.val
  let fromPositive := Nat.zero_lt_succ (orbit.labels.length - cut.val)
  let toCoordinates := fun index => coordinates (toWord index)
  let fromCoordinates := fun index => coordinates (fromWord index)
  let toEdge := Fin.last cut.val
  let fromEdge := Fin.last (orbit.labels.length - cut.val)
  let start := original base
  let finish := original (orbit.get cut)
  let center := line start (finish - start) time
  let parentTotal (query : Canonical) : Int := ((VertexWord.boundary values).map fun edge =>
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
  let toTotal (query : Canonical) : Int := ((VertexWord.boundary toWord).map fun edge =>
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
  let fromTotal (query : Canonical) : Int := ((VertexWord.boundary fromWord).map fun edge =>
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
  have children := Boundary.Embedded.arcs positive coordinates values embedded orbit cut apart
  have toEmbedded : Boundary.Embedded toPositive toCoordinates := children.1
  have fromEmbedded : Boundary.Embedded fromPositive fromCoordinates := children.2
  have fromPoint (parameter : Fraction.Rational) :
      Boundary.point fromPositive fromCoordinates fromEdge parameter = line start (finish - start) parameter :=
    Boundary.point_arcFrom_last positive coordinates values orbit cut parameter
  have toPoint (parameter : Fraction.Rational) :
      Boundary.point toPositive toCoordinates toEdge parameter = line finish (start - finish) parameter :=
    Boundary.point_arcTo_last positive coordinates values orbit cut parameter
  have fromStart : fromCoordinates fromEdge = start :=
    (Boundary.point_zero fromPositive fromCoordinates fromEdge).symm.trans
      ((fromPoint 0).trans (line_zero _ _))
  have fromFinish : fromCoordinates (Successor.cyclicSuccessor fromPositive fromEdge) = finish :=
    (Boundary.point_one fromPositive fromCoordinates fromEdge).symm.trans
      ((fromPoint 1).trans (line_one _ _))
  have toStart : toCoordinates toEdge = finish :=
    (Boundary.point_zero toPositive toCoordinates toEdge).symm.trans
      ((toPoint 0).trans (line_zero _ _))
  have toFinish : toCoordinates (Successor.cyclicSuccessor toPositive toEdge) = start :=
    (Boundary.point_one toPositive toCoordinates toEdge).symm.trans
      ((toPoint 1).trans (line_one _ _))
  have complement : 0 < 1 - time ∧ 1 - time < 1 :=
    ⟨Arithmetic.sub_pos_direct interior.2,
      (Arithmetic.sub_lt_sub_left_direct interior.1 1).trans_eq (by ring1)⟩
  have fromCenter : Boundary.point fromPositive fromCoordinates fromEdge time = center := fromPoint time
  have toCenter : Boundary.point toPositive toCoordinates toEdge (1 - time) = center :=
    (toPoint (1 - time)).trans (Segment.line_reverse start finish time)
  let parentClearance := Boundary.clearance positive original center
    (fun edge parameter unit => apart edge parameter time unit interior)
  let toClearance := toEmbedded.edgeClearance toEdge (1 - time) complement
  let fromClearance := fromEmbedded.edgeClearance fromEdge time interior
  let allowance := min parentClearance.val (min toClearance.val fromClearance.val)
  have allowancePositive : 0 < allowance := Basic.lt_min parentClearance.property.1
    (Basic.lt_min toClearance.property.1 fromClearance.property.1)
  have nonzero : finish - start ≠ 0 := by
    intro zero
    apply fromEmbedded.edge_nonzero fromEdge
    exact (congrArg₂ (fun last first : Canonical => last - first) fromFinish fromStart).trans zero
  let pair := Segment.crossingQueries start finish time allowance nonzero interior allowancePositive
  let query := pair.val.2
  have queryClose : Norm.Basic.normSq (query - center) < allowance := pair.property.2.2.2.2
  have parentClose : Norm.Basic.normSq (query - center) < parentClearance.val :=
    queryClose.trans_le (Basic.min_le_left _ _)
  have toClose : Norm.Basic.normSq
      (query - Boundary.point toPositive toCoordinates toEdge (1 - time)) < toClearance.val := by
    apply Eq.mpr (congrArg (fun point => Norm.Basic.normSq (query - point) < toClearance.val) toCenter)
    exact queryClose.trans_le ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _))
  have fromClose : Norm.Basic.normSq
      (query - Boundary.point fromPositive fromCoordinates fromEdge time) < fromClearance.val := by
    apply Eq.mpr (congrArg (fun point => Norm.Basic.normSq (query - point) < fromClearance.val) fromCenter)
    exact queryClose.trans_le ((Basic.min_le_right _ _).trans (Basic.min_le_right _ _))
  have fromSide : 0 < Triangle.determinant (fromCoordinates fromEdge)
      (fromCoordinates (Successor.cyclicSuccessor fromPositive fromEdge)) query := by
    rewrite [fromStart, fromFinish]
    exact pair.property.2.2.1
  have toSide : Triangle.determinant (toCoordinates toEdge)
      (toCoordinates (Successor.cyclicSuccessor toPositive toEdge)) query < 0 := by
    rewrite [toStart, toFinish]
    have positive : 0 < Triangle.determinant start finish query := pair.property.2.2.1
    have reverse : Triangle.determinant finish start query = -Triangle.determinant start finish query := by
      unfold Triangle.determinant
      ring1
    rewrite [reverse]
    simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct positive
  let toBank := toEmbedded.cornerDirections
  let fromBank := fromEmbedded.cornerDirections
  obtain ⟨toAllowance, toAllowancePositive, toSeparated⟩ := toEmbedded.exists_nonneighbor_bound
  obtain ⟨fromAllowance, fromAllowancePositive, fromSeparated⟩ := fromEmbedded.exists_nonneighbor_bound
  let toWidth := Collar.widthRequest toPositive toCoordinates (fun index => (toBank.get index).val) toAllowance
  let fromWidth := Collar.widthRequest fromPositive fromCoordinates
    (fun index => (fromBank.get index).val) fromAllowance
  have toWidthPositive : 0 < toWidth := Collar.widthRequest_positive toPositive toCoordinates
    (fun index => (toBank.get index).val) toAllowancePositive
    (Boundary.directions_forward (fun index => toBank.get index))
  have fromWidthPositive : 0 < fromWidth := Collar.widthRequest_positive fromPositive fromCoordinates
    (fun index => (fromBank.get index).val) fromAllowancePositive
    (Boundary.directions_forward (fun index => fromBank.get index))
  let toRight := Collar.point (toCoordinates toEdge) (toBank.get toEdge).val toWidth
  let toLeft := Collar.point (toCoordinates toEdge) (-(toBank.get toEdge).val) toWidth
  let fromRight := Collar.point (fromCoordinates fromEdge) (fromBank.get fromEdge).val fromWidth
  let fromLeft := Collar.point (fromCoordinates fromEdge) (-(fromBank.get fromEdge).val) fromWidth
  have toReading (point : Canonical) := edgeSum_eq_cyclicSum (Translated.translatedCoordinate point)
    coordinates toPositive toWord
  have fromReading (point : Canonical) := edgeSum_eq_cyclicSum (Translated.translatedCoordinate point)
    coordinates fromPositive fromWord
  have toLocal := cyclicSum_eq_offset_sides_of_nearby toPositive toCoordinates
    (fun index => toBank.get index) toAllowance toAllowancePositive toSeparated toEdge (1 - time)
    ⟨complement.1.1, complement.2.1⟩ toClearance query toClose
  have fromLocal := cyclicSum_eq_offset_sides_of_nearby fromPositive fromCoordinates
    (fun index => fromBank.get index) fromAllowance fromAllowancePositive fromSeparated fromEdge time
    ⟨interior.1.1, interior.2.1⟩ fromClearance query fromClose
  have toQuery : toTotal query = toTotal toRight :=
    (toReading query).trans ((toLocal.1 toSide).trans (toReading toRight).symm)
  have fromQuery : fromTotal query = fromTotal fromLeft :=
    (fromReading query).trans ((fromLocal.2 fromSide).trans (fromReading fromLeft).symm)
  have parentReading (point : Canonical) := edgeSum_eq_cyclicSum (Translated.translatedCoordinate point)
    coordinates positive values
  have parentFour : parentTotal query = 4 := (parentReading query).trans
    ((cyclicSum_eq_of_nearby positive original center query parentClearance parentClose).trans
      ((parentReading center).symm.trans known))
  have accounting := edgeSum_arcs (Translated.translatedCoordinate query) coordinates positive values orbit cut
  have sumFour : toTotal toRight + fromTotal fromLeft = 4 :=
    (accounting.trans (congrArg₂ (fun first last : Int => first + last) toQuery fromQuery)).symm.trans parentFour
  have toPair := vertexWordSum_offset_side_pairs toWord coordinates toEmbedded (fun index => toBank.get index)
    toAllowance toAllowancePositive toSeparated toWidthPositive (Basic.le_refl _) toEdge
  have fromPair := vertexWordSum_offset_side_pairs fromWord coordinates fromEmbedded
    (fun index => fromBank.get index) fromAllowance fromAllowancePositive fromSeparated
    fromWidthPositive (Basic.le_refl _) fromEdge
  change (toTotal toRight = 0 ∧ toTotal toLeft = 4) ∨
    (toTotal toRight = -4 ∧ toTotal toLeft = 0) at toPair
  change (fromTotal fromRight = 0 ∧ fromTotal fromLeft = 4) ∨
    (fromTotal fromRight = -4 ∧ fromTotal fromLeft = 0) at fromPair
  have positivePairs : (toTotal toRight = 0 ∧ toTotal toLeft = 4) ∧
      (fromTotal fromRight = 0 ∧ fromTotal fromLeft = 4) := by
    rcases toPair with toPositivePair | toNegativePair
    · rcases fromPair with fromPositivePair | fromNegativePair
      · exact ⟨toPositivePair, fromPositivePair⟩
      · rewrite [toPositivePair.1, fromNegativePair.2] at sumFour
        exact ((by decide : (0 + 0 : Int) ≠ 4) sumFour).elim
    · rcases fromPair with fromPositivePair | fromNegativePair
      · rewrite [toNegativePair.1, fromPositivePair.2] at sumFour
        exact ((by decide : (-4 + 4 : Int) ≠ 4) sumFour).elim
      · rewrite [toNegativePair.1, fromNegativePair.2] at sumFour
        exact ((by decide : (-4 + 0 : Int) ≠ 4) sumFour).elim
  refine ⟨⟨toLeft, ?_, positivePairs.1.2⟩, ⟨fromLeft, ?_, positivePairs.2.2⟩⟩
  · intro edge parameter unit
    have clear := Boundary.offset_width_chord_disjoint (fun index => toBank.get index)
      toAllowance toAllowancePositive toSeparated toWidthPositive toWidthPositive
      (Basic.le_refl _) (Basic.le_refl _) toEdge edge parameter 0 unit (by decide)
    simpa only [line_zero] using clear.2
  · intro edge parameter unit
    have clear := Boundary.offset_width_chord_disjoint (fun index => fromBank.get index)
      fromAllowance fromAllowancePositive fromSeparated fromWidthPositive fromWidthPositive
      (Basic.le_refl _) (Basic.le_refl _) fromEdge edge parameter 0 unit (by decide)
    simpa only [line_zero] using clear.2

/-- An original vertex off a retained positive child arc has zero winding on that child.

The original chord's positive interior point fixes both child
orientations. A paid parent right offset near the original vertex has
parent winding zero. Its two nonnegative child windings therefore both
vanish, and the target child's retained clearance transports that zero
back to the same original vertex.
-/
theorem vertexWordSum_arcs_zero_at_original_vertex (values : Vec (Fin vertexCount) (size + 1))
    (coordinates : Fin vertexCount → Canonical)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size) (fun index => coordinates (values index)))
    (orbit : (Successor.bijection (Nat.zero_lt_succ size)).Orbit base) (cut : Fin orbit.labels.length)
    (apart : ∀ (edge : Fin (size + 1)) (edgeTime chordTime : Fraction.Rational),
      (0 ≤ edgeTime ∧ edgeTime ≤ 1) → (0 < chordTime ∧ chordTime < 1) →
        Boundary.point (Nat.zero_lt_succ size) (fun index => coordinates (values index)) edge edgeTime ≠
          line (coordinates (values base))
            (coordinates (values (orbit.get cut)) - coordinates (values base)) chordTime)
    (time : Fraction.Rational) (interior : 0 < time ∧ time < 1)
    (known : ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate
        (line (coordinates (values base))
          (coordinates (values (orbit.get cut)) - coordinates (values base)) time))
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (vertex : Fin (size + 1)) :
    ((∀ (edge : Fin (cut.val + 1)) (parameter : Fraction.Rational),
      (0 ≤ parameter ∧ parameter ≤ 1) → Boundary.point (Nat.zero_lt_succ cut.val)
        (fun index => coordinates (VertexWord.arcTo (Nat.zero_lt_succ size) values orbit cut index))
        edge parameter ≠ coordinates (values vertex)) →
      ((VertexWord.boundary (VertexWord.arcTo (Nat.zero_lt_succ size) values orbit cut)).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate (coordinates (values vertex)))
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0) ∧
    ((∀ (edge : Fin (orbit.labels.length - cut.val + 1)) (parameter : Fraction.Rational),
      (0 ≤ parameter ∧ parameter ≤ 1) →
        Boundary.point (Nat.zero_lt_succ (orbit.labels.length - cut.val))
          (fun index => coordinates (VertexWord.arcFrom (Nat.zero_lt_succ size) values orbit cut index))
          edge parameter ≠ coordinates (values vertex)) →
      ((VertexWord.boundary (VertexWord.arcFrom (Nat.zero_lt_succ size) values orbit cut)).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate (coordinates (values vertex)))
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0) := by
  let positive := Nat.zero_lt_succ size
  let original := fun index => coordinates (values index)
  let toWord := VertexWord.arcTo positive values orbit cut
  let fromWord := VertexWord.arcFrom positive values orbit cut
  let start := original base
  let finish := original (orbit.get cut)
  let center := line start (finish - start) time
  let vertexPoint := original vertex
  let total := fun {count : Nat} (word : Vec (Fin vertexCount) (count + 1)) (query : Canonical) =>
    ((VertexWord.boundary word).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
  let offWord := fun {count : Nat} (word : Vec (Fin vertexCount) (count + 1)) (query : Canonical) =>
    ∀ (edge : Fin (count + 1)) (parameter : Fraction.Rational),
      (0 ≤ parameter ∧ parameter ≤ 1) → Boundary.point (Nat.zero_lt_succ count)
        (fun index => coordinates (word index)) edge parameter ≠ query
  let chordOff := fun query : Canonical => ∀ parameter : Fraction.Rational,
    (0 ≤ parameter ∧ parameter ≤ 1) → line start (finish - start) parameter ≠ query
  change (offWord toWord vertexPoint → total toWord vertexPoint = 0) ∧
    (offWord fromWord vertexPoint → total fromWord vertexPoint = 0)
  have centerOff : offWord values center := fun edge parameter unit => apart edge parameter time unit interior
  have children := Boundary.Embedded.arcs positive coordinates values embedded orbit cut apart
  obtain ⟨⟨toReference, toReferenceOff, toKnown⟩, ⟨fromReference, fromReferenceOff, fromKnown⟩⟩ :=
    vertexWordSum_arcs_positive values coordinates embedded orbit cut apart time interior known
  have classify {count : Nat} (word : Vec (Fin vertexCount) (count + 1))
      (childEmbedded : Boundary.Embedded (Nat.zero_lt_succ count) (fun index => coordinates (word index)))
      (reference : Canonical) (referenceOff : offWord word reference) (four : total word reference = 4) :
      ∀ query : Canonical, offWord word query → total word query = 0 ∨ total word query = 4 := by
    let bank := childEmbedded.cornerDirections
    obtain ⟨allowance, allowancePositive, separated⟩ := childEmbedded.exists_nonneighbor_bound
    intro query off
    exact vertexWordSum_query_eq_zero_or_four word coordinates childEmbedded (fun index => bank.get index)
      allowance allowancePositive separated reference referenceOff four query off
  have toClassify := classify toWord children.1 toReference toReferenceOff toKnown
  have fromClassify := classify fromWord children.2 fromReference fromReferenceOff fromKnown
  have bothZero (query : Canonical) (parentOff : offWord values query) (chord : chordOff query)
      (parentZero : total values query = 0) : total toWord query = 0 ∧ total fromWord query = 0 := by
    have off := Boundary.off_arcs positive coordinates values orbit cut query parentOff chord
    have accounting := edgeSum_arcs (Translated.translatedCoordinate query) coordinates positive values orbit cut
    have sumZero : total toWord query + total fromWord query = 0 := accounting.symm.trans parentZero
    rcases toClassify query off.1 with toZero | toFour
    · rcases fromClassify query off.2 with fromZero | fromFour
      · exact ⟨toZero, fromZero⟩
      · rewrite [toZero, fromFour] at sumZero
        exact ((by decide : (0 + 4 : Int) ≠ 0) sumZero).elim
    · rcases fromClassify query off.2 with fromZero | fromFour
      · rewrite [toFour, fromZero] at sumZero
        exact ((by decide : (4 + 0 : Int) ≠ 0) sumZero).elim
      · rewrite [toFour, fromFour] at sumZero
        exact ((by decide : (4 + 4 : Int) ≠ 0) sumZero).elim
  let parentBank := embedded.cornerDirections
  obtain ⟨parentAllowance, parentAllowancePositive, parentSeparated⟩ := embedded.exists_nonneighbor_bound
  let parentWidth := Collar.widthRequest positive original (fun index => (parentBank.get index).val) parentAllowance
  have parentWidthPositive : 0 < parentWidth := Collar.widthRequest_positive positive original
    (fun index => (parentBank.get index).val) parentAllowancePositive
    (Boundary.directions_forward (fun index => parentBank.get index))
  have parentPair := vertexWordSum_positive_side_pair values coordinates embedded
    (fun index => parentBank.get index) parentAllowance parentAllowancePositive parentSeparated
    center centerOff known vertex
  have zeroAtVertex {count : Nat} (word : Vec (Fin vertexCount) (count + 1))
      (off : offWord word vertexPoint)
      (closing : ∀ query, offWord word query → chordOff query)
      (zero : ∀ query, offWord values query → chordOff query →
        total values query = 0 → total word query = 0) : total word vertexPoint = 0 := by
    let prepared := Boundary.clearance (Nat.zero_lt_succ count)
      (fun index => coordinates (word index)) vertexPoint off
    let width := min parentWidth (Collar.displacementRequest (parentBank.get vertex).val prepared.val)
    have widthPositive : 0 < width := Basic.lt_min parentWidthPositive
      (Collar.displacementRequest_positive (parentBank.get vertex).val prepared.property.1)
    have paid : width ≤ parentWidth := Basic.min_le_left _ _
    let query := Collar.point vertexPoint (parentBank.get vertex).val width
    have close : Norm.Basic.normSq (query - vertexPoint) < prepared.val :=
      Collar.point_close vertexPoint (parentBank.get vertex).val widthPositive (Basic.min_le_right _ _)
    have childOff : offWord word query := by
      intro edge parameter unit same
      have lower := prepared.property.2 edge parameter unit rfl
      exact close.2 (lower.trans_eq (congrArg (fun point => Norm.Basic.normSq (point - vertexPoint)) same))
    have parentOff : offWord values query := by
      intro edge parameter unit
      have clear := Boundary.offset_width_chord_disjoint (fun index => parentBank.get index)
        parentAllowance parentAllowancePositive parentSeparated widthPositive widthPositive paid paid
        vertex edge parameter 0 unit (by decide)
      simpa only [line_zero] using clear.1
    have compared := vertexWordSum_offset_widths_eq values coordinates (fun index => parentBank.get index)
      parentAllowance parentAllowancePositive parentSeparated parentWidthPositive widthPositive
      (Basic.le_refl _) paid vertex
    have parentZero : total values query = 0 := compared.1.trans parentPair.1
    have childZero := zero query parentOff (closing query childOff) parentZero
    have nearby := vertexWordSum_eq_of_nearby word coordinates vertexPoint query prepared close
    exact nearby.symm.trans childZero
  have toClosing (query : Canonical) (off : offWord toWord query) : chordOff query := by
    intro parameter unit meeting
    have complement : 0 ≤ 1 - parameter ∧ 1 - parameter ≤ 1 :=
      ⟨Arithmetic.sub_nonneg_direct unit.2,
        (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
    exact off (Fin.last cut.val) (1 - parameter) complement
      ((Boundary.point_arcTo_last positive coordinates values orbit cut (1 - parameter)).trans
        ((Segment.line_reverse start finish parameter).trans meeting))
  have fromClosing (query : Canonical) (off : offWord fromWord query) : chordOff query := by
    intro parameter unit meeting
    exact off (Fin.last (orbit.labels.length - cut.val)) parameter unit
      ((Boundary.point_arcFrom_last positive coordinates values orbit cut parameter).trans meeting)
  constructor
  · intro off
    apply zeroAtVertex toWord off toClosing
    intro query parentOff chord parentZero
    exact (bothZero query parentOff chord parentZero).1
  · intro off
    apply zeroAtVertex fromWord off fromClosing
    intro query parentOff chord parentZero
    exact (bothZero query parentOff chord parentZero).2

end Purelib.Polynomial.Winding.Polygon.Coordinate
