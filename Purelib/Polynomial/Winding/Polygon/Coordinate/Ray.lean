module

public import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets.Exterior
public import Purelib.Geometry.Rational.Polygon.Boundary.Ray
public import Purelib.Geometry.Rational.Affine.ReciprocalRadial
import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets.Local
import Purelib.Polynomial.Winding.Polygon.Coordinate.HalfPlane
import Purelib.Geometry.Rational.Polygon.Boundary.Ray.FirstHit
import Purelib.Geometry.Rational.Polygon.Boundary.Ray.Approach
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-! # Winding classification by the first finite ray intersection -/

public section

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear

/-- A unit-real ray missing the complete boundary forces zero winding at its off-boundary source.

The same ray reaches a point to the right of every original vertex.
Its whole intervening segment misses every original edge, so winding
transport identifies the source reading with that far zero reading.
No embedding or orientation assumption is needed.
-/
theorem cyclicSum_eq_zero_of_no_positive_ray_hit {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (query direction : Canonical) (realOne : direction.re = 1)
    (off : ∀ (edge : Fin count) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point positive coordinates edge time ≠ query)
    (noPositive : ∀ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → 0 < rayTime →
        Boundary.point positive coordinates edge sourceTime ≠ line query direction rayTime) :
    (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum = 0 := by
  let farTime := Boundary.rayTime coordinates query
  let far := line query direction farTime
  have farRead : far.re =
      (line query (Boundary.rayDirection coordinates query) farTime).re := by
    change query.re + (farTime * direction.re - 0 * direction.im) =
      query.re + (farTime * (Boundary.rayDirection coordinates query).re -
        0 * (Boundary.rayDirection coordinates query).im)
    rewrite [realOne, Boundary.rayDirection_re]
    ring1
  have zero := cyclicSum_eq_zero_of_real_lt positive coordinates far (fun vertex =>
    (Boundary.rayTime_right coordinates query vertex).trans_eq farRead.symm)
  have compared := pathSum_eq_of_query_segment (PathEndpoints.cyclic_indices positive)
    coordinates query far (by
      intro edge _member sourceTime queryTime sourceUnit queryUnit
      exact Boundary.segment_disjoint_of_no_positive_hit positive coordinates query direction
        (Boundary.rayTime_pos coordinates query) off noPositive edge sourceTime queryTime sourceUnit queryUnit)
  rewrite [map_ofFn, map_ofFn] at compared
  exact compared.symm.trans zero

/-- Nonzero winding supplies an attained first positive interior meeting on a vertex-avoiding unit-real ray.

The original finite intersection scanner retains its selected bounded
edge, exact edge parameter and least positive ray parameter. The missing
alternative is excluded by winding transport, without a supplied Jordan,
embedding, side-direction or filling certificate.
-/
theorem cyclicSum_nonzero_first_ray_hit {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (query direction : Canonical) (realOne : direction.re = 1)
    (off : ∀ (edge : Fin count) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point positive coordinates edge time ≠ query)
    (vertexApart : ∀ vertex, Triangle.determinant query (query + direction) (coordinates vertex) ≠ 0)
    (nonzero : (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum ≠ 0) :
    ∃ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
      (0 < sourceTime ∧ sourceTime < 1) ∧ 0 < rayTime ∧
        Boundary.point positive coordinates edge sourceTime = line query direction rayTime ∧
        ∀ (other : Fin count) (otherSource otherRay : Fraction.Rational),
          (0 ≤ otherSource ∧ otherSource ≤ 1) → 0 < otherRay → otherRay < rayTime →
            Boundary.point positive coordinates other otherSource ≠ line query direction otherRay := by
  rcases Boundary.first_positive_ray_hit positive coordinates query direction realOne vertexApart with
    missing | meeting
  · exact (nonzero (cyclicSum_eq_zero_of_no_positive_ray_hit positive coordinates query direction
      realOne off missing)).elim
  · exact meeting

/-- Nonzero winding constructs the original vertex-avoiding ray and its first positive boundary meeting internally.

Boundary apartness supplies vertex apartness at the original zero edge
clock. The same finite coordinate bank then determines both the ray and
its attained first intersection, retaining every original edge label.
-/
theorem cyclicSum_nonzero_first_hit {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (query : Canonical)
    (off : ∀ (edge : Fin count) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point positive coordinates edge time ≠ query)
    (nonzero : (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum ≠ 0) :
    ∃ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
      (0 < sourceTime ∧ sourceTime < 1) ∧ 0 < rayTime ∧
        Boundary.point positive coordinates edge sourceTime =
          line query (Boundary.rayDirection coordinates query) rayTime ∧
        ∀ (other : Fin count) (otherSource otherRay : Fraction.Rational),
          (0 ≤ otherSource ∧ otherSource ≤ 1) → 0 < otherRay → otherRay < rayTime →
            Boundary.point positive coordinates other otherSource ≠
              line query (Boundary.rayDirection coordinates query) otherRay := by
  have apart (vertex : Fin count) : coordinates vertex ≠ query := by
    intro same
    exact off vertex 0 (by constructor <;> decide)
      ((Boundary.point_zero positive coordinates vertex).trans same)
  exact cyclicSum_nonzero_first_ray_hit positive coordinates query
    (Boundary.rayDirection coordinates query) (Boundary.rayDirection_re coordinates query) off
    (Boundary.rayDirection_determinant_ne_zero coordinates query apart) nonzero

/-- Nonzero winding supplies a positive original edge meeting on every unit-real ray.

The boundary scanner retains either a positive collinear vertex or a
strict crossing with an actual original edge. Winding transport excludes
the missing alternative, including directions through boundary vertices.
-/
theorem cyclicSum_nonzero_ray_intersection {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (query direction : Canonical) (realOne : direction.re = 1)
    (off : ∀ (edge : Fin count) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point positive coordinates edge time ≠ query)
    (nonzero : (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum ≠ 0) :
    ∃ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) ∧ 0 < rayTime ∧
        Boundary.point positive coordinates edge sourceTime = line query direction rayTime := by
  rcases Boundary.positive_ray_hit_cases positive coordinates query direction realOne with missing | meeting
  · exact (nonzero (cyclicSum_eq_zero_of_no_positive_ray_hit positive coordinates query direction
      realOne off missing)).elim
  · exact meeting

/-- A nonzero origin winding covers every positive unit-real ray by the original finite and reciprocal fans.

The attained boundary meeting supplies its original bounded edge and edge
clock. Its positive ray parameter determines a unit finite radial clock
before that meeting, or a unit true-reciprocal radial clock after it.
Both branches retain the same two original boundary vertices.
-/
theorem cyclicSum_nonzero_ray_cover {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (direction : Canonical) (realOne : direction.re = 1)
    (off : ∀ (edge : Fin count) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point positive coordinates edge time ≠ 0)
    (nonzero : (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate 0)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum ≠ 0)
    (time : Fraction.Rational) (timeNonnegative : 0 ≤ time) :
    ∃ (edge : Fin count) (edgeTime radial : Fraction.Rational),
      (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧ (0 ≤ radial ∧ radial ≤ 1) ∧
        (Triangle.point 0 (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))
            radial edgeTime = line 0 direction time ∨
          ReciprocalRadial.point (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))
            ⟨radial, edgeTime⟩ = (line 0 direction time)⁻¹) := by
  have directionNonzero : direction ≠ 0 := by
    intro zero
    have impossible : (0 : Fraction.Rational) = 1 :=
      (congrArg (fun value : Canonical => value.re) zero).symm.trans realOne
    exact (by decide : (0 : Fraction.Rational) ≠ 1) impossible
  obtain ⟨edge, edgeTime, hitTime, edgeUnit, hitPositive, meeting⟩ :=
    cyclicSum_nonzero_ray_intersection positive coordinates 0 direction realOne off nonzero
  have sourceRead : ReciprocalRadial.source (coordinates edge)
      (coordinates (Successor.cyclicSuccessor positive edge)) edgeTime = line 0 direction hitTime :=
    (ReciprocalRadial.source_eq_line _ _ _).trans meeting
  obtain ⟨radial, radialUnit, edgeUnit, finite | inverse⟩ :=
    ReciprocalRadial.cover_ray (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))
      direction directionNonzero edgeUnit hitPositive timeNonnegative sourceRead
  · exact ⟨edge, edgeTime, radial, edgeUnit, radialUnit, .inl finite.2⟩
  · exact ⟨edge, edgeTime, radial, edgeUnit, radialUnit, .inr inverse.2⟩

/-- Every off-boundary query has zero winding or one of the two retained side windings.

The original finite vertex table computes a vertex-avoiding rational ray.
If it misses the boundary, a point beyond all vertices supplies zero.
Otherwise its attained first hit connects the query to one strict side
of the original selected edge, using that edge's own clearance cache.
The original common directions and width transport this value to the
supplied anchor without another separation search or orientation input.
-/
theorem cyclicSum_query_cases {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (embedded : Boundary.Embedded positive coordinates)
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound positive coordinates allowance) (query : Canonical)
    (off : ∀ (edge : Fin count) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point positive coordinates edge time ≠ query)
    (anchor : Fin count) :
    let width := Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance
    let total (point : Canonical) : Int := (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate point)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
    total query = 0 ∨
      total query = total (Collar.point (coordinates anchor) (directions anchor).val width) ∨
      total query = total (Collar.point (coordinates anchor) (-(directions anchor).val) width) := by
  let direction := Boundary.rayDirection coordinates query
  let width := Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance
  let total (point : Canonical) : Int := (List.ofFn fun edge : Fin count =>
    (Path.Segment.segment (Translated.translatedCoordinate point)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
  change total query = 0 ∨ total query = total _ ∨ total query = total _
  have apart (vertex : Fin count) : coordinates vertex ≠ query := by
    intro same
    exact off vertex 0 ⟨Fraction.Order.Basic.le_refl _, by decide⟩
      ((Boundary.point_zero positive coordinates vertex).trans same)
  have vertexApart := Boundary.rayDirection_determinant_ne_zero coordinates query apart
  have hits := Boundary.rayDirection_first_hit positive coordinates query apart
  rcases hits with missing | ⟨selected, parameter, time, interior, timePositive, meeting, before⟩
  · let farTime := Boundary.rayTime coordinates query
    let far := line query direction farTime
    have farPositive := Boundary.rayTime_pos coordinates query
    have zero : total far = 0 := cyclicSum_eq_zero_of_real_lt positive coordinates far
      (Boundary.rayTime_right coordinates query)
    have compared := pathSum_eq_of_query_segment (PathEndpoints.cyclic_indices positive) coordinates query far (by
      intro edge _member sourceTime queryTime sourceUnit queryUnit
      exact Boundary.segment_disjoint_of_no_positive_hit positive coordinates query direction
        farPositive off missing edge sourceTime queryTime sourceUnit queryUnit)
    rewrite [map_ofFn, map_ofFn] at compared
    exact .inl (compared.symm.trans zero)
  · let prepared := embedded.edgeClearance selected parameter interior
    obtain ⟨earlier, earlierBounds, close⟩ :=
      Boundary.exists_before_close query direction timePositive prepared.property.1
    let nearby := line query direction earlier
    have nearbyClose : Norm.Basic.normSq (nearby - Boundary.point positive coordinates selected parameter) <
        prepared.val := by
      have same := congrArg (fun center : Canonical => Norm.Basic.normSq (nearby - center)) meeting
      exact same.trans_lt close
    have nearbySide := Boundary.side_nonzero_before_hit positive coordinates query direction selected
      ⟨interior.1.1, interior.2.1⟩ meeting (vertexApart selected)
      (vertexApart (Successor.cyclicSuccessor positive selected)) earlierBounds.2
    have side := cyclicSum_eq_offset_side_of_nearby positive coordinates directions allowance allowancePositive
      separated selected parameter ⟨interior.1.1, interior.2.1⟩ prepared nearby nearbyClose nearbySide
    have compared := pathSum_eq_of_query_segment (PathEndpoints.cyclic_indices positive) coordinates query nearby (by
      intro edge _member sourceTime queryTime sourceUnit queryUnit
      exact Boundary.segment_before_disjoint positive coordinates query direction off before earlierBounds
        edge sourceTime queryTime sourceUnit queryUnit)
    rewrite [map_ofFn, map_ofFn] at compared
    have common := cyclicSum_offsets_eq positive coordinates directions allowance allowancePositive
      separated anchor selected
    rcases side with right | left
    · exact .inr (.inl (compared.symm.trans (right.trans common.1)))
    · exact .inr (.inr (compared.symm.trans (left.trans common.2)))

/-- Winding four at one off-boundary query fixes the original side windings to zero on the right and four on the left.

The same finite ray classification applies to the known query. Its value
excludes the clockwise side pair, leaving the positive pair at every
original retained anchor. No orientation certificate is added.
-/
theorem cyclicSum_positive_side_pair {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (embedded : Boundary.Embedded positive coordinates)
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound positive coordinates allowance) (reference : Canonical)
    (referenceOff : ∀ (edge : Fin count) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point positive coordinates edge time ≠ reference)
    (known : (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum = 4)
    (anchor : Fin count) :
    let width := Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance
    let total (point : Canonical) : Int := (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate point)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
    total (Collar.point (coordinates anchor) (directions anchor).val width) = 0 ∧
      total (Collar.point (coordinates anchor) (-(directions anchor).val) width) = 4 := by
  have classified := cyclicSum_query_cases positive coordinates embedded directions allowance allowancePositive
    separated reference referenceOff anchor
  have widthPositive := Collar.widthRequest_positive positive coordinates
    (fun index => (directions index).val) allowancePositive (Boundary.directions_forward directions)
  have paired := cyclicSum_offset_side_pairs positive coordinates embedded directions allowance allowancePositive
    separated widthPositive (Fraction.Order.Basic.le_refl _) anchor
  rcases paired with positivePair | negativePair
  · exact positivePair
  · rcases classified with zero | right | left
    · exact ((by decide : (4 : Int) ≠ 0) (known.symm.trans zero)).elim
    · exact ((by decide : (4 : Int) ≠ -4) (known.symm.trans (right.trans negativePair.1))).elim
    · exact ((by decide : (4 : Int) ≠ 0) (known.symm.trans (left.trans negativePair.2))).elim

/-- A positively oriented embedded finite boundary has winding zero or four at every off-boundary query.

The original known winding-four query fixes orientation internally.
Every new query uses its own finite ray classification and the same
retained common-width side readings. The conclusion concerns the original
coordinate winding, without a supplied Jordan or filling certificate.
-/
theorem cyclicSum_query_eq_zero_or_four {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (embedded : Boundary.Embedded positive coordinates)
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound positive coordinates allowance) (reference : Canonical)
    (referenceOff : ∀ (edge : Fin count) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point positive coordinates edge time ≠ reference)
    (known : (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum = 4)
    (query : Canonical)
    (off : ∀ (edge : Fin count) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point positive coordinates edge time ≠ query) :
    (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum = 0 ∨
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum = 4 := by
  let anchor : Fin count := ⟨0, positive⟩
  have side := cyclicSum_positive_side_pair positive coordinates embedded directions allowance allowancePositive
    separated reference referenceOff known anchor
  have classified := cyclicSum_query_cases positive coordinates embedded directions allowance allowancePositive
    separated query off anchor
  rcases classified with zero | right | left
  · exact .inl zero
  · exact .inl (right.trans side.1)
  · exact .inr (left.trans side.2)

end Purelib.Polynomial.Winding.Polygon.Coordinate
