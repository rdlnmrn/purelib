module

public import Purelib.Polynomial.Winding.Polygon.Coordinate.Homotopy
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Topology.Chain.PathBoundary
import Purelib.Tactic.Ring

/-!
# Winding comparisons within an original triangle

An original positive triangle whose strict interior misses a closed path
connects all of its off-path points through one fixed strict interior point.
The same retained path therefore has equal winding at those queries.
-/

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

universe u v

/-- Two off-path points of one positive triangle have the same original closed-path winding.

Only the strict triangle interior must miss the original boundary. Either
query may lie on the triangle's sides. One fixed strict sample connects
each query by a chord whose positive parameters have three strict side
readings; the supplied endpoint exclusions handle parameter zero.
-/
public theorem pathSum_eq_of_triangle
    {Vertex : Type u} {Edge : Type v} {edgeStart edgeFinish : Edge → Vertex}
    {edges : List Edge} {anchor : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges anchor anchor)
    (coordinates : Vertex → Canonical) (first second third : Canonical)
    (positive : 0 < Triangle.determinant first second third)
    (interiorOff : ∀ query : Canonical,
      0 < Triangle.determinant first second query →
      0 < Triangle.determinant second third query →
      0 < Triangle.determinant third first query →
      ∀ edge ∈ edges, ∀ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) →
        line (coordinates (edgeStart edge)) (coordinates (edgeFinish edge) - coordinates (edgeStart edge)) time ≠
          query)
    (queryFirst queryLast : Canonical)
    (firstMember : Triangle.Contains first second third queryFirst)
    (lastMember : Triangle.Contains first second third queryLast)
    (firstOff : ∀ edge ∈ edges, ∀ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) →
      line (coordinates (edgeStart edge)) (coordinates (edgeFinish edge) - coordinates (edgeStart edge)) time ≠
        queryFirst)
    (lastOff : ∀ edge ∈ edges, ∀ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) →
      line (coordinates (edgeStart edge)) (coordinates (edgeFinish edge) - coordinates (edgeStart edge)) time ≠
        queryLast) :
    (edges.map fun edge => (Path.Segment.segment (Translated.translatedCoordinate queryLast)
      (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding).sum =
      (edges.map fun edge => (Path.Segment.segment (Translated.translatedCoordinate queryFirst)
        (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding).sum := by
  let sample := Triangle.point first second third (1 / 2) (1 / 2)
  let total (query : Canonical) : Int :=
    (edges.map fun edge => (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding).sum
  have sampleReadings := Triangle.determinant_point first second third (1 / 2) (1 / 2)
  have sampleFirst : 0 < Triangle.determinant first second sample :=
    (Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < (1 / 2) * (1 / 2))
      positive).trans_eq sampleReadings.1.symm
  have sampleMiddle : 0 < Triangle.determinant second third sample :=
    (Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 1 - 1 / 2)
      positive).trans_eq sampleReadings.2.1.symm
  have sampleLast : 0 < Triangle.determinant third first sample :=
    (Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < (1 / 2) * (1 - 1 / 2))
      positive).trans_eq sampleReadings.2.2.symm
  have compare (query : Canonical) (member : Triangle.Contains first second third query)
      (off : ∀ edge ∈ edges, ∀ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) →
        line (coordinates (edgeStart edge)) (coordinates (edgeFinish edge) - coordinates (edgeStart edge)) time ≠
          query) : total sample = total query := by
    apply pathSum_eq_of_query_segment path coordinates query sample
    intro edge edgeMember sourceTime queryTime sourceUnit queryUnit same
    by_cases initial : queryTime = 0
    · exact off edge edgeMember sourceTime sourceUnit
        (same.trans ((congrArg (line query (sample - query)) initial).trans (line_zero query (sample - query))))
    · have timePositive : 0 < queryTime :=
        ⟨queryUnit.1, fun reverse => initial (Basic.le_antisymm _ _ reverse queryUnit.1)⟩
      have queryReadings := Triangle.determinants_nonnegative first second third query positive.1 member
      have strict (start finish : Canonical)
          (atQuery : 0 ≤ Triangle.determinant start finish query)
          (atSample : 0 < Triangle.determinant start finish sample) :
          0 < Triangle.determinant start finish (line query (sample - query) queryTime) := by
        have firstNonnegative := Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct queryUnit.2) atQuery
        have lastPositive := Arithmetic.mul_pos_direct timePositive atSample
        have weighted := Arithmetic.add_pos_of_nonneg_of_pos_direct firstNonnegative lastPositive
        have reading : (1 - queryTime) * Triangle.determinant start finish query +
            queryTime * Triangle.determinant start finish sample =
          Triangle.determinant start finish query + queryTime *
            (Triangle.determinant start finish sample - Triangle.determinant start finish query) := by ring1
        exact (weighted.trans_eq reading).trans_eq
          (Triangle.determinant_line start finish query sample queryTime).symm
      exact interiorOff (line query (sample - query) queryTime)
        (strict first second queryReadings.1 sampleFirst)
        (strict second third queryReadings.2.1 sampleMiddle)
        (strict third first queryReadings.2.2 sampleLast) edge edgeMember sourceTime sourceUnit same
  exact (compare queryLast lastMember lastOff).symm.trans (compare queryFirst firstMember firstOff)

end Purelib.Polynomial.Winding.Polygon.Coordinate
