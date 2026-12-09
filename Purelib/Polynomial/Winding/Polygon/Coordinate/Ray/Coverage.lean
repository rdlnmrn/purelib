module

public import Purelib.Polynomial.Winding.Polygon.Coordinate.Ray
import Purelib.Polynomial.Winding.Polygon.Product.Constant
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Polynomial.Dense.Gaussian.Multiplication
import Purelib.Polynomial.Dense.Gaussian.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Constants
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Affine
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring

/-!
# Coverage by the original finite and reciprocal boundary fans

Nonzero coordinate winding is unchanged by multiplication by a nonzero
Gaussian scalar. Normalizing an arbitrary nonzero query therefore uses
the same unit-real ray scanner while preserving every original edge label
and clock. The resulting fan witness belongs to the original coordinates.
-/

public section

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial coordinatePolynomial_eval)
open Purelib.Polynomial.Dense.Gaussian.Linear

/-- A supplied original segment separation pays its coordinate-polynomial clearance. -/
private def coordinateClearanceOfSeparation (first last : Canonical)
    (separated : Segment.Separation first last 0 0) :
    Clearance.Pair.Basic.Certificate
      (Path.Components.pathReal coordinatePolynomial first (last - first))
      (Path.Components.pathImag coordinatePolynomial first (last - first))
      {lower := 0, upper := 1, valid := by decide} where
  bound := separated.val
  positive := separated.property.1
  lower := by
    intro time unit
    change 0 ≤ time ∧ time ≤ 1 at unit
    have original := separated.property.2 time 0 unit (by constructor <;> decide)
    have difference : Affine.line first (last - first) time - Affine.line 0 (0 - 0) 0 =
        Affine.line first (last - first) time :=
      (congrArg (fun point : Canonical => Affine.line first (last - first) time - point)
        (Affine.line_zero 0 (0 - 0))).trans (Gaussian.Basic.sub_zero _)
    have scalar := original.trans_eq (congrArg Gaussian.Norm.Basic.normSq difference)
    have realRead := (Path.Components.eval_pathReal coordinatePolynomial first (last - first) time).trans
      (congrArg Canonical.re (coordinatePolynomial_eval _))
    have imagRead := (Path.Components.eval_pathImag coordinatePolynomial first (last - first) time).trans
      (congrArg Canonical.im (coordinatePolynomial_eval _))
    exact scalar.trans_eq
      (congrArg₂ (fun real imag : Rational => real ^ 2 + imag ^ 2) realRead imagRead).symm

/-- Apartness of the original closed segment computes its own positive coordinate clearance. -/
private def coordinateClearance (first last : Canonical)
    (apart : ∀ time : Rational, (0 ≤ time ∧ time ≤ 1) → Affine.line first (last - first) time ≠ 0) :=
  coordinateClearanceOfSeparation first last (Segment.separationFromPoint first last 0 apart)

/-- Multiplication of both original endpoints agrees with multiplication of the coordinate polynomial. -/
private theorem segment_winding_mul_eq_weighted (first last scalar : Canonical) :
    (Path.Segment.segment coordinatePolynomial (first * scalar) (last * scalar)).doubledWinding =
      (Path.Segment.segment (coordinatePolynomial * Constants.gaussianConstant scalar) first last).doubledWinding := by
  have weighted (point : Canonical) :
      (coordinatePolynomial * Constants.gaussianConstant scalar).eval point = point * scalar := by
    change Dense.Gaussian.Evaluation.eval
      (Dense.Gaussian.Multiplication.mul coordinatePolynomial (Constants.gaussianConstant scalar)) point =
        point * scalar
    rewrite [Dense.Gaussian.Multiplication.eval_mul]
    change coordinatePolynomial.eval point * (Constants.gaussianConstant scalar).eval point = point * scalar
    rewrite [coordinatePolynomial_eval, Constants.gaussianConstant_eval]
    rfl
  have realRead (time : Rational) :
      (Path.Components.pathReal (coordinatePolynomial * Constants.gaussianConstant scalar)
        first (last - first)).eval time =
      (Path.Components.pathReal coordinatePolynomial (first * scalar)
        (last * scalar - first * scalar)).eval (0 + 1 * time) := by
    rewrite [Path.Components.eval_pathReal, weighted, Path.Components.eval_pathReal,
      coordinatePolynomial_eval, show (0 : Rational) + 1 * time = time by ring1]
    exact congrArg Canonical.re (Segment.line_mul_right first last scalar time).symm
  have imagRead (time : Rational) :
      (Path.Components.pathImag (coordinatePolynomial * Constants.gaussianConstant scalar)
        first (last - first)).eval time =
      (Path.Components.pathImag coordinatePolynomial (first * scalar)
        (last * scalar - first * scalar)).eval (0 + 1 * time) := by
    rewrite [Path.Components.eval_pathImag, weighted, Path.Components.eval_pathImag,
      coordinatePolynomial_eval, show (0 : Rational) + 1 * time = time by ring1]
    exact congrArg Canonical.im (Segment.line_mul_right first last scalar time).symm
  have original := Dense.Rational.CauchyIndex.Affine.cauchyIndex2_affine_of_evaluations
    (Path.Components.pathReal coordinatePolynomial (first * scalar) (last * scalar - first * scalar))
    (Path.Components.pathImag coordinatePolynomial (first * scalar) (last * scalar - first * scalar))
    (Path.Components.pathReal (coordinatePolynomial * Constants.gaussianConstant scalar) first (last - first))
    (Path.Components.pathImag (coordinatePolynomial * Constants.gaussianConstant scalar) first (last - first))
    0 1 0 1 (by decide) realRead imagRead
  rewrite [show (0 : Rational) + 1 * 0 = 0 by decide,
    show (0 : Rational) + 1 * 1 = 1 by decide] at original
  exact original.symm

/-- The scalar product correction at an original retained coordinate vertex. -/
private def mulCorrection (scalar point : Canonical) : Int :=
  Edge.Product.vertexProductCorrection2 coordinatePolynomial (Constants.gaussianConstant scalar) point

/-- A clear original segment retains only its two endpoint corrections under nonzero multiplication. -/
private theorem segment_winding_mul (first last scalar : Canonical) (nonzero : scalar ≠ 0)
    (apart : ∀ time : Rational, (0 ≤ time ∧ time ≤ 1) → Affine.line first (last - first) time ≠ 0) :
    (Path.Segment.segment coordinatePolynomial (first * scalar) (last * scalar)).doubledWinding =
      (Path.Segment.segment coordinatePolynomial first last).doubledWinding -
        mulCorrection scalar first + mulCorrection scalar last := by
  let paid := coordinateClearance first last apart
  have original := Product.chainRaw_mul_constant coordinatePolynomial scalar nonzero first [last] (by
    intro edge member
    have same : edge = (first, last) := Membership.mem_singleton.mp member
    cases same
    exact paid)
  have formula :
      (Path.Segment.segment (coordinatePolynomial * Constants.gaussianConstant scalar) first last).doubledWinding =
        (Path.Segment.segment coordinatePolynomial first last).doubledWinding -
          mulCorrection scalar first + mulCorrection scalar last := by
    change (Path.Segment.segment (coordinatePolynomial * Constants.gaussianConstant scalar)
      first last).doubledWinding + 0 =
        ((Path.Segment.segment coordinatePolynomial first last).doubledWinding + 0) -
          mulCorrection scalar first + mulCorrection scalar last at original
    simpa only [-eq_self, -iff_self, _root_.add_zero] using original
  exact (segment_winding_mul_eq_weighted first last scalar).trans formula

/-- The two original endpoint corrections telescope on an arbitrary retained finite coordinate path. -/
private theorem pathSum_mul
    {Vertex Edge : Type} {edgeStart edgeFinish : Edge → Vertex} {edges : List Edge} {first last : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges first last)
    (coordinates : Vertex → Canonical) (scalar : Canonical) (nonzero : scalar ≠ 0)
    (apart : ∀ edge ∈ edges, ∀ time : Rational, (0 ≤ time ∧ time ≤ 1) →
      Affine.line (coordinates (edgeStart edge))
        (coordinates (edgeFinish edge) - coordinates (edgeStart edge)) time ≠ 0) :
    (edges.map fun edge => (Path.Segment.segment coordinatePolynomial
      (coordinates (edgeStart edge) * scalar) (coordinates (edgeFinish edge) * scalar)).doubledWinding).sum =
      (edges.map fun edge => (Path.Segment.segment coordinatePolynomial
        (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding).sum -
          mulCorrection scalar (coordinates first) + mulCorrection scalar (coordinates last) := by
  revert apart
  induction path with
  | nil =>
    intro _
    change 0 = 0 - _ + _
    ring1
  | @cons edge remaining last tail previous =>
    intro apart
    change (Path.Segment.segment coordinatePolynomial
        (coordinates (edgeStart edge) * scalar) (coordinates (edgeFinish edge) * scalar)).doubledWinding +
      (remaining.map fun next => (Path.Segment.segment coordinatePolynomial
        (coordinates (edgeStart next) * scalar) (coordinates (edgeFinish next) * scalar)).doubledWinding).sum = _
    rewrite [segment_winding_mul _ _ scalar nonzero (apart edge (List.Mem.head _)),
      previous (fun next member => apart next (List.Mem.tail _ member))]
    change _ = (Path.Segment.segment coordinatePolynomial
        (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding +
      (remaining.map fun next => (Path.Segment.segment coordinatePolynomial
        (coordinates (edgeStart next)) (coordinates (edgeFinish next))).doubledWinding).sum -
          mulCorrection scalar (coordinates (edgeStart edge)) + mulCorrection scalar (coordinates last)
    ring1

/-- Nonzero scalar multiplication preserves the winding of the same original closed cyclic boundary.

Each original edge supplies its own computed coordinate clearance.
The two multiplication corrections cancel around the retained cycle,
including repeated vertices and stationary edges, without an embedding.
-/
theorem cyclicSum_mul {count : Nat} (positive : 0 < count) (coordinates : Fin count → Canonical)
    (scalar : Canonical) (nonzero : scalar ≠ 0)
    (apart : ∀ (edge : Fin count) (time : Rational), (0 ≤ time ∧ time ≤ 1) →
      Boundary.point positive coordinates edge time ≠ 0) :
    (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate 0)
        (coordinates edge * scalar)
        (coordinates (Successor.cyclicSuccessor positive edge) * scalar)).doubledWinding).sum =
      (List.ofFn fun edge : Fin count =>
        (Path.Segment.segment (Translated.translatedCoordinate 0)
          (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum := by
  have original := pathSum_mul (PathEndpoints.cyclic_indices positive) coordinates scalar nonzero
    (fun edge _member time unit => apart edge time unit)
  rewrite [map_ofFn, map_ofFn] at original
  have zeroCoordinate : Translated.translatedCoordinate 0 = coordinatePolynomial := by decide
  have rotated := congrArg (fun polynomial => (List.ofFn fun edge : Fin count =>
    (Path.Segment.segment polynomial (coordinates edge * scalar)
      (coordinates (Successor.cyclicSuccessor positive edge) * scalar)).doubledWinding).sum) zeroCoordinate
  have unchanged := congrArg (fun polynomial => (List.ofFn fun edge : Fin count =>
    (Path.Segment.segment polynomial (coordinates edge)
      (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum) zeroCoordinate
  exact rotated.trans (original.trans (by
    have cancel : ∀ value correction : Int, value - correction + correction = value := by
      intro value correction
      ring1
    exact (cancel _ _).trans unchanged.symm))

/-- Nonzero origin winding covers every point by the original finite fan or its true reciprocal fan.

A nonzero query normalizes its own ray to the unit-real direction. The
same scalar multiplication preserves the original cyclic winding; the
selected edge and its clock are transported back before radial coverage.
The zero query uses the finite apex, and the reciprocal branch retains
actual query nonvanishing explicitly.
-/
theorem cyclicSum_nonzero_cover {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical)
    (apart : ∀ (edge : Fin count) (time : Rational), (0 ≤ time ∧ time ≤ 1) →
      Boundary.point positive coordinates edge time ≠ 0)
    (nonzero : (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate 0)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum ≠ 0)
    (query : Canonical) :
    ∃ (edge : Fin count) (edgeTime radial : Rational),
      (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧ (0 ≤ radial ∧ radial ≤ 1) ∧
        (Triangle.point 0 (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))
            radial edgeTime = query ∨
          (query ≠ 0 ∧
            ReciprocalRadial.point (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))
              ⟨radial, edgeTime⟩ = query⁻¹)) := by
  by_cases queryZero : query = 0
  · let edge : Fin count := ⟨0, positive⟩
    refine ⟨edge, 0, 0, by constructor <;> decide, by constructor <;> decide, .inl ?_⟩
    change Affine.line 0 _ 0 = query
    exact (Affine.line_zero _ _).trans queryZero.symm
  · let normalized := fun vertex => coordinates vertex * query⁻¹
    have inverseNonzero : query⁻¹ ≠ 0 := Gaussian.Field.inv_ne_zero_direct queryZero
    have normalizedApart (edge : Fin count) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
        Boundary.point positive normalized edge time ≠ 0 := by
      intro zero
      have reading : Boundary.point positive coordinates edge time * query⁻¹ = 0 :=
        (Segment.line_mul_right (coordinates edge)
          (coordinates (Successor.cyclicSuccessor positive edge)) query⁻¹ time).symm.trans zero
      have originalZero : Boundary.point positive coordinates edge time = 0 :=
        Gaussian.Field.mul_right_cancel_of_ne inverseNonzero
          (reading.trans (Gaussian.Basic.zero_mul query⁻¹).symm)
      exact apart edge time unit originalZero
    have normalizedNonzero : (List.ofFn fun edge : Fin count =>
        (Path.Segment.segment (Translated.translatedCoordinate 0)
          (normalized edge) (normalized (Successor.cyclicSuccessor positive edge))).doubledWinding).sum ≠ 0 :=
      fun zero => nonzero ((cyclicSum_mul positive coordinates query⁻¹ inverseNonzero apart).symm.trans zero)
    obtain ⟨edge, edgeTime, hitTime, edgeUnit, hitPositive, meeting⟩ :=
      cyclicSum_nonzero_ray_intersection positive normalized 0 1 rfl normalizedApart normalizedNonzero
    have normalizedRay : Affine.line 0 1 hitTime = Affine.line 0 query hitTime * query⁻¹ := by
      have original := Segment.line_mul_right 0 query query⁻¹ hitTime
      rewrite [Gaussian.Basic.zero_mul, Gaussian.Basic.sub_zero,
        Gaussian.Basic.Canonical.mul_inv_cancel query queryZero, Gaussian.Basic.sub_zero] at original
      exact original
    have originalMeeting : ReciprocalRadial.source (coordinates edge)
        (coordinates (Successor.cyclicSuccessor positive edge)) edgeTime = Affine.line 0 query hitTime := by
      apply Gaussian.Field.mul_right_cancel_of_ne inverseNonzero
      exact (congrArg (fun point : Canonical => point * query⁻¹)
        (ReciprocalRadial.source_eq_line _ _ _)).trans
          ((Segment.line_mul_right (coordinates edge)
            (coordinates (Successor.cyclicSuccessor positive edge)) query⁻¹ edgeTime).symm.trans
              (meeting.trans normalizedRay))
    have queryRead : Affine.line 0 query 1 = query :=
      (congrArg (fun direction : Canonical => Affine.line 0 direction 1)
        (Gaussian.Basic.sub_zero query)).symm.trans (Affine.line_one 0 query)
    obtain ⟨radial, radialUnit, edgeUnit, finite | inverse⟩ :=
      ReciprocalRadial.cover_ray (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))
        query queryZero edgeUnit hitPositive (by decide : (0 : Rational) ≤ 1) originalMeeting
    · exact ⟨edge, edgeTime, radial, edgeUnit, radialUnit, .inl (finite.2.trans queryRead)⟩
    · exact ⟨edge, edgeTime, radial, edgeUnit, radialUnit,
        .inr ⟨queryZero, inverse.2.trans (congrArg (fun point : Canonical => point⁻¹) queryRead)⟩⟩

end Purelib.Polynomial.Winding.Polygon.Coordinate

end
