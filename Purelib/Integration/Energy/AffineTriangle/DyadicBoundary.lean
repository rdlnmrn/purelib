module

public import Purelib.Integration.Energy.AffineTriangle
public import Purelib.Data.Gaussian.Basic
public import Purelib.Geometry.Rational.Affine
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

/-! # Exact signed boundary energy under dyadic triangle refinement -/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Topology.Polygon
open Stokes (PrimitivePoint)

/-- The original affine segment's point at the dyadic half-step. -/
@[expose] public def segmentMidpoint (first last : Canonical) : Canonical :=
  Affine.line first (last - first) (1 / 2)

/-- Both directions of one segment retain the same midpoint. -/
public theorem segmentMidpoint_reverse (first last : Canonical) :
    segmentMidpoint last first = segmentMidpoint first last :=
  (Affine.line_reverse first last (1 / 2)).trans
    (congrArg (Affine.line first (last - first)) (show (1 : Rational) - 1 / 2 = 1 / 2 by decide))

/-- The signed edge contribution on the dyadic subdivisions of a directed segment.

The endpoint evaluator reads the same primitive data on both directions.
Each refinement retains both halves in their original order.
-/
@[expose] public def dyadicEdgeEnergy (read : Canonical → PrimitivePoint)
    (first last : Canonical) : Nat → Rational
  | 0 => (Stokes.edgeArea (read first) (read last)).im / 4
  | depth + 1 =>
      let middle := segmentMidpoint first last
      dyadicEdgeEnergy read first middle depth + dyadicEdgeEnergy read middle last depth

/-- Reversing one complete dyadic edge negates its original signed sum. -/
public theorem dyadicEdgeEnergy_reverse (read : Canonical → PrimitivePoint) (first last : Canonical)
    (depth : Nat) :
    dyadicEdgeEnergy read last first depth = -dyadicEdgeEnergy read first last depth := by
  induction depth generalizing first last with
  | zero =>
      dsimp only [dyadicEdgeEnergy]
      rw [Stokes.edgeArea_reverse (read first) (read last)]
      simp only [Gaussian.Basic.neg_im, Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1
  | succ depth previous =>
      let middle := segmentMidpoint first last
      have same : segmentMidpoint last first = middle := segmentMidpoint_reverse first last
      dsimp only [dyadicEdgeEnergy]
      rw [same, previous middle last, previous first middle]
      ring1

/-- Sum the three original directed boundaries at one common dyadic edge depth. -/
@[expose] public def dyadicTriangleBoundaryEnergy (read : Canonical → PrimitivePoint)
    (first second third : Canonical) (depth : Nat) : Rational :=
  dyadicEdgeEnergy read first second depth + dyadicEdgeEnergy read second third depth +
    dyadicEdgeEnergy read third first depth

/-- The unsubdivided original triangle reads its original primitive corner energy. -/
public theorem dyadicTriangleBoundaryEnergy_zero (read : Canonical → PrimitivePoint)
    (first second third : Canonical) :
    dyadicTriangleBoundaryEnergy read first second third 0 =
      primitiveTriangleEnergy (read first) (read second) (read third) := by
  have boundary := Stokes.triangleBoundaryArea_eq_wedgeArea (read first) (read second) (read third)
  unfold Stokes.triangleBoundaryArea at boundary
  unfold dyadicTriangleBoundaryEnergy primitiveTriangleEnergy
  dsimp only [dyadicEdgeEnergy]
  rw [← boundary]
  simp only [Gaussian.Basic.add_im, Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- A dyadic triangle boundary sums the same four original midpoint-child boundaries.

The three new internal segments pair with their reversed occurrences
at the same auxiliary depth. The parent perimeter is read at one more
edge subdivision and has the original signed orientation.
-/
public theorem dyadicTriangleBoundaryEnergy_subdivide (read : Canonical → PrimitivePoint)
    (first second third : Canonical) (depth : Nat) :
    let ab := segmentMidpoint first second
    let bc := segmentMidpoint second third
    let ca := segmentMidpoint third first
    dyadicTriangleBoundaryEnergy read first second third (depth + 1) =
      dyadicTriangleBoundaryEnergy read first ab ca depth +
      dyadicTriangleBoundaryEnergy read ab second bc depth +
      dyadicTriangleBoundaryEnergy read ca bc third depth +
      dyadicTriangleBoundaryEnergy read ab bc ca depth := by
  intro ab bc ca
  have abca := dyadicEdgeEnergy_reverse read ab ca depth
  have bcab := dyadicEdgeEnergy_reverse read ab bc depth
  have cabc := dyadicEdgeEnergy_reverse read bc ca depth
  unfold dyadicTriangleBoundaryEnergy
  change (dyadicEdgeEnergy read first ab depth + dyadicEdgeEnergy read ab second depth) +
      (dyadicEdgeEnergy read second bc depth + dyadicEdgeEnergy read bc third depth) +
      (dyadicEdgeEnergy read third ca depth + dyadicEdgeEnergy read ca first depth) = _
  rw [abca, bcab, cabc]
  ring1

end Purelib.Integration.Energy.AffineTriangle
