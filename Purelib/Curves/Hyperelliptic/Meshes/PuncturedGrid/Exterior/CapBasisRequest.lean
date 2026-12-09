module
import Purelib.Algebra.NatCast
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisBounds
public import Purelib.Riemann.Topology.PrimitiveSurfaceBudget
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Nat.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Approximation.Rational.Geometric

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Integration

open Purelib.Riemann

open Purelib

public section

/-! Coefficient-independent geometric accuracy selection for the complete regular cap. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisRequest

open Purelib.Topology.Polygon.Stokes

open Purelib.Riemann.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
    regular domains differential} {attached :
    Caps.AllSurfacePreparation.CapAttachment prepared}
  {geometry : Caps.AllSurfacePreparation.CapAttachment.ReciprocalGeometry
    attached} {coarse : OrientedTriangle (lifted.vertices.count + attached.words.length)}
  {depth : Nat} {parameters : Path.Dyadic.RadialTriangles.Parameters depth}
  {index : Nat} {box domain : Rational.Box}

open Purelib.Algebra

open Purelib.Data.Rat.Fraction.Compatibility

set_option genInjectivity false in
/-- Depth-floor, distance, Taylor-remainder, and total-error laws for `RegularBasisRequest`. -/
structure RegularBasisRequestLaws {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}
    (bounds : CapBasisBounds.RegularBasisBounds polynomials domain) (count : Nat)
    (target : Fraction.Rational) (minimum : Nat)
    (tolerance : Topology.PrimitiveSurfaceBudget.SurfaceTolerance bounds.coefficient
      (64 * (count : Fraction.Rational)) target)
    (requiredDepth requestDepth : Nat) (distance total : Fraction.Rational) : Prop where
  /-- The required depth is exactly the retained quarter-geometric search result. -/
  requiredDepth_eq :
    requiredDepth = Search.firstQuarterBelow (64 * bounds.remainder) minimum (tolerance.epsilon^2)
  /-- The actual depth meets the retained Taylor threshold. -/
  requiredDepth_le : requiredDepth ≤ requestDepth
  /-- The actual depth meets the supplied floor. -/
  minimum_le : minimum ≤ requestDepth
  /-- The distance is the original quarter-power radius with scale sixty-four. -/
  distance_eq : distance = quarterRadius 64 requestDepth
  /-- The retained mesh-distance ceiling is positive. -/
  distance_positive : 0 < distance
  /-- The original Taylor remainder times the retained distance fits the squared surface tolerance. -/
  taylor : bounds.remainder * distance ≤ tolerance.epsilon^2
  /-- The total retains the exact coarse-face count, derivative ceiling and allocated tolerance. -/
  total_eq : total = 128 * (count : Fraction.Rational) * (2 * bounds.coefficient + 3) * tolerance.epsilon
  /-- The retained complete error bound is strictly below the supplied target. -/
  accurate : total < target

set_option genInjectivity false in
/-- One finite depth request for the complete cap and every coefficient
vector. The polynomial ceilings and tolerance are retained as executable data. -/
structure RegularBasisRequest {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}
    (bounds : CapBasisBounds.RegularBasisBounds polynomials domain) (count : Nat)
    (target : Fraction.Rational) (minimum : Nat) where
  /-- The retained surface tolerance from the original derivative ceiling and coarse-face count. -/
  tolerance : Topology.PrimitiveSurfaceBudget.SurfaceTolerance bounds.coefficient
    (64 * (count : Fraction.Rational)) target
  /-- The cached first sufficient finite depth for the original Taylor tolerance. -/
  requiredDepth : Nat
  /-- The actual retained radial refinement depth. -/
  depth : Nat
  /-- The cached squared mesh-diameter ceiling. -/
  distance : Fraction.Rational
  /-- The cached complete cap error bound. -/
  total : Fraction.Rational
  /-- Depth-floor, distance, Taylor-remainder, and total-error laws for this basis request. -/
  laws : RegularBasisRequestLaws bounds count target minimum tolerance requiredDepth depth distance total

constructive_injectivity RegularBasisRequest

namespace RegularBasisRequest

variable {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index
  box}

/-- The required depth is exactly the retained quarter-geometric search result. -/
theorem requiredDepth_eq {bounds : CapBasisBounds.RegularBasisBounds polynomials domain}
    {count minimum : Nat} {target : Fraction.Rational}
    (request : RegularBasisRequest bounds count target minimum) :
    request.requiredDepth =
      Search.firstQuarterBelow (64 * bounds.remainder) minimum (request.tolerance.epsilon^2) :=
  request.laws.requiredDepth_eq

/-- The actual depth meets the retained Taylor threshold. -/
theorem requiredDepth_le {bounds : CapBasisBounds.RegularBasisBounds polynomials domain}
    {count minimum : Nat} {target : Fraction.Rational}
    (request : RegularBasisRequest bounds count target minimum) :
    request.requiredDepth ≤ request.depth :=
  request.laws.requiredDepth_le

/-- The actual depth meets the supplied floor. -/
theorem minimum_le {bounds : CapBasisBounds.RegularBasisBounds polynomials domain}
    {count minimum : Nat} {target : Fraction.Rational}
    (request : RegularBasisRequest bounds count target minimum) :
    minimum ≤ request.depth :=
  request.laws.minimum_le

/-- The distance is the original quarter-power radius with scale sixty-four. -/
theorem distance_eq {bounds : CapBasisBounds.RegularBasisBounds polynomials domain}
    {count minimum : Nat} {target : Fraction.Rational}
    (request : RegularBasisRequest bounds count target minimum) :
    request.distance = quarterRadius 64 request.depth :=
  request.laws.distance_eq

/-- The retained mesh-distance ceiling is positive. -/
theorem distance_positive {bounds : CapBasisBounds.RegularBasisBounds polynomials domain}
    {count minimum : Nat} {target : Fraction.Rational}
    (request : RegularBasisRequest bounds count target minimum) :
    0 < request.distance :=
  request.laws.distance_positive

/-- The original Taylor remainder times the retained distance fits the squared surface tolerance. -/
theorem taylor {bounds : CapBasisBounds.RegularBasisBounds polynomials domain}
    {count minimum : Nat} {target : Fraction.Rational}
    (request : RegularBasisRequest bounds count target minimum) :
    bounds.remainder * request.distance ≤ request.tolerance.epsilon^2 :=
  request.laws.taylor

/-- The total retains the exact coarse-face count, derivative ceiling and allocated tolerance. -/
theorem total_eq {bounds : CapBasisBounds.RegularBasisBounds polynomials domain}
    {count minimum : Nat} {target : Fraction.Rational}
    (request : RegularBasisRequest bounds count target minimum) :
    request.total = 128 * (count : Fraction.Rational) * (2 * bounds.coefficient + 3) * request.tolerance.epsilon :=
  request.laws.total_eq

/-- The retained complete error bound is strictly below the supplied target. -/
theorem accurate {bounds : CapBasisBounds.RegularBasisBounds polynomials domain}
    {count minimum : Nat} {target : Fraction.Rational}
    (request : RegularBasisRequest bounds count target minimum) :
    request.total < target :=
  request.laws.accurate

/-- Compute one sufficient finite cap depth from the retained basis ceilings and positive target, caching the distance
and complete error bound. -/
@[expose] def build (bounds : CapBasisBounds.RegularBasisBounds polynomials
  domain) (count : Nat) (target : Fraction.Rational)
    (positive : 0 < target) (minimum : Nat) :
      RegularBasisRequest bounds count target minimum := by
  let tolerance := Topology.PrimitiveSurfaceBudget.SurfaceTolerance.build bounds.coefficient (64 * (count :
    Fraction.Rational)) target
    bounds.coefficient_nonnegative (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide +kernel)
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count))) positive
  let depth := Search.firstQuarterBelow (64 * bounds.remainder) minimum (tolerance.epsilon^2)
  let distance := quarterRadius 64 depth
  have distancePositive : 0 < distance := quarterRadius_pos (by decide +kernel) depth
  have taylor : bounds.remainder * distance ≤ tolerance.epsilon^2 := by
    have bound := (Search.firstQuarterBelow_accurate (64 * bounds.remainder)
      (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide +kernel) bounds.remainder_nonnegative) minimum _
      (Fraction.Order.Arithmetic.pow_pos_direct tolerance.positive 2)).le
    have equal : bounds.remainder * distance = quarterRadius (64 * bounds.remainder) depth :=
      by
      simp only [distance, quarterRadius_eq_mul_pow]
      ring1
    exact equal.trans_le bound
  let total := 128 * (count : Fraction.Rational) * (2 * bounds.coefficient + 3) * tolerance.epsilon
  exact ⟨tolerance, depth, depth, distance, total,
    ⟨rfl, le_rfl, Search.firstQuarterBelow_ge _ minimum _, rfl, distancePositive, taylor, rfl,
      (show total = 2 * (64 * (count : Fraction.Rational)) * (2 * bounds.coefficient + 3) * tolerance.epsilon
        by ring1).trans_lt tolerance.accurate⟩⟩

variable {bounds : CapBasisBounds.RegularBasisBounds polynomials domain}
  {count minimum : Nat} {target : Fraction.Rational}

/-- Reuse the retained tolerance and bounds at a common deeper fan mesh. -/
@[expose] def atDepth (request : RegularBasisRequest bounds
  count target minimum) (depth : Nat)
    (later : request.depth ≤ depth) : RegularBasisRequest
      bounds count target minimum := by
  let distance := quarterRadius 64 depth
  have smaller : distance ≤ request.distance := by
    rw [request.distance_eq]
    exact quarterRadius_antitone (by decide +kernel) later
  exact { request with
    depth := depth
    distance := distance
    laws :=
      { requiredDepth_eq := request.requiredDepth_eq
        requiredDepth_le := request.requiredDepth_le.trans later
        minimum_le := request.minimum_le.trans later
        distance_eq := rfl
        distance_positive := quarterRadius_pos (by decide +kernel) depth
        taylor :=
          (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct smaller bounds.remainder_nonnegative).trans
            request.taylor
        total_eq := request.total_eq
        accurate := request.accurate } }

/-- The increasing face count exactly cancels the squared mesh diameter. -/
theorem face_count_cancel (request : RegularBasisRequest
  bounds count target minimum) : ((2 * 4^request.depth : Nat) : Fraction.Rational) * request.distance = 128 := by
  rw [request.distance_eq]
  simp only [NatCast.mul, NatCast.pow, Nat.cast_ofNat, quarterRadius, -eq_self, -iff_self]
  calc
    _ = 2 * ((64 / (4 : Fraction.Rational)^request.depth) * (4 : Fraction.Rational)^request.depth) := by ring1
    _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Order.Arithmetic.pow_pos_direct (by decide)
      request.depth).ne']; ring1

end RegularBasisRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisRequest
