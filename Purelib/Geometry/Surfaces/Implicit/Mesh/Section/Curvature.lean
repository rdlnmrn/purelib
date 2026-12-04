module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal
public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Frame
import Purelib.Data.Rat.Fraction.Order.Field

/-!
# Curvature at a retained sample of the original implicit mesh

The level equation's derivative caches are indexed by the face's actual
tetrahedral box. The transversal uses the original two fiber endpoints.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

namespace CrossingSample

variable {lifted : FaceLift prepared index weights} {depth : Nat}
  {first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell))}

/-- The same original clock floor bounds the sampled gradient pairing with the retained transversal. -/
public theorem gradient_dot_clockDirection_ge (sample : lifted.CrossingSample depth)
    (first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell)))
    (sufficient : lifted.interiorDepth ≤ depth) :
    lifted.attempt.clockFloor / 2 ≤ (PolynomialJet.gradient first 2 sample.point).dot lifted.clockDirection := by
  rw [PolynomialJet.gradient_original, Vector3.dot_comm, lifted.clockDirection_eq]
  have bounded := sample.fiberDerivative_ge sufficient
  rw [fiberDerivative_eq_dot] at bounded
  exact bounded

/-- The same cached ambient gradient gives a positive derivative along the retained fiber. -/
public theorem gradient_dot_clockDirection_pos (sample : lifted.CrossingSample depth)
    (first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell)))
    (sufficient : lifted.interiorDepth ≤ depth) :
    0 < (PolynomialJet.gradient first 2 sample.point).dot lifted.clockDirection :=
  (Field.div_pos_direct lifted.admitted.clockPositive (by decide +kernel)).trans_le
    (sample.gradient_dot_clockDirection_ge first sufficient)

/-- Read the rational period density on the sampled original implicit face.

The original two face parameters and the original fiber displacement
define the metric after correction to the original level tangent. A depth
at least the computed interior depth gives a nondegenerate frame. The
cached cofactor and frame factors are shared by all auxiliary times.
-/
public def preparePeriodDensity (sample : lifted.CrossingSample depth) (jet : PolynomialJet first)
    (sufficient : lifted.interiorDepth ≤ depth) :
    let time := sample.bracket.interval.lower
    { reading : Rational → Rational // ∀ auxiliary, reading auxiliary =
      Transversal.periodDensity (PolynomialJet.gradient first 2 sample.point) lifted.clockDirection
        (lifted.chartTangent 0 time) (lifted.chartTangent 1 time) (jet.hessian 2 sample.point) auxiliary } :=
  let time := sample.bracket.interval.lower
  let interior := sample.clock_interior sufficient
  Transversal.preparePeriodDensity (PolynomialJet.gradient first 2 sample.point) lifted.clockDirection
    (lifted.chartTangent 0 time) (lifted.chartTangent 1 time) (jet.hessian 2 sample.point)
    (sample.gradient_dot_clockDirection_pos first sufficient).ne'
    (lifted.chartFrame_ne_zero time interior.1 interior.2)

end CrossingSample
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
