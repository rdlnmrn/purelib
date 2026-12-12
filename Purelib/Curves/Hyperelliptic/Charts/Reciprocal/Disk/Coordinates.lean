module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Value
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Polynomial.Dense.Gaussian.Reciprocal.Bounds

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Endpoints
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.RootCoordinates
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRootNames
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRootOwners
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Paths.PreparedBoundarySegments
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
import Purelib.Roots.SquareRoot.Continuation.SquareRootChannelOwnership
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Owners
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.RootJoins
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.PreparedReciprocalSamples
import Init.ByCases
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Owners
import Purelib.Curves.Hyperelliptic.Differentials.PreparedModels
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels

open Purelib.Roots.SquareRoot.Continuation

public section

/-!
# Common cap primitives at the actual inverse outer boundary

The scaled affine root is divided by the retained cap model's regular root
at its actual inverse point. This gives the same intrinsic coordinate and
polynomial primitive as the inner cap. The disk certificate supplies that
point's model validity; no collar endpoint or inverse endpoint chord is
substituted for it.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Coordinates

open Purelib

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Branches

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Owners

open Purelib.Curves.Hyperelliptic.Differentials

open Purelib.Geometry

open Purelib.Geometry.Rational.Box

open Purelib.Polynomial.Approximation.Gaussian.Evaluation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Approximation.Gaussian

open Purelib.Approximation.Gaussian.Name

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRootNames (CoherentNamed NamedEquivalent ScaledRoot
  factor)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.RootCoordinates (RootCoordinate)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence (exact)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed (mul)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner (polynomialEval)

variable {genus : Nat} {curve : HyperellipticCurve genus} {collar :
  ReciprocalExteriorCollar.Data curve}
  {cap : ReciprocalInnerInverse.Data curve collar} {point :
    Gaussian}
  {owner : SquareRootContinuationChain.Owner
    ((HyperellipticReciprocal.polynomial curve).eval point)}

/-- The actual reciprocal disk occurrence and its retained regular cap root, quotient coordinate and attached winding
owner.

The indexed fields retain the supplied owners, channels and exact cached
data. Their identities bind each displayed field to those same inputs. -/
structure Overlap (cap : ReciprocalInnerInverse.Data curve collar) (point : Gaussian)
    (owner : SquareRootContinuationChain.Owner ((HyperellipticReciprocal.polynomial curve).eval point)) where
  /-- The retained original cap-model root channel at this exact reciprocal disk point. -/ regular : DiskPoint
    cap point
  /-- The retained certificate of the original supplied reciprocal winding owner. -/ reciprocal :
    CertifiedSquareRoot.Certificate ((HyperellipticReciprocal.polynomial curve).eval point)
  /-- The retained reciprocal root certificate is exactly the original owner's certificate. -/ reciprocal_eq :
    reciprocal = owner.certificate owner.parameterNonzero
  /-- The prepared quotient of the original reciprocal and regular root channels with its exact parity radicand. -/
    coordinate : RootCoordinate reciprocal regular.certificate (point ^ HyperellipticReciprocal.originOrder curve)
  /-- The retained winding-owner attachment to the exact original prepared quotient coordinate channel. -/ attached :
    SquareRootChannelOwnership.Attachment coordinate.prepared.denominator (point ^ HyperellipticReciprocal.originOrder
    curve)

constructive_injectivity Overlap

namespace Overlap

/-- Consume a previously retained disk root and the actual reciprocal owner. -/
@[expose] def ofPoint (regular : DiskPoint cap point)
    (owner : SquareRootContinuationChain.Owner ((HyperellipticReciprocal.polynomial curve).eval point)) :
      Overlap cap point owner := by
  let reciprocal := owner.certificate owner.parameterNonzero
  have identity : cap.polynomial.eval point * point ^ HyperellipticReciprocal.originOrder curve =
      (HyperellipticReciprocal.polynomial curve).eval point := by
    rw [cap.polynomial_eq, HyperellipticReciprocal.polynomial_eval]
  have nonzero : point ^ HyperellipticReciprocal.originOrder curve ≠ 0 := by
    intro zero
    apply owner.parameterNonzero
    exact identity.symm.trans (by rw [zero, Data.Gaussian.Basic.mul_zero])
  let coordinate := RootCoordinate.build reciprocal regular.certificate _ nonzero identity
  exact ⟨regular, reciprocal, rfl, coordinate, SquareRootChannelOwnership.attach coordinate.certificate⟩

/-- Build the retained original regular disk channel and quotient coordinates for the supplied reciprocal owner. -/
@[expose] def build (cap : ReciprocalInnerInverse.Data curve collar) (point : Gaussian)
    (inside : Reciprocal.Bounds.InDisk curve.polynomial point)
    (owner : SquareRootContinuationChain.Owner ((HyperellipticReciprocal.polynomial curve).eval point)) :
      Overlap cap point owner :=
  ofPoint (DiskPoint.build cap point inside) owner

/-- The quotient coordinate reconstructs the very scaled root supplied at this point, including its operational
presentation and sheet. -/
@[expose] def reconstruct (overlap : Overlap cap point owner) :
    NamedEquivalent (mul overlap.coordinate.prepared.denominator
      overlap.regular.certificate.value).name
      overlap.reciprocal.value.name := overlap.coordinate.reconstruct

/-- The same retained polynomial primitive used by the inner cap, evaluated at this disk point's operational coordinate.
-/
@[expose] def chartPrimitive (overlap : Overlap cap point owner)
  {differential : Differential genus} {index : Nat} {box : Rational.Box}
    (sample : Primitives.Sample cap differential index box) : CoherentNamed :=
  if HyperellipticReciprocal.originOrder curve = 0 then
    mul overlap.coordinate.prepared.denominator (polynomialEval sample.primitive.value
      (exact point))
  else polynomialEval sample.primitive.value overlap.coordinate.prepared.denominator

/-- At an inner-cap point the disk view preserves the existing coordinate channel. Both presentations use the same
supplied reciprocal occurrence. -/
@[expose] def innerCoordinate (outer : Overlap cap point owner)
  (inner : RootCoordinates.Overlap cap point owner) :
    NamedEquivalent outer.coordinate.prepared.denominator.name inner.coordinate.prepared.denominator.name :=
  outer.coordinate.equivalent inner.coordinate (by
    rw [outer.reciprocal_eq, inner.reciprocal_eq]
    exact Equivalence.NamedEquivalent.refl _) (by
      rw [inner.regularRoot_eq]
      exact outer.regular.innerEquivalent inner.regular)

/-- The exterior and inner-cap evaluators name the same primitive wherever both domain certificates apply.

Both evaluators share the retained finite polynomial sample. The regular or
ramified origin branch transports the same operational coordinate comparison. -/
@[expose] def innerPrimitive (outer : Overlap cap point owner)
  (inner : RootCoordinates.Overlap cap point owner)
    {differential : Differential genus} {index : Nat} {box : Rational.Box}
    (sample : Primitives.Sample cap differential index box) :
    NamedEquivalent (outer.chartPrimitive sample).name (inner.chartPrimitive sample).name := by
  by_cases regular : HyperellipticReciprocal.originOrder curve = 0
  · rw [chartPrimitive,
      RootCoordinates.Overlap.chartPrimitive, ite_eq_left regular, ite_eq_left regular]
    exact Congruence.coherentMul_respects _ _ _ _ (outer.innerCoordinate inner)
      (Equivalence.NamedEquivalent.refl _)
  · rw [chartPrimitive,
      RootCoordinates.Overlap.chartPrimitive, ite_eq_right regular, ite_eq_right regular]
    exact Horner.horner_respects _ _ (exact 0) (exact
      0) (outer.innerCoordinate inner)
      (Equivalence.NamedEquivalent.refl _) sample.primitive.value.coeffs

end Overlap

variable {source : Gaussian}

/-- The retained affine owner, its scaled root, its attached reciprocal owner, and its common cap coordinate all refer
to the actual inverse boundary point.

The indexed fields retain the supplied owners, channels and exact cached
data. Their identities bind each displayed field to those same inputs. -/
structure BoundaryData {parameter : Gaussian} (original : CertifiedSquareRoot.Certificate
  parameter)
    (multiplier : Gaussian) (radicand : HyperellipticReciprocal.GaussianPolynomial)
    (point : Gaussian) (onBoundary : Prop)
    (Coordinates : SquareRootContinuationChain.Owner (radicand.eval point) → Type 1) where
  /-- The original affine source point satisfies its retained ambient-boundary condition. -/ boundary : onBoundary
  /-- The retained exact reciprocal scaling of the original affine root certificate. -/ scaled : ScaledRoot original
    multiplier radicand point
  /-- The retained winding owner attached to the exact original scaled affine root channel. -/ attached :
    SquareRootChannelOwnership.Attachment scaled.prepared.denominator (radicand.eval point)
  /-- The original reciprocal disk coordinates built on this exact retained attached owner. -/ coordinates : Coordinates
    attached.owner

constructive_injectivity BoundaryData

/-- An original affine owner with its reciprocal scaling and cap coordinates at its actual inverse.
The source condition records the domain at which the owner was admitted. -/
abbrev SourcePoint (cap : ReciprocalInnerInverse.Data curve collar) (source : Gaussian)
    (original : SquareRootContinuationChain.Owner (curve.polynomial.eval source)) (condition : Prop) :=
  BoundaryData (original.certificate original.parameterNonzero) (factor genus source)
    (HyperellipticReciprocal.polynomial curve) source⁻¹ condition (Overlap cap source⁻¹)

open Projective

namespace SourcePoint

/-- Interpret a saved exterior reading at any equivalent affine source, carrying the supplied winding sheet.
The reciprocal quotient consumes the supplied regular channel at the cached coordinate. -/
@[expose] def ofReading {x : Line.GaussianLine} (cap : ReciprocalInnerInverse.Data curve collar)
    (reading : ExteriorReading curve x) {source : Gaussian}
    (same : x.Equivalent (Line.Proj.affine source))
    (original : SquareRootContinuationChain.Owner (curve.polynomial.eval source))
    (regular : DiskPoint cap reading.coordinate.value := reading.atCap cap) :
    SourcePoint cap source original (ReciprocalExteriorCollar.Exterior curve x) := by
  have cross : x.p = source * x.q := (Data.Gaussian.Basic.mul_one _).symm.trans same
  have nonzero : source ≠ 0 := fun zero => reading.numerator (cross.trans (by rw [zero, Data.Gaussian.Basic.zero_mul]))
  have inverse : x.q / x.p = source⁻¹ := by
    apply Line.Gaussian.Proj.affineReading_eq_of_equivalent (point := ⟨x.q, x.p⟩) reading.numerator
    change x.q * 1 = source⁻¹ * x.p
    rw [cross, ← Data.Gaussian.Basic.mul_assoc, Data.Gaussian.Basic.Canonical.inv_mul_cancel source nonzero,
      Data.Gaussian.Basic.one_mul, Data.Gaussian.Basic.mul_one]
  let scaled := ReciprocalRootNames.ofOwner curve source nonzero original
  let attached := ReciprocalRootOwners.attach scaled
  exact ⟨reading.outside, scaled, attached,
    Overlap.ofPoint (reading.coordinate.eq.trans inverse ▸ regular) attached.owner⟩

/-- The differential coefficient retains the reciprocal Jacobian sign and is operationally tied to the original affine
root, at its actual point. -/
@[expose] def coefficient_transport {condition : Prop}
    {original : SquareRootContinuationChain.Owner (curve.polynomial.eval source)}
    (point : SourcePoint cap source original condition) (differential : Differential genus)
    (owned : ReciprocalRootOwners.Coefficient point.scaled differential) :
    NamedEquivalent (ReciprocalRootOwners.coefficient owned).name
      (mul (exact (-(source ^ 2))) (Value.differentialValue
        differential source
        (original.certificate original.parameterNonzero).value (original.certificate
          original.parameterNonzero).apart)).name :=
  ReciprocalRootOwners.coefficient_transport differential source owned

end SourcePoint

/-- The original boundary occurrence retains its square-side evidence as well as the reciprocal winding owner. -/
abbrev BoundaryPoint (cap : ReciprocalInnerInverse.Data curve collar) (source : Gaussian)
    (original : SquareRootContinuationChain.Owner (curve.polynomial.eval source)) :=
  SourcePoint cap source original (Boundary.OnBoxBoundary (Cuts.Ambient curve) source)

namespace BoundaryPoint

export SourcePoint (coefficient_transport)

/-- Retain the original affine boundary owner, its reciprocal root scaling and actual inverse-point disk coordinates. -/
@[expose] def build (cap : ReciprocalInnerInverse.Data curve collar) {source : Gaussian}
    (boundary : Boundary.OnBoxBoundary (Cuts.Ambient curve) source)
    (original : SquareRootContinuationChain.Owner (curve.polynomial.eval source)) :
      BoundaryPoint cap source original :=
  let reading := ExteriorReading.build curve (Line.Gaussian.Proj.affine_hasNonzeroCoordinate source)
    (ReciprocalExteriorCollar.boundary_exterior curve boundary)
  let point := SourcePoint.ofReading cap reading rfl original
  ⟨boundary, point.scaled, point.attached, point.coordinates⟩

end BoundaryPoint

namespace Overlap

/-- Consume the reciprocal owner already retained by a source-boundary reading. The source point is the prepared cell's
actual inverse centre. -/
@[expose] def ofPrepared (cap : ReciprocalInnerInverse.Data curve collar)
    {differential : Differential genus} {parent : PreparedSubdivisionModelCore.CenteredEdge curve
      differential}
    {boundary : PreparedBoundarySegments.ParentOnBoundary parent (Cuts.Ambient curve)}
    (attached : PreparedReciprocalSamples.Attachment parent boundary) :
    Overlap cap (parent.edge.point 0)⁻¹ attached.owner :=
  ofPoint (atInverseBoundary cap (boundary.point
    parent.edge.baseInside)) attached.owner

end Overlap
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Coordinates
