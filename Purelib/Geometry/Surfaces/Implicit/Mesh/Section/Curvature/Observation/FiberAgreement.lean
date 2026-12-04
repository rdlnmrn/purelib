module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.FiberAgreement
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMap.Projective.Transversal
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Paired projective curvature evaluated on the same original ambient sample -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CrossingSample

open GaussMap (projectiveAreaSlice projectiveCoordinates projectiveGraphJacobian projectionScale targetAreaReading
  targetAreaReading_eq_projectionScale)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {firstPrepared : Prepared firstInput equation} {lastPrepared : Prepared lastInput equation}
  {firstFace : Fin firstPrepared.flat.faceCount} {lastFace : Fin lastPrepared.flat.faceCount}
  {firstWeights lastWeights : Fin 3 → Rational}
  {first : FaceLift firstPrepared firstFace firstWeights} {last : FaceLift lastPrepared lastFace lastWeights}
  {firstRanges : DerivativeRanges equation (firstInput.partition.leaves.get (divNat first.cell))}
  {lastRanges : DerivativeRanges equation (lastInput.partition.leaves.get (divNat last.cell))}

/-- At the same physical sample, the paired curvature reading has one common intrinsic factor.

The two original crossing frames and the two supplied coordinate area
factors remain distinct. The original polynomial supplies the same
derivatives, so the signed subtraction of the two horizontal frame
scales occurs before multiplication by the common curvature density.
-/
public theorem targetAreaDifference_eq_of_point_eq {firstDepth lastDepth : Nat}
    (left : first.CrossingSample firstDepth) (right : last.CrossingSample lastDepth)
    (firstJet : PolynomialJet firstRanges) (lastJet : PolynomialJet lastRanges)
    (same : ∀ axis, left.point axis = right.point axis) (quarter : QuarterPeriod.Quadrature)
    (leftWeight rightWeight : Rational) :
    let g := PolynomialJet.gradient firstRanges 2 left.point
    let h := firstJet.hessian 2 left.point
    let a := first.chartTangent 0 left.bracket.interval.lower
    let b := first.chartTangent 1 left.bracket.interval.lower
    let c := last.chartTangent 0 right.bracket.interval.lower
    let d := last.chartTangent 1 right.bracket.interval.lower
    let intrinsic := projectiveGraphJacobian g h *
      Cell.taggedReading quarter.cells (projectiveAreaSlice (projectiveCoordinates g))
    leftWeight * targetAreaReading quarter g first.clockDirection a b h -
      rightWeight * targetAreaReading quarter (PolynomialJet.gradient lastRanges 2 right.point)
        last.clockDirection c d (lastJet.hessian 2 right.point) =
      (leftWeight * ratAbs (projectionScale g first.clockDirection a b) -
        rightWeight * ratAbs (projectionScale g last.clockDirection c d)) * intrinsic := by
  intro g h a b c d intrinsic
  have jet := left.jet_eq_of_point_eq right firstJet lastJet 2 same
  rw [← jet.1, ← jet.2]
  rw [targetAreaReading_eq_projectionScale, targetAreaReading_eq_projectionScale]
  unfold intrinsic g h
  ring1

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CrossingSample
