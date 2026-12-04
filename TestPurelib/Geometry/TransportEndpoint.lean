module

import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.Coframe
import Purelib.Algebra.Quadratic.Pair.Norm.Positive

namespace TestPurelib.Geometry.TransportEndpoint

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Geometry.Plane.Metric.Connection.Transport.Word
open Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path
open Purelib.Integration.Partition (Interval)

variable {parameter : Rational} {leftScalar rightScalar : RationalFunction 2} {leftBase rightBase : RationalMap}
  {leftPath : RationalMap.Horizontal leftBase 0} {rightPath : RationalMap.Horizontal rightBase 0}
  {leftSource : leftPath.curve.Differential} {rightSource : rightPath.curve.Differential}
  {leftCoefficient rightCoefficient : Rational → Rational} {leftFamily rightFamily : Rational → RationalMap}
  {leftBank : Bank leftScalar leftPath leftSource leftCoefficient (Step.Gram.rotation parameter)
    (Quadratic.multiply parameter) leftFamily}
  {rightBank : Bank rightScalar rightPath rightSource rightCoefficient (Step.Gram.rotation parameter)
    (Quadratic.multiply parameter) rightFamily}

/-- An already saved next column is adopted at the nonzero original preceding endpoint. -/
example (left : Path leftBank) (right : Path rightBank) (positive : 0 < parameter)
    (leftNormalizers : Normalizers left)
    (defined : ∀ index : Index leftBank, (leftNormalizers.get index).val.Defined
      (Point.environment (⟨(left.entry index).interval.finish, 0⟩ : Point Rational)))
    (normalizerPositive : ∀ index : Index leftBank, 0 < (leftNormalizers.get index).val.eval
      (Point.environment (⟨(left.entry index).interval.finish, 0⟩ : Point Rational)))
    (initial : Point Rational) (initialNonzero : initial ≠ ⟨0, 0⟩)
    (metric : Field) (density : RationalFunction 2) (normalizers : Normalizers right)
    {preparations : Preparations right} (rotations : Rotations right preparations)
    (rows : FieldOptions right metric density normalizers rotations (left.coframeEndpoint initial))
    (saved : Fields right metric density normalizers rotations (left.coframeEndpoint initial)) :
    left.coframeEndpoint initial ≠ ⟨0, 0⟩ ∧
      right.prepareFields metric density normalizers rotations (left.coframeEndpoint initial) rows (some saved) =
        saved :=
  ⟨left.coframeEndpoint_nonzero positive leftNormalizers defined normalizerPositive initial initialNonzero,
    right.prepareFields_some metric density normalizers rotations (left.coframeEndpoint initial) rows saved⟩

end TestPurelib.Geometry.TransportEndpoint
