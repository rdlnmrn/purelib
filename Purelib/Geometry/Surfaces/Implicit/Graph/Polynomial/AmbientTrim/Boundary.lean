module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial.AmbientTrim
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact

/-! # Physical orientation and shared contact brackets of original ambient graph trims -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

/-- Lift the original pivot fiber to its exact point on the original polynomial graph. -/
@[expose] public def liftTrimFiber (height : Sparse Rational 2) (normal : Fin 3) (axis : Axis)
    (clock parameter : Rational) : Vector3 Rational :=
  let tag := fiberPoint axis clock parameter
  polynomialPosition height normal ⟨tag.re, tag.im⟩

/-- The oriented fiber evaluator is the literal ambient polynomial on the original lifted fiber. -/
public theorem ambientFiberValue_eq (height : Sparse Rational 2) (normal : Fin 3) (ambient : Sparse Rational 3)
    (axis : Axis) (rising : Bool) (clock parameter : Rational) :
    fiberValue (ambientTrimPolynomial height normal ambient) axis rising clock parameter =
      orientedValue rising (ambient.eval (ambientCoordinate (liftTrimFiber height normal axis clock parameter))) :=
  congrArg (orientedValue rising) (ambientTrimPolynomial_eval height normal ambient (fiberPoint axis clock parameter))

/-- The actual retained bracket compares two original lifted endpoint signs in the same ambient orientation. -/
public theorem ambientFiberBracket_signs (height : Sparse Rational 2) (normal : Fin 3) (ambient : Sparse Rational 3)
    (axis : Axis) (rising : Bool) (clock : Rational)
    (saved : Bracket (fiberValue (ambientTrimPolynomial height normal ambient) axis rising clock) 0) :
    orientedValue rising
      (ambient.eval (ambientCoordinate (liftTrimFiber height normal axis clock saved.interval.lower))) ≤ 0 ∧
    0 ≤ orientedValue rising
      (ambient.eval (ambientCoordinate (liftTrimFiber height normal axis clock saved.interval.upper))) := by
  rw [← ambientFiberValue_eq, ← ambientFiberValue_eq, ← saved.lower_eq, ← saved.upper_eq]
  exact ⟨saved.below, saved.above⟩

/-- The two physically lifted rational observations bounding an original fiber endpoint. -/
public def liftedFiberBounds (height : Sparse Rational 2) (normal : Fin 3) (axis : Axis)
    (clock : Rational) (span : Bounds) : Vector3 Rational × Vector3 Rational :=
  (liftTrimFiber height normal axis clock span.lower, liftTrimFiber height normal axis clock span.upper)

/-- Equal-depth neighboring contacts name exactly the same pair of physical graph observations. -/
public theorem shared_liftedFiberBounds (height : Sparse Rational 2) (normal : Fin 3)
    (ambient : Sparse Rational 3) {source} {axis : Axis} {depth : Nat}
    {first last : ClipCell (ambientTrimPolynomial height normal ambient) source}
    (left : ContactArc first axis depth) (right : ContactArc last axis depth)
    (pivotEq : axisSpan axis first.sample.box = axisSpan axis last.sample.box)
    (seam : (axisSpan axis.other first.sample.box).upper = (axisSpan axis.other last.sample.box).lower) :
    liftedFiberBounds height normal axis (axisSpan axis.other first.sample.box).upper left.upper.interval =
      liftedFiberBounds height normal axis (axisSpan axis.other last.sample.box).lower right.lower.interval :=
  congrArg₂ (liftedFiberBounds height normal axis) seam (left.shared_interval right pivotEq seam)

end Purelib.Geometry.Surfaces.Implicit.Graph
