module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundary

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.RationalFunctions.Curve.Basic
import Purelib.RationalFunctions.Multivariate.Identity
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Data.Gaussian.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves.Perimeter

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.RationalMap (Horizontal)
open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The three retained source position curves read the same original face-coordinate side values. -/
private theorem side_point (side : Fin 3) (time : Rational) :
    (sources.get side).curve.point time =
      ⟨((reference.inputs 1).points side).x + time *
        (((reference.inputs 1).points (Corner.nextPosition side)).x - ((reference.inputs 1).points side).x),
        ((reference.inputs 1).points side).y + time *
        (((reference.inputs 1).points (Corner.nextPosition side)).y - ((reference.inputs 1).points side).y)⟩ := by
  let environment : Fin 2 → Rational := Point.environment (⟨time, 0⟩ : Point Rational)
  let formula (first last : Rational) : RationalFunction 2 := RationalFunction.add (RationalFunction.constant first)
    (RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.constant (last - first)))
  have coordinateDefined : (RationalFunction.coordinate (0 : Fin 2)).Defined environment :=
    RationalFunction.defined_ofPolynomial environment _
  have defined (first last : Rational) : (formula first last).Defined environment :=
    RationalFunction.defined_add environment _ _ (RationalFunction.defined_constant environment first)
      (RationalFunction.defined_mul environment _ _ (coordinateDefined)
        (RationalFunction.defined_constant environment (last - first)))
  have reading (first last : Rational) : (formula first last).eval environment = first + time * (last - first) := by
    dsimp only [formula]
    rewrite [RationalFunction.eval_add environment _ _ (RationalFunction.defined_constant environment first)
      (RationalFunction.defined_mul environment _ _ (coordinateDefined)
        (RationalFunction.defined_constant environment (last - first))),
      RationalFunction.eval_mul, RationalFunction.eval_constant, RationalFunction.eval_constant,
      RationalFunction.eval_coordinate]
    rfl
  have first := (coordinate_identities side).1.eval environment (source_defined side time).1
    (defined ((reference.inputs 1).points side).x
      ((reference.inputs 1).points (Corner.nextPosition side)).x)
  have last := (coordinate_identities side).2.eval environment (source_defined side time).2
    (defined ((reference.inputs 1).points side).y
      ((reference.inputs 1).points (Corner.nextPosition side)).y)
  apply ((sources.get side).point time (source_defined side time)).trans
  exact Basic.ext (first.trans (reading _ _)) (last.trans (reading _ _))

/-- The same three source-side objects retain their original domains and numbered native face endpoints.

The two old side objects and the retained diagonal remain their original
Horizontal parents. This certifies only their native source endpoints;
the independently owned nonlinear image curves keep their original
composition readbacks and are not identified with these native points.
-/
public theorem side_endpoints : (reference.inputs 1).SideEndpoints
    (fun side => (sources.get side).curve) (fun _ => 0) (fun _ => 1)
    (fun side time => (maps.get side).Defined (⟨time, 0⟩ : Point Rational)) := by
  apply FaceData.SideEndpoints.ofReadbacks (fun side time domain => (sources.get side).defined time domain)
    (fun side => source_defined side 0) (fun side => source_defined side 1)
  · intro side
    apply (side_point side 0).trans
    apply Basic.ext <;> change _ + 0 * _ = _ <;> ring1
  · intro side
    apply (side_point side 1).trans
    apply Basic.ext <;> change _ + 1 * (_ - _) = _ <;> ring1

end Jacobian.Boundary.SurfaceReference.Triangle.Curves.Perimeter

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
