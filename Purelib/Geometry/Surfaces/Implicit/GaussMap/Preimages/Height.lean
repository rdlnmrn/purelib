module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Hessian
public import Purelib.Topology.Surface.Triangulation.Height.Quadrance
-- Read the actual retained preimage rays as the original Hessian's saddle basis.

/-! # Discrete height indices paid by the original Gauss preimage Hessian -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.SignedPreimage

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Sign.Basic (sign sign_eq_one_iff sign_eq_neg_one_iff sign_of_pos sign_of_neg)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing Incidence LinkOrder VertexLink)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box} {system : NormalEquations equation ray}
  {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- A paid definite link has the local index of its original positive-cofactor Gauss preimage.

The quadratic model is the preimage's own tangent Hessian. The common
signed factor and strict error need only certify the actual link heights.
-/
public theorem heightIndex_eq_cofactorSign_of_definiteLink (saved : SignedPreimage system box)
    (positive : 0 < NormalEquations.cofactor saved.jet saved.point)
    (link : VertexLink checked vertex order) (closed : order.closed = true)
    (height : Fin vertexCount → Rational) (strict : Function.Injective height)
    (factor : Rational) (nonzeroFactor : factor ≠ 0) (direction : Corner owner → Point Rational)
    (nonzero : ∀ corner ∈ order.corners, direction corner ≠ ⟨0, 0⟩)
    (paid : ∀ corner ∈ order.corners,
      let model := factor * saved.hessianForm.quadrance (direction corner)
      ratAbs (height corner.next.vertex - height vertex - model) < ratAbs model) :
    owner.heightIndex height vertex = sign (NormalEquations.cofactor saved.jet saved.point) := by
  have determinant := sign_eq_one_iff.mp (saved.hessianForm_sign.trans (sign_of_pos positive))
  exact (link.heightIndex_eq_one_of_definiteApproximation closed height strict saved.hessianForm determinant
    factor nonzeroFactor direction nonzero paid).trans (sign_of_pos positive).symm

/-- A paid ordered saddle link has the local index of its original negative-cofactor Gauss preimage.

Each actual corner samples its original signed saddle ray at a positive
rational radius. The strict error preserves both alternating patterns
under a common nonzero signed factor.
-/
public theorem heightIndex_eq_cofactorSign_of_saddleLink (saved : SignedPreimage system box)
    (negative : NormalEquations.cofactor saved.jet saved.point < 0)
    (link : VertexLink checked vertex order) (closed : order.closed = true)
    (height : Fin vertexCount → Rational) (strict : Function.Injective height)
    (factor : Rational) (nonzeroFactor : factor ≠ 0) (corner : Fin 4 → Corner owner)
    (ordered : order.corners = [corner 0, corner 1, corner 2, corner 3])
    (radius : Fin 4 → Rational) (positiveRadius : ∀ index, 0 < radius index)
    (paid : ∀ index,
      let model := factor * saved.hessianForm.quadrance (scale (radius index) ((saved.saddleRays negative).val.ray
        index))
      ratAbs (height (corner index).next.vertex - height vertex - model) < ratAbs model) :
    owner.heightIndex height vertex = sign (NormalEquations.cofactor saved.jet saved.point) := by
  have determinant := sign_eq_neg_one_iff.mp (saved.hessianForm_sign.trans (sign_of_neg negative))
  exact (link.heightIndex_eq_neg_one_of_saddleApproximation closed height strict saved.hessianForm determinant
    factor nonzeroFactor corner ordered radius positiveRadius paid).trans (sign_of_neg negative).symm

end Purelib.Geometry.Surfaces.Implicit.GaussMap.SignedPreimage
