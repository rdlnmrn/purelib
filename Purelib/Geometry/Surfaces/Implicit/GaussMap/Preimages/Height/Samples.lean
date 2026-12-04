module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Height
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Height
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Paid height observations on the actual preimage and its physical chords -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_pos_direct)
open Purelib.Data.Rat.Sign.Basic (sign)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Dense.Rational.Bounds.Taylor.Zero (cubicRemainderBound)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing Incidence LinkOrder VertexLink)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
  {system : NormalEquations equation ray}

/-- Read the physical height in the original projective normal direction. -/
public def NormalEquations.height (_system : NormalEquations equation ray) (point : Vector3 Rational) : Rational :=
  ray.x * point.t + ray.y * point.r + point.s

/-- The physical height reads the fixed ray's actual three ambient coefficients. -/
public theorem NormalEquations.height_eq (system : NormalEquations equation ray) (point : Vector3 Rational) :
    system.height point = ray.x * point.t + ray.y * point.r + point.s := (rfl)

namespace NormalEquations

/-- The coordinate displacement on the actual physical chord. -/
public def heightChord (_system : NormalEquations equation ray) (center point : Vector3 Rational) : Fin 3 → Rational :=
  fun axis => spatialCoordinate point axis - spatialCoordinate center axis

/-- Pay the actual rational height error of a quadratic model at any nonzero-pivot observation.

The center and endpoint need not solve the original surface equation.
The budget also keeps the original two cleared normal residuals at the
center, the cubic coefficient error and the chosen quadratic correction.
-/
public theorem abs_height_sub_quadratic_le (system : NormalEquations equation ray)
    {first : DerivativeRanges equation box} (jet : PolynomialJet first)
    (center point : Vector3 Rational) (tangentQ factor : Rational)
    (nonzero : system.pivot.eval (spatialCoordinate center) ≠ 0)
    (factor_eq : factor * system.pivot.eval (spatialCoordinate center) = -(1 / 2 : Rational)) :
    let origin := spatialCoordinate center
    let step := system.heightChord center point
    let displacement : Vector3 Rational := ⟨step 0, step 1, step 2⟩
    let chordQ := Graph.pairing (jet.hessian 2 origin) displacement displacement
    ratAbs (system.height point - system.height center - factor * tangentQ) ≤
      (ratAbs (equation.eval (spatialCoordinate point)) + ratAbs (equation.eval origin) +
        (ratAbs (system.rows.r.eval origin) * ratAbs (step 0) + ratAbs (system.rows.s.eval origin) * ratAbs (step 1)) +
        cubicRemainderBound (equation.restrictLine origin step) + ratAbs ((tangentQ - chordQ) / 2)) /
      ratAbs (system.pivot.eval origin) := by
  let origin := spatialCoordinate center
  let step := system.heightChord center point
  let displacement : Vector3 Rational := ⟨step 0, step 1, step 2⟩
  let chordQ := Graph.pairing (jet.hessian 2 origin) displacement displacement
  let physical := system.height point - system.height center
  let endpoint := ratAbs (equation.eval (spatialCoordinate point))
  have endpoint_eq : equation.eval (fun axis => origin axis + (1 : Rational) * step axis) =
      equation.eval (spatialCoordinate point) := by
    apply equation.eval_congr
    intro axis
    change origin axis + 1 * (spatialCoordinate point axis - origin axis) = spatialCoordinate point axis
    ring1
  have physical_eq : ray.x * step 0 + ray.y * step 1 + step 2 = physical := by
    change ray.x * (point.t - center.t) + ray.y * (point.r - center.r) + (point.s - center.s) =
      (ray.x * point.t + ray.y * point.r + point.s) -
        (ray.x * center.t + ray.y * center.r + center.s)
    ring1
  have ambient := system.abs_height_add_hessian_le jet origin step 1 (by decide +kernel)
  change ratAbs (system.pivot.eval origin * (ray.x * step 0 + ray.y * step 1 + step 2) * 1 +
      chordQ * (1 : Rational) ^ 2 / 2) ≤
    ratAbs (equation.eval (fun axis => origin axis + (1 : Rational) * step axis)) + ratAbs (equation.eval origin) +
      (ratAbs (system.rows.r.eval origin) * ratAbs (step 0) + ratAbs (system.rows.s.eval origin) * ratAbs (step 1)) *
        ratAbs 1 + cubicRemainderBound (equation.restrictLine origin step) * ratAbs 1 ^ 3 at ambient
  rw [endpoint_eq, physical_eq] at ambient
  simp only [show ratAbs (1 : Rational) = 1 by decide +kernel, one_pow, mul_one] at ambient
  have translated : system.pivot.eval origin * physical + tangentQ / 2 =
      (system.pivot.eval origin * physical + chordQ / 2) + (tangentQ - chordQ) / 2 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have combined : ratAbs (system.pivot.eval origin * physical + tangentQ / 2) ≤
      endpoint + ratAbs (equation.eval origin) +
        (ratAbs (system.rows.r.eval origin) * ratAbs (step 0) + ratAbs (system.rows.s.eval origin) * ratAbs (step 1)) +
        cubicRemainderBound (equation.restrictLine origin step) + ratAbs ((tangentQ - chordQ) / 2) := by
    rw [translated]
    exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct ambient le_rfl)
  have scaled : system.pivot.eval origin * (physical - factor * tangentQ) =
      system.pivot.eval origin * physical + tangentQ / 2 := by
    calc
      _ = system.pivot.eval origin * physical - (factor * system.pivot.eval origin) * tangentQ := by ring1
      _ = _ := by
        rw [factor_eq]
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
  rw [← scaled, abs_mul_direct, mul_comm (ratAbs (system.pivot.eval origin))] at combined
  exact (Field.le_div_iff_pos (abs_pos_direct nonzero)).mpr combined

end NormalEquations

namespace SignedPreimage

/-- The actual coordinate displacement from the saved preimage to the observed ambient point. -/
private def chord (saved : SignedPreimage system box) (point : Vector3 Rational) : Fin 3 → Rational :=
  system.heightChord saved.point point

/-- The original nonzero third derivative at the saved exact preimage. -/
private def pivot (saved : SignedPreimage system box) : Rational :=
  system.pivot.eval (spatialCoordinate saved.point)

/-- The saved original hemisphere excludes zero for this same pivot. -/
private theorem pivot_nonzero (saved : SignedPreimage system box) : saved.pivot ≠ 0 :=
  saved.side.ne_zero ⟨le_rfl, le_rfl⟩

/-- The common signed factor of the original tangent quadratic in the physical height model. -/
public def heightFactor (saved : SignedPreimage system box) : Rational :=
  (-(1 / 2) : Rational) / saved.pivot

/-- Multiplying by the original signed pivot reads negative one half. -/
private theorem heightFactor_mul_pivot (saved : SignedPreimage system box) :
    saved.heightFactor * saved.pivot = -(1 / 2 : Rational) :=
  Fraction.Field.div_mul_cancel_of_ne _ _ saved.pivot_nonzero

/-- The common height factor is nonzero. -/
public theorem heightFactor_nonzero (saved : SignedPreimage system box) : saved.heightFactor ≠ 0 := by
  intro zero
  have factor := saved.heightFactor_mul_pivot
  rw [zero, zero_mul] at factor
  exact (show (0 : Rational) ≠ -(1 / 2 : Rational) by decide +kernel) factor

/-- The cubic coefficient bound of the same original polynomial restricted to the actual chord. -/
public def heightCubicBound (saved : SignedPreimage system box) (point : Vector3 Rational) : Rational :=
  cubicRemainderBound (equation.restrictLine (spatialCoordinate saved.point) (saved.chord point))

/-- The correction from the actual chord quadratic to the supplied original tangent direction. -/
public def heightTangentError (saved : SignedPreimage system box) (point : Vector3 Rational)
    (direction : Point Rational) : Rational :=
  let step := saved.chord point
  let displacement : Vector3 Rational := ⟨step 0, step 1, step 2⟩
  let hessian := saved.jet.hessian 2 (spatialCoordinate saved.point)
  ratAbs ((saved.hessianForm.quadrance direction - Graph.pairing hessian displacement displacement) / 2)

/-- The original endpoint residual, cubic error, and normal-to-tangent correction pay the height approximation. -/
public def heightErrorBound (saved : SignedPreimage system box) (point : Vector3 Rational)
    (direction : Point Rational) : Rational :=
  (ratAbs (equation.eval (spatialCoordinate point)) + saved.heightCubicBound point +
    saved.heightTangentError point direction) / ratAbs saved.pivot

/-- Pay the scaled tangent prediction on the actual physical endpoint.

The original implicit and normal equations vanish at the saved preimage.
The observed endpoint may have a residual, which is retained in its own
original polynomial value.
-/
public theorem heightError_le (saved : SignedPreimage system box) (point : Vector3 Rational)
    (direction : Point Rational) :
    ratAbs (system.height point - system.height saved.point - saved.heightFactor *
      saved.hessianForm.quadrance direction) ≤ saved.heightErrorBound point direction := by
  have payoff := system.abs_height_sub_quadratic_le saved.jet saved.point point
    (saved.hessianForm.quadrance direction) saved.heightFactor saved.pivot_nonzero saved.heightFactor_mul_pivot
  let origin := spatialCoordinate saved.point
  let step := saved.chord point
  have zeros := saved.zero
  rw [PolynomialSystem.evaluate_eq] at zeros
  have first : system.rows.r.eval origin = 0 := congrArg Vector3.r zeros
  have last : system.rows.s.eval origin = 0 := congrArg Vector3.s zeros
  change _ ≤ (ratAbs (equation.eval (spatialCoordinate point)) + ratAbs (equation.eval origin) +
    (ratAbs (system.rows.r.eval origin) * ratAbs (step 0) + ratAbs (system.rows.s.eval origin) * ratAbs (step 1)) +
    saved.heightCubicBound point + saved.heightTangentError point direction) / ratAbs saved.pivot at payoff
  rw [saved.readback.1, first, last] at payoff
  simp only [show ratAbs (0 : Rational) = 0 by decide +kernel, zero_mul, add_zero] at payoff
  exact payoff

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- Certify the original local Euler index from actual definite-link endpoint observations. -/
public theorem heightIndex_eq_cofactorSign_of_definiteSamples (saved : SignedPreimage system box)
    (positive : 0 < NormalEquations.cofactor saved.jet saved.point)
    (link : VertexLink checked vertex order) (closed : order.closed = true)
    (points : Fin vertexCount → Vector3 Rational) (center : points vertex = saved.point)
    (strict : Function.Injective (fun vertex => system.height (points vertex)))
    (direction : Corner owner → Point Rational)
    (nonzero : ∀ corner ∈ order.corners, direction corner ≠ ⟨0, 0⟩)
    (paid : ∀ corner ∈ order.corners,
      saved.heightErrorBound (points corner.next.vertex) (direction corner) <
        ratAbs (saved.heightFactor * saved.hessianForm.quadrance (direction corner))) :
    owner.heightIndex (fun vertex => system.height (points vertex)) vertex =
      sign (NormalEquations.cofactor saved.jet saved.point) := by
  apply saved.heightIndex_eq_cofactorSign_of_definiteLink positive link closed _ strict
    saved.heightFactor saved.heightFactor_nonzero direction nonzero
  intro corner member
  change ratAbs (system.height (points corner.next.vertex) - system.height (points vertex) -
    saved.heightFactor * saved.hessianForm.quadrance (direction corner)) < _
  rw [center]
  exact (saved.heightError_le (points corner.next.vertex) (direction corner)).trans_lt (paid corner member)

/-- Certify the original local Euler index from actual ordered saddle-ray endpoint observations. -/
public theorem heightIndex_eq_cofactorSign_of_saddleSamples (saved : SignedPreimage system box)
    (negative : NormalEquations.cofactor saved.jet saved.point < 0)
    (link : VertexLink checked vertex order) (closed : order.closed = true)
    (points : Fin vertexCount → Vector3 Rational) (center : points vertex = saved.point)
    (strict : Function.Injective (fun vertex => system.height (points vertex)))
    (corner : Fin 4 → Corner owner) (ordered : order.corners = [corner 0, corner 1, corner 2, corner 3])
    (radius : Fin 4 → Rational) (positiveRadius : ∀ index, 0 < radius index)
    (paid : ∀ index,
      let direction := scale (radius index) ((saved.saddleRays negative).val.ray index)
      saved.heightErrorBound (points (corner index).next.vertex) direction <
        ratAbs (saved.heightFactor * saved.hessianForm.quadrance direction)) :
    owner.heightIndex (fun vertex => system.height (points vertex)) vertex =
      sign (NormalEquations.cofactor saved.jet saved.point) := by
  apply saved.heightIndex_eq_cofactorSign_of_saddleLink negative link closed _ strict
    saved.heightFactor saved.heightFactor_nonzero corner ordered radius positiveRadius
  intro index
  let direction := scale (radius index) ((saved.saddleRays negative).val.ray index)
  change ratAbs (system.height (points (corner index).next.vertex) - system.height (points vertex) -
    saved.heightFactor * saved.hessianForm.quadrance direction) < _
  rw [center]
  exact (saved.heightError_le (points (corner index).next.vertex) direction).trans_lt (paid index)

end SignedPreimage

end Purelib.Geometry.Surfaces.Implicit.GaussMap
