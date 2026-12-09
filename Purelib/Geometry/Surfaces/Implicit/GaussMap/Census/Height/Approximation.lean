module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Height
import Purelib.Data.Fin.Check

/-! # Named critical height indices from actual rational near-center observations -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Dense.Rational.Bounds.Taylor.Zero (cubicRemainderBound)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing Incidence LinkOrder VertexLink)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
  {system : NormalEquations equation ray} {point : Vector3 Rational}

namespace NamedPreimage

set_option genInjectivity false in
/-- Inclusion, residual and derivative readback laws for `HeightModel`. -/
public structure HeightModelLaws (name : NamedPreimage system box) (point : Vector3 Rational)
    (residuals : Vector3 Rational) {first : DerivativeRanges equation box} (jet : PolynomialJet first)
    (pivot : Rational) (ambient : Matrix3 Rational) (form : Gram Rational) : Prop where
  /-- The original finite sample is in the name's closed cell. -/
  inside : box.Contains (spatialCoordinate point)
  /-- The retained residual vector reads the original normal system. -/
  residuals_eq : residuals = PolynomialSystem.evaluate system.rows point
  /-- Every original residual fits the name's original inward cutoff. -/
  small : ∀ axis, ratAbs (spatialCoordinate residuals axis) ≤ name.residualCutoff
  /-- The saved pivot uses the same original third partial. -/
  pivot_eq : pivot = system.pivot.eval (spatialCoordinate point)
  /-- The retained Hessian is the original jet's evaluation at that sample. -/
  ambient_eq : ambient = jet.hessian 2 (spatialCoordinate point)
  /-- The form is the actual Hessian pulled back through the chosen normal direction. -/
  form_eq : form = Transversal.hessianForm ⟨ray.x, ray.y, 1⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ambient

set_option genInjectivity false in
/-- A rational Hessian model at an actual sufficiently accurate observation of a named preimage.

The point belongs to the original cell and pays its original normal residual
cutoff. The caches keep the original system residuals, original ambient
derivatives, and their restriction to the chosen projective normal plane.
-/
public structure HeightModel (name : NamedPreimage system box) (point : Vector3 Rational) where
  /-- The original three polynomials evaluated at exactly this point. -/
  residuals : Vector3 Rational
  /-- The original first derivative owner. -/
  first : DerivativeRanges equation box
  /-- The original second derivative owner. -/
  jet : PolynomialJet first
  /-- The original third partial at the actual center sample. -/
  pivot : Rational
  /-- The actual ambient Hessian at the original center. -/
  ambient : Matrix3 Rational
  /-- The rational form on the two coordinates in the chosen normal plane. -/
  form : Gram Rational
  /-- Inclusion, residual and derivative readback laws for the retained caches. -/
  laws : HeightModelLaws name point residuals jet pivot ambient form

set_option genInjectivity false in
/-- Inspect the actual residuals before using the rational observation as the center of a height model. -/
public inductive HeightModelInspection (name : NamedPreimage system box) (point : Vector3 Rational) where
  /-- The actual sampled normal equation exceeds the original inward cutoff. -/
  | residual (sample : Vector3 Rational) (read : sample = PolynomialSystem.evaluate system.rows point)
      (axis : Fin 3) (large : ¬ ratAbs (spatialCoordinate sample axis) ≤ name.residualCutoff)
  /-- The named preimage's original residual guard admitted the rational center and its height model. -/
  | prepared (model : HeightModel name point)

namespace HeightModel

variable {name : NamedPreimage system box}

/-- The original finite sample is in the name's closed cell. -/
public theorem inside (model : HeightModel name point) : box.Contains (spatialCoordinate point) :=
  model.laws.inside

/-- The retained residual vector reads the original normal system. -/
public theorem residuals_eq (model : HeightModel name point) :
    model.residuals = PolynomialSystem.evaluate system.rows point :=
  model.laws.residuals_eq

/-- Every original residual fits the name's original inward cutoff. -/
public theorem small (model : HeightModel name point) :
    ∀ axis, ratAbs (spatialCoordinate model.residuals axis) ≤ name.residualCutoff :=
  model.laws.small

/-- The saved pivot uses the same original third partial. -/
public theorem pivot_eq (model : HeightModel name point) :
    model.pivot = system.pivot.eval (spatialCoordinate point) :=
  model.laws.pivot_eq

/-- The retained Hessian is the original jet's evaluation at that sample. -/
public theorem ambient_eq (model : HeightModel name point) :
    model.ambient = model.jet.hessian 2 (spatialCoordinate point) :=
  model.laws.ambient_eq

/-- The form is the actual Hessian pulled back through the chosen normal direction. -/
public theorem form_eq (model : HeightModel name point) :
    model.form = Transversal.hessianForm ⟨ray.x, ray.y, 1⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ model.ambient :=
  model.laws.form_eq

/-- Prepare the rational model using each original residual once at the supplied point. -/
public def inspect (name : NamedPreimage system box) (point : Vector3 Rational)
    (inside : box.Contains (spatialCoordinate point)) : HeightModelInspection name point :=
  let sample := PolynomialSystem.evaluate system.rows point
  match FiniteCheck.check (fun axis => ratAbs (spatialCoordinate sample axis) ≤ name.residualCutoff) with
  | .invalid axis large => .residual sample rfl axis large
  | .valid small =>
    let first := DerivativeRanges.ofEquation equation box
    let jet := PolynomialJet.ofRanges first
    let pivot := system.pivot.eval (spatialCoordinate point)
    let ambient := jet.hessian 2 (spatialCoordinate point)
    let form := Transversal.hessianForm ⟨ray.x, ray.y, 1⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ambient
    .prepared ⟨sample, first, jet, pivot, ambient, form, ⟨inside, rfl, small, rfl, rfl, rfl⟩⟩

/-- The retained rational observation has the original named leaf's strict physical ownership. -/
public theorem strictInside (model : HeightModel name point) : box.StrictContains (spatialCoordinate point) :=
  name.strict_of_residual model.inside name.residualCutoff_pos.le le_rfl
    (fun axis => model.residuals_eq ▸ model.small axis)

/-- The strict named pivot enclosure excludes zero at the actual rational sample. -/
private theorem pivot_nonzero (model : HeightModel name point) : model.pivot ≠ 0 := by
  rw [model.pivot_eq]
  exact name.pivotSign.ne_zero (name.pivot.contains model.inside)

/-- The same signed rational factor scales all actual link predictions at the center. -/
public def factor (model : HeightModel name point) : Rational := (-(1 / 2) : Rational) / model.pivot

/-- The common factor is nonzero because the actual center pivot is nonzero. -/
public theorem factor_nonzero (model : HeightModel name point) : model.factor ≠ 0 := by
  unfold factor
  rw [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
  exact Purelib.Data.Rat.Fraction.Field.mul_ne_zero_direct (by decide +kernel)
    (Purelib.Data.Rat.Fraction.Field.inv_ne_zero_direct model.pivot_nonzero)

/-- The finite error allowance pays the actual chord against the supplied original tangent coordinates.

Both equation endpoints, both center normal residuals multiplied by
their coordinate steps, the cubic coefficient bound, and the difference
between the tangent and physical chord quadratics are retained.
-/
public def bound (model : HeightModel name point) (endpoint : Vector3 Rational) (direction : Point Rational) :
    Rational :=
  let origin := spatialCoordinate point
  let step := system.heightChord point endpoint
  let displacement : Vector3 Rational := ⟨step 0, step 1, step 2⟩
  let chordQ := Graph.pairing model.ambient displacement displacement
  (ratAbs (equation.eval (spatialCoordinate endpoint)) + ratAbs model.residuals.t +
    (ratAbs model.residuals.r * ratAbs (step 0) + ratAbs model.residuals.s * ratAbs (step 1)) +
    cubicRemainderBound (equation.restrictLine origin step) +
    ratAbs ((model.form.quadrance direction - chordQ) / 2)) / ratAbs model.pivot

/-- The actual height difference agrees with the quadratic prediction within the retained allowance. -/
public theorem error_le (model : HeightModel name point) (endpoint : Vector3 Rational)
    (direction : Point Rational) :
    ratAbs (system.height endpoint - system.height point - model.factor * model.form.quadrance direction) ≤
      model.bound endpoint direction := by
  have factor_eq : model.factor * system.pivot.eval (spatialCoordinate point) = -(1 / 2 : Rational) := by
    rw [← model.pivot_eq]
    exact Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ model.pivot_nonzero
  have nonzero : system.pivot.eval (spatialCoordinate point) ≠ 0 := model.pivot_eq ▸ model.pivot_nonzero
  have estimate := system.abs_height_sub_quadratic_le model.jet point endpoint (model.form.quadrance direction)
    model.factor nonzero factor_eq
  have residual := model.residuals_eq.trans (PolynomialSystem.evaluate_eq _ _)
  have surface : model.residuals.t = equation.eval (spatialCoordinate point) := by
    have read := congrArg Vector3.t residual
    change model.residuals.t = system.rows.t.eval (spatialCoordinate point) at read
    exact read.trans (congrArg (fun polynomial : Sparse Rational 3 => polynomial.eval (spatialCoordinate point))
      system.surface_eq)
  have horizontal : model.residuals.r = system.rows.r.eval (spatialCoordinate point) := congrArg Vector3.r residual
  have vertical : model.residuals.s = system.rows.s.eval (spatialCoordinate point) := congrArg Vector3.s residual
  unfold bound
  rw [surface, horizontal, vertical, model.ambient_eq, model.pivot_eq]
  exact estimate

end HeightModel

end NamedPreimage

namespace Census.Named.HeightStar

variable {name : NamedPreimage system box} {vertexCount faceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount} {gluing : Gluing owner} {checked : Incidence gluing}
  {order : LinkOrder owner} {vertex : Fin vertexCount}

/-- Certify a positive named star by the paid definite model at its actual rational mesh center.

The name supplies the original positive orientation. The independently
read rational Hessian must still be definite, and each actual neighboring
point must fit its strict quadratic error margin.
-/
public def ofApproximateDefinite (points : Fin vertexCount → Vector3 Rational)
    (model : NamedPreimage.HeightModel name (points vertex))
    (link : VertexLink checked vertex order) (closed : order.closed = true)
    (strict : Function.Injective (fun v => system.height (points v)))
    (orientation : name.orientationPositive = true) (definite : 0 < model.form.determinant)
    (direction : Corner owner → Point Rational)
    (nonzero : ∀ corner ∈ order.corners, direction corner ≠ ⟨0, 0⟩)
    (paid : ∀ corner ∈ order.corners, model.bound (points corner.next.vertex) (direction corner) <
      ratAbs (model.factor * model.form.quadrance (direction corner))) : HeightStar name owner points where
  vertex := vertex
  inside := model.strictInside
  index_eq := by
    rw [name.contribution_both, orientation]
    exact link.heightIndex_eq_one_of_definiteApproximation closed _ strict model.form definite
      model.factor model.factor_nonzero direction nonzero (fun corner member =>
        (model.error_le (points corner.next.vertex) (direction corner)).trans_lt (paid corner member))

/-- Certify a negative named star by the paid ordered saddle model at its actual rational mesh center.

Every original corner uses its corresponding positive-scale rational
saddle ray, and the strict margins check the actual four neighboring
points. The sign readback comes from the retained negative name.
-/
public def ofApproximateSaddle (points : Fin vertexCount → Vector3 Rational)
    (model : NamedPreimage.HeightModel name (points vertex))
    (link : VertexLink checked vertex order) (closed : order.closed = true)
    (strict : Function.Injective (fun v => system.height (points v)))
    (orientation : name.orientationPositive = false) (saddle : model.form.determinant < 0)
    (corner : Fin 4 → Corner owner) (ordered : order.corners = [corner 0, corner 1, corner 2, corner 3])
    (radius : Fin 4 → Rational) (positive : ∀ index, 0 < radius index)
    (paid : ∀ index,
      let direction := scale (radius index) ((model.form.saddleBasis saddle).val.ray index)
      model.bound (points (corner index).next.vertex) direction <
        ratAbs (model.factor * model.form.quadrance direction)) : HeightStar name owner points where
  vertex := vertex
  inside := model.strictInside
  index_eq := by
    rw [name.contribution_both, orientation]
    exact link.heightIndex_eq_neg_one_of_saddleApproximation closed _ strict model.form saddle
      model.factor model.factor_nonzero corner ordered radius positive (fun index =>
        (model.error_le _ _).trans_lt (paid index))

end Census.Named.HeightStar

end Purelib.Geometry.Surfaces.Implicit.GaussMap
