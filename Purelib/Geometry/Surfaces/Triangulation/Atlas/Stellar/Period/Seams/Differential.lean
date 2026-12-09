module
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Edge
import Purelib.Geometry.Plane.Point.RationalMap.Affine.Ray

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams
public import Purelib.RationalFunctions.Ascending.Rational.Derivative
import Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Derivative
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring

/-! # Exact affine-edge derivatives of the original chart transition -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast.Path (ofCoordinate)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment environment_zero environment_one)
open Purelib.Geometry.Plane.Point.Vector (scale transform)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation (toDense toDense_eval toDense_derivative)
open Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Basic (ofRational)
open Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Evaluation (eval_ofRational)
open Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Derivative (derivative_ofRational)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The dense curve uses precisely the original real-coefficient quotient tables. -/
private def scalarCurve (program : RationalPolynomial) : RationalCurve :=
  ⟨(toDense (ofRational program.numerator)), (toDense (ofRational program.denominator))⟩

/-- The original denominator reads identically in the dense finite representation. -/
private theorem scalarCurve_defined (program : RationalPolynomial) (time : Rational)
    (defined : program.Defined (ofCoordinate time)) : (scalarCurve program).denominatorAt time ≠ 0 := by
  change ((toDense (ofRational program.denominator))).eval _ ≠ 0
  rewrite [toDense_eval, eval_ofRational]
  exact defined

/-- The same quotient point is retained in the dense finite representation. -/
private theorem scalarCurve_point (program : RationalPolynomial) (time : Rational) :
    (scalarCurve program).point time = program.eval (ofCoordinate time) := by
  change ((toDense (ofRational program.numerator))).eval (ofCoordinate time) *
    (((toDense (ofRational program.denominator))).eval (ofCoordinate time))⁻¹ = _
  rewrite [toDense_eval, eval_ofRational, toDense_eval, eval_ofRational]
  rfl

/-- The same quotient-rule derivative is retained in the dense finite representation. -/
private theorem scalarCurve_tangent (program : RationalPolynomial) (time : Rational) :
    (RationalCurve.Differential.ofCurve (scalarCurve program)).tangent time =
      program.derivativeEval (ofCoordinate time) := by
  rewrite [RationalCurve.Differential.tangent_readback]
  change ((Dense.Gaussian.GCD.derivative (toDense (ofRational program.numerator))).eval (ofCoordinate time) *
      ((toDense (ofRational program.denominator))).eval (ofCoordinate time) -
      ((toDense (ofRational program.numerator))).eval (ofCoordinate time) *
        (Dense.Gaussian.GCD.derivative (toDense (ofRational program.denominator))).eval (ofCoordinate time)) /
      (((toDense (ofRational program.denominator))).eval (ofCoordinate time) *
        ((toDense (ofRational program.denominator))).eval (ofCoordinate time)) = _
  rewrite [toDense_derivative, toDense_derivative, derivative_ofRational, derivative_ofRational]
  repeat rewrite [toDense_eval]
  repeat rewrite [eval_ofRational]
  rfl

/-- A finite quotient identity on the genuine unit interval gives equal formal first derivatives. -/
private theorem scalarDerivative_eq (source target : RationalPolynomial)
    (domains : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      source.Defined (ofCoordinate time) ∧ target.Defined (ofCoordinate time) ∧
        target.eval (ofCoordinate time) = source.eval (ofCoordinate time))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    target.derivativeEval (ofCoordinate time) = source.derivativeEval (ofCoordinate time) := by
  let first := RationalCurve.Differential.ofCurve (scalarCurve source)
  let last := RationalCurve.Differential.ofCurve (scalarCurve target)
  have identified := RationalCurve.Differential.tangent_eq_of_interval first last 0 1 (by decide +kernel)
    (fun t low high =>
      let data := domains t low high
      ⟨scalarCurve_defined source t data.1, scalarCurve_defined target t data.2.1,
        (scalarCurve_point target t).trans (data.2.2.trans (scalarCurve_point source t).symm)⟩)
    time (scalarCurve_defined source time (domains time lower upper).1)
    (scalarCurve_defined target time (domains time lower upper).2.1)
  exact (scalarCurve_tangent target time).symm.trans (identified.trans (scalarCurve_tangent source time))

/-- Evaluate the affine value transformation using the exact same denominator table. -/
private def affineRead (program : RationalPolynomial) (offset gain : Rational) : RationalPolynomial :=
  ⟨Basic.add (Basic.scale offset program.denominator) (Basic.scale gain program.numerator),
    program.denominator⟩

/-- A Gaussian rational scale is multiplication by that same embedded rational. -/
private theorem scale_eq_mul_embed (factor : Rational) (value : Canonical) :
    Gaussian.Scale.scale factor value = ofCoordinate factor * value := by
  apply Gaussian.Basic.ext <;> dsimp only [Gaussian.Scale.scale, Gaussian.Basic.mul_re,
    Gaussian.Basic.mul_im, ofCoordinate] <;> ring1

/-- The actual affine transformation reads the original quotient at its proven denominator. -/
private theorem affineRead_eval (program : RationalPolynomial) (offset gain time : Rational)
    (defined : program.Defined (ofCoordinate time)) :
    (affineRead program offset gain).eval (ofCoordinate time) =
      ofCoordinate offset + ofCoordinate gain * program.eval (ofCoordinate time) := by
  let point := ofCoordinate time
  let den := GaussianEvaluation.eval program.denominator point
  let num := GaussianEvaluation.eval program.numerator point
  change GaussianEvaluation.eval (Basic.add (Basic.scale offset program.denominator)
    (Basic.scale gain program.numerator)) point * den⁻¹ = ofCoordinate offset + ofCoordinate gain * (num * den⁻¹)
  rewrite [GaussianEvaluation.eval_add, GaussianEvaluation.eval_scale, GaussianEvaluation.eval_scale,
    scale_eq_mul_embed, scale_eq_mul_embed]
  change (ofCoordinate offset * den + ofCoordinate gain * num) * den⁻¹ = _
  calc
    _ = ofCoordinate offset * (den * den⁻¹) + ofCoordinate gain * (num * den⁻¹) := by ring1
    _ = _ := by rewrite [ExplicitField.mul_inv_cancel den defined, Gaussian.Basic.mul_one]; rfl

/-- The formal derivative of the actual affine quotient cancels its constant offset. -/
private theorem affineRead_derivative (program : RationalPolynomial) (offset gain time : Rational) :
    (affineRead program offset gain).derivativeEval (ofCoordinate time) =
      ofCoordinate gain * program.derivativeEval (ofCoordinate time) := by
  dsimp only [affineRead, RationalPolynomial.derivativeEval]
  let point := ofCoordinate time
  have linear (left right : Basic.CoefficientPolynomial) :
      GaussianEvaluation.eval (Derivative.derivative (Basic.add left right)) point =
        GaussianEvaluation.eval (Derivative.derivative left) point +
          GaussianEvaluation.eval (Derivative.derivative right) point :=
    (GaussianEvaluation.eval_eq_of_coefficientwise (Derivative.derivative_add left right) point).trans
      (GaussianEvaluation.eval_add _ _ point)
  have scaled (constant : Rational) (polynomial : Basic.CoefficientPolynomial) :
      GaussianEvaluation.eval (Derivative.derivative (Basic.scale constant polynomial)) point =
        Gaussian.Scale.scale constant (GaussianEvaluation.eval (Derivative.derivative polynomial) point) :=
    (GaussianEvaluation.eval_eq_of_coefficientwise (Derivative.derivative_scale constant polynomial) point).trans
      (GaussianEvaluation.eval_scale _ _ point)
  rewrite [linear, scaled, scaled, GaussianEvaluation.eval_add]
  repeat rewrite [GaussianEvaluation.eval_scale]
  repeat rewrite [scale_eq_mul_embed]
  rewrite [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
  ring1

/-- Exact affine value agreement on the original interval gives the same scaled formal derivative. -/
private theorem scalarAffineDerivative (program original : RationalPolynomial) (offset gain : Rational)
    (samples : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      program.Defined (ofCoordinate time) ∧ original.Defined (ofCoordinate time) ∧
        original.eval (ofCoordinate time) =
          ofCoordinate offset + ofCoordinate gain * program.eval (ofCoordinate time))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    original.derivativeEval (ofCoordinate time) = ofCoordinate gain * program.derivativeEval (ofCoordinate time) := by
  let reference := affineRead program offset gain
  have read := scalarDerivative_eq reference original
    (fun t low high =>
      let checked := samples t low high
      ⟨checked.1, checked.2.1, checked.2.2.trans (affineRead_eval program offset gain t checked.1).symm⟩)
    time lower upper
  exact read.trans (affineRead_derivative program offset gain time)

/-- The two formally differentiated actual programs retain the same affine gain in second order. -/
private theorem scalarAffineSecond (program original : RationalPolynomial) (offset gain : Rational)
    (samples : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      program.Defined (ofCoordinate time) ∧ original.Defined (ofCoordinate time) ∧
        original.eval (ofCoordinate time) =
          ofCoordinate offset + ofCoordinate gain * program.eval (ofCoordinate time))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    original.derivative.derivativeEval (ofCoordinate time) =
      ofCoordinate gain * program.derivative.derivativeEval (ofCoordinate time) := by
  refine scalarAffineDerivative program.derivative original.derivative 0 gain ?_ time lower upper
  intro t low high
  have checked := samples t low high
  refine ⟨program.derivative_defined _ checked.1, original.derivative_defined _ checked.2.1, ?_⟩
  rewrite [program.derivative_eval, original.derivative_eval,
    show ofCoordinate 0 = 0 by decide +kernel, Gaussian.Basic.zero_add]
  exact scalarAffineDerivative program original offset gain samples t low high

/-- The directional quotient uses the original first coordinate derivatives and constant ray components. -/
private def directional (expression : RationalFunction 2) (direction : Point Rational) : RationalFunction 2 :=
  RationalFunction.add
    (RationalFunction.mul (RationalFunction.constant direction.x) (expression.derivative 0))
    (RationalFunction.mul (RationalFunction.constant direction.y) (expression.derivative 1))

/-- The original quotient domain guarantees the domain of its actual directional derivative. -/
private theorem directional_defined (expression : RationalFunction 2) (direction : Point Rational)
    (env : Fin 2 → Rational) (defined : expression.Defined env) : (directional expression direction).Defined env :=
  RationalFunction.defined_add env _ _
    (RationalFunction.defined_mul env _ _ (RationalFunction.defined_constant env _)
      (RationalFunction.defined_derivative 0 env expression defined))
    (RationalFunction.defined_mul env _ _ (RationalFunction.defined_constant env _)
      (RationalFunction.defined_derivative 1 env expression defined))

/-- The actual directional quotient evaluates the original first-partial contraction. -/
private theorem directional_eval (expression : RationalFunction 2) (direction : Point Rational)
    (env : Fin 2 → Rational) (defined : expression.Defined env) :
    (directional expression direction).eval env =
      (expression.derivative 0).eval env * direction.x + (expression.derivative 1).eval env * direction.y := by
  have first := RationalFunction.defined_derivative 0 env expression defined
  have last := RationalFunction.defined_derivative 1 env expression defined
  have x := RationalFunction.defined_constant (arity := 2) env direction.x
  have y := RationalFunction.defined_constant (arity := 2) env direction.y
  unfold directional
  rewrite [RationalFunction.eval_add _ _ _ (RationalFunction.defined_mul env _ _ x first)
    (RationalFunction.defined_mul env _ _ y last), RationalFunction.eval_mul,
    RationalFunction.eval_mul, RationalFunction.eval_constant, RationalFunction.eval_constant]
  ring1

/-- A genuine partial of the directional quotient reads two actual second partials. -/
private theorem directional_partial (expression : RationalFunction 2) (direction : Point Rational)
    (env : Fin 2 → Rational) (defined : expression.Defined env) (index : Fin 2) :
    ((directional expression direction).derivative index).eval env =
      ((expression.derivative 0).derivative index).eval env * direction.x +
        ((expression.derivative 1).derivative index).eval env * direction.y := by
  have first := RationalFunction.defined_derivative 0 env expression defined
  have last := RationalFunction.defined_derivative 1 env expression defined
  have x := RationalFunction.defined_constant (arity := 2) env direction.x
  have y := RationalFunction.defined_constant (arity := 2) env direction.y
  unfold directional
  rewrite [RationalFunction.derivative_eval_add index env _ _ (RationalFunction.defined_mul env _ _ x first)
    (RationalFunction.defined_mul env _ _ y last), RationalFunction.derivative_eval_mul index env _ _ x first,
    RationalFunction.derivative_eval_mul index env _ _ y last, RationalFunction.derivative_eval_constant,
    RationalFunction.derivative_eval_constant, RationalFunction.eval_constant, RationalFunction.eval_constant]
  ring1

/-- The actual second ray derivative contracts the genuine bivariate second partials twice. -/
private theorem ray_second (expression : RationalFunction 2) (base direction : Point Rational)
    (domains : ∀ time, 0 ≤ time → time ≤ 1 →
      expression.Defined (environment (RationalMap.Affine.rayPoint base direction time)))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let ray := RationalMap.Affine.onRay expression base direction
    let env := environment (RationalMap.Affine.rayPoint base direction time)
    ray.derivative.derivativeEval (ofCoordinate time) =
      ⟨(((expression.derivative 0).derivative 0).eval env * direction.x +
          ((expression.derivative 1).derivative 0).eval env * direction.y) * direction.x +
        (((expression.derivative 0).derivative 1).eval env * direction.x +
          ((expression.derivative 1).derivative 1).eval env * direction.y) * direction.y, 0⟩ := by
  let original := RationalMap.Affine.onRay expression base direction
  let first := directional expression direction
  let reference := RationalMap.Affine.onRay first base direction
  have agreement (t : Rational) (low : 0 ≤ t) (high : t ≤ 1) :
      reference.Defined (ofCoordinate t) ∧ original.derivative.Defined (ofCoordinate t) ∧
        original.derivative.eval (ofCoordinate t) = reference.eval (ofCoordinate t) := by
    let env := environment (RationalMap.Affine.rayPoint base direction t)
    have domain := domains t low high
    have directionDomain : first.Defined env := directional_defined expression direction env domain
    have source := (RationalMap.Affine.onRay_defined expression base direction t).mpr domain
    refine ⟨(RationalMap.Affine.onRay_defined first base direction t).mpr directionDomain,
      original.derivative_defined _ source, ?_⟩
    unfold reference original
    rewrite [RationalPolynomial.derivative_eval, RationalMap.Affine.onRay_derivative _ _ _ _ domain,
      RationalMap.Affine.onRay_eval _ _ _ _ directionDomain, directional_eval expression direction env domain]
    rfl
  have exactJet := scalarDerivative_eq reference original.derivative agreement time lower upper
  have domain := domains time lower upper
  let env := environment (RationalMap.Affine.rayPoint base direction time)
  have directionDomain : first.Defined env := directional_defined expression direction env domain
  have contraction := RationalMap.Affine.onRay_derivative first base direction time directionDomain
  change reference.derivativeEval (ofCoordinate time) = _ at contraction
  change original.derivative.derivativeEval (ofCoordinate time) = _
  refine exactJet.trans (contraction.trans ?_)
  rewrite [directional_partial expression direction env domain 0,
    directional_partial expression direction env domain 1]
  rfl

universe u

variable {rootVertices rootFaces vertices faces : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}

/-- The same mapped original ray and affine target interval identify the restricted coordinate quotient. -/
private theorem seamCoordinate_samples (mesh : Mesh original charts vertices faces)
    (edge : Fin mesh.owner.internalEdges.length) (reverse : Bool) (change : mesh.SeamChange edge reverse)
    (component : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let first := mesh.surface.incidence.corner (.interior edge reverse)
    let last := mesh.surface.incidence.corner (.interior edge (!reverse))
    let native := mesh.triangles first.face
    let target := mesh.triangles last.face
    let coordinate := environment change.val component
    let base := native.vertex first.position
    let direction := native.edgeDirection first.position
    let program := mesh.seamClockProgram edge reverse change
    let restricted := RationalMap.Affine.onRay coordinate base direction
    program.Defined (ofCoordinate time) ∧
      coordinate.Defined (environment (RationalMap.Affine.rayPoint base direction time)) ∧
      restricted.eval (ofCoordinate time) = ofCoordinate (environment (target.vertex last.position) component) +
        ofCoordinate (environment (target.edgeDirection last.position) component) *
          program.eval (ofCoordinate time) := by
  let first := mesh.surface.incidence.corner (.interior edge reverse)
  let last := mesh.surface.incidence.corner (.interior edge (!reverse))
  let native := mesh.triangles first.face
  let target := mesh.triangles last.face
  let coordinate := environment change.val component
  let base := native.vertex first.position
  let direction := native.edgeDirection first.position
  let point := RationalMap.Affine.rayPoint base direction time
  let destination := target.vertex last.position
  let heading := target.edgeDirection last.position
  have mapped := mesh.seamChange_point edge reverse change time lower upper
  have firstPoint : mesh.seamPoint edge reverse time = point := native.edge_ray first.position time
  have lastPoint : mesh.seamPoint edge (!reverse) (mesh.clock first time) =
      RationalMap.Affine.rayPoint destination heading (mesh.clock first time) := target.edge_ray last.position _
  change change.val.Defined (mesh.seamPoint edge reverse time) ∧
    change.val.eval (mesh.seamPoint edge reverse time) = _ at mapped
  rewrite [firstPoint, lastPoint] at mapped
  have domain : coordinate.Defined (environment point) := change.val.coordinate_defined point mapped.1 component
  have clock := mesh.seamClockProgram_original edge reverse change time lower upper
  refine ⟨clock.1, domain, ?_⟩
  have read : coordinate.eval (environment point) =
      environment (RationalMap.Affine.rayPoint destination heading (mesh.clock first time)) component :=
    (change.val.coordinate_eval point component).symm.trans
      (congrArg (fun value : Point Rational => environment value component) mapped.2)
  have affine : environment (RationalMap.Affine.rayPoint destination heading (mesh.clock first time)) component =
      environment destination component + mesh.clock first time * environment heading component := by
    rcases (by decide +kernel : ∀ index : Fin 2, index = 0 ∨ index = 1) component with zero | one
    · rw [zero, environment_zero, environment_zero, environment_zero]
      rfl
    · rw [one, environment_one, environment_one, environment_one]
      rfl
  rewrite [RationalMap.Affine.onRay_eval _ _ _ _ domain, read, affine, clock.2]
  change (⟨environment destination component + mesh.clock first time * environment heading component, 0⟩ :
    Canonical) = ofCoordinate (environment destination component) +
      ofCoordinate (environment heading component) * ⟨mesh.clock first time, 0⟩
  apply Gaussian.Basic.ext <;> dsimp only [ofCoordinate, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
    Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- Both actual original chart-map jets along a seam are the target direction times the retained clock jets.

The original affine source direction contracts the supplied map Jacobian
and, twice, its original two Jacobian partial matrices. The two scalar
multipliers are the formal derivatives of the same retained rational
mate clock. The finite interval argument includes both original endpoints.
-/
public theorem seamChange_affineJets (mesh : Mesh original charts vertices faces)
    (edge : Fin mesh.owner.internalEdges.length) (reverse : Bool) (change : mesh.SeamChange edge reverse)
    (expressions : RationalMap.Expressions change.val)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let first := mesh.surface.incidence.corner (.interior edge reverse)
    let last := mesh.surface.incidence.corner (.interior edge (!reverse))
    let direction := (mesh.triangles first.face).edgeDirection first.position
    let heading := (mesh.triangles last.face).edgeDirection last.position
    let program := mesh.seamClockProgram edge reverse change
    let env := environment (mesh.seamPoint edge reverse time)
    let jacobian := Matrix.RationalFunctions.eval env expressions.jacobian
    let variation := Matrix.add
      (Matrix.scalarScale direction.x (Matrix.RationalFunctions.eval env (expressions.jacobianDerivatives.get 0)))
      (Matrix.scalarScale direction.y (Matrix.RationalFunctions.eval env (expressions.jacobianDerivatives.get 1)))
    transform jacobian direction = scale (program.derivativeEval (ofCoordinate time)).re heading ∧
      transform variation direction = scale (program.derivative.derivativeEval (ofCoordinate time)).re heading := by
  let first := mesh.surface.incidence.corner (.interior edge reverse)
  let last := mesh.surface.incidence.corner (.interior edge (!reverse))
  let native := mesh.triangles first.face
  let target := mesh.triangles last.face
  let base := native.vertex first.position
  let direction := native.edgeDirection first.position
  let heading := target.edgeDirection last.position
  let program := mesh.seamClockProgram edge reverse change
  let env := environment (RationalMap.Affine.rayPoint base direction time)
  have same : mesh.seamPoint edge reverse time = RationalMap.Affine.rayPoint base direction time :=
    native.edge_ray first.position time
  have jets (component : Fin 2) :
      let q := environment change.val component
      (q.derivative 0).eval env * direction.x + (q.derivative 1).eval env * direction.y =
          (program.derivativeEval (ofCoordinate time)).re * environment heading component ∧
        (((q.derivative 0).derivative 0).eval env * direction.x +
            ((q.derivative 1).derivative 0).eval env * direction.y) * direction.x +
          (((q.derivative 0).derivative 1).eval env * direction.x +
            ((q.derivative 1).derivative 1).eval env * direction.y) * direction.y =
              (program.derivative.derivativeEval (ofCoordinate time)).re * environment heading component := by
    let coordinate := environment change.val component
    let restriction := RationalMap.Affine.onRay coordinate base direction
    let offset := environment (target.vertex last.position) component
    let gain := environment heading component
    have samples (t : Rational) (low : 0 ≤ t) (high : t ≤ 1) :
        program.Defined (ofCoordinate t) ∧ restriction.Defined (ofCoordinate t) ∧
          restriction.eval (ofCoordinate t) = ofCoordinate offset + ofCoordinate gain * program.eval (ofCoordinate t) :=
      let checked := seamCoordinate_samples mesh edge reverse change component t low high
      ⟨checked.1, (RationalMap.Affine.onRay_defined coordinate base direction t).mpr checked.2.1, checked.2.2⟩
    have derivative := scalarAffineDerivative program restriction offset gain samples time lower upper
    have acceleration := scalarAffineSecond program restriction offset gain samples time lower upper
    have domain := (seamCoordinate_samples mesh edge reverse change component time lower upper).2.1
    have one := RationalMap.Affine.onRay_derivative coordinate base direction time domain
    have two := ray_second coordinate base direction
      (fun t low high => (seamCoordinate_samples mesh edge reverse change component t low high).2.1) time lower upper
    dsimp only
    constructor
    · have exactJet := congrArg Canonical.re (one.symm.trans derivative)
      refine exactJet.trans ?_
      change gain * (program.derivativeEval (ofCoordinate time)).re -
        0 * (program.derivativeEval (ofCoordinate time)).im = _
      ring1
    · have exactJet := congrArg Canonical.re (two.symm.trans acceleration)
      refine exactJet.trans ?_
      change gain * (program.derivative.derivativeEval (ofCoordinate time)).re -
        0 * (program.derivative.derivativeEval (ofCoordinate time)).im = _
      ring1
  dsimp only
  rewrite [same, expressions.jacobian_eq, expressions.jacobianDerivatives_eq 0,
    expressions.jacobianDerivatives_eq 1]
  constructor
  · apply Point.ext
    · dsimp only [transform, Matrix.RationalFunctions.eval, Matrix.map, scale]
      rewrite [expressions.first_eq 0 0, expressions.first_eq 1 0]
      exact (jets 0).1
    · dsimp only [transform, Matrix.RationalFunctions.eval, Matrix.map, scale]
      rewrite [expressions.first_eq 0 1, expressions.first_eq 1 1]
      exact (jets 1).1
  · apply Point.ext
    · dsimp only [transform, Matrix.RationalFunctions.eval, Matrix.map, Matrix.add, Matrix.scalarScale, scale]
      rewrite [expressions.second_original 0 0 0, expressions.second_original 0 1 0,
        expressions.second_original 1 0 0, expressions.second_original 1 1 0]
      exact ((by ring1 : _ = _)).trans (jets 0).2
    · dsimp only [transform, Matrix.RationalFunctions.eval, Matrix.map, Matrix.add, Matrix.scalarScale, scale]
      rewrite [expressions.second_original 0 0 1, expressions.second_original 0 1 1,
        expressions.second_original 1 0 1, expressions.second_original 1 1 1]
      exact ((by ring1 : _ = _)).trans (jets 1).2

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
