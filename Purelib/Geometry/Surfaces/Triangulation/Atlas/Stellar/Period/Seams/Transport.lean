module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams.Differential
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.VariableParameter.Pullback
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Tactic.Ring

/-! # Intrinsic geodesic transport on the original opposite affine chart edges -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Cast.Path (ofCoordinate)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector (scale transform)
open Purelib.Geometry.Plane.Metric (Field Connection Gram)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (covariantTurning covariantTurningExpression
  covariantTurningExpression_eq)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}
  {edge : Fin mesh.owner.internalEdges.length} {reverse : Bool}
  {change : mesh.SeamChange edge reverse} {time : Rational}
  {expressions : RationalMap.Expressions change.val}
  {regular : expressions.Admitted (mesh.seamPoint edge reverse time)}

/-- The original affine geodesic coefficient changes by the original signed mate-clock speed.

The same directed curves, retained chart Jacobian and two original
metric connections are used at the checked meeting point. The error
comes from the common rational period quadrature's determinant weighting.
-/
public theorem seamTurning_error
    (mapData : RationalMap.Differential expressions (mesh.seamPoint edge reverse time) regular)
    (pullback : Field.Pullback (charts.observed (mesh.seamChart edge (!reverse))) expressions)
    {firstAdmitted : (charts.observed (mesh.seamChart edge reverse)).Admitted (mesh.seamPoint edge reverse time)}
    {lastAdmitted : (charts.observed (mesh.seamChart edge (!reverse))).Admitted mapData.image}
    {first : Field.Differential (charts.observed (mesh.seamChart edge reverse))
      (mesh.seamPoint edge reverse time) firstAdmitted}
    {last : Field.Differential (charts.observed (mesh.seamChart edge (!reverse))) mapData.image lastAdmitted}
    (source : Connection first) (target : Connection last)
    (identities : Field.CoefficientIdentities (charts.observed (mesh.seamChart edge reverse)) pullback.source)
    (sourceInside : 0 ≤ time ∧ time ≤ 1)
    (speedNonzero : ((mesh.seamClockProgram edge reverse change).derivativeEval (ofCoordinate time)).re ≠ 0)
    (grid : Quadrature) (domain : Interval.Bounds) (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (lastInside : domain.Contains last.form.determinant) (firstInside : domain.Contains first.form.determinant)
    (orientation : 0 < mapData.factor) :
    let native := mesh.surface.incidence.corner (.interior edge reverse)
    let paired := mesh.surface.incidence.corner (.interior edge (!reverse))
    let direction := (mesh.triangles native.face).edgeDirection native.position
    let heading := (mesh.triangles paired.face).edgeDirection paired.position
    let speed := ((mesh.seamClockProgram edge reverse change).derivativeEval (ofCoordinate time)).re
    let firstTurning := covariantTurning source direction direction ⟨0, 0⟩
    let lastTurning := covariantTurning target heading heading ⟨0, 0⟩
    Fraction.abs (grid.density first.form.determinant * firstTurning -
      speed * (grid.density last.form.determinant * lastTurning)) ≤
      (2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower)) *
        Fraction.abs firstTurning := by
  let native := mesh.surface.incidence.corner (.interior edge reverse)
  let paired := mesh.surface.incidence.corner (.interior edge (!reverse))
  let direction := (mesh.triangles native.face).edgeDirection native.position
  let heading := (mesh.triangles paired.face).edgeDirection paired.position
  let program := mesh.seamClockProgram edge reverse change
  let speed := (program.derivativeEval (ofCoordinate time)).re
  let acceleration := (program.derivative.derivativeEval (ofCoordinate time)).re
  let zero : Point Rational := ⟨0, 0⟩
  have jets := mesh.seamChange_affineJets edge reverse change expressions time sourceInside.1 sourceInside.2
  have exactVelocity : transform mapData.jacobian direction = scale speed heading :=
    mapData.jacobian_eq ▸ jets.1
  have variation : transform (mapData.jacobianVariation direction) direction = scale acceleration heading := by
    unfold RationalMap.Differential.jacobianVariation
    rw [mapData.derivatives_eq 0, mapData.derivatives_eq 1]
    exact jets.2
  have exactAcceleration : mapData.pushforwardDerivative direction direction zero = scale acceleration heading := by
    unfold RationalMap.Differential.pushforwardDerivative
    rw [variation]
    apply Point.ext <;> dsimp only [zero, scale, transform] <;> ring1
  have transported := Connection.Geodesic.weightedCovariantTurning_overlap_error pullback mapData source target
    identities grid domain positive unit lastInside firstInside orientation direction direction zero
  rw [exactVelocity, exactAcceleration] at transported
  have pulled := Connection.Geodesic.covariantTurning_clock target heading zero speed acceleration speedNonzero
  have scaledAcceleration :
      (⟨speed * speed * zero.x + acceleration * heading.x,
        speed * speed * zero.y + acceleration * heading.y⟩ : Point Rational) = scale acceleration heading := by
    apply Point.ext <;> dsimp only [zero, scale] <;> ring1
  dsimp only at pulled
  rw [scaledAcceleration] at pulled
  change covariantTurning target (scale speed heading) (scale speed heading) (scale acceleration heading) =
    speed * covariantTurning target heading heading zero at pulled
  rw [pulled] at transported
  dsimp only
  rw [show speed * (grid.density last.form.determinant * covariantTurning target heading heading zero) =
    grid.density last.form.determinant * (speed * covariantTurning target heading heading zero) by ring1]
  exact transported

/-- Compare the actual retained affine coefficients of both original chart connections.

The local differential data are read from the same original physical metric
expressions and chart transition. The chart's same paired rational time
identifies the actual target point in the numerical comparison.
-/
public theorem seamCoefficient_error
    (pullback : Field.Pullback (charts.observed (mesh.seamChart edge (!reverse))) expressions)
    (identities : Field.CoefficientIdentities (charts.observed (mesh.seamChart edge reverse)) pullback.source)
    {firstPartials : Field.Expressions (charts.observed (mesh.seamChart edge reverse))}
    {lastPartials : Field.Expressions (charts.observed (mesh.seamChart edge (!reverse)))}
    (firstConnection : Connection.Expressions (charts.observed (mesh.seamChart edge reverse)) firstPartials)
    (lastConnection : Connection.Expressions (charts.observed (mesh.seamChart edge (!reverse))) lastPartials)
    (inside : 0 ≤ time ∧ time ≤ 1)
    (firstAdmitted : (charts.observed (mesh.seamChart edge reverse)).Admitted (mesh.seamPoint edge reverse time))
    (lastAdmitted : (charts.observed (mesh.seamChart edge (!reverse))).Admitted
      (mesh.seamPoint edge (!reverse) (mesh.clock (mesh.surface.incidence.corner (.interior edge reverse)) time)))
    (speedNonzero : ((mesh.seamClockProgram edge reverse change).derivativeEval (ofCoordinate time)).re ≠ 0)
    (orientation : 0 < expressions.determinant.eval (environment (mesh.seamPoint edge reverse time)))
    (grid : Quadrature) (domain : Interval.Bounds) (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (firstInside : domain.Contains
      (((charts.observed (mesh.seamChart edge reverse)).formAt (mesh.seamPoint edge reverse time)).determinant))
    (lastInside : domain.Contains (((charts.observed (mesh.seamChart edge (!reverse))).formAt
      (mesh.seamPoint edge (!reverse)
        (mesh.clock (mesh.surface.incidence.corner (.interior edge reverse)) time))).determinant)) :
    let native := mesh.surface.incidence.corner (.interior edge reverse)
    let paired := mesh.surface.incidence.corner (.interior edge (!reverse))
    let direction := (mesh.triangles native.face).edgeDirection native.position
    let heading := (mesh.triangles paired.face).edgeDirection paired.position
    let firstPoint := mesh.seamPoint edge reverse time
    let lastPoint := mesh.seamPoint edge (!reverse) (mesh.clock native time)
    let speed := ((mesh.seamClockProgram edge reverse change).derivativeEval (ofCoordinate time)).re
    let firstTurning := covariantTurningExpression firstConnection firstPoint direction direction ⟨0, 0⟩
    let lastTurning := covariantTurningExpression lastConnection lastPoint heading heading ⟨0, 0⟩
    let firstDet := ((charts.observed (mesh.seamChart edge reverse)).formAt firstPoint).determinant
    let lastDet := ((charts.observed (mesh.seamChart edge (!reverse))).formAt lastPoint).determinant
    Fraction.abs (grid.density firstDet * firstTurning - speed * (grid.density lastDet * lastTurning)) ≤
      (2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower)) *
        Fraction.abs firstTurning := by
  let native := mesh.surface.incidence.corner (.interior edge reverse)
  let paired := mesh.surface.incidence.corner (.interior edge (!reverse))
  let direction := (mesh.triangles native.face).edgeDirection native.position
  let heading := (mesh.triangles paired.face).edgeDirection paired.position
  let firstPoint := mesh.seamPoint edge reverse time
  let lastPoint := mesh.seamPoint edge (!reverse) (mesh.clock native time)
  let zero : Point Rational := ⟨0, 0⟩
  have mapped := mesh.seamChange_point edge reverse change time inside.1 inside.2
  have admitted : expressions.Admitted firstPoint := ⟨mapped.1, orientation.ne'⟩
  let mapData := RationalMap.Differential.ofPoint expressions firstPoint admitted
  have pairedPoint : mapData.image = lastPoint := mapData.image_eq.trans mapped.2
  let firstData := Field.Differential.ofPoint firstPartials firstPoint firstAdmitted
  let lastData := Field.Differential.ofPoint lastPartials mapData.image (pairedPoint.symm ▸ lastAdmitted)
  let source := Connection.ofDifferential firstData
  let target := Connection.ofDifferential lastData
  have firstForm := firstData.form_eq
  have lastForm := lastData.form_eq.trans
    (congrArg (charts.observed (mesh.seamChart edge (!reverse))).formAt pairedPoint)
  have firstBound := (congrArg (Gram.determinant : Gram Rational → Rational) firstForm).symm ▸ firstInside
  have lastBound := (congrArg (Gram.determinant : Gram Rational → Rational) lastForm).symm ▸ lastInside
  have factor := mapData.factor_original.symm ▸ orientation
  have paid := seamTurning_error mapData pullback source target identities inside speedNonzero grid domain positive unit
    lastBound firstBound factor
  have firstRead := covariantTurningExpression_eq firstConnection rfl source direction direction zero
  have lastRead := covariantTurningExpression_eq lastConnection rfl target heading heading zero
  dsimp only at paid ⊢
  rw [firstForm, lastForm, ← firstRead, ← lastRead, pairedPoint] at paid
  exact paid

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
