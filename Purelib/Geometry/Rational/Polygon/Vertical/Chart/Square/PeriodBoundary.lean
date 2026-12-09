module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Curve
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.VariableParameter
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin.Bijection.Orbit
public import Purelib.Geometry.Plane.Metric.Turning.Axis
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Coordinates2.Matrix

/-! # Actual smooth and corner period terms on the original polygon exterior -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Metric (Field Gram Connection)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic
open Purelib.Geometry.Triangles.Crossing
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- Recover the actual original corner for a retained incoming exterior edge. -/
@[expose] def exteriorCorner (surface : triangles.Surface)
    (slot : Fin triangles.mesh.triangulation.boundary.length) : Corner triangles.mesh.triangulation :=
  surface.manifold.incidence.corner (.boundary slot)

set_option genInjectivity false in
/-- The two actual directed projective half-side jets of each original exterior occurrence. -/
structure SquareBoundaryJets (surface : triangles.Surface) where
  /-- The first square half-side leaves the original initial vertex. -/
  first : DependentVector (fun slot : Fin triangles.mesh.triangulation.boundary.length =>
    (SquareSide.firstHalf (surface.exteriorCorner slot)).Jets surface)
  /-- The final square half-side approaches the original terminal vertex. -/
  last : DependentVector (fun slot : Fin triangles.mesh.triangulation.boundary.length =>
    (SquareSide.lastHalf (surface.exteriorCorner slot)).Jets surface)

namespace SquareBoundaryJets

variable {surface : triangles.Surface} {metric : Field} {partials : Field.Expressions metric}

/-- Differentiate each actual exterior half-side once and retain both original formal jet orders. -/
def ofSurface (surface : triangles.Surface) : SquareBoundaryJets surface :=
  ⟨DependentVector.ofFn fun slot => (SquareSide.firstHalf (surface.exteriorCorner slot)).jets surface,
    DependentVector.ofFn fun slot => (SquareSide.lastHalf (surface.exteriorCorner slot)).jets surface⟩

/-- The actual original slots in their checked cyclic component order, including holes. -/
@[expose] def slots (surface : triangles.Surface) : List (Fin triangles.mesh.triangulation.boundary.length) :=
  surface.boundary.decomposition.components.flatMap (fun component => component.nodes)

/-- An exterior reading has two original projective half-sides and the following original affine corner. -/
abbrev AnglePiece (triangles : Triangles saved) :=
  Sum (Fin triangles.mesh.triangulation.boundary.length × Bool) (Fin triangles.mesh.triangulation.boundary.length)

/-- The three original angular occurrences of one directed exterior edge. -/
@[expose] def slotWord (slot : Fin triangles.mesh.triangulation.boundary.length) : List (AnglePiece triangles) :=
  [.inl (slot, false), .inl (slot, true), .inr slot]

/-- The ordered actual source word of one original closed polygon component. -/
@[expose] def componentWord (surface : triangles.Surface) (component : Component surface.boundary.traversal) :
    List (AnglePiece triangles) :=
  component.nodes.flatMap slotWord

/-- The original exterior angular source word in its closed component order. -/
@[expose] def angleWord (surface : triangles.Surface) : List (AnglePiece triangles) :=
  (slots surface).flatMap slotWord

/-- The original edge order and the original component order give the same angular word. -/
theorem componentWords_eq (surface : triangles.Surface) :
    surface.boundary.decomposition.components.flatMap (componentWord surface) = angleWord surface :=
  (Flatten.flatMap_assoc_direct _ _ _).symm

/-- Multiply by the retained determinant density, with zero requiring no density evaluation. -/
private def densityMul (grid : Quadrature) (determinant coefficient : Rational) : Rational :=
  if coefficient = 0 then 0 else grid.densityFast determinant * coefficient

/-- The selected branch has the same exact weighted rational value. -/
private theorem densityMul_eq (grid : Quadrature) (determinant coefficient : Rational) :
    densityMul grid determinant coefficient = grid.density determinant * coefficient := by
  unfold densityMul
  split
  · rename_i zero
    rw [zero, Fraction.Field.mul_zero_direct]
  · rw [grid.densityFast_eq]

/-- Compute the Levi–Civita connection matrix along `velocity` using only `partials.first`
and an already-evaluated `gram = metric.formAt point`, avoiding the 12 symbolic second-derivative
evaluations inside `Field.Differential.ofPoint`. -/
private def alongOfFirst (partials : Field.Expressions metric) (gram : Gram Rational)
    (point velocity : Point Rational) : Matrix Rational :=
  let inv := Gram.inverse gram
  let dx := (partials.first.get 0).coefficientMatrix point
  let dy := (partials.first.get 1).coefficientMatrix point
  let low0 : Matrix Rational := ⟨dx.a / 2, dy.a / 2, dy.a / 2, (2 * dy.b - dx.d) / 2⟩
  let low1 : Matrix Rational := ⟨(2 * dx.b - dy.a) / 2, dx.d / 2, dx.d / 2, dy.d / 2⟩
  let c0 := Matrix.add (Matrix.scalarScale inv.a low0) (Matrix.scalarScale inv.b low1)
  let c1 := Matrix.add (Matrix.scalarScale inv.c low0) (Matrix.scalarScale inv.d low1)
  Matrix.add (Matrix.scalarScale velocity.x (Connection.formMatrix c0 c1 0))
    (Matrix.scalarScale velocity.y (Connection.formMatrix c0 c1 1))

/-- Evaluating the connection from `partials.first` agrees identically with `Connection.ofDifferential`. -/
private theorem alongOfFirst_eq (partials : Field.Expressions metric) (point velocity : Point Rational)
    (admitted : metric.Admitted point) :
    alongOfFirst partials (metric.formAt point) point velocity =
      (Connection.ofDifferential (Field.Differential.ofPoint partials point admitted)).along velocity := by
  unfold alongOfFirst Connection.along Connection.ofDifferential Connection.raise Connection.firstKind
    Field.Differential.ofPoint
  dsimp only
  rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply,
    vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Read the intrinsic geodesic coefficient from the same original curve and two retained jets. -/
private def turningAt {curve : RationalCurve} (first : curve.Differential)
    (second : first.tangentCurve.Differential) (connection : Connection.Expressions metric partials)
    (grid : Quadrature) (time : Rational) : Rational :=
  let point := Chain.point (curve.point time)
  let direction := Chain.point (first.tangent time)
  let derivative := Chain.point (second.tangent time)
  let gram := metric.formAt point
  let coefficient := if metric.Defined point ∧ 0 < gram.matrix.a ∧ 0 < gram.determinant then
    let form := alongOfFirst partials gram point direction
    let covDeriv : Point Rational :=
      ⟨derivative.x + form.a * direction.x + form.b * direction.y,
       derivative.y + form.c * direction.x + form.d * direction.y⟩
    Point.Determinant.positionDeterminant direction covDeriv / gram.quadrance direction
    else covariantTurningExpression connection point direction direction derivative
  densityMul grid gram.determinant coefficient

/-- The intrinsic sample equals the original weighted geodesic coefficient at the same parameter. -/
private theorem turningAt_eq {curve : RationalCurve} (first : curve.Differential)
    (second : first.tangentCurve.Differential) (connection : Connection.Expressions metric partials)
    (grid : Quadrature) (time : Rational) :
    turningAt first second connection grid time =
      weightedTurningCoefficient first second connection grid.density time := by
  unfold turningAt weightedTurningCoefficient
  let point := Chain.point (curve.point time)
  let direction := Chain.point (first.tangent time)
  let derivative := Chain.point (second.tangent time)
  let gram := metric.formAt point
  rw [densityMul_eq]
  apply congrArg (fun coefficient => grid.density gram.determinant * coefficient)
  by_cases admitted : metric.Admitted point
  · have hcond : metric.Defined point ∧ 0 < gram.matrix.a ∧ 0 < gram.determinant := admitted
    rw [ite_eq_left hcond]
    have hconn := alongOfFirst_eq partials point direction admitted
    have hturn : Point.Determinant.positionDeterminant direction
        ⟨derivative.x + (alongOfFirst partials gram point direction).a * direction.x +
           (alongOfFirst partials gram point direction).b * direction.y,
         derivative.y + (alongOfFirst partials gram point direction).c * direction.x +
           (alongOfFirst partials gram point direction).d * direction.y⟩ /
        gram.quadrance direction =
        covariantTurning (Connection.ofDifferential (Field.Differential.ofPoint partials point admitted))
          direction direction derivative := by
      unfold covariantTurning Connection.covariantDerivative
      rw [hconn]
      rfl
    exact hturn.trans (covariantTurningExpression_eq connection rfl
      (Connection.ofDifferential (Field.Differential.ofPoint partials point admitted))
      direction direction derivative).symm
  · have hcond : ¬ (metric.Defined point ∧ 0 < gram.matrix.a ∧ 0 < gram.determinant) := admitted
    exact ite_eq_right hcond

/-- Read the first-axis connection from the same original curve and retained tangent. -/
private def connectionAt {curve : RationalCurve} (first : curve.Differential)
    (connection : Connection.Expressions metric partials) (grid : Quadrature) (time : Rational) : Rational :=
  let point := Chain.point (curve.point time)
  let direction := Chain.point (first.tangent time)
  let gram := metric.formAt point
  let form := if metric.Defined point ∧ 0 < gram.matrix.a ∧ 0 < gram.determinant then
    alongOfFirst partials gram point direction
    else connection.along point direction
  densityMul grid gram.determinant (form.c / gram.matrix.a)

/-- The connection sample equals the original weighted first-axis coefficient at the same parameter. -/
private theorem connectionAt_eq {curve : RationalCurve} (first : curve.Differential)
    (connection : Connection.Expressions metric partials) (grid : Quadrature) (time : Rational) :
    connectionAt first connection grid time = weightedConnectionCoefficient first connection grid.density time := by
  unfold connectionAt weightedConnectionCoefficient
  let point := Chain.point (curve.point time)
  let direction := Chain.point (first.tangent time)
  let gram := metric.formAt point
  rw [densityMul_eq]
  have same : (if metric.Defined point ∧ 0 < gram.matrix.a ∧ 0 < gram.determinant then
        alongOfFirst partials gram point direction
      else connection.along point direction) = connection.along point direction := by
    by_cases admitted : metric.Admitted point
    · have hcond : metric.Defined point ∧ 0 < gram.matrix.a ∧ 0 < gram.determinant := admitted
      rw [ite_eq_left hcond, alongOfFirst_eq partials point direction admitted]
      exact (connection.along_eval point admitted _ rfl _ direction).symm
    · have hcond : ¬ (metric.Defined point ∧ 0 < gram.matrix.a ∧ 0 < gram.determinant) := admitted
      exact ite_eq_right hcond
  exact congrArg (fun form => grid.density gram.determinant * (form.c / gram.matrix.a)) same

/-- The original smooth geodesic coefficient of an exterior slot's selected directed half. -/
def smoothCoefficient (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (slot : Fin triangles.mesh.triangulation.boundary.length) (last : Bool) : Rational → Rational :=
  match last with
  | false =>
    let half := jets.first.get slot
    turningAt half.first half.second connection grid
  | true =>
    let half := jets.last.get slot
    turningAt half.first half.second connection grid

/-- The original smooth sample reads the same weighted coefficient on its selected directed half. -/
theorem smoothCoefficient_eq (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (slot : Fin triangles.mesh.triangulation.boundary.length) (last : Bool) (time : Rational) :
    jets.smoothCoefficient connection grid slot last time =
      (match last with
      | false =>
        let half := jets.first.get slot
        weightedTurningCoefficient half.first half.second connection grid.density
      | true =>
        let half := jets.last.get slot
        weightedTurningCoefficient half.first half.second connection grid.density) time := by
  cases last with
  | false => exact turningAt_eq _ _ connection grid time
  | true => exact turningAt_eq _ _ connection grid time

/-- Read both original smooth geodesic half-sides of one directed exterior occurrence. -/
@[expose] def smoothAt (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid clock : Quadrature)
    (slot : Fin triangles.mesh.triangulation.boundary.length) : Rational :=
  Cell.taggedReading clock.cells (jets.smoothCoefficient connection grid slot false) +
    Cell.taggedReading clock.cells (jets.smoothCoefficient connection grid slot true)

/-- Both half-side samples use the original weighted geodesic formula at the retained tags. -/
private theorem smoothAt_eq_weighted (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid clock : Quadrature)
    (slot : Fin triangles.mesh.triangulation.boundary.length) :
    jets.smoothAt connection grid clock slot =
      Cell.taggedReading clock.cells
        (weightedTurningCoefficient (jets.first.get slot).first (jets.first.get slot).second
          connection grid.density) +
      Cell.taggedReading clock.cells
        (weightedTurningCoefficient (jets.last.get slot).first (jets.last.get slot).second
          connection grid.density) := by
  unfold smoothAt
  rw [Cell.taggedReading_congr clock.cells
      (last := weightedTurningCoefficient (jets.first.get slot).first (jets.first.get slot).second
        connection grid.density)
      (fun cell _ => jets.smoothCoefficient_eq connection grid slot false cell.start),
    Cell.taggedReading_congr clock.cells
      (last := weightedTurningCoefficient (jets.last.get slot).first (jets.last.get slot).second
        connection grid.density)
      (fun cell _ => jets.smoothCoefficient_eq connection grid slot true cell.start)]

/-- Read the original smooth geodesic terms in the checked exterior order. -/
@[noinline] def smooth (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid clock : Quadrature) : Rational :=
  ((slots surface).map (jets.smoothAt connection grid clock)).sum

/-- The ordered original slot readings exhaust the original smooth boundary fold. -/
theorem smooth_eq_sum (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid clock : Quadrature) :
    jets.smooth connection grid clock = ((slots surface).map (jets.smoothAt connection grid clock)).sum :=
  (rfl)

/-- Evaluate smooth geodesic turning and first-axis connection together at one parameter,
reusing `metric.formAt`, `alongOfFirst`, and `grid.density`. -/
private def turningAndConnectionAt {curve : RationalCurve} (first : curve.Differential)
    (second : first.tangentCurve.Differential) (connection : Connection.Expressions metric partials)
    (grid : Quadrature) (time : Rational) : Rational × Rational :=
  let point := Chain.point (curve.point time)
  let direction := Chain.point (first.tangent time)
  let derivative := Chain.point (second.tangent time)
  let gram := metric.formAt point
  let (turnCoeff, form) := if metric.Defined point ∧ 0 < gram.matrix.a ∧ 0 < gram.determinant then
    let form := alongOfFirst partials gram point direction
    let covDeriv : Point Rational :=
      ⟨derivative.x + form.a * direction.x + form.b * direction.y,
       derivative.y + form.c * direction.x + form.d * direction.y⟩
    (Point.Determinant.positionDeterminant direction covDeriv / gram.quadrance direction, form)
    else (covariantTurningExpression connection point direction direction derivative, connection.along point direction)
  let connCoeff := form.c / gram.matrix.a
  if turnCoeff = 0 then
    (0, densityMul grid gram.determinant connCoeff)
  else if connCoeff = 0 then
    (grid.densityFast gram.determinant * turnCoeff, 0)
  else
    let dens := grid.densityFast gram.determinant
    (dens * turnCoeff, dens * connCoeff)

/-- Combined turning-and-connection evaluation matches the separate `turningAt` and `connectionAt` samples. -/
private theorem turningAndConnectionAt_eq {curve : RationalCurve} (first : curve.Differential)
    (second : first.tangentCurve.Differential) (connection : Connection.Expressions metric partials)
    (grid : Quadrature) (time : Rational) :
    turningAndConnectionAt first second connection grid time =
      (turningAt first second connection grid time, connectionAt first connection grid time) := by
  unfold turningAndConnectionAt turningAt connectionAt
  dsimp only
  let point := Chain.point (curve.point time)
  let direction := Chain.point (first.tangent time)
  let derivative := Chain.point (second.tangent time)
  let gram := metric.formAt point
  change (match if metric.Defined point ∧ 0 < gram.matrix.a ∧ 0 < gram.determinant then
      let form := alongOfFirst partials gram point direction
      let covDeriv : Point Rational :=
        ⟨derivative.x + form.a * direction.x + form.b * direction.y,
         derivative.y + form.c * direction.x + form.d * direction.y⟩
      (Point.Determinant.positionDeterminant direction covDeriv / gram.quadrance direction, form)
      else (covariantTurningExpression connection point direction direction derivative,
        connection.along point direction) with
    | (turnCoeff, form) =>
      let connCoeff := form.c / gram.matrix.a
      if turnCoeff = 0 then (0, densityMul grid gram.determinant connCoeff)
      else if connCoeff = 0 then (grid.densityFast gram.determinant * turnCoeff, 0)
      else
        let dens := grid.densityFast gram.determinant
        (dens * turnCoeff, dens * connCoeff)) =
    (densityMul grid gram.determinant
        (if metric.Defined point ∧ 0 < gram.matrix.a ∧ 0 < gram.determinant then
          let form := alongOfFirst partials gram point direction
          let covDeriv : Point Rational :=
            ⟨derivative.x + form.a * direction.x + form.b * direction.y,
             derivative.y + form.c * direction.x + form.d * direction.y⟩
          Point.Determinant.positionDeterminant direction covDeriv / gram.quadrance direction
          else covariantTurningExpression connection point direction direction derivative),
      densityMul grid gram.determinant
        ((if metric.Defined point ∧ 0 < gram.matrix.a ∧ 0 < gram.determinant then
          alongOfFirst partials gram point direction
          else connection.along point direction).c / gram.matrix.a))
  by_cases hcond : metric.Defined point ∧ 0 < gram.matrix.a ∧ 0 < gram.determinant
  · rw [ite_eq_left hcond, ite_eq_left hcond, ite_eq_left hcond]
    dsimp only
    let form := alongOfFirst partials gram point direction
    let turnCoeff := Point.Determinant.positionDeterminant direction
      ⟨derivative.x + form.a * direction.x + form.b * direction.y,
       derivative.y + form.c * direction.x + form.d * direction.y⟩ / gram.quadrance direction
    let connCoeff := form.c / gram.matrix.a
    by_cases ht : turnCoeff = 0
    · rw [ite_eq_left ht]
      change (0, densityMul grid gram.determinant connCoeff) =
        (densityMul grid gram.determinant turnCoeff, densityMul grid gram.determinant connCoeff)
      unfold densityMul
      rw [ite_eq_left ht]
    · rw [ite_eq_right ht]
      by_cases hc : connCoeff = 0
      · rw [ite_eq_left hc]
        change (grid.densityFast gram.determinant * turnCoeff, 0) =
          (densityMul grid gram.determinant turnCoeff, densityMul grid gram.determinant connCoeff)
        unfold densityMul
        rw [ite_eq_right ht, ite_eq_left hc]
      · rw [ite_eq_right hc]
        change (grid.densityFast gram.determinant * turnCoeff, grid.densityFast gram.determinant * connCoeff) =
          (densityMul grid gram.determinant turnCoeff, densityMul grid gram.determinant connCoeff)
        unfold densityMul
        rw [ite_eq_right ht, ite_eq_right hc]
  · rw [ite_eq_right hcond, ite_eq_right hcond, ite_eq_right hcond]
    dsimp only
    let turnCoeff := covariantTurningExpression connection point direction direction derivative
    let connCoeff := (connection.along point direction).c / gram.matrix.a
    by_cases ht : turnCoeff = 0
    · rw [ite_eq_left ht]
      change (0, densityMul grid gram.determinant connCoeff) =
        (densityMul grid gram.determinant turnCoeff, densityMul grid gram.determinant connCoeff)
      unfold densityMul
      rw [ite_eq_left ht]
    · rw [ite_eq_right ht]
      by_cases hc : connCoeff = 0
      · rw [ite_eq_left hc]
        change (grid.densityFast gram.determinant * turnCoeff, 0) =
          (densityMul grid gram.determinant turnCoeff, densityMul grid gram.determinant connCoeff)
        unfold densityMul
        rw [ite_eq_right ht, ite_eq_left hc]
      · rw [ite_eq_right hc]
        change (grid.densityFast gram.determinant * turnCoeff, grid.densityFast gram.determinant * connCoeff) =
          (densityMul grid gram.determinant turnCoeff, densityMul grid gram.determinant connCoeff)
        unfold densityMul
        rw [ite_eq_right ht, ite_eq_right hc]

/-- Pair adjacent rational pairs into balanced binary sums. -/
private def pairAdd2 : List (Rational × Rational) → List (Rational × Rational)
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x.1 + y.1, x.2 + y.2) :: pairAdd2 rest

/-- Componentwise linear sum of a rational pair list. -/
private def sumPairsLinear : List (Rational × Rational) → Rational × Rational
  | [] => (0, 0)
  | x :: rest =>
      let tail := sumPairsLinear rest
      (x.1 + tail.1, x.2 + tail.2)

/-- One pairwise reduction round preserves the exact componentwise sum. -/
private theorem pairAdd2_sum : ∀ xs : List (Rational × Rational),
    sumPairsLinear (pairAdd2 xs) = sumPairsLinear xs
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      change ((x.1 + y.1) + (sumPairsLinear (pairAdd2 rest)).1,
          (x.2 + y.2) + (sumPairsLinear (pairAdd2 rest)).2) =
        (x.1 + (y.1 + (sumPairsLinear rest).1), x.2 + (y.2 + (sumPairsLinear rest).2))
      rw [pairAdd2_sum rest]
      exact congrArg₂ Prod.mk (by ring1) (by ring1)

/-- Structurally fuel-bounded pairwise summation on rational pairs. -/
private def sumPairsFuel : Nat → List (Rational × Rational) → Rational × Rational
  | 0, xs => sumPairsLinear xs
  | _ + 1, [] => (0, 0)
  | _ + 1, [x] => x
  | fuel + 1, a :: b :: rest => sumPairsFuel fuel (pairAdd2 (a :: b :: rest))

/-- Pairwise pair-summation agrees identically with `sumPairsLinear`. -/
private theorem sumPairsFuel_eq : ∀ (fuel : Nat) (xs : List (Rational × Rational)),
    sumPairsFuel fuel xs = sumPairsLinear xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [x] => by
      change (x.1, x.2) = (x.1 + 0, x.2 + 0)
      exact congrArg₂ Prod.mk (by ring1) (by ring1)
  | fuel + 1, a :: b :: rest =>
      (sumPairsFuel_eq fuel (pairAdd2 (a :: b :: rest))).trans (pairAdd2_sum (a :: b :: rest))

/-- Fold a paired tag sampler over `cells` in a single pass with balanced pairwise summation. -/
private def taggedReadingPair (cells : List Cell) (read : Rational → Rational × Rational) : Rational × Rational :=
  let weighted := cells.map fun cell =>
    let pair := read cell.start
    (cell.signedLength * pair.1, cell.signedLength * pair.2)
  sumPairsFuel weighted.length weighted

/-- Single-pass paired tag folding agrees identically with separate `Cell.taggedReading` calls. -/
private theorem taggedReadingPair_eq (cells : List Cell) (read : Rational → Rational × Rational) :
    taggedReadingPair cells read =
      (Cell.taggedReading cells (fun t => (read t).1), Cell.taggedReading cells (fun t => (read t).2)) := by
  unfold taggedReadingPair
  dsimp only
  rw [sumPairsFuel_eq]
  induction cells with
  | nil => rfl
  | cons cell rest ih =>
      change (cell.signedLength * (read cell.start).1 + (sumPairsLinear _).1,
          cell.signedLength * (read cell.start).2 + (sumPairsLinear _).2) = _
      rw [ih]
      rfl

/-- Read both original first-axis connection half-sides of one directed exterior occurrence. -/
def connectionSlotAt (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid clock : Quadrature)
    (slot : Fin triangles.mesh.triangulation.boundary.length) : Rational :=
  let first := jets.first.get slot
  let last := jets.last.get slot
  Cell.taggedReading clock.cells (connectionAt first.first connection grid) +
    Cell.taggedReading clock.cells (connectionAt last.first connection grid)

/-- Compute one slot's smooth geodesic and first-axis connection totals together in a single pass. -/
def smoothAndConnectionAt (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid clock : Quadrature)
    (slot : Fin triangles.mesh.triangulation.boundary.length) : Rational × Rational :=
  let first := jets.first.get slot
  let last := jets.last.get slot
  let p1 := taggedReadingPair clock.cells (turningAndConnectionAt first.first first.second connection grid)
  let p2 := taggedReadingPair clock.cells (turningAndConnectionAt last.first last.second connection grid)
  (p1.1 + p2.1, p1.2 + p2.2)

/-- The first component of `smoothAndConnectionAt` equals `smoothAt`. -/
theorem smoothAndConnectionAt_fst (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid clock : Quadrature)
    (slot : Fin triangles.mesh.triangulation.boundary.length) :
    (jets.smoothAndConnectionAt connection grid clock slot).1 =
      jets.smoothAt connection grid clock slot := by
  unfold smoothAndConnectionAt smoothAt
  dsimp only
  rw [taggedReadingPair_eq, taggedReadingPair_eq]
  dsimp only
  have h1 := Cell.taggedReading_congr clock.cells
    (first := fun t => (turningAndConnectionAt (jets.first.get slot).first (jets.first.get slot).second
      connection grid t).1)
    (last := jets.smoothCoefficient connection grid slot false)
    (fun cell _ => by
      rw [turningAndConnectionAt_eq]
      rfl)
  have h2 := Cell.taggedReading_congr clock.cells
    (first := fun t => (turningAndConnectionAt (jets.last.get slot).first (jets.last.get slot).second
      connection grid t).1)
    (last := jets.smoothCoefficient connection grid slot true)
    (fun cell _ => by
      rw [turningAndConnectionAt_eq]
      rfl)
  rw [h1, h2]

/-- The second component of `smoothAndConnectionAt` equals `connectionSlotAt`. -/
theorem smoothAndConnectionAt_snd (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid clock : Quadrature)
    (slot : Fin triangles.mesh.triangulation.boundary.length) :
    (jets.smoothAndConnectionAt connection grid clock slot).2 =
      jets.connectionSlotAt connection grid clock slot := by
  unfold smoothAndConnectionAt connectionSlotAt
  dsimp only
  rw [taggedReadingPair_eq, taggedReadingPair_eq]
  dsimp only
  have h1 := Cell.taggedReading_congr clock.cells
    (first := fun t => (turningAndConnectionAt (jets.first.get slot).first (jets.first.get slot).second
      connection grid t).2)
    (last := connectionAt (jets.first.get slot).first connection grid)
    (fun cell _ => by
      rw [turningAndConnectionAt_eq])
  have h2 := Cell.taggedReading_congr clock.cells
    (first := fun t => (turningAndConnectionAt (jets.last.get slot).first (jets.last.get slot).second
      connection grid t).2)
    (last := connectionAt (jets.last.get slot).first connection grid)
    (fun cell _ => by
      rw [turningAndConnectionAt_eq])
  rw [h1, h2]

/-- Read the first-axis connection of the same original geodesic half-side observations. -/
@[noinline] def readConnection (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid clock : Quadrature) : Rational :=
  ((slots surface).map (jets.connectionSlotAt connection grid clock)).sum

/-- The ordered original slot readings exhaust the original connection boundary fold. -/
theorem readConnection_eq_sum (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid clock : Quadrature) :
    jets.readConnection connection grid clock =
      ((slots surface).map (jets.connectionSlotAt connection grid clock)).sum :=
  (rfl)

/-- The connection fold retains the original weighted coefficient, tags and occurrence order. -/
theorem readConnection_eq_weighted (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid clock : Quadrature) :
    jets.readConnection connection grid clock =
      ((slots surface).map (fun slot =>
        Cell.taggedReading clock.cells (weightedConnectionCoefficient (jets.first.get slot).first
          connection grid.density) +
        Cell.taggedReading clock.cells (weightedConnectionCoefficient (jets.last.get slot).first
          connection grid.density))).sum := by
  unfold readConnection connectionSlotAt
  apply congrArg List.sum
  apply Map.map_congr_left
  intro slot _
  dsimp only
  rw [Cell.taggedReading_congr clock.cells
      (fun cell _ => connectionAt_eq (jets.first.get slot).first connection grid cell.start),
    Cell.taggedReading_congr clock.cells
      (fun cell _ => connectionAt_eq (jets.last.get slot).first connection grid cell.start)]

/-- The original incoming half-side ends at this exact physical vertex. -/
@[expose] def cornerPoint (jets : SquareBoundaryJets surface)
    (slot : Fin triangles.mesh.triangulation.boundary.length) : Point Rational :=
  Chain.point ((jets.last.get slot).curve.point 1)

/-- The first retained ray is the actual terminal velocity of the incoming half-side. -/
@[expose] def incomingRay (jets : SquareBoundaryJets surface)
    (slot : Fin triangles.mesh.triangulation.boundary.length) : Point Rational :=
  Chain.point ((jets.last.get slot).first.tangent 1)

/-- The second retained ray is the actual start velocity of the next boundary occurrence. -/
@[expose] def outgoingRay (jets : SquareBoundaryJets surface)
    (slot : Fin triangles.mesh.triangulation.boundary.length) : Point Rational :=
  Chain.point ((jets.first.get (surface.boundary.traversal.forward slot)).first.tangent 0)

/-- Actual corner jets preserve the original checked vertex and its exact full affine rays. -/
theorem cornerGeometry_eq (jets : SquareBoundaryJets surface)
    (slot : Fin triangles.mesh.triangulation.boundary.length) :
    let corner := surface.exteriorCorner slot
    let following := surface.exteriorCorner (surface.manifold.nextBoundary slot)
    let point (vertex : Fin triangles.mesh.vertices.length) := Chain.point (triangles.mesh.coordinate vertex)
    jets.cornerPoint slot = point corner.next.vertex ∧
      jets.incomingRay slot = displacement (point corner.vertex) (point corner.next.vertex) ∧
      jets.outgoingRay slot = displacement (point following.vertex) (point following.next.vertex) := by
  let corner := surface.exteriorCorner slot
  let following := surface.exteriorCorner (surface.boundary.traversal.forward slot)
  let incoming := jets.last.get slot
  let outgoing := jets.first.get (surface.boundary.traversal.forward slot)
  have lastTurn := (incoming.tangent 1 (by decide +kernel) (by decide +kernel)).trans
    (surface.halfSide_velocities corner).2.1
  have firstTurn := (outgoing.tangent 0 (by decide +kernel) (by decide +kernel)).trans
    (surface.halfSide_velocities following).1
  have following_eq : following = surface.exteriorCorner (surface.manifold.nextBoundary slot) :=
    congrArg surface.exteriorCorner (surface.boundary.traversal_forward slot)
  refine ⟨incoming.point_finish.trans (surface.lastHalf_finish corner), lastTurn, ?_⟩
  change _ = displacement (Chain.point (triangles.mesh.coordinate
    (surface.exteriorCorner (surface.manifold.nextBoundary slot)).vertex)) _
  rw [← following_eq]
  exact firstTurn

/-- The actual two half-side jets have the same position and velocity at the original artificial midpoint. -/
theorem midpointJets_eq (jets : SquareBoundaryJets surface)
    (slot : Fin triangles.mesh.triangulation.boundary.length) :
    Chain.point ((jets.first.get slot).curve.point 1) = Chain.point ((jets.last.get slot).curve.point 0) ∧
      Chain.point ((jets.first.get slot).first.tangent 1) = Chain.point ((jets.last.get slot).first.tangent 0) := by
  let first := jets.first.get slot
  let last := jets.last.get slot
  let corner := surface.exteriorCorner slot
  have velocities := surface.halfSide_velocities corner
  have firstVelocity := (first.tangent 1 (by decide +kernel) (by decide +kernel)).trans velocities.2.2.1
  have lastVelocity := (last.tangent 0 (by decide +kernel) (by decide +kernel)).trans velocities.2.2.2
  exact ⟨first.point_finish.trans ((surface.halfSides_join corner).symm.trans last.point_start.symm),
    firstVelocity.trans lastVelocity.symm⟩

/-- The signed affine corner uses the original common vertex and the exact incoming and outgoing rays. -/
@[expose] def cornerCoefficient (jets : SquareBoundaryJets surface) (metric : Field) (grid : Quadrature)
    (slot : Fin triangles.mesh.triangulation.boundary.length) (time : Rational) : Rational :=
  let form := metric.formAt (jets.cornerPoint slot)
  grid.density form.determinant * form.affineTurningForm (jets.incomingRay slot) (jets.outgoingRay slot) time

/-- Read the original signed turn from this slot's terminal ray to its checked successor's initial ray. -/
@[expose] def cornerAt (jets : SquareBoundaryJets surface) (metric : Field) (grid clock : Quadrature)
    (slot : Fin triangles.mesh.triangulation.boundary.length) : Rational :=
  let form := metric.formAt (jets.cornerPoint slot)
  let incoming := jets.incomingRay slot
  let outgoing := jets.outgoingRay slot
  grid.density form.determinant * Cell.taggedReading clock.cells (form.affineTurningForm incoming outgoing)

/-- Read the same signed true corners in the actual original boundary component order. -/
@[noinline] def corners (jets : SquareBoundaryJets surface) (metric : Field) (grid clock : Quadrature) :
    Rational :=
  ((slots surface).map (jets.cornerAt metric grid clock)).sum

/-- The ordered original vertex readings exhaust the original signed corner fold. -/
theorem corners_eq_sum (jets : SquareBoundaryJets surface) (metric : Field) (grid clock : Quadrature) :
    jets.corners metric grid clock = ((slots surface).map (jets.cornerAt metric grid clock)).sum :=
  (rfl)

/-- The factored corner uses the original clock and one period weight at the retained vertex. -/
theorem cornerAt_eq_tagged (jets : SquareBoundaryJets surface) (metric : Field) (grid clock : Quadrature)
    (slot : Fin triangles.mesh.triangulation.boundary.length) :
    jets.cornerAt metric grid clock slot =
      Cell.taggedReading clock.cells (jets.cornerCoefficient metric grid slot) := by
  let form := metric.formAt (jets.cornerPoint slot)
  let raw := form.affineTurningForm (jets.incomingRay slot) (jets.outgoingRay slot)
  let weight := grid.density form.determinant
  change weight * Cell.taggedReading clock.cells raw =
    Cell.taggedReading clock.cells (fun time => weight * raw time)
  rw [Fraction.Field.mul_comm weight]
  unfold Cell.taggedReading
  rw [← Rat.Linear.sum_mul_right]
  apply congrArg List.sum
  apply Map.map_congr_left
  intro cell _
  ring1

/-- The actual corner fold is the sum of the same original tagged corner readings. -/
private theorem corners_eq_tagged (jets : SquareBoundaryJets surface) (metric : Field) (grid clock : Quadrature) :
    jets.corners metric grid clock =
      ((slots surface).map (fun slot => Cell.taggedReading clock.cells
        (jets.cornerCoefficient metric grid slot))).sum := by
  unfold corners
  apply congrArg List.sum
  apply Map.map_congr_left
  intro slot _
  exact jets.cornerAt_eq_tagged metric grid clock slot

/-- The original unnormalized turning coefficient after separating out the connection. -/
@[expose] def nativeAngleCoefficient (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid : Quadrature) :
    AnglePiece triangles → Rational → Rational
  | .inl (slot, false) =>
    let half := jets.first.get slot
    weightedAngularCoefficient half.first half.second connection grid.density
  | .inl (slot, true) =>
    let half := jets.last.get slot
    weightedAngularCoefficient half.first half.second connection grid.density
  | .inr slot => jets.cornerCoefficient metric grid slot

/-- The exact actual tag reading of a half-side splits into its smooth and connection observations. -/
private theorem side_read_eq {side : SquareSide triangles} (half : side.Jets surface)
    (connection : Connection.Expressions metric partials) (grid clock : Quadrature) :
    Cell.taggedReading clock.cells (weightedAngularCoefficient half.first half.second connection grid.density) =
    Cell.taggedReading clock.cells (weightedTurningCoefficient half.first half.second connection grid.density) -
      Cell.taggedReading clock.cells (weightedConnectionCoefficient half.first connection grid.density) := by
  let connectionRead := weightedConnectionCoefficient half.first connection grid.density
  let smoothRead := weightedTurningCoefficient half.first half.second connection grid.density
  have point (time : Rational) : weightedAngularCoefficient half.first half.second connection grid.density time =
      (-1 : Rational) * connectionRead time + smoothRead time := by
    unfold weightedAngularCoefficient
    dsimp only [connectionRead, smoothRead]
    ring1
  calc
    _ = Cell.taggedReading clock.cells (fun time => (-1 : Rational) * connectionRead time + smoothRead time) :=
      Cell.taggedReading_congr _ (fun cell _ => point cell.start)
    _ = (-1 : Rational) * Cell.taggedReading clock.cells connectionRead +
        Cell.taggedReading clock.cells smoothRead := Cell.taggedReading_linear _ _ _ _
    _ = _ := by ring1

/-- The exact original angular word reads the original smooth and corner terms after subtracting the connection. -/
theorem nativeAngleReading_eq (jets : SquareBoundaryJets surface)
    (connection : Connection.Expressions metric partials) (grid clock : Quadrature) :
    (((angleWord surface).map fun piece => Cell.taggedReading clock.cells
      (jets.nativeAngleCoefficient connection grid piece))).sum =
      jets.smooth connection grid clock - jets.readConnection connection grid clock + jets.corners metric grid clock :=
    by
  let read (piece : AnglePiece triangles) :=
    Cell.taggedReading clock.cells (jets.nativeAngleCoefficient connection grid piece)
  let smooth (slot) :=
    Cell.taggedReading clock.cells
      (weightedTurningCoefficient (jets.first.get slot).first (jets.first.get slot).second connection grid.density) +
    Cell.taggedReading clock.cells
      (weightedTurningCoefficient (jets.last.get slot).first (jets.last.get slot).second connection grid.density)
  let conn (slot) :=
    Cell.taggedReading clock.cells (weightedConnectionCoefficient (jets.first.get slot).first connection grid.density) +
    Cell.taggedReading clock.cells (weightedConnectionCoefficient (jets.last.get slot).first connection grid.density)
  let corner (slot) := Cell.taggedReading clock.cells (jets.cornerCoefficient metric grid slot)
  have localReading (slot) : ((slotWord slot).map read).sum = smooth slot + (-conn slot + corner slot) := by
    change read (.inl (slot, false)) + (read (.inl (slot, true)) + (read (.inr slot) + 0)) = _
    change Cell.taggedReading clock.cells
        (weightedAngularCoefficient (jets.first.get slot).first (jets.first.get slot).second connection grid.density) +
      (Cell.taggedReading clock.cells
        (weightedAngularCoefficient (jets.last.get slot).first (jets.last.get slot).second connection grid.density) +
        (corner slot + 0)) = _
    rw [side_read_eq (jets.first.get slot), side_read_eq (jets.last.get slot)]
    dsimp only [smooth, conn]
    ring1
  rw [jets.corners_eq_tagged metric grid clock]
  rw [jets.smooth_eq_sum, jets.readConnection_eq_weighted,
    Rat.Linear.sum_congr _ smooth _ (fun slot _ => jets.smoothAt_eq_weighted connection grid clock slot)]
  change (((slots surface).flatMap slotWord).map read).sum =
    ((slots surface).map smooth).sum - ((slots surface).map conn).sum + ((slots surface).map corner).sum
  rw [Rat.Linear.flatMap_sum,
    Rat.Linear.sum_congr _ (fun slot => smooth slot + (-conn slot + corner slot)) _ (fun slot _ => localReading slot),
    Rat.Linear.sum_add smooth (fun slot => -conn slot + corner slot),
    Rat.Linear.sum_add (fun slot => -conn slot) corner]
  have negative := Rat.Linear.sum_mul_right conn (-1) (slots surface)
  have values := Rat.Linear.sum_congr (fun slot => -conn slot) (fun slot => conn slot * (-1)) (slots surface)
    (fun _ _ => by ring1)
  rw [values, negative]
  ring1

end SquareBoundaryJets

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

end
