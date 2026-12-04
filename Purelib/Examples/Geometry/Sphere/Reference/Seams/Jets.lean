module

import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.Algebra.Field.ExplicitField
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Geometry.Plane.Sector.Dissection
import Purelib.Geometry.Surfaces.Triangulation.Turning.Global
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Geometry.Triangles.Metric.Refinement
import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Triangles.Metric.Similarity
import Purelib.Geometry.Triangles.Metric.Lifted

import Purelib.Geometry.Triangles.Metric.Sector
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Geometry.Space.Face.Chart
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.RationalFunctions.Multivariate.Composition.Realization
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.RationalFunctions.Multivariate.Identity

import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Data.Int.Arithmetic
import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.List.Permutation
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.RationalFunctions.Curve.Canonical.Circle.Differential
import Purelib.Geometry.Plane.Point.Vector
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quarter
import Purelib.RationalFunctions.Ascending.Rational.Derivative
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Geometry.Plane.RationalForm
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.RationalFunctions.Ascending.Rational.Evaluation

public import Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps
public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners

/-!
# Reference Seams Jets on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Reversal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Ascending.Rational

/-- Retain only the missing formal derivative of the same original nonlinear signed-speed expression. -/
private def parameterSecond : RationalPolynomial := parameterDerivative.derivative

/-- The complete second-parameter cache retains the original speed and its actual derivative constructor. -/
private theorem parameterSecond_original : parameterSecond = parameterDerivative.derivative := by rfl

/-- Both actual second derivative tables retain the original quarter denominator's finite polynomial powers. -/
private theorem second_tables (time : Rational) :
    Evaluation.scalarEval time parameterSecond.numerator = 4 * (1 + time) ∧
      Evaluation.scalarEval time parameterSecond.denominator = (1 + time) ^ 4 := by
  dsimp only [parameterSecond, parameterDerivative, RationalPolynomial.derivative, parameter,
    Basic.mul, Basic.mulCoefficients, Basic.add, Basic.addCoefficients, Basic.scale,
    Derivative.derivative, Derivative.derivativeFrom,
    Evaluation.scalarEval, Evaluation.scalarEvalCoefficients, List.map]
  constructor <;> ring1

/-- The same original positive quarter denominator excludes the retained second derivative denominator. -/
private theorem second_defined (time : Rational) (lower : 0 ≤ time) :
    parameterSecond.Defined (⟨time, 0⟩ : Canonical) :=
  parameterSecond.defined_scalar time ((second_tables time).2.trans_ne
    (Fraction.Field.pow_ne_zero_direct _ (Circle.reverseQuarter_denominator time lower).ne' 4))

/-- The original nonlinear speed has its true nonzero acceleration reading on the same parameter domain. -/
private theorem acceleration (time : Rational) (lower : 0 ≤ time) :
    parameterSecond.eval (⟨time, 0⟩ : Canonical) = (⟨4 / (1 + time) ^ 3, 0⟩ : Canonical) := by
  have nonzero := (Circle.reverseQuarter_denominator time lower).ne'
  have original := parameterSecond.eval_scalar time ((second_tables time).2.trans_ne
    (Fraction.Field.pow_ne_zero_direct _ nonzero 4))
  rewrite [(second_tables time).1, (second_tables time).2] at original
  have quotient : (4 * (1 + time)) / (1 + time) ^ 4 = (4 : Rational) / (1 + time) ^ 3 :=
    Fraction.Field.div_eq_div_of_cross_mul
      (Fraction.Field.pow_ne_zero_direct _ nonzero 4)
      (Fraction.Field.pow_ne_zero_direct _ nonzero 3) (by ring1)
  exact original.trans (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) quotient)

/-- The genuine initial parameter acceleration remains four beside its original signed speed minus two. -/
private theorem initial_second : parameterSecond.eval (⟨0, 0⟩ : Canonical) = (⟨4, 0⟩ : Canonical) :=
  (acceleration 0 (by decide)).trans (by decide)

/-- The genuine terminal parameter acceleration remains one half beside its original signed speed minus one half. -/
private theorem terminal_second : parameterSecond.eval (⟨1, 0⟩ : Canonical) = (⟨1 / 2, 0⟩ : Canonical) :=
  (acceleration 1 (by decide)).trans (by decide)

end Purelib.Examples.Geometry.Sphere.Reference.Reversal

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CommonTime

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The actual parameter-map second partial is the same retained nonlinear speed derivative.

The original affine numerator and denominator have zero second polynomial
partials. Their genuine quotient second-jet relation keeps both first
quotient terms, and the original positive denominator cancels its true
cube. No derivative is inferred from a pointwise speed equality.
-/
private theorem parameter_second (time : Rational) (lower : 0 ≤ time) :
    ((parameterMap.x.derivative 0).derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      (Reference.Reversal.parameterSecond.eval (⟨time, 0⟩ : Canonical)).re := by
  let environment := Point.environment (⟨time, 0⟩ : Point Rational)
  let second := ((parameterMap.x.derivative 0).derivative 0).eval environment
  let speed := -2 / (1 + time) ^ 2
  have denominator : parameterMap.x.denominator.eval environment = 1 + time := by
    change (Sparse.add (Sparse.constant 1) (Sparse.atom 0)).eval environment = 1 + time
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
    rfl
  have denominatorFirst : (parameterMap.x.denominator.derivative 0).eval environment = (1 : Rational) := by
    have table : parameterMap.x.denominator.derivative 0 = Sparse.constant 1 := by
      apply CutMaps.polynomial_eq
      decide
    rewrite [table, Sparse.eval_constant]
    rfl
  have denominatorSecond : ((parameterMap.x.denominator.derivative 0).derivative 0).eval environment =
      (0 : Rational) := by rfl
  have numeratorSecond : ((parameterMap.x.numerator.derivative 0).derivative 0).eval environment =
      (0 : Rational) := by rfl
  have original := RationalFunction.derivative_eval_second_denominator 0 0 environment parameterMap.x
    (parameter_defined time lower).1
  rewrite [denominator, denominatorFirst, denominatorSecond, numeratorSecond,
    parameter_partial time lower, Reference.Reversal.tangent time lower] at original
  have relation : second * (1 + time) + speed + speed = 0 := by
    change second * (1 + time) + speed * 1 + (speed * 1 + _ * 0) = 0 at original
    exact (show second * (1 + time) + speed + speed =
      second * (1 + time) + speed * 1 + (speed * 1 + parameterMap.x.eval environment * 0) by ring1).trans original
  rewrite [Reference.Reversal.acceleration time lower]
  have nonzero := (Circle.reverseQuarter_denominator time lower).ne'
  have cubeNonzero := Fraction.Field.pow_ne_zero_direct _ nonzero 3
  apply Fraction.Field.mul_right_cancel_of_ne cubeNonzero
  change second * (1 + time) ^ 3 = (4 / (1 + time) ^ 3) * (1 + time) ^ 3
  have cancel := Fraction.Field.div_mul_cancel_of_ne (-2) ((1 + time) ^ 2)
    (Fraction.Field.pow_ne_zero_direct _ nonzero 2)
  calc
    _ = (second * (1 + time) + speed + speed) * (1 + time) ^ 2 -
        2 * (speed * (1 + time) ^ 2) := by ring1
    _ = 4 := by rewrite [relation, cancel]; ring1
    _ = _ := (Fraction.Field.div_mul_cancel_of_ne 4 _ cubeNonzero).symm

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CommonTime

namespace Purelib.Examples.Geometry.Sphere.Ordinary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere renaming preparations → arcPreparations

/-- Exact original curve indices adopt the circle acceleration law without rebuilding either derivative cache. -/
private theorem curve_acceleration_cleared (base : Canonical)
    {curve : RationalCurve} (curveOriginal : curve = Circle.circle base)
    (source : curve.Differential) {target : RationalCurve} (targetOriginal : target = source.tangentCurve)
    (acceleration : target.Differential) (time : Rational) :
    acceleration.tangent time * (⟨(time ^ 2 + 1) * ((time ^ 2 + 1) * (time ^ 2 + 1)), 0⟩ : Canonical) =
      base * (⟨4 * (3 * time ^ 2 - 1), 4 * time * (time ^ 2 - 3)⟩ : Canonical) := by
  cases curveOriginal
  cases targetOriginal
  exact Circle.acceleration_cleared base source acceleration time

/-- The same original arc and saved acceleration bank retain their genuine whole rational second jet. -/
private theorem acceleration_cleared (quarter : Quadrant) (time : Rational) :
    (differentials.get quarter).tangent time *
        (⟨(time ^ 2 + 1) * ((time ^ 2 + 1) * (time ^ 2 + 1)), 0⟩ : Canonical) =
      Sector.base quarter * (⟨4 * (3 * time ^ 2 - 1), 4 * time * (time ^ 2 - 3)⟩ : Canonical) :=
  curve_acceleration_cleared (Sector.base quarter) (boundaries.arc_curve quarter)
    (arcPreparations.get quarter).differential (curves_original quarter) (differentials.get quarter) time

end Purelib.Examples.Geometry.Sphere.Ordinary

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Vertices

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Topology.Surface.Triangulation
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Retain the original certified first incident corner of every actual mesh vertex once. -/
@[expose] public def firsts : DependentVector fun vertex : Fin 6 =>
    { original : Corner Octahedron.owner // original.vertex = vertex } :=
  .ofFn fun vertex => Octahedron.surface.firstCorner vertex

/-- Each saved first occurrence is the exact original manifold constructor and its vertex certificate. -/
private theorem firsts_original (vertex : Fin 6) :
    firsts.get vertex = Octahedron.surface.firstCorner vertex :=
  DependentVector.ofFn_get _ vertex

/-- The source coordinate belongs to that same retained first chart occurrence, including the distinct two poles. -/
public abbrev vertexPoint (vertex : Fin 6) := Cells.cornerPoint (firsts.get vertex).val

/-- The original retained chart occurrence reads the same original physical mesh vertex. -/
public theorem vertex_position (vertex : Fin 6) :
    Cells.position (firsts.get vertex).val.face (vertexPoint vertex) = Cells.vertexPosition vertex :=
  (Cells.corner_position (firsts.get vertex).val).trans
    (congrArg Cells.vertexPosition (firsts.get vertex).property)

/-- The same retained chart occurrence lies in its actual closed curved-cell domain at that original vertex. -/
public theorem vertex_contains (vertex : Fin 6) :
    Cells.Contains (firsts.get vertex).val.face (vertexPoint vertex) := by
  have inside := Cells.boundary_contains boundaries (firsts.get vertex).val 0 (by decide) (by decide)
  have point := (Cells.boundary_point_endpoints boundaries (firsts.get vertex).val).1
  exact Eq.mp (congrArg (Cells.Contains (firsts.get vertex).val.face) point) inside

/-- The genuinely missing coordinate-center metric is evaluated once from the same original retained partial bank. -/
@[expose] public def poleData := Field.Differential.ofPoint metricPartials (⟨0, 0⟩ : Point Rational)
  (Stereographic.metric_admitted ⟨0, 0⟩)

/-- The original coordinate-center metric factory retains its complete original coefficient and derivative owner. -/
private theorem poleData_original : poleData = Field.Differential.ofPoint metricPartials
    (⟨0, 0⟩ : Point Rational) (Stereographic.metric_admitted ⟨0, 0⟩) := by rfl

/-- The retained center snapshot has its true Gram value, distinct from the equatorial unit metric. -/
private theorem pole_metric : poleData.form = Gram.ofCoefficients 4 0 4 := by
  rewrite [poleData.form_eq]
  change Gram.ofCoefficients (Stereographic.density.eval (Point.environment (⟨0, 0⟩ : Point Rational)))
    ((RationalFunction.constant 0).eval (Point.environment (⟨0, 0⟩ : Point Rational)))
    (Stereographic.density.eval (Point.environment (⟨0, 0⟩ : Point Rational))) = _
  rewrite [RationalFunction.eval_constant, Stereographic.density_eval]
  rfl

/-- The original pole turn parameter is sixteen, without replacing its original metric or differential owner. -/
private theorem pole_parameter : poleData.form.determinant = 16 :=
  (congrArg Gram.determinant pole_metric).trans (by rfl)

/-- Construct the four genuinely missing pole corner records once through the original radial cache factory. -/
@[expose] public def poleCorners := Pole.corners poleData none

/-- The actual pole-corner bank is the same original supplied-radial construction, with no replacement jets. -/
private theorem poleCorners_original : poleCorners = Cells.Pole.Corners.ofRadials boundaries radials
    (fun quarter => (lefts quarter) 0) (fun quarter => (rights quarter) 0)
      Pole.left_original Pole.right_original poleData none := by rfl

/-- Materialize pole glyph points from the same cached radial vectors and complete original corner fields. -/
private def poleSector (quarter : Quadrant) : Triangles.Metric.Sector poleData.form := by
  let original := poleCorners.get quarter
  have point (value : Point Rational) : displacement (⟨0, 0⟩ : Point Rational) value = value := by
    apply Point.ext <;> dsimp only [displacement] <;> ring1
  let adopted := original.reindex (⟨0, 0⟩ : Point Rational) original.left original.right rfl
    (original.left_eq.trans (point _)) (original.right_eq.trans (point _))
  exact Triangles.Metric.Sector.ofCorner adopted

/-- Retain the four original metric pole-sector tuples before either physical pole link is read. -/
public def poleSectors : DependentVector fun _ : Quadrant => Triangles.Metric.Sector poleData.form :=
  .ofFn poleSector

/-- Each retained pole sector is exactly the same original cached-vector adopter. -/
private theorem poleSectors_original (quarter : Quadrant) : poleSectors.get quarter = poleSector quarter :=
  DependentVector.ofFn_get _ quarter

/-- The pole-sector view preserves both exact saved vectors and the full original metric corner lift. -/
public theorem poleSectors_fields (quarter : Quadrant) :
    (poleSectors.get quarter).corner.left = (poleCorners.get quarter).left ∧
      (poleSectors.get quarter).corner.right = (poleCorners.get quarter).right ∧
      (poleSectors.get quarter).lifted poleData.positive = (poleCorners.get quarter).lifted poleData.positive := by
  rewrite [poleSectors_original]
  exact ⟨rfl, rfl, rfl⟩

/-- Each local sector index belongs to the same retained original vertex link. -/
public abbrev Index (vertex : Fin 6) := Fin (Octahedron.orders vertex).corners.length

/-- The original pole labels remain zero and one in the original six-vertex surface. -/
public abbrev poleVertex (selected : Fin 2) : Fin 6 := selected.castLE (by decide)

/-- Both distinct original pole links retain the same number of actual ordered corner occurrences. -/
private theorem pole_lengths : ∀ selected : Fin 2,
    (Octahedron.orders (poleVertex selected)).corners.length = (Octahedron.orders 0).corners.length := by decide

/-- Transport only the bounded occurrence index to its same-value first-pole index. -/
private abbrev toNorth (selected : Fin 2) (index : Index (poleVertex selected)) : Pole.Index :=
  Fin.cast (pole_lengths selected) index

/-- Transport only the original bounded occurrence index into the distinct retained pole link. -/
private abbrev fromNorth (selected : Fin 2) (index : Pole.Index) : Index (poleVertex selected) :=
  Fin.cast (pole_lengths selected).symm index

/-- The same original occurrence index keeps its quarter tag across the two distinct pole links. -/
private theorem pole_quarter : ∀ (selected : Fin 2) (index : Index (poleVertex selected)),
    Cells.quadrant ((Octahedron.orders (poleVertex selected)).corners[index.val]'index.isLt).face =
      Cells.quadrant ((Octahedron.orders 0).corners[(toNorth selected index).val]'(toNorth selected index).isLt).face :=
  by decide

/-- Each pole row adopts the same four sector caches in its own original chronological corner order. -/
@[expose] public def poleRow (selected : Fin 2) : DependentVector fun _ : Index (poleVertex selected) =>
    Triangles.Metric.Sector poleData.form := .ofFn fun index =>
  poleSectors.get (Cells.quadrant
    ((Octahedron.orders (poleVertex selected)).corners[index.val]'index.isLt).face)

/-- Each pole row entry is the exact original quarter-sector lookup, without another sector factory. -/
public theorem poleRow_original (selected : Fin 2) (index : Index (poleVertex selected)) :
    (poleRow selected).get index = poleSectors.get (Cells.quadrant
      ((Octahedron.orders (poleVertex selected)).corners[index.val]'index.isLt).face) :=
  DependentVector.ofFn_get _ index

/-- The two pole rows read the original cached root sector's actual half-open membership. -/
private theorem poleRow_contains (selected : Fin 2) (index : Index (poleVertex selected)) (vector : Point Rational) :
    ((poleRow selected).get index).Contains vector ↔
      (Pole.sector poleData poleCorners (toNorth selected index)).Contains vector := by
  rewrite [poleRow_original]
  change Plane.Sector.Contains _ _ vector ↔ Plane.Sector.Contains _ _ vector
  rewrite [(poleSectors_fields _).1, (poleSectors_fields _).2.1, pole_quarter selected index]
  rfl

/-- Each physical pole's own retained sector row exhausts every nonzero tangent ray in its own original chart. -/
public theorem pole_cover (selected : Fin 2) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ∃ index : Index (poleVertex selected), ((poleRow selected).get index).Contains vector := by
  rcases Pole.root_covers poleData poleCorners vector nonzero with ⟨original, inside⟩
  refine ⟨fromNorth selected original, (poleRow_contains selected _ vector).mpr ?_⟩
  have same : toNorth selected (fromNorth selected original) = original := Fin.ext rfl
  rewrite [same]
  exact inside

/-- Half-open membership determines a unique actual original occurrence in either physical pole link. -/
public theorem pole_unique (selected : Fin 2) (first last : Index (poleVertex selected)) (vector : Point Rational)
    (before : ((poleRow selected).get first).Contains vector)
    (after : ((poleRow selected).get last).Contains vector) : first = last := by
  have actual := Pole.root_unique poleData poleCorners (toNorth selected first) (toNorth selected last) vector
    ((poleRow_contains selected first vector).mp before) ((poleRow_contains selected last vector).mp after)
  exact Fin.ext (congrArg (fun value : Pole.Index => value.val) actual)

/-- Either retained pole row has its independently calibrated full turn in the true original pole metric. -/
private theorem pole_word (selected : Fin 2) :
    Lifted.sum poleData.positive.2
      (fun index : Index (poleVertex selected) => ((poleRow selected).get index).lifted poleData.positive)
      (List.ofFn (fun index : Index (poleVertex selected) => index)) = Lifted.fullTurn poleData.positive.2 := by
  let next := fun (selected : Fin 2) (index : Index (poleVertex selected)) =>
    (⟨if index.val = 0 then 3 else index.val - 1, by
      have bounded : index.val < 4 := Eq.mp
        (congrArg (fun count => index.val < count) ((pole_lengths selected).trans (by decide))) index.isLt
      have small : (if index.val = 0 then 3 else index.val - 1) < 4 := by split <;> omega0
      exact Eq.mpr (congrArg (fun count => (if index.val = 0 then 3 else index.val - 1) < count)
        ((pole_lengths selected).trans (by decide))) small⟩ : Index (poleVertex selected))
  have quarterNext : ∀ (selected : Fin 2) (index : Index (poleVertex selected)),
      Cells.quadrant ((Octahedron.orders (poleVertex selected)).corners[(next selected index).val]'
        (next selected index).isLt).face =
      Quadrant.next (Cells.quadrant ((Octahedron.orders (poleVertex selected)).corners[index.val]'index.isLt).face) :=
    by decide
  have rays (index : Index (poleVertex selected)) :
      ((poleRow selected).get index).corner.left = Quadrant.axis
        (Cells.quadrant ((Octahedron.orders (poleVertex selected)).corners[index.val]'index.isLt).face) ∧
      ((poleRow selected).get index).corner.right = Quadrant.axis (Quadrant.next
        (Cells.quadrant ((Octahedron.orders (poleVertex selected)).corners[index.val]'index.isLt).face)) := by
    rewrite [poleRow_original]
    have original := Cells.Pole.Corners.rays boundaries radials (fun quarter => (lefts quarter) 0)
      (fun quarter => (rights quarter) 0) Pole.left_original Pole.right_original poleData poleCorners
      (Cells.quadrant ((Octahedron.orders (poleVertex selected)).corners[index.val]'index.isLt).face)
    exact ⟨(poleSectors_fields _).1.trans original.1, (poleSectors_fields _).2.1.trans original.2⟩
  have joined (index : Index (poleVertex selected)) :
      ((poleRow selected).get (next selected index)).corner.left =
        Point.Vector.scale 1 ((poleRow selected).get index).corner.right := by
    rewrite [(rays (next selected index)).1, (rays index).2, quarterNext]
    apply Point.ext <;> dsimp only [Point.Vector.scale] <;> ring1
  have ordering : ∀ selected : Fin 2,
      List.Perm ((List.ofFn (fun index : Index (poleVertex selected) => index)).map (next selected))
        (List.ofFn (fun index : Index (poleVertex selected) => index)) := by
    intro selected
    let items := List.ofFn (fun index : Index (poleVertex selected) => index)
    let shifted := items.map (next selected)
    have choices : selected = 0 ∨ selected = 1 :=
      (by decide : ∀ selected : Fin 2, selected = 0 ∨ selected = 1) selected
    rcases choices with rfl | rfl
    all_goals
      match observed : Purelib.Data.List.Permutation.certify shifted items with
      | .ok certified => exact certified.permutation
      | .error _ =>
        have accepted : (match Purelib.Data.List.Permutation.certify shifted items with
          | .ok _ => true | .error _ => false) = true := by decide
        rewrite [observed] at accepted
        exact False.elim (Bool.false_ne_true accepted)
  have distinct : ∀ selected : Fin 2,
      (List.ofFn (fun index : Index (poleVertex selected) => index)).Nodup := by decide
  have member (selected : Fin 2) (index : Index (poleVertex selected)) :
      index ∈ List.ofFn (fun original : Index (poleVertex selected) => original) :=
    Purelib.Data.List.Permutation.ofFn_mem (fun original : Index (poleVertex selected) => original) index
  let cut : Point Rational := ⟨1, 0⟩
  rcases pole_cover selected cut (by decide) with ⟨chosen, inside⟩
  exact Triangles.Metric.Sector.lifted_sum_of_cover poleData.positive
    (fun index => (poleRow selected).get index) (next selected) (fun _ => 1)
    (List.ofFn (fun index : Index (poleVertex selected) => index)) (ordering selected)
    (fun _ _ => by decide) (fun index _ => joined index) (distinct selected)
    cut (by decide) chosen (member selected chosen) inside
    (fun index _ actual => pole_unique selected index chosen cut actual inside)

/-- Retain the original coordinate values of both centers and the four actual equatorial axes. -/
@[expose] public def coordinates : DependentVector fun _ : Fin 6 => Point Rational :=
  .cons ⟨0, 0⟩ (.cons ⟨0, 0⟩
    (.cons (Quadrant.axis 0) (.cons (Quadrant.axis 1)
      (.cons (Quadrant.axis 2) (.cons (Quadrant.axis 3) .nil)))))

/-- Each retained coordinate is exactly the coordinate of the same original certified first chart occurrence. -/
public theorem coordinates_original (vertex : Fin 6) : coordinates.get vertex = vertexPoint vertex := by
  have choices : ∀ vertex : Fin 6, vertex = 0 ∨ vertex = 1 ∨ vertex = 2 ∨
      vertex = 3 ∨ vertex = 4 ∨ vertex = 5 := by decide
  rcases choices vertex with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Each actual vertex retains its original coefficient snapshot at the same saved coordinate. -/
public abbrev VertexData (vertex : Fin 6) := Field.Differential Cells.metric (coordinates.get vertex)
  (Stereographic.metric_admitted (coordinates.get vertex))

attribute [local irreducible] poleData Equator.metricData

/-- Adopt both pole rows from the true center snapshot and all four complete original equator snapshots. -/
@[expose] public def vertexData : DependentVector VertexData :=
  .cons poleData (.cons poleData
    (.cons (Equator.metricData.get 0) (.cons (Equator.metricData.get 1)
      (.cons (Equator.metricData.get 2) (.cons (Equator.metricData.get 3) .nil)))))

/-- The vertex data spine retains both pole operands and all four complete original equator values. -/
private theorem vertexData_original :
    vertexData.get 0 = poleData ∧ vertexData.get 1 = poleData ∧
      vertexData.get 2 = Equator.metricData.get 0 ∧ vertexData.get 3 = Equator.metricData.get 1 ∧
      vertexData.get 4 = Equator.metricData.get 2 ∧ vertexData.get 5 = Equator.metricData.get 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The actual vertex metric is induced by its same retained original chart's own two tangent columns. -/
private theorem metric_original (vertex : Fin 6) :
    (vertexData.get vertex).form = Chart.gram
      (Cells.tangent (firsts.get vertex).val.face (coordinates.get vertex) 0)
      (Cells.tangent (firsts.get vertex).val.face (coordinates.get vertex) 1) :=
  (vertexData.get vertex).form_eq.trans (Cells.metric_induced _ _)

/-- The vertex-sector family retains each vertex's own metric and exhaustive original link index. -/
public abbrev Sectors (vertex : Fin 6) := DependentVector fun _ : Index vertex =>
  Triangles.Metric.Sector (vertexData.get vertex).form

/-- Adopt both distinct pole rows and all four complete equator families without replaying their factories. -/
@[expose] public def sectors : DependentVector Sectors :=
  .cons (poleRow 0) (.cons (poleRow 1)
    (.cons (Equator.Stars.sectors.get 0) (.cons (Equator.Stars.sectors.get 1)
      (.cons (Equator.Stars.sectors.get 2) (.cons (Equator.Stars.sectors.get 3) .nil)))))

/-- The complete vertex spine preserves the chronological rows and complete original equator families. -/
public theorem sectors_original :
    sectors.get 0 = poleRow 0 ∧ sectors.get 1 = poleRow 1 ∧
      sectors.get 2 = Equator.Stars.sectors.get 0 ∧ sectors.get 3 = Equator.Stars.sectors.get 1 ∧
      sectors.get 4 = Equator.Stars.sectors.get 2 ∧ sectors.get 5 = Equator.Stars.sectors.get 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every actual mesh vertex's retained sector row exhausts its nonzero coordinate tangent rays. -/
private theorem covers (vertex : Fin 6) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ∃ index : Index vertex, ((sectors.get vertex).get index).Contains vector := by
  have choices : ∀ vertex : Fin 6, vertex = 0 ∨ vertex = 1 ∨ vertex = 2 ∨
      vertex = 3 ∨ vertex = 4 ∨ vertex = 5 := by decide
  rcases choices vertex with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pole_cover 0 vector nonzero
  · exact pole_cover 1 vector nonzero
  · exact Equator.Stars.sectors_cover 0 vector nonzero
  · exact Equator.Stars.sectors_cover 1 vector nonzero
  · exact Equator.Stars.sectors_cover 2 vector nonzero
  · exact Equator.Stars.sectors_cover 3 vector nonzero

/-- Half-open tangent membership identifies the unique retained original link occurrence at every actual mesh vertex. -/
private theorem unique (vertex : Fin 6) (first last : Index vertex) (vector : Point Rational)
    (before : ((sectors.get vertex).get first).Contains vector)
    (after : ((sectors.get vertex).get last).Contains vector) : first = last := by
  have choices : ∀ vertex : Fin 6, vertex = 0 ∨ vertex = 1 ∨ vertex = 2 ∨
      vertex = 3 ∨ vertex = 4 ∨ vertex = 5 := by decide
  rcases choices vertex with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pole_unique 0 first last vector before after
  · exact pole_unique 1 first last vector before after
  · exact Equator.Stars.sectors_unique 0 first last vector before after
  · exact Equator.Stars.sectors_unique 1 first last vector before after
  · exact Equator.Stars.sectors_unique 2 first last vector before after
  · exact Equator.Stars.sectors_unique 3 first last vector before after

/-- Every actual vertex's ordered metric-sector word has its derived full turn in that retained vertex's own parameter.

The two pole charts keep their true center metric, while equatorial rows
retain their separate pointwise metrics and all original sector caches.
This is a local tangent-sector charge, with no physical/source period or
Euler excess equation supplied or inferred.
-/
private theorem word (vertex : Fin 6) :
    Lifted.sum (vertexData.get vertex).positive.2
      (fun index : Index vertex => ((sectors.get vertex).get index).lifted (vertexData.get vertex).positive)
      (List.ofFn (fun index : Index vertex => index)) = Lifted.fullTurn (vertexData.get vertex).positive.2 := by
  have choices : ∀ vertex : Fin 6, vertex = 0 ∨ vertex = 1 ∨ vertex = 2 ∨
      vertex = 3 ∨ vertex = 4 ∨ vertex = 5 := by decide
  rcases choices vertex with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pole_word 0
  · exact pole_word 1
  · let cut : Point Rational := ⟨1, 0⟩
    let saved := Cells.Equator.prepareBounds 0 cut
    exact Equator.Stars.word_of_physical_cover 0 cut saved
      (Cells.Equator.tangentCover 0 cut saved) (by decide)
  · let cut : Point Rational := ⟨1, 0⟩
    let saved := Cells.Equator.prepareBounds 1 cut
    exact Equator.Stars.word_of_physical_cover 1 cut saved
      (Cells.Equator.tangentCover 1 cut saved) (by decide)
  · let cut : Point Rational := ⟨1, 0⟩
    let saved := Cells.Equator.prepareBounds 2 cut
    exact Equator.Stars.word_of_physical_cover 2 cut saved
      (Cells.Equator.tangentCover 2 cut saved) (by decide)
  · let cut : Point Rational := ⟨1, 0⟩
    let saved := Cells.Equator.prepareBounds 3 cut
    exact Equator.Stars.word_of_physical_cover 3 cut saved
      (Cells.Equator.tangentCover 3 cut saved) (by decide)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Vertices

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Examples.Geometry.Sphere renaming preparations → arcPreparations

/-- Original arc-map first tables retain the actual same prepared position curve. -/
public theorem arc_first_equations (quarter : Quadrant) :
    RationalMap.FirstDerivatives.Equations ((arcPreparations.get quarter).rationalMap 0) (curvePartials quarter) := by
  intro direction component
  exact (curve_partial_equations quarter direction component).trans
    (congrArg (fun map : RationalMap => (Point.environment map component).derivative direction)
      (curve_original quarter))

/-- Formal second partials of the same original arc map read its saved actual acceleration bank.

The second table is an erased coefficient expression over the original
first cache. The executable acceleration reader remains the same old
Ordinary differential; no derivative, map, preparation or scan is rebuilt.
-/
private theorem arc_second (quarter : Quadrant) (time : Rational) :
    (⟨((((curvePartials quarter).get 0).get 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)),
      ((((curvePartials quarter).get 0).get 1).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
      ⟨((Ordinary.differentials.get quarter).tangent time).re,
        ((Ordinary.differentials.get quarter).tangent time).im⟩ := by
  let seconds : RationalMap.SecondDerivatives := vectorOfFn fun direction =>
    vectorOfFn fun previous => vectorOfFn fun component =>
      (((curvePartials quarter).get previous).get component).derivative direction
  have equations (direction previous component : Fin 2) :
      ((seconds.get direction).get previous).get component =
        (((curvePartials quarter).get previous).get component).derivative direction := by
    dsimp only [seconds]
    rewrite [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
    rfl
  have actual := Prepared.rationalMap_second_of_partials (arcPreparations.get quarter)
    (Ordinary.differentials.get quarter) (Ordinary.curves_original quarter)
    (curvePartials quarter) (arc_first_equations quarter) seconds equations 0 1 (by decide)
    (fun input _ _ => boundaries.defined quarter 1 input) time (boundaries.defined quarter 1 time)
  rewrite [equations 0 0 0, equations 0 0 1] at actual
  exact actual

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Examples.Geometry.Sphere renaming preparations → arcPreparations

/-- The actual guarded target coordinate retains both original quotient domains at the nonlinear parameter.

The same saved parameter clearing and original arc domain define the
retained result; no literal composition, derivative bank or curve is built.
-/
public theorem target_defined (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    RationalMap.Defined (targetMaps quarter) (⟨time, 0⟩ : Point Rational) := by
  have outer : (curveMaps (Quadrant.reflected quarter)).Defined
      (CommonTime.parameterMap.eval (⟨time, 0⟩ : Point Rational)) := by
    rewrite [CommonTime.parameter_value, curve_original]
    exact (arcPreparations.get _).rationalMap_defined 0 _ (curve_defined _ _)
  exact (RationalMap.Composition.Realization.ofCaches _ _ parameterSource (targetMaps quarter)
    (target_realization quarter 0) (target_realization quarter 1)).defined _
      (CommonTime.parameter_defined time lower) outer

/-- The same retained target coordinate has the genuine second nonlinear parameter jet.

The original guarded coefficient identity and quotient composition law
retain the square-speed acceleration and the nonzero speed-derivative
velocity term. Both original coordinate domains are proved separately.
-/
private theorem target_second_component (quarter : Quadrant) (component : Fin 2)
    (time : Rational) (lower : 0 ≤ time) :
    (((Point.environment (targetMaps quarter) component).derivative 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) =
      (((Point.environment (curveMaps (Quadrant.reflected quarter)) component).derivative 0).derivative 0).eval
          (Point.environment (⟨Circle.reverseQuarter time, 0⟩ : Point Rational)) *
        (-2 / (1 + time) ^ 2) * (-2 / (1 + time) ^ 2) +
      ((Point.environment (curveMaps (Quadrant.reflected quarter)) component).derivative 0).eval
          (Point.environment (⟨Circle.reverseQuarter time, 0⟩ : Point Rational)) *
        (4 / (1 + time) ^ 3) := by
  let input := Point.environment (curveMaps (Quadrant.reflected quarter)) component
  let environment := Point.environment (⟨time, 0⟩ : Point Rational)
  let coordinates := Point.environment CommonTime.parameterMap
  let mapped := Point.environment (⟨Circle.reverseQuarter time, 0⟩ : Point Rational)
  have coordinatesDefined := CommonTime.parameterMap.coordinate_defined
    (⟨time, 0⟩ : Point Rational) (CommonTime.parameter_defined time lower)
  have agree (index : Fin 2) : mapped index = (coordinates index).eval environment := by
    have value := CommonTime.parameterMap.coordinate_eval (⟨time, 0⟩ : Point Rational) index
    rewrite [CommonTime.parameter_value] at value
    exact value
  have outer : input.Defined mapped := by
    apply (curveMaps (Quadrant.reflected quarter)).coordinate_defined
    rewrite [curve_original]
    exact (arcPreparations.get _).rationalMap_defined 0 _ (curve_defined _ _)
  have inputDefined := RationalFunction.defined_congr input mapped
    (fun index => (coordinates index).eval environment) agree outer
  have actual := (target_realization quarter component).second_derivative_eval environment
    (CommonTime.parameter_defined time lower) inputDefined 0 0
  have slope : ((coordinates 0).derivative 0).eval environment = -2 / (1 + time) ^ 2 := by
    exact (CommonTime.parameter_partial time lower).trans
      (congrArg Canonical.re (Reference.Reversal.tangent time lower))
  have curvature : (((coordinates 0).derivative 0).derivative 0).eval environment =
      4 / (1 + time) ^ 3 := by
    exact (CommonTime.parameter_second time lower).trans
      (congrArg Canonical.re (Reference.Reversal.acceleration time lower))
  have zero : ((coordinates 1).derivative 0).eval environment = 0 :=
    RationalFunction.derivative_eval_constant 0 environment 0
  have secondZero : (((coordinates 1).derivative 0).derivative 0).eval environment = 0 :=
    RationalFunction.derivative_eval_second_constant 0 0 environment 0
  have second := RationalFunction.eval_congr ((input.derivative 0).derivative 0) mapped
    (fun index => (coordinates index).eval environment) agree
  have first := RationalFunction.eval_congr (input.derivative 0) mapped
    (fun index => (coordinates index).eval environment) agree
  rewrite [slope, curvature, zero, secondZero, ← second, ← first] at actual
  exact actual.trans (by ring1)

/-- The retained target-map second jet reads the same old reflected arc acceleration and velocity.

The true speed derivative remains explicit even at both closed endpoints.
All acceleration and velocity readings come from the old original banks.
-/
private theorem target_acceleration (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    (⟨(((Point.environment (targetMaps quarter) 0).derivative 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)),
      (((Point.environment (targetMaps quarter) 1).derivative 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
      ⟨(-2 / (1 + time) ^ 2) * (-2 / (1 + time) ^ 2) *
          ((Ordinary.differentials.get (Quadrant.reflected quarter)).tangent (Circle.reverseQuarter time)).re +
          (4 / (1 + time) ^ 3) *
            ((arcPreparations.get (Quadrant.reflected quarter)).differential.tangent
              (Circle.reverseQuarter time)).re,
        (-2 / (1 + time) ^ 2) * (-2 / (1 + time) ^ 2) *
          ((Ordinary.differentials.get (Quadrant.reflected quarter)).tangent (Circle.reverseQuarter time)).im +
          (4 / (1 + time) ^ 3) *
            ((arcPreparations.get (Quadrant.reflected quarter)).differential.tangent
              (Circle.reverseQuarter time)).im⟩ := by
  have second := arc_second (Quadrant.reflected quarter) (Circle.reverseQuarter time)
  have first := (arcPreparations.get (Quadrant.reflected quarter)).rationalMap_first_of_partials 0
    (curvePartials (Quadrant.reflected quarter)) (arc_first_equations _ ) 0
    (⟨Circle.reverseQuarter time, 0⟩ : Point Rational) (curve_defined _ _)
  rewrite [ite_eq_left rfl, Point.environment_zero] at first
  have realSecond := congrArg Point.x second
  have imagSecond := congrArg Point.y second
  have realFirst := congrArg Point.x first
  have imagFirst := congrArg Point.y first
  rewrite [target_second_component quarter 0 time lower, target_second_component quarter 1 time lower]
  have seconds (component : Fin 2) := curve_partial_equations (Quadrant.reflected quarter) 0 component
  rewrite [seconds 0] at realSecond
  rewrite [seconds 1] at imagSecond
  rewrite [seconds 0] at realFirst
  rewrite [seconds 1] at imagFirst
  dsimp only at realSecond imagSecond realFirst imagFirst
  apply Point.ext
  · dsimp only
    rewrite [realSecond, realFirst]
    ring1
  · dsimp only
    rewrite [imagSecond, imagFirst]
    ring1

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Examples.Geometry.Sphere renaming preparations → arcPreparations

/-- Each original curve-map coordinate reads its saved velocity and acceleration jets. -/
private theorem arc_jets (quarter : Quadrant) (component : Fin 2) (time : Rational) :
    ((Point.environment (curveMaps quarter) component).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) =
      Point.environment ((arcPreparations.get quarter).chartTangent time) component ∧
    (((Point.environment (curveMaps quarter) component).derivative 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) =
      Point.environment (⟨((Ordinary.differentials.get quarter).tangent time).re,
        ((Ordinary.differentials.get quarter).tangent time).im⟩ : Point Rational) component := by
  have first := (arcPreparations.get quarter).rationalMap_first_of_partials 0
    (curvePartials quarter) (arc_first_equations quarter) 0 (⟨time, 0⟩ : Point Rational) (curve_defined _ _)
  rewrite [ite_eq_left rfl, Point.environment_zero] at first
  have second := arc_second quarter time
  rewrite [curve_partial_equations quarter 0 0, curve_partial_equations quarter 0 1] at first second
  rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) component with rfl | rfl
  · exact ⟨congrArg Point.x first, congrArg Point.x second⟩
  · exact ⟨congrArg Point.y first, congrArg Point.y second⟩

/-- The actual guarded chart-image coordinate reads the original chart Hessian and Jacobian on saved arc jets.

Both original source and overlap domains come from their retained
clearings. Every chart derivative is the original Transition cache; no
map, acceleration or derivative bank is computed by this reader.
-/
private theorem image_second_component (quarter : Quadrant) (component : Fin 2) (time : Rational) :
    let point := (arcPreparations.get quarter).chartPoint time
    let velocity := (arcPreparations.get quarter).chartTangent time
    let acceleration : Point Rational := ⟨((Ordinary.differentials.get quarter).tangent time).re,
      ((Ordinary.differentials.get quarter).tangent time).im⟩
    (((Point.environment (imageMaps quarter) component).derivative 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) =
      (((Transition.expressions.second.get 0).get 0).get component).eval (Point.environment point) *
        velocity.x * velocity.x +
      (((Transition.expressions.second.get 1).get 0).get component).eval (Point.environment point) *
        velocity.y * velocity.x +
      ((((Transition.expressions.second.get 0).get 1).get component).eval (Point.environment point) *
        velocity.x * velocity.y +
        (((Transition.expressions.second.get 1).get 1).get component).eval (Point.environment point) *
          velocity.y * velocity.y) +
      (((Transition.expressions.first.get 0).get component).eval (Point.environment point) * acceleration.x +
        ((Transition.expressions.first.get 1).get component).eval (Point.environment point) * acceleration.y) := by
  let input := Point.environment Transition.map component
  let environment := Point.environment (⟨time, 0⟩ : Point Rational)
  let mapped := Point.environment ((arcPreparations.get quarter).chartPoint time)
  let coordinates := Point.environment (curveMaps quarter)
  have inner : (curveMaps quarter).Defined (⟨time, 0⟩ : Point Rational) := by
    rewrite [curve_original]
    exact (arcPreparations.get quarter).rationalMap_defined 0 _ (curve_defined _ _)
  have agree (index : Fin 2) : mapped index = (coordinates index).eval environment := by
    have value := (curveMaps quarter).coordinate_eval (⟨time, 0⟩ : Point Rational) index
    have point := (arcPreparations.get quarter).rationalMap_eval 0
      (⟨time, 0⟩ : Point Rational) (curve_defined quarter time)
    change ((arcPreparations.get quarter).rationalMap 0).eval (⟨time, 0⟩ : Point Rational) =
      (arcPreparations.get quarter).chartPoint time at point
    rewrite [curve_original, point] at value
    exact value.trans (congrArg (fun map : RationalMap =>
      (Point.environment map index).eval environment) (curve_original quarter).symm)
  have domain : input.Defined (fun index => (coordinates index).eval environment) :=
    RationalFunction.defined_congr input mapped _ agree
      (Transition.map.coordinate_defined _ (chart_domain quarter time) component)
  have actual := (image_realization quarter component).second_derivative_eval environment inner domain 0 0
  have reading (expression : RationalFunction 2) :
      expression.eval (fun index => (coordinates index).eval environment) = expression.eval mapped :=
    RationalFunction.eval_congr expression _ _ (fun index => (agree index).symm)
  have second (direction previous : Fin 2) :
      (((Transition.expressions.second.get direction).get previous).get component).eval mapped =
        ((input.derivative previous).derivative direction).eval mapped :=
    congrArg (fun expression : RationalFunction 2 => expression.eval mapped)
      (Transition.expressions.second_original direction previous component)
  have first (direction : Fin 2) :
      ((Transition.expressions.first.get direction).get component).eval mapped =
        (input.derivative direction).eval mapped :=
    congrArg (fun expression : RationalFunction 2 => expression.eval mapped)
      (Transition.expressions.first_eq direction component)
  repeat rewrite [reading] at actual
  rewrite [← second 0 0, ← second 1 0, ← second 0 1, ← second 1 1, ← first 0, ← first 1,
    (arc_jets quarter 0 time).1, (arc_jets quarter 1 time).1,
    (arc_jets quarter 0 time).2, (arc_jets quarter 1 time).2] at actual
  exact actual

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Plane.Point.Vector
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.QuotientTrace (data)
open Purelib.Examples.Geometry.Sphere renaming preparations → arcPreparations

/-- The saved chart-image second jet is the product-rule pushforward of the original retained acceleration.

The original numeric Jacobian and both saved partial matrices are read
through their defining cache equations. All source, overlap and original
arc acceleration owners remain unchanged.
-/
private theorem image_acceleration (quarter : Quadrant) (time : Rational) :
    (⟨(((Point.environment (imageMaps quarter) 0).derivative 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)),
      (((Point.environment (imageMaps quarter) 1).derivative 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
      (data quarter time).pushforwardDerivative
        ((arcPreparations.get quarter).chartTangent time) ((arcPreparations.get quarter).chartTangent time)
        ⟨((Ordinary.differentials.get quarter).tangent time).re,
          ((Ordinary.differentials.get quarter).tangent time).im⟩ := by
  rewrite [image_second_component quarter 0 time, image_second_component quarter 1 time]
  dsimp only [RationalMap.Differential.pushforwardDerivative, RationalMap.Differential.jacobianVariation,
    transform, Matrix.add, Matrix.scalarScale]
  rewrite [(data quarter time).jacobian_eq, (data quarter time).derivatives_eq 0,
    (data quarter time).derivatives_eq 1, Transition.expressions.jacobian_eq,
    Transition.expressions.jacobianDerivatives_eq 0, Transition.expressions.jacobianDerivatives_eq 1]
  have point : (arcPreparations.get quarter).chartPoint time = boundaries.point quarter 1 time := rfl
  rewrite [← point]
  apply Point.ext <;> dsimp only [Matrix.RationalFunctions.eval, Matrix.map] <;> ring1

/-- The same original overlap cache pushes the saved arc acceleration to its true nonlinear reflected jet.

The finite identities of the original guarded map coordinates identify
both genuine second jets on their separate domains. The square-speed
acceleration and speed-derivative velocity term remain explicit, including
both closed endpoints; this is not an affine reversal law.
-/
public theorem chart_acceleration (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    (data quarter time).pushforwardDerivative
        ((arcPreparations.get quarter).chartTangent time) ((arcPreparations.get quarter).chartTangent time)
        ⟨((Ordinary.differentials.get quarter).tangent time).re,
          ((Ordinary.differentials.get quarter).tangent time).im⟩ =
      ⟨(-2 / (1 + time) ^ 2) * (-2 / (1 + time) ^ 2) *
          ((Ordinary.differentials.get (Quadrant.reflected quarter)).tangent
            (Circle.reverseQuarter time)).re +
          (4 / (1 + time) ^ 3) *
            ((arcPreparations.get (Quadrant.reflected quarter)).differential.tangent
              (Circle.reverseQuarter time)).re,
        (-2 / (1 + time) ^ 2) * (-2 / (1 + time) ^ 2) *
          ((Ordinary.differentials.get (Quadrant.reflected quarter)).tangent
            (Circle.reverseQuarter time)).im +
          (4 / (1 + time) ^ 3) *
            ((arcPreparations.get (Quadrant.reflected quarter)).differential.tangent
              (Circle.reverseQuarter time)).im⟩ := by
  have same :
      (⟨(((Point.environment (imageMaps quarter) 0).derivative 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        (((Point.environment (imageMaps quarter) 1).derivative 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
        ⟨(((Point.environment (targetMaps quarter) 0).derivative 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        (((Point.environment (targetMaps quarter) 1).derivative 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩ := by
    apply Point.ext
    · exact (identities quarter 0).second_derivative_eval 0 0 _
        (RationalMap.coordinate_defined (imageMaps quarter) _ (image_defined quarter time) 0)
        (RationalMap.coordinate_defined (targetMaps quarter) _ (target_defined quarter time lower) 0)
    · exact (identities quarter 1).second_derivative_eval 0 0 _
        (RationalMap.coordinate_defined (imageMaps quarter) _ (image_defined quarter time) 1)
        (RationalMap.coordinate_defined (targetMaps quarter) _ (target_defined quarter time lower) 1)
  exact (image_acceleration quarter time).symm.trans (same.trans (target_acceleration quarter time lower))

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Examples.Geometry.Sphere renaming preparations → arcPreparations

/-- The saved target first-partial bank reads the true reflected velocity with its original negative speed. -/
private theorem target_velocity (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    (⟨((targetPartials quarter).get 0).get 0 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      ((targetPartials quarter).get 0).get 1 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ :
        Point Rational) =
      ⟨(-2 / (1 + time) ^ 2) * ((arcPreparations.get (Quadrant.reflected quarter)).chartTangent
          (Circle.reverseQuarter time)).x,
        (-2 / (1 + time) ^ 2) * ((arcPreparations.get (Quadrant.reflected quarter)).chartTangent
          (Circle.reverseQuarter time)).y⟩ := by
  have outer : (curveMaps (Quadrant.reflected quarter)).Defined
      (CommonTime.parameterMap.eval (⟨time, 0⟩ : Point Rational)) := by
    rewrite [CommonTime.parameter_value, curve_original]
    exact (arcPreparations.get _).rationalMap_defined 0 _ (curve_defined _ _)
  have original (component : Fin 2) :=
    (RationalMap.Composition.Realization.ofCaches _ _ parameterSource (targetMaps quarter)
      (target_realization quarter 0) (target_realization quarter 1)).first_compose_of_partials
        (curvePartials (Quadrant.reflected quarter)) (curve_partial_equations _)
        parameterPartials (RationalMap.FirstDerivatives.ofMap_equations _) (targetPartials quarter)
        (target_partial_equations quarter) (⟨time, 0⟩ : Point Rational)
        (CommonTime.parameter_defined time lower) outer 0 component
  have parameterZero : ((parameterPartials.get 0).get 1).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) = 0 := by
    change (CommonTime.parameterMap.y.derivative 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) = 0
    exact RationalFunction.derivative_eval_constant 0 _ 0
  have real := original 0
  have imag := original 1
  rewrite [CommonTime.parameter_value, parameter_jet time, parameterZero,
    curve_partial_equations _ 0 0, (arc_jets _ 0 _).1] at real
  rewrite [CommonTime.parameter_value, parameter_jet time, parameterZero,
    curve_partial_equations _ 0 1, (arc_jets _ 1 _).1] at imag
  rewrite [Point.environment_zero] at real
  rewrite [Point.environment_one] at imag
  apply Point.ext
  · exact real.trans (by dsimp only; ring1)
  · exact imag.trans (by dsimp only; ring1)

/-- Actual saved target jets have the original signed angular coefficient, including the radial speed derivative.

The nonzero original arc velocity and original signed parameter speed
justify the two scalar normalizations. The genuine second-jet radial term
is cancelled by the owned angular-form law, not omitted from acceleration.
-/
private theorem target_eta (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    Differential.eta
      (⟨((targetPartials quarter).get 0).get 0 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        ((targetPartials quarter).get 0).get 1 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ :
          Pair Rational 1)
      ⟨(((Point.environment (targetMaps quarter) 0).derivative 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        (((Point.environment (targetMaps quarter) 1).derivative 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩ =
      (-2 / (1 + time) ^ 2) * (2 / (1 + (Circle.reverseQuarter time) ^ 2)) := by
  let speed := -2 / (1 + time) ^ 2
  let derivative := 4 / (1 + time) ^ 3
  let velocity : Pair Rational 1 :=
    ⟨((arcPreparations.get (Quadrant.reflected quarter)).differential.tangent (Circle.reverseQuarter time)).re,
      ((arcPreparations.get (Quadrant.reflected quarter)).differential.tangent (Circle.reverseQuarter time)).im⟩
  let acceleration : Pair Rational 1 :=
    ⟨((Ordinary.differentials.get (Quadrant.reflected quarter)).tangent (Circle.reverseQuarter time)).re,
      ((Ordinary.differentials.get (Quadrant.reflected quarter)).tangent (Circle.reverseQuarter time)).im⟩
  have nonzero : velocity ≠ 0 := by
    intro zero
    apply Ordinary.nonzero (Quadrant.reflected quarter) (Circle.reverseQuarter time)
    have real : velocity.re = 0 := congrArg Pair.re zero
    have imaginary : velocity.im = 0 := congrArg Pair.im zero
    exact (Ordinary.point_original _ _).trans (Canonical.ext real imaginary)
  have speedNonzero : speed ≠ 0 := by
    have negative := Reference.Reversal.tangent_negative time lower
    rewrite [Reference.Reversal.tangent time lower] at negative
    exact negative.ne
  have angular := Differential.scale_radial (by decide : (0 : Rational) < 1)
    velocity (Pair.scale speed acceleration) nonzero speed derivative speedNonzero
  have slope := Differential.tangent_scale speed velocity acceleration
  have curve := Ordinary.curve_eta (Sector.base (Quadrant.reflected quarter))
    (Sector.Boundaries.base_nonzero _) (boundaries.arc_curve _) (arcPreparations.get _).differential
    (Ordinary.curves_original _) (Ordinary.differentials.get _) (Circle.reverseQuarter time)
  rewrite [Ordinary.point_original] at curve
  have actualVelocity := target_velocity quarter time lower
  have actualAcceleration := target_acceleration quarter time lower
  have transformedVelocity :
      (⟨((targetPartials quarter).get 0).get 0 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        ((targetPartials quarter).get 0).get 1 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ :
          Pair Rational 1) = Pair.scale speed velocity :=
    Pair.ext (congrArg Point.x actualVelocity) (congrArg Point.y actualVelocity)
  have transformedAcceleration :
      (⟨(((Point.environment (targetMaps quarter) 0).derivative 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        (((Point.environment (targetMaps quarter) 1).derivative 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Pair Rational 1) =
        Pair.scale speed (Pair.scale speed acceleration) + Pair.scale derivative velocity := by
    apply Pair.ext
    · exact (congrArg Point.x actualAcceleration).trans (by
        rewrite [Pair.add_re]
        dsimp only [Pair.scale, speed, derivative, velocity, acceleration]
        ring1)
    · exact (congrArg Point.y actualAcceleration).trans (by
        rewrite [Pair.add_im]
        dsimp only [Pair.scale, speed, derivative, velocity, acceleration]
        ring1)
  rewrite [transformedVelocity, transformedAcceleration, angular, slope, curve]
  rfl

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

/-- The original target physical source is the negative angular coefficient of its genuine retained target jets. -/
private theorem target_angular_coefficient (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    coefficient quarter time =
      (⟨-Differential.eta
        (⟨((targetPartials quarter).get 0).get 0 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational)),
          ((targetPartials quarter).get 0).get 1 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ :
            Pair Rational 1)
        ⟨(((Point.environment (targetMaps quarter) 0).derivative 0).derivative 0).eval
            (Point.environment (⟨time, 0⟩ : Point Rational)),
          (((Point.environment (targetMaps quarter) 1).derivative 0).derivative 0).eval
            (Point.environment (⟨time, 0⟩ : Point Rational))⟩, 0⟩ : Canonical) := by
  rewrite [target_coefficient quarter time lower, PhysicalSources.faceCoefficient_original,
    Faces.arc_value, Reference.Reversal.tangent time lower, target_eta quarter time lower]
  apply Canonical.ext <;> dsimp only [Basic.mul_re, Basic.mul_im] <;> ring1

/-- The same saved kernel programme admits the true reversed target-jet coefficient without new heads or controllers. -/
private theorem target_angular_admitted (quarter : Quadrant) : Circle.Source.program.Admits (fun time =>
    (⟨-Differential.eta
      (⟨((targetPartials quarter).get 0).get 0 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        ((targetPartials quarter).get 0).get 1 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ :
          Pair Rational 1)
      ⟨(((Point.environment (targetMaps quarter) 0).derivative 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        (((Point.environment (targetMaps quarter) 1).derivative 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩, 0⟩ : Canonical)) :=
  (admitted quarter).congr (fun time lower _ => target_angular_coefficient quarter time lower)

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings
open Purelib.Examples.Geometry.Sphere renaming preparations → arcPreparations

/-- The retained sphere metric and connection give each opposite arc zero intrinsic geodesic coefficient.

The same saved acceleration, velocity and positive density enter the
intrinsic quotient. Its pointwise connection cache and true conformal
decomposition reduce to the independently proved original angular plus
physical-connection coefficient law; neither summand is set to zero.
-/
public theorem arc_intrinsic_zero (quarter : Quadrant) (time : Rational) :
    Geodesic.expressionValue densityFactor.factorization connectionExpressions
      ((arcPreparations.get quarter).chartPoint time)
      ((arcPreparations.get quarter).chartTangent time) ((arcPreparations.get quarter).chartTangent time)
      ⟨((Ordinary.differentials.get quarter).tangent time).re,
        ((Ordinary.differentials.get quarter).tangent time).im⟩ = 0 := by
  let point := (arcPreparations.get quarter).chartPoint time
  let velocity := (arcPreparations.get quarter).chartTangent time
  let acceleration : Point Rational := ⟨((Ordinary.differentials.get quarter).tangent time).re,
    ((Ordinary.differentials.get quarter).tangent time).im⟩
  have nonzero : (⟨velocity.x, velocity.y⟩ : Pair Rational 1) ≠ 0 := by
    intro zero
    apply Ordinary.nonzero quarter time
    exact (Ordinary.point_original quarter time).trans
      (Canonical.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have actual := (Geodesic.expressionValue_eq densityFactor.factorization connectionExpressions
    (values point).retained (values point).connection velocity velocity acceleration).trans
      (Geodesic.decomposition (factor := densityFactor)
        (values point).differential scaled velocity velocity acceleration nonzero)
  let face := Cells.oppositeFace quarter
  have index := Cells.quadrant_opposite quarter
  have original := ManifoldTangents.arc_geodesic_coefficient face time
  have velocityOriginal := (congrArg
    (fun differential : (boundaries.curve (Cells.quadrant face) 1).Differential => differential.tangent time)
    (Faces.arc_differential face)).trans
      (congrArg (fun selected : Quadrant => (arcPreparations.get selected).differential.tangent time) index)
  have accelerationOriginal := congrArg
    (fun selected : Quadrant => (Ordinary.differentials.get selected).tangent time) index
  have pointOriginal : Cells.boundaryPoint boundaries ⟨face, 1⟩ time = point :=
    congrArg (fun selected : Quadrant => (arcPreparations.get selected).chartPoint time) index
  have connectionOriginal : Faces.connectionValue ⟨face, 1⟩ time =
      RationalForm.value scaled.forms point velocity := by
    change RationalForm.value scaled.forms (Cells.boundaryPoint boundaries ⟨face, 1⟩ time)
      ⟨((Faces.faceDifferential ⟨face, 1⟩).tangent time).re,
        ((Faces.faceDifferential ⟨face, 1⟩).tangent time).im⟩ = _
    exact congrArg₂ (fun point velocity : Point Rational => RationalForm.value scaled.forms point velocity)
      pointOriginal (congrArg (fun velocity : Canonical => (⟨velocity.re, velocity.im⟩ : Point Rational))
        velocityOriginal)
  have angularOriginal := congrArg₂ (fun velocity acceleration : Canonical =>
    Differential.eta (⟨velocity.re, velocity.im⟩ : Pair Rational 1) ⟨acceleration.re, acceleration.im⟩)
      velocityOriginal accelerationOriginal
  have interpreted := congrArg₂ (fun angular connection : Rational => angular + connection)
    angularOriginal connectionOriginal
  exact actual.trans (interpreted.symm.trans original)

/-- The retained guarded target point is the same actual opposite arc at its true nonlinear parameter. -/
private theorem target_point (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    RationalMap.eval (targetMaps quarter) (⟨time, 0⟩ : Point Rational) =
      (arcPreparations.get (Quadrant.reflected quarter)).chartPoint (Circle.reverseQuarter time) := by
  have outer : (curveMaps (Quadrant.reflected quarter)).Defined
      (CommonTime.parameterMap.eval (⟨time, 0⟩ : Point Rational)) := by
    rewrite [CommonTime.parameter_value, curve_original]
    exact (arcPreparations.get _).rationalMap_defined 0 _ (curve_defined _ _)
  have actual := (RationalMap.Composition.Realization.ofCaches _ _ parameterSource (targetMaps quarter)
    (target_realization quarter 0) (target_realization quarter 1)).eval _
      (CommonTime.parameter_defined time lower) outer
  rewrite [CommonTime.parameter_value, curve_original] at actual
  exact actual.trans ((arcPreparations.get _).rationalMap_eval 0 _ (curve_defined _ _))

/-- The actual original target first and second tables retain the true zero intrinsic geodesic meaning.

The signed speed and its nonzero derivative both enter the real target
jets. The intrinsic quotient law cancels only the genuine radial term;
its remaining factor multiplies the original proved geodesic coefficient.
The target point, metric, density and connection remain original owners.
-/
private theorem target_intrinsic_zero (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    Geodesic.expressionValue densityFactor.factorization connectionExpressions
      (RationalMap.eval (targetMaps quarter) (⟨time, 0⟩ : Point Rational))
      ⟨((targetPartials quarter).get 0).get 0 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        ((targetPartials quarter).get 0).get 1 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩
      ⟨((targetPartials quarter).get 0).get 0 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        ((targetPartials quarter).get 0).get 1 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩
      ⟨(((Point.environment (targetMaps quarter) 0).derivative 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        (((Point.environment (targetMaps quarter) 1).derivative 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩ = 0 := by
  have speedNonzero : (-2 / (1 + time) ^ 2 : Rational) ≠ 0 := by
    have negative := Reference.Reversal.tangent_negative time lower
    rewrite [Reference.Reversal.tangent time lower] at negative
    exact negative.ne
  have actual := Geodesic.expressionValue_reparameterization densityFactor.factorization connectionExpressions
    ((arcPreparations.get (Quadrant.reflected quarter)).chartPoint (Circle.reverseQuarter time))
    ((arcPreparations.get (Quadrant.reflected quarter)).chartTangent (Circle.reverseQuarter time))
    (⟨((Ordinary.differentials.get (Quadrant.reflected quarter)).tangent (Circle.reverseQuarter time)).re,
      ((Ordinary.differentials.get (Quadrant.reflected quarter)).tangent (Circle.reverseQuarter time)).im⟩ :
        Point Rational) (-2 / (1 + time) ^ 2) (4 / (1 + time) ^ 3) speedNonzero
  rewrite [target_point quarter time lower, target_velocity quarter time lower,
    target_acceleration quarter time lower]
  exact actual.trans (by rewrite [arc_intrinsic_zero]; ring1)

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs

/-- The same original zero programme admits the actual target-table intrinsic geodesic coefficient.

The genuine local geodesic theorem changes only the admitted coefficient
meaning. The old programme, completed zero head and existing exact-zero
comparison are retained verbatim; no observer or controller runs here.
-/
private theorem target_intrinsic_admitted (quarter : Quadrant) : Phases.Source.program.Admits (fun time =>
    (⟨Geodesic.expressionValue densityFactor.factorization connectionExpressions
      (RationalMap.eval (targetMaps quarter) (⟨time, 0⟩ : Point Rational))
      ⟨((targetPartials quarter).get 0).get 0 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        ((targetPartials quarter).get 0).get 1 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩
      ⟨((targetPartials quarter).get 0).get 0 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        ((targetPartials quarter).get 0).get 1 |>.eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩
      ⟨(((Point.environment (targetMaps quarter) 0).derivative 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        (((Point.environment (targetMaps quarter) 1).derivative 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩, 0⟩ : Canonical)) := by
  apply Phases.Source.zero_admitted.congr
  intro time lower _
  exact (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (target_intrinsic_zero quarter time lower)).symm

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Vertices.Common

section

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Algebra.Quadratic (Pair)

/-- Each actual vertex retains its own positive-determinant parameter map into the same unit carrier. -/
public abbrev Change (vertex : Fin 6) :=
  Pair.ParameterMap Rational (vertexData.get vertex).form.determinant 1

/-- Materialize only the missing density-factor parameter maps from the same original vertex snapshots. -/
public def changes : DependentVector Change := .ofFn fun vertex =>
  densityFactor.parameterMap (vertexData.get vertex)

/-- Every stored map is the complete original positive determinant-factor constructor at that same vertex. -/
private theorem changes_original (vertex : Fin 6) : changes.get vertex =
    densityFactor.parameterMap (vertexData.get vertex) := DependentVector.ofFn_get _ vertex

/-- The retained parameter factor is the original metric density at that same saved chart coordinate. -/
private theorem factor_original (vertex : Fin 6) : (changes.get vertex).factor =
    density.eval (Point.environment (coordinates.get vertex)) := by
  rewrite [changes_original]
  rfl

/-- The actual original positive density, rather than a determinant-only assumption, orients the saved map. -/
public theorem factor_positive (vertex : Fin 6) : 0 < (changes.get vertex).factor := by
  rewrite [factor_original]
  exact densityFactor.density_positive _ (metric_admitted _)

/-- The actual coordinate frame retains the same original vertex metric, map and first axis. -/
private abbrev Frame (vertex : Fin 6) :=
  Gram.Frame (vertexData.get vertex).form (changes.get vertex) (⟨1, 0⟩ : Point Rational)

/-- Read the same original first metric coefficient as the cached positive axis quadrance. -/
private def frameAt (vertex : Fin 6) : Frame vertex :=
  Gram.Frame.ofQuadrance (changes.get vertex) (factor_positive vertex) ⟨1, 0⟩
    (vertexData.get vertex).form.matrix.a (by dsimp only [Gram.quadrance, Gram.pairing]; ring1)
    (vertexData.get vertex).positive.1

/-- Retain the six genuinely missing coordinate frames before any corner reader is called. -/
private def frames : DependentVector Frame := .ofFn frameAt

/-- Each retained frame is its original saved-map and quadrance construction, without another frame factory. -/
private theorem frames_original (vertex : Fin 6) : frames.get vertex = frameAt vertex :=
  DependentVector.ofFn_get _ vertex

/-- The same frame matrix reads the original metric row and the retained actual density factor. -/
private theorem frame_matrix (vertex : Fin 6) : (frames.get vertex).map.matrix =
    ⟨(vertexData.get vertex).form.matrix.a, (vertexData.get vertex).form.matrix.b, 0,
      (changes.get vertex).factor⟩ := (frames.get vertex).first_axis_matrix

/-- Read one actual retained sector in the common parameter through its own positive density factor. -/
private def corner (vertex : Fin 6) (index : Index vertex) : Lifted 1 :=
  Lifted.transport (changes.get vertex) (factor_positive vertex) (by decide)
    (((sectors.get vertex).get index).lifted (vertexData.get vertex).positive)

/-- The common corner reader retains the same complete original metric-sector cache and positive map. -/
private theorem corner_original (vertex : Fin 6) (index : Index vertex) : corner vertex index =
    Lifted.transport (changes.get vertex) (factor_positive vertex) (by decide)
      (((sectors.get vertex).get index).lifted (vertexData.get vertex).positive) := by rfl

/-- The transported original metric sector reads its own saved frame-coordinate ray product.

This correspondence uses the actual positive Gram and retained original
parameter map. It preserves the original sector and frame owners and does
not select or reconstruct any independent corner-path comparison.
-/
private theorem corner_frame_direction (vertex : Fin 6) (index : Index vertex) :
    let original := (sectors.get vertex).get index
    let left := transform (frames.get vertex).map.matrix original.corner.left
    let right := transform (frames.get vertex).map.matrix original.corner.right
    (corner vertex index).direction =
      Direction.ofPair ((⟨left.x, left.y⟩ : Pair Rational 1).conjugate * ⟨right.x, right.y⟩)
        ((frames.get vertex).turn_coordinates_nonzero (vertexData.get vertex).positive _ _
          original.corner.vectors_nonzero.1 original.corner.vectors_nonzero.2) := by
  exact (congrArg (Direction.transport (changes.get vertex))
    (((sectors.get vertex).get index).corner.direction_eq (vertexData.get vertex).positive)).trans
      ((frames.get vertex).direction_coordinates (vertexData.get vertex).positive _ _ _ _)

/-- Every actual original vertex-sector word retains its genuine full turn after positive density transport.

Both poles keep their true determinant-sixteen snapshots, the equators
keep their own unit snapshots, and all original chronological sector rows
remain operands. Transport preserves the full lift and integer carry.
-/
private theorem word (vertex : Fin 6) :
    Lifted.sum (by decide : (0 : Rational) < 1) (corner vertex)
      (List.ofFn (fun index : Index vertex => index)) = Lifted.fullTurn (by decide) := by
  have original := congrArg (Lifted.transport (changes.get vertex) (factor_positive vertex)
    (by decide : (0 : Rational) < 1)) (Vertices.word vertex)
  exact (Lifted.transport_sum (changes.get vertex) (factor_positive vertex)
    (vertexData.get vertex).positive.2 (by decide)
    (fun index : Index vertex => ((sectors.get vertex).get index).lifted (vertexData.get vertex).positive)
    (List.ofFn (fun index : Index vertex => index))).symm.trans
      (original.trans (Lifted.transport_fullTurn (changes.get vertex) (factor_positive vertex)
        (vertexData.get vertex).positive.2 (by decide)))

/-- The actual original closed vertex sector contributes zero defect after its true full-turn word is derived. -/
private theorem defect_zero (vertex : Fin 6) :
    Lifted.compose (Lifted.fullTurn (by decide : (0 : Rational) < 1))
      (Lifted.sum (by decide) (corner vertex) (List.ofFn (fun index : Index vertex => index))).inverse =
        Lifted.zero (by decide) := by
  rewrite [word]
  exact Lifted.compose_inverse _

end

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Surface.Triangulation

/-- The original pole-corner turn has zero real coordinate in its true retained center metric. -/
private theorem pole_real (quarter : Quadrant) : (poleCorners.get quarter).turn.re = 0 := by
  have rays := Cells.Pole.Corners.rays boundaries radials (fun quarter => (lefts quarter) 0)
    (fun quarter => (rights quarter) 0) Pole.left_original Pole.right_original poleData poleCorners quarter
  have actual := congrArg (fun value : Pair Rational poleData.form.determinant => value.re)
    (poleCorners.get quarter).turn_eq
  rewrite [rays.1, rays.2] at actual
  have reading : (poleData.form.turn (Quadrant.axis quarter) (Quadrant.axis (Quadrant.next quarter))).re = 0 := by
    rewrite [pole_metric]
    exact (by decide : ∀ quarter : Quadrant,
      ((Gram.ofCoefficients 4 0 4).turn (Quadrant.axis quarter) (Quadrant.axis (Quadrant.next quarter))).re = 0) quarter
  exact actual.trans reading

/-- The actual positive density map sends the same proper pole corner to its complete original quarter lift. -/
private theorem pole_lift (quarter : Quadrant)
    (change : Pair.ParameterMap Rational poleData.form.determinant 1) (positive : 0 < change.factor) :
    Lifted.transport change positive (by decide : (0 : Rational) < 1)
      ((poleCorners.get quarter).lifted poleData.positive) =
        Lifted.positiveTurn (by decide) (Direction.imaginary : Direction 1) := by
  let original := poleCorners.get quarter
  let scale := change.factor * original.turn.im
  have scalePositive : 0 < scale := Arithmetic.mul_pos_direct positive original.oriented
  have pair : change.apply original.turn = Pair.scale scale (Direction.imaginary : Direction 1).value := by
    apply Pair.ext
    · change original.turn.re = scale * 0
      exact (pole_real quarter).trans (by ring1)
    · change change.factor * original.turn.im = scale * 1
      dsimp only [scale]
      ring1
  have normalized := (Direction.ofPair_scale scale scalePositive
    (Direction.imaginary : Direction 1).value Direction.imaginary.nonzero).trans
      (Direction.ofPair_value (Direction.imaginary : Direction 1))
  apply Lifted.ext
  · change Direction.transport change (Direction.ofPair original.turn original.turn_ne_zero) = _
    rewrite [Direction.transport_ofPair]
    apply Direction.ext
    change Direction.normalizedPair (change.apply original.turn) = (Direction.imaginary : Direction 1).value
    rewrite [pair]
    exact congrArg Direction.value normalized
  · rfl

/-- Each pole row keeps its exact sector cache while its actual positive density map supplies the quarter lift. -/
private theorem pole_row_lift (selected : Fin 2) (index : Index (poleVertex selected))
    (change : Pair.ParameterMap Rational poleData.form.determinant 1) (positive : 0 < change.factor) :
    Lifted.transport change positive (by decide : (0 : Rational) < 1)
      (((poleRow selected).get index).lifted poleData.positive) =
        Lifted.positiveTurn (by decide) (Direction.imaginary : Direction 1) := by
  rewrite [poleRow_original]
  exact (congrArg (Lifted.transport change positive (by decide : (0 : Rational) < 1))
    (poleSectors_fields _).2.2).trans (pole_lift _ change positive)

attribute [local irreducible] poleData Equator.metricData

/-- Every transported original vertex-sector reading is its own independent saved corner comparison.

Pole turns use the true center Gram and positive density map. Equator
turns adopt their existing source/mapped sector and independent-scan
correspondence, then the genuine positive same-parameter map law. No scan,
corner, frame or parameter witness is reconstructed by this reading.
-/
private theorem corner_scan (vertex : Fin 6) (index : Index vertex) :
    corner vertex index = Equator.Stars.reading
      ((Octahedron.orders vertex).corners[index.val]'index.isLt) := by
  have adopted {source : Rational} (same : source = 1) (change : Pair.ParameterMap Rational source 1)
      (positive : 0 < change.factor) (original : Lifted source) (scanned : Lifted 1)
      (meaning : HEq original scanned) :
      Lifted.transport change positive (by decide : (0 : Rational) < 1) original = scanned := by
    cases same
    exact (Lifted.transport_same_parameter change positive (by decide) original).trans (eq_of_heq meaning)
  have equatorParameter (quarter : Quadrant) : (Equator.metricData.get quarter).form.determinant = 1 :=
    (congrArg Gram.determinant (Equator.Stars.metric_axis quarter)).trans rfl
  rcases (by decide : ∀ vertex : Fin 6, vertex = 0 ∨ vertex = 1 ∨ vertex = 2 ∨
    vertex = 3 ∨ vertex = 4 ∨ vertex = 5) vertex with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pole_row_lift 0 index (changes.get 0) (factor_positive 0)).trans
      (Scans.turn_value (Cells.quadrant ((Octahedron.orders 0).corners[index.val]'index.isLt).face)
        ((Octahedron.orders 0).corners[index.val]'index.isLt).position).symm
  · exact (pole_row_lift 1 index (changes.get 1) (factor_positive 1)).trans
      (Scans.turn_value (Cells.quadrant ((Octahedron.orders 1).corners[index.val]'index.isLt).face)
        ((Octahedron.orders 1).corners[index.val]'index.isLt).position).symm
  · have meaning := Equator.Stars.sector_meaning 0 index
    have actual := adopted (equatorParameter 0) (changes.get 2) (factor_positive 2)
      (((Equator.Stars.sectors.get 0).get index).lifted (Equator.metricData.get 0).positive)
      (Equator.Stars.reading (Equator.Stars.occurrence 0 index)) meaning
    exact actual
  · have meaning := Equator.Stars.sector_meaning 1 index
    have actual := adopted (equatorParameter 1) (changes.get 3) (factor_positive 3)
      (((Equator.Stars.sectors.get 1).get index).lifted (Equator.metricData.get 1).positive)
      (Equator.Stars.reading (Equator.Stars.occurrence 1 index)) meaning
    exact actual
  · have meaning := Equator.Stars.sector_meaning 2 index
    have actual := adopted (equatorParameter 2) (changes.get 4) (factor_positive 4)
      (((Equator.Stars.sectors.get 2).get index).lifted (Equator.metricData.get 2).positive)
      (Equator.Stars.reading (Equator.Stars.occurrence 2 index)) meaning
    exact actual
  · have meaning := Equator.Stars.sector_meaning 3 index
    have actual := adopted (equatorParameter 3) (changes.get 5) (factor_positive 5)
      (((Equator.Stars.sectors.get 3).get index).lifted (Equator.metricData.get 3).positive)
      (Equator.Stars.reading (Equator.Stars.occurrence 3 index)) meaning
    exact actual

/-- The same original independently scanned vertex-corner word has its transported metric-sector full turn. -/
private theorem scanned_word (vertex : Fin 6) :
    Lifted.sum (by decide : (0 : Rational) < 1) Equator.Stars.reading (Octahedron.orders vertex).corners =
      Lifted.fullTurn (by decide) := by
  have actual := Lifted.sum_congr (by decide : (0 : Rational) < 1)
    (List.ofFn (fun index : Index vertex => index)) (corner vertex)
    (fun index => Equator.Stars.reading ((Octahedron.orders vertex).corners[index.val]'index.isLt))
    (fun index _ => corner_scan vertex index)
  have original := Lifted.sum_getElem (by decide : (0 : Rational) < 1)
    Equator.Stars.reading (Octahedron.orders vertex).corners
  exact (actual.trans original).symm.trans (word vertex)

end

section

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Data.List

/-- Retain the actual three corner readings minus the half-turn reference for every original face. -/
private def faceExcesses : VectorData (Lifted 1) 8 := vectorOfFn fun face =>
  Lifted.compose (Lifted.sum (by decide : (0 : Rational) < 1) Equator.Stars.reading
    (Corner.faceEnumeration Octahedron.owner face)) (Lifted.halfTurn (by decide)).inverse

/-- Each face excess preserves its three original corner occurrences, cached scans and complete signed lift. -/
private theorem faceExcesses_original (face : Fin 8) : faceExcesses.get face =
    Lifted.compose (Lifted.sum (by decide : (0 : Rational) < 1) Equator.Stars.reading
      (Corner.faceEnumeration Octahedron.owner face)) (Lifted.halfTurn (by decide)).inverse := vectorOfFn_apply _ face

/-- Compose the eight actual retained face excesses in the original bounded face order. -/
private def excess := Lifted.sum (by decide : (0 : Rational) < 1) faceExcesses.get
  (List.ofFn (fun face : Fin 8 => face))

/-- The whole excess is the same ordered fold of the complete retained face-excess bank. -/
private theorem excess_original : excess = Lifted.sum (by decide : (0 : Rational) < 1) faceExcesses.get
    (List.ofFn (fun face : Fin 8 => face)) := by rfl

/-- Every actual sphere face has genuine nonzero quarter-turn excess from its three independent corner scans. -/
private theorem face_excess (face : Fin 8) : faceExcesses.get face =
    Lifted.positiveTurn (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1) := by
  let quarter := Lifted.positiveTurn (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1)
  have original := Lifted.sum_congr (by decide : (0 : Rational) < 1)
    (Corner.faceEnumeration Octahedron.owner face) Equator.Stars.reading (fun _ => quarter)
    (fun corner _ => Scans.turn_value (Cells.quadrant corner.face) corner.position)
  have same := Lifted.sum_constant quarter (Corner.faceEnumeration Octahedron.owner face)
  have length : (Corner.faceEnumeration Octahedron.owner face).length = 3 := OfFn.Basic.length_ofFn
  rewrite [length] at same
  have reading : Lifted.compose (Lifted.naturalMultiple quarter 3) (Lifted.halfTurn (by decide)).inverse =
      quarter := by
    apply Lifted.ext
    · apply Direction.ext
      apply Pair.ext <;> decide
    · decide
  exact (faceExcesses_original face).trans
    ((congrArg (fun value : Lifted 1 => Lifted.compose value (Lifted.halfTurn (by decide)).inverse)
      (original.trans same)).trans reading)

/-- Actual transported metric-star fullness makes each original closed vertex defect zero. -/
private theorem vertex_defect_zero (vertex : Fin 6) :
    Lifted.compose
      (Lifted.multiple (Lifted.halfTurn (by decide : (0 : Rational) < 1))
        (Expression.unitWeight (orders := Octahedron.orders) vertex))
      (Lifted.sum (by decide) Equator.Stars.reading (Octahedron.orders vertex).corners).inverse =
        Lifted.zero (by decide) := by
  have weight : Expression.unitWeight (orders := Octahedron.orders) vertex = 2 := by
    dsimp only [Expression.unitWeight]
    rewrite [Octahedron.closed_links]
    rfl
  have halves : Lifted.multiple (Lifted.halfTurn (by decide : (0 : Rational) < 1)) 2 =
      Lifted.fullTurn (by decide) := by
    change Lifted.compose (Lifted.naturalMultiple (Lifted.halfTurn (by decide)) 1)
      (Lifted.halfTurn (by decide)) = _
    rewrite [Lifted.naturalMultiple_one]
    exact Lifted.halfTurn_compose _
  rewrite [weight, halves, scanned_word]
  exact Lifted.compose_inverse _

/-- The genuine sphere excess inventory has the independent original Euler turn, without a flat triangle premise.

Original closed star sectors establish zero vertex defect only after
positive metric-frame transport and original-scan correspondence. The
general incidence identity retains every nonzero face excess and obtains
the integer solely from the independent original Octahedron surface.
-/
private theorem excess_euler : excess =
    Lifted.integerTurns (by decide : (0 : Rational) < 1) Octahedron.owner.eulerCharacteristic := by
  have zeros := Lifted.sum_congr (by decide : (0 : Rational) < 1)
    (List.ofFn (fun vertex : Fin 6 => vertex))
    (fun vertex => Lifted.compose
      (Lifted.multiple (Lifted.halfTurn (by decide)) (Expression.unitWeight (orders := Octahedron.orders) vertex))
      (Lifted.sum (by decide) Equator.Stars.reading (Octahedron.orders vertex).corners).inverse)
    (fun _ => Lifted.zero (by decide)) (fun vertex _ => vertex_defect_zero vertex)
  have vertexZero := zeros.trans (Lifted.sum_zero (by decide) (List.ofFn (fun vertex : Fin 6 => vertex)))
  have actual := corner_inventory_euler (by decide : (0 : Rational) < 1) Octahedron.surface
    Reference.enumeration Equator.Stars.reading
  rewrite [vertexZero, Lifted.zero_compose] at actual
  have retained := Lifted.sum_congr (by decide : (0 : Rational) < 1) (List.ofFn (fun face : Fin 8 => face))
    faceExcesses.get (fun face => Lifted.compose
      (Lifted.sum (by decide) Equator.Stars.reading (Corner.faceEnumeration Octahedron.owner face))
      (Lifted.halfTurn (by decide)).inverse) (fun face _ => faceExcesses_original face)
  exact retained.trans actual

/-- The same original excess inventory has independently counted signed winding two and its full direction. -/
private theorem excess_two : excess = Lifted.integerTurns (by decide : (0 : Rational) < 1) 2 :=
  excess_euler.trans (congrArg (Lifted.integerTurns (by decide)) Octahedron.euler)

/-- The actual excess count is read from its original full lifted inventory before any source interpretation. -/
private theorem excess_count : excess.winding = Octahedron.owner.eulerCharacteristic :=
  congrArg Lifted.winding excess_euler

end

section

open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple (intMultiple)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial.Realized.Canonical

/-- Keep the exact original curvature output and canonical period owners in a compact signed-index type. -/
private def CurvatureReading (count : Int) := NamedEquivalent Surface.Programs.output.name
  (intMultiple count canonicalFolds.1).name

/-- Adopt the complete original paid curvature comparison at its original independently counted Euler index. -/
private def sourceReading : CurvatureReading Octahedron.owner.eulerCharacteristic :=
  Surface.Programs.Period.source_reading

/-- The actual original curvature-source whole has its retained canonical reading indexed by the genuine excess.

The original paid curvature/period comparison is the sole analytic factor.
Only its independent Euler index is transported to the proved full excess
count. No source controller, programme, observation, scan or canonical
period factory is invoked, and geometric winding is not used as an integral
or coefficient equality theorem.
-/
private def curvature_excess : CurvatureReading excess.winding :=
  Eq.ndrec (a := Octahedron.owner.eulerCharacteristic)
    (motive := CurvatureReading) sourceReading excess_count.symm

attribute [local irreducible] CurvatureReading sourceReading excess faceExcesses

/-- The excess-indexed source comparison retains the complete original paid curvature controller by index transport. -/
private theorem curvature_excess_original : curvature_excess =
    Eq.ndrec (a := Octahedron.owner.eulerCharacteristic)
    (motive := CurvatureReading) sourceReading excess_count.symm := by
  exact @Eq.refl (CurvatureReading excess.winding) curvature_excess

end

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Vertices.Common
