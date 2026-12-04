module
import Purelib.Geometry.Triangles.Metric

import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing

public import Purelib.Integration.Program.Gaussian.Admission.Reversal

import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian

import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
import Purelib.Geometry.Surfaces.Triangulation.Turning.Transport
public import Purelib.Geometry.Surfaces.Triangulation.Realization.Planar
import Purelib.Geometry.Surfaces.Triangulation.Face.Isometry
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Topology.Surface.Triangulation.Corner
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
import Purelib.Topology.Polygon.Stokes
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Sign.Jump
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions

/-!
# Actual signed coordinate paths for original mesh expressions

The original surface expression selects actual local corner paths,
half-unit paths and their ordered joins and reversals. The original metric
realization, face parameter maps and every signed corner occurrence remain
indices. Euler is derived only after constructing the reference path.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Expression

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold CornerEnumeration Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Lifted Direction)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Turning (Segment point vertexQuarterPhase)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)

section Original

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Triangulation.Realization surface inputs} {parameter : Rational}

/-- Construct an actual original coordinate refinement for each retained signed geometric expression.

Each original corner uses its cached positive turn in one actual segment.
The local half-unit convention constructs true finite quarter paths;
addition joins their actual retained endpoints. Negation derives the
original child's required initial ray and reverses that same whole path.
No Euler count, candidate winding or desired total equality is supplied.
-/
def path (common : CommonParameter realization.bank parameter) :
    (value : Expression realization.bank) → (base : Direction parameter) →
      Refinement.TurnPath common.positive base (value.evaluate common)
  | .zero, base => ⟨base, [], .empty base, rfl⟩
  | .half count, base => Refinement.TurnPath.halfMultiple common.positive base count
  | .corner occurrence, base =>
      let segment := Segment.ofTurn base (common.corner occurrence)
        (common.corner_winding occurrence) (common.corner_im_pos occurrence)
      let original : Polygon.Turning.Realization common.positive common.corner base [occurrence] :=
        .cons segment (.nil segment.product)
      Refinement.TurnPath.cast rfl (Lifted.sum_singleton common.positive common.corner occurrence)
        (Refinement.TurnPath.ofOriginal original)
  | .add before after, base =>
      let first := path common before base
      let last := path common after first.terminal
      Refinement.TurnPath.append first last
  | .negate value, base =>
      let turn := value.evaluate common
      let source := Direction.multiply common.positive base turn.direction.conjugate
      let original := path common value source
      have terminal : original.terminal = base := original.terminal_eq.trans (by
        change Direction.multiply common.positive
          (Direction.multiply common.positive base turn.direction.conjugate) turn.direction = base
        rewrite [Direction.multiply_assoc, Direction.conjugate_multiply, Direction.multiply_one]
        rfl)
      Refinement.TurnPath.cast terminal rfl original.reverse

/-- The constructed reference retains the original expression's complete signed turn from its actual scans. -/
theorem path_turn (common : CommonParameter realization.bank parameter) (value : Expression realization.bank)
    (base : Direction parameter) : (path common value base).original.turn = value.evaluate common :=
  (path common value base).turn_eq

/-- The original mesh reference's actual scanned turn has the independently derived Euler coefficient.

Construction precedes Euler normalization. The original link convention,
corner enumeration, incidence counts and derived face dissections supply
the Euler law; the reference retains all original signed occurrences and
independent quarter and corner scans.
-/
theorem total_path_turn (common : CommonParameter realization.bank parameter) (enumeration : CornerEnumeration surface)
    (base : Direction parameter) :
    (path common (totalContribution (orders := orders) (realization := realization.bank)) base).original.turn =
      Lifted.integerTurns common.positive owner.eulerCharacteristic :=
  (path_turn common _ base).trans ((common.gaussBonnet enumeration).trans
    (Lifted.multiple_fullTurn common.positive owner.eulerCharacteristic))

/-- The same independently constructed mesh reference closes at its original actual source ray. -/
theorem total_path_terminal (common : CommonParameter realization.bank parameter)
    (enumeration : CornerEnumeration surface)
    (base : Direction parameter) :
    (path common (totalContribution (orders := orders) (realization := realization.bank)) base).terminal = base := by
  have terminal := (path common (totalContribution (orders := orders)
    (realization := realization.bank)) base).original.terminal_direction
  rewrite [total_path_turn common enumeration base] at terminal
  exact terminal.trans (Direction.multiply_one common.positive base)

/-- The original included-ray reference's independent scanner has the independently derived Euler crossing count. -/
theorem total_path_crossings (common : CommonParameter realization.bank parameter)
    (enumeration : CornerEnumeration surface) :
    (path common (totalContribution (orders := orders)
      (realization := realization.bank)) Direction.one).original.crossings =
      owner.eulerCharacteristic := by
  have evaluation := (common.gaussBonnet enumeration).trans
    (Lifted.multiple_fullTurn common.positive owner.eulerCharacteristic)
  exact (path common (totalContribution (orders := orders)
    (realization := realization.bank)) Direction.one).crossings_eq.trans
    (congrArg Lifted.winding evaluation)

/-- The closed mesh reference keeps factor four and its independently counted Euler winding in the raw index. -/
theorem total_path_raw (common : CommonParameter realization.bank parameter) (enumeration : CornerEnumeration surface) :
    Basic.chainRaw coordinatePolynomial
      (point (Direction.one : Direction parameter))
      (path common (totalContribution (orders := orders) (realization := realization.bank)) Direction.one).points =
        4 * owner.eulerCharacteristic := by
  let actual := path common (totalContribution (orders := orders) (realization := realization.bank)) Direction.one
  have raw := actual.raw_eq
  have endpoint := congrArg (fun direction : Direction parameter =>
    vertexQuarterPhase coordinatePolynomial (point direction))
      (total_path_terminal common enumeration Direction.one)
  have evaluation := (common.gaussBonnet enumeration).trans
    (Lifted.multiple_fullTurn common.positive owner.eulerCharacteristic)
  have winding : ((totalContribution (orders := orders) (realization := realization.bank)).evaluate common).winding =
      owner.eulerCharacteristic := congrArg Lifted.winding evaluation
  rewrite [endpoint] at raw
  exact raw.trans ((congrArg (fun count : Int =>
    vertexQuarterPhase coordinatePolynomial (point (Direction.one : Direction parameter)) -
      vertexQuarterPhase coordinatePolynomial (point (Direction.one : Direction parameter)) + 4 * count) winding).trans
        (by omega0))

end Original

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}

/-- A planar mesh reference retains its actual inputs, realization, maps, corner orders, expression and scanned path.

The final equations identify the same original planar inputs and signed
contribution construction. All data remain indexed by the supplied original
manifold, positions and Gram form; no winding or Euler value is an input.
-/
abbrev PlanarReference (surface : Manifold gluing orders)
    (positions : VectorData (Point Rational) vertexCount) (form : Gram Rational) :=
  (inputs : VectorData FaceData faceCount) ×
    (realization : Triangulation.Realization surface inputs) ×
      (common : CommonParameter realization.bank form.determinant) ×
        (_enumeration : CornerEnumeration surface) ×
          (value : Expression realization.bank) ×
            {actual : Refinement.TurnPath common.positive Direction.one (value.evaluate common) //
              (∀ index, inputs index = FaceData.ofPlanar owner positions index form) ∧
                value = totalContribution (orders := orders) ∧ actual = path common value Direction.one}

namespace PlanarReference

variable {surface : Manifold gluing orders} {positions : VectorData (Point Rational) vertexCount}
  {form : Gram Rational}

/-- The same retained original planar face inputs. -/
abbrev inputs (reference : PlanarReference surface positions form) := reference.1

/-- The original realization retains the same constructed face outcome bank and genuine seam certificates. -/
abbrev realization (reference : PlanarReference surface positions form) := reference.2.1

/-- The same retained original unit-factor common-parameter map bank. -/
abbrev common (reference : PlanarReference surface positions form) := reference.2.2.1

/-- Both independently retained original corner orders and their genuine occurrence permutation. -/
abbrev enumeration (reference : PlanarReference surface positions form) := reference.2.2.2.1

/-- The retained signed contribution expression constructed from the actual original checked links. -/
abbrev expression (reference : PlanarReference surface positions form) := reference.2.2.2.2.1

/-- The actual retained independently scanned original signed reference path. -/
abbrev path (reference : PlanarReference surface positions form) := reference.2.2.2.2.2.val

/-- The retained planar inputs read their same original positions and Gram form. -/
theorem inputs_eq (reference : PlanarReference surface positions form) (index : Fin faceCount) :
    reference.inputs index = FaceData.ofPlanar owner positions index form := reference.2.2.2.2.2.property.1 index

/-- The same retained planar dissection vector reads its actual original outgoing mesh displacement.

Only the two original point-cache equations are transported. The
reference realization, face, dissection vector and mesh occurrence keep
their nominal owners; no face or reference constructor is rebuilt.
-/
theorem edgeVector_eq (reference : PlanarReference surface positions form) (occurrence : Corner owner) :
    (reference.realization.face occurrence.face).triangle.edgeVectorAt occurrence.position =
      Point.Vector.displacement (positions occurrence.vertex)
        (positions occurrence.next.vertex) := by
  have first := (congrArg (fun data : FaceData => data.points occurrence.position)
    (reference.inputs_eq occurrence.face)).trans
      (FaceData.ofPlanar_points owner positions occurrence.face form occurrence.position)
  have last := (congrArg (fun data : FaceData => data.points (Corner.nextPosition occurrence.position))
    (reference.inputs_eq occurrence.face)).trans
      (FaceData.ofPlanar_points owner positions occurrence.face form (Corner.nextPosition occurrence.position))
  exact ((reference.realization.face occurrence.face).edgeVector_readback occurrence.position).trans
    (congrArg₂ Point.Vector.displacement first last)

/-- The retained signed expression is the original contribution of the same checked manifold. -/
theorem expression_eq (reference : PlanarReference surface positions form) :
    reference.expression = totalContribution (orders := orders) := reference.2.2.2.2.2.property.2.1

/-- The stored scan is the original path construction on the same retained expression and maps. -/
theorem path_eq (reference : PlanarReference surface positions form) :
    reference.path = Expression.path reference.common reference.expression Direction.one :=
  reference.2.2.2.2.2.property.2.2

/-- The exact planar-reference request keeps both bounded dimensions available for retained-count transport.

The original owner, incidence, link orders and manifold are supplied unchanged.
Only true positive metric and actual coordinate-area conditions admit the
construction; no candidate total, count or comparison is supplied.
-/
abbrev Constructor (vertexCount faceCount : Nat) :=
  (owner : Stokes.Triangulation vertexCount faceCount) →
    (gluing : Gluing owner) → (orders : VectorData (LinkOrder owner) vertexCount) →
      (surface : Manifold gluing orders) → (positions : VectorData (Point Rational) vertexCount) →
        (form : Gram Rational) → form.Positive →
          (∀ index, 0 < (FaceData.ofPlanar owner positions index form).area) →
            PlanarReference surface positions form

/-- Construct one genuine planar reference from the same original manifold and positive coordinate data.

Inputs, original face outcomes, common maps, both corner lists, the signed
expression and independent path are materialized once. The exact constructor
type permits a retained dimension cache to be transported before applying
these same original parents, without rebuilding them to recover a count.
-/
def build (vertexCount faceCount : Nat) : Constructor vertexCount faceCount :=
  fun owner _ orders surface positions form positive oriented =>
    let inputs := vectorOfFn fun index => FaceData.ofPlanar owner positions index form
    have inputsEq (index : Fin faceCount) :
        inputs index = FaceData.ofPlanar owner positions index form := vectorOfFn_apply _ index
    have facePositive (index : Fin faceCount) : (inputs index).form.Positive := by
      rewrite [inputsEq]
      exact positive
    have faceOriented (index : Fin faceCount) : 0 < (inputs index).area := by
      rewrite [inputsEq]
      exact oriented index
    have admitted (index : Fin faceCount) : (Face.prepare owner index (inputs index)).Accepted := by
      rewrite [Face.prepare_of_conditions (facePositive index) (faceOriented index)]
      exact True.intro
    let bank := FaceBank.ofConditions owner inputs admitted
    let realization := Realization.ofPlanarBank surface bank positions form inputsEq
    have parameterEq (index : Fin faceCount) : (inputs index).form.determinant = form.determinant := by
      rewrite [inputsEq]
      rfl
    let common : CommonParameter realization.bank form.determinant := CommonParameter.ofConstant positive.2 parameterEq
    let enumeration := CornerEnumeration.ofManifold surface
    let value : Expression realization.bank := totalContribution (orders := orders)
    let actual := Expression.path common value Direction.one
    ⟨inputs, realization, common, enumeration, value, actual, inputsEq, rfl, rfl⟩

/-- The retained reference's actual full turn has the independently derived original Euler coefficient. -/
theorem turn (reference : PlanarReference surface positions form) :
    reference.path.original.turn = Lifted.integerTurns reference.common.positive owner.eulerCharacteristic :=
  (congrArg (fun actual => actual.original.turn) reference.path_eq).trans
    ((congrArg (fun value => (Expression.path reference.common value Direction.one).original.turn)
      reference.expression_eq).trans (total_path_turn reference.common reference.enumeration Direction.one))

/-- The actual retained reference scan reads its genuine link half-units minus its same face-major corner bank.

Both the original contribution expression and independently constructed
path are read from the supplied reference. The common-parameter vertex
normalization uses its actual manifold and corner permutation, retaining
all scanned path and parameter-map caches without constructing them again.
-/
theorem vertex_sum (reference : PlanarReference surface positions form) :
    Lifted.compose
      (Lifted.multiple (Lifted.halfTurn reference.common.positive)
        (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)))
      (Lifted.sum reference.common.positive reference.common.corner reference.enumeration.faces).inverse =
        reference.path.original.turn := by
  have normalized := reference.common.vertex_sum reference.enumeration
  have evaluated := Expression.path_turn reference.common reference.expression Direction.one
  have actual := (congrArg (fun path => path.original.turn) reference.path_eq).trans evaluated
  have contribution := congrArg (fun value => Expression.evaluate reference.common value) reference.expression_eq
  exact normalized.symm.trans (actual.trans contribution).symm

/-- The actual retained planar reference closes at its same original positive real source ray. -/
theorem terminal (reference : PlanarReference surface positions form) : reference.path.terminal = Direction.one :=
  (congrArg (fun actual => actual.terminal) reference.path_eq).trans
    ((congrArg (fun value => (Expression.path reference.common value Direction.one).terminal)
      reference.expression_eq).trans (total_path_terminal reference.common reference.enumeration Direction.one))

/-- The independently retained reference scanner computes the original manifold's Euler crossing coefficient. -/
theorem crossings (reference : PlanarReference surface positions form) :
    reference.path.original.crossings = owner.eulerCharacteristic :=
  (congrArg (fun actual => actual.original.crossings) reference.path_eq).trans
    ((congrArg (fun value => (Expression.path reference.common value Direction.one).original.crossings)
      reference.expression_eq).trans (total_path_crossings reference.common reference.enumeration))

/-- The same retained reference preserves raw factor four and the independently derived original Euler coefficient. -/
theorem raw (reference : PlanarReference surface positions form) :
    Basic.chainRaw coordinatePolynomial (point (Direction.one : Direction form.determinant)) reference.path.points =
      4 * owner.eulerCharacteristic := by
  let reading := Basic.chainRaw coordinatePolynomial (point (Direction.one : Direction form.determinant))
  have actual := congrArg (fun actual => reading actual.points) reference.path_eq
  have value := congrArg (fun value => reading (Expression.path reference.common value Direction.one).points)
    reference.expression_eq
  exact actual.trans (value.trans (total_path_raw reference.common reference.enumeration))

section Segments

open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Exact mapped endpoint, edge and comparison banks at the same original reference face and corner indices.

Each entry retains its original realized face, supplied constant matrix and
target parameter. The dependent vectors reuse the original bounded face
and corner positions; no new face, frame or path owner is introduced.
-/
abbrev MappedSegments (reference : PlanarReference surface positions form)
    (map : Matrix2.Invertible Rational) (parameter : Rational) :=
  DependentVector fun face : Fin faceCount => DependentVector fun position : Fin 3 =>
    Face.MappedSegment (reference.realization.face face) map parameter position

/-- Construct every original mapped face-corner segment and independent scan once in its retained bounded bank.

The original realized face is read once per row. The original mapped-segment
constructor transforms its two actual rays and scans its same edge once
per position; later occurrence readers consume these retained entries.
-/
def mappedSegments (reference : PlanarReference surface positions form)
    (map : Matrix2.Invertible Rational) (parameter : Rational) (positive : 0 < parameter) :
    MappedSegments reference map parameter :=
  DependentVector.ofFn fun face =>
    let original := reference.realization.face face
    DependentVector.ofFn fun position => original.mappedSegment position map parameter positive

/-- Read the same mapped segment at its original retained face and corner occurrence without rebuilding its scan. -/
@[expose] def mappedSegmentAt (reference : PlanarReference surface positions form)
    {map : Matrix2.Invertible Rational} {parameter : Rational}
    (segments : MappedSegments reference map parameter) (occurrence : Corner owner) :
    Face.MappedSegment (reference.realization.face occurrence.face) map parameter occurrence.position :=
  (segments.get occurrence.face).get occurrence.position

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Gaussian

/-- Every retained original planar face map has unit positive factor in its same reference parameter.

The actual face-form readback identifies its source determinant with the
original reference determinant. Positivity and the original parameter-map
identity then determine the SAME cached factor, without rebuilding maps
or unfolding the reference constructor.
-/
theorem factor (reference : PlanarReference surface positions form) (index : Fin faceCount) :
    (reference.common.maps.get index).factor = 1 := by
  let original := reference.common.maps.get index
  have source := congrArg (fun data : FaceData => data.form.determinant) (reference.inputs_eq index)
  let casted := Pair.ParameterMap.castSource source original
  let identity := Pair.ParameterMap.identity form.determinant (by decide : (1 : Rational) ≠ 0)
  have retained := Pair.ParameterMap.castSource_factor source original
  have positive : 0 < casted.factor := (reference.common.factor_positive index).trans_eq retained.symm
  have sumPositive : 0 < casted.factor + identity.factor :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct positive (by decide : (0 : Rational) ≤ 1)
  have same := Pair.ParameterMap.ext_of_sum_ne_zero casted identity reference.common.positive.ne' sumPositive.ne'
  exact retained.symm.trans (congrArg Pair.ParameterMap.factor same)

/-- An actual independently scanned source-ray segment has its same original reference corner's complete lifted turn.

The reference Gram matrix has its genuine canonical diagonal coefficients.
The supplied original frame, actual dissection rays, endpoint caches and
segment provenance determine the normalized direction through the frame's
retained quadrance. The original whole-segment sector law then determines
full winding; no corner-turn, count or reference agreement is assumed.
-/
theorem corner_segment_turn (reference : PlanarReference surface positions form)
    (canonical : form.matrix = ⟨1, 0, 0, form.determinant⟩) (occurrence : Corner owner)
    {axis : Point Rational}
    (frame : Gram.Frame (reference.inputs occurrence.face).form
      (reference.common.maps.get occurrence.face) axis)
    (first last : Canonical)
    (first_eq : first =
      (let face := reference.realization.face occurrence.face
       let vector := face.triangle.edgeVectorAt occurrence.position
       (⟨vector.x, vector.y⟩ : Canonical)))
    (last_eq : last =
      (let face := reference.realization.face occurrence.face
       let vector := face.triangle.rightVectorAt occurrence.position
       (⟨vector.x, vector.y⟩ : Canonical)))
    (edge : PolynomialEdge) (comparison : Comparison edge form.determinant)
    (original : edge = Path.Segment.segment coordinatePolynomial first last) :
    comparison.traversal.turn = reference.common.corner occurrence := by
  let face := reference.realization.face occurrence.face
  let left := face.triangle.edgeVectorAt occurrence.position
  let right := face.triangle.rightVectorAt occurrence.position
  let raw : Pair Rational form.determinant :=
    (⟨first.re, first.im⟩ : Pair Rational form.determinant).conjugate * ⟨last.re, last.im⟩
  have rayOriented : 0 < left.x * right.y - left.y * right.x :=
    (face.triangle.edge_orientation occurrence.position).trans_eq
      (by dsimp only [Point.Determinant.positionDeterminant]; ring1)
  have oriented : 0 < first.re * last.im - first.im * last.re := rayOriented.trans_eq
    (congrArg₂ (fun start finish : Canonical => start.re * finish.im - start.im * finish.re)
      first_eq last_eq).symm
  have rawPositive : 0 < raw.im := oriented.trans_eq (by
    change first.re * last.im - first.im * last.re = first.re * last.im + (-first.im) * last.re
    ring1)
  have nonzero : raw ≠ 0 := by
    intro zero
    exact rawPositive.ne' (congrArg (fun value : Pair Rational form.determinant => value.im) zero)
  have formEq : (reference.inputs occurrence.face).form = form :=
    congrArg FaceData.form (reference.inputs_eq occurrence.face)
  have matrixEq := (congrArg (fun source : Gram Rational => source.matrix) formEq).trans canonical
  have reading : (reference.common.maps.get occurrence.face).apply
      ((reference.inputs occurrence.face).form.turn left right) = raw := by
    have endpoints := congrArg₂ (fun start finish : Canonical =>
      (⟨start.re, start.im⟩ : Pair Rational form.determinant).conjugate * ⟨finish.re, finish.im⟩)
      first_eq last_eq
    apply Pair.ext
    · change (reference.inputs occurrence.face).form.pairing left right = raw.re
      have target := congrArg (fun value : Pair Rational form.determinant => value.re) endpoints
      rewrite [target]
      dsimp only [Gram.pairing]
      rewrite [matrixEq]
      change 1 * left.x * right.x + 0 * left.x * right.y + 0 * left.y * right.x +
        form.determinant * left.y * right.y = left.x * right.x - form.determinant * (-left.y) * right.y
      ring1
    · change (reference.common.maps.get occurrence.face).factor *
        Point.Determinant.positionDeterminant left right = raw.im
      have target := congrArg (fun value : Pair Rational form.determinant => value.im) endpoints
      rewrite [reference.factor occurrence.face, target]
      change 1 * (left.x * right.y - right.x * left.y) = left.x * right.y + (-left.y) * right.x
      ring1
  let frameRaw : Pair Rational form.determinant :=
    (⟨(Point.Vector.transform frame.map.matrix left).x,
      (Point.Vector.transform frame.map.matrix left).y⟩ : Pair Rational form.determinant).conjugate *
        ⟨(Point.Vector.transform frame.map.matrix right).x, (Point.Vector.transform frame.map.matrix right).y⟩
  have frameNonzero : frameRaw ≠ 0 := frame.turn_coordinates_nonzero face.positive left right
    (face.triangle.edgeVectorAt_nonzero occurrence.position)
    (face.triangle.rightVectorAt_nonzero occurrence.position)
  have scaled : frameRaw = Pair.scale frame.quadrance raw :=
    (frame.turn_coordinates left right).trans (congrArg (Pair.scale frame.quadrance) reading)
  have normalized : Direction.ofPair raw nonzero = Direction.ofPair frameRaw frameNonzero :=
    (Direction.ofPair_eq_iff raw frameRaw nonzero frameNonzero).mpr ⟨frame.quadrance, frame.positive, scaled⟩
  have direction : (reference.common.corner occurrence).direction = Direction.ofPair raw nonzero :=
    (reference.common.corner_frame_direction occurrence frame).trans normalized.symm
  let adopted := comparison.cast original
  have relative := Comparison.relative_direction_of_segment first last adopted nonzero
  have sector := Comparison.turn_of_segment first last adopted oriented
  have actual : comparison.traversal.turn = Lifted.positiveTurn reference.common.positive
      (Direction.ofPair raw nonzero) :=
    (Comparison.cast_turn original comparison).symm.trans
      (sector.trans (congrArg (Lifted.positiveTurn reference.common.positive) relative))
  have canonicalTurn : Lifted.positiveTurn reference.common.positive (Direction.ofPair raw nonzero) =
      reference.common.corner occurrence :=
    Lifted.ext direction.symm (reference.common.corner_winding occurrence).symm
  exact actual.trans canonicalTurn

/-- Genuine original segment and frame geometry derives the same finite reference-corner inventory.

Every supplied comparison keeps its independent whole-segment scan and
actual dissection endpoint caches. The original positive Gram/reference
parents derive each complete corner lift before the same ordered word is
folded. The statement assumes no per-entry turn or total agreement.
-/
theorem corner_segments_sum (reference : PlanarReference surface positions form)
    (canonical : form.matrix = ⟨1, 0, 0, form.determinant⟩) {Item : Type u}
    (items : List Item) (occurrence : Item → Corner owner) (axes : Item → Point Rational)
    (frames : ∀ item, Gram.Frame (reference.inputs (occurrence item).face).form
      (reference.common.maps.get (occurrence item).face) (axes item))
    (first last : Item → Canonical)
    (first_eq : ∀ item, first item =
      (let face := reference.realization.face (occurrence item).face
       let vector := face.triangle.edgeVectorAt (occurrence item).position
       (⟨vector.x, vector.y⟩ : Canonical)))
    (last_eq : ∀ item, last item =
      (let face := reference.realization.face (occurrence item).face
       let vector := face.triangle.rightVectorAt (occurrence item).position
       (⟨vector.x, vector.y⟩ : Canonical)))
    (edges : Item → PolynomialEdge) (comparisons : ∀ item, Comparison (edges item) form.determinant)
    (original : ∀ item, edges item = Path.Segment.segment coordinatePolynomial (first item) (last item)) :
    Lifted.sum reference.common.positive (fun item => (comparisons item).traversal.turn) items =
      Lifted.sum reference.common.positive reference.common.corner (items.map occurrence) := by
  have each := Lifted.sum_congr reference.common.positive items
    (fun item => (comparisons item).traversal.turn) (fun item => reference.common.corner (occurrence item))
    (fun item _member => reference.corner_segment_turn canonical (occurrence item) (frames item)
      (first item) (last item) (first_eq item) (last_eq item) (edges item) (comparisons item) (original item))
  exact each.trans (Lifted.sum_map reference.common.positive reference.common.corner occurrence items).symm

/-- An independent signed chart-image corner scan reads the same retained planar-reference occurrence.

The original constant matrix pulls the target metric back to the reference
form. Its actual determinant and the retained positive parameter map fix
orientation. The same face cache and actual transformed endpoint rays then
derive the scan's full signed lift without a corner or winding premise.
-/
theorem mapped_corner_segment_turn (reference : PlanarReference surface positions form)
    (target : Gram Rational) (targetPositive : target.Positive)
    (canonical : target.matrix = ⟨1, 0, 0, target.determinant⟩) (map : Matrix2.Invertible Rational)
    (matrixOriginal : form.matrix = (target.pullback map.matrix).matrix)
    (change : Pair.ParameterMap Rational form.determinant target.determinant) (changePositive : 0 < change.factor)
    (reversed : Bool)
    (factorOriginal : change.factor = if reversed then -map.matrix.determinant else map.matrix.determinant)
    (occurrence : Corner owner) (first last : Canonical)
    (firstOriginal : (⟨first.re, first.im⟩ : Point Rational) = Point.Vector.transform map.matrix
      ((reference.realization.face occurrence.face).triangle.edgeVectorAt occurrence.position))
    (lastOriginal : (⟨last.re, last.im⟩ : Point Rational) = Point.Vector.transform map.matrix
      ((reference.realization.face occurrence.face).triangle.rightVectorAt occurrence.position))
    (edge : PolynomialEdge) (comparison : Comparison edge target.determinant)
    (real : ∀ time, edge.realPart.eval time = first.re + time * (last.re - first.re))
    (imaginary : ∀ time, edge.imagPart.eval time = first.im + time * (last.im - first.im))
    (start : edge.start = 0) (stop : edge.stop = 1) :
    comparison.traversal.turn = if reversed then
      (Lifted.transport change changePositive targetPositive.2 (reference.common.corner occurrence)).inverse
    else Lifted.transport change changePositive targetPositive.2 (reference.common.corner occurrence) := by
  have formOriginal : (reference.inputs occurrence.face).form = form :=
    congrArg FaceData.form (reference.inputs_eq occurrence.face)
  have matrix := (congrArg Gram.matrix formOriginal).trans matrixOriginal
  have factor : change.factor * (reference.common.maps.get occurrence.face).factor =
      if reversed then -map.matrix.determinant else map.matrix.determinant :=
    (congrArg (fun scalar : Rational => change.factor * scalar) (reference.factor occurrence.face)).trans
      ((Purelib.Data.Rat.Fraction.Field.mul_one_direct change.factor).trans factorOriginal)
  exact reference.common.corner_pullback_segment_turn occurrence target targetPositive canonical map matrix
    change changePositive reversed factor first last firstOriginal lastOriginal
    edge comparison real imaginary start stop

/-- The same ordered mapped corner scans transport the retained reference-corner fold with their actual orientation.

Every entry uses its original occurrence and independent affine scan. True
constant-map metric and endpoint readbacks derive each local lift. The
original ordered finite sum and retained positive factor derive the whole
fold; no proposed sum, reference charge or Euler coefficient is supplied.
-/
theorem mapped_corner_segments_sum (reference : PlanarReference surface positions form)
    (target : Gram Rational) (targetPositive : target.Positive)
    (canonical : target.matrix = ⟨1, 0, 0, target.determinant⟩) (map : Matrix2.Invertible Rational)
    (matrixOriginal : form.matrix = (target.pullback map.matrix).matrix)
    (change : Pair.ParameterMap Rational form.determinant target.determinant) (changePositive : 0 < change.factor)
    (reversed : Bool)
    (factorOriginal : change.factor = if reversed then -map.matrix.determinant else map.matrix.determinant)
    {Item : Type u} (items : List Item) (occurrence : Item → Corner owner) (first last : Item → Canonical)
    (firstOriginal : ∀ item, (⟨(first item).re, (first item).im⟩ : Point Rational) = Point.Vector.transform map.matrix
      ((reference.realization.face (occurrence item).face).triangle.edgeVectorAt (occurrence item).position))
    (lastOriginal : ∀ item, (⟨(last item).re, (last item).im⟩ : Point Rational) = Point.Vector.transform map.matrix
      ((reference.realization.face (occurrence item).face).triangle.rightVectorAt (occurrence item).position))
    (edges : Item → PolynomialEdge) (comparisons : ∀ item, Comparison (edges item) target.determinant)
    (real : ∀ item time, (edges item).realPart.eval time = (first item).re + time * ((last item).re - (first item).re))
    (imaginary : ∀ item time, (edges item).imagPart.eval time =
      (first item).im + time * ((last item).im - (first item).im))
    (start : ∀ item, (edges item).start = 0) (stop : ∀ item, (edges item).stop = 1) :
    Lifted.sum targetPositive.2 (fun item => (comparisons item).traversal.turn) items = if reversed then
      (Lifted.transport change changePositive targetPositive.2
        (Lifted.sum reference.common.positive (fun item => reference.common.corner (occurrence item)) items)).inverse
    else Lifted.transport change changePositive targetPositive.2
      (Lifted.sum reference.common.positive (fun item => reference.common.corner (occurrence item)) items) := by
  have transported := (Lifted.transport_sum change changePositive reference.common.positive targetPositive.2
    (fun item => reference.common.corner (occurrence item)) items).symm
  cases reversed with
  | false =>
      have each (item : Item) (_member : item ∈ items) := reference.mapped_corner_segment_turn target
        targetPositive canonical map matrixOriginal change changePositive false factorOriginal (occurrence item)
        (first item) (last item) (firstOriginal item) (lastOriginal item)
        (edges item) (comparisons item) (real item) (imaginary item) (start item) (stop item)
      exact (Lifted.sum_congr targetPositive.2 items (fun item => (comparisons item).traversal.turn)
        (fun item => Lifted.transport change changePositive targetPositive.2
          (reference.common.corner (occurrence item))) each).trans transported
  | true =>
      have each (item : Item) (_member : item ∈ items) := reference.mapped_corner_segment_turn target
        targetPositive canonical map matrixOriginal change changePositive true factorOriginal (occurrence item)
        (first item) (last item) (firstOriginal item) (lastOriginal item)
        (edges item) (comparisons item) (real item) (imaginary item) (start item) (stop item)
      exact (Lifted.sum_congr targetPositive.2 items (fun item => (comparisons item).traversal.turn)
        (fun item => (Lifted.transport change changePositive targetPositive.2
          (reference.common.corner (occurrence item))).inverse) each).trans
        ((Lifted.inverse_sum targetPositive.2 (fun item => Lifted.transport change changePositive targetPositive.2
          (reference.common.corner (occurrence item))) items).symm.trans (congrArg Lifted.inverse transported))

/-- Transport a signed corner sum through the same oriented vertex composition. -/
private theorem oriented_vertex_compose {parameter : Rational} (reversed : Bool)
    (unit corners actual total : Lifted parameter)
    (corner_eq : actual = if reversed then corners.inverse else corners)
    (whole_eq : Lifted.compose unit corners.inverse = total) :
    Lifted.compose (if reversed then unit.inverse else unit) actual.inverse =
      if reversed then total.inverse else total := by
  cases reversed with
  | false =>
      exact (congrArg (fun value : Lifted parameter => Lifted.compose unit value.inverse) corner_eq).trans whole_eq
  | true =>
      exact (congrArg (fun value : Lifted parameter => Lifted.compose unit.inverse value.inverse) corner_eq).trans
        ((Lifted.inverse_compose_eq unit corners.inverse).symm.trans (congrArg Lifted.inverse whole_eq))

/-- Actual mapped face-corner scans and original link half-units recover the same independent reference's signed turn.

The original manifold's retained vertex lists and corner enumeration fix
the ordered occurrences and half-unit weights. Genuine affine chart-image
geometry derives their signed corner fold. Transport of the original
reference's proved vertex normalization then supplies its complete turn;
its independent Euler theorem remains a separate subsequent readback.
-/
theorem mapped_vertex_sum (reference : PlanarReference surface positions form)
    (target : Gram Rational) (targetPositive : target.Positive)
    (canonical : target.matrix = ⟨1, 0, 0, target.determinant⟩) (map : Matrix2.Invertible Rational)
    (matrixOriginal : form.matrix = (target.pullback map.matrix).matrix)
    (change : Pair.ParameterMap Rational form.determinant target.determinant) (changePositive : 0 < change.factor)
    (reversed : Bool)
    (factorOriginal : change.factor = if reversed then -map.matrix.determinant else map.matrix.determinant)
    (first last : Corner owner → Canonical)
    (firstOriginal : ∀ occurrence, (⟨(first occurrence).re, (first occurrence).im⟩ : Point Rational) =
      Point.Vector.transform map.matrix
        ((reference.realization.face occurrence.face).triangle.edgeVectorAt occurrence.position))
    (lastOriginal : ∀ occurrence, (⟨(last occurrence).re, (last occurrence).im⟩ : Point Rational) =
      Point.Vector.transform map.matrix
        ((reference.realization.face occurrence.face).triangle.rightVectorAt occurrence.position))
    (edges : Corner owner → PolynomialEdge)
    (comparisons : ∀ occurrence, Comparison (edges occurrence) target.determinant)
    (real : ∀ occurrence time, (edges occurrence).realPart.eval time =
      (first occurrence).re + time * ((last occurrence).re - (first occurrence).re))
    (imaginary : ∀ occurrence time, (edges occurrence).imagPart.eval time =
      (first occurrence).im + time * ((last occurrence).im - (first occurrence).im))
    (start : ∀ occurrence, (edges occurrence).start = 0) (stop : ∀ occurrence, (edges occurrence).stop = 1) :
    Lifted.compose
      (if reversed then (Lifted.multiple (Lifted.halfTurn targetPositive.2)
          (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int))).inverse
       else Lifted.multiple (Lifted.halfTurn targetPositive.2)
          (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)))
      (Lifted.sum targetPositive.2 (fun occurrence => (comparisons occurrence).traversal.turn)
        reference.enumeration.faces).inverse =
      if reversed then (Lifted.transport change changePositive targetPositive.2 reference.path.original.turn).inverse
      else Lifted.transport change changePositive targetPositive.2 reference.path.original.turn := by
  have original := congrArg (Lifted.transport change changePositive targetPositive.2) reference.vertex_sum
  rewrite [Lifted.transport_compose, Lifted.transport_inverse_eq, Lifted.transport_multiple,
    Lifted.transport_halfTurn] at original
  have corners := reference.mapped_corner_segments_sum target targetPositive canonical map matrixOriginal
    change changePositive reversed factorOriginal reference.enumeration.faces (fun occurrence => occurrence)
    first last firstOriginal lastOriginal edges comparisons real imaginary start stop
  exact oriented_vertex_compose reversed _ _ _ _ corners original

/-- The actual retained mapped-segment bank derives its complete signed vertex/reference reading from its own geometry.

Every endpoint and affine-edge law is read from the same original face-corner
entry. The genuine metric pullback, signed determinant and positive parameter
map derive the whole ordered normalization with the original link half-units.
The independently scanned reference turn is retained before Euler readback.
-/
theorem mapped_segments_vertex_sum (reference : PlanarReference surface positions form)
    (target : Gram Rational) (targetPositive : target.Positive)
    (canonical : target.matrix = ⟨1, 0, 0, target.determinant⟩) (map : Matrix2.Invertible Rational)
    (matrixOriginal : form.matrix = (target.pullback map.matrix).matrix)
    (change : Pair.ParameterMap Rational form.determinant target.determinant) (changePositive : 0 < change.factor)
    (reversed : Bool)
    (factorOriginal : change.factor = if reversed then -map.matrix.determinant else map.matrix.determinant)
    (segments : MappedSegments reference map target.determinant) :
    Lifted.compose
      (if reversed then (Lifted.multiple (Lifted.halfTurn targetPositive.2)
          (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int))).inverse
       else Lifted.multiple (Lifted.halfTurn targetPositive.2)
          (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)))
      (Lifted.sum targetPositive.2
      (fun occurrence => (reference.mappedSegmentAt segments occurrence).comparison.traversal.turn)
        reference.enumeration.faces).inverse =
      if reversed then (Lifted.transport change changePositive targetPositive.2 reference.path.original.turn).inverse
      else Lifted.transport change changePositive targetPositive.2 reference.path.original.turn := by
  let actual (occurrence : Corner owner) := reference.mappedSegmentAt segments occurrence
  have real (occurrence : Corner owner) (time : Rational) : (actual occurrence).edge.realPart.eval time =
      (actual occurrence).first.re + time * ((actual occurrence).last.re - (actual occurrence).first.re) :=
    (congrArg (fun edge : PolynomialEdge => edge.realPart.eval time) (actual occurrence).edge_original).trans
      (Path.Segment.coordinate_real (actual occurrence).first (actual occurrence).last time)
  have imaginary (occurrence : Corner owner) (time : Rational) : (actual occurrence).edge.imagPart.eval time =
      (actual occurrence).first.im + time * ((actual occurrence).last.im - (actual occurrence).first.im) :=
    (congrArg (fun edge : PolynomialEdge => edge.imagPart.eval time) (actual occurrence).edge_original).trans
      (Path.Segment.coordinate_imaginary (actual occurrence).first (actual occurrence).last time)
  have start (occurrence : Corner owner) : (actual occurrence).edge.start = 0 :=
    (congrArg PolynomialEdge.start (actual occurrence).edge_original).trans
      (Path.Segment.coordinate_parameters (actual occurrence).first (actual occurrence).last).1
  have stop (occurrence : Corner owner) : (actual occurrence).edge.stop = 1 :=
    (congrArg PolynomialEdge.stop (actual occurrence).edge_original).trans
      (Path.Segment.coordinate_parameters (actual occurrence).first (actual occurrence).last).2
  exact reference.mapped_vertex_sum target targetPositive canonical map matrixOriginal change changePositive
    reversed factorOriginal (fun occurrence => (actual occurrence).first) (fun occurrence => (actual occurrence).last)
    (fun occurrence => (actual occurrence).first_original) (fun occurrence => (actual occurrence).last_original)
    (fun occurrence => (actual occurrence).edge) (fun occurrence => (actual occurrence).comparison)
    real imaginary start stop

open Purelib.Topology.Surface.Triangulation (Slot Incidence)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Reversal)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)

/-- Actual filled physical corners and paired matrix strips derive their complete reference balance.

The original occurrence list, independent scans, whole-image readbacks and
retained endpoint connector identities determine both inventories. The
supplied reference lift is arbitrary data; no balance or Euler reading is
assumed. Only genuine paired physical geometry removes internal terms.
-/
private theorem physical_reference_balance (reference : PlanarReference surface positions form)
    (checked : Incidence gluing)
    (stripBoxes : Slot owner → Box)
    (stripCoordinates : Slot owner → VectorData (Sparse Rational 2) 2)
    (stripFloors : Slot owner → Rational) (matrices : Slot owner → Rational → Matrix2 Rational)
    (vectors : Slot owner → Point Rational)
    (strips : ∀ slot, Grid.LeafData (stripCoordinates slot 0) (stripCoordinates slot 1)
      (stripBoxes slot) (stripFloors slot))
    (stripRealized : ∀ slot, Grid.Matrix.Strip.Realization (matrices slot) (vectors slot) (stripCoordinates slot))
    (stripCanonical : ∀ slot, (strips slot).vertices = Grid.vertices (stripBoxes slot))
    (stripInitial : ∀ slot, (stripBoxes slot).xLower = 0)
    (stripTerminal : ∀ slot, (stripBoxes slot).xUpper = 1)
    (initialMeeting : ∀ index : Fin owner.internalEdges.length,
      matrices (.interior index true) (stripBoxes (.interior index true)).yLower =
        matrices (.interior index false) (stripBoxes (.interior index false)).yUpper)
    (terminalMeeting : ∀ index : Fin owner.internalEdges.length,
      matrices (.interior index true) (stripBoxes (.interior index true)).yUpper =
        matrices (.interior index false) (stripBoxes (.interior index false)).yLower)
    (oppositeVectors : ∀ index : Fin owner.internalEdges.length,
      vectors (.interior index true) = Point.Vector.opposite (vectors (.interior index false)))
    {Item : Type u} (items : List Item) (occurrence : Item → Corner owner)
    (occurrencesOriginal : items.map occurrence = reference.enumeration.faces)
    (boxes : Item → Box) (horizontal vertical : Item → Sparse Rational 2)
    (horizontalBounds verticalBounds : Item → Horner) (floors : Item → Rational)
    (prepared : ∀ item, Grid.Prepared (boxes item) (horizontal item) (vertical item)
      (horizontalBounds item) (verticalBounds item) (floors item))
    (fillings : ∀ item, Grid.Filled (prepared item))
    (proper : ∀ item, (boxes item).Proper) (canonical : ∀ item, Grid.CanonicalVertices (prepared item))
    (decompositions : ∀ item, PreparedBoxPartitions.SideDecomposition (prepared item).actualDepth)
    (decomposed : ∀ item, decompositions item = PreparedBoxPartitions.decomposeSides (prepared item).actualDepth)
    (codes : ∀ item, VectorData (List (Fin (prepared item).leaves.length)) 4)
    (codesOriginal : ∀ item, codes item = Grid.sideIndices (prepared item) (decompositions item))
    (slots : ∀ item, VectorData (List (Fin (fillings item).realization.mesh.triangulation.boundary.length)) 4)
    (selected : ∀ item side, List.Forall₂ (fun code boundary =>
      (fillings item).realization.incidence.slot
        (Grid.boundaryCorner (prepared item) (fillings item).realization.mesh code side) = .boundary boundary)
      (codes item side) (slots item side))
    (firstEdges physicalEdges topEdges rawEdges previousEdges : Item → PolynomialEdge)
    (first : ∀ item, Comparison (firstEdges item) (1 : Rational))
    (physical : ∀ item, Comparison (physicalEdges item) (1 : Rational))
    (top : ∀ item, Comparison (topEdges item) (1 : Rational))
    (raw : ∀ item, Comparison (rawEdges item) (1 : Rational))
    (previous : ∀ item, Comparison (previousEdges item) (1 : Rational))
    (backward : ∀ item, Reversal (rawEdges item).reverse (1 : Rational))
    (firstUnit : ∀ item, (firstEdges item).start = 0 ∧ (firstEdges item).stop = 1)
    (physicalUnit : ∀ item, (physicalEdges item).start = 0 ∧ (physicalEdges item).stop = 1)
    (topUnit : ∀ item, (topEdges item).start = 0 ∧ (topEdges item).stop = 1)
    (rawUnit : ∀ item, (rawEdges item).start = 0 ∧ (rawEdges item).stop = 1)
    (previousUnit : ∀ item, (previousEdges item).start = 0 ∧ (previousEdges item).stop = 1)
    (bottomValue : ∀ item time, Path.value (firstEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 0)
        (Corners.sideFinish (boxes item) 0 - Corners.sideStart (boxes item) 0) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (rightValue : ∀ item time, Path.value (physicalEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 1)
        (Corners.sideFinish (boxes item) 1 - Corners.sideStart (boxes item) 1) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (topValue : ∀ item time, Path.value (topEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 2)
        (Corners.sideFinish (boxes item) 2 - Corners.sideStart (boxes item) 2) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (leftValue : ∀ item time, Path.value (rawEdges item).reverse (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 3)
        (Corners.sideFinish (boxes item) 3 - Corners.sideStart (boxes item) 3) (1 - time)
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (firstPoints lastPoints : Item → Canonical)
    (real : ∀ item time, (topEdges item).realPart.eval time =
      (firstPoints item).re + time * ((lastPoints item).re - (firstPoints item).re))
    (imaginary : ∀ item time, (topEdges item).imagPart.eval time =
      (firstPoints item).im + time * ((lastPoints item).im - (firstPoints item).im))
    (opposite : ∀ item time,
      Path.value (previousEdges item) (1 : Rational) time = -Path.value (topEdges item) (1 : Rational) time)
    (topAxes previousAxes : Item → Bool)
    (topProducts : ∀ item, Comparison.CoordinateProducts (top item) (topAxes item))
    (previousProducts : ∀ item, Comparison.CoordinateProducts (previous item) (previousAxes item))
    (backwardOriginal : ∀ item, backward item = Reversal.ofComparison (raw item))
    (firstOriginal : ∀ item ∈ items, firstEdges item =
      Path.Filling.path (strips (checked.slot (occurrence item))).originalPaths (.boundary ⟨2, by decide⟩))
    (firstRetained : ∀ item ∈ items, HEq (first item)
      (Path.Filling.comparison (strips (checked.slot (occurrence item))).originalComparisons
        (.boundary ⟨2, by decide⟩)))
    (previousOriginal : ∀ item ∈ items, previousEdges item =
      Path.Filling.path (strips (checked.slot (occurrence item).previous)).originalPaths (.boundary ⟨0, by decide⟩))
    (previousRetained : ∀ item ∈ items, HEq (previous item)
      (Path.Filling.comparison (strips (checked.slot (occurrence item).previous)).originalComparisons
        (.boundary ⟨0, by decide⟩)))
    (referenceUnits : Lifted (1 : Rational)) :
    let outer := Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot =>
        (Path.Filling.comparison (strips slot).originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn)
      (Slot.boundaryOccurrences owner)
    let corners := Lifted.sum (by decide : (0 : Rational) < 1) (fun item => (physical item).traversal.turn) items
    Lifted.compose outer (Lifted.compose referenceUnits corners.inverse) =
      Lifted.compose referenceUnits
        (Lifted.sum (by decide : (0 : Rational) < 1) (fun item => (raw item).traversal.turn) items).inverse := by
  dsimp only
  let positive : (0 : Rational) < 1 := by decide
  let start := fun slot : Slot owner =>
    (Path.Filling.comparison (strips slot).originalComparisons (.boundary ⟨2, by decide⟩)).traversal.turn
  let finish := fun slot : Slot owner =>
    (Path.Filling.comparison (strips slot).originalComparisons (.boundary ⟨0, by decide⟩)).traversal.turn
  let physicalSide := fun slot : Slot owner =>
    (Path.Filling.comparison (strips slot).originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn
  let outer := Lifted.sum positive physicalSide (Slot.boundaryOccurrences owner)
  let actualCorners := Lifted.sum positive (fun item => (physical item).traversal.turn) items
  let rawCorners := Lifted.sum positive (fun item => (raw item).traversal.turn) items
  let units := referenceUnits
  have original : checked.faceOccurrences.map checked.corner = reference.enumeration.faces :=
    checked.faceOccurrences_corners.trans reference.enumeration.faces_eq.symm
  have occurrenceSum (reading : Slot owner → Lifted (1 : Rational)) :
      Lifted.sum positive (fun corner => reading (checked.slot corner)) reference.enumeration.faces =
        Lifted.sum positive reading checked.faceOccurrences := by
    have mapped := Lifted.sum_map positive (fun corner => reading (checked.slot corner))
      checked.corner checked.faceOccurrences
    have each := Lifted.sum_congr positive checked.faceOccurrences
      (fun slot => reading (checked.slot (checked.corner slot))) reading
      (fun slot _member => congrArg reading (checked.slot_corner slot))
    exact (congrArg (Lifted.sum positive (fun corner => reading (checked.slot corner))) original).symm.trans
      (mapped.trans each)
  have firstSum : Lifted.sum positive (fun item => (first item).traversal.turn) items =
      Lifted.sum positive start checked.faceOccurrences := by
    have each := Lifted.sum_congr positive items (fun item => (first item).traversal.turn)
      (fun item => start (checked.slot (occurrence item)))
      (fun item member => Comparison.turn_eq_of_heq (firstOriginal item member) _ _ (firstRetained item member))
    exact each.trans ((Lifted.sum_map positive (fun corner => start (checked.slot corner)) occurrence items).symm.trans
      ((congrArg (Lifted.sum positive (fun corner => start (checked.slot corner))) occurrencesOriginal).trans
        (occurrenceSum start)))
  have lastSum : Lifted.sum positive (fun item => (previous item).traversal.turn) items =
      Lifted.sum positive finish checked.faceOccurrences := by
    let reading : Corner owner → Lifted (1 : Rational) := fun corner => finish (checked.slot corner)
    let preceding : Corner owner → Lifted (1 : Rational) := fun corner => reading corner.previous
    have each := Lifted.sum_congr positive items (fun item => (previous item).traversal.turn)
      (fun item => preceding (occurrence item))
      (fun item member => Comparison.turn_eq_of_heq (previousOriginal item member) _ _
        (previousRetained item member))
    have previousSum : Lifted.sum positive preceding reference.enumeration.faces =
        Lifted.sum positive reading reference.enumeration.faces :=
      (Lifted.sum_map (parameter := (1 : Rational)) (Item := Corner owner) (Source := Corner owner)
        positive reading Corner.previous reference.enumeration.faces).symm.trans
          (Lifted.sum_permutation positive reading reference.enumeration.previous_permutation)
    have mapped := Lifted.sum_map (parameter := (1 : Rational)) (Item := Corner owner) (Source := Item)
      positive preceding occurrence items
    have inventory := congrArg (Lifted.sum positive preceding) occurrencesOriginal
    have reordered := previousSum.trans (occurrenceSum finish)
    exact each.trans (mapped.symm.trans (inventory.trans reordered))
  have localInventory := Grid.Filled.corner_sum items boxes horizontal vertical horizontalBounds verticalBounds
    floors prepared fillings proper canonical decompositions decomposed codes codesOriginal slots selected
    firstEdges physicalEdges topEdges rawEdges previousEdges first physical top raw previous backward
    firstUnit physicalUnit topUnit rawUnit previousUnit bottomValue rightValue topValue leftValue firstPoints
    lastPoints real imaginary opposite topAxes previousAxes topProducts previousProducts backwardOriginal
  have transported := congrArg₂ (Lifted.compose (parameter := (1 : Rational))) firstSum
    (congrArg (Lifted.compose actualCorners) lastSum)
  have localBalance : Lifted.compose (Lifted.sum positive start checked.faceOccurrences)
      (Lifted.compose actualCorners (Lifted.sum positive finish checked.faceOccurrences)) = rawCorners :=
    transported.symm.trans localInventory
  have outerBalance := Grid.Matrix.Strip.connector_inventory checked stripBoxes stripCoordinates stripFloors
    matrices vectors strips stripRealized stripCanonical stripInitial stripTerminal
    initialMeeting terminalMeeting oppositeVectors
  have corrected : actualCorners = Lifted.compose rawCorners outer :=
    Lifted.connector_balance _ _ _ _ _ localBalance outerBalance
  have eliminated : Lifted.compose outer (Lifted.compose units actualCorners.inverse) =
      Lifted.compose units rawCorners.inverse := by
    rewrite [corrected, Lifted.inverse_compose_eq]
    exact (Lifted.compose_assoc outer units (Lifted.compose rawCorners.inverse outer.inverse)).symm.trans
      ((congrArg (fun turn => Lifted.compose turn (Lifted.compose rawCorners.inverse outer.inverse))
        (Lifted.compose_comm outer units)).trans
          ((Lifted.compose_interchange units outer rawCorners.inverse outer.inverse).trans
            ((congrArg (Lifted.compose (Lifted.compose units rawCorners.inverse))
              (Lifted.compose_inverse outer)).trans
                (Lifted.compose_zero positive (Lifted.compose units rawCorners.inverse)))))
  exact eliminated

/-- Genuine mapped reference geometry determines the physical Euler turn in the supplied common unit.

The source Gram form, physical scan parameter and positive parameter map
remain distinct. Actual pullback and mapped endpoint equations identify
the same independent raw corner scans with the original reference units.
Retained physical fillings and paired strips derive their cancellation,
then the independently constructed reference supplies Euler. The physical
scans use the explicitly witnessed target unit; the source determinant is
arbitrary. The map has the stated positive orientation, with no assumed
corner, winding, source or Euler balance and no replacement scan bank.
-/
private theorem physical_euler_turn_of_map_proof (reference : PlanarReference surface positions form)
    (target : Gram Rational) (targetPositive : target.Positive)
    (targetCanonical : target.matrix = ⟨1, 0, 0, target.determinant⟩)
    (targetUnit : target.determinant = (1 : Rational)) (map : Matrix2.Invertible Rational)
    (matrixOriginal : form.matrix = (target.pullback map.matrix).matrix)
    (change : Pair.ParameterMap Rational form.determinant target.determinant)
    (changePositive : 0 < change.factor) (factorOriginal : change.factor = map.matrix.determinant)
    (checked : Incidence gluing)
    (stripBoxes : Slot owner → Box)
    (stripCoordinates : Slot owner → VectorData (Sparse Rational 2) 2)
    (stripFloors : Slot owner → Rational) (matrices : Slot owner → Rational → Matrix2 Rational)
    (vectors : Slot owner → Point Rational)
    (strips : ∀ slot, Grid.LeafData (stripCoordinates slot 0) (stripCoordinates slot 1)
      (stripBoxes slot) (stripFloors slot))
    (stripRealized : ∀ slot, Grid.Matrix.Strip.Realization (matrices slot) (vectors slot) (stripCoordinates slot))
    (stripCanonical : ∀ slot, (strips slot).vertices = Grid.vertices (stripBoxes slot))
    (stripInitial : ∀ slot, (stripBoxes slot).xLower = 0)
    (stripTerminal : ∀ slot, (stripBoxes slot).xUpper = 1)
    (initialMeeting : ∀ index : Fin owner.internalEdges.length,
      matrices (.interior index true) (stripBoxes (.interior index true)).yLower =
        matrices (.interior index false) (stripBoxes (.interior index false)).yUpper)
    (terminalMeeting : ∀ index : Fin owner.internalEdges.length,
      matrices (.interior index true) (stripBoxes (.interior index true)).yUpper =
        matrices (.interior index false) (stripBoxes (.interior index false)).yLower)
    (oppositeVectors : ∀ index : Fin owner.internalEdges.length,
      vectors (.interior index true) = Point.Vector.opposite (vectors (.interior index false)))
    {Item : Type u} (items : List Item) (occurrence : Item → Corner owner)
    (occurrencesOriginal : items.map occurrence = reference.enumeration.faces)
    (boxes : Item → Box) (horizontal vertical : Item → Sparse Rational 2)
    (horizontalBounds verticalBounds : Item → Horner) (floors : Item → Rational)
    (prepared : ∀ item, Grid.Prepared (boxes item) (horizontal item) (vertical item)
      (horizontalBounds item) (verticalBounds item) (floors item))
    (fillings : ∀ item, Grid.Filled (prepared item))
    (proper : ∀ item, (boxes item).Proper) (canonical : ∀ item, Grid.CanonicalVertices (prepared item))
    (decompositions : ∀ item, PreparedBoxPartitions.SideDecomposition (prepared item).actualDepth)
    (decomposed : ∀ item, decompositions item = PreparedBoxPartitions.decomposeSides (prepared item).actualDepth)
    (codes : ∀ item, VectorData (List (Fin (prepared item).leaves.length)) 4)
    (codesOriginal : ∀ item, codes item = Grid.sideIndices (prepared item) (decompositions item))
    (slots : ∀ item, VectorData (List (Fin (fillings item).realization.mesh.triangulation.boundary.length)) 4)
    (selected : ∀ item side, List.Forall₂ (fun code boundary =>
      (fillings item).realization.incidence.slot
        (Grid.boundaryCorner (prepared item) (fillings item).realization.mesh code side) = .boundary boundary)
      (codes item side) (slots item side))
    (firstEdges physicalEdges topEdges rawEdges previousEdges : Item → PolynomialEdge)
    (first : ∀ item, Comparison (firstEdges item) (1 : Rational))
    (physical : ∀ item, Comparison (physicalEdges item) (1 : Rational))
    (top : ∀ item, Comparison (topEdges item) (1 : Rational))
    (raw : ∀ item, Comparison (rawEdges item) (1 : Rational))
    (previous : ∀ item, Comparison (previousEdges item) (1 : Rational))
    (backward : ∀ item, Reversal (rawEdges item).reverse (1 : Rational))
    (firstUnit : ∀ item, (firstEdges item).start = 0 ∧ (firstEdges item).stop = 1)
    (physicalUnit : ∀ item, (physicalEdges item).start = 0 ∧ (physicalEdges item).stop = 1)
    (topUnit : ∀ item, (topEdges item).start = 0 ∧ (topEdges item).stop = 1)
    (rawUnit : ∀ item, (rawEdges item).start = 0 ∧ (rawEdges item).stop = 1)
    (previousUnit : ∀ item, (previousEdges item).start = 0 ∧ (previousEdges item).stop = 1)
    (bottomValue : ∀ item time, Path.value (firstEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 0)
        (Corners.sideFinish (boxes item) 0 - Corners.sideStart (boxes item) 0) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (rightValue : ∀ item time, Path.value (physicalEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 1)
        (Corners.sideFinish (boxes item) 1 - Corners.sideStart (boxes item) 1) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (topValue : ∀ item time, Path.value (topEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 2)
        (Corners.sideFinish (boxes item) 2 - Corners.sideStart (boxes item) 2) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (leftValue : ∀ item time, Path.value (rawEdges item).reverse (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 3)
        (Corners.sideFinish (boxes item) 3 - Corners.sideStart (boxes item) 3) (1 - time)
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (firstPoints lastPoints : Item → Canonical)
    (real : ∀ item time, (topEdges item).realPart.eval time =
      (firstPoints item).re + time * ((lastPoints item).re - (firstPoints item).re))
    (imaginary : ∀ item time, (topEdges item).imagPart.eval time =
      (firstPoints item).im + time * ((lastPoints item).im - (firstPoints item).im))
    (opposite : ∀ item time,
      Path.value (previousEdges item) (1 : Rational) time = -Path.value (topEdges item) (1 : Rational) time)
    (topAxes previousAxes : Item → Bool)
    (topProducts : ∀ item, Comparison.CoordinateProducts (top item) (topAxes item))
    (previousProducts : ∀ item, Comparison.CoordinateProducts (previous item) (previousAxes item))
    (backwardOriginal : ∀ item, backward item = Reversal.ofComparison (raw item))
    (firstOriginal : ∀ item ∈ items, firstEdges item =
      Path.Filling.path (strips (checked.slot (occurrence item))).originalPaths (.boundary ⟨2, by decide⟩))
    (firstRetained : ∀ item ∈ items, HEq (first item)
      (Path.Filling.comparison (strips (checked.slot (occurrence item))).originalComparisons
        (.boundary ⟨2, by decide⟩)))
    (previousOriginal : ∀ item ∈ items, previousEdges item =
      Path.Filling.path (strips (checked.slot (occurrence item).previous)).originalPaths (.boundary ⟨0, by decide⟩))
    (previousRetained : ∀ item ∈ items, HEq (previous item)
      (Path.Filling.comparison (strips (checked.slot (occurrence item).previous)).originalComparisons
        (.boundary ⟨0, by decide⟩)))
    (rawFirst rawLast : Item → Canonical)
    (rawFirstOriginal : ∀ item, (⟨(rawFirst item).re, (rawFirst item).im⟩ : Point Rational) =
      Point.Vector.transform map.matrix
        ((reference.realization.face (occurrence item).face).triangle.edgeVectorAt (occurrence item).position))
    (rawLastOriginal : ∀ item, (⟨(rawLast item).re, (rawLast item).im⟩ : Point Rational) =
      Point.Vector.transform map.matrix
        ((reference.realization.face (occurrence item).face).triangle.rightVectorAt (occurrence item).position))
    (rawOriginal : ∀ item,
      rawEdges item = Path.Segment.segment coordinatePolynomial (rawFirst item) (rawLast item)) :
    let outer := Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot =>
        (Path.Filling.comparison (strips slot).originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn)
      (Slot.boundaryOccurrences owner)
    let corners := Lifted.sum (by decide : (0 : Rational) < 1) (fun item => (physical item).traversal.turn) items
    let units := Lifted.multiple (Lifted.halfTurn (by decide : (0 : Rational) < 1))
      (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int))
    Lifted.compose outer (Lifted.compose units corners.inverse) =
      Lifted.integerTurns (by decide) owner.eulerCharacteristic := by
  dsimp only
  let positive : (0 : Rational) < 1 := by decide
  let rawCorners := Lifted.sum positive (fun item => (raw item).traversal.turn) items
  let count := 2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)
  let units := Lifted.multiple (Lifted.halfTurn positive) count
  have eliminated := physical_reference_balance
    reference checked stripBoxes stripCoordinates stripFloors matrices vectors strips stripRealized
    stripCanonical stripInitial stripTerminal initialMeeting terminalMeeting oppositeVectors
    items occurrence occurrencesOriginal boxes horizontal vertical horizontalBounds verticalBounds floors
    prepared fillings proper canonical decompositions decomposed codes codesOriginal slots selected
    firstEdges physicalEdges topEdges rawEdges previousEdges first physical top raw previous backward
    firstUnit physicalUnit topUnit rawUnit previousUnit bottomValue rightValue topValue leftValue
    firstPoints lastPoints real imaginary opposite topAxes previousAxes topProducts previousProducts
    backwardOriginal firstOriginal firstRetained previousOriginal previousRetained units
  let adopted := fun item => (raw item).castParameter targetUnit.symm
  have rawReal (item : Item) (time : Rational) : (rawEdges item).realPart.eval time =
      (rawFirst item).re + time * ((rawLast item).re - (rawFirst item).re) :=
    (congrArg (fun edge : PolynomialEdge => edge.realPart.eval time) (rawOriginal item)).trans
      (Path.Segment.coordinate_real (rawFirst item) (rawLast item) time)
  have rawImaginary (item : Item) (time : Rational) : (rawEdges item).imagPart.eval time =
      (rawFirst item).im + time * ((rawLast item).im - (rawFirst item).im) :=
    (congrArg (fun edge : PolynomialEdge => edge.imagPart.eval time) (rawOriginal item)).trans
      (Path.Segment.coordinate_imaginary (rawFirst item) (rawLast item) time)
  have referenceCorners := reference.mapped_corner_segments_sum target targetPositive targetCanonical map
    matrixOriginal change changePositive false factorOriginal items occurrence rawFirst rawLast
    rawFirstOriginal rawLastOriginal rawEdges adopted rawReal rawImaginary
    (fun item => (rawUnit item).1) (fun item => (rawUnit item).2)
  have occurrenceSum : Lifted.sum reference.common.positive
      (fun item => reference.common.corner (occurrence item)) items =
        Lifted.sum reference.common.positive reference.common.corner reference.enumeration.faces :=
    (Lifted.sum_map reference.common.positive reference.common.corner occurrence items).symm.trans
      (congrArg (Lifted.sum reference.common.positive reference.common.corner) occurrencesOriginal)
  change Lifted.sum targetPositive.2 (fun item => (adopted item).traversal.turn) items =
    Lifted.transport change changePositive targetPositive.2
      (Lifted.sum reference.common.positive (fun item => reference.common.corner (occurrence item)) items)
    at referenceCorners
  rewrite [occurrenceSum] at referenceCorners
  have independent := congrArg (Lifted.transport change changePositive targetPositive.2)
    (reference.vertex_sum.trans reference.turn)
  rewrite [Lifted.transport_compose, Lifted.transport_inverse_eq, Lifted.transport_multiple,
    Lifted.transport_halfTurn, Lifted.transport_integerTurns] at independent
  have targetReading : Lifted.compose (Lifted.multiple (Lifted.halfTurn targetPositive.2) count)
      (Lifted.sum targetPositive.2 (fun item => (adopted item).traversal.turn) items).inverse =
        Lifted.integerTurns targetPositive.2 owner.eulerCharacteristic := by
    rewrite [referenceCorners]
    exact independent
  have same := Lifted.sum_heq targetUnit targetPositive.2 positive items
    (fun item => (raw item).traversal.turn) (fun item => (adopted item).traversal.turn)
    (fun item _member => (Comparison.castParameter_turn targetUnit.symm (raw item)).symm)
  have normalization := Lifted.half_complement_heq targetUnit targetPositive.2 positive count
    rawCorners (Lifted.sum targetPositive.2 (fun item => (adopted item).traversal.turn) items) same
  have derived := (heq_of_eq eliminated).trans (normalization.trans (heq_of_eq targetReading))
  exact Lifted.integerTurns_eq_of_heq targetUnit targetPositive.2 positive owner.eulerCharacteristic _ derived

/-- Genuine filled corners and sewn physical strips derive the original independent reference's Euler turn.

The supplied original comparisons, raw reversal, chart-frame strips and
checked occurrence bank retain their complete signed winding. Actual
whole-image, affine, endpoint-meeting and opposite-tangent geometry derive
local and global cancellation. Exact edge and record identifications only
adopt retained caches; neither a turn balance nor an Euler reading is an
input. The independently constructed reference supplies its genuine link
half-units and Euler normalization.
-/
theorem physical_euler_turn (reference : PlanarReference surface positions form)
    (canonicalForm : form.matrix = ⟨1, 0, 0, form.determinant⟩)
    (unitParameter : form.determinant = (1 : Rational))
    (checked : Incidence gluing)
    (stripBoxes : Slot owner → Box)
    (stripCoordinates : Slot owner → VectorData (Sparse Rational 2) 2)
    (stripFloors : Slot owner → Rational) (matrices : Slot owner → Rational → Matrix2 Rational)
    (vectors : Slot owner → Point Rational)
    (strips : ∀ slot, Grid.LeafData (stripCoordinates slot 0) (stripCoordinates slot 1)
      (stripBoxes slot) (stripFloors slot))
    (stripRealized : ∀ slot, Grid.Matrix.Strip.Realization (matrices slot) (vectors slot) (stripCoordinates slot))
    (stripCanonical : ∀ slot, (strips slot).vertices = Grid.vertices (stripBoxes slot))
    (stripInitial : ∀ slot, (stripBoxes slot).xLower = 0)
    (stripTerminal : ∀ slot, (stripBoxes slot).xUpper = 1)
    (initialMeeting : ∀ index : Fin owner.internalEdges.length,
      matrices (.interior index true) (stripBoxes (.interior index true)).yLower =
        matrices (.interior index false) (stripBoxes (.interior index false)).yUpper)
    (terminalMeeting : ∀ index : Fin owner.internalEdges.length,
      matrices (.interior index true) (stripBoxes (.interior index true)).yUpper =
        matrices (.interior index false) (stripBoxes (.interior index false)).yLower)
    (oppositeVectors : ∀ index : Fin owner.internalEdges.length,
      vectors (.interior index true) = Point.Vector.opposite (vectors (.interior index false)))
    {Item : Type u} (items : List Item) (occurrence : Item → Corner owner)
    (occurrencesOriginal : items.map occurrence = reference.enumeration.faces)
    (boxes : Item → Box) (horizontal vertical : Item → Sparse Rational 2)
    (horizontalBounds verticalBounds : Item → Horner) (floors : Item → Rational)
    (prepared : ∀ item, Grid.Prepared (boxes item) (horizontal item) (vertical item)
      (horizontalBounds item) (verticalBounds item) (floors item))
    (fillings : ∀ item, Grid.Filled (prepared item))
    (proper : ∀ item, (boxes item).Proper) (canonical : ∀ item, Grid.CanonicalVertices (prepared item))
    (decompositions : ∀ item, PreparedBoxPartitions.SideDecomposition (prepared item).actualDepth)
    (decomposed : ∀ item, decompositions item = PreparedBoxPartitions.decomposeSides (prepared item).actualDepth)
    (codes : ∀ item, VectorData (List (Fin (prepared item).leaves.length)) 4)
    (codesOriginal : ∀ item, codes item = Grid.sideIndices (prepared item) (decompositions item))
    (slots : ∀ item, VectorData (List (Fin (fillings item).realization.mesh.triangulation.boundary.length)) 4)
    (selected : ∀ item side, List.Forall₂ (fun code boundary =>
      (fillings item).realization.incidence.slot
        (Grid.boundaryCorner (prepared item) (fillings item).realization.mesh code side) = .boundary boundary)
      (codes item side) (slots item side))
    (firstEdges physicalEdges topEdges rawEdges previousEdges : Item → PolynomialEdge)
    (first : ∀ item, Comparison (firstEdges item) (1 : Rational))
    (physical : ∀ item, Comparison (physicalEdges item) (1 : Rational))
    (top : ∀ item, Comparison (topEdges item) (1 : Rational))
    (raw : ∀ item, Comparison (rawEdges item) (1 : Rational))
    (previous : ∀ item, Comparison (previousEdges item) (1 : Rational))
    (backward : ∀ item, Reversal (rawEdges item).reverse (1 : Rational))
    (firstUnit : ∀ item, (firstEdges item).start = 0 ∧ (firstEdges item).stop = 1)
    (physicalUnit : ∀ item, (physicalEdges item).start = 0 ∧ (physicalEdges item).stop = 1)
    (topUnit : ∀ item, (topEdges item).start = 0 ∧ (topEdges item).stop = 1)
    (rawUnit : ∀ item, (rawEdges item).start = 0 ∧ (rawEdges item).stop = 1)
    (previousUnit : ∀ item, (previousEdges item).start = 0 ∧ (previousEdges item).stop = 1)
    (bottomValue : ∀ item time, Path.value (firstEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 0)
        (Corners.sideFinish (boxes item) 0 - Corners.sideStart (boxes item) 0) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (rightValue : ∀ item time, Path.value (physicalEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 1)
        (Corners.sideFinish (boxes item) 1 - Corners.sideStart (boxes item) 1) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (topValue : ∀ item time, Path.value (topEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 2)
        (Corners.sideFinish (boxes item) 2 - Corners.sideStart (boxes item) 2) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (leftValue : ∀ item time, Path.value (rawEdges item).reverse (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 3)
        (Corners.sideFinish (boxes item) 3 - Corners.sideStart (boxes item) 3) (1 - time)
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (firstPoints lastPoints : Item → Canonical)
    (real : ∀ item time, (topEdges item).realPart.eval time =
      (firstPoints item).re + time * ((lastPoints item).re - (firstPoints item).re))
    (imaginary : ∀ item time, (topEdges item).imagPart.eval time =
      (firstPoints item).im + time * ((lastPoints item).im - (firstPoints item).im))
    (opposite : ∀ item time,
      Path.value (previousEdges item) (1 : Rational) time = -Path.value (topEdges item) (1 : Rational) time)
    (topAxes previousAxes : Item → Bool)
    (topProducts : ∀ item, Comparison.CoordinateProducts (top item) (topAxes item))
    (previousProducts : ∀ item, Comparison.CoordinateProducts (previous item) (previousAxes item))
    (backwardOriginal : ∀ item, backward item = Reversal.ofComparison (raw item))
    (firstOriginal : ∀ item ∈ items, firstEdges item =
      Path.Filling.path (strips (checked.slot (occurrence item))).originalPaths (.boundary ⟨2, by decide⟩))
    (firstRetained : ∀ item ∈ items, HEq (first item)
      (Path.Filling.comparison (strips (checked.slot (occurrence item))).originalComparisons
        (.boundary ⟨2, by decide⟩)))
    (previousOriginal : ∀ item ∈ items, previousEdges item =
      Path.Filling.path (strips (checked.slot (occurrence item).previous)).originalPaths (.boundary ⟨0, by decide⟩))
    (previousRetained : ∀ item ∈ items, HEq (previous item)
      (Path.Filling.comparison (strips (checked.slot (occurrence item).previous)).originalComparisons
        (.boundary ⟨0, by decide⟩)))
    (axes : Item → Point Rational)
    (frames : ∀ item, Gram.Frame (reference.inputs (occurrence item).face).form
      (reference.common.maps.get (occurrence item).face) (axes item))
    (rawFirst rawLast : Item → Canonical)
    (rawFirst_eq : ∀ item, rawFirst item =
      (let face := reference.realization.face (occurrence item).face
       let vector := face.triangle.edgeVectorAt (occurrence item).position
       (⟨vector.x, vector.y⟩ : Canonical)))
    (rawLast_eq : ∀ item, rawLast item =
      (let face := reference.realization.face (occurrence item).face
       let vector := face.triangle.rightVectorAt (occurrence item).position
       (⟨vector.x, vector.y⟩ : Canonical)))
    (rawOriginal : ∀ item,
      rawEdges item = Path.Segment.segment coordinatePolynomial (rawFirst item) (rawLast item)) :
    let outer := Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot =>
        (Path.Filling.comparison (strips slot).originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn)
      (Slot.boundaryOccurrences owner)
    let corners := Lifted.sum (by decide : (0 : Rational) < 1) (fun item => (physical item).traversal.turn) items
    let units := Lifted.multiple (Lifted.halfTurn (by decide : (0 : Rational) < 1))
      (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int))
    Lifted.compose outer (Lifted.compose units corners.inverse) =
      Lifted.integerTurns (by decide) owner.eulerCharacteristic := by
  let map := Matrix2.Invertible.identity (by decide : (1 : Rational) ≠ 0)
  let change := Pair.ParameterMap.identity form.determinant (by decide : (1 : Rational) ≠ 0)
  have targetPositive : form.Positive :=
    ⟨(show (0 : Rational) < 1 by decide).trans_eq
      (congrArg (fun matrix : Matrix2 Rational => matrix.a) canonicalForm).symm, reference.common.positive⟩
  have matrixOriginal : form.matrix = (form.pullback map.matrix).matrix := by
    change form.matrix = Matrix2.mul Matrix2.identity (Matrix2.mul form.matrix Matrix2.identity)
    rewrite [Matrix2.mul_identity, Matrix2.identity_mul]
    rfl
  have firstRead (item : Item) : (⟨(rawFirst item).re, (rawFirst item).im⟩ : Point Rational) =
      Point.Vector.transform map.matrix
        ((reference.realization.face (occurrence item).face).triangle.edgeVectorAt (occurrence item).position) := by
    have actual := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) (rawFirst_eq item)
    exact actual.trans (Point.Vector.transform_identity _).symm
  have lastRead (item : Item) : (⟨(rawLast item).re, (rawLast item).im⟩ : Point Rational) =
      Point.Vector.transform map.matrix
        ((reference.realization.face (occurrence item).face).triangle.rightVectorAt (occurrence item).position) := by
    have actual := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) (rawLast_eq item)
    exact actual.trans (Point.Vector.transform_identity _).symm
  let _ := frames
  exact physical_euler_turn_of_map_proof reference form targetPositive canonicalForm unitParameter
    map matrixOriginal change (by change (0 : Rational) < 1; decide)
    (by change (1 : Rational) = 1 * 1 - 0 * 0; decide)
    checked stripBoxes stripCoordinates stripFloors matrices vectors strips stripRealized
    stripCanonical stripInitial stripTerminal initialMeeting terminalMeeting oppositeVectors
    items occurrence occurrencesOriginal boxes horizontal vertical horizontalBounds verticalBounds floors
    prepared fillings proper canonical decompositions decomposed codes codesOriginal slots selected
    firstEdges physicalEdges topEdges rawEdges previousEdges first physical top raw previous backward
    firstUnit physicalUnit topUnit rawUnit previousUnit bottomValue rightValue topValue leftValue
    firstPoints lastPoints real imaginary opposite topAxes previousAxes topProducts previousProducts
    backwardOriginal firstOriginal firstRetained previousOriginal previousRetained
    rawFirst rawLast firstRead lastRead rawOriginal

/-- Genuine mapped reference geometry determines the physical Euler turn in the supplied common unit.

The source Gram form, physical scan parameter and positive parameter map
remain distinct. Actual pullback and mapped endpoint equations identify
the same independent raw corner scans with the original reference units.
Retained physical fillings and paired strips derive their cancellation,
then the independently constructed reference supplies Euler. The physical
scans use the explicitly witnessed target unit; the source determinant is
arbitrary. The map has the stated positive orientation, with no assumed
corner, winding, source or Euler balance and no replacement scan bank.
-/
theorem physical_euler_turn_of_map (reference : PlanarReference surface positions form)
    (target : Gram Rational) (targetPositive : target.Positive)
    (targetCanonical : target.matrix = ⟨1, 0, 0, target.determinant⟩)
    (targetUnit : target.determinant = (1 : Rational)) (map : Matrix2.Invertible Rational)
    (matrixOriginal : form.matrix = (target.pullback map.matrix).matrix)
    (change : Pair.ParameterMap Rational form.determinant target.determinant)
    (changePositive : 0 < change.factor) (factorOriginal : change.factor = map.matrix.determinant)
    (checked : Incidence gluing)
    (stripBoxes : Slot owner → Box)
    (stripCoordinates : Slot owner → VectorData (Sparse Rational 2) 2)
    (stripFloors : Slot owner → Rational) (matrices : Slot owner → Rational → Matrix2 Rational)
    (vectors : Slot owner → Point Rational)
    (strips : ∀ slot, Grid.LeafData (stripCoordinates slot 0) (stripCoordinates slot 1)
      (stripBoxes slot) (stripFloors slot))
    (stripRealized : ∀ slot, Grid.Matrix.Strip.Realization (matrices slot) (vectors slot) (stripCoordinates slot))
    (stripCanonical : ∀ slot, (strips slot).vertices = Grid.vertices (stripBoxes slot))
    (stripInitial : ∀ slot, (stripBoxes slot).xLower = 0)
    (stripTerminal : ∀ slot, (stripBoxes slot).xUpper = 1)
    (initialMeeting : ∀ index : Fin owner.internalEdges.length,
      matrices (.interior index true) (stripBoxes (.interior index true)).yLower =
        matrices (.interior index false) (stripBoxes (.interior index false)).yUpper)
    (terminalMeeting : ∀ index : Fin owner.internalEdges.length,
      matrices (.interior index true) (stripBoxes (.interior index true)).yUpper =
        matrices (.interior index false) (stripBoxes (.interior index false)).yLower)
    (oppositeVectors : ∀ index : Fin owner.internalEdges.length,
      vectors (.interior index true) = Point.Vector.opposite (vectors (.interior index false)))
    {Item : Type u} (items : List Item) (occurrence : Item → Corner owner)
    (occurrencesOriginal : items.map occurrence = reference.enumeration.faces)
    (boxes : Item → Box) (horizontal vertical : Item → Sparse Rational 2)
    (horizontalBounds verticalBounds : Item → Horner) (floors : Item → Rational)
    (prepared : ∀ item, Grid.Prepared (boxes item) (horizontal item) (vertical item)
      (horizontalBounds item) (verticalBounds item) (floors item))
    (fillings : ∀ item, Grid.Filled (prepared item))
    (proper : ∀ item, (boxes item).Proper) (canonical : ∀ item, Grid.CanonicalVertices (prepared item))
    (decompositions : ∀ item, PreparedBoxPartitions.SideDecomposition (prepared item).actualDepth)
    (decomposed : ∀ item, decompositions item = PreparedBoxPartitions.decomposeSides (prepared item).actualDepth)
    (codes : ∀ item, VectorData (List (Fin (prepared item).leaves.length)) 4)
    (codesOriginal : ∀ item, codes item = Grid.sideIndices (prepared item) (decompositions item))
    (slots : ∀ item, VectorData (List (Fin (fillings item).realization.mesh.triangulation.boundary.length)) 4)
    (selected : ∀ item side, List.Forall₂ (fun code boundary =>
      (fillings item).realization.incidence.slot
        (Grid.boundaryCorner (prepared item) (fillings item).realization.mesh code side) = .boundary boundary)
      (codes item side) (slots item side))
    (firstEdges physicalEdges topEdges rawEdges previousEdges : Item → PolynomialEdge)
    (first : ∀ item, Comparison (firstEdges item) (1 : Rational))
    (physical : ∀ item, Comparison (physicalEdges item) (1 : Rational))
    (top : ∀ item, Comparison (topEdges item) (1 : Rational))
    (raw : ∀ item, Comparison (rawEdges item) (1 : Rational))
    (previous : ∀ item, Comparison (previousEdges item) (1 : Rational))
    (backward : ∀ item, Reversal (rawEdges item).reverse (1 : Rational))
    (firstUnit : ∀ item, (firstEdges item).start = 0 ∧ (firstEdges item).stop = 1)
    (physicalUnit : ∀ item, (physicalEdges item).start = 0 ∧ (physicalEdges item).stop = 1)
    (topUnit : ∀ item, (topEdges item).start = 0 ∧ (topEdges item).stop = 1)
    (rawUnit : ∀ item, (rawEdges item).start = 0 ∧ (rawEdges item).stop = 1)
    (previousUnit : ∀ item, (previousEdges item).start = 0 ∧ (previousEdges item).stop = 1)
    (bottomValue : ∀ item time, Path.value (firstEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 0)
        (Corners.sideFinish (boxes item) 0 - Corners.sideStart (boxes item) 0) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (rightValue : ∀ item time, Path.value (physicalEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 1)
        (Corners.sideFinish (boxes item) 1 - Corners.sideStart (boxes item) 1) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (topValue : ∀ item time, Path.value (topEdges item) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 2)
        (Corners.sideFinish (boxes item) 2 - Corners.sideStart (boxes item) 2) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (leftValue : ∀ item time, Path.value (rawEdges item).reverse (1 : Rational) time =
      let point := Affine.line (Corners.sideStart (boxes item) 3)
        (Corners.sideFinish (boxes item) 3 - Corners.sideStart (boxes item) 3) (1 - time)
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1))
    (firstPoints lastPoints : Item → Canonical)
    (real : ∀ item time, (topEdges item).realPart.eval time =
      (firstPoints item).re + time * ((lastPoints item).re - (firstPoints item).re))
    (imaginary : ∀ item time, (topEdges item).imagPart.eval time =
      (firstPoints item).im + time * ((lastPoints item).im - (firstPoints item).im))
    (opposite : ∀ item time,
      Path.value (previousEdges item) (1 : Rational) time = -Path.value (topEdges item) (1 : Rational) time)
    (topAxes previousAxes : Item → Bool)
    (topProducts : ∀ item, Comparison.CoordinateProducts (top item) (topAxes item))
    (previousProducts : ∀ item, Comparison.CoordinateProducts (previous item) (previousAxes item))
    (backwardOriginal : ∀ item, backward item = Reversal.ofComparison (raw item))
    (firstOriginal : ∀ item ∈ items, firstEdges item =
      Path.Filling.path (strips (checked.slot (occurrence item))).originalPaths (.boundary ⟨2, by decide⟩))
    (firstRetained : ∀ item ∈ items, HEq (first item)
      (Path.Filling.comparison (strips (checked.slot (occurrence item))).originalComparisons
        (.boundary ⟨2, by decide⟩)))
    (previousOriginal : ∀ item ∈ items, previousEdges item =
      Path.Filling.path (strips (checked.slot (occurrence item).previous)).originalPaths (.boundary ⟨0, by decide⟩))
    (previousRetained : ∀ item ∈ items, HEq (previous item)
      (Path.Filling.comparison (strips (checked.slot (occurrence item).previous)).originalComparisons
        (.boundary ⟨0, by decide⟩)))
    (rawFirst rawLast : Item → Canonical)
    (rawFirstOriginal : ∀ item, (⟨(rawFirst item).re, (rawFirst item).im⟩ : Point Rational) =
      Point.Vector.transform map.matrix
        ((reference.realization.face (occurrence item).face).triangle.edgeVectorAt (occurrence item).position))
    (rawLastOriginal : ∀ item, (⟨(rawLast item).re, (rawLast item).im⟩ : Point Rational) =
      Point.Vector.transform map.matrix
        ((reference.realization.face (occurrence item).face).triangle.rightVectorAt (occurrence item).position))
    (rawOriginal : ∀ item,
      rawEdges item = Path.Segment.segment coordinatePolynomial (rawFirst item) (rawLast item)) :
    let outer := Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot =>
        (Path.Filling.comparison (strips slot).originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn)
      (Slot.boundaryOccurrences owner)
    let corners := Lifted.sum (by decide : (0 : Rational) < 1) (fun item => (physical item).traversal.turn) items
    let units := Lifted.multiple (Lifted.halfTurn (by decide : (0 : Rational) < 1))
      (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int))
    Lifted.compose outer (Lifted.compose units corners.inverse) =
      Lifted.integerTurns (by decide) owner.eulerCharacteristic :=
  physical_euler_turn_of_map_proof reference target targetPositive targetCanonical targetUnit map matrixOriginal change
    changePositive factorOriginal checked stripBoxes stripCoordinates stripFloors matrices vectors strips stripRealized
    stripCanonical stripInitial stripTerminal initialMeeting terminalMeeting oppositeVectors
    items occurrence occurrencesOriginal boxes horizontal vertical horizontalBounds verticalBounds floors
    prepared fillings proper canonical decompositions decomposed codes codesOriginal slots selected
    firstEdges physicalEdges topEdges rawEdges previousEdges first physical top raw previous backward
    firstUnit physicalUnit topUnit rawUnit previousUnit bottomValue rightValue topValue leftValue
    firstPoints lastPoints real imaginary opposite topAxes previousAxes topProducts previousProducts
    backwardOriginal firstOriginal firstRetained previousOriginal previousRetained
    rawFirst rawLast rawFirstOriginal rawLastOriginal rawOriginal

end Segments

end PlanarReference

end Purelib.Geometry.Surfaces.Triangulation.Turning.Expression

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold CornerEnumeration)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Lifted Direction)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Triangulation.Realization surface inputs} {parameter : Rational}

/-- Different retained face-frame scans give the same original signed vertex normalization as the saved reference.

Every actual corner lift follows from its own frame, triangle and whole
segment geometry. The original occurrence permutation and link half-units
then identify the independently retained expression path through its exact
construction equation, before any Euler readback. No proposed winding,
reference agreement or source-period equation is an input.
-/
theorem frame_segments_vertex_sum (common : CommonParameter realization.bank parameter)
    (enumeration : CornerEnumeration surface) {axes : Fin faceCount → Point Rational}
    {frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face)}
    (segments : common.FrameSegments axes frames)
    (reference : Refinement.TurnPath common.positive Direction.one
      ((Expression.totalContribution (orders := orders) (realization := realization.bank)).evaluate common))
    (original : reference = Expression.path common (Expression.totalContribution (orders := orders)) Direction.one) :
    Lifted.compose
      (Lifted.multiple (Lifted.halfTurn common.positive)
        (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)))
      (Lifted.sum common.positive
        (fun occurrence => (common.frameSegmentAt segments occurrence).comparison.traversal.turn)
        enumeration.faces).inverse = reference.original.turn := by
  have corners := Lifted.sum_congr common.positive enumeration.faces
    (fun occurrence => (common.frameSegmentAt segments occurrence).comparison.traversal.turn)
    common.corner (fun occurrence _ => common.frameSegmentAt_turn segments occurrence)
  have normalized := (congrArg (fun turn : Lifted parameter =>
    Lifted.compose
      (Lifted.multiple (Lifted.halfTurn common.positive)
        (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int))) turn.inverse)
      corners).trans (common.vertex_sum enumeration).symm
  have retained := (congrArg (fun actual => actual.original.turn) original).trans
    (Expression.path_turn common (Expression.totalContribution (orders := orders)) Direction.one)
  exact normalized.trans retained.symm

end Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Expression

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Lifted Direction)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Turning (point)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon

variable {vertexCount faceCount targetVertexCount targetFaceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount} {gluing : Gluing owner}
  {orders : VectorData (LinkOrder owner) vertexCount} {surface : Manifold gluing orders}
  {inputs : VectorData FaceData faceCount} {original : Realization surface inputs}
  {targetOwner : Stokes.Triangulation targetVertexCount targetFaceCount} {targetGluing : Gluing targetOwner}
  {targetOrders : VectorData (LinkOrder targetOwner) targetVertexCount}
  {targetSurface : Manifold targetGluing targetOrders} {targetInputs : VectorData FaceData targetFaceCount}
  {parameter : Rational}

/-- One original corner path reads its actual normalized product endpoint. -/
private theorem corner_points (common : CommonParameter original.bank parameter) (occurrence : Corner owner)
    (base : Direction parameter) :
    (path common (.corner occurrence) base).points =
      [point (Direction.multiply common.positive base (common.corner occurrence).direction)] := by
  dsimp only [path]
  rewrite (config := {transparency := .default})
    [Refinement.TurnPath.points_cast, Refinement.TurnPath.points_ofOriginal]
  rfl

/-- Original path addition reads both actual coordinate words in their retained order. -/
private theorem add_points (common : CommonParameter original.bank parameter) (left right : Expression original.bank)
    (base : Direction parameter) :
    (path common (.add left right) base).points =
      (path common left base).points ++ (path common right (path common left base).terminal).points := by
  dsimp only [path]
  exact Refinement.TurnPath.points_append _ _

/-- Original signed negation retains the genuine reversed word at its actual initial product ray. -/
private theorem negate_points (common : CommonParameter original.bank parameter) (value : Expression original.bank)
    (base : Direction parameter) :
    (path common (.negate value) base).points =
      Polygon.Chain.reversedTargets
        (point (Direction.multiply common.positive base (value.evaluate common).direction.conjugate))
        (path common value
          (Direction.multiply common.positive base (value.evaluate common).direction.conjugate)).points := by
  dsimp only [path]
  exact (Refinement.TurnPath.points_cast _ _ _).trans (Refinement.TurnPath.points_reverse _)

/-- Exact original corner readings transport the whole signed constructor word, including every intermediate ray. -/
private theorem map_points (target : Realization targetSurface targetInputs)
    (faces : Fin faceCount → Fin targetFaceCount)
    (common : CommonParameter original.bank parameter) (targetCommon : CommonParameter target.bank parameter)
    (corners : ∀ occurrence : Corner owner,
      targetCommon.corner ⟨faces occurrence.face, occurrence.position⟩ = common.corner occurrence)
    (value : Expression original.bank) (base : Direction parameter) :
    (path targetCommon (value.map target faces) base).points = (path common value base).points := by
  induction value generalizing base with
  | zero => rfl
  | half count => rfl
  | corner occurrence =>
      exact (corner_points targetCommon ⟨faces occurrence.face, occurrence.position⟩ base).trans
        ((congrArg (fun actual : Lifted parameter =>
          [point (Direction.multiply common.positive base actual.direction)]) (corners occurrence)).trans
            (corner_points common occurrence base).symm)
  | add left right first last =>
      have evaluation := evaluate_map target faces common targetCommon corners left
      have terminal := (path targetCommon (left.map target faces) base).terminal_eq.trans
        ((congrArg (fun actual : Lifted parameter => Direction.multiply common.positive base actual.direction)
          evaluation).trans (path common left base).terminal_eq.symm)
      have rightPoints := (congrArg (fun start : Direction parameter =>
        (path targetCommon (right.map target faces) start).points) terminal).trans
          (last (path common left base).terminal)
      exact (add_points targetCommon (left.map target faces) (right.map target faces) base).trans
        ((congrArg₂ (fun before after => before ++ after) (first base) rightPoints).trans
          (add_points common left right base).symm)
  | negate value retained =>
      have evaluation := evaluate_map target faces common targetCommon corners value
      have initial := congrArg (fun actual : Lifted parameter =>
        Direction.multiply common.positive base actual.direction.conjugate) evaluation
      have points := (congrArg (fun start : Direction parameter =>
        (path targetCommon (value.map target faces) start).points) initial).trans
          (retained (Direction.multiply common.positive base (value.evaluate common).direction.conjugate))
      exact (negate_points targetCommon (value.map target faces) base).trans
        ((congrArg₂ (fun start vertices => Polygon.Chain.reversedTargets (point start) vertices)
          initial points).trans (negate_points common value base).symm)

section ChartIsometry

variable {chartInputs : VectorData FaceData faceCount}
  {matrices : VectorData (Matrix2.Invertible Rational) faceCount}
  {changes : DependentVector fun index => Gram.Isometry (inputs index).form (chartInputs index).form
    (matrices index)} {shifts : VectorData (Point Rational) faceCount}

/-- Actual retained chart isometries preserve the complete constructed common-coordinate reference word.

The original target common maps undo their same supplied positive chart
factors. Genuine source/target face-cache geometry proves each original
corner reading. Structural addition and actual signed reversal then retain
all intermediate rays and the whole ordered word, not just its endpoints.
-/
theorem path_rechart_points (common : CommonParameter original.bank parameter)
    (comparison : Realization.Isometry original chartInputs matrices changes shifts)
    (value : Expression original.bank) (base : Direction parameter) :
    (path (common.rechart comparison) (value.rechart comparison) base).points =
      (path common value base).points :=
  map_points comparison.realization (fun index => index) common (common.rechart comparison)
    (common.rechart_corner comparison) value base

/-- Two supplied original reference caches inherit full turn, raw cut and scanner readings from actual chart geometry.

Both exact construction equations retain their independently computed
paths and comparisons. The whole-word law follows from the original chart
isometries, inverse parameter maps and signed constructor branches. Full
lift and cut counts then use those same original scanner certificates;
no winding, count, Euler or source-period equation is supplied as input.
-/
theorem rechart_path_readings (common : CommonParameter original.bank parameter)
    (comparison : Realization.Isometry original chartInputs matrices changes shifts)
    (value : Expression original.bank) (base : Direction parameter)
    (source : Refinement.TurnPath common.positive base (value.evaluate common))
    (target : Refinement.TurnPath (common.rechart comparison).positive base
      ((value.rechart comparison).evaluate (common.rechart comparison)))
    (sourceOriginal : source = path common value base)
    (targetOriginal : target = path (common.rechart comparison) (value.rechart comparison) base) :
    target.points = source.points ∧ target.original.turn = source.original.turn ∧
      target.original.crossings = source.original.crossings ∧
        Basic.chainRaw coordinatePolynomial (point base) target.points =
          Basic.chainRaw coordinatePolynomial (point base) source.points := by
  have points := (congrArg (fun actual => actual.points) targetOriginal).trans
    ((path_rechart_points common comparison value base).trans
      (congrArg (fun actual => actual.points) sourceOriginal).symm)
  have turn := target.turn_eq.trans ((evaluate_rechart common comparison value).trans source.turn_eq.symm)
  have terminal := target.terminal_eq.trans
    ((congrArg (fun actual : Lifted parameter => Direction.multiply common.positive base actual.direction)
      (evaluate_rechart common comparison value)).trans source.terminal_eq.symm)
  have adjusted := Refinement.crossings_eq_of_turn_eq
    (target.original.cast rfl terminal) source.original
    ((Refinement.turn_cast rfl terminal target.original).trans turn)
  have counts := (Refinement.crossings_cast rfl terminal target.original).symm.trans adjusted
  exact ⟨points, turn, counts, congrArg (Basic.chainRaw coordinatePolynomial (point base)) points⟩

end ChartIsometry

end Purelib.Geometry.Surfaces.Triangulation.Turning.Expression

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs}

/-- Actual retained Jacobian corner geometry derives its original common-parameter frame and raw scan readings.

The supplied frame uses the same original face and common parameter map.
The actual Jacobian cache at the defined base point and ordered original
dissection rays identify its affine corner image; the original clearing
source derives both endpoint directions, full corner lift, independent
crossings and raw normalization. No scan or frame is reconstructed.
-/
theorem jacobian_corner_readings_of_parameter {parameter : Rational}
    (common : CommonParameter realization.bank parameter)
    {axes : Fin faceCount → Point Rational}
    {frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face)}
    (segments : common.FrameSegments axes frames) (occurrence : Corner owner)
    {map : RationalMap} {expressions : RationalMap.Expressions map} {base vertex : Canonical}
    {left right : Point Rational} (actual : Grid.Jacobian.Corner expressions base vertex left right)
    (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = Matrix2.RationalFunctions.eval
      (Point.environment (⟨base.re, base.im⟩ : Point Rational)) expressions.jacobian)
    (defined : map.Defined (⟨base.re, base.im⟩ : Point Rational))
    (frameOriginal : matrix = (frames.get occurrence.face).map.matrix)
    (leftOriginal : left = (realization.face occurrence.face).triangle.edgeVectorAt occurrence.position)
    (rightOriginal : right = (realization.face occurrence.face).triangle.rightVectorAt occurrence.position)
    {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (rawOriginal : edge = Grid.segment (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩)
    (interval : (common.frameSegmentAt segments occurrence).comparison.interval = comparison.interval) :
    let reference := common.frameSegmentAt segments occurrence
    comparison.traversal.initial.direction = reference.comparison.traversal.initial.direction ∧
      comparison.traversal.terminal.direction = reference.comparison.traversal.terminal.direction ∧
      comparison.traversal.turn = common.corner occurrence ∧
      comparison.traversal.crossings = reference.comparison.traversal.crossings ∧
      edge.doubledWinding = reference.edge.doubledWinding := by
  let reference := common.frameSegmentAt segments occurrence
  have first := reference.first_original
  have last := reference.last_original
  unfold Realization.face at leftOriginal rightOriginal
  rewrite [← frameOriginal, ← leftOriginal] at first
  rewrite [← frameOriginal, ← rightOriginal] at last
  have firstCoordinate : reference.first =
      (⟨(Point.Vector.transform matrix left).x, (Point.Vector.transform matrix left).y⟩ : Canonical) := by
    apply Canonical.ext
    · exact congrArg Point.x first
    · exact congrArg Point.y first
  have lastCoordinate : reference.last =
      (⟨(Point.Vector.transform matrix right).x, (Point.Vector.transform matrix right).y⟩ : Canonical) := by
    apply Canonical.ext
    · exact congrArg Point.x last
    · exact congrArg Point.y last
  have referenceValue (time : Rational) : Path.value reference.edge parameter time =
      let first := Point.Vector.transform matrix left
      let last := Point.Vector.transform matrix right
      (⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ : Pair Rational parameter) := by
    rewrite [reference.edge_original, Comparison.segment_value, firstCoordinate, lastCoordinate]
    rfl
  have readings := actual.base_readings_of_parameter matrix matrixOriginal defined comparison
    reference.comparison rawOriginal interval referenceValue
  exact ⟨readings.1, readings.2.1,
    readings.2.2.1.trans (common.frameSegmentAt_turn segments occurrence), readings.2.2.2.1, readings.2.2.2.2⟩

/-- A genuine Jacobian-domain corner retains its original face-frame scan's full corner and raw readings.

The same actual base matrix is the retained frame map, and the two source
rays are the original realized triangle's ordered dissection vectors. The
corner tuple's whole initial-image and positive clearing-square geometry
therefore derive the correspondence to the independently retained mapped
segment, including axes, cut phases and complete signed windings.
-/
theorem jacobian_corner_readings (common : CommonParameter realization.bank (1 : Rational))
    {axes : Fin faceCount → Point Rational}
    {frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face)}
    (segments : common.FrameSegments axes frames) (occurrence : Corner owner)
    {map : RationalMap} {expressions : RationalMap.Expressions map} {base vertex : Canonical}
    {left right : Point Rational} (actual : Grid.Jacobian.Corner expressions base vertex left right)
    (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = Matrix2.RationalFunctions.eval
      (Point.environment (⟨base.re, base.im⟩ : Point Rational)) expressions.jacobian)
    (defined : map.Defined (⟨base.re, base.im⟩ : Point Rational))
    (frameOriginal : matrix = (frames.get occurrence.face).map.matrix)
    (leftOriginal : left = (realization.face occurrence.face).triangle.edgeVectorAt occurrence.position)
    (rightOriginal : right = (realization.face occurrence.face).triangle.rightVectorAt occurrence.position)
    {edge : PolynomialEdge} (comparison : Comparison edge (1 : Rational))
    (rawOriginal : edge = Grid.segment (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩)
    (interval : (common.frameSegmentAt segments occurrence).comparison.interval = comparison.interval) :
    let reference := common.frameSegmentAt segments occurrence
    comparison.traversal.initial.direction = reference.comparison.traversal.initial.direction ∧
      comparison.traversal.terminal.direction = reference.comparison.traversal.terminal.direction ∧
      comparison.traversal.turn = common.corner occurrence ∧
      comparison.traversal.crossings = reference.comparison.traversal.crossings ∧
      edge.doubledWinding = reference.edge.doubledWinding := by
  exact common.jacobian_corner_readings_of_parameter segments occurrence actual matrix matrixOriginal defined
    frameOriginal leftOriginal rightOriginal comparison rawOriginal interval

end Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.PlanarReference

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {surface : Manifold gluing orders} {positions : VectorData (Point Rational) vertexCount}
  {form : Gram Rational}

/-- The same retained incoming dissection ray reads its actual previous mesh displacement.

Only the original point-cache equations are transported. The reference,
face, triangle and incoming-vector owners remain unchanged; no dissection,
frame, coordinate bank or comparison is reconstructed.
-/
theorem rightVector_eq (reference : PlanarReference surface positions form) (occurrence : Corner owner) :
    (reference.realization.face occurrence.face).triangle.rightVectorAt occurrence.position =
      Point.Vector.displacement (positions occurrence.vertex) (positions occurrence.previous.vertex) := by
  have first := (congrArg (fun data : FaceData => data.points occurrence.position)
    (reference.inputs_eq occurrence.face)).trans
      (FaceData.ofPlanar_points owner positions occurrence.face form occurrence.position)
  have last := (congrArg (fun data : FaceData => data.points (Corner.previousPosition occurrence.position))
    (reference.inputs_eq occurrence.face)).trans
      (FaceData.ofPlanar_points owner positions occurrence.face form (Corner.previousPosition occurrence.position))
  exact ((reference.realization.face occurrence.face).rightVector_readback occurrence.position).trans
    (congrArg₂ Point.Vector.displacement first last)

open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point.Vector (transform displacement)

/-- The same retained frame and triangle corner read their actual normalized pair of global mesh rays.

The whole original dissection and its common-parameter map supply the
corner direction. Both original coordinate-cache equations then identify
its two global rays; no frame, dissection, comparison or desired turn is
constructed or supplied as an answer.
-/
theorem corner_frame_value (reference : PlanarReference surface positions form) {parameter : Rational}
    (common : CommonParameter reference.realization.bank parameter) (occurrence : Corner owner)
    {axis : Point Rational}
    (frame : Gram.Frame (reference.inputs occurrence.face).form (common.maps.get occurrence.face) axis) :
    (common.corner occurrence).direction.value =
      let left := transform frame.map.matrix
        (displacement (positions occurrence.vertex) (positions occurrence.next.vertex))
      let right := transform frame.map.matrix
        (displacement (positions occurrence.vertex) (positions occurrence.previous.vertex))
      Direction.normalizedPair ((⟨left.x, left.y⟩ : Pair Rational parameter).conjugate * ⟨right.x, right.y⟩) := by
  have scalar (left right : Point Rational)
      (nonzero : (⟨left.x, left.y⟩ : Pair Rational parameter).conjugate * ⟨right.x, right.y⟩ ≠ 0) :
      (Direction.ofPair ((⟨left.x, left.y⟩ : Pair Rational parameter).conjugate * ⟨right.x, right.y⟩)
        nonzero).value =
      Direction.normalizedPair ((⟨left.x, left.y⟩ : Pair Rational parameter).conjugate * ⟨right.x, right.y⟩) := rfl
  let face := reference.realization.face occurrence.face
  let left := transform frame.map.matrix (face.triangle.edgeVectorAt occurrence.position)
  let right := transform frame.map.matrix (face.triangle.rightVectorAt occurrence.position)
  have nonzero := frame.turn_coordinates_nonzero face.positive _ _
    (face.triangle.edgeVectorAt_nonzero occurrence.position)
    (face.triangle.rightVectorAt_nonzero occurrence.position)
  have actual := congrArg (fun direction : Direction parameter => direction.value)
    (common.corner_frame_direction occurrence frame)
  have normalized := actual.trans (scalar left right nonzero)
  have rays := congrArg₂ (fun first last : Point Rational =>
    let initial := transform frame.map.matrix first
    let terminal := transform frame.map.matrix last
    Direction.normalizedPair ((⟨initial.x, initial.y⟩ : Pair Rational parameter).conjugate *
      ⟨terminal.x, terminal.y⟩)) (reference.edgeVector_eq occurrence) (reference.rightVector_eq occurrence)
  exact normalized.trans rays

/-- Two original mesh edges read their full retained relative frame coordinates in the same common parameter.

The original face, both bounded edge positions, retained frame and parameter
map remain supplied. Only their true planar point-cache readbacks are
transported. The first coordinate factor records the actual face-reference
phase; this pointwise identity supplies no lift or winding relation.
-/
theorem edge_frame_value (reference : PlanarReference surface positions form) {parameter : Rational}
    (common : CommonParameter reference.realization.bank parameter) (face : Fin faceCount)
    (first last : Fin 3) {axis : Point Rational}
    (frame : Gram.Frame (reference.inputs face).form (common.maps.get face) axis) :
    let original := reference.realization.face face
    (Direction.transport (common.maps.get face)
      ((reference.inputs face).form.direction original.positive
        (original.triangle.edgeVectorAt first) (original.triangle.edgeVectorAt last)
        (original.triangle.edgeVectorAt_nonzero first) (original.triangle.edgeVectorAt_nonzero last))).value =
      let firstCorner : Corner owner := ⟨face, first⟩
      let lastCorner : Corner owner := ⟨face, last⟩
      let left := transform frame.map.matrix
        (displacement (positions firstCorner.vertex) (positions firstCorner.next.vertex))
      let right := transform frame.map.matrix
        (displacement (positions lastCorner.vertex) (positions lastCorner.next.vertex))
      Direction.normalizedPair ((⟨left.x, left.y⟩ : Pair Rational parameter).conjugate * ⟨right.x, right.y⟩) := by
  let original := reference.realization.face face
  have actual := congrArg (fun direction : Direction parameter => direction.value)
    (frame.direction_coordinates original.positive
      (original.triangle.edgeVectorAt first) (original.triangle.edgeVectorAt last)
      (original.triangle.edgeVectorAt_nonzero first) (original.triangle.edgeVectorAt_nonzero last))
  have rays := congrArg₂ (fun first last : Point Rational =>
    let initial := transform frame.map.matrix first
    let terminal := transform frame.map.matrix last
    Direction.normalizedPair ((⟨initial.x, initial.y⟩ : Pair Rational parameter).conjugate *
      ⟨terminal.x, terminal.y⟩))
    (reference.edgeVector_eq (⟨face, first⟩ : Corner owner))
    (reference.edgeVector_eq (⟨face, last⟩ : Corner owner))
  exact actual.trans rays

end Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.PlanarReference

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Expression

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner CornerEnumeration Slot Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Reversal)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {surface : Manifold gluing orders}

/-- Actual varying frame transitions derive the physical corner balance with their full internal phase residual.

The same original corner enumeration, checked incidence, retained corner
fillings and strip leaves retain all supplied common-parameter scans.
Genuine per-pair metric isometries, signed mapped-vector incidence and
positive frame clearings derive each complete local reading. Their actual
phase fold survives with inverse sign after both endpoint-connector
inventories are eliminated; no Euler, phase-zero or balance premise is
supplied. Absolute cut counts and raw endpoint corrections remain in the
local readings rather than being inferred from projected turns.
-/
theorem physical_reference_balance_of_frames (enumeration : CornerEnumeration surface)
    (checked : Incidence gluing)
    (stripBoxes : Slot owner → Box) (stripCoordinates : Slot owner → VectorData (Sparse Rational 2) 2)
    (stripFloors : Slot owner → Rational) (matrices : Slot owner → Rational → Matrix2 Rational)
    (vectors : Slot owner → Point Rational)
    (strips : ∀ slot, Grid.LeafData (stripCoordinates slot 0) (stripCoordinates slot 1) (stripBoxes slot)
      (stripFloors slot))
    (stripRealized : ∀ slot, Grid.Matrix.Strip.Realization (matrices slot) (vectors slot) (stripCoordinates slot))
    (stripCanonical : ∀ slot, (strips slot).vertices = Grid.vertices (stripBoxes slot))
    (stripInitial : ∀ slot, (stripBoxes slot).xLower = 0) (stripTerminal : ∀ slot, (stripBoxes slot).xUpper = 1)
    {turnParameter : Rational} (positive : 0 < turnParameter)
    (stripComparisons : ∀ slot, Path.Filling.Comparisons (strips slot).originalPaths turnParameter)
    (phaseEdges : Fin owner.internalEdges.length → PolynomialEdge)
    (phases : ∀ index, Winding.Comparison (phaseEdges index) turnParameter)
    (phaseIntervals : ∀ index, (phases index).interval =
      (Path.Filling.comparison (stripComparisons (.interior index true)) (.boundary ⟨3, by decide⟩)).interval)
    (sourceForms targetForms : Fin owner.internalEdges.length →
      ∀ time, (0 : Rational) ≤ time ∧ time ≤ 1 → Gram Rational)
    (sourceChanges : ∀ index time inside,
      Pair.ParameterMap Rational (sourceForms index time inside).determinant turnParameter)
    (targetChanges : ∀ index time inside,
      Pair.ParameterMap Rational (targetForms index time inside).determinant turnParameter)
    (sourceAxes targetAxes : Fin owner.internalEdges.length → Rational → Point Rational)
    (sourceFrames : ∀ index time inside,
      Gram.Frame (sourceForms index time inside) (sourceChanges index time inside) (sourceAxes index time))
    (targetFrames : ∀ index time inside,
      Gram.Frame (targetForms index time inside) (targetChanges index time inside) (targetAxes index time))
    (maps : Fin owner.internalEdges.length → ∀ time, (0 : Rational) ≤ time ∧ time ≤ 1 → Matrix2.Invertible Rational)
    (isometries : ∀ index time inside,
      Gram.Isometry (sourceForms index time inside) (targetForms index time inside) (maps index time inside))
    (factorsOriginal : ∀ index time inside, (sourceChanges index time inside).factor =
      (targetChanges index time inside).factor * (isometries index time inside).factor)
    (sourceVectors imageVectors : Fin owner.internalEdges.length → Rational → Point Rational)
    (incidenceFactor : Fin owner.internalEdges.length → Rational → Rational)
    (mapped : ∀ index time inside, imageVectors index time = Point.Vector.scale (incidenceFactor index time)
      (Point.Vector.transform (maps index time inside).matrix (sourceVectors index (1 - time))))
    (phaseClearings sourceClearings imageClearings : Fin owner.internalEdges.length → Rational → Rational)
    (phasePositive : ∀ index time, (0 : Rational) ≤ time ∧ time ≤ 1 → 0 < phaseClearings index time)
    (sourcePositive : ∀ index time, (0 : Rational) ≤ time ∧ time ≤ 1 → 0 < sourceClearings index time)
    (imagePositive : ∀ index time, (0 : Rational) ≤ time ∧ time ≤ 1 → 0 < imageClearings index time)
    (phaseReading : ∀ index time inside, Path.value (phaseEdges index) turnParameter time =
      Pair.scale (phaseClearings index time) (Pair.scale (incidenceFactor index time)
        (Pair.scale (sourceFrames index time inside).quadrance⁻¹
          ⟨(Point.Vector.transform (targetFrames index time inside).map.matrix
            (Point.Vector.transform (maps index time inside).matrix (sourceAxes index time))).x,
            (Point.Vector.transform (targetFrames index time inside).map.matrix
              (Point.Vector.transform (maps index time inside).matrix (sourceAxes index time))).y⟩)))
    (sourceFrameValues : ∀ index time inside,
      Point.Vector.transform
        (matrices (.interior index false) ((stripBoxes (.interior index false)).yLower +
          (1 - time) * ((stripBoxes (.interior index false)).yUpper - (stripBoxes (.interior index false)).yLower)))
        (vectors (.interior index false)) = Point.Vector.scale (sourceClearings index time)
          (Point.Vector.transform (sourceFrames index time inside).map.matrix (sourceVectors index (1 - time))))
    (imageFrameValues : ∀ index time inside,
      Point.Vector.transform
        (matrices (.interior index true) ((stripBoxes (.interior index true)).yLower +
          time * ((stripBoxes (.interior index true)).yUpper - (stripBoxes (.interior index true)).yLower)))
        (vectors (.interior index true)) = Point.Vector.scale (imageClearings index time)
          (Point.Vector.transform (targetFrames index time inside).map.matrix (imageVectors index time)))
    {Item : Type u} (items : List Item) (occurrence : Item → Corner owner)
    (occurrencesOriginal : items.map occurrence = enumeration.faces)
    (boxes : Item → Box) (horizontal vertical : Item → Sparse Rational 2)
    (horizontalBounds verticalBounds : Item → Horner) (floors : Item → Rational)
    (prepared : ∀ item, Grid.Prepared (boxes item) (horizontal item) (vertical item)
      (horizontalBounds item) (verticalBounds item) (floors item))
    (fillings : ∀ item, Grid.Filled (prepared item))
    (cornerComparisons : ∀ item, Comparisons (fillings item).originalPaths turnParameter)
    (proper : ∀ item, (boxes item).Proper) (canonical : ∀ item, Grid.CanonicalVertices (prepared item))
    (decompositions : ∀ item, PreparedBoxPartitions.SideDecomposition (prepared item).actualDepth)
    (decomposed : ∀ item, decompositions item = PreparedBoxPartitions.decomposeSides (prepared item).actualDepth)
    (codes : ∀ item, VectorData (List (Fin (prepared item).leaves.length)) 4)
    (codesOriginal : ∀ item, codes item = Grid.sideIndices (prepared item) (decompositions item))
    (slots : ∀ item, VectorData (List (Fin (fillings item).realization.mesh.triangulation.boundary.length)) 4)
    (selected : ∀ item side, List.Forall₂ (fun code boundary =>
      (fillings item).realization.incidence.slot
        (Grid.boundaryCorner (prepared item) (fillings item).realization.mesh code side) = .boundary boundary)
      (codes item side) (slots item side))
    (firstEdges physicalEdges topEdges rawEdges previousEdges : Item → PolynomialEdge)
    (first : ∀ item, Comparison (firstEdges item) turnParameter)
    (physical : ∀ item, Comparison (physicalEdges item) turnParameter)
    (top : ∀ item, Comparison (topEdges item) turnParameter)
    (raw : ∀ item, Comparison (rawEdges item) turnParameter)
    (previous : ∀ item, Comparison (previousEdges item) turnParameter)
    (backward : ∀ item, Reversal (rawEdges item).reverse turnParameter)
    (firstUnit : ∀ item, (firstEdges item).start = 0 ∧ (firstEdges item).stop = 1)
    (physicalUnit : ∀ item, (physicalEdges item).start = 0 ∧ (physicalEdges item).stop = 1)
    (topUnit : ∀ item, (topEdges item).start = 0 ∧ (topEdges item).stop = 1)
    (rawUnit : ∀ item, (rawEdges item).start = 0 ∧ (rawEdges item).stop = 1)
    (previousUnit : ∀ item, (previousEdges item).start = 0 ∧ (previousEdges item).stop = 1)
    (bottomValue : ∀ item time, Path.value (firstEdges item) turnParameter time =
      let point := Affine.line (Corners.sideStart (boxes item) 0)
        (Corners.sideFinish (boxes item) 0 - Corners.sideStart (boxes item) 0) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational turnParameter))
    (rightValue : ∀ item time, Path.value (physicalEdges item) turnParameter time =
      let point := Affine.line (Corners.sideStart (boxes item) 1)
        (Corners.sideFinish (boxes item) 1 - Corners.sideStart (boxes item) 1) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational turnParameter))
    (topValue : ∀ item time, Path.value (topEdges item) turnParameter time =
      let point := Affine.line (Corners.sideStart (boxes item) 2)
        (Corners.sideFinish (boxes item) 2 - Corners.sideStart (boxes item) 2) time
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational turnParameter))
    (leftValue : ∀ item time, Path.value (rawEdges item).reverse turnParameter time =
      let point := Affine.line (Corners.sideStart (boxes item) 3)
        (Corners.sideFinish (boxes item) 3 - Corners.sideStart (boxes item) 3) (1 - time)
      let actual := Grid.image (horizontal item) (vertical item) point
      (⟨actual.x, actual.y⟩ : Pair Rational turnParameter))
    (firstPoints lastPoints : Item → Canonical)
    (real : ∀ item time, (topEdges item).realPart.eval time =
      (firstPoints item).re + time * ((lastPoints item).re - (firstPoints item).re))
    (imaginary : ∀ item time, (topEdges item).imagPart.eval time =
      (firstPoints item).im + time * ((lastPoints item).im - (firstPoints item).im))
    (opposite : ∀ item time,
      Path.value (previousEdges item) turnParameter time = -Path.value (topEdges item) turnParameter time)
    (topAxes previousAxes : Item → Bool)
    (topProducts : ∀ item, Comparison.CoordinateProducts (top item) (topAxes item))
    (previousProducts : ∀ item, Comparison.CoordinateProducts (previous item) (previousAxes item))
    (backwardOriginal : ∀ item, backward item = Reversal.ofComparison (raw item))
    (firstOriginal : ∀ item ∈ items, firstEdges item =
      Path.Filling.path (strips (checked.slot (occurrence item))).originalPaths (.boundary ⟨2, by decide⟩))
    (firstRetained : ∀ item ∈ items, HEq (first item)
      (Path.Filling.comparison (stripComparisons (checked.slot (occurrence item))) (.boundary ⟨2, by decide⟩)))
    (previousOriginal : ∀ item ∈ items, previousEdges item =
      Path.Filling.path (strips (checked.slot (occurrence item).previous)).originalPaths (.boundary ⟨0, by decide⟩))
    (previousRetained : ∀ item ∈ items, HEq (previous item)
      (Path.Filling.comparison (stripComparisons (checked.slot (occurrence item).previous)) (.boundary ⟨0, by decide⟩)))
    (referenceUnits : Lifted turnParameter) :
    (∀ index : Fin owner.internalEdges.length,
      let sourceEdge := Path.Filling.path (strips (.interior index false)).originalPaths (.boundary ⟨3, by decide⟩)
      let imageEdge := Path.Filling.path (strips (.interior index true)).originalPaths (.boundary ⟨3, by decide⟩)
      let source := Path.Filling.comparison (stripComparisons (.interior index false)) (.boundary ⟨3, by decide⟩)
      let image := Path.Filling.comparison (stripComparisons (.interior index true)) (.boundary ⟨3, by decide⟩)
      let phase := phases index
      image.traversal.turn = Lifted.compose phase.traversal.turn source.traversal.turn.inverse ∧
        image.traversal.crossings = phase.traversal.crossings - source.traversal.crossings +
          Direction.carry positive phase.traversal.terminal.direction source.traversal.initial.direction -
          Direction.carry positive phase.traversal.initial.direction source.traversal.terminal.direction ∧
        imageEdge.doubledWinding = (phaseEdges index).doubledWinding - sourceEdge.doubledWinding -
          (Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.lower *
            ((phaseEdges index).imagPart.eval image.interval.lower *
              sourceEdge.imagPart.eval source.interval.upper)) : Int) +
          Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.upper *
            ((phaseEdges index).imagPart.eval image.interval.upper *
              sourceEdge.imagPart.eval source.interval.lower))) ∧
    let outer := Lifted.sum positive
      (fun slot => (Path.Filling.comparison (stripComparisons slot) (.boundary ⟨3, by decide⟩)).traversal.turn)
      (Slot.boundaryOccurrences owner)
    let corners := Lifted.sum positive (fun item => (physical item).traversal.turn) items
    let phaseFold := Lifted.sum positive (fun index => (phases index).traversal.turn)
      (List.ofFn (fun index : Fin owner.internalEdges.length => index))
    Lifted.compose outer (Lifted.compose referenceUnits corners.inverse) =
      Lifted.compose (Lifted.compose referenceUnits
        (Lifted.sum positive (fun item => (raw item).traversal.turn) items).inverse) phaseFold.inverse := by
  have inventory := Grid.Matrix.Strip.connector_inventory_of_frames checked stripBoxes stripCoordinates
    stripFloors matrices vectors strips stripRealized stripCanonical stripInitial stripTerminal positive
    stripComparisons phaseEdges phases phaseIntervals sourceForms targetForms sourceChanges targetChanges
    sourceAxes targetAxes sourceFrames targetFrames maps isometries factorsOriginal sourceVectors imageVectors
    incidenceFactor mapped phaseClearings sourceClearings imageClearings phasePositive sourcePositive imagePositive
    phaseReading sourceFrameValues imageFrameValues
  refine ⟨inventory.1, ?_⟩
  dsimp only
  let start := fun slot : Slot owner =>
    (Path.Filling.comparison (stripComparisons slot) (.boundary ⟨2, by decide⟩)).traversal.turn
  let finish := fun slot : Slot owner =>
    (Path.Filling.comparison (stripComparisons slot) (.boundary ⟨0, by decide⟩)).traversal.turn
  let physicalSide := fun slot : Slot owner =>
    (Path.Filling.comparison (stripComparisons slot) (.boundary ⟨3, by decide⟩)).traversal.turn
  let outer := Lifted.sum positive physicalSide (Slot.boundaryOccurrences owner)
  let actualCorners := Lifted.sum positive (fun item => (physical item).traversal.turn) items
  let rawCorners := Lifted.sum positive (fun item => (raw item).traversal.turn) items
  let units := referenceUnits
  let phaseFold := Lifted.sum positive (fun index => (phases index).traversal.turn)
    (List.ofFn (fun index : Fin owner.internalEdges.length => index))
  let totalOuter := Lifted.compose outer phaseFold
  have original : checked.faceOccurrences.map checked.corner = enumeration.faces :=
    checked.faceOccurrences_corners.trans enumeration.faces_eq.symm
  have occurrenceSum (reading : Slot owner → Lifted turnParameter) :
      Lifted.sum positive (fun corner => reading (checked.slot corner)) enumeration.faces =
        Lifted.sum positive reading checked.faceOccurrences := by
    have mapped := Lifted.sum_map positive (fun corner => reading (checked.slot corner))
      checked.corner checked.faceOccurrences
    have each := Lifted.sum_congr positive checked.faceOccurrences
      (fun slot => reading (checked.slot (checked.corner slot))) reading
      (fun slot _member => congrArg reading (checked.slot_corner slot))
    exact (congrArg (Lifted.sum positive (fun corner => reading (checked.slot corner))) original).symm.trans
      (mapped.trans each)
  have firstSum : Lifted.sum positive (fun item => (first item).traversal.turn) items =
      Lifted.sum positive start checked.faceOccurrences := by
    have each := Lifted.sum_congr positive items (fun item => (first item).traversal.turn)
      (fun item => start (checked.slot (occurrence item)))
      (fun item member => Comparison.turn_eq_of_heq (firstOriginal item member) _ _ (firstRetained item member))
    exact each.trans ((Lifted.sum_map positive (fun corner => start (checked.slot corner)) occurrence items).symm.trans
      ((congrArg (Lifted.sum positive (fun corner => start (checked.slot corner))) occurrencesOriginal).trans
        (occurrenceSum start)))
  have lastSum : Lifted.sum positive (fun item => (previous item).traversal.turn) items =
      Lifted.sum positive finish checked.faceOccurrences := by
    let reading : Corner owner → Lifted turnParameter := fun corner => finish (checked.slot corner)
    let preceding : Corner owner → Lifted turnParameter := fun corner => reading corner.previous
    have each := Lifted.sum_congr positive items (fun item => (previous item).traversal.turn)
      (fun item => preceding (occurrence item))
      (fun item member => Comparison.turn_eq_of_heq (previousOriginal item member) _ _
        (previousRetained item member))
    have previousSum : Lifted.sum positive preceding enumeration.faces =
        Lifted.sum positive reading enumeration.faces :=
      (Lifted.sum_map (parameter := turnParameter) (Item := Corner owner) (Source := Corner owner)
        positive reading Corner.previous enumeration.faces).symm.trans
          (Lifted.sum_permutation positive reading enumeration.previous_permutation)
    have mapped := Lifted.sum_map (parameter := turnParameter) (Item := Corner owner) (Source := Item)
      positive preceding occurrence items
    have inventory := congrArg (Lifted.sum positive preceding) occurrencesOriginal
    have reordered := previousSum.trans (occurrenceSum finish)
    exact each.trans (mapped.symm.trans (inventory.trans reordered))
  have localInventory := Grid.Filled.corner_sum_of_comparisons positive items boxes horizontal vertical
    horizontalBounds verticalBounds floors prepared fillings cornerComparisons proper canonical
    decompositions decomposed codes codesOriginal slots selected
    firstEdges physicalEdges topEdges rawEdges previousEdges first physical top raw previous backward
    firstUnit physicalUnit topUnit rawUnit previousUnit bottomValue rightValue topValue leftValue firstPoints
    lastPoints real imaginary opposite topAxes previousAxes topProducts previousProducts backwardOriginal
  have transported := congrArg₂ (Lifted.compose (parameter := turnParameter)) firstSum
    (congrArg (Lifted.compose actualCorners) lastSum)
  have localBalance : Lifted.compose (Lifted.sum positive start checked.faceOccurrences)
      (Lifted.compose actualCorners (Lifted.sum positive finish checked.faceOccurrences)) = rawCorners :=
    transported.symm.trans localInventory
  have outerBalance : Lifted.compose (Lifted.sum positive start checked.faceOccurrences) totalOuter =
      (Lifted.sum positive finish checked.faceOccurrences).inverse := inventory.2.2
  have corrected : actualCorners = Lifted.compose rawCorners totalOuter :=
    Lifted.connector_balance _ _ _ _ _ localBalance outerBalance
  have eliminated : Lifted.compose totalOuter (Lifted.compose units actualCorners.inverse) =
      Lifted.compose units rawCorners.inverse := by
    rewrite [corrected, Lifted.inverse_compose_eq]
    exact (Lifted.compose_assoc totalOuter units (Lifted.compose rawCorners.inverse totalOuter.inverse)).symm.trans
      ((congrArg (fun turn => Lifted.compose turn (Lifted.compose rawCorners.inverse totalOuter.inverse))
        (Lifted.compose_comm totalOuter units)).trans
          ((Lifted.compose_interchange units totalOuter rawCorners.inverse totalOuter.inverse).trans
            ((congrArg (Lifted.compose (Lifted.compose units rawCorners.inverse))
              (Lifted.compose_inverse totalOuter)).trans
                (Lifted.compose_zero positive (Lifted.compose units rawCorners.inverse)))))
  have unphased := congrArg (fun turn => Lifted.compose turn phaseFold.inverse) eliminated
  have regroup : Lifted.compose (Lifted.compose totalOuter (Lifted.compose units actualCorners.inverse))
      phaseFold.inverse = Lifted.compose outer (Lifted.compose units actualCorners.inverse) := by
    dsimp only [totalOuter]
    rewrite [Lifted.compose_assoc outer phaseFold (Lifted.compose units actualCorners.inverse),
      Lifted.compose_comm phaseFold (Lifted.compose units actualCorners.inverse),
      ← Lifted.compose_assoc outer (Lifted.compose units actualCorners.inverse) phaseFold,
      Lifted.compose_assoc (Lifted.compose outer (Lifted.compose units actualCorners.inverse))
        phaseFold phaseFold.inverse, Lifted.compose_inverse, Lifted.compose_zero]
    rfl
  exact regroup.symm.trans unphased

end Purelib.Geometry.Surfaces.Triangulation.Turning.Expression

end
