module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Global
public import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Plane.Turn.Direction.Parameter
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Evaluation of actual geometric balance in a common parameter

Each original face retains its own positive Gram determinant. Supplied positive
square-factor maps are stored in the original dependent vector owner and carry
the same cached corner turns into one original target parameter. Soundness
preserves both direction and signed winding for every permitted balance rule.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Lifted Direction)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {bank : FaceBank owner inputs} {parameter : Rational}
  {targetVertexCount targetFaceCount : Nat}
  {targetOwner : Stokes.Triangulation targetVertexCount targetFaceCount}
  {targetGluing : Surface.Triangulation.Gluing targetOwner}
  {targetOrders : VectorData (Surface.Triangulation.LinkOrder targetOwner) targetVertexCount}
  {targetSurface : Surface.Triangulation.Manifold targetGluing targetOrders}
  {targetInputs : VectorData FaceData targetFaceCount} {target : Realization targetSurface targetInputs}

set_option genInjectivity false in
/-- Supplied common-parameter evaluation retains each original face's actual positive parameter map.

The target parameter and original metric face bank remain indices. The stored dependent
map bank preserves every original source determinant and retained factor. -/
structure CommonParameter (bank : FaceBank owner inputs) (parameter : Rational) where
  /-- The original target parameter is strictly positive. -/
  positive : 0 < parameter
  /-- Each stored map keeps the original bounded face and its own source determinant. -/
  maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter)
  /-- Every original retained coordinate factor is positive. -/
  factor_positive : ∀ index, 0 < (maps.get index).factor

constructive_injectivity CommonParameter

namespace CommonParameter

/-- Adopt the same retained original parameter-map bank with its target positivity and actual factor certificates. -/
@[expose] def ofMaps (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factor_positive : ∀ index, 0 < (maps.get index).factor) : CommonParameter bank parameter :=
  ⟨positive, maps, factor_positive⟩

/-- Construct source evaluation through the same retained first-leaf chart routes of an actual geometric refinement. -/
@[expose] def pullback (common : CommonParameter target.bank parameter) (geometry : Refinement bank target) :
    CommonParameter bank parameter :=
  ofMaps common.positive (geometry.sourceMaps common.maps)
    (geometry.sourceMaps_positive common.maps common.factor_positive)

/-- Materialize unit-factor maps when every original face determinant equals the same positive parameter.

The bank retains the original face indices and source equations. It is built
once and provides the exact evaluator for a uniform rational Gram parameter. -/
@[expose] def ofConstant (positive : 0 < parameter)
    (parameter_eq : ∀ index, (inputs index).form.determinant = parameter) :
    CommonParameter bank parameter :=
  let entries : (index : Fin faceCount) →
      Pair.ParameterMap Rational (inputs index).form.determinant parameter := fun index =>
    Pair.ParameterMap.ofFactor (1 : Rational) (by decide) ((parameter_eq index).trans (by
      rewrite [Fraction.one_mul, Fraction.one_mul]
      rfl))
  let maps := DependentVector.ofFn entries
  ofMaps positive maps (fun index => by
    have retained : (maps.get index).factor = (1 : Rational) :=
      congrArg Pair.ParameterMap.factor (DependentVector.ofFn_get entries index)
    rewrite [retained]
    exact (by decide : (0 : Rational) < 1))

/-- Compose the same retained original face maps through their common parameter into a directional face-to-face map. -/
@[expose] def between (common : CommonParameter bank parameter) (first last : Fin faceCount) :
    Pair.ParameterMap Rational (inputs first).form.determinant (inputs last).form.determinant :=
  (common.maps.get first).compose (common.maps.get last).inverse

/-- The face-to-face factor reads the two same retained factors in target-reciprocal, source order. -/
theorem between_factor (common : CommonParameter bank parameter) (first last : Fin faceCount) :
    (common.between first last).factor = (common.maps.get last).factor⁻¹ * (common.maps.get first).factor := rfl

/-- Returning through the same target face's common map recovers the original source face's retained map. -/
theorem between_to_common (common : CommonParameter bank parameter) (first last : Fin faceCount) :
    (common.between first last).compose (common.maps.get last) = common.maps.get first := by
  apply Pair.ParameterMap.ext
  change (common.maps.get last).factor *
    ((common.maps.get last).factor⁻¹ * (common.maps.get first).factor) = (common.maps.get first).factor
  rewrite [← Fraction.mul_assoc, Fraction.Field.mul_inv_cancel _ (common.maps.get last).nonzero]
  exact Fraction.one_mul _

/-- The actual face-to-face map preserves orientation because both original retained factors are positive. -/
theorem between_positive (common : CommonParameter bank parameter) (first last : Fin faceCount) :
    0 < (common.between first last).factor :=
  Fraction.Order.Arithmetic.mul_pos_direct
    (Fraction.Order.Field.inv_pos_direct (common.factor_positive last)) (common.factor_positive first)

/-- The retained map from an original face to itself is the original parameter's identity. -/
theorem between_self (common : CommonParameter bank parameter) (face : Fin faceCount) :
    common.between face face = Pair.ParameterMap.identity (inputs face).form.determinant (by decide) := by
  apply Pair.ParameterMap.ext
  exact Fraction.Field.inv_mul_cancel _ (common.maps.get face).nonzero

/-- Actual retained face maps compose through the same original intermediate face without changing the transport. -/
theorem between_compose (common : CommonParameter bank parameter) (first middle last : Fin faceCount) :
    (common.between first middle).compose (common.between middle last) = common.between first last := by
  apply Pair.ParameterMap.ext
  change ((common.maps.get last).factor⁻¹ * (common.maps.get middle).factor) *
    ((common.maps.get middle).factor⁻¹ * (common.maps.get first).factor) =
      (common.maps.get last).factor⁻¹ * (common.maps.get first).factor
  calc
    _ = ((common.maps.get middle).factor * (common.maps.get middle).factor⁻¹) *
        ((common.maps.get last).factor⁻¹ * (common.maps.get first).factor) := by ring1
    _ = _ := by
      rewrite [Fraction.Field.mul_inv_cancel _ (common.maps.get middle).nonzero]
      exact Fraction.one_mul _

/-- Reversing the original face-to-face map is the retained map between the same faces in reverse order. -/
theorem between_inverse (common : CommonParameter bank parameter) (first last : Fin faceCount) :
    (common.between first last).inverse = common.between last first := by
  apply Pair.ParameterMap.ext
  change (common.between first last).factor⁻¹ = (common.between last first).factor
  apply Fraction.Field.mul_right_cancel_of_ne (common.between first last).nonzero
  calc
    _ = 1 := Fraction.Field.inv_mul_cancel _ (common.between first last).nonzero
    _ = (common.between first first).factor :=
      (congrArg Pair.ParameterMap.factor (common.between_self first)).symm
    _ = _ := (congrArg Pair.ParameterMap.factor (common.between_compose first last first)).symm

/-- A unit-parameter face and a nonsquare original face determinant exclude every common-parameter evaluator.

The retained face-to-face map would express the nonsquare determinant as the
square of its actual factor. This is a representation obstruction for this
evaluator; it changes no geometric surface admission or balance certificate. -/
theorem excludes_unit_face (first last : Fin faceCount) (unit : (inputs last).form.determinant = 1)
    (excludes : ∀ candidate : Rational, candidate * candidate ≠ (inputs first).form.determinant) :
    ∀ parameter : Rational, CommonParameter bank parameter → False := by
  intro parameter common
  let factor := (common.between first last).factor
  have relation : (inputs first).form.determinant = factor * factor * (inputs last).form.determinant :=
    (common.between first last).parameter_eq
  have scalar := congrArg (fun value : Rational => factor * factor * value) unit
  have square := relation.trans (scalar.trans (Fraction.Field.mul_one_direct (factor * factor)))
  exact excludes factor square.symm

/-- Read and transport the same cached original corner turn using its retained original face's actual parameter map. -/
@[expose] def corner (common : CommonParameter bank parameter)
    (occurrence : Surface.Triangulation.Corner owner) : Lifted parameter :=
  Lifted.transport (common.maps.get occurrence.face) (common.factor_positive occurrence.face) common.positive
    ((bank.get occurrence.face).cornerTurn occurrence.position)

/-- The actual original corner has zero complete winding before its ordered path composition. -/
theorem corner_winding (common : CommonParameter bank parameter)
    (occurrence : Surface.Triangulation.Corner owner) : (common.corner occurrence).winding = 0 := rfl

/-- A cached actual corner reads its same intrinsic direction in any supplied original coordinate frame.

The original face, dissection vectors, normalized corner cache and common
parameter map are retained. Positive face geometry and the same frame
quadrance derive the coordinate-product reading, without a lift or path
comparison premise.
-/
theorem corner_frame_direction (common : CommonParameter bank parameter)
    (occurrence : Surface.Triangulation.Corner owner)
    {axis : Point Rational}
    (frame : Gram.Frame (inputs occurrence.face).form (common.maps.get occurrence.face) axis) :
    let face := bank.get occurrence.face
    let left := Point.Vector.transform frame.map.matrix (face.triangle.edgeVectorAt occurrence.position)
    let right := Point.Vector.transform frame.map.matrix (face.triangle.rightVectorAt occurrence.position)
    (common.corner occurrence).direction =
      Direction.ofPair ((⟨left.x, left.y⟩ : Pair Rational parameter).conjugate * ⟨right.x, right.y⟩)
        (frame.turn_coordinates_nonzero face.positive _ _
          (face.triangle.edgeVectorAt_nonzero occurrence.position)
          (face.triangle.rightVectorAt_nonzero occurrence.position)) := by
  let face := bank.get occurrence.face
  change Direction.transport (common.maps.get occurrence.face) (face.directions occurrence.position) = _
  rewrite [face.direction_eq occurrence.position, face.triangle.directionAt_eq face.positive occurrence.position]
  exact frame.direction_coordinates face.positive _ _
    (face.triangle.edgeVectorAt_nonzero occurrence.position)
    (face.triangle.rightVectorAt_nonzero occurrence.position)

/-- The original cached corner retains its strict positive orientation under its same common-parameter map. -/
theorem corner_im_pos (common : CommonParameter bank parameter)
    (occurrence : Surface.Triangulation.Corner owner) : 0 < (common.corner occurrence).direction.value.im := by
  apply Direction.transport_im_pos (common.maps.get occurrence.face) (common.factor_positive occurrence.face)
  change 0 < ((bank.get occurrence.face).directions occurrence.position).value.im
  have original := (bank.get occurrence.face).direction_eq occurrence.position
  rewrite [original]
  exact (bank.get occurrence.face).triangle.directionAt_im_pos occurrence.position

/-- The same actual three original face corners evaluate to the common carrier's canonical lifted half turn. -/
theorem face_halfTurn (common : CommonParameter bank parameter) (index : Fin faceCount) :
    Lifted.compose (Lifted.compose (common.corner ⟨index, 0⟩) (common.corner ⟨index, 1⟩))
      (common.corner ⟨index, 2⟩) = Lifted.halfTurn common.positive := by
  have original := (bank.get index).cornerTurns_halfTurn
  have transported := congrArg (Lifted.transport (common.maps.get index) (common.factor_positive index)
    common.positive) original
  rewrite [Lifted.transport_compose, Lifted.transport_compose, Lifted.transport_halfTurn] at transported
  exact transported

end CommonParameter

namespace Expression

/-- Evaluate the same original signed geometric expression through its retained actual common-parameter maps. -/
@[expose] def evaluate (common : CommonParameter bank parameter) : Expression bank → Lifted parameter
  | .zero => Lifted.zero common.positive
  | .half count => Lifted.multiple (Lifted.halfTurn common.positive) count
  | .corner occurrence => common.corner occurrence
  | .add left right => Lifted.compose (evaluate common left) (evaluate common right)
  | .negate value => (evaluate common value).inverse

/-- The declared one-half-plane unit evaluates to the original common carrier's actual half turn. -/
theorem evaluate_half_one (common : CommonParameter bank parameter) :
    evaluate common (.half 1) = Lifted.halfTurn common.positive :=
  Lifted.naturalMultiple_one _

/-- The explicit doubled half-plane unit count evaluates to the same signed integer multiple of actual full turns. -/
theorem evaluate_fullTurns (common : CommonParameter bank parameter) (count : Int) :
    evaluate common (fullTurns count) = Lifted.multiple (Lifted.fullTurn common.positive) count := by
  change Lifted.multiple (Lifted.halfTurn common.positive) (2 * count) = _
  have doubled : 2 * count = count + count := by omega0
  rewrite [doubled, Lifted.multiple_add]
  have original := Lifted.multiple_compose (Lifted.halfTurn common.positive) (Lifted.halfTurn common.positive) count
  rewrite [Lifted.halfTurn_compose] at original
  exact original.symm

/-- Evaluating the same original ordered expression list gives its actual finite signed lifted sum. -/
theorem evaluate_sum (common : CommonParameter bank parameter) (values : List (Expression bank)) :
    evaluate common (sum values) = Lifted.sum common.positive (evaluate common) values := by
  induction values with
  | nil => rfl
  | cons head tail retained => exact congrArg (Lifted.compose (evaluate common head)) retained

/-- The actual original ordered corner expression evaluates to the finite sum of those same retained corner turns. -/
theorem evaluate_corners (common : CommonParameter bank parameter)
    (occurrences : List (Surface.Triangulation.Corner owner)) :
    (corners (realization := bank) occurrences).evaluate common =
      Lifted.sum common.positive common.corner occurrences :=
  (evaluate_sum common (occurrences.map Expression.corner)).trans
    (Lifted.sum_map common.positive (Expression.evaluate common) Expression.corner occurrences)

/-- Actual original-sector cuts and target chart maps preserve every signed expression's complete evaluated turn.

The original and target common banks are supplied independently. At each
original corner the retained geometric tree derives the ordered fiber sum;
positivity identifies the actual composed parameter maps without assuming
the desired equality of turns or symbolic balances.
-/
theorem evaluate_refine (common : CommonParameter bank parameter)
    (targetCommon : CommonParameter target.bank parameter) (geometry : Refinement bank target)
    (value : Expression bank) :
    (value.refine target.bank geometry.fiber).evaluate targetCommon = value.evaluate common := by
  induction value with
  | zero => rfl
  | half count => rfl
  | corner occurrence =>
      have actual := geometry.corner_lifted_sum targetCommon.maps targetCommon.factor_positive
        targetCommon.positive occurrence
      have same := Pair.ParameterMap.ext_of_sum_ne_zero
        ((geometry.sourceMaps targetCommon.maps).get occurrence.face) (common.maps.get occurrence.face)
        common.positive.ne'
        (Arithmetic.add_pos_of_pos_of_nonneg_direct
          (geometry.sourceMaps_positive targetCommon.maps targetCommon.factor_positive occurrence.face)
          (common.factor_positive occurrence.face).le).ne'
      exact (evaluate_corners targetCommon (geometry.fiber occurrence)).trans
        (actual.trans (Lifted.transport_eq_of_map_eq _ _
          (geometry.sourceMaps_positive targetCommon.maps targetCommon.factor_positive occurrence.face)
          (common.factor_positive occurrence.face) common.positive
          ((bank.get occurrence.face).cornerTurn occurrence.position) same))
  | add left right first last => exact congrArg₂ Lifted.compose first last
  | negate value retained => exact congrArg Lifted.inverse retained

/-- The actual vertex contribution evaluates its retained link convention and its same finite corner sum. -/
theorem evaluate_vertexContribution (common : CommonParameter bank parameter) (vertex : Fin vertexCount) :
    (vertexContribution (realization := bank) (orders := orders) vertex).evaluate common =
      Lifted.compose (Lifted.multiple (Lifted.halfTurn common.positive) (unitWeight (orders := orders) vertex))
        (Lifted.sum common.positive common.corner (orders vertex).corners).inverse := by
  rewrite [vertexContribution_eq]
  dsimp only [evaluate]
  rewrite [evaluate_corners]
  rfl

end Expression

namespace Balance

/-- Every retained allowed geometric derivation evaluates to equality of the actual signed lifted turns.

The triangle case consumes the same original cached face's derived lifted
half-turn law. The remaining cases use the actual lifted group, count and
finite occurrence-permutation laws, preserving complete integer windings. -/
theorem evaluate_eq (common : CommonParameter bank parameter) {left right : Expression bank}
    (derivation : Balance bank left right) : left.evaluate common = right.evaluate common := by
  revert common
  induction derivation with
  | refl => intro common; rfl
  | symm _ retained => intro common; exact (retained common).symm
  | trans _ _ first last => intro common; exact (first common).trans (last common)
  | add _ _ first last => intro common; exact congrArg₂ Lifted.compose (first common) (last common)
  | negate _ retained => intro common; exact congrArg Lifted.inverse (retained common)
  | associate => intro common; exact Lifted.compose_assoc _ _ _
  | commute => intro common; exact Lifted.compose_comm _ _
  | zero_left => intro common; exact Lifted.zero_compose common.positive _
  | cancel => intro common; exact Lifted.compose_inverse _
  | negate_add => intro common; exact Lifted.inverse_compose_eq _ _
  | negate_zero => intro common; exact Lifted.inverse_zero common.positive
  | negate_half => intro common; exact (Lifted.multiple_neg _ _).symm
  | half_add => intro common; exact (Lifted.multiple_add _ _ _).symm
  | half_zero => intro common; rfl
  | reorder left right ordering =>
      intro common
      exact (Expression.evaluate_sum common left).trans
        ((Lifted.sum_permutation common.positive (Expression.evaluate common) ordering).trans
          (Expression.evaluate_sum common right).symm)
  | triangle index face retained =>
      intro common
      rewrite [Expression.evaluate_half_one]
      exact common.face_halfTurn index
  | refine geometry derivation retained =>
      intro common
      exact (Expression.evaluate_refine (common.pullback geometry) common geometry _).trans
        ((retained (common.pullback geometry)).trans
          (Expression.evaluate_refine (common.pullback geometry) common geometry _).symm)

end Balance

namespace CommonParameter

/-- The actual original vertex defects evaluate to the independently counted Euler multiple of a signed full turn.

This consumes the same retained original corner enumeration and geometric
balance derivation. It is an equality of both direction and complete winding,
without division of the turning carrier or a triangle-sum input assumption. -/
theorem gaussBonnet (common : CommonParameter realization.bank parameter)
    (enumeration : Surface.Triangulation.CornerEnumeration surface) :
    (Expression.totalContribution (realization := realization.bank) (orders := orders)).evaluate common =
      Lifted.multiple (Lifted.fullTurn common.positive) owner.eulerCharacteristic :=
  (Balance.evaluate_eq common (Balance.gaussBonnet enumeration)).trans
    (Expression.evaluate_fullTurns common owner.eulerCharacteristic)

/-- The same original vertex contributions are their actual half-units minus the retained face-major corner turns.

The independent checked manifold supplies its interior and boundary link
counts. Original vertex normalization and the supplied corner enumeration's
genuine occurrence permutation derive the reading in the same retained
common parameter; no Euler count, winding or desired balance is supplied.
-/
theorem vertex_sum (common : CommonParameter realization.bank parameter)
    (enumeration : Surface.Triangulation.CornerEnumeration surface) :
    (Expression.totalContribution (realization := realization.bank) (orders := orders)).evaluate common =
      Lifted.compose
        (Lifted.multiple (Lifted.halfTurn common.positive)
          (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)))
        (Lifted.sum common.positive common.corner enumeration.faces).inverse := by
  have normalized := Balance.evaluate_eq common
    (Balance.vertex_sum_normalize (bank := realization.bank) (orders := orders))
  change (Expression.totalContribution (realization := realization.bank) (orders := orders)).evaluate common =
    Lifted.compose
      (Lifted.multiple (Lifted.halfTurn common.positive)
        (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)))
      ((Expression.corners surface.vertexCorners).evaluate common).inverse at normalized
  have corners := Expression.evaluate_corners common surface.vertexCorners
  have cornerOrder := (congrArg (Lifted.sum common.positive common.corner) enumeration.vertices_eq.symm).trans
    (Lifted.sum_permutation common.positive common.corner enumeration.ordering)
  exact normalized.trans (congrArg (fun turn : Lifted parameter =>
    Lifted.compose
      (Lifted.multiple (Lifted.halfTurn common.positive)
        (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int))) turn.inverse)
      (corners.trans cornerOrder))

end CommonParameter

end Purelib.Geometry.Surfaces.Triangulation.Turning
