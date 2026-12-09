module

import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Identity
import Purelib.Data.Vector.Dependent
import Purelib.Data.Nat.Order
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Power.Gaussian

public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Interval
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Product
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Exact
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Arithmetic.Sampling
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Cast
import Purelib.Data.List.DependentProduct
import Purelib.Data.Rat.Fraction.Power.Order

public import Purelib.Calculus.Jet.ReciprocalRadial
import Purelib.Calculus.Jet.Multivariable.First.Basic
import Purelib.Calculus.Jet.Multivariable.First.Directional
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Box.Square.Symmetric.Norm
import Purelib.Data.Rat.Fraction.Cast.Order
public import Purelib.Curves.Superelliptic.Charts.Linear.Boundary
public import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Ramification.Linear
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Charts.Linear
import Purelib.Curves.Superelliptic.Charts.Linear.Images
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
public import Purelib.Curves.Superelliptic.Charts.Branch.Progressive.Terminal
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Geometry.Rational.Affine.ReciprocalRadial
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Square.Cap
import Purelib.Geometry.Rational.Box.Square.Corners
import Purelib.Geometry.Rational.Box.Square.Collar
import Purelib.Geometry.Rational.Box.Square.Centered
public import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Geometry.Rational.Box.Square.Collar.Reciprocal
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Geometric.Coordinates
import Purelib.Approximation.Gaussian.Geometric.Tail
public import Purelib.Approximation.Gaussian.Geometric.Square
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Geometric.Reciprocal
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Conjugate.Arithmetic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast
import Init.Data.Sum.Basic
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Surface.Cut.JumpPaths
import Purelib.Topology.Surface.Boundary.BoundaryCaps
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational

open Purelib.Approximation
open Purelib.Data.Rat.Fraction

/-!
# Retained square and reciprocal-fan queries on a linear power curve

One actual linear root table, infinity product bank, component-coordinate
bank and collar serve both original square halves and all four reciprocal
fan faces. The finite branch retains its affine terminal; the fan branch
retains its original local inverse, including its zero apex. Division-safe
affine images are constructed only from a nonzero actual fan reading.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Process.Apart.Possible (PossibleApart)
open Branches.Neighborhoods (Progressive)
open RootProducts

/-- Original linear root, product and component banks with their one collar and square face bank.

The exact tuple retains each numerical owner once. Its bounded component
belongs to the same original infinity decomposition, and its collar and
indexed faces retain their original identities. The degree-one proof is
an index; no default-shape curve or independent surface is constructed.
-/
@[expose] def LinearCharts {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] (_degree : curve.polynomial.natDegree = 1) :
    Type 2 :=
  (data : Dense.Gaussian.Roots.Linear.RootData curve.polynomial) ×
  (products : RootProducts curve) ×
  ((charts : ComponentCoordinates products) ×
    (component : Fin products.components.components.length) ×
    (collar : {value : Box.Square.Collar // value = charts.inverseCollar component data}) ×
    {value : Rational // value = collar.val.reciprocalRadius} ×
    {value : BoundaryCaps.Indexed Box.Square.Sphere.triangles // value = Box.Square.Sphere.indexed})

namespace LinearCharts

/-- Construct the original linear and infinity banks once from the same curve.

The actual component count is one by the original gcd law. Its bounded
zero occurrence is retained before preparing the collar, and the original
square-sphere Indexed value is stored beside those same owners.
-/
def ofCurve {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (degree : curve.polynomial.natDegree = 1) : LinearCharts curve degree :=
  let data := Dense.Gaussian.Roots.Linear.rootData degree
  let products := RootProducts.ofCurve curve
  let charts := ComponentCoordinates.ofProducts products
  let count : products.components.components.length = 1 :=
    products.components.components_length.trans (curve.ramificationDivisor_eq_one_of_degree_one degree)
  let component : Fin products.components.components.length := ⟨0, count.symm ▸ (by decide : 0 < 1)⟩
  let collar := charts.inverseCollar component data
  let radius := collar.reciprocalRadius
  let indexed := Box.Square.Sphere.indexed
  ⟨data, products, ⟨charts, component, ⟨collar, rfl⟩, ⟨radius, rfl⟩, ⟨indexed, rfl⟩⟩⟩

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- Read the same original exact linear coefficient and root table. -/
@[expose] def data (saved : LinearCharts curve degree) :
    Dense.Gaussian.Roots.Linear.RootData curve.polynomial :=
  saved.1

/-- Read the same actual infinity product and matching bank. -/
@[expose] def products (saved : LinearCharts curve degree) : RootProducts curve :=
  saved.2.1

/-- Read the same prepared original component-coordinate banks. -/
@[expose] def charts (saved : LinearCharts curve degree) : ComponentCoordinates saved.products :=
  saved.2.2.1

/-- Read the one original bounded infinity-component occurrence. -/
@[expose] def component (saved : LinearCharts curve degree) :
    Fin saved.products.components.components.length :=
  saved.2.2.2.1

/-- Read the same positive collar retained before any face query. -/
@[expose] def collar (saved : LinearCharts curve degree) :
    {value : Box.Square.Collar // value = saved.charts.inverseCollar saved.component saved.data} :=
  saved.2.2.2.2.1

/-- Read the finite source-square radius determined by the original reciprocal collar. -/
@[expose] def radius (saved : LinearCharts curve degree) : Rational :=
  saved.2.2.2.2.2.1.val

/-- The saved source radius is the reciprocal of the same original collar radius. -/
theorem radius_eq (saved : LinearCharts curve degree) :
    saved.radius = saved.collar.val.reciprocalRadius :=
  saved.2.2.2.2.2.1.property

/-- Read the same original indexed square-sphere bank. -/
@[expose] def indexed (saved : LinearCharts curve degree) :
    BoundaryCaps.Indexed Box.Square.Sphere.triangles :=
  saved.2.2.2.2.2.2.val

/-- The retained face bank is the original square-sphere Indexed value. -/
theorem indexed_eq (saved : LinearCharts curve degree) :
    saved.indexed = Box.Square.Sphere.indexed :=
  saved.2.2.2.2.2.2.property

/-- Every original infinity occurrence is the same retained component of this linear curve.

The original component-count and degree-one gcd laws bound both supplied
positions by one. Scalar Fin extensionality identifies the positions; no
separate numeric sheet label or component decomposition is selected.
-/
theorem component_unique (saved : LinearCharts curve degree)
    (other : Fin saved.products.components.components.length) : other = saved.component := by
  have count := saved.products.components.components_length.trans
    (curve.ramificationDivisor_eq_one_of_degree_one degree)
  have first : other.val < 1 := Eq.mp (congrArg (fun size : Nat => other.val < size) count) other.isLt
  have second : saved.component.val < 1 :=
    Eq.mp (congrArg (fun size : Nat => saved.component.val < size) count) saved.component.isLt
  apply Fin.ext
  exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ first)).trans
    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ second)).symm

/-- Read an actual saved triangle using its original six-face position. -/
@[expose] def face (saved : LinearCharts curve degree) (index : Fin 6) : Stokes.OrientedTriangle 5 :=
  saved.indexed.faces (Fin.cast Box.Square.Sphere.triangles_length.symm index)

/-- The original fixed face position reads the same square-sphere triangle. -/
theorem face_eq (saved : LinearCharts curve degree) (index : Fin 6) :
    saved.face index = Box.Square.Sphere.face index :=
  (congrArg (fun bank : BoundaryCaps.Indexed Box.Square.Sphere.triangles =>
    bank.faces (Fin.cast Box.Square.Sphere.triangles_length.symm index)) saved.indexed_eq).trans
      (Box.Square.Sphere.face_eq index).symm

/-- An actual saved finite face retains the same three original included square labels. -/
theorem finite_face (saved : LinearCharts curve degree) (half : Fin 2) :
    saved.face (Box.Square.Sphere.finiteIndex half) =
      VertexSewing.OrientedTriangle.map Box.Square.Sphere.vertex
        (Box.Square.face half) :=
  (saved.face_eq _).trans (Box.Square.Sphere.finite_face half)

/-- An actual saved fan face retains the original apex and both reversed side labels. -/
theorem infinity_face (saved : LinearCharts curve degree) (side : Fin 4) :
    saved.face (Box.Square.Sphere.infinityIndex side) =
      ⟨Box.Square.Sphere.apex, Box.Square.Sphere.vertex (Box.Square.edge side).finish,
        Box.Square.Sphere.vertex (Box.Square.edge side).start⟩ :=
  (saved.face_eq _).trans (Box.Square.Sphere.infinity_face side)

section FaceFillings

open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Surface.Cut.JumpPaths

/-- The same retained six-face triangulation has no external boundary. -/
theorem closed (saved : LinearCharts curve degree) : saved.indexed.triangulation.boundary = [] :=
  (congrArg (fun bank : BoundaryCaps.Indexed Box.Square.Sphere.triangles =>
    bank.triangulation.boundary) saved.indexed_eq).trans Box.Square.Sphere.closed

/-- Fill a closed supported word using the same retained original chart faces.

The original square-sphere constructor prepares its ordered signed face
correction once. Scalar saved-face readbacks transport only its value law;
the original path, support, endpoints and every signed face occurrence
remain the same cached values. No chart, root or face bank is rebuilt.
-/
def fill (saved : LinearCharts curve degree) (word : List (Stokes.OrientedEdge 5))
    (supported : CutPath.Supported Box.Square.Sphere.sourceEdges word) {anchor : Fin 5}
    (closed : PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish word anchor anchor) :
    SewingRetraction.WordRoute saved.face [] word :=
  let original := Box.Square.Sphere.fill word supported closed
  { path := original.path
    supported := original.supported
    correction := original.correction
    endpoints := original.endpoints
    value_eq := fun value anti =>
      (original.value_eq value anti).trans
        (congrArg (fun correction : Canonical => SewingRetraction.wordValue value original.path + correction)
          (SewingRetraction.faceValue_congr saved.face Box.Square.Sphere.face
            (fun index => saved.face_eq index) value original.correction).symm) }

end FaceFillings

/-- The original collar supplies the actual source-square radius's positivity. -/
theorem radius_positive (saved : LinearCharts curve degree) : 0 < saved.radius :=
  Eq.mpr (congrArg (fun radius : Rational => 0 < radius) saved.radius_eq)
    saved.collar.val.reciprocalRadius_positive

/-- The finite source radius and paid inverse radius have exact product two.

The saved collar uses half the original inverse radius, and the source
radius is the same collar radius's reciprocal. Only these retained scalar
readbacks are composed; no coefficient, root or radius is recomputed.
-/
theorem radius_mul_inverseRadius (saved : LinearCharts curve degree) :
    saved.radius * saved.charts.inverseRadius saved.component saved.data = 2 := by
  have collarRadius : saved.collar.val.radius =
      saved.charts.inverseRadius saved.component saved.data / 2 :=
    congrArg Box.Square.Collar.radius saved.collar.property
  have product : (saved.charts.inverseRadius saved.component saved.data / 2) * saved.radius = 1 :=
    (congrArg₂ (fun first second : Rational => first * second) collarRadius saved.radius_eq.symm).symm.trans
      saved.collar.val.radius_mul_reciprocalRadius
  calc
    saved.radius * saved.charts.inverseRadius saved.component saved.data =
        saved.radius * ((saved.charts.inverseRadius saved.component saved.data / 2) * 2) :=
      congrArg (fun value : Rational => saved.radius * value)
        (Fraction.Field.div_mul_cancel_of_ne
          (saved.charts.inverseRadius saved.component saved.data) 2 (by decide)).symm
    _ = 2 * ((saved.charts.inverseRadius saved.component saved.data / 2) * saved.radius) := by ring1
    _ = 2 * 1 := congrArg (fun value : Rational => 2 * value) product
    _ = 2 := by decide

/-- A source quadrance above one quarter of the saved square radius pays the original inverse box.

The actual radii have product two. The reciprocal quadrance therefore
fits the same paid inverse square, including source points in its overlap
with the finite square. This does not select a closed fan-face occurrence.
-/
theorem reciprocal_inside_of_norm_lower (saved : LinearCharts curve degree) (point : Canonical)
    (lower : saved.radius ^ 2 / 4 ≤ Gaussian.Norm.Basic.normSq point) :
    (saved.charts.inverseBox saved.component saved.data).Contains point⁻¹ := by
  have lowerPositive : 0 < saved.radius ^ 2 / 4 := Fraction.Order.Field.div_pos_direct
    (Order.Arithmetic.pow_pos_direct saved.radius_positive 2) (by decide)
  have nonzero : point ≠ 0 := by
    intro zero
    exact lowerPositive.2 (lower.trans_eq
      ((congrArg Gaussian.Norm.Basic.normSq zero).trans Gaussian.Norm.Basic.normSq_zero))
  have product : (saved.radius ^ 2 / 4) *
      (saved.charts.inverseRadius saved.component saved.data) ^ 2 = 1 := by
    calc
      (saved.radius ^ 2 / 4) * (saved.charts.inverseRadius saved.component saved.data) ^ 2 =
          (saved.radius * saved.charts.inverseRadius saved.component saved.data) ^ 2 / 4 := by
        rw [Fraction.Field.div_eq_mul_inv_direct (saved.radius ^ 2) 4,
          Fraction.Field.div_eq_mul_inv_direct
            ((saved.radius * saved.charts.inverseRadius saved.component saved.data) ^ 2) 4]
        ring1
      _ = 2 ^ 2 / 4 := congrArg (fun value : Rational => value ^ 2 / 4) saved.radius_mul_inverseRadius
      _ = 1 := by decide
  have inverseRadius : (saved.radius ^ 2 / 4)⁻¹ =
      (saved.charts.inverseRadius saved.component saved.data) ^ 2 := by
    apply Fraction.Field.mul_right_cancel_of_ne (c := saved.radius ^ 2 / 4) lowerPositive.ne'
    exact (Fraction.Field.inv_mul_cancel _ lowerPositive.ne').trans
      ((Fraction.mul_comm _ _).trans product).symm
  have inverseNorm : Gaussian.Norm.Basic.normSq point⁻¹ = (Gaussian.Norm.Basic.normSq point)⁻¹ :=
    (congrArg Gaussian.Norm.Basic.normSq (Gaussian.Field.inv_eq point)).trans
      (Gaussian.Field.normSq_inv point nonzero)
  have bounded : Gaussian.Norm.Basic.normSq point⁻¹ ≤
      (saved.charts.inverseRadius saved.component saved.data) ^ 2 :=
    inverseNorm.trans_le
      ((Fraction.Order.Field.inv_le_inv_of_pos_direct lowerPositive lower).trans_eq inverseRadius)
  exact Box.Square.Centered.centeredBox_contains_of_normSq_sub_le
    (center := 0) (value := point⁻¹) (radius := saved.charts.inverseRadius saved.component saved.data)
    (saved.charts.inverseRadius_positive saved.component saved.data).le
    ((congrArg Gaussian.Norm.Basic.normSq (Gaussian.Basic.sub_zero point⁻¹)).trans_le bounded)

/-- The original retained floor, sample, tail and selected chart values of one geometric input.

The exact tuple keeps the same defining tail identity and quantitative
square margins. Its two alternatives retain an original finite terminal
or the original reciprocal and inverse samples on the same saved charts.
-/
@[expose] def InputPreparation (saved : LinearCharts curve degree)
    (input : GeometricApproximation) (minimum : Nat) : Type 1 :=
  (floor : {value : Nat // minimum ≤ value ∧
    quarterRadius input.errorScale value < saved.radius ^ 2 / 256}) ×
  (_reading : {value : Canonical // value = input.sample floor.val}) ×
  ((tail : {value : GeometricApproximation // value = input.tail floor.val}) ×
    PSum
      {_terminal : Progressive.Terminal saved.data saved.data.point sheets tail.val //
        (∀ index, Gaussian.Norm.Basic.normSq (tail.val.sample index) ≤ (243 / 256) * saved.radius ^ 2) ∧
          ∀ index, (Box.symmetric saved.radius saved.radius_positive.le).Contains (tail.val.sample index)}
      ((apart : PossibleApart (CoherentNamed.ofApproximation tail.val.toApproximation).name.process) ×
        (reciprocal : {value : GeometricApproximation // value = tail.val.reciprocal apart ∧
          (∀ index, (79 / 256) * saved.radius ^ 2 ≤ Gaussian.Norm.Basic.normSq (tail.val.sample index)) ∧
            ∀ index, (saved.charts.inverseBox saved.component saved.data).Contains (value.sample index)}) ×
              ComponentCoordinates.InverseSamples saved.charts saved.component saved.data
                reciprocal.val reciprocal.property.2.2))

namespace InputPreparation

variable {saved : LinearCharts curve degree} {input : GeometricApproximation} {minimum : Nat}

/-- Read the selected finite observation floor above the requested minimum. -/
@[expose] def floor (prepared : saved.InputPreparation input minimum) :
    {value : Nat // minimum ≤ value ∧
      quarterRadius input.errorScale value < saved.radius ^ 2 / 256} :=
  prepared.1

/-- Read the retained sample at the selected observation floor. -/
@[expose] def reading (prepared : saved.InputPreparation input minimum) :
    {value : Canonical // value = input.sample prepared.floor.val} :=
  prepared.2.1

/-- Read the retained cofinal tail starting at the selected observation floor. -/
@[expose] def tail (prepared : saved.InputPreparation input minimum) :
    {value : GeometricApproximation // value = input.tail prepared.floor.val} :=
  prepared.2.2.1

/-- Read the selected finite terminal or paid reciprocal inverse chart on the retained tail. -/
@[expose] def chart (prepared : saved.InputPreparation input minimum) :
    PSum
      {_terminal : Progressive.Terminal saved.data saved.data.point sheets prepared.tail.val //
        (∀ index, Gaussian.Norm.Basic.normSq (prepared.tail.val.sample index) ≤ (243 / 256) * saved.radius ^ 2) ∧
          ∀ index, (Box.symmetric saved.radius saved.radius_positive.le).Contains (prepared.tail.val.sample index)}
      ((apart : PossibleApart (CoherentNamed.ofApproximation prepared.tail.val.toApproximation).name.process) ×
        (reciprocal : {value : GeometricApproximation // value = prepared.tail.val.reciprocal apart ∧
          (∀ index, (79 / 256) * saved.radius ^ 2 ≤ Gaussian.Norm.Basic.normSq (prepared.tail.val.sample index)) ∧
            ∀ index, (saved.charts.inverseBox saved.component saved.data).Contains (value.sample index)}) ×
              ComponentCoordinates.InverseSamples saved.charts saved.component saved.data
                reciprocal.val reciprocal.property.2.2) :=
  prepared.2.2.2

end InputPreparation

/-- Prepare one retained finite or paid inverse chart on an arbitrary geometric input tail.

The source's geometric movement bound selects its own finite floor and
actual reading. The overlapping norm domains then give either an original
affine terminal inside the finite square or one reciprocal program and
original inverse samples inside the same saved paid inverse box. No chart
eligibility premise, closed-face choice or new point owner is introduced.
-/
def prepareInput (saved : LinearCharts curve degree) (input : GeometricApproximation) (minimum : Nat := 0) :
    saved.InputPreparation input minimum := by
  let covered := input.squareCover saved.radius saved.radius_positive minimum
  let floor := covered.1
  let reading := covered.2.1
  let tail := covered.2.2.1
  have squareNonnegative : 0 ≤ saved.radius ^ 2 := Order.Arithmetic.sq_nonneg_direct saved.radius
  cases covered.2.2.2 with
  | inl near =>
      have scale : (243 / 256 : Rational) * saved.radius ^ 2 ≤ saved.radius ^ 2 :=
        (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
          (by
            rw [show (243 : Rational) = Fraction.Cast.fromInt 243 from Fraction.Cast.natCast_eq_fromInt 243,
              show (256 : Rational) = Fraction.Cast.fromInt 256 from Fraction.Cast.natCast_eq_fromInt 256,
              show (1 : Rational) = Fraction.Cast.fromInt 1 from Fraction.Cast.natCast_eq_fromInt 1]
            decide) squareNonnegative).trans_eq (Fraction.one_mul _)
      have inside (index : Nat) :
          (Box.symmetric saved.radius saved.radius_positive.le).Contains (tail.val.sample index) :=
        Gaussian.Norm.Bounds.coordinate_bounds_of_normSq_le saved.radius_positive.le ((near index).trans scale)
      let terminal := Progressive.Terminal.ofInput saved.data saved.data.point sheets tail.val
      exact ⟨floor, reading, ⟨tail, PSum.inl ⟨terminal, near, inside⟩⟩⟩
  | inr far =>
      have scale : saved.radius ^ 2 / 4 ≤ (79 / 256 : Rational) * saved.radius ^ 2 :=
        (show saved.radius ^ 2 / 4 = (1 / 4 : Rational) * saved.radius ^ 2 by
          rw [Fraction.Field.div_eq_mul_inv_direct (saved.radius ^ 2) 4,
            Fraction.Field.div_eq_mul_inv_direct 1 4]
          ring1).trans_le
          (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
            (by
              rw [show (1 : Rational) = Fraction.Cast.fromInt 1 from Fraction.Cast.natCast_eq_fromInt 1,
                show (4 : Rational) = Fraction.Cast.fromInt 4 from Fraction.Cast.natCast_eq_fromInt 4,
                show (79 : Rational) = Fraction.Cast.fromInt 79 from Fraction.Cast.natCast_eq_fromInt 79,
                show (256 : Rational) = Fraction.Cast.fromInt 256 from Fraction.Cast.natCast_eq_fromInt 256]
              decide) squareNonnegative)
      have lower (index : Nat) : saved.radius ^ 2 / 4 ≤ Gaussian.Norm.Basic.normSq (tail.val.sample index) :=
        scale.trans (far index)
      have positive : 0 < saved.radius ^ 2 / 4 := Fraction.Order.Field.div_pos_direct
        (Order.Arithmetic.pow_pos_direct saved.radius_positive 2) (by decide)
      let apart := tail.val.possibleApart (saved.radius ^ 2 / 4) positive lower
      let reciprocal := tail.val.reciprocal apart
      have inside (index : Nat) :
          (saved.charts.inverseBox saved.component saved.data).Contains (reciprocal.sample index) :=
        Eq.mpr (congrArg (saved.charts.inverseBox saved.component saved.data).Contains
          (tail.val.reciprocal_sample_inv apart index))
            (saved.reciprocal_inside_of_norm_lower (tail.val.sample index) (lower index))
      let cached : {value : GeometricApproximation // value = tail.val.reciprocal apart ∧
          (∀ index, (79 / 256) * saved.radius ^ 2 ≤ Gaussian.Norm.Basic.normSq (tail.val.sample index)) ∧
            ∀ index, (saved.charts.inverseBox saved.component saved.data).Contains (value.sample index)} :=
        ⟨reciprocal, rfl, far, inside⟩
      let inverse := saved.charts.prepareInverse saved.component saved.data cached.val cached.property.2.2
      exact ⟨floor, reading, ⟨tail, PSum.inr ⟨apart, cached, inverse⟩⟩⟩

/-- One original rational unit clock. -/
abbrev UnitParameter := {time : Rational // 0 ≤ time ∧ time ≤ 1}

/-- The same three original square vertices at two rational affine clocks. -/
@[expose] def finitePoint (saved : LinearCharts curve degree) (half : Fin 2)
    (outer inner : UnitParameter) : Canonical :=
  Affine.Triangle.point (Box.Square.corner saved.radius (Box.Square.face half).first)
    (Box.Square.corner saved.radius (Box.Square.face half).second)
    (Box.Square.corner saved.radius (Box.Square.face half).third) outer.val inner.val

/-- Both original finite triangle clocks remain inside the same saved finite square.

The original square corners and two affine convexity steps prove domain
containment. This concerns the actual y reading, including collapsed
triangle-clock apices and boundary contacts.
-/
theorem finitePoint_inside (saved : LinearCharts curve degree) (half : Fin 2) (outer inner : UnitParameter) :
    (Box.symmetric saved.radius saved.radius_positive.le).Contains (saved.finitePoint half outer inner) :=
  Box.contains_line (Box.Square.corner_inside saved.radius saved.radius_positive.le (Box.Square.face half).first)
    (Box.contains_line
      (Box.Square.corner_inside saved.radius saved.radius_positive.le (Box.Square.face half).second)
      (Box.Square.corner_inside saved.radius saved.radius_positive.le (Box.Square.face half).third) inner.property)
    outer.property

/-- An actual finite point, its same geometric input, and one original affine terminal.

The scalar input readback retains that point rather than identifying whole
geometric streams. The terminal stores its original power and affine x
output while its y channel is the supplied saved input.
-/
@[expose] def FiniteQuery (saved : LinearCharts curve degree) (half : Fin 2)
    (outer inner : UnitParameter) : Type 1 :=
  (point : {value : Canonical // value = saved.finitePoint half outer inner}) ×
  (input : {value : GeometricApproximation // ∀ stage, value.sample stage = point.val}) ×
    Progressive.Terminal saved.data saved.data.point sheets input.val

/-- Prepare one finite terminal at the actual point of a retained square face.

The original affine point is stored before its exact geometric program.
That same program is supplied to the unrestricted terminal constructor,
whose power and affine output remain in the returned value.
-/
def prepareFinite (saved : LinearCharts curve degree) (half : Fin 2) (outer inner : UnitParameter) :
    saved.FiniteQuery half outer inner :=
  let point := saved.finitePoint half outer inner
  let input := GeometricApproximation.exact point
  let terminal := Progressive.Terminal.ofInput saved.data saved.data.point sheets input
  ⟨⟨point, rfl⟩, ⟨input, fun stage => GeometricApproximation.exact_sample point stage⟩, terminal⟩

namespace FiniteQuery

variable {saved : LinearCharts curve degree} {half : Fin 2} {outer inner : UnitParameter}

/-- Read the actual saved finite source point. -/
@[expose] def point (query : saved.FiniteQuery half outer inner) : Canonical := query.1.val

/-- The saved point is the original triangle reading at the same two clocks. -/
theorem point_eq (query : saved.FiniteQuery half outer inner) :
    query.point = saved.finitePoint half outer inner := query.1.property

/-- The actual retained finite point belongs to the same saved finite square. -/
theorem point_inside (query : saved.FiniteQuery half outer inner) :
    (Box.symmetric saved.radius saved.radius_positive.le).Contains query.point :=
  Eq.mpr (congrArg (Box.symmetric saved.radius saved.radius_positive.le).Contains query.point_eq)
    (saved.finitePoint_inside half outer inner)

/-- Read the same supplied geometric y program. -/
@[expose] def input (query : saved.FiniteQuery half outer inner) : GeometricApproximation := query.2.1.val

/-- Every actual input reading is the same retained source point. -/
theorem input_sample (query : saved.FiniteQuery half outer inner) (stage : Nat) :
    query.input.sample stage = query.point := query.2.1.property stage

/-- Read the same original unrestricted affine terminal. -/
@[expose] def terminal (query : saved.FiniteQuery half outer inner) :
    Progressive.Terminal saved.data saved.data.point sheets query.input := query.2.2

/-- Both saved finite image channels satisfy the original curve equation. -/
def equation (query : saved.FiniteQuery half outer inner) := query.terminal.image_equation saved.data.root

end FiniteQuery

/-- The reciprocal-radial reading at the actual reversed endpoints of one saved fan face.

The first clock scales toward the zero apex. The second clock selects the
original oppositely oriented square source side before inversion; it does
not interpolate a chord between the reciprocal endpoints.
-/
@[expose] def fanPoint (saved : LinearCharts curve degree) (side : Fin 4)
    (outer inner : UnitParameter) : Canonical :=
  ReciprocalRadial.point (Box.Square.corner saved.radius (Box.Square.edge side).finish)
    (Box.Square.corner saved.radius (Box.Square.edge side).start) ⟨outer.val, inner.val⟩

/-- Every original radial-zero fan reading is the same local infinity apex. -/
theorem fan_apex (saved : LinearCharts curve degree) (side : Fin 4) (inner : UnitParameter) :
    saved.fanPoint side ⟨0, by decide, by decide⟩ inner = 0 := by
  change Gaussian.Scale.scale 0 _ = 0
  apply Gaussian.Basic.ext
  · change (0 : Rational) * _ = 0
    exact Fraction.Field.zero_mul_direct _
  · change (0 : Rational) * _ = 0
    exact Fraction.Field.zero_mul_direct _

/-- A point in the saved collar's inner square belongs to the original paid inverse square.

The original collar refinement places its inner square inside its outer
square. The saved collar identity reads that outer radius as the same
component inverse radius, so the containment uses its original paid box.
-/
private theorem inner_inside (saved : LinearCharts curve degree) (point : Canonical)
    (inside : saved.collar.val.innerBox.Contains point) :
    (saved.charts.inverseBox saved.component saved.data).Contains point := by
  have refines : saved.collar.val.innerBox.Refines saved.collar.val.outerBox :=
    ⟨Order.Arithmetic.neg_le_neg_direct saved.collar.val.small.le, saved.collar.val.small.le,
      Order.Arithmetic.neg_le_neg_direct saved.collar.val.small.le, saved.collar.val.small.le⟩
  have outer := refines.contains inside
  have radius_eq : saved.collar.val.outerRadius = saved.charts.inverseRadius saved.component saved.data :=
    congrArg Box.Square.Collar.outerRadius saved.collar.property
  change -saved.collar.val.outerRadius ≤ point.re ∧ point.re ≤ saved.collar.val.outerRadius ∧
    -saved.collar.val.outerRadius ≤ point.im ∧ point.im ≤ saved.collar.val.outerRadius at outer
  change 0 - saved.charts.inverseRadius saved.component saved.data ≤ point.re ∧
    point.re ≤ 0 + saved.charts.inverseRadius saved.component saved.data ∧
    0 - saved.charts.inverseRadius saved.component saved.data ≤ point.im ∧
    point.im ≤ 0 + saved.charts.inverseRadius saved.component saved.data
  rw [radius_eq] at outer
  have lower : 0 - saved.charts.inverseRadius saved.component saved.data =
      -saved.charts.inverseRadius saved.component saved.data := by ring1
  rewrite [lower, Fraction.Field.zero_add]
  exact outer

/-- Every original unit radial query enters the same paid inverse box, including the apex.

Reversing the side clock identifies the actual source side. The original
collar radial-containment law bounds every unit radial multiple, including
zero, before the saved outer-radius identity transports to the inverse box.
-/
theorem fanPoint_inside (saved : LinearCharts curve degree) (side : Fin 4) (outer inner : UnitParameter) :
    (saved.charts.inverseBox saved.component saved.data).Contains (saved.fanPoint side outer inner) := by
  have reversed : ReciprocalRadial.source
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)
      (Box.Square.corner saved.radius (Box.Square.edge side).start) inner.val =
      Box.Square.edgePoint saved.radius side (1 - inner.val) :=
    (ReciprocalRadial.source_eq_line _ _ _).trans (Affine.Segment.line_reverse _ _ inner.val).symm
  have unit : 0 ≤ 1 - inner.val ∧ 1 - inner.val ≤ 1 :=
    ⟨Order.Arithmetic.sub_nonneg_direct inner.property.2,
      (Order.Arithmetic.sub_le_sub_left_direct inner.property.1 1).trans_eq (by ring1)⟩
  have contained : saved.collar.val.innerBox.Contains
      (Gaussian.Scale.scale outer.val (Box.Square.edgePoint saved.radius side (1 - inner.val))⁻¹) :=
    Eq.mpr (congrArg (fun radius : Rational => saved.collar.val.innerBox.Contains
      (Gaussian.Scale.scale outer.val (Box.Square.edgePoint radius side (1 - inner.val))⁻¹)) saved.radius_eq)
        (saved.collar.val.reciprocal_radial_inside side outer.property unit)
  apply saved.inner_inside
  change saved.collar.val.innerBox.Contains (Gaussian.Scale.scale outer.val (ReciprocalRadial.source _ _ _)⁻¹)
  exact Eq.mpr (congrArg (fun point : Canonical =>
    saved.collar.val.innerBox.Contains (Gaussian.Scale.scale outer.val point⁻¹)) reversed) contained

/-- Actual constant fan inputs inherit their own original inverse-square containment. -/
theorem fan_input_inside (saved : LinearCharts curve degree) (side : Fin 4) (outer inner : UnitParameter)
    (point : {value : Canonical // value = saved.fanPoint side outer inner})
    (input : {value : GeometricApproximation // ∀ stage, value.sample stage = point.val}) (stage : Nat) :
    (saved.charts.inverseBox saved.component saved.data).Contains (input.val.sample stage) :=
  Eq.mpr (congrArg (saved.charts.inverseBox saved.component saved.data).Contains
    ((input.property stage).trans point.property)) (saved.fanPoint_inside side outer inner)

/-- An actual fan point and input with their original retained local infinity inverse.

The same inverse target, source unit, product parameter and return output
are retained for all clocks. No input apartness is required, so radial zero
remains a genuine local infinity query rather than a finite affine point.
-/
@[expose] def FanQuery (saved : LinearCharts curve degree) (side : Fin 4) (outer inner : UnitParameter) : Type 1 :=
  (point : {value : Canonical // value = saved.fanPoint side outer inner}) ×
  (input : {value : GeometricApproximation // ∀ stage, value.sample stage = point.val}) ×
    ComponentCoordinates.InverseSamples saved.charts saved.component saved.data input.val
      (saved.fan_input_inside side outer inner point input)

/-- Prepare one local inverse at the actual retained fan point, including a zero radial clock.

The point and exact geometric input are saved before the original inverse
constructor is called. Its own box containment is derived from the two unit
clocks; no positive input floor is imposed at the apex.
-/
def prepareFan (saved : LinearCharts curve degree) (side : Fin 4) (outer inner : UnitParameter) :
    saved.FanQuery side outer inner :=
  let point := saved.fanPoint side outer inner
  let input := GeometricApproximation.exact point
  let pointCache : {value : Canonical // value = saved.fanPoint side outer inner} := ⟨point, rfl⟩
  let inputCache : {value : GeometricApproximation // ∀ stage, value.sample stage = point} :=
    ⟨input, fun stage => GeometricApproximation.exact_sample point stage⟩
  let inverse := saved.charts.prepareInverse saved.component saved.data input
    (saved.fan_input_inside side outer inner pointCache inputCache)
  ⟨pointCache, inputCache, inverse⟩

namespace FanQuery

variable {saved : LinearCharts curve degree} {side : Fin 4} {outer inner : UnitParameter}

/-- Read the actual saved reciprocal-coordinate point. -/
@[expose] def point (query : saved.FanQuery side outer inner) : Canonical := query.1.val

/-- The retained point is the actual original radial program at these same clocks. -/
theorem point_eq (query : saved.FanQuery side outer inner) :
    query.point = saved.fanPoint side outer inner := query.1.property

/-- Read the same original reciprocal-coordinate input program. -/
@[expose] def input (query : saved.FanQuery side outer inner) : GeometricApproximation := query.2.1.val

/-- The actual input readings are the same retained point. -/
theorem input_sample (query : saved.FanQuery side outer inner) (stage : Nat) :
    query.input.sample stage = query.point := query.2.1.property stage

/-- Read the same saved inverse and its original source and return caches. -/
@[expose] def inverse (query : saved.FanQuery side outer inner) :
    ComponentCoordinates.InverseSamples saved.charts saved.component saved.data query.input
      (saved.fan_input_inside side outer inner query.1 query.2.1) := query.2.2

/-- A zero retained point returns the same actual origin unit in the saved component. -/
def origin_equivalent (query : saved.FanQuery side outer inner) (zero : query.point = 0) :
    NamedEquivalent (CoherentNamed.ofApproximation query.inverse.unit.toApproximation).name
      (saved.charts.origin saved.component).value.name :=
  query.inverse.origin_equivalent (fun stage => (query.input_sample stage).trans zero)

/-- A supplied actual radial-zero query agrees with its original saved component origin.

The scalar fan-apex law supplies the zero readback internally. The existing
same-bank comparison consumes the retained inverse and original outputs;
no apartness or affine value is manufactured at infinity.
-/
def apex_equivalent (query : saved.FanQuery side ⟨0, by decide, by decide⟩ inner) :
    NamedEquivalent (CoherentNamed.ofApproximation query.inverse.unit.toApproximation).name
      (saved.charts.origin saved.component).value.name :=
  query.origin_equivalent (query.point_eq.trans (saved.fan_apex side inner))

/-- The actual nonzero fan input floors and its retained paired affine images.

The explicit original apartness values belong to this query's same input,
source unit and product parameter. The final image consumes that saved
inverse directly, retaining both channels, all reciprocal caches and the
two actual named comparisons before any tolerance request.
-/
@[expose] def AffineImage (query : saved.FanQuery side outer inner) : Type 1 :=
  (sourceApart : PossibleApart (CoherentNamed.ofApproximation query.input.toApproximation).name.process) ×
  (_unitApart : PossibleApart
    (CoherentNamed.ofApproximation query.inverse.source.unit.toApproximation).name.process) ×
  ((productApart : PossibleApart
    (CoherentNamed.ofApproximation query.inverse.parameter.toApproximation).name.process) ×
    (images : ComponentCoordinates.InverseImages query.inverse sourceApart productApart) ×
    (NamedEquivalent images.names.image.1.name images.samples.terminal.image.1.name ×
      NamedEquivalent images.names.image.2.name images.samples.terminal.image.2.name))

namespace AffineImage

variable {query : saved.FanQuery side outer inner}

/-- Read the retained candidate apartness of the query's input stream. -/
@[expose] def sourceApart (image : query.AffineImage) :
    PossibleApart (CoherentNamed.ofApproximation query.input.toApproximation).name.process :=
  image.1

/-- Read the retained all-stage apartness of the inverse source unit stream. -/
@[expose] def unitApart (image : query.AffineImage) :
    PossibleApart (CoherentNamed.ofApproximation query.inverse.source.unit.toApproximation).name.process :=
  image.2.1

/-- Read the retained candidate apartness of the inverse product parameter stream. -/
@[expose] def productApart (image : query.AffineImage) :
    PossibleApart (CoherentNamed.ofApproximation query.inverse.parameter.toApproximation).name.process :=
  image.2.2.1

/-- Read the same prepared affine image and reciprocal caches. -/
@[expose] def images (image : query.AffineImage) :
    ComponentCoordinates.InverseImages query.inverse image.sourceApart image.productApart :=
  image.2.2.2.1

/-- Read the two original channel comparisons retained before tolerance requests. -/
@[expose] def equivalent (image : query.AffineImage) :
    NamedEquivalent image.images.names.image.1.name image.images.samples.terminal.image.1.name ×
      NamedEquivalent image.images.names.image.2.name image.images.samples.terminal.image.2.name :=
  image.2.2.2.2

end AffineImage

/-- Decide the actual rational fan reading and prepare affine images only in its nonzero branch.

The zero branch retains this same point's apex proof and origin comparison.
The other branch derives the positive sample floor internally, then retains
its original unit/product floors and both affine image channels once.
-/
def prepareAffine (query : saved.FanQuery side outer inner) :
    Sum ({_value : Unit // query.point = 0} ×
      NamedEquivalent (CoherentNamed.ofApproximation query.inverse.unit.toApproximation).name
        (saved.charts.origin saved.component).value.name) query.AffineImage :=
  if zero : query.point = 0 then .inl ⟨⟨(), zero⟩, query.origin_equivalent zero⟩ else .inr (
    let sourceApart := query.input.possibleApart (Gaussian.Norm.Basic.normSq query.point)
      (Gaussian.Norm.Basic.normSq_pos zero) (by
        intro stage
        exact (congrArg Gaussian.Norm.Basic.normSq (query.input_sample stage)).symm.le)
    let unitApart := query.inverse.source.unitPossibleApart
    let productApart := query.inverse.parameterPossibleApart sourceApart unitApart
    let images := query.inverse.prepareImages sourceApart productApart
    let comparisons := images.image_equivalent degree
    ⟨sourceApart, unitApart, ⟨productApart, images, comparisons⟩⟩)

end FanQuery

/-- The actual oppositely oriented square-side source of one geometric fan-clock program.

The imaginary clock coordinate interpolates the original finish and start
corners at each unchanged observation index. Both coordinate projection and
the affine arithmetic retain their original geometric movement bounds.
-/
def fanSource (saved : LinearCharts curve degree) (side : Fin 4) (clocks : GeometricApproximation) :
    GeometricApproximation :=
  (GeometricApproximation.exact (Box.Square.corner saved.radius (Box.Square.edge side).finish)).add
    (clocks.imaginaryPart.mul (GeometricApproximation.exact
      (Box.Square.corner saved.radius (Box.Square.edge side).start -
        Box.Square.corner saved.radius (Box.Square.edge side).finish)))

/-- The source program reads the actual reversed side at the same original clock index. -/
theorem fanSource_sample (saved : LinearCharts curve degree) (side : Fin 4)
    (clocks : GeometricApproximation) (stage : Nat) :
    (saved.fanSource side clocks).sample stage = ReciprocalRadial.source
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)
      (Box.Square.corner saved.radius (Box.Square.edge side).start) (clocks.sample stage).im := by
  change (GeometricApproximation.exact _).sample stage +
    (clocks.imaginaryPart.mul (GeometricApproximation.exact _)).sample stage = _
  rewrite [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
    GeometricApproximation.exact_sample, GeometricApproximation.imaginaryPart_sample]
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, ReciprocalRadial.source, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Scale.scale_re, Gaussian.Scale.scale_im] <;> ring1

/-- Original source, reciprocal and radial input programs with the same retained infinity inverse.

The clock program's real and imaginary readings lie in the closed unit
interval. Every stored input reading is the actual reciprocal-radial fan
reading at those two clocks, and its inverse-box containment belongs to
that same input value. Radial zero requires no input apartness.
-/
@[expose] def FanPreparation (saved : LinearCharts curve degree) (side : Fin 4)
    (clocks : GeometricApproximation)
    (unit : ∀ stage, 0 ≤ (clocks.sample stage).re ∧ (clocks.sample stage).re ≤ 1 ∧
      0 ≤ (clocks.sample stage).im ∧ (clocks.sample stage).im ≤ 1) : Type 1 :=
  (source : {value : GeometricApproximation //
    ∀ stage, value.sample stage = ReciprocalRadial.source
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)
      (Box.Square.corner saved.radius (Box.Square.edge side).start) (clocks.sample stage).im}) ×
  (_apart : PossibleApart (CoherentNamed.ofApproximation source.val.toApproximation).name.process) ×
  ((_reciprocal : {value : GeometricApproximation //
      ∀ stage, value.sample stage = (source.val.sample stage)⁻¹}) ×
    (input : {value : GeometricApproximation //
      (∀ stage, value.sample stage = saved.fanPoint side
        ⟨(clocks.sample stage).re, (unit stage).1, (unit stage).2.1⟩
        ⟨(clocks.sample stage).im, (unit stage).2.2.1, (unit stage).2.2.2⟩) ∧
      ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (value.sample stage)}) ×
    ComponentCoordinates.InverseSamples saved.charts saved.component saved.data input.val input.property.2)

/-- Prepare the actual infinity inverse on a bounded geometric program of fan clocks.

The same retained side-source program has quadrance at least the saved
radius squared. Its original reciprocal is multiplied by the real radial
coordinate before one inverse construction. Unit-clock containment derives
the inverse domain internally, including every zero radial observation.
-/
def prepareFanInput (saved : LinearCharts curve degree) (side : Fin 4) (clocks : GeometricApproximation)
    (unit : ∀ stage, 0 ≤ (clocks.sample stage).re ∧ (clocks.sample stage).re ≤ 1 ∧
      0 ≤ (clocks.sample stage).im ∧ (clocks.sample stage).im ≤ 1) :
    saved.FanPreparation side clocks unit := by
  let source := saved.fanSource side clocks
  have sourceRead : ∀ stage, source.sample stage = ReciprocalRadial.source
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)
      (Box.Square.corner saved.radius (Box.Square.edge side).start) (clocks.sample stage).im :=
    saved.fanSource_sample side clocks
  have lower (stage : Nat) : saved.radius ^ 2 ≤ Gaussian.Norm.Basic.normSq (source.sample stage) := by
    have bounded := (Box.Square.fanSource_norm_bounds saved.radius saved.radius_positive side
      (clocks.sample stage).im (unit stage).2.2).1
    exact Eq.mpr (congrArg (fun point : Canonical => saved.radius ^ 2 ≤ Gaussian.Norm.Basic.normSq point)
      (sourceRead stage)) bounded
  let apart := source.possibleApart (saved.radius ^ 2)
    (Order.Arithmetic.pow_pos_direct saved.radius_positive 2) lower
  let reciprocal := source.reciprocal apart
  let radial := clocks.realPart
  let input := radial.mul reciprocal
  have readings (stage : Nat) : input.sample stage = saved.fanPoint side
      ⟨(clocks.sample stage).re, (unit stage).1, (unit stage).2.1⟩
      ⟨(clocks.sample stage).im, (unit stage).2.2.1, (unit stage).2.2.2⟩ := by
    change (radial.mul reciprocal).sample stage = _
    rewrite [GeometricApproximation.mul_sample, GeometricApproximation.realPart_sample,
      GeometricApproximation.reciprocal_sample_inv, sourceRead stage]
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, fanPoint, ReciprocalRadial.point, Gaussian.Basic.mul_re,
        Gaussian.Basic.mul_im, Gaussian.Scale.scale_re, Gaussian.Scale.scale_im] <;> ring1
  have inside (stage : Nat) :
      (saved.charts.inverseBox saved.component saved.data).Contains (input.sample stage) :=
    Eq.mpr (congrArg (saved.charts.inverseBox saved.component saved.data).Contains (readings stage))
      (saved.fanPoint_inside side _ _)
  let inverse := saved.charts.prepareInverse saved.component saved.data input inside
  exact ⟨⟨source, sourceRead⟩, apart,
    ⟨⟨reciprocal, source.reciprocal_sample_inv apart⟩, ⟨input, readings, inside⟩, inverse⟩⟩

namespace FanPreparation

variable {saved : LinearCharts curve degree} {side : Fin 4} {clocks : GeometricApproximation}
  {unit : ∀ stage, 0 ≤ (clocks.sample stage).re ∧ (clocks.sample stage).re ≤ 1 ∧
    0 ≤ (clocks.sample stage).im ∧ (clocks.sample stage).im ≤ 1}

/-- Read the same original geometric side-source program. -/
@[expose] def source (prepared : saved.FanPreparation side clocks unit) : GeometricApproximation :=
  prepared.1.val

/-- Each original side-source reading retains both reversed endpoints and its same clock index. -/
theorem source_sample (prepared : saved.FanPreparation side clocks unit) :
    ∀ stage, prepared.source.sample stage = ReciprocalRadial.source
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)
      (Box.Square.corner saved.radius (Box.Square.edge side).start) (clocks.sample stage).im :=
  prepared.1.property

/-- Read the candidate apartness derived for the retained side-source program. -/
@[expose] def apart (prepared : saved.FanPreparation side clocks unit) :
    PossibleApart (CoherentNamed.ofApproximation prepared.source.toApproximation).name.process :=
  prepared.2.1

/-- Read the same reciprocal program prepared from the retained nonzero side source. -/
@[expose] def reciprocal (prepared : saved.FanPreparation side clocks unit) : GeometricApproximation :=
  prepared.2.2.1.val

/-- Every reciprocal reading inverts the same saved side-source reading. -/
theorem reciprocal_sample (prepared : saved.FanPreparation side clocks unit) :
    ∀ stage, prepared.reciprocal.sample stage = (prepared.source.sample stage)⁻¹ :=
  prepared.2.2.1.property

/-- Read the same radial product program passed to the original infinity inverse. -/
@[expose] def input (prepared : saved.FanPreparation side clocks unit) : GeometricApproximation :=
  prepared.2.2.2.1.val

/-- Each saved input reading is the original fan reading at its unchanged clock index. -/
theorem input_sample (prepared : saved.FanPreparation side clocks unit) :
    ∀ stage, prepared.input.sample stage = saved.fanPoint side
      ⟨(clocks.sample stage).re, (unit stage).1, (unit stage).2.1⟩
      ⟨(clocks.sample stage).im, (unit stage).2.2.1, (unit stage).2.2.2⟩ :=
  prepared.2.2.2.1.property.1

/-- Every saved input reading lies in the retained paid inverse box. -/
theorem input_inside (prepared : saved.FanPreparation side clocks unit) :
    ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (prepared.input.sample stage) :=
  prepared.2.2.2.1.property.2

/-- Read the same original source and return caches over the retained radial input. -/
@[expose] def inverse (prepared : saved.FanPreparation side clocks unit) :
    ComponentCoordinates.InverseSamples saved.charts saved.component saved.data
      prepared.input prepared.input_inside :=
  prepared.2.2.2.2

/-- The actual radial input reads the product with its same retained reciprocal at one clock index. -/
theorem input_product_sample (prepared : saved.FanPreparation side clocks unit) (stage : Nat) :
    prepared.input.sample stage = Gaussian.Scale.scale (clocks.sample stage).re
      (prepared.reciprocal.sample stage) := by
  have reciprocal : prepared.reciprocal.sample stage = (ReciprocalRadial.source
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)
      (Box.Square.corner saved.radius (Box.Square.edge side).start) (clocks.sample stage).im)⁻¹ :=
    (prepared.reciprocal_sample stage).trans
      (congrArg (fun point : Canonical => point⁻¹) (prepared.source_sample stage))
  have actual : saved.fanPoint side
      ⟨(clocks.sample stage).re, (unit stage).1, (unit stage).2.1⟩
      ⟨(clocks.sample stage).im, (unit stage).2.2.1, (unit stage).2.2.2⟩ =
        Gaussian.Scale.scale (clocks.sample stage).re (prepared.reciprocal.sample stage) :=
    (congrArg (Gaussian.Scale.scale (clocks.sample stage).re) reciprocal).symm
  exact (prepared.input_sample stage).trans actual

/-- A zero radial observation gives zero in that same input reading.

This is a scalar statement at the supplied stage. It does not identify the
entire program with the apex when other radial observations are nonzero.
-/
theorem input_apex (prepared : saved.FanPreparation side clocks unit) (stage : Nat)
    (zero : (clocks.sample stage).re = 0) : prepared.input.sample stage = 0 := by
  have actual : saved.fanPoint side
      ⟨(clocks.sample stage).re, (unit stage).1, (unit stage).2.1⟩
      ⟨(clocks.sample stage).im, (unit stage).2.2.1, (unit stage).2.2.2⟩ = 0 := by
    change Gaussian.Scale.scale (clocks.sample stage).re (ReciprocalRadial.source
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)
      (Box.Square.corner saved.radius (Box.Square.edge side).start) (clocks.sample stage).im)⁻¹ = 0
    rewrite [zero]
    apply Gaussian.Basic.ext
    · exact Fraction.Field.zero_mul_direct _
    · exact Fraction.Field.zero_mul_direct _
  exact (prepared.input_sample stage).trans actual

/-- A zero radial observation gives zero in the same retained product-parameter reading. -/
theorem parameter_apex (prepared : saved.FanPreparation side clocks unit) (stage : Nat)
    (zero : (clocks.sample stage).re = 0) : prepared.inverse.parameter.sample stage = 0 :=
  (prepared.inverse.parameter_sample stage).trans
    ((congrArg (fun point : Canonical => point * prepared.inverse.source.unit.sample stage)
      (prepared.input_apex stage zero)).trans (Gaussian.Basic.zero_mul _))

/-- An all-stage zero radial program gives both actual unit outputs at the same original infinity origin.

The source and returned units remain distinct retained programs. Their
original inverse comparisons supply independent-clock operational agreement
with the same component origin; no affine value is constructed at the apex.
-/
def apex_equivalent (prepared : saved.FanPreparation side clocks unit)
    (zero : ∀ stage, (clocks.sample stage).re = 0) :
    NamedEquivalent prepared.inverse.source.unit.toApproximation.toNamed
      (saved.charts.origin saved.component).value.name ×
    NamedEquivalent prepared.inverse.unit.toApproximation.toNamed
      (saved.charts.origin saved.component).value.name :=
  ⟨prepared.inverse.source_origin_equivalent degree (fun stage => prepared.input_apex stage (zero stage)),
    prepared.inverse.origin_equivalent (fun stage => prepared.input_apex stage (zero stage))⟩

end FanPreparation

/-- The original finite or fan query selected by one retained sphere face position. -/
@[expose] def QueryAt (saved : LinearCharts curve degree) (position : Sum (Fin 2) (Fin 4))
    (outer inner : UnitParameter) : Type 1 :=
  Sum.elim (fun half => saved.FiniteQuery half outer inner) (fun side => saved.FanQuery side outer inner) position

/-- Construct one query from the same decoded finite half or fan side.

The original sum eliminator supplies exactly one original branch with the
same clocks and saved chart preparation. The result type retains that
actual finite-half or fan-side position.
-/
def prepareAt (saved : LinearCharts curve degree) (position : Sum (Fin 2) (Fin 4))
    (outer inner : UnitParameter) : saved.QueryAt position outer inner :=
  Sum.rec (motive := fun position => saved.QueryAt position outer inner)
    (fun half => saved.prepareFinite half outer inner) (fun side => saved.prepareFan side outer inner) position

/-- The saved face decoder value and its actual query over the original six-face bank. -/
@[expose] def FaceQuery (saved : LinearCharts curve degree) (index : Fin 6) (outer inner : UnitParameter) : Type 1 :=
  (position : {value : Sum (Fin 2) (Fin 4) // value = Box.Square.Sphere.decode index}) ×
    saved.QueryAt position.val outer inner

/-- Decode an original face once and retain the actual finite or fan query.

The saved original decoder value determines the branch before its query
is stored. Its scalar equality links the query to the same six-face index;
no second face bank or independently numbered occurrence is introduced.
-/
def prepareFace (saved : LinearCharts curve degree) (index : Fin 6) (outer inner : UnitParameter) :
    saved.FaceQuery index outer inner :=
  let position := Box.Square.Sphere.decode index
  let query := saved.prepareAt position outer inner
  ⟨⟨position, rfl⟩, query⟩

namespace FaceQuery

variable {saved : LinearCharts curve degree} {index : Fin 6} {outer inner : UnitParameter}

/-- Read the same once-decoded original finite-half or fan-side occurrence. -/
@[expose] def position (query : saved.FaceQuery index outer inner) : Sum (Fin 2) (Fin 4) := query.1.val

/-- The retained position is the original square-sphere decoder result at the same face index. -/
theorem position_eq (query : saved.FaceQuery index outer inner) :
    query.position = Box.Square.Sphere.decode index := query.1.property

/-- Read the actual saved query at its original retained decoded position. -/
@[expose] def reading (query : saved.FaceQuery index outer inner) : saved.QueryAt query.position outer inner := query.2

end FaceQuery

/-- At radial one and reversed source clock, the actual fan point is the inverse original square side.

The original reciprocal-radial outer law removes only the unit scale.
Reversal of the source-side clock retains the same directed square edge
point before inversion.
-/
theorem fan_outer (saved : LinearCharts curve degree) (side : Fin 4) (time : UnitParameter) :
    saved.fanPoint side ⟨1, by decide, by decide⟩
      ⟨1 - time.val, Order.Arithmetic.sub_nonneg_direct time.property.2,
        (Order.Arithmetic.sub_le_sub_left_direct time.property.1 1).trans_eq (by ring1)⟩ =
      (Box.Square.edgePoint saved.radius side time.val)⁻¹ :=
  (ReciprocalRadial.outer _ _ _).trans
    (congrArg (fun point : Canonical => point⁻¹)
      ((ReciprocalRadial.source_eq_line _ _ _).trans (Affine.Segment.line_reverse _ _ time.val)))

/-- The actual finite face selection, its saved terminal and original reciprocal boundary-image cache.

The fan side is the original sphere occurrence at radial one. Its saved
BoundaryImages contains the actual inverse and paired images. Both actual
channel comparisons are retained beside it before requests; no separate
fan inverse is constructed to prove the contact with this finite terminal.
-/
@[expose] def OuterQuery (saved : LinearCharts curve degree) (side : Fin 4) (time : UnitParameter) : Type 1 :=
  (selected : Box.Square.InsideSelection saved.radius (Box.Square.edgePoint saved.radius side time.val)) ×
  (finite : saved.FiniteQuery selected.1
    ⟨selected.2.val.1, selected.2.property.1, selected.2.property.2.1⟩
    ⟨selected.2.val.2, selected.2.property.2.2.1, selected.2.property.2.2.2.1⟩) ×
  ((boundary : ComponentCoordinates.BoundaryImages saved.charts saved.component saved.data saved.collar side
    finite.input finite.terminal) ×
    (NamedEquivalent boundary.inverseData.images.names.image.1.name finite.terminal.image.1.name ×
      NamedEquivalent boundary.inverseData.images.names.image.2.name finite.terminal.image.2.name))

/-- Prepare the actual same-terminal outer contact with its reciprocal infinity image.

The existing square selector runs once at the original edge point. Its
actual finite query supplies the terminal and original input to BoundaryImages;
that operation derives its own source floor and retains one reciprocal
inverse and paired image before any comparison request.
-/
def prepareOuter (saved : LinearCharts curve degree) (side : Fin 4) (time : UnitParameter) :
    saved.OuterQuery side time :=
  let selected := Box.Square.locateInside saved.radius saved.radius_positive
    (Box.Square.edgePoint saved.radius side time.val)
    (Box.Square.edgePoint_inside saved.radius_positive.le side time.property)
  let outer : UnitParameter := ⟨selected.2.val.1, selected.2.property.1, selected.2.property.2.1⟩
  let inner : UnitParameter := ⟨selected.2.val.2, selected.2.property.2.2.1, selected.2.property.2.2.2.1⟩
  let finite := saved.prepareFinite selected.1 outer inner
  let boundary : ComponentCoordinates.BoundarySource saved.collar.val side finite.input :=
    ⟨fun _ => time, fun stage => (finite.input_sample stage).trans
      (finite.point_eq.trans (selected.2.property.2.2.2.2.trans
        (congrArg (fun radius : Rational => Box.Square.edgePoint radius side time.val) saved.radius_eq)))⟩
  let images := saved.charts.prepareBoundaryImages saved.component saved.data saved.collar side
    finite.input finite.terminal boundary
  let comparisons := images.image_equivalent degree
  ⟨selected, finite, ⟨images, comparisons⟩⟩

namespace OuterQuery

variable {saved : LinearCharts curve degree} {side : Fin 4} {time : UnitParameter}

/-- Read the actual original square-face and clock selection. -/
@[expose] def selected (query : saved.OuterQuery side time) :
    Box.Square.InsideSelection saved.radius (Box.Square.edgePoint saved.radius side time.val) :=
  query.1

/-- Read the same actual finite terminal query. -/
@[expose] def finite (query : saved.OuterQuery side time) :
    saved.FiniteQuery query.selected.1
      ⟨query.selected.2.val.1, query.selected.2.property.1, query.selected.2.property.2.1⟩
      ⟨query.selected.2.val.2, query.selected.2.property.2.2.1, query.selected.2.property.2.2.2.1⟩ :=
  query.2.1

/-- Read the same supplied-terminal boundary and reciprocal-image preparation. -/
@[expose] def boundary (query : saved.OuterQuery side time) :
    ComponentCoordinates.BoundaryImages saved.charts saved.component saved.data saved.collar side
      query.finite.input query.finite.terminal :=
  query.2.2.1

/-- Read both saved fan-image channel comparisons with the same supplied finite terminal on the outer seam. -/
@[expose] def equivalent (query : saved.OuterQuery side time) :
    NamedEquivalent query.boundary.inverseData.images.names.image.1.name query.finite.terminal.image.1.name ×
      NamedEquivalent query.boundary.inverseData.images.names.image.2.name query.finite.terminal.image.2.name :=
  query.2.2.2

/-- Read the actual retained reciprocal input on this original fan occurrence. -/
@[expose] def fanInput (query : saved.OuterQuery side time) : GeometricApproximation :=
  query.boundary.inverseData.reciprocal

/-- Read the actual saved original fan inverse, with no second inverse construction. -/
@[expose] def fanInverse (query : saved.OuterQuery side time) := query.boundary.inverseData.inverse.inverse

/-- Read the original paired image values belonging to that same fan inverse. -/
@[expose] def fanImages (query : saved.OuterQuery side time) := query.boundary.inverseData.images

/-- The retained reciprocal input reads the same original fan point at its outer edge clocks.

The actual BoundaryImages reciprocal identity reads the saved finite
input first. Its retained square selection supplies the original side
point; no equality of independently prepared inverse records is asserted.
-/
theorem fan_input_sample (query : saved.OuterQuery side time) (stage : Nat) :
    query.fanInput.sample stage = saved.fanPoint side ⟨1, by decide, by decide⟩
      ⟨1 - time.val, Order.Arithmetic.sub_nonneg_direct time.property.2,
        (Order.Arithmetic.sub_le_sub_left_direct time.property.1 1).trans_eq (by ring1)⟩ := by
  have reciprocal := (congrArg (fun input : GeometricApproximation => input.sample stage)
    query.boundary.inverseData.reciprocal_eq).trans
      (query.finite.input.reciprocal_sample_inv query.boundary.inverseData.sourceApart stage)
  have finiteRead : query.finite.input.sample stage = Box.Square.edgePoint saved.radius side time.val :=
    (query.finite.input_sample stage).trans
      (query.finite.point_eq.trans query.selected.2.property.2.2.2.2)
  exact reciprocal.trans ((congrArg (fun point : Canonical => point⁻¹) finiteRead).trans
    (saved.fan_outer side time).symm)

end OuterQuery

namespace PointQuery

/-- The two original unit clocks retained by an actual finite-square selection. -/
@[expose] def finiteClocks {radius : Rational} {point : Canonical}
    (selected : Box.Square.InsideSelection radius point) : UnitParameter × UnitParameter :=
  (⟨selected.2.val.1, selected.2.property.1, selected.2.property.2.1⟩,
    ⟨selected.2.val.2, selected.2.property.2.2.1, selected.2.property.2.2.2.1⟩)

/-- The original radial clock and reversed source-edge clock of an exterior selection. -/
@[expose] def fanClocks {radius : Rational} {point : Canonical}
    (selected : Box.Square.ExteriorSelection radius point) : UnitParameter × UnitParameter :=
  (⟨selected.2.val.1, selected.2.property.1.le, selected.2.property.2.1⟩,
    ⟨1 - selected.2.val.2,
      Order.Arithmetic.sub_nonneg_direct selected.2.property.2.2.2.1,
      (Order.Arithmetic.sub_le_sub_left_direct selected.2.property.2.2.1 1).trans_eq (by ring1)⟩)

/-- The exact pointwise reading property of one supplied geometric input program. -/
@[expose] def InputProperty (point : Canonical) (input : GeometricApproximation) : Prop :=
  ∀ stage, input.sample stage = point

/-- The actual finite query and scalar point readback at its selected original clocks. -/
@[expose] def FiniteReading (saved : LinearCharts curve degree) (point : Canonical)
    (selected : Box.Square.InsideSelection saved.radius point) : Type 1 :=
  {query : saved.FiniteQuery selected.1 (finiteClocks selected).1 (finiteClocks selected).2 //
    query.point = point}

/-- One original square selector and its same retained finite query. -/
@[expose] def FiniteBranch (saved : LinearCharts curve degree) (point : Canonical) : Type 1 :=
  (selected : Box.Square.InsideSelection saved.radius point) × FiniteReading saved point selected

/-- The actual fan query and reciprocal point readback at its original selected clocks. -/
@[expose] def FanReading (saved : LinearCharts curve degree) (point : Canonical)
    (selected : Box.Square.ExteriorSelection saved.radius point) : Type 1 :=
  {query : saved.FanQuery selected.1 (fanClocks selected).1 (fanClocks selected).2 // query.point = point⁻¹}

/-- Read the actual terminal-input reciprocal program already retained by one affine image. -/
@[expose] def imageInput {saved : LinearCharts curve degree} {side : Fin 4} {outer inner : UnitParameter}
    {query : saved.FanQuery side outer inner} (image : query.AffineImage) : GeometricApproximation :=
  image.images.samples.reciprocal

/-- The same actual affine image with its retained original finite-y input readings. -/
@[expose] def FanImageReading {saved : LinearCharts curve degree} (point : Canonical)
    {side : Fin 4} {outer inner : UnitParameter} (query : saved.FanQuery side outer inner) : Type 1 :=
  {image : query.AffineImage // InputProperty point (imageInput image)}

/-- One original exterior selector, fan query and actual affine-image result. -/
@[expose] def FanBranch (saved : LinearCharts curve degree) (point : Canonical) : Type 1 :=
  (selected : Box.Square.ExteriorSelection saved.radius point) ×
    (query : FanReading saved point selected) × FanImageReading point query.val

namespace FiniteBranch

variable {saved : LinearCharts curve degree} {point : Canonical}

/-- Read the same geometric input stored in the actual finite branch. -/
@[expose] def input (branch : FiniteBranch saved point) : GeometricApproximation := branch.2.val.input

/-- The branch's original input reads its retained finite y coordinate at every stage. -/
theorem input_property (branch : FiniteBranch saved point) : InputProperty point branch.input :=
  fun stage => (branch.2.val.input_sample stage).trans branch.2.property

/-- Read the original finite terminal with its same saved data, center, exponent and actual input. -/
@[expose] def terminal (branch : FiniteBranch saved point) :
    Progressive.Terminal saved.data saved.data.point sheets branch.input := branch.2.val.terminal

end FiniteBranch

namespace FanBranch

variable {saved : LinearCharts curve degree} {point : Canonical}

/-- Read the same actual reciprocal input stored in the retained fan-image samples. -/
@[expose] def input (branch : FanBranch saved point) : GeometricApproximation := imageInput branch.2.2.val

/-- The retained original reciprocal-input readings are the same finite y coordinate. -/
theorem input_property (branch : FanBranch saved point) : InputProperty point branch.input := branch.2.2.property

/-- Read the original fan-image terminal on its same retained reciprocal input. -/
@[expose] def terminal (branch : FanBranch saved point) :
    Progressive.Terminal saved.data saved.data.point sheets branch.input := branch.2.2.val.images.samples.terminal

end FanBranch

end PointQuery

namespace FanQuery

/-- The exact zero-apex outcome returned by the original affine-image preparation. -/
private def ApexOutcome {saved : LinearCharts curve degree} {side : Fin 4} {outer inner : UnitParameter}
    (query : saved.FanQuery side outer inner) : Type :=
  {_value : Unit // query.point = 0} ×
    NamedEquivalent (CoherentNamed.ofApproximation query.inverse.unit.toApproximation).name
      (saved.charts.origin saved.component).value.name

/-- Read the actual nonzero affine-image outcome of the supplied fan query.

The original preparation runs once on the supplied query value. Only its
scalar sum tag is proved right; Core's existing getRight then returns the
original image without eliminating False into its large dependent type.
-/
def nonzeroImage {saved : LinearCharts curve degree} {side : Fin 4} {outer inner : UnitParameter}
    (query : saved.FanQuery side outer inner) (nonzero : query.point ≠ 0) : query.AffineImage :=
  let outcome : Sum (ApexOutcome query) query.AffineImage := FanQuery.prepareAffine query
  have inRight : outcome.isRight = true :=
    Sum.rec (motive := fun value : Sum (ApexOutcome query) query.AffineImage => value.isRight = true)
      (fun (apex : ApexOutcome query) => False.elim (C := false = true) (nonzero apex.1.property))
      (fun (_image : query.AffineImage) => rfl) outcome
  outcome.getRight inRight

end FanQuery

namespace PointQuery

/-- Prepare the actual finite branch from the supplied original closed-square decision. -/
private def prepareFiniteBranch (saved : LinearCharts curve degree) (point : Canonical)
    (inside : (Box.symmetric saved.radius saved.radius_positive.le).Contains point) : FiniteBranch saved point :=
  let selected := Box.Square.locateInside saved.radius saved.radius_positive point inside
  let clocks := finiteClocks selected
  let query := saved.prepareFinite selected.1 clocks.1 clocks.2
  have pointRead : query.point = point := query.point_eq.trans selected.2.property.2.2.2.2
  ⟨selected, ⟨query, pointRead⟩⟩

/-- Prepare the actual exterior branch from the same original square exclusion.

The original scalar inverse-involution proof is formed before any query or
image owners. It is later applied to the readings of the actual retained
input and reciprocal programs, without unfolding their parent preparations.
-/
private def prepareFanBranch (saved : LinearCharts curve degree) (point : Canonical)
    (outside : ¬ (Box.symmetric saved.radius saved.radius_positive.le).StrictContains point) : FanBranch saved point :=
  have sourceNonzero : point ≠ 0 := Box.Square.exterior_ne_zero saved.radius_positive outside
  have inverseTwice : (point⁻¹)⁻¹ = point := Gaussian.Basic.Canonical.inv_inv_nonzero point sourceNonzero
  let scalarRead : (reading output : Canonical) → reading = point⁻¹ → output = 1 / reading → output = point :=
    fun _ _ inputRead reciprocalRead =>
      (reciprocalRead.trans (Gaussian.Basic.one_mul _)).trans
        ((congrArg (fun value : Canonical => value⁻¹) inputRead).trans inverseTwice)
  let selected := Box.Square.locateExterior saved.radius saved.radius_positive point outside
  let clocks := fanClocks selected
  let query := saved.prepareFan selected.1 clocks.1 clocks.2
  let input : GeometricApproximation := query.input
  have pointRead : query.point = point⁻¹ :=
    query.point_eq.trans (Box.Square.ExteriorSelection.reciprocal_read saved.radius_positive outside selected)
  have inputSamples : InputProperty point⁻¹ input := fun stage => (query.input_sample stage).trans pointRead
  have nonzero : query.point ≠ 0 := fun zero =>
    (Gaussian.Field.inv_ne_zero_direct sourceNonzero) (pointRead.symm.trans zero)
  let image : query.AffineImage := FanQuery.nonzeroImage query nonzero
  let reciprocal : GeometricApproximation := imageInput image
  have reciprocalSamples : ∀ stage, reciprocal.sample stage = 1 / input.sample stage :=
    fun stage => image.images.samples.reciprocal_sample stage
  have readings : InputProperty point reciprocal := fun stage =>
    scalarRead (input.sample stage) (reciprocal.sample stage) (inputSamples stage) (reciprocalSamples stage)
  ⟨selected, ⟨query, pointRead⟩, ⟨image, readings⟩⟩

end PointQuery

/-- One actual square or reciprocal-fan query covering the supplied finite y coordinate.

Both branches are exact type views of the original selector, saved query
and retained image data. Their named field types preserve the original
clocks, scalar readbacks and actual terminal input without new records.
-/
@[expose] def PointQuery (saved : LinearCharts curve degree) (point : Canonical) : Type 1 :=
  Sum (PointQuery.FiniteBranch saved point) (PointQuery.FanBranch saved point)

/-- Select and prepare an actual retained chart query for any rational finite y coordinate.

The original closed-square decision chooses one original branch. Its
selector and actual query run once, preserving corner ties, the reversed
fan clock, and all supplied image and terminal caches.
-/
def preparePoint (saved : LinearCharts curve degree) (point : Canonical) : saved.PointQuery point :=
  if inside : (Box.symmetric saved.radius saved.radius_positive.le).Contains point then
    Sum.inl (PointQuery.prepareFiniteBranch saved point inside)
  else
    Sum.inr (PointQuery.prepareFanBranch saved point (fun strict => inside strict.contains))

namespace PointQuery

variable {saved : LinearCharts curve degree} {point : Canonical}

/-- Read the actual original terminal input through the nondependent branch eliminator. -/
@[expose] def input (query : saved.PointQuery point) : GeometricApproximation :=
  Sum.elim (α := FiniteBranch saved point) (β := FanBranch saved point) (γ := GeometricApproximation)
    (fun (branch : FiniteBranch saved point) => FiniteBranch.input branch)
    (fun (branch : FanBranch saved point) => FanBranch.input branch) query

/-- Every reading of the selected original terminal input is the supplied finite y coordinate. -/
theorem input_sample (query : saved.PointQuery point) (stage : Nat) : query.input.sample stage = point :=
  (Sum.rec (motive := fun actual : saved.PointQuery point => InputProperty point (input actual))
    (fun (branch : FiniteBranch saved point) => FiniteBranch.input_property branch)
    (fun (branch : FanBranch saved point) => FanBranch.input_property branch) query) stage

/-- Read the original terminal with its same saved data and actual selected input.

The dependent eliminator specializes the actual input reader at a known
branch. Each branch returns its original terminal; no input, owner or
terminal is cast to a separately reconstructed equivalent value.
-/
@[expose] def terminal (query : saved.PointQuery point) :
    Progressive.Terminal saved.data saved.data.point sheets query.input :=
  Sum.rec (motive := fun actual : saved.PointQuery point =>
      Progressive.Terminal saved.data saved.data.point sheets (input actual))
    (fun (branch : FiniteBranch saved point) => FiniteBranch.terminal branch)
    (fun (branch : FanBranch saved point) => FanBranch.terminal branch) query

/-- Read the same affine x-output program from the retained selected terminal. -/
@[expose] def geometric (query : saved.PointQuery point) : GeometricApproximation := query.terminal.geometric

/-- An actual affine curve point has its x coordinate in every selected terminal reading.

The stored input already reads the supplied y coordinate. The original
terminal law transports its scalar power through the same saved linear
inverse, using the displayed physical curve equation and original root.
-/
theorem geometric_sample_of_equation (query : saved.PointQuery point) (x : Canonical)
    (equation : curve.polynomial.eval x = point ^ sheets) (stage : Nat) :
    query.geometric.sample stage = x :=
  Progressive.Terminal.geometric_sample_of_equation
    (polynomial := curve.polynomial) (data := saved.data) (center := saved.data.point) (exponent := sheets)
    query.input query.terminal saved.data.root x point stage (query.input_sample stage) equation

end PointQuery

/-- Both actual clock coordinates have one uniform squared spatial bound on every saved fan face.

The original side source has quadrance at least the saved radius squared.
Its boundary and corner bounds supply the same finite upper bound for the
source and side displacement. The resulting constant is sixteen divided
by that radius squared; no positive radial clock is required.
-/
theorem fanPoint_quadrance_bound (saved : LinearCharts curve degree) (side : Fin 4)
    (outer inner otherOuter otherInner : UnitParameter) :
    Gaussian.Norm.Basic.normSq (saved.fanPoint side outer inner - saved.fanPoint side otherOuter otherInner) ≤
      (16 / saved.radius ^ 2) * Gaussian.Norm.Basic.normSq
        ((⟨outer.val, inner.val⟩ : Canonical) - ⟨otherOuter.val, otherInner.val⟩) := by
  let radius := saved.radius
  let first := Box.Square.corner radius (Box.Square.edge side).finish
  let last := Box.Square.corner radius (Box.Square.edge side).start
  have positive : 0 < radius := saved.radius_positive
  have squarePositive : 0 < radius ^ 2 := Order.Arithmetic.pow_pos_direct positive 2
  have sourceBounds (time : UnitParameter) :
      radius ^ 2 ≤ Gaussian.Norm.Basic.normSq (ReciprocalRadial.source first last time.val) ∧
        Gaussian.Norm.Basic.normSq (ReciprocalRadial.source first last time.val) ≤ 2 * radius ^ 2 :=
    Box.Square.fanSource_norm_bounds radius positive side time.val time.property
  have firstBound : Gaussian.Norm.Basic.normSq first ≤ 2 * radius ^ 2 :=
    (Box.Square.Symmetric.Norm.symmetric_boundary_norm_bounds positive.le
      (Box.Square.corner_onBoundary radius positive.le (Box.Square.edge side).finish)).2
  have lastBound : Gaussian.Norm.Basic.normSq last ≤ 2 * radius ^ 2 :=
    (Box.Square.Symmetric.Norm.symmetric_boundary_norm_bounds positive.le
      (Box.Square.corner_onBoundary radius positive.le (Box.Square.edge side).start)).2
  have sideBound : Gaussian.Norm.Basic.normSq (last - first) ≤ 8 * radius ^ 2 :=
    (Gaussian.Norm.Bounds.normSq_sub_le_two last first).trans
      ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct lastBound firstBound)
        (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 2) (by decide))).trans_eq (by ring1))
  have upperOrder : 2 * radius ^ 2 ≤ 8 * radius ^ 2 :=
    Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 2) (n := 8) (by decide)) squarePositive.le
  have original := ReciprocalRadial.point_quadrance_bound first last
    (⟨outer.val, inner.val⟩ : Canonical) (⟨otherOuter.val, otherInner.val⟩ : Canonical)
    (radius ^ 2) (8 * radius ^ 2) squarePositive otherOuter.property
    (sourceBounds inner).1 (sourceBounds otherInner).1 ((sourceBounds otherInner).2.trans upperOrder) sideBound
  have coefficient : 2 * (8 * radius ^ 2) / (radius ^ 2 * radius ^ 2) = 16 / radius ^ 2 :=
    (congrArg (fun numerator : Rational => numerator / (radius ^ 2 * radius ^ 2))
      (show 2 * (8 * radius ^ 2) = radius ^ 2 * 16 by ring1)).trans
        (Fraction.Field.mul_div_mul_left_direct (radius ^ 2) 16 (radius ^ 2) squarePositive.ne')
  exact original.trans_eq (congrArg (fun factor : Rational => factor * Gaussian.Norm.Basic.normSq
    ((⟨outer.val, inner.val⟩ : Canonical) - ⟨otherOuter.val, otherInner.val⟩)) coefficient)

section FanJets

open Purelib.Calculus.Jet.Multivariable.First.Basic (MultivariableFirstJet)

/-- Compute the original finite joint jet on the same saved fan face and its two actual clocks.

The original reciprocal-radial jet receives the saved radius and same
reversed side endpoints as values. Its value and both partial columns are
one retained original multivariable jet, not a different surface model.
-/
def fanJet (saved : LinearCharts curve degree) (side : Fin 4) (outer inner : UnitParameter) :
    MultivariableFirstJet :=
  ReciprocalRadial.pointJet (Box.Square.corner saved.radius (Box.Square.edge side).finish)
    (Box.Square.corner saved.radius (Box.Square.edge side).start) ⟨outer.val, inner.val⟩

/-- The actual saved fan jet reads the same original fan point. -/
theorem fanJet_value (saved : LinearCharts curve degree) (side : Fin 4) (outer inner : UnitParameter) :
    (saved.fanJet side outer inner).value = saved.fanPoint side outer inner :=
  ReciprocalRadial.pointJet_value _ _ _

/-- The original positive square supplies the actual fan source's nonzero condition. -/
private theorem fanJet_source_nonzero (saved : LinearCharts curve degree) (side : Fin 4) (inner : UnitParameter) :
    ReciprocalRadial.source (Box.Square.corner saved.radius (Box.Square.edge side).finish)
      (Box.Square.corner saved.radius (Box.Square.edge side).start) inner.val ≠ 0 := by
  have positive := (Order.Arithmetic.pow_pos_direct saved.radius_positive 2).trans_le
    (Box.Square.fanSource_norm_bounds saved.radius saved.radius_positive side inner.val inner.property).1
  intro zero
  exact positive.2 ((congrArg Gaussian.Norm.Basic.normSq zero).trans Gaussian.Norm.Basic.normSq_zero).le

/-- The actual joint fan jet has its original positive-orientation determinant formula.

The source belongs to the same original square boundary. Its clockwise
endpoint determinant changes the reciprocal sign, giving twice the radial
clock times the saved radius squared divided by the source quadrance square.
-/
theorem fanJet_jacobian (saved : LinearCharts curve degree) (side : Fin 4) (outer inner : UnitParameter) :
    (saved.fanJet side outer inner).jacobian.determinant =
      (2 * outer.val * saved.radius ^ 2) /
        (Gaussian.Norm.Basic.normSq (ReciprocalRadial.source
          (Box.Square.corner saved.radius (Box.Square.edge side).finish)
          (Box.Square.corner saved.radius (Box.Square.edge side).start) inner.val)) ^ 2 := by
  have actual := ReciprocalRadial.pointJet_jacobian
    (Box.Square.corner saved.radius (Box.Square.edge side).finish)
    (Box.Square.corner saved.radius (Box.Square.edge side).start) (⟨outer.val, inner.val⟩ : Canonical)
    (saved.fanJet_source_nonzero side inner)
  have numerator : -outer.val * Triangle.determinant 0
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)
      (Box.Square.corner saved.radius (Box.Square.edge side).start) = 2 * outer.val * saved.radius ^ 2 :=
    (congrArg (fun value : Rational => -outer.val * value) (Box.Square.fanSide_determinant saved.radius side)).trans
      (by ring1)
  exact actual.trans (congrArg (fun value : Rational => value /
    (Gaussian.Norm.Basic.normSq (ReciprocalRadial.source
      (Box.Square.corner saved.radius (Box.Square.edge side).finish)
      (Box.Square.corner saved.radius (Box.Square.edge side).start) inner.val)) ^ 2) numerator)

/-- Every positive radial clock gives a strictly positive determinant of the same actual finite fan jet.

The positivity is derived from the original saved radius, source separation
and positive radial clock. Its nonzero consequence can certify this actual
matrix in the existing invertible-matrix owner without any topology premise.
-/
theorem fanJet_jacobian_positive (saved : LinearCharts curve degree) (side : Fin 4) (outer inner : UnitParameter)
    (radialPositive : 0 < outer.val) : 0 < (saved.fanJet side outer inner).jacobian.determinant := by
  have numerator := Order.Arithmetic.mul_pos_direct
    (Order.Arithmetic.mul_pos_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide)) radialPositive)
    (Order.Arithmetic.pow_pos_direct saved.radius_positive 2)
  have denominator := Order.Arithmetic.pow_pos_direct
    (Gaussian.Norm.Basic.normSq_pos (saved.fanJet_source_nonzero side inner)) 2
  exact (Fraction.Order.Field.div_pos_direct numerator denominator).trans_eq
    (saved.fanJet_jacobian side outer inner).symm

/-- At the actual zero radial clock the same fan coefficient matrix has zero determinant.

Tangential motion collapses at this parameter apex. The statement does not
claim positive rank there or replace the original local inverse chart.
-/
theorem fanJet_jacobian_apex (saved : LinearCharts curve degree) (side : Fin 4) (inner : UnitParameter) :
    (saved.fanJet side ⟨0, by decide, by decide⟩ inner).jacobian.determinant = 0 :=
  (saved.fanJet_jacobian side ⟨0, by decide, by decide⟩ inner).trans
    ((congrArg (fun numerator : Rational => numerator /
      (Gaussian.Norm.Basic.normSq (ReciprocalRadial.source
        (Box.Square.corner saved.radius (Box.Square.edge side).finish)
        (Box.Square.corner saved.radius (Box.Square.edge side).start) inner.val)) ^ 2)
      (show 2 * (0 : Rational) * saved.radius ^ 2 = 0 by ring1)).trans (Fraction.Field.zero_div_direct _))

end FanJets

end LinearCharts

end Purelib.Curves.Superelliptic.Charts.Infinity

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (Progressive)
open Purelib.Curves.Superelliptic.Charts.Infinity
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Data.List
open Purelib.Polynomial.Approximation.Gaussian

variable {sheets : Nat} {curve : Curve sheets} {one : curve.polynomial.natDegree = 1}

namespace FiniteRay

/-- An actual scaled original sheet stream and its retained global linear terminal.

This exact pair uses the existing geometric input and Terminal owners.
The scalar time law keeps the original varying sheet samples; it does not
replace them by a constant or a completed root value.
-/
@[expose] def Point (saved : LinearCharts curve one) (unit : GeometricApproximation) (time : Rational) : Type 1 :=
  (input : {value : GeometricApproximation //
    ∀ stage, value.sample stage = Gaussian.Cast.Path.ofCoordinate time * unit.sample stage}) ×
    Progressive.Terminal saved.data saved.data.point sheets input.val

/-- Construct one actual point from the supplied cached sheet stream without preparing another root. -/
def preparePoint (saved : LinearCharts curve one) (unit : GeometricApproximation) (time : Rational) :
    Point saved unit time :=
  let coefficient := GeometricApproximation.exact (Gaussian.Cast.Path.ofCoordinate time)
  let input := coefficient.mul unit
  let terminal := Progressive.Terminal.ofInput saved.data saved.data.point sheets input
  ⟨⟨input, fun stage => GeometricApproximation.mul_sample coefficient unit stage⟩, terminal⟩

namespace Point

variable {saved : LinearCharts curve one} {unit : GeometricApproximation} {time : Rational}

/-- Read the actual retained y input of the same finite ray point. -/
@[expose] def input (point : Point saved unit time) : GeometricApproximation := point.1.val

/-- Read its original terminal on that exact input value. -/
@[expose] def terminal (point : Point saved unit time) :
    Progressive.Terminal saved.data saved.data.point sheets point.input := point.2

/-- Read the same complete finite-ray input and its original retained terminal. -/
@[expose] def query (point : Point saved unit time) :
    (input : GeometricApproximation) × Progressive.Terminal saved.data saved.data.point sheets input :=
  ⟨point.input, point.terminal⟩

/-- Equality of complete finite-ray points preserves the same query after clock transport. -/
theorem query_of_heq {firstTime lastTime : Rational}
    (first : Point saved unit firstTime) (last : Point saved unit lastTime)
    (clock : firstTime = lastTime) (same : HEq first last) : first.query = last.query := by
  cases clock
  exact congrArg (fun point : Point saved unit firstTime => point.query) (eq_of_heq same)

/-- Every original y observation uses the same actual unit-root sample at that stage. -/
theorem input_sample (point : Point saved unit time) (stage : Nat) :
    point.input.sample stage = Gaussian.Cast.Path.ofCoordinate time * unit.sample stage := point.1.property stage

/-- The actual x program is the original global affine inverse of that same sampled y power. -/
theorem x_sample (point : Point saved unit time) (stage : Nat) :
    point.terminal.geometric.sample stage = saved.data.inverseAt saved.data.point
      ((Gaussian.Cast.Path.ofCoordinate time * unit.sample stage) ^ sheets) :=
  (Progressive.Terminal.geometric_sample_input point.input point.terminal stage).trans
    (congrArg (fun value : Canonical => saved.data.inverseAt saved.data.point (value ^ sheets))
      (point.input_sample stage))

/-- The exact true-y increment retains both independent original unit-root observations. -/
theorem input_increment {firstTime lastTime : Rational} (first : Point saved unit firstTime)
    (last : Point saved unit lastTime) (firstStage lastStage : Nat) :
    last.input.sample lastStage - first.input.sample firstStage =
      Gaussian.Cast.Path.ofCoordinate lastTime * unit.sample lastStage -
        Gaussian.Cast.Path.ofCoordinate firstTime * unit.sample firstStage :=
  congrArg₂ (fun output base : Canonical => output - base)
    (last.input_sample lastStage) (first.input_sample firstStage)

/-- At a shared observation stage the complete original ray increment factors by its actual scalar clock. -/
theorem input_increment_same {firstTime lastTime : Rational} (first : Point saved unit firstTime)
    (last : Point saved unit lastTime) (stage : Nat) :
    last.input.sample stage - first.input.sample stage =
      Gaussian.Cast.Path.ofCoordinate (lastTime - firstTime) * unit.sample stage := by
  refine (input_increment first last stage stage).trans ?_
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re,
      Gaussian.Cast.ofCoordinate_im] <;> ring1

/-- The actual input name agrees with the scalar multiple of the same retained unit-root name. -/
def input_named (point : Point saved unit time) :
    NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate time))
        (CoherentNamed.ofApproximation unit.toApproximation)).name point.input.toApproximation.toNamed := by
  let coefficient := GeometricApproximation.exact (Gaussian.Cast.Path.ofCoordinate time)
  have exactCoefficient := Evaluation.Geometric.exact_equivalent (Gaussian.Cast.Path.ofCoordinate time)
  have arithmetic := Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
    coefficient.toApproximation unit.toApproximation point.input.toApproximation
    (fun stage => point.input_sample stage)
  exact (Congruence.coherentMul_respects
    (CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate time))
    (CoherentNamed.ofApproximation coefficient.toApproximation)
    (CoherentNamed.ofApproximation unit.toApproximation) (CoherentNamed.ofApproximation unit.toApproximation)
    exactCoefficient (NamedEquivalent.refl _)).trans arithmetic

/-- The original retained unit equation identifies the complete ray power program with its actual clock power. -/
def power_named (point : Point saved unit time)
    (unitPower : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation unit.toApproximation) sheets 1) :
    NamedEquivalent point.terminal.power.toApproximation.toNamed
      (CoherentNamed.Coherence.exact ((Gaussian.Cast.Path.ofCoordinate time) ^ sheets)).name := by
  let coefficient := CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate time)
  let original := CoherentNamed.ofApproximation unit.toApproximation
  let product := CoherentNamed.mul coefficient original
  let input := CoherentNamed.ofApproximation point.input.toApproximation
  let power := CoherentNamed.Coherence.exact ((Gaussian.Cast.Path.ofCoordinate time) ^ sheets)
  have actual := Power.namedPower_respects input product (point.input_named).symm sheets
  have factors := Power.namedPower_mul coefficient original sheets
  have constants := Congruence.coherentMul_respects (Power.namedPower coefficient sheets) power
    (Power.namedPower original sheets) (CoherentNamed.Coherence.exact 1)
    (Power.namedPower_exact_equivalent (Gaussian.Cast.Path.ofCoordinate time) sheets) unitPower
  exact point.terminal.power_equivalent.trans
    (actual.trans (factors.trans (constants.trans (Mul.coherentMul_one_right power))))

/-- The complete actual x name lies on the original positive base ray with its mth-power clock.

The comparison uses the cached terminal power and the same unit equation.
The original affine inverse and polynomial evaluation identify the exact
base reading; no second terminal or root output is prepared.
-/
def x_named (point : Point saved unit time)
    (unitPower : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation unit.toApproximation) sheets 1) :
    NamedEquivalent point.terminal.image.1.name
      (CoherentNamed.Coherence.exact (saved.data.inverseAt saved.data.point
        ((Gaussian.Cast.Path.ofCoordinate time) ^ sheets))).name := by
  let target := (Gaussian.Cast.Path.ofCoordinate time) ^ sheets
  let x := saved.data.inverseAt saved.data.point target
  have evaluated := (Evaluation.Horner.polynomialEval_exact curve.polynomial x).transport rfl
    (congrArg (fun value : Canonical => (CoherentNamed.Coherence.exact value).name)
      (saved.data.eval_inverseAt saved.data.point saved.data.root target))
  have equation := evaluated.trans (point.power_named unitPower).symm
  exact point.terminal.equivalent_of_equation saved.data.root (CoherentNamed.Coherence.exact x)
    (GeometricApproximation.exact x) (Evaluation.Geometric.exact_equivalent x) equation

end Point

/-- Retain the true finite-branch point without multiplying a zero clock into a new root program. -/
def prepareOrigin (saved : LinearCharts curve one) (unit : GeometricApproximation) : Point saved unit 0 :=
  let input := GeometricApproximation.exact 0
  let terminal := Progressive.Terminal.ofInput saved.data saved.data.point sheets input
  ⟨⟨input, fun stage => (Gaussian.Basic.zero_mul (unit.sample stage)).symm⟩, terminal⟩

/-- The original finite-branch factory retains its complete supplied zero input value. -/
theorem prepareOrigin_input (saved : LinearCharts curve one) (unit : GeometricApproximation) :
    (prepareOrigin saved unit).input = GeometricApproximation.exact 0 := by
  rfl

/-- Retain the SAME actual endpoint sheet program, without constructing a multiply-by-one copy. -/
def prepareTarget (saved : LinearCharts curve one) (unit : GeometricApproximation) : Point saved unit 1 :=
  let terminal := Progressive.Terminal.ofInput saved.data saved.data.point sheets unit
  ⟨⟨unit, fun stage => (Gaussian.Basic.one_mul (unit.sample stage)).symm⟩, terminal⟩

/-- The original unit-endpoint factory retains the complete same supplied sheet stream. -/
theorem prepareTarget_input (saved : LinearCharts curve one) (unit : GeometricApproximation) :
    (prepareTarget saved unit).input = unit := by
  rfl

/-- Select one actual ray query, reusing the complete retained endpoint value at either original endpoint. -/
def pointAt (saved : LinearCharts curve one) (unit : GeometricApproximation)
    (first : Point saved unit 0) (last : Point saved unit 1) (time : Rational) : Point saved unit time :=
  if zero : time = 0 then Eq.mpr (congrArg (Point saved unit) zero) first
  else if unitClock : time = 1 then Eq.mpr (congrArg (Point saved unit) unitClock) last
  else preparePoint saved unit time

/-- The original zero endpoint reads the identical retained first query. -/
theorem at_zero (saved : LinearCharts curve one) (unit : GeometricApproximation)
    (first : Point saved unit 0) (last : Point saved unit 1) : pointAt saved unit first last 0 = first := by rfl

/-- The original unit endpoint reads the identical retained terminal query. -/
theorem at_one (saved : LinearCharts curve one) (unit : GeometricApproximation)
    (first : Point saved unit 0) (last : Point saved unit 1) : pointAt saved unit first last 1 = last := by rfl

/-- A scalar zero-clock readback preserves the complete retained first point. -/
theorem at_of_zero (saved : LinearCharts curve one) (unit : GeometricApproximation)
    (first : Point saved unit 0) (last : Point saved unit 1) (time : Rational) (zero : time = 0) :
    HEq (pointAt saved unit first last time) first := by
  cases zero
  exact heq_of_eq (at_zero saved unit first last)

/-- A scalar unit-clock readback preserves the complete retained last point. -/
theorem at_of_one (saved : LinearCharts curve one) (unit : GeometricApproximation)
    (first : Point saved unit 0) (last : Point saved unit 1) (time : Rational) (unitClock : time = 1) :
    HEq (pointAt saved unit first last time) last := by
  cases unitClock
  exact heq_of_eq (at_one saved unit first last)

end FiniteRay

namespace FiniteRay

variable {one : curve.polynomial.natDegree = 1}

/-- Pay one finite residual request on the original retained endpoint power cache.

The comparison selects later observations of the same source input and
terminal power. Its original equation supplies the exact unit target;
no input, terminal, root stream or power cache is prepared again.
-/
def prepareUnitPowerComparison (saved : LinearCharts curve one) (unit : GeometricApproximation)
    (midpoint : Point saved unit 1)
    (equation : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation unit.toApproximation) sheets 1)
    (start : Nat) :
    Equivalence.Comparison midpoint.terminal.power.toApproximation
      (GeometricApproximation.exact 1).toApproximation start 0 (1 / 32) := by
  let power := midpoint.terminal.power
  let reference := GeometricApproximation.exact 1
  have unitClock : Gaussian.Cast.Path.ofCoordinate (1 : Rational) ^ sheets = (1 : Canonical) := by
    change (1 : Canonical) ^ sheets = 1
    exact one_pow sheets
  have named := ((midpoint.power_named equation).transport rfl
    (congrArg (fun value : Canonical => (CoherentNamed.Coherence.exact value).name) unitClock)).trans
      (Evaluation.Geometric.exact_equivalent 1)
  exact (GeometricApproximation.equivalent_of_named power reference named).compare start 0 (1 / 32)
    (Fraction.Order.Field.div_pos_direct (by decide)
      (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)))

/-- The paid comparison controls the same original unit observation at every later source index.

The cached terminal power and original input scalar readback identify the
residual. The returned inequality uses the actual source stage, without
replacing its stream by a tail or another equivalent representative.
-/
theorem unit_power_residual_le (saved : LinearCharts curve one) (unit : GeometricApproximation)
    (midpoint : Point saved unit 1) {start stage : Nat}
    (paid : Equivalence.Comparison midpoint.terminal.power.toApproximation
      (GeometricApproximation.exact 1).toApproximation start 0 (1 / 32))
    (later : paid.leftIndex ≤ stage) :
    Gaussian.Norm.Basic.normSq (unit.sample stage ^ sheets - 1) ≤ (1 / 32 : Rational) := by
  have original : midpoint.terminal.power.sample stage = unit.sample stage ^ sheets :=
    (midpoint.terminal.power_sample stage).trans
      (congrArg (fun value : Canonical => value ^ sheets)
        ((midpoint.input_sample stage).trans (Gaussian.Basic.one_mul (unit.sample stage))))
  have close := paid.close later (Nat.le_refl paid.rightIndex)
  change Gaussian.Norm.Basic.normSq (midpoint.terminal.power.sample stage - 1) < (1 / 32 : Rational) at close
  exact (congrArg (fun value : Canonical => Gaussian.Norm.Basic.normSq (value - 1)) original).symm.trans_le close.le

/-- Derive a positive tail of the same original unit stream from its retained terminal power.

The actual midpoint's power cache is compared with exact one. The existing
apart-tail transport chooses one finite floor; scalar positive-power order
then pays the same original unit observations at that floor. No power,
terminal, root or frame is prepared again.
-/
def prepareUnitTail (saved : LinearCharts curve one) (unit : GeometricApproximation)
    (midpoint : Point saved unit 1)
    (equation : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation unit.toApproximation) sheets 1) :
    GeometricApproximation.ApartTail unit := by
  let power := midpoint.terminal.power
  let reference := GeometricApproximation.exact 1
  have unitClock : Gaussian.Cast.Path.ofCoordinate (1 : Rational) ^ sheets = (1 : Canonical) := by
    change (1 : Canonical) ^ sheets = 1
    exact one_pow sheets
  have named := ((midpoint.power_named equation).transport rfl
    (congrArg (fun value : Canonical => (CoherentNamed.Coherence.exact value).name) unitClock)).trans
      (Evaluation.Geometric.exact_equivalent 1)
  let referenceApart := GeometricApproximation.exactPossibleApart 1 (by decide)
  let paid := GeometricApproximation.ApartTail.ofEquivalent power reference referenceApart
    (GeometricApproximation.equivalent_of_named power reference named)
  let lower := min 1 paid.2.lowerSq
  have positive : 0 < lower := Fraction.Order.Basic.lt_min (by decide) paid.2.positive
  exact GeometricApproximation.ApartTail.ofLower unit paid.1 lower positive (by
    intro index
    let stage := max paid.1 index
    have original : power.sample stage = unit.sample stage ^ sheets :=
      (midpoint.terminal.power_sample stage).trans
        (congrArg (fun value : Canonical => value ^ sheets)
          ((midpoint.input_sample stage).trans (Gaussian.Basic.one_mul (unit.sample stage))))
    have powered : lower ≤ Gaussian.Norm.Basic.normSq (unit.sample stage) ^ sheets :=
      (Fraction.Order.Basic.min_le_right 1 paid.2.lowerSq).trans
        (((power.tail paid.1).sample_lower paid.2 index).trans_eq
          ((congrArg Gaussian.Norm.Basic.normSq original).trans
            (Gaussian.Power.normSq_pow (unit.sample stage) sheets)))
    cases Fraction.Order.Basic.le_total (Gaussian.Norm.Basic.normSq (unit.sample stage)) 1 with
    | inl small =>
        exact powered.trans (Fraction.Power.Order.pow_le_self_of_nonnegative_le_one
          (Gaussian.Norm.Basic.normSq_nonneg _) small
            (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo))
    | inr large => exact (Fraction.Order.Basic.min_le_left 1 paid.2.lowerSq).trans large)

/-- The retained source-square radius and positive unit floor determine one finite overlap scale. -/
@[expose] def overlapScale (saved : LinearCharts curve one) (lower : Rational) : Rational :=
  1 + saved.radius ^ 2 / lower

/-- The actual overlap scale is at least one and pays the same retained source-square quadrance. -/
theorem overlapScale_paid (saved : LinearCharts curve one) (lower : Rational) (positive : 0 < lower) :
    1 ≤ overlapScale saved lower ∧ saved.radius ^ 2 ≤ overlapScale saved lower ^ 2 * lower := by
  let scale := overlapScale saved lower
  have quotientNonnegative : 0 ≤ saved.radius ^ 2 / lower :=
    Fraction.Order.Field.div_nonneg_direct (Order.Arithmetic.sq_nonneg_direct _) positive.le
  have oneLe : 1 ≤ scale := by
    change 1 ≤ 1 + saved.radius ^ 2 / lower
    exact (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Order.Arithmetic.add_le_add_direct (le_refl _) quotientNonnegative)
  have scaleNonnegative : 0 ≤ scale := (by decide : (0 : Rational) ≤ 1).trans oneLe
  have squared : scale ≤ scale ^ 2 :=
    (Fraction.Field.mul_one_direct scale).symm.trans_le
      ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct oneLe scaleNonnegative).trans_eq
        (show scale * scale = scale ^ 2 by ring1))
  have product : scale * lower = lower + saved.radius ^ 2 := by
    calc
      scale * lower = lower + (saved.radius ^ 2 / lower) * lower := by
        change (1 + saved.radius ^ 2 / lower) * lower = _
        ring1
      _ = lower + saved.radius ^ 2 :=
        congrArg (lower + ·) (Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne')
  have first : saved.radius ^ 2 ≤ scale * lower :=
    ((show saved.radius ^ 2 = 0 + saved.radius ^ 2 by ring1).trans_le
      (Order.Arithmetic.add_le_add_direct positive.le (le_refl _))).trans_eq product.symm
  exact ⟨oneLe, first.trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct squared positive.le)⟩

/-- A paid scale sends the reciprocal of the same bounded input into the original inverse box.

The actual input point is scaled once in true y. The original radius
payment bounds its quadrance, and the original reciprocal containment
law retains the saved component, root data and inverse-box owner.
-/
theorem scaled_reciprocal_inside (saved : LinearCharts curve one) (lower scale : Rational)
    (paid : saved.radius ^ 2 ≤ scale ^ 2 * lower) (point : Canonical)
    (bounded : lower ≤ Gaussian.Norm.Basic.normSq point) :
    (saved.charts.inverseBox saved.component saved.data).Contains
      (Gaussian.Cast.Path.ofCoordinate scale * point)⁻¹ := by
  have scaled : scale ^ 2 * lower ≤ Gaussian.Norm.Basic.normSq (Gaussian.Cast.Path.ofCoordinate scale * point) :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct bounded
      (Order.Arithmetic.sq_nonneg_direct scale)).trans_eq
      ((Gaussian.Norm.Basic.normSq_mul _ _).trans
        (congrArg (fun value : Rational => value * Gaussian.Norm.Basic.normSq point)
          ((Gaussian.Norm.Basic.normSq_eq_canonical (Gaussian.Cast.Path.ofCoordinate scale)).trans
            (Gaussian.Cast.ofCoordinate_normSq scale)))).symm
  have quarter : saved.radius ^ 2 / 4 ≤ saved.radius ^ 2 := by
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (by decide : (4 : Rational)⁻¹ ≤ 1) (Order.Arithmetic.sq_nonneg_direct saved.radius)).trans_eq
        (Fraction.Field.mul_one_direct _)
  exact saved.reciprocal_inside_of_norm_lower _ (quarter.trans (paid.trans scaled))

/-- One original unit tail, paid scalar, finite overlap terminal and its single reciprocal cache.

The original unit remains the index. The selected tail and scalar are
retained values, and the actual finite input and terminal are constructed
once from them. Its one reciprocal enters the original saved inverse box.
-/
@[expose] def PaidOverlap (saved : LinearCharts curve one) (unit : GeometricApproximation) : Type 1 :=
  (tail : GeometricApproximation.ApartTail unit) ×
  (scale : {value : Rational // value = overlapScale saved tail.2.lowerSq}) ×
  ((finite : Point saved tail.samples scale.val) ×
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation finite.input.toApproximation).name.process) ×
    (reciprocal : {value : GeometricApproximation // value = finite.input.reciprocal apart ∧
      ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (value.sample stage)}) ×
    Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation reciprocal.val.toApproximation).name.process)

namespace PaidOverlap

variable {saved : LinearCharts curve one} {unit : GeometricApproximation}

/-- Read the certified tail of the SAME original sheet program. -/
@[expose] def tail (paid : PaidOverlap saved unit) : GeometricApproximation.ApartTail unit :=
  paid.1

/-- Read the one retained finite overlap scale. -/
@[expose] def scale (paid : PaidOverlap saved unit) : Rational :=
  paid.2.1.val

/-- The retained overlap scale equals the formula derived from the saved radius and tail floor. -/
theorem scale_eq (paid : PaidOverlap saved unit) :
    paid.scale = overlapScale saved paid.tail.2.lowerSq :=
  paid.2.1.property

/-- Read the complete actual finite overlap input and its original terminal. -/
@[expose] def finite (paid : PaidOverlap saved unit) : Point saved paid.tail.samples paid.scale :=
  paid.2.2.1

/-- Read the retained candidate floor on that SAME finite overlap input. -/
@[expose] def apart (paid : PaidOverlap saved unit) :
    Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation paid.finite.input.toApproximation).name.process :=
  paid.2.2.2.1

/-- Read the single retained reciprocal of the same finite overlap input. -/
@[expose] def reciprocal (paid : PaidOverlap saved unit) : GeometricApproximation :=
  paid.2.2.2.2.1.val

/-- The reciprocal cache was computed from the same retained finite input and floor. -/
theorem reciprocal_eq (paid : PaidOverlap saved unit) :
    paid.reciprocal = paid.finite.input.reciprocal paid.apart :=
  paid.2.2.2.2.1.property.1

/-- Every reciprocal reading belongs to the SAME actual paid inverse box. -/
theorem reciprocal_inside (paid : PaidOverlap saved unit) :
    ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (paid.reciprocal.sample stage) :=
  paid.2.2.2.2.1.property.2

/-- Read the positive floor derived from the retained finite input's actual sample bound. -/
@[expose] def reciprocalApart (paid : PaidOverlap saved unit) :
    Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation paid.reciprocal.toApproximation).name.process :=
  paid.2.2.2.2.2

end PaidOverlap

/-- Pay one actual finite/inverse overlap from the same retained positive input tail.

The supplied tail belongs to the original input stream. Its actual floor
and lower bound select the same overlap scale, finite terminal and single
reciprocal cache; no source power or tail is prepared by this operation.
-/
def preparePaidOverlap (saved : LinearCharts curve one) (unit : GeometricApproximation)
    (tail : GeometricApproximation.ApartTail unit) (scale : Rational)
    (scaleRead : scale = overlapScale saved tail.2.lowerSq) : PaidOverlap saved unit := by
  have paid : 1 ≤ scale ∧ saved.radius ^ 2 ≤ scale ^ 2 * tail.2.lowerSq :=
    Eq.mpr (congrArg (fun value : Rational =>
      1 ≤ value ∧ saved.radius ^ 2 ≤ value ^ 2 * tail.2.lowerSq) scaleRead)
        (overlapScale_paid saved tail.2.lowerSq tail.2.positive)
  have scalePositive : 0 < scale := (by decide : (0 : Rational) < 1).trans_le paid.1
  let finite := preparePoint saved tail.samples scale
  let lower := scale ^ 2 * tail.2.lowerSq
  have lowerPositive : 0 < lower := Order.Arithmetic.mul_pos_direct
    (Order.Arithmetic.pow_pos_direct scalePositive 2) tail.2.positive
  have bounded (stage : Nat) : lower ≤ Gaussian.Norm.Basic.normSq (finite.input.sample stage) := by
    have product := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (tail.samples.sample_lower tail.2 stage) (Order.Arithmetic.sq_nonneg_direct scale)
    have actual := (congrArg Gaussian.Norm.Basic.normSq (finite.input_sample stage)).trans
      ((Gaussian.Norm.Basic.normSq_mul _ _).trans
        (congrArg (fun norm : Rational => norm * Gaussian.Norm.Basic.normSq (tail.samples.sample stage))
          ((Gaussian.Norm.Basic.normSq_eq_canonical (Gaussian.Cast.Path.ofCoordinate scale)).trans
            (Gaussian.Cast.ofCoordinate_normSq scale))))
    exact product.trans_eq actual.symm
  let apart := finite.input.possibleApart lower lowerPositive bounded
  let reciprocal := finite.input.reciprocal apart
  have quarter : saved.radius ^ 2 / 4 ≤ saved.radius ^ 2 := by
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (by decide : (4 : Rational)⁻¹ ≤ 1) (Order.Arithmetic.sq_nonneg_direct saved.radius)).trans_eq
        (Fraction.Field.mul_one_direct _)
  have inside (stage : Nat) :
      (saved.charts.inverseBox saved.component saved.data).Contains (reciprocal.sample stage) :=
    Eq.mpr (congrArg (saved.charts.inverseBox saved.component saved.data).Contains
      (finite.input.reciprocal_sample_inv apart stage))
        (saved.reciprocal_inside_of_norm_lower (finite.input.sample stage)
          (quarter.trans (paid.2.trans (bounded stage))))
  let reciprocalApart := finite.input.reciprocal_possibleApart_of_samples apart reciprocal
    (finite.input.reciprocal_sample apart)
  exact ⟨tail, ⟨scale, scaleRead⟩, ⟨finite, apart, ⟨reciprocal, rfl, inside⟩, reciprocalApart⟩⟩

/-- The overlap maker retains the supplied whole original input tail. -/
theorem preparePaidOverlap_tail (saved : LinearCharts curve one) (unit : GeometricApproximation)
    (tail : GeometricApproximation.ApartTail unit) (scale : Rational)
    (scaleRead : scale = overlapScale saved tail.2.lowerSq) :
    (preparePaidOverlap saved unit tail scale scaleRead).tail = tail := by rfl

/-- The overlap maker retains the supplied paid numerical scale value. -/
theorem preparePaidOverlap_scale (saved : LinearCharts curve one) (unit : GeometricApproximation)
    (tail : GeometricApproximation.ApartTail unit) (scale : Rational)
    (scaleRead : scale = overlapScale saved tail.2.lowerSq) :
    (preparePaidOverlap saved unit tail scale scaleRead).scale = scale := by rfl

namespace PaidOverlap

variable {saved : LinearCharts curve one} {unit : GeometricApproximation}

/-- The actual retained scale pays the original source-square radius using the same positive tail floor. -/
theorem scale_paid (paid : PaidOverlap saved unit) :
    1 ≤ paid.scale ∧ saved.radius ^ 2 ≤ paid.scale ^ 2 * paid.tail.2.lowerSq :=
  Eq.mpr (congrArg (fun scale : Rational =>
    1 ≤ scale ∧ saved.radius ^ 2 ≤ scale ^ 2 * paid.tail.2.lowerSq) paid.scale_eq)
      (overlapScale_paid saved paid.tail.2.lowerSq paid.tail.2.positive)

/-- The SAME original equation transports operationally to its retained cofinal tail. -/
def tail_equation (paid : PaidOverlap saved unit)
    (equation : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation unit.toApproximation) sheets 1) :
    Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation paid.tail.samples.toApproximation) sheets 1 :=
  equation.transport
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed (unit.tail_equivalent paid.tail.1)).symm

/-- Each reciprocal reading is the inverse of that same actual finite overlap sample. -/
theorem reciprocal_sample (paid : PaidOverlap saved unit) (stage : Nat) :
    paid.reciprocal.sample stage = 1 / paid.finite.input.sample stage :=
  (congrArg (fun value : GeometricApproximation => value.sample stage) paid.reciprocal_eq).trans
    (paid.finite.input.reciprocal_sample paid.apart stage)

end PaidOverlap

end FiniteRay

namespace AffinePath

variable {one : curve.polynomial.natDegree = 1}

/-- Actual weighted endpoint products, their input sum, and its retained original linear terminal.

The two supplied endpoint programs stay independent. Their product caches
and sum carry pointwise readbacks, so an endpoint may retain its original
input and terminal without a multiply-by-one replacement.
-/
@[expose] def Point (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (time : Rational) : Type 1 :=
  (left : {value : GeometricApproximation //
    ∀ stage, value.sample stage = Gaussian.Cast.Path.ofCoordinate (1 - time) * first.sample stage}) ×
  (right : {value : GeometricApproximation //
    ∀ stage, value.sample stage = Gaussian.Cast.Path.ofCoordinate time * last.sample stage}) ×
  ((input : {value : GeometricApproximation //
    ∀ stage, value.sample stage = left.val.sample stage + right.val.sample stage}) ×
    Progressive.Terminal saved.data saved.data.point sheets input.val)

/-- Interpolate the two actual endpoint streams and prepare its one original terminal. -/
def preparePoint (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (time : Rational) : Point saved first last time :=
  let left := (GeometricApproximation.exact (Gaussian.Cast.Path.ofCoordinate (1 - time))).mul first
  let right := (GeometricApproximation.exact (Gaussian.Cast.Path.ofCoordinate time)).mul last
  let input := left.add right
  let terminal := Progressive.Terminal.ofInput saved.data saved.data.point sheets input
  ⟨⟨left, fun _ => rfl⟩, ⟨right, fun _ => rfl⟩, ⟨⟨input, fun _ => rfl⟩, terminal⟩⟩

/-- Retain the supplied whole original first terminal and its exact input at the initial clock. -/
def prepareFirst (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (terminal : Progressive.Terminal saved.data saved.data.point sheets first) : Point saved first last 0 :=
  let zero := GeometricApproximation.exact 0
  ⟨⟨first, fun _ => (Gaussian.Basic.one_mul _).symm⟩, ⟨zero, fun _ => (Gaussian.Basic.zero_mul _).symm⟩,
    ⟨⟨first, fun _ => (Gaussian.Basic.add_zero _).symm⟩, terminal⟩⟩

/-- Retain the supplied whole original last terminal and its exact input at the final clock. -/
def prepareLast (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (terminal : Progressive.Terminal saved.data saved.data.point sheets last) : Point saved first last 1 :=
  let zero := GeometricApproximation.exact 0
  ⟨⟨zero, fun _ => (Gaussian.Basic.zero_mul _).symm⟩, ⟨last, fun _ => (Gaussian.Basic.one_mul _).symm⟩,
    ⟨⟨last, fun _ => (Gaussian.Basic.zero_add _).symm⟩, terminal⟩⟩

namespace Point

variable {saved : LinearCharts curve one} {first last : GeometricApproximation} {time : Rational}

/-- Read the actual retained first weighted stream. -/
@[expose] def left (point : Point saved first last time) : GeometricApproximation :=
  point.1.val

/-- Each sample of the first weighted stream scales the first endpoint stream. -/
theorem left_sample (point : Point saved first last time) :
    ∀ stage, point.left.sample stage = Gaussian.Cast.Path.ofCoordinate (1 - time) * first.sample stage :=
  point.1.property

/-- Read the actual retained last weighted stream. -/
@[expose] def right (point : Point saved first last time) : GeometricApproximation :=
  point.2.1.val

/-- Each sample of the last weighted stream scales the last endpoint stream. -/
theorem right_sample (point : Point saved first last time) :
    ∀ stage, point.right.sample stage = Gaussian.Cast.Path.ofCoordinate time * last.sample stage :=
  point.2.1.property

/-- Read the same original input sum, including the original input value at either endpoint. -/
@[expose] def input (point : Point saved first last time) : GeometricApproximation :=
  point.2.2.1.val

/-- Each input sample is the sum of the two weighted endpoint samples. -/
theorem input_sum (point : Point saved first last time) :
    ∀ stage, point.input.sample stage = point.left.sample stage + point.right.sample stage :=
  point.2.2.1.property

/-- Read the same original terminal on that exact retained input. -/
@[expose] def terminal (point : Point saved first last time) :
    Progressive.Terminal saved.data saved.data.point sheets point.input :=
  point.2.2.2

/-- Read the actual input and its complete original terminal as one dependent pair. -/
@[expose] def query (point : Point saved first last time) :
    (input : GeometricApproximation) × Progressive.Terminal saved.data saved.data.point sheets input :=
  ⟨point.input, point.terminal⟩

/-- Every actual input sample is the affine interpolation of both retained endpoint samples. -/
theorem input_sample (point : Point saved first last time) (stage : Nat) :
    point.input.sample stage = Gaussian.Cast.Path.ofCoordinate (1 - time) * first.sample stage +
      Gaussian.Cast.Path.ofCoordinate time * last.sample stage :=
  (point.input_sum stage).trans
    (congrArg₂ (fun left right : Canonical => left + right)
      (point.left_sample stage) (point.right_sample stage))

/-- Every saved affine-input observation reads the original line between the same two endpoint samples. -/
theorem input_line (point : Point saved first last time) (stage : Nat) :
    point.input.sample stage = Affine.line (first.sample stage) (last.sample stage - first.sample stage) time := by
  refine (point.input_sample stage).trans ?_
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1

/-- Two retained affine queries read the triangle of their same three original input streams.

The cross query uses the inner clock between the second and third
streams. The outer query joins the first stream to that exact cross
input, preserving the original observation stage in both readings.
-/
theorem nested_triangle {firstInput leftInput rightInput : GeometricApproximation}
    {outer inner : Rational} (cross : Point saved leftInput rightInput inner)
    (point : Point saved firstInput cross.input outer) (stage : Nat) :
    point.input.sample stage = Triangle.point (firstInput.sample stage)
      (leftInput.sample stage) (rightInput.sample stage) outer inner :=
  (point.input_line stage).trans
    (congrArg (fun side : Canonical => Affine.line (firstInput.sample stage)
      (side - firstInput.sample stage) outer) (cross.input_line stage))

/-- The outer query retains the original nonlinear terminal on the same sampled input triangle. -/
theorem nested_geometric {firstInput leftInput rightInput : GeometricApproximation}
    {outer inner : Rational} (cross : Point saved leftInput rightInput inner)
    (point : Point saved firstInput cross.input outer) (stage : Nat) :
    point.terminal.geometric.sample stage = saved.data.inverseAt saved.data.point
      (Triangle.point (firstInput.sample stage) (leftInput.sample stage) (rightInput.sample stage)
        outer inner ^ sheets) :=
  (Progressive.Terminal.geometric_sample_input point.input point.terminal stage).trans
    (congrArg (fun value : Canonical => saved.data.inverseAt saved.data.point (value ^ sheets))
      (nested_triangle cross point stage))

/-- Equality of complete queries preserves both input and terminal after the same clock transport. -/
private theorem query_of_heq {firstTime lastTime : Rational}
    (left : Point saved first last firstTime) (right : Point saved first last lastTime)
    (clock : firstTime = lastTime) (same : HEq left right) : left.query = right.query := by
  cases clock
  exact congrArg (fun point : Point saved first last firstTime => point.query) (eq_of_heq same)

/-- Independent observations retain both actual endpoint readings at their own original stages. -/
theorem input_difference {firstTime lastTime : Rational}
    (left : Point saved first last firstTime) (right : Point saved first last lastTime)
    (firstStage lastStage : Nat) :
    right.input.sample lastStage - left.input.sample firstStage =
      (Gaussian.Cast.Path.ofCoordinate (1 - lastTime) * first.sample lastStage +
        Gaussian.Cast.Path.ofCoordinate lastTime * last.sample lastStage) -
      (Gaussian.Cast.Path.ofCoordinate (1 - firstTime) * first.sample firstStage +
        Gaussian.Cast.Path.ofCoordinate firstTime * last.sample firstStage) :=
  congrArg₂ (fun output base : Canonical => output - base)
    (right.input_sample lastStage) (left.input_sample firstStage)

/-- The complete interpolation name consumes its actual retained product and sum caches. -/
def input_named (point : Point saved first last time) :
    NamedEquivalent
      (CoherentNamed.add
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate (1 - time)))
          (CoherentNamed.ofApproximation first.toApproximation))
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate time))
          (CoherentNamed.ofApproximation last.toApproximation))).name point.input.toApproximation.toNamed := by
  let leftCoefficient := GeometricApproximation.exact (Gaussian.Cast.Path.ofCoordinate (1 - time))
  let rightCoefficient := GeometricApproximation.exact (Gaussian.Cast.Path.ofCoordinate time)
  have left := (Congruence.coherentMul_respects
    (CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate (1 - time)))
    (CoherentNamed.ofApproximation leftCoefficient.toApproximation)
    (CoherentNamed.ofApproximation first.toApproximation) (CoherentNamed.ofApproximation first.toApproximation)
    (Evaluation.Geometric.exact_equivalent _) (NamedEquivalent.refl _)).trans
      (Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
        leftCoefficient.toApproximation first.toApproximation point.left.toApproximation point.left_sample)
  have right := (Congruence.coherentMul_respects
    (CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate time))
    (CoherentNamed.ofApproximation rightCoefficient.toApproximation)
    (CoherentNamed.ofApproximation last.toApproximation) (CoherentNamed.ofApproximation last.toApproximation)
    (Evaluation.Geometric.exact_equivalent _) (NamedEquivalent.refl _)).trans
      (Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
        rightCoefficient.toApproximation last.toApproximation point.right.toApproximation point.right_sample)
  exact (Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate (1 - time)))
      (CoherentNamed.ofApproximation first.toApproximation))
    (CoherentNamed.ofApproximation point.left.toApproximation)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate time))
      (CoherentNamed.ofApproximation last.toApproximation))
    (CoherentNamed.ofApproximation point.right.toApproximation) left right).trans
    (Arithmetic.Sampling.addToNamed_equivalent_pointwise point.left.toApproximation point.right.toApproximation
      point.input.toApproximation point.input_sum)

/-- The same-stage interpolation increment uses the actual retained difference of the two endpoint programs. -/
theorem input_increment {firstTime lastTime : Rational}
    (left : Point saved first last firstTime) (right : Point saved first last lastTime)
    (delta : {value : GeometricApproximation // value = last.sub first}) (stage : Nat) :
    right.input.sample stage - left.input.sample stage =
      Gaussian.Cast.Path.ofCoordinate (lastTime - firstTime) * delta.val.sample stage := by
  have actual := congrArg₂ (fun output base : Canonical => output - base)
    (right.input_sample stage) (left.input_sample stage)
  have same : delta.val.sample stage = last.sample stage - first.sample stage :=
    (congrArg (fun value : GeometricApproximation => value.sample stage) delta.property).trans
      (last.sub_sample first stage)
  refine actual.trans (Eq.trans ?_
    (congrArg (fun value : Canonical => Gaussian.Cast.Path.ofCoordinate (lastTime - firstTime) * value) same.symm))
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1

end Point

/-- Select the two complete original endpoint caches instead of preparing new endpoint queries. -/
def pointAt (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (left : Point saved first last 0) (right : Point saved first last 1) (time : Rational) :
    Point saved first last time :=
  if zero : time = 0 then Eq.mpr (congrArg (Point saved first last) zero) left
  else if unitClock : time = 1 then Eq.mpr (congrArg (Point saved first last) unitClock) right
  else preparePoint saved first last time

/-- A unit rational clock has square at most one under the original rational comparison. -/
private theorem unit_square_le_one {time : Rational} (unit : 0 ≤ time ∧ time ≤ 1) : time ^ 2 ≤ 1 :=
  ((show time ^ 2 = time * time by ring1).trans_le
    ((Order.Arithmetic.mul_le_mul_of_nonneg_right_direct unit.2 unit.1).trans_eq
      (Fraction.Field.one_mul time))).trans unit.2

/-- Each retained endpoint scale is bounded by four times their same nonnegative sum. -/
private theorem endpoint_scales_le (first last : GeometricApproximation) :
    first.errorScale ≤ 4 * (first.errorScale + last.errorScale) ∧
      last.errorScale ≤ 4 * (first.errorScale + last.errorScale) := by
  constructor
  · exact (show first.errorScale = 1 * first.errorScale + 0 * last.errorScale by ring1).trans_le
      ((Order.Arithmetic.add_le_add_direct
        (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (show (1 : Rational) ≤ 4 by decide)
          first.errorScale_nonneg)
        (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (show (0 : Rational) ≤ 4 by decide)
          last.errorScale_nonneg)).trans_eq (by ring1))
  · exact (show last.errorScale = 0 * first.errorScale + 1 * last.errorScale by ring1).trans_le
      ((Order.Arithmetic.add_le_add_direct
        (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (show (0 : Rational) ≤ 4 by decide)
          first.errorScale_nonneg)
        (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (show (1 : Rational) ≤ 4 by decide)
          last.errorScale_nonneg)).trans_eq (by ring1))

/-- The original affine-query maker retains the weighted sum of its two endpoint approximation scales.

Both weight programs are exact, so their error scales vanish and their
center bounds are the squares of their rational clocks. The original
product and sum constructors contribute the two explicit factors of two.
-/
theorem preparePoint_input_errorScale (saved : LinearCharts curve one)
    (first last : GeometricApproximation) (time : Rational) :
    (preparePoint saved first last time).input.errorScale =
      4 * ((1 - time) ^ 2 * first.errorScale + time ^ 2 * last.errorScale) := by
  have castNorm (value : Rational) :
      Gaussian.Norm.Basic.normSq (Gaussian.Cast.Path.ofCoordinate value) = value ^ 2 := by
    simp only [-eq_self, -iff_self, Gaussian.Norm.Basic.normSq,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1
  change 2 * (2 * (0 * first.centerBound +
      Gaussian.Norm.Basic.normSq (Gaussian.Cast.Path.ofCoordinate (1 - time)) * first.errorScale) +
    2 * (0 * last.centerBound +
      Gaussian.Norm.Basic.normSq (Gaussian.Cast.Path.ofCoordinate time) * last.errorScale)) = _
  rewrite [castNorm (1 - time), castNorm time]
  ring1

/-- Unit-clock affine-query preparation has a scale bound independent of the supplied clock. -/
theorem preparePoint_input_errorScale_le (saved : LinearCharts curve one)
    (first last : GeometricApproximation) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    (preparePoint saved first last time).input.errorScale ≤ 4 * (first.errorScale + last.errorScale) := by
  have complement : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Order.Arithmetic.sub_nonneg_direct unit.2,
      (Order.Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
  have leftBound := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (unit_square_le_one complement) first.errorScale_nonneg
  have rightBound := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (unit_square_le_one unit) last.errorScale_nonneg
  have sumBound := Order.Arithmetic.add_le_add_direct leftBound rightBound
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct sumBound
    (show (0 : Rational) ≤ 4 by decide)
  exact (preparePoint_input_errorScale saved first last time).trans_le (scaled.trans_eq (by ring1))

/-- The original first-point maker retains the supplied input's same approximation scale. -/
theorem prepareFirst_input_errorScale (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (terminal : Progressive.Terminal saved.data saved.data.point sheets first) :
    (prepareFirst saved first last terminal).input.errorScale = first.errorScale := (rfl)

/-- The original last-point maker retains the supplied input's same approximation scale. -/
theorem prepareLast_input_errorScale (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (terminal : Progressive.Terminal saved.data saved.data.point sheets last) :
    (prepareLast saved first last terminal).input.errorScale = last.errorScale := (rfl)

/-- Original endpoint-aware affine-query preparation has a uniform scale bound
on both closed endpoints and the interior.

The endpoint branches retain the complete supplied left and right query
values. Their scalar scale identities identify only their approximation
scales with those of the original two inputs. The genuine interior branch
uses the original weighted query maker and its same finite upper bound.
-/
theorem pointAt_input_errorScale_le (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (left : Point saved first last 0) (right : Point saved first last 1)
    (leftScale : left.input.errorScale = first.errorScale)
    (rightScale : right.input.errorScale = last.errorScale)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    (pointAt saved first last left right time).input.errorScale ≤
      4 * (first.errorScale + last.errorScale) := by
  by_cases zero : time = 0
  · cases zero
    change left.input.errorScale ≤ 4 * (first.errorScale + last.errorScale)
    exact leftScale.trans_le (endpoint_scales_le first last).1
  · by_cases final : time = 1
    · cases final
      change right.input.errorScale ≤ 4 * (first.errorScale + last.errorScale)
      exact rightScale.trans_le (endpoint_scales_le first last).2
    · simpa only [-eq_self, -iff_self, pointAt, dite_eq_right zero, dite_eq_right final] using
        preparePoint_input_errorScale_le saved first last time unit

/-- A scalar initial-clock readback preserves the complete retained interpolation endpoint. -/
private theorem pointAt_zero (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (left : Point saved first last 0) (right : Point saved first last 1) (time : Rational) (same : time = 0) :
    HEq (pointAt saved first last left right time) left := by
  cases same
  rfl

/-- A scalar final-clock readback preserves the complete retained interpolation endpoint. -/
private theorem pointAt_one (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (left : Point saved first last 0) (right : Point saved first last 1) (time : Rational) (same : time = 1) :
    HEq (pointAt saved first last left right time) right := by
  cases same
  rfl

/-- The original initial-point maker retains the complete supplied input and terminal query. -/
theorem prepareFirst_query (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (terminal : Progressive.Terminal saved.data saved.data.point sheets first) :
    (prepareFirst saved first last terminal).query = ⟨first, terminal⟩ := (by rfl)

/-- The original final-point maker retains the complete supplied input and terminal query. -/
theorem prepareLast_query (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (terminal : Progressive.Terminal saved.data saved.data.point sheets last) :
    (prepareLast saved first last terminal).query = ⟨last, terminal⟩ := (by rfl)

/-- Initial-clock selection keeps the complete supplied initial query after the same clock transport. -/
theorem pointAt_query_zero (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (left : Point saved first last 0) (right : Point saved first last 1)
    (time : Rational) (same : time = 0) :
    (pointAt saved first last left right time).query = left.query :=
  Point.query_of_heq (pointAt saved first last left right time) left same
    (pointAt_zero saved first last left right time same)

/-- Final-clock selection keeps the complete supplied final query after the same clock transport. -/
theorem pointAt_query_one (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (left : Point saved first last 0) (right : Point saved first last 1)
    (time : Rational) (same : time = 1) :
    (pointAt saved first last left right time).query = right.query :=
  Point.query_of_heq (pointAt saved first last left right time) right same
    (pointAt_one saved first last left right time same)

/-- The two actual endpoint terminals, one cached tangent, and the original ordered physical interpolation word. -/
@[expose] def Word (saved : LinearCharts curve one) (firstInput lastInput : GeometricApproximation)
    (firstTerminal : Progressive.Terminal saved.data saved.data.point sheets firstInput)
    (lastTerminal : Progressive.Terminal saved.data saved.data.point sheets lastInput) (depth : Nat) :
    Type 1 :=
  (delta : {value : GeometricApproximation // value = lastInput.sub firstInput}) ×
  (first : {value : Point saved firstInput lastInput 0 //
    value.input = firstInput ∧ HEq value.terminal firstTerminal}) ×
  ((last : {value : Point saved firstInput lastInput 1 //
      value.input = lastInput ∧ HEq value.terminal lastTerminal}) ×
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) ×
    {value : DependentProduct times.val (fun index => Point saved firstInput lastInput (times.get index).parameter) //
      value = DependentProduct.ofFn times.val
        (fun index => pointAt saved firstInput lastInput first.val last.val (times.get index).parameter)})

/-- Construct the actual finite extension while retaining both supplied terminals and preparing its tangent once. -/
def prepareWord (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (firstTerminal : Progressive.Terminal saved.data saved.data.point sheets first)
    (lastTerminal : Progressive.Terminal saved.data saved.data.point sheets last) (depth : Nat) :
    Word saved first last firstTerminal lastTerminal depth :=
  let delta := last.sub first
  let left := prepareFirst saved first last firstTerminal
  let right := prepareLast saved first last lastTerminal
  let times := Subdivision.EndpointWord.build depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩
  let nodes := DependentProduct.ofFn times.val
    (fun index => pointAt saved first last left right (times.get index).parameter)
  ⟨⟨delta, rfl⟩, ⟨left, rfl, HEq.rfl⟩, ⟨⟨right, rfl, HEq.rfl⟩, times, ⟨nodes, rfl⟩⟩⟩

namespace Word

variable {saved : LinearCharts curve one} {firstInput lastInput : GeometricApproximation}
  {firstTerminal : Progressive.Terminal saved.data saved.data.point sheets firstInput}
  {lastTerminal : Progressive.Terminal saved.data saved.data.point sheets lastInput} {depth : Nat}

/-- Read the one actual retained numerical difference of the independent endpoint streams. -/
@[expose] def delta (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) :
    {value : GeometricApproximation // value = lastInput.sub firstInput} :=
  word.1

/-- Read the complete first interpolation query retaining the original supplied input and terminal. -/
@[expose] def first (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) :
    Point saved firstInput lastInput 0 :=
  word.2.1.val

/-- The initial interpolation input is the actual original input value. -/
theorem first_input (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) :
    word.first.input = firstInput :=
  word.2.1.property.1

/-- The complete initial terminal is the SAME original supplied endpoint cache. -/
theorem first_terminal (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) :
    HEq word.first.terminal firstTerminal :=
  word.2.1.property.2

/-- Read the complete last interpolation query retaining the original supplied input and terminal. -/
@[expose] def last (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) :
    Point saved firstInput lastInput 1 :=
  word.2.2.1.val

/-- The final interpolation input is the actual original overlap input value. -/
theorem last_input (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) :
    word.last.input = lastInput :=
  word.2.2.1.property.1

/-- The complete final terminal is the SAME original supplied overlap cache. -/
theorem last_terminal (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) :
    HEq word.last.terminal lastTerminal :=
  word.2.2.1.property.2

/-- Read the original ordered dyadic interpolation clocks. -/
@[expose] def times (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) :
    Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩ :=
  word.2.2.2.1

/-- Read the ordered dependent product of cached interpolation queries at those clocks. -/
@[expose] def nodes (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) :
    DependentProduct word.times.val
      (fun index => Point saved firstInput lastInput (word.times.get index).parameter) :=
  word.2.2.2.2.val

/-- Every stored interpolation node is built by endpoint-aware clock selection from the retained endpoints. -/
theorem nodes_eq (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) :
    word.nodes = DependentProduct.ofFn word.times.val
      (fun index => pointAt saved firstInput lastInput word.first word.last (word.times.get index).parameter) :=
  word.2.2.2.2.property

/-- Read one actual stored interpolation point without invoking its numerical producer. -/
@[expose] def get (word : Word saved firstInput lastInput firstTerminal lastTerminal depth)
    (index : Fin word.times.val.length) : Point saved firstInput lastInput (word.times.get index).parameter :=
  DependentProduct.get word.times.val word.nodes index

/-- Every original interpolation lookup retains its complete point-at-clock cache identity. -/
theorem get_eq (word : Word saved firstInput lastInput firstTerminal lastTerminal depth)
    (index : Fin word.times.val.length) :
    word.get index = pointAt saved firstInput lastInput word.first word.last (word.times.get index).parameter :=
  (congrArg (fun nodes => DependentProduct.get word.times.val nodes index) word.nodes_eq).trans
    (DependentProduct.get_ofFn word.times.val
      (fun entry => pointAt saved firstInput lastInput word.first word.last (word.times.get entry).parameter) index)

/-- The first stored interpolation occurrence is its whole retained original endpoint query. -/
theorem get_first (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) :
    HEq (word.get word.times.first) word.first :=
  (heq_of_eq (word.get_eq word.times.first)).trans
    (pointAt_zero saved firstInput lastInput word.first word.last _
      (congrArg Subdivision.Endpoint.parameter word.times.get_first))

/-- The final stored interpolation occurrence is its whole retained original overlap query. -/
theorem get_last (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) :
    HEq (word.get word.times.last) word.last :=
  (heq_of_eq (word.get_eq word.times.last)).trans
    (pointAt_one saved firstInput lastInput word.first word.last _
      (congrArg Subdivision.Endpoint.parameter word.times.get_last))

/-- Every clock of a nested affine word reads the same original two-parameter triangular interpolation. -/
def NestedSamples {leftInput rightInput : GeometricApproximation} {mix : Rational}
    (cross : Point saved leftInput rightInput mix)
    (word : Word saved firstInput cross.input firstTerminal cross.terminal depth) : Prop :=
  ∀ position stage,
    (word.get position).input.sample stage =
      Gaussian.Cast.Path.ofCoordinate (1 - (word.times.get position).parameter) * firstInput.sample stage +
      Gaussian.Cast.Path.ofCoordinate (word.times.get position).parameter *
        (Gaussian.Cast.Path.ofCoordinate (1 - mix) * leftInput.sample stage +
          Gaussian.Cast.Path.ofCoordinate mix * rightInput.sample stage)

/-- The nested affine readback follows both actual query samplers at their unchanged clocks and stages. -/
theorem nested_samples {leftInput rightInput : GeometricApproximation} {mix : Rational}
    (cross : Point saved leftInput rightInput mix)
    (word : Word saved firstInput cross.input firstTerminal cross.terminal depth) : NestedSamples cross word := by
  intro position stage
  exact ((word.get position).input_sample stage).trans
    (congrArg (fun value : Canonical =>
      Gaussian.Cast.Path.ofCoordinate (1 - (word.times.get position).parameter) * firstInput.sample stage +
        Gaussian.Cast.Path.ofCoordinate (word.times.get position).parameter * value) (cross.input_sample stage))

/-- A nested saved word reads the triangle of its same three actual input observations.

Both interpolations use their original retained input streams and the
same displayed observation stage. The clocks are the actual outer word
clock and the supplied cross-point clock; no chart coordinate or input
sampler is substituted.
-/
theorem nested_triangle {leftInput rightInput : GeometricApproximation} {mix : Rational}
    (cross : Point saved leftInput rightInput mix)
    (word : Word saved firstInput cross.input firstTerminal cross.terminal depth)
    (position : Fin word.times.val.length) (stage : Nat) :
    (word.get position).input.sample stage = Triangle.point (firstInput.sample stage)
      (leftInput.sample stage) (rightInput.sample stage) (word.times.get position).parameter mix :=
  Point.nested_triangle cross (word.get position) stage

/-- The same nested query's actual x stream is the original affine inverse of that physical triangle's y power. -/
theorem nested_geometric {leftInput rightInput : GeometricApproximation} {mix : Rational}
    (cross : Point saved leftInput rightInput mix)
    (word : Word saved firstInput cross.input firstTerminal cross.terminal depth)
    (position : Fin word.times.val.length) (stage : Nat) :
    (word.get position).terminal.geometric.sample stage = saved.data.inverseAt saved.data.point
      (Triangle.point (firstInput.sample stage) (leftInput.sample stage) (rightInput.sample stage)
        (word.times.get position).parameter mix ^ sheets) :=
  Point.nested_geometric cross (word.get position) stage

/-- A physical triangle is covered by the fan on the same retained word's actual adjacent input observations.

The witness keeps an original bounded dyadic edge and both of its saved
query nodes. Its normalized local clock comes from that same edge's
inverse clock. No positivity, orientation, new query or new endpoint
sample is needed for this affine-image subdivision statement.
-/
theorem triangle_cover (word : Word saved firstInput lastInput firstTerminal lastTerminal depth)
    (apex point : Canonical) (stage : Nat)
    (inside : Triangle.Contains apex (firstInput.sample stage) (lastInput.sample stage) point) :
    ∃ edge : Fin (Subdivision.dyadicEdges depth
        ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩).length,
      Triangle.Contains apex ((word.get (word.times.leftIndex edge)).input.sample stage)
        ((word.get (word.times.rightIndex edge)).input.sample stage) point := by
  obtain ⟨outer, inner, outerUnit, innerUnit, pointRead⟩ := inside
  obtain ⟨edge, bounded⟩ := word.times.cover inner innerUnit
  let left := word.times.leftIndex edge
  let right := word.times.rightIndex edge
  let selected : Subdivision.ParameterEdge := ⟨word.times.get left, word.times.get right⟩
  have originalStrict := Subdivision.dyadicEdges_strict depth
    (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ⟨1, by constructor <;> decide⟩
    (by decide) _ (List.getElem_mem edge.isLt)
  have strict : selected.left.parameter < selected.right.parameter :=
    Eq.mpr (congrArg₂ (fun first last : Subdivision.Endpoint => first.parameter < last.parameter)
      (word.times.get_leftIndex edge) (word.times.get_rightIndex edge)) originalStrict
  let clock := selected.inverseClock strict inner bounded
  have globalRead : selected.left.parameter + clock.parameter *
      (selected.right.parameter - selected.left.parameter) = inner :=
    (show selected.left.parameter + clock.parameter *
        (selected.right.parameter - selected.left.parameter) =
        (1 - clock.parameter) * selected.left.parameter + clock.parameter * selected.right.parameter by ring1).trans
      ((selected.interpolate_parameter clock.parameter clock.inside).symm.trans
        (selected.interpolate_inverseClock strict inner bounded))
  refine ⟨edge, outer, clock.parameter, outerUnit, clock.inside, ?_⟩
  have nodesRead := congrArg₂ (fun first last : Canonical => Triangle.point apex first last outer clock.parameter)
    ((word.get left).input_line stage) ((word.get right).input_line stage)
  exact nodesRead.trans ((Triangle.point_side_between apex (firstInput.sample stage) (lastInput.sample stage)
    selected.left.parameter selected.right.parameter outer clock.parameter).trans
      ((congrArg (Triangle.point apex (firstInput.sample stage) (lastInput.sample stage) outer) globalRead).trans
        pointRead))

/-- The same input equality and whole terminal identity determine the complete dependent query pair. -/
private theorem query_eq_of_read {leftInput rightInput : GeometricApproximation}
    {left : Progressive.Terminal saved.data saved.data.point sheets leftInput}
    {right : Progressive.Terminal saved.data saved.data.point sheets rightInput}
    (inputRead : leftInput = rightInput) (terminalRead : HEq left right) :
    (⟨leftInput, left⟩ : (input : GeometricApproximation) ×
      Progressive.Terminal saved.data saved.data.point sheets input) = ⟨rightInput, right⟩ := by
  cases inputRead
  have same := eq_of_heq terminalRead
  cases same
  rfl

/-- The first stored occurrence retains both the supplied input and complete original terminal. -/
theorem get_first_query (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) :
    (word.get word.times.first).query = ⟨firstInput, firstTerminal⟩ :=
  (Point.query_of_heq (word.get word.times.first) word.first
    (congrArg Subdivision.Endpoint.parameter word.times.get_first) word.get_first).trans
      (query_eq_of_read word.first_input word.first_terminal)

/-- The last stored occurrence retains both the supplied input and complete original terminal. -/
theorem get_last_query (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) :
    (word.get word.times.last).query = ⟨lastInput, lastTerminal⟩ :=
  (Point.query_of_heq (word.get word.times.last) word.last
    (congrArg Subdivision.Endpoint.parameter word.times.get_last) word.get_last).trans
      (query_eq_of_read word.last_input word.last_terminal)

end Word

end AffinePath

namespace FiniteRay.PaidOverlap

variable {one : curve.polynomial.natDegree = 1} {saved : LinearCharts curve one}

/-- The smaller retained scale selects an actual paid overlap quadrance for both original endpoints. -/
def crossLower {first last : GeometricApproximation}
    (left : PaidOverlap saved first) (right : PaidOverlap saved last) : Rational :=
  if left.scale ≤ right.scale then left.scale ^ 2 * left.tail.2.lowerSq
  else right.scale ^ 2 * right.tail.2.lowerSq

/-- The retained cross-overlap quadrance is positive. -/
private theorem crossLower_positive {first last : GeometricApproximation}
    (left : PaidOverlap saved first) (right : PaidOverlap saved last) : 0 < crossLower left right := by
  unfold crossLower
  split
  · exact Order.Arithmetic.mul_pos_direct
      (Order.Arithmetic.pow_pos_direct
        ((by decide : (0 : Rational) < 1).trans_le left.scale_paid.1) 2) left.tail.2.positive
  · exact Order.Arithmetic.mul_pos_direct
      (Order.Arithmetic.pow_pos_direct
        ((by decide : (0 : Rational) < 1).trans_le right.scale_paid.1) 2) right.tail.2.positive

/-- Both original overlap payments pay the retained cross-overlap quadrance. -/
private theorem crossLower_paid {first last : GeometricApproximation}
    (left : PaidOverlap saved first) (right : PaidOverlap saved last) :
    saved.radius ^ 2 ≤ crossLower left right := by
  unfold crossLower
  split
  · exact left.scale_paid.2
  · exact right.scale_paid.2

/-- Later observations of both original overlaps retain the same positive scalar ray.

The two original input streams are retained. Their pointwise readback
and both actual tail floors align only at the displayed later stage.
No tail, overlap input or finite terminal is replaced by this equality.
-/
private theorem cross_input_sample {first last : GeometricApproximation}
    (left : PaidOverlap saved first) (right : PaidOverlap saved last)
    (same : ∀ stage, last.sample stage = first.sample stage) {time : Rational}
    (point : AffinePath.Point saved left.finite.input right.finite.input time)
    (stage : Nat) (leftLater : left.tail.1 ≤ stage) (rightLater : right.tail.1 ≤ stage) :
    point.input.sample stage =
      Gaussian.Cast.Path.ofCoordinate ((1 - time) * left.scale + time * right.scale) * first.sample stage := by
  have leftRead : left.tail.samples.sample stage = first.sample stage :=
    (first.tail_sample left.tail.1 stage).trans
      (congrArg first.sample (Nat.max_def.trans (ite_eq_left leftLater)))
  have rightRead : right.tail.samples.sample stage = first.sample stage :=
    ((last.tail_sample right.tail.1 stage).trans
      (congrArg last.sample (Nat.max_def.trans (ite_eq_left rightLater)))).trans (same stage)
  rewrite [point.input_sample stage, left.finite.input_sample stage, right.finite.input_sample stage,
    leftRead, rightRead]
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1

/-- Every clock between the actual overlaps has the original paid quadrance at later original stages. -/
private theorem cross_input_lower {first last : GeometricApproximation}
    (left : PaidOverlap saved first) (right : PaidOverlap saved last)
    (same : ∀ stage, last.sample stage = first.sample stage) {time : Rational}
    (point : AffinePath.Point saved left.finite.input right.finite.input time)
    (inside : 0 ≤ time ∧ time ≤ 1) (stage : Nat)
    (leftLater : left.tail.1 ≤ stage) (rightLater : right.tail.1 ≤ stage) :
    crossLower left right ≤ Gaussian.Norm.Basic.normSq (point.input.sample stage) := by
  let weight := (1 - time) * left.scale + time * right.scale
  have weightRead : Gaussian.Norm.Basic.normSq (point.input.sample stage) =
      weight ^ 2 * Gaussian.Norm.Basic.normSq (first.sample stage) :=
    (congrArg Gaussian.Norm.Basic.normSq (cross_input_sample left right same point stage leftLater rightLater)).trans
      ((Gaussian.Norm.Basic.normSq_mul _ _).trans
        (congrArg (fun value : Rational => value * Gaussian.Norm.Basic.normSq (first.sample stage))
          ((Gaussian.Norm.Basic.normSq_eq_canonical (Gaussian.Cast.Path.ofCoordinate weight)).trans
            (Gaussian.Cast.ofCoordinate_normSq weight))))
  have leftRead : left.tail.samples.sample stage = first.sample stage :=
    (first.tail_sample left.tail.1 stage).trans (congrArg first.sample (Nat.max_def.trans (ite_eq_left leftLater)))
  have rightRead : right.tail.samples.sample stage = first.sample stage :=
    ((last.tail_sample right.tail.1 stage).trans
      (congrArg last.sample (Nat.max_def.trans (ite_eq_left rightLater)))).trans (same stage)
  have leftLower : left.tail.2.lowerSq ≤ Gaussian.Norm.Basic.normSq (first.sample stage) :=
    (left.tail.samples.sample_lower left.tail.2 stage).trans_eq (congrArg Gaussian.Norm.Basic.normSq leftRead)
  have rightLower : right.tail.2.lowerSq ≤ Gaussian.Norm.Basic.normSq (first.sample stage) :=
    (right.tail.samples.sample_lower right.tail.2 stage).trans_eq (congrArg Gaussian.Norm.Basic.normSq rightRead)
  unfold crossLower
  split
  · rename_i ordered
    have weightLower : left.scale ≤ weight :=
      (show left.scale = (1 - time) * left.scale + time * left.scale by ring1).trans_le
        (Order.Arithmetic.add_le_add_direct (le_refl _)
          (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct ordered inside.1))
    have powers := Order.Arithmetic.pow_le_pow_direct
      (((by decide : (0 : Rational) ≤ 1).trans left.scale_paid.1)) weightLower 2
    exact ((Order.Arithmetic.mul_le_mul_of_nonneg_right_direct powers left.tail.2.positive.le).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct leftLower
        (Order.Arithmetic.sq_nonneg_direct weight))).trans_eq weightRead.symm
  · rename_i notOrdered
    have ordered : right.scale ≤ left.scale :=
      (Fraction.Order.Basic.le_total left.scale right.scale).resolve_left notOrdered
    have weightLower : right.scale ≤ weight :=
      (show right.scale = (1 - time) * right.scale + time * right.scale by ring1).trans_le
        (Order.Arithmetic.add_le_add_direct
          (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct ordered
            (Order.Arithmetic.sub_nonneg_direct inside.2)) (le_refl _))
    have powers := Order.Arithmetic.pow_le_pow_direct
      (((by decide : (0 : Rational) ≤ 1).trans right.scale_paid.1)) weightLower 2
    exact ((Order.Arithmetic.mul_le_mul_of_nonneg_right_direct powers right.tail.2.positive.le).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct rightLower
        (Order.Arithmetic.sq_nonneg_direct weight))).trans_eq weightRead.symm

/-- The reciprocal of every actual cross-overlap clock stays in the same original inverse box. -/
private theorem cross_inverse_inside {first last : GeometricApproximation}
    (left : PaidOverlap saved first) (right : PaidOverlap saved last)
    (same : ∀ stage, last.sample stage = first.sample stage) {time : Rational}
    (point : AffinePath.Point saved left.finite.input right.finite.input time)
    (inside : 0 ≤ time ∧ time ≤ 1) (stage : Nat)
    (leftLater : left.tail.1 ≤ stage) (rightLater : right.tail.1 ≤ stage) :
    (saved.charts.inverseBox saved.component saved.data).Contains (point.input.sample stage)⁻¹ := by
  have quarter : saved.radius ^ 2 / 4 ≤ saved.radius ^ 2 := by
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (by decide : (4 : Rational)⁻¹ ≤ 1) (Order.Arithmetic.sq_nonneg_direct saved.radius)).trans_eq
        (Fraction.Field.mul_one_direct _)
  exact saved.reciprocal_inside_of_norm_lower _
    (quarter.trans ((crossLower_paid left right).trans
      (cross_input_lower left right same point inside stage leftLater rightLater)))

end FiniteRay.PaidOverlap

namespace FiniteRay

variable {one : curve.polynomial.natDegree = 1} {saved : LinearCharts curve one}
  {unit : GeometricApproximation} {time : Rational}

/-- Every finite interpolation clock lies on the original positive base ray between one and the paid scale. -/
theorem extension_clock_bounds (paid : PaidOverlap saved unit) (inside : 0 ≤ time ∧ time ≤ 1) :
    1 ≤ 1 - time + time * paid.scale ∧ 1 - time + time * paid.scale ≤ paid.scale := by
  have first := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct paid.scale_paid.1 inside.1
  have lower := Order.Arithmetic.add_le_add_direct (le_refl (1 - time)) first
  have remainder : 0 ≤ 1 - time := Order.Arithmetic.sub_nonneg_direct inside.2
  have last := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct paid.scale_paid.1 remainder
  have upper := Order.Arithmetic.add_le_add_direct last (le_refl (time * paid.scale))
  exact ⟨(show (1 : Rational) = 1 - time + time * 1 by ring1).trans_le lower,
    (show 1 - time + time * paid.scale = (1 - time) * 1 + time * paid.scale by ring1).trans_le
      (upper.trans_eq (show (1 - time) * paid.scale + time * paid.scale = paid.scale by ring1))⟩

/-- The actual two-stream finite extension has the named positive-ray clock of the original unit.

The two endpoints remain their distinct retained programs. Only their
operational comparison uses the original unit's cofinal tail law; no
pointwise equality between original and clamped samples is asserted.
-/
def extension_input_named (midpoint : Point saved unit 1) (paid : PaidOverlap saved unit)
    (point : AffinePath.Point saved midpoint.input paid.finite.input time) :
    NamedEquivalent point.input.toApproximation.toNamed
      (CoherentNamed.mul
        (CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate (1 - time + time * paid.scale)))
        (CoherentNamed.ofApproximation unit.toApproximation)).name := by
  let original := CoherentNamed.ofApproximation unit.toApproximation
  let left := CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate (1 - time))
  let right := CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate time)
  let scale := CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate paid.scale)
  let product := CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate (time * paid.scale))
  have first := (midpoint.input_named).symm.trans (Mul.coherentMul_one_left original)
  have tail := (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (unit.tail_equivalent paid.tail.1)).symm
  have last := (paid.finite.input_named).symm.trans
    (Congruence.coherentMul_respects scale scale
      (CoherentNamed.ofApproximation paid.tail.samples.toApproximation) original (NamedEquivalent.refl _) tail)
  have rightCoefficient := (Name.Coherent.Exact.Arithmetic.exact_mul
    (Gaussian.Cast.Path.ofCoordinate time) (Gaussian.Cast.Path.ofCoordinate paid.scale)).transport rfl
      (congrArg (fun value : Canonical => (CoherentNamed.Coherence.exact value).name)
        (Gaussian.Cast.ofCoordinate_mul time paid.scale).symm)
  have rightProduct := (Laws.coherentMul_assoc right scale original).symm.trans
    (Congruence.coherentMul_respects (CoherentNamed.mul right scale) product original original
      rightCoefficient (NamedEquivalent.refl _))
  have leftRead := Congruence.coherentMul_respects left left
    (CoherentNamed.ofApproximation midpoint.input.toApproximation) original (NamedEquivalent.refl _) first
  have rightRead := (Congruence.coherentMul_respects right right
    (CoherentNamed.ofApproximation paid.finite.input.toApproximation) (CoherentNamed.mul scale original)
    (NamedEquivalent.refl _) last).trans rightProduct
  have sum := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    (CoherentNamed.mul left (CoherentNamed.ofApproximation midpoint.input.toApproximation))
    (CoherentNamed.mul left original)
    (CoherentNamed.mul right (CoherentNamed.ofApproximation paid.finite.input.toApproximation))
    (CoherentNamed.mul product original) leftRead rightRead
  have coefficient := (Name.Coherent.Exact.Arithmetic.exact_add
    (Gaussian.Cast.Path.ofCoordinate (1 - time))
    (Gaussian.Cast.Path.ofCoordinate (time * paid.scale))).transport rfl
      (congrArg (fun value : Canonical => (CoherentNamed.Coherence.exact value).name)
        (Gaussian.Cast.ofCoordinate_add (1 - time) (time * paid.scale)).symm)
  have combine := (Distributive.coherentAdd_mul_right left product original).symm.trans
    (Congruence.coherentMul_respects (CoherentNamed.add left product)
      (CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate (1 - time + time * paid.scale)))
      original original coefficient (NamedEquivalent.refl _))
  exact point.input_named.symm.trans (sum.trans combine)

/-- The same actual finite extension retains its original mth-power program on the named positive base ray. -/
def extension_power_named (midpoint : Point saved unit 1) (paid : PaidOverlap saved unit)
    (point : AffinePath.Point saved midpoint.input paid.finite.input time)
    (equation : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation unit.toApproximation) sheets 1) :
    NamedEquivalent point.terminal.power.toApproximation.toNamed
      (CoherentNamed.Coherence.exact
        (Gaussian.Cast.Path.ofCoordinate (1 - time + time * paid.scale) ^ sheets)).name := by
  let coefficient := CoherentNamed.Coherence.exact
    (Gaussian.Cast.Path.ofCoordinate (1 - time + time * paid.scale))
  let original := CoherentNamed.ofApproximation unit.toApproximation
  let input := CoherentNamed.ofApproximation point.input.toApproximation
  let product := CoherentNamed.mul coefficient original
  let power := CoherentNamed.Coherence.exact
    (Gaussian.Cast.Path.ofCoordinate (1 - time + time * paid.scale) ^ sheets)
  have actual := Power.namedPower_respects input product (extension_input_named midpoint paid point) sheets
  have factors := Power.namedPower_mul coefficient original sheets
  have constants := Congruence.coherentMul_respects (Power.namedPower coefficient sheets) power
    (Power.namedPower original sheets) (CoherentNamed.Coherence.exact 1)
    (Power.namedPower_exact_equivalent _ sheets) equation
  exact point.terminal.power_equivalent.trans
    (actual.trans (factors.trans (constants.trans (Mul.coherentMul_one_right power))))

/-- The complete original finite x program follows the positive base clock throughout the two-stream extension. -/
def extension_x_named (midpoint : Point saved unit 1) (paid : PaidOverlap saved unit)
    (point : AffinePath.Point saved midpoint.input paid.finite.input time)
    (equation : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation unit.toApproximation) sheets 1) :
    NamedEquivalent point.terminal.image.1.name
      (CoherentNamed.Coherence.exact (saved.data.inverseAt saved.data.point
        (Gaussian.Cast.Path.ofCoordinate (1 - time + time * paid.scale) ^ sheets))).name := by
  let target := Gaussian.Cast.Path.ofCoordinate (1 - time + time * paid.scale) ^ sheets
  let x := saved.data.inverseAt saved.data.point target
  have evaluated := (Evaluation.Horner.polynomialEval_exact curve.polynomial x).transport rfl
    (congrArg (fun value : Canonical => (CoherentNamed.Coherence.exact value).name)
      (saved.data.eval_inverseAt saved.data.point saved.data.root target))
  have original := evaluated.trans (extension_power_named midpoint paid point equation).symm
  exact point.terminal.equivalent_of_equation saved.data.root (CoherentNamed.Coherence.exact x)
    (GeometricApproximation.exact x) (Evaluation.Geometric.exact_equivalent x) original

end FiniteRay

namespace InverseRay

variable {one : curve.polynomial.natDegree = 1}

/-- A segment from the retained reciprocal overlap to true s=0 stays in the same original inverse box. -/
private theorem radial_inside (saved : LinearCharts curve one) (input : GeometricApproximation)
    (contained : ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (input.sample stage))
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) (stage : Nat) :
    (saved.charts.inverseBox saved.component saved.data).Contains
      (Gaussian.Cast.Path.ofCoordinate (1 - time) * input.sample stage) := by
  have zero : (saved.charts.inverseBox saved.component saved.data).Contains (0 : Canonical) :=
    Box.Square.Centered.centeredBox_contains_of_normSq_sub_le
      (center := 0) (value := 0) (saved.charts.inverseRadius_positive saved.component saved.data).le
      ((congrArg Gaussian.Norm.Basic.normSq (Gaussian.Basic.sub_zero (0 : Canonical))).trans_le
        (Gaussian.Norm.Basic.normSq_zero.trans_le (Order.Arithmetic.sq_nonneg_direct _)))
  have segment := Box.contains_line (contained stage) zero inside
  have same : Gaussian.Cast.Path.ofCoordinate (1 - time) * input.sample stage =
      Affine.line (input.sample stage) (0 - input.sample stage) time := by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1
  exact Eq.mpr (congrArg (saved.charts.inverseBox saved.component saved.data).Contains same) segment

/-- One true-s input and its actual original inverse and component-return caches.

The scalar readback keeps the retained reciprocal overlap as a value.
The domain certificate belongs to that same input, including time one,
where the actual input is zero and no affine image is required.
-/
@[expose] def Point (saved : LinearCharts curve one) {unit : GeometricApproximation}
    (paid : FiniteRay.PaidOverlap saved unit) (time : Rational) : Type 1 :=
  (input : {value : GeometricApproximation //
    (∀ stage, value.sample stage = Gaussian.Cast.Path.ofCoordinate (1 - time) * paid.reciprocal.sample stage) ∧
      ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (value.sample stage)}) ×
    ComponentCoordinates.InverseSamples saved.charts saved.component saved.data input.val input.property.2

/-- Cone one retained inverse-box input to true zero using the same original inverse constructor.

The source stream and its original box evidence are consumed as values.
Every new radial query keeps its actual scaled input and original source,
parameter and return caches, including radial zero.
-/
def prepareCone (saved : LinearCharts curve one) (source : GeometricApproximation)
    (contained : ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (source.sample stage))
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    (input : {value : GeometricApproximation //
      (∀ stage, value.sample stage = Gaussian.Cast.Path.ofCoordinate (1 - time) * source.sample stage) ∧
        ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (value.sample stage)}) ×
      ComponentCoordinates.InverseSamples saved.charts saved.component saved.data input.val input.property.2 :=
  let coefficient := GeometricApproximation.exact (Gaussian.Cast.Path.ofCoordinate (1 - time))
  let input := coefficient.mul source
  have samples (stage : Nat) : input.sample stage =
      Gaussian.Cast.Path.ofCoordinate (1 - time) * source.sample stage := rfl
  have actualInside (stage : Nat) :
      (saved.charts.inverseBox saved.component saved.data).Contains (input.sample stage) :=
    Eq.mpr (congrArg (saved.charts.inverseBox saved.component saved.data).Contains (samples stage))
      (radial_inside saved source contained time inside stage)
  let inverse := saved.charts.prepareInverse saved.component saved.data input actualInside
  ⟨⟨input, samples, actualInside⟩, inverse⟩

/-- A cone input retains twice its source scale weighted by the squared radial clock.

The radial coefficient is an exact program. Its zero movement scale
removes the source-center contribution from the original product's
movement scale, without changing the retained source or inverse cache.
-/
theorem prepareCone_input_errorScale (saved : LinearCharts curve one) (source : GeometricApproximation)
    (contained : ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (source.sample stage))
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    (prepareCone saved source contained time inside).1.val.errorScale =
      2 * (1 - time) ^ 2 * source.errorScale := by
  have castNorm (value : Rational) :
      Gaussian.Norm.Basic.normSq (Gaussian.Cast.Path.ofCoordinate value) = value ^ 2 := by
    simp only [-eq_self, -iff_self, Gaussian.Norm.Basic.normSq,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1
  change 2 * (0 * source.centerBound +
    Gaussian.Norm.Basic.normSq (Gaussian.Cast.Path.ofCoordinate (1 - time)) * source.errorScale) = _
  rewrite [castNorm (1 - time)]
  ring1

/-- Every unit-clock cone input has scale at most twice the same original source scale. -/
theorem prepareCone_input_errorScale_le (saved : LinearCharts curve one) (source : GeometricApproximation)
    (contained : ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (source.sample stage))
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    (prepareCone saved source contained time inside).1.val.errorScale ≤ 2 * source.errorScale := by
  have complement : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Order.Arithmetic.sub_nonneg_direct inside.2,
      (Order.Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by ring1)⟩
  have squared : (1 - time) ^ 2 ≤ 1 :=
    (Order.Arithmetic.pow_le_pow_direct complement.1 complement.2 2).trans_eq (by decide)
  have scaled : 2 * (1 - time) ^ 2 ≤ 2 :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squared (by decide : (0 : Rational) ≤ 2)).trans_eq
      (Fraction.Field.mul_one_direct 2)
  exact (prepareCone_input_errorScale saved source contained time inside).trans_le
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct scaled source.errorScale_nonneg)

/-- Construct one original inverse cache at the actual linearly decreasing reciprocal input. -/
def preparePoint (saved : LinearCharts curve one) {unit : GeometricApproximation}
    (paid : FiniteRay.PaidOverlap saved unit) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    Point saved paid time :=
  prepareCone saved paid.reciprocal paid.reciprocal_inside time inside

/-- Retain the SAME reciprocal overlap input before preparing its original inverse cache. -/
def prepareFirst (saved : LinearCharts curve one) {unit : GeometricApproximation}
    (paid : FiniteRay.PaidOverlap saved unit) : Point saved paid 0 :=
  let input := paid.reciprocal
  have samples (stage : Nat) : input.sample stage =
      Gaussian.Cast.Path.ofCoordinate (1 - (0 : Rational)) * paid.reciprocal.sample stage :=
    (Gaussian.Basic.one_mul _).symm
  let inverse := saved.charts.prepareInverse saved.component saved.data input paid.reciprocal_inside
  ⟨⟨input, samples, paid.reciprocal_inside⟩, inverse⟩

/-- Retain exact true s=0 and its actual original inverse cache, without forming an affine reciprocal of zero. -/
def prepareLast (saved : LinearCharts curve one) {unit : GeometricApproximation}
    (paid : FiniteRay.PaidOverlap saved unit) : Point saved paid 1 :=
  let input := GeometricApproximation.exact 0
  have samples (stage : Nat) : input.sample stage =
      Gaussian.Cast.Path.ofCoordinate (1 - (1 : Rational)) * paid.reciprocal.sample stage :=
    (Gaussian.Basic.zero_mul _).symm
  have contained (stage : Nat) :
      (saved.charts.inverseBox saved.component saved.data).Contains (input.sample stage) :=
    Eq.mpr (congrArg (saved.charts.inverseBox saved.component saved.data).Contains (samples stage))
      (radial_inside saved paid.reciprocal paid.reciprocal_inside 1 (by constructor <;> decide) stage)
  let inverse := saved.charts.prepareInverse saved.component saved.data input contained
  ⟨⟨input, samples, contained⟩, inverse⟩

namespace Point

variable {saved : LinearCharts curve one} {unit : GeometricApproximation}
  {paid : FiniteRay.PaidOverlap saved unit} {time : Rational}

/-- Read the same retained true reciprocal-coordinate input. -/
@[expose] def input (point : Point saved paid time) : GeometricApproximation := point.1.val

/-- Read its actual original inverse and component return. -/
@[expose] def inverse (point : Point saved paid time) :
    ComponentCoordinates.InverseSamples saved.charts saved.component saved.data point.input point.1.property.2 :=
  point.2

/-- Every original true-s reading is the complete retained radial path at its supplied clock. -/
theorem input_sample (point : Point saved paid time) (stage : Nat) :
    point.input.sample stage =
      Gaussian.Cast.Path.ofCoordinate (1 - time) * paid.reciprocal.sample stage := point.1.property.1 stage

/-- The complete true-s name is the actual scalar multiple of the SAME retained reciprocal overlap. -/
def input_named (point : Point saved paid time) :
    NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate (1 - time)))
        (CoherentNamed.ofApproximation paid.reciprocal.toApproximation)).name point.input.toApproximation.toNamed := by
  let coefficient := GeometricApproximation.exact (Gaussian.Cast.Path.ofCoordinate (1 - time))
  have original := Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
    coefficient.toApproximation paid.reciprocal.toApproximation point.input.toApproximation point.1.property.1
  exact (Congruence.coherentMul_respects
    (CoherentNamed.Coherence.exact (Gaussian.Cast.Path.ofCoordinate (1 - time)))
    (CoherentNamed.ofApproximation coefficient.toApproximation)
    (CoherentNamed.ofApproximation paid.reciprocal.toApproximation)
    (CoherentNamed.ofApproximation paid.reciprocal.toApproximation)
    (Evaluation.Geometric.exact_equivalent _) (NamedEquivalent.refl _)).trans original

/-- Independent observations retain their two actual reciprocal-overlap readings. -/
theorem input_increment {firstTime lastTime : Rational}
    (first : Point saved paid firstTime) (last : Point saved paid lastTime) (firstStage lastStage : Nat) :
    last.input.sample lastStage - first.input.sample firstStage =
      Gaussian.Cast.Path.ofCoordinate (1 - lastTime) * paid.reciprocal.sample lastStage -
        Gaussian.Cast.Path.ofCoordinate (1 - firstTime) * paid.reciprocal.sample firstStage :=
  congrArg₂ (fun output base : Canonical => output - base)
    (last.input_sample lastStage) (first.input_sample firstStage)

/-- A shared observation stage gives the actual negative radial tangent on the retained overlap stream. -/
theorem input_increment_same {firstTime lastTime : Rational}
    (first : Point saved paid firstTime) (last : Point saved paid lastTime) (stage : Nat) :
    last.input.sample stage - first.input.sample stage =
      Gaussian.Cast.Path.ofCoordinate (firstTime - lastTime) * paid.reciprocal.sample stage := by
  refine (input_increment first last stage stage).trans ?_
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1

/-- The original true-s program is zero at the retained apex. -/
theorem apex_input (point : Point saved paid 1) (stage : Nat) : point.input.sample stage = 0 :=
  (point.input_sample stage).trans (Gaussian.Basic.zero_mul _)

/-- The same original component parameter is zero at the apex, without an affine image at infinity. -/
theorem apex_parameter (point : Point saved paid 1) (stage : Nat) : point.inverse.parameter.sample stage = 0 :=
  (point.inverse.parameter_sample stage).trans
    ((congrArg (fun value : Canonical => value * point.inverse.source.unit.sample stage)
      (point.apex_input stage)).trans (Gaussian.Basic.zero_mul _))

/-- Retain an actual apex input and its complete inverse cache under another paid radial source.

Only the zero-clock sample equation changes. The original input, source
inverse, parameter and return values are reused, with their same box
certificate, so no new inverse or root query is prepared.
-/
def atApex {other : GeometricApproximation} {otherPaid : FiniteRay.PaidOverlap saved other}
    (point : Point saved paid 1) : Point saved otherPaid 1 :=
  have samples (stage : Nat) : point.input.sample stage =
      Gaussian.Cast.Path.ofCoordinate (1 - (1 : Rational)) * otherPaid.reciprocal.sample stage :=
    (point.apex_input stage).trans (Gaussian.Basic.zero_mul _).symm
  ⟨⟨point.input, samples, point.1.property.2⟩, point.inverse⟩

/-- Apex retagging retains the whole actual input object. -/
theorem atApex_input {other : GeometricApproximation} {otherPaid : FiniteRay.PaidOverlap saved other}
    (point : Point saved paid 1) : (point.atApex (otherPaid := otherPaid)).input = point.input := by rfl

/-- Apex retagging retains the same complete original inverse cache. -/
theorem atApex_inverse {other : GeometricApproximation} {otherPaid : FiniteRay.PaidOverlap saved other}
    (point : Point saved paid 1) : HEq (point.atApex (otherPaid := otherPaid)).inverse point.inverse := by rfl

/-- The exact original input/product floors and paired affine image away from the apex. -/
@[expose] def Images (point : Point saved paid time) : Type 1 :=
  (sourceApart : Process.Apart.Possible.PossibleApart
    (CoherentNamed.ofApproximation point.input.toApproximation).name.process) ×
  (parameterApart : Process.Apart.Possible.PossibleApart
    (CoherentNamed.ofApproximation point.inverse.parameter.toApproximation).name.process) ×
    ComponentCoordinates.InverseImages point.inverse sourceApart parameterApart

/-- Derive original image eligibility from this actual retained clock and original input bounds. -/
def prepareImages (point : Point saved paid time) (inside : 0 ≤ time ∧ time ≤ 1) (before : time ≠ 1) :
    Images point := by
  have positiveClock : 0 < 1 - time :=
    Order.Arithmetic.sub_pos_direct (lt_of_le_of_ne inside.2 before)
  let lower := (1 - time) ^ 2 * paid.reciprocalApart.lowerSq
  have positive : 0 < lower := Order.Arithmetic.mul_pos_direct
    (Order.Arithmetic.pow_pos_direct positiveClock 2) paid.reciprocalApart.positive
  let sourceApart := point.input.possibleApart lower positive (by
    intro stage
    have original := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (paid.reciprocal.sample_lower paid.reciprocalApart stage)
      (Order.Arithmetic.sq_nonneg_direct (1 - time))
    have actual := (congrArg Gaussian.Norm.Basic.normSq (point.input_sample stage)).trans
      ((Gaussian.Norm.Basic.normSq_mul _ _).trans
        (congrArg (fun coefficient : Rational =>
          coefficient * Gaussian.Norm.Basic.normSq (paid.reciprocal.sample stage))
            ((Gaussian.Norm.Basic.normSq_eq_canonical (Gaussian.Cast.Path.ofCoordinate (1 - time))).trans
              (Gaussian.Cast.ofCoordinate_normSq (1 - time)))))
    exact original.trans_eq actual.symm)
  let unitApart := point.inverse.source.unitPossibleApart
  let parameterApart := point.inverse.parameterPossibleApart sourceApart unitApart
  let images := point.inverse.prepareImages sourceApart parameterApart
  exact ⟨sourceApart, parameterApart, images⟩

namespace Images

variable {point : Point saved paid time}

/-- Read the retained original paired inverse-image cache. -/
@[expose] def original (images : Images point) :
    ComponentCoordinates.InverseImages point.inverse images.1 images.2.1 := images.2.2

/-- At the overlap, both actual inverse-image channels agree with the SAME retained finite terminal.

The two original reciprocal sample laws provide the input comparison.
The existing inverse-image operation consumes the actual retained finite
input and terminal directly; neither image owner is replaced or prepared again.
-/
def overlap (point : Point saved paid 0) (images : Images point) :
    NamedEquivalent images.original.names.image.1.name paid.finite.terminal.image.1.name ×
      NamedEquivalent images.original.names.image.2.name paid.finite.terminal.image.2.name := by
  have second (stage : Nat) : images.original.samples.reciprocal.sample stage = 1 / paid.reciprocal.sample stage :=
    (images.original.samples.reciprocal_sample stage).trans
      (congrArg (fun value : Canonical => 1 / value)
        ((point.input_sample stage).trans (Gaussian.Basic.one_mul _)))
  have same := paid.finite.input.reciprocal_involution_of_samples paid.apart paid.reciprocal
    images.original.samples.reciprocal paid.reciprocal_sample second
  exact images.original.equivalent_of_inputs one paid.finite.input paid.finite.terminal same

end Images

end Point

/-- The actual reciprocal of one finite cross-query, its original inverse caches and both finite-channel comparisons.

The two paid north overlaps remain the parents. The original finite query
is retained through its same cofinal tail; the inverse source, return and
image caches are materialized once before radial query callbacks.
-/
@[expose] def CrossSource (saved : LinearCharts curve one) {first last : GeometricApproximation}
    (left : FiniteRay.PaidOverlap saved first) (right : FiniteRay.PaidOverlap saved last) {time : Rational}
    (point : AffinePath.Point saved left.finite.input right.finite.input time) (floor : Nat) (lower : Rational) :
    Type 1 :=
  (tail : {value : GeometricApproximation.ApartTail point.input //
    value.1 = floor ∧ value.2.lowerSq = lower}) ×
  (reciprocal : {value : GeometricApproximation // value = tail.val.samples.reciprocal tail.val.2 ∧
    ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (value.sample stage)}) ×
  ((sourceApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation reciprocal.val.toApproximation).name.process) ×
    (inverse : ComponentCoordinates.InverseSamples saved.charts saved.component saved.data
      reciprocal.val reciprocal.property.2) ×
    (parameterApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation inverse.parameter.toApproximation).name.process) ×
    (images : ComponentCoordinates.InverseImages inverse sourceApart parameterApart) ×
    (NamedEquivalent images.names.image.1.name point.terminal.image.1.name ×
      NamedEquivalent images.names.image.2.name point.terminal.image.2.name))

namespace CrossSource

variable {saved : LinearCharts curve one} {first last : GeometricApproximation}
  {left : FiniteRay.PaidOverlap saved first} {right : FiniteRay.PaidOverlap saved last} {time : Rational}
  {point : AffinePath.Point saved left.finite.input right.finite.input time} {floor : Nat} {lower : Rational}

/-- Read the retained cofinal apartness tail at the supplied floor and lower bound. -/
@[expose] def tail (source : CrossSource saved left right point floor lower) :
    {value : GeometricApproximation.ApartTail point.input // value.1 = floor ∧ value.2.lowerSq = lower} :=
  source.1

/-- Read the retained reciprocal stream of the tail and its inverse-box containment. -/
@[expose] def reciprocal (source : CrossSource saved left right point floor lower) :
    {value : GeometricApproximation // value = source.tail.val.samples.reciprocal source.tail.val.2 ∧
      ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (value.sample stage)} :=
  source.2.1

/-- Read the candidate apartness derived for the retained reciprocal stream. -/
@[expose] def sourceApart (source : CrossSource saved left right point floor lower) :
    Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation source.reciprocal.val.toApproximation).name.process :=
  source.2.2.1

/-- Read the original inverse and component-return caches on the retained reciprocal stream. -/
@[expose] def inverse (source : CrossSource saved left right point floor lower) :
    ComponentCoordinates.InverseSamples saved.charts saved.component saved.data
      source.reciprocal.val source.reciprocal.property.2 :=
  source.2.2.2.1

/-- Read the candidate apartness derived for the inverse product parameter. -/
@[expose] def parameterApart (source : CrossSource saved left right point floor lower) :
    Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation source.inverse.parameter.toApproximation).name.process :=
  source.2.2.2.2.1

/-- Read the original paired inverse-image cache over the retained inverse. -/
@[expose] def images (source : CrossSource saved left right point floor lower) :
    ComponentCoordinates.InverseImages source.inverse source.sourceApart source.parameterApart :=
  source.2.2.2.2.2.1

/-- Read both channel comparisons linking the inverse images to the supplied finite terminal. -/
@[expose] def comparisons (source : CrossSource saved left right point floor lower) :
    NamedEquivalent source.images.names.image.1.name point.terminal.image.1.name ×
      NamedEquivalent source.images.names.image.2.name point.terminal.image.2.name :=
  source.2.2.2.2.2.2

end CrossSource

/-- Prepare the original reciprocal seam from a paid lower bound on the actual finite input.

The original finite query and both overlap parents remain retained values.
One cofinal tail, reciprocal, inverse and paired image cache are prepared
in that order; the same numerical floor pays the original inverse box.
-/
def prepareCrossSourceOfLower (saved : LinearCharts curve one) {first last : GeometricApproximation}
    (left : FiniteRay.PaidOverlap saved first) (right : FiniteRay.PaidOverlap saved last)
    (floor : Nat) (lower : Rational) (positive : 0 < lower)
    (radiusPaid : saved.radius ^ 2 / 4 ≤ lower) {time : Rational}
    (point : AffinePath.Point saved left.finite.input right.finite.input time)
    (bounded : ∀ stage, lower ≤ Gaussian.Norm.Basic.normSq (point.input.sample (max floor stage))) :
    CrossSource saved left right point floor lower := by
  let tail := GeometricApproximation.ApartTail.ofLower point.input floor lower positive bounded
  let reciprocal := tail.samples.reciprocal tail.2
  have contained (stage : Nat) :
      (saved.charts.inverseBox saved.component saved.data).Contains (reciprocal.sample stage) := by
    have actual : reciprocal.sample stage = (point.input.sample (max floor stage))⁻¹ :=
      (tail.samples.reciprocal_sample_inv tail.2 stage).trans
        (congrArg (fun value : Canonical => value⁻¹) (point.input.tail_sample floor stage))
    exact Eq.mpr (congrArg (saved.charts.inverseBox saved.component saved.data).Contains actual)
      (saved.reciprocal_inside_of_norm_lower _ (radiusPaid.trans (bounded stage)))
  let sourceApart := tail.samples.reciprocal_possibleApart_of_samples tail.2 reciprocal
    (tail.samples.reciprocal_sample tail.2)
  let inverse := saved.charts.prepareInverse saved.component saved.data reciprocal contained
  let parameterApart := inverse.parameterPossibleApart sourceApart inverse.source.unitPossibleApart
  let images := inverse.prepareImages sourceApart parameterApart
  have twice := tail.samples.reciprocal_involution_of_samples tail.2 reciprocal images.samples.reciprocal
    (tail.samples.reciprocal_sample tail.2) (images.samples.reciprocal_sample)
  have original := twice.trans (point.input.tail_equivalent floor).symm
  let comparisons := images.equivalent_of_inputs one point.input point.terminal original
  exact ⟨⟨tail, rfl, rfl⟩, ⟨reciprocal, rfl, contained⟩,
    ⟨sourceApart, inverse, parameterApart, images, comparisons⟩⟩

/-- Construct the curved reciprocal seam from the actual finite cross-query and its two original payments. -/
def prepareCrossSource (saved : LinearCharts curve one) {first last : GeometricApproximation}
    (left : FiniteRay.PaidOverlap saved first) (right : FiniteRay.PaidOverlap saved last)
    (same : ∀ stage, last.sample stage = first.sample stage)
    (floor : {value : Nat // left.tail.1 ≤ value ∧ right.tail.1 ≤ value})
    (lower : {value : Rational // value = FiniteRay.PaidOverlap.crossLower left right}) {time : Rational}
    (point : AffinePath.Point saved left.finite.input right.finite.input time) (inside : 0 ≤ time ∧ time ≤ 1) :
    CrossSource saved left right point floor.val lower.val := by
  have positive : 0 < lower.val :=
    Eq.mpr (congrArg (fun value : Rational => 0 < value) lower.property)
      (FiniteRay.PaidOverlap.crossLower_positive left right)
  have bounded (stage : Nat) :
      lower.val ≤ Gaussian.Norm.Basic.normSq (point.input.sample (max floor.val stage)) :=
    lower.property.trans_le (FiniteRay.PaidOverlap.cross_input_lower left right same point inside
      (max floor.val stage) (floor.property.1.trans (Nat.Order.le_max_left _ _))
        (floor.property.2.trans (Nat.Order.le_max_left _ _)))
  have quarter : saved.radius ^ 2 / 4 ≤ saved.radius ^ 2 :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (by decide : (4 : Rational)⁻¹ ≤ 1) (Order.Arithmetic.sq_nonneg_direct saved.radius)).trans_eq
        (Fraction.Field.mul_one_direct _)
  have radiusPaid : saved.radius ^ 2 / 4 ≤ lower.val :=
    quarter.trans ((FiniteRay.PaidOverlap.crossLower_paid left right).trans_eq lower.property.symm)
  exact prepareCrossSourceOfLower saved left right floor.val lower.val positive radiusPaid point bounded

/-- The cross-source true coordinate is the reciprocal of the same original finite query at its retained floor. -/
theorem crossSource_sample (saved : LinearCharts curve one) {first last : GeometricApproximation}
    {left : FiniteRay.PaidOverlap saved first} {right : FiniteRay.PaidOverlap saved last} {time : Rational}
    {point : AffinePath.Point saved left.finite.input right.finite.input time} {floor : Nat} {lower : Rational}
    (source : CrossSource saved left right point floor lower) (stage : Nat) :
    source.reciprocal.val.sample stage = (point.input.sample (max floor stage))⁻¹ :=
  ((congrArg (fun value : GeometricApproximation => value.sample stage) source.reciprocal.property.1).trans
    (source.tail.val.samples.reciprocal_sample_inv source.tail.val.2 stage)).trans
      (congrArg (fun value : Canonical => value⁻¹)
        ((point.input.tail_sample source.tail.val.1 stage).trans
          (congrArg (fun bound : Nat => point.input.sample (max bound stage)) source.tail.property.1)))

/-- A retained cross-source input has the exact scale of its same certified reciprocal.

The reciprocal cache identity and its original tail's lower-square
certificate determine this scalar field. Clamping at the retained floor
preserves the finite input scale; no inverse or query is prepared again.
-/
theorem crossSource_errorScale (saved : LinearCharts curve one) {first last : GeometricApproximation}
    {left : FiniteRay.PaidOverlap saved first} {right : FiniteRay.PaidOverlap saved last} {time : Rational}
    {point : AffinePath.Point saved left.finite.input right.finite.input time} {floor : Nat} {lower : Rational}
    (source : CrossSource saved left right point floor lower) :
    source.reciprocal.val.errorScale = 2 * point.input.errorScale / (lower * lower) := by
  have original := congrArg (fun value : GeometricApproximation => value.errorScale) source.reciprocal.property.1
  change source.reciprocal.val.errorScale = 2 * point.input.errorScale /
    (source.tail.val.2.lowerSq * source.tail.val.2.lowerSq) at original
  exact original.trans (congrArg
    (fun value : Rational => 2 * point.input.errorScale / (value * value)) source.tail.property.2)

/-- The original inverse caches at supplied ordered radial clocks of one retained inverse-box input. -/
@[expose] def ConeRow (saved : LinearCharts curve one) (source : GeometricApproximation) {depth : Nat}
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) : Type _ :=
  DependentProduct times.val (fun position =>
    (input : {value : GeometricApproximation //
      (∀ stage, value.sample stage = Gaussian.Cast.Path.ofCoordinate (1 - (times.get position).parameter) *
        source.sample stage) ∧
        ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (value.sample stage)}) ×
      ComponentCoordinates.InverseSamples saved.charts saved.component saved.data input.val input.property.2)

/-- Cone the saved curved seam to the supplied actual pole, preserving both complete endpoint inverse caches.

The source inverse is reused at radial zero, and the actual retained pole
inverse is reused at radial one. Only genuine interior clock occurrences
call the original inverse producer, consuming the same reciprocal source.
-/
def prepareConeRow (saved : LinearCharts curve one) (source : GeometricApproximation)
    (contained : ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (source.sample stage))
    (inverse : ComponentCoordinates.InverseSamples saved.charts saved.component saved.data source contained)
    {unit : GeometricApproximation}
    {paid : FiniteRay.PaidOverlap saved unit} (apex : Point saved paid 1) {depth : Nat}
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    ConeRow saved source times :=
  DependentProduct.ofFn times.val (fun position =>
    let clock := times.get position
    if atFirst : position = times.first then
      have atZero : clock.parameter = 0 :=
        congrArg Subdivision.Endpoint.parameter ((congrArg times.get atFirst).trans times.get_first)
      have samples (stage : Nat) : source.sample stage =
          Gaussian.Cast.Path.ofCoordinate (1 - clock.parameter) * source.sample stage := by
        rewrite [atZero]
        exact (Gaussian.Basic.one_mul _).symm
      ⟨⟨source, samples, contained⟩, inverse⟩
    else if atLast : position = times.last then
      have atOne : clock.parameter = 1 :=
        congrArg Subdivision.Endpoint.parameter ((congrArg times.get atLast).trans times.get_last)
      have samples (stage : Nat) : apex.input.sample stage =
          Gaussian.Cast.Path.ofCoordinate (1 - clock.parameter) * source.sample stage := by
        rewrite [atOne]
        exact (apex.apex_input stage).trans (Gaussian.Basic.zero_mul _).symm
      ⟨⟨apex.input, samples, apex.1.property.2⟩, apex.inverse⟩
    else prepareCone saved source contained clock.parameter clock.inside)

/-- Every cone query retains the actual curved reciprocal cross-path at its original clock and floor. -/
theorem coneRow_sample (saved : LinearCharts curve one) {first last : GeometricApproximation}
    {left : FiniteRay.PaidOverlap saved first} {right : FiniteRay.PaidOverlap saved last} {time : Rational}
    {point : AffinePath.Point saved left.finite.input right.finite.input time} {floor : Nat} {lower : Rational}
    {source : CrossSource saved left right point floor lower} {depth : Nat}
    {times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩}
    (row : ConeRow saved source.reciprocal.val times) (position : Fin times.val.length) (stage : Nat) :
    (DependentProduct.get times.val row position).1.val.sample stage =
      Gaussian.Cast.Path.ofCoordinate (1 - (times.get position).parameter) *
        (point.input.sample (max floor stage))⁻¹ :=
  ((DependentProduct.get times.val row position).1.property.1 stage).trans
    (congrArg (Gaussian.Cast.Path.ofCoordinate (1 - (times.get position).parameter) * ·)
      (crossSource_sample saved source stage))

/-- The first prepared cone occurrence reuses the complete retained seam inverse. -/
private theorem prepareConeRow_first_read (saved : LinearCharts curve one) (source : GeometricApproximation)
    (contained : ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (source.sample stage))
    (inverse : ComponentCoordinates.InverseSamples saved.charts saved.component saved.data source contained)
    {unit : GeometricApproximation}
    {paid : FiniteRay.PaidOverlap saved unit} (apex : Point saved paid 1) {depth : Nat}
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    (DependentProduct.get times.val (prepareConeRow saved source contained inverse apex times) times.first).1.val =
      source ∧
    HEq (DependentProduct.get times.val (prepareConeRow saved source contained inverse apex times) times.first).2
      inverse := by
  let actual := DependentProduct.get times.val (prepareConeRow saved source contained inverse apex times) times.first
  have atZero : (times.get times.first).parameter = 0 :=
    congrArg Subdivision.Endpoint.parameter times.get_first
  have samples (stage : Nat) : source.sample stage =
      Gaussian.Cast.Path.ofCoordinate (1 - (times.get times.first).parameter) * source.sample stage := by
    rewrite [atZero]
    exact (Gaussian.Basic.one_mul _).symm
  let expected :
      (input : {value : GeometricApproximation //
        (∀ stage, value.sample stage =
          Gaussian.Cast.Path.ofCoordinate (1 - (times.get times.first).parameter) * source.sample stage) ∧
        ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (value.sample stage)}) ×
        ComponentCoordinates.InverseSamples saved.charts saved.component saved.data input.val input.property.2 :=
    ⟨⟨source, samples, contained⟩, inverse⟩
  have branch : actual = expected := by
    dsimp only [actual, prepareConeRow]
    exact (DependentProduct.get_ofFn times.val _ times.first).trans (dite_eq_left rfl)
  exact ⟨congrArg (fun node => node.1.val) branch,
    Eq.rec (motive := fun node _ => HEq actual.2 node.2) HEq.rfl branch⟩

/-- The first prepared cone occurrence reuses the same complete supplied inverse cache. -/
theorem prepareConeRow_first_inverse (saved : LinearCharts curve one) (source : GeometricApproximation)
    (contained : ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (source.sample stage))
    (inverse : ComponentCoordinates.InverseSamples saved.charts saved.component saved.data source contained)
    {unit : GeometricApproximation}
    {paid : FiniteRay.PaidOverlap saved unit} (apex : Point saved paid 1) {depth : Nat}
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    HEq (DependentProduct.get times.val (prepareConeRow saved source contained inverse apex times) times.first).2
      inverse :=
  (prepareConeRow_first_read saved source contained inverse apex times).2

/-- The first prepared cone occurrence retains the same whole supplied input object. -/
theorem prepareConeRow_first_input (saved : LinearCharts curve one) (source : GeometricApproximation)
    (contained : ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (source.sample stage))
    (inverse : ComponentCoordinates.InverseSamples saved.charts saved.component saved.data source contained)
    {unit : GeometricApproximation}
    {paid : FiniteRay.PaidOverlap saved unit} (apex : Point saved paid 1) {depth : Nat}
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    (DependentProduct.get times.val (prepareConeRow saved source contained inverse apex times) times.first).1.val =
      source :=
  (prepareConeRow_first_read saved source contained inverse apex times).1

/-- The last prepared cone occurrence reuses the same complete actual pole inverse. -/
private theorem prepareConeRow_last_read (saved : LinearCharts curve one) (source : GeometricApproximation)
    (contained : ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (source.sample stage))
    (inverse : ComponentCoordinates.InverseSamples saved.charts saved.component saved.data source contained)
    {unit : GeometricApproximation}
    {paid : FiniteRay.PaidOverlap saved unit} (apex : Point saved paid 1) {depth : Nat}
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    (DependentProduct.get times.val (prepareConeRow saved source contained inverse apex times) times.last).1.val =
      apex.input ∧
    HEq (DependentProduct.get times.val (prepareConeRow saved source contained inverse apex times) times.last).2
      apex.inverse := by
  have zeroNeOne : (0 : Rational) ≠ 1 := by decide
  have notFirst : times.last ≠ times.first :=
    Ne.symm (times.first_ne_last (fun same =>
      zeroNeOne (congrArg Subdivision.Endpoint.parameter same)))
  let actual := DependentProduct.get times.val (prepareConeRow saved source contained inverse apex times) times.last
  have atOne : (times.get times.last).parameter = 1 :=
    congrArg Subdivision.Endpoint.parameter times.get_last
  have samples (stage : Nat) : apex.input.sample stage =
      Gaussian.Cast.Path.ofCoordinate (1 - (times.get times.last).parameter) * source.sample stage := by
    rewrite [atOne]
    exact (apex.apex_input stage).trans (Gaussian.Basic.zero_mul _).symm
  let expected :
      (input : {value : GeometricApproximation //
        (∀ stage, value.sample stage =
          Gaussian.Cast.Path.ofCoordinate (1 - (times.get times.last).parameter) * source.sample stage) ∧
        ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (value.sample stage)}) ×
        ComponentCoordinates.InverseSamples saved.charts saved.component saved.data input.val input.property.2 :=
    ⟨⟨apex.input, samples, apex.1.property.2⟩, apex.inverse⟩
  have branch : actual = expected := by
    dsimp only [actual, prepareConeRow]
    exact (DependentProduct.get_ofFn times.val _ times.last).trans
      ((dite_eq_right notFirst).trans (dite_eq_left rfl))
  exact ⟨congrArg (fun node => node.1.val) branch,
    Eq.rec (motive := fun node _ => HEq actual.2 node.2) HEq.rfl branch⟩

/-- The last prepared cone occurrence reuses the same complete supplied inverse cache. -/
theorem prepareConeRow_last_inverse (saved : LinearCharts curve one) (source : GeometricApproximation)
    (contained : ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (source.sample stage))
    (inverse : ComponentCoordinates.InverseSamples saved.charts saved.component saved.data source contained)
    {unit : GeometricApproximation}
    {paid : FiniteRay.PaidOverlap saved unit} (apex : Point saved paid 1) {depth : Nat}
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    HEq (DependentProduct.get times.val (prepareConeRow saved source contained inverse apex times) times.last).2
      apex.inverse :=
  (prepareConeRow_last_read saved source contained inverse apex times).2

/-- The last prepared cone occurrence retains the same whole supplied input object. -/
theorem prepareConeRow_last_input (saved : LinearCharts curve one) (source : GeometricApproximation)
    (contained : ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (source.sample stage))
    (inverse : ComponentCoordinates.InverseSamples saved.charts saved.component saved.data source contained)
    {unit : GeometricApproximation}
    {paid : FiniteRay.PaidOverlap saved unit} (apex : Point saved paid 1) {depth : Nat}
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    (DependentProduct.get times.val (prepareConeRow saved source contained inverse apex times) times.last).1.val =
      apex.input :=
  (prepareConeRow_last_read saved source contained inverse apex times).1

section ConeEndpoints

variable {saved : LinearCharts curve one}

/-- An original cone row retains its whole supplied overlap inverse and the same original pole inverse.

This subtype adds only the four endpoint readbacks to the original cone
product. Its radial word, inputs and inverse caches are those stored in
that product, rather than new points inferred from their sample equations.
-/
@[expose] def Cone (source : GeometricApproximation)
    (contained : ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (source.sample stage))
    (inverse : ComponentCoordinates.InverseSamples saved.charts saved.component saved.data source contained)
    {unit : GeometricApproximation} {paid : FiniteRay.PaidOverlap saved unit}
    (apex : Point saved paid 1) {radialDepth : Nat}
    (times : Subdivision.EndpointWord radialDepth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    Type 1 :=
  {row : ConeRow saved source times //
    (DependentProduct.get times.val row times.first).1.val = source ∧
    HEq (DependentProduct.get times.val row times.first).2 inverse ∧
    (DependentProduct.get times.val row times.last).1.val = apex.input ∧
    HEq (DependentProduct.get times.val row times.last).2 apex.inverse}

namespace Cone

/-- Prepare the original cone once and retain its existing whole endpoint readbacks. -/
def prepare (source : GeometricApproximation)
    (contained : ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (source.sample stage))
    (inverse : ComponentCoordinates.InverseSamples saved.charts saved.component saved.data source contained)
    {unit : GeometricApproximation} {paid : FiniteRay.PaidOverlap saved unit}
    (apex : Point saved paid 1) {radialDepth : Nat}
    (times : Subdivision.EndpointWord radialDepth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    Cone source contained inverse apex times :=
  let row := prepareConeRow saved source contained inverse apex times
  ⟨row, prepareConeRow_first_input saved source contained inverse apex times,
    prepareConeRow_first_inverse saved source contained inverse apex times,
    prepareConeRow_last_input saved source contained inverse apex times,
    prepareConeRow_last_inverse saved source contained inverse apex times⟩

variable {source : GeometricApproximation}
  {contained : ∀ stage, (saved.charts.inverseBox saved.component saved.data).Contains (source.sample stage)}
  {inverse : ComponentCoordinates.InverseSamples saved.charts saved.component saved.data source contained}
  {unit : GeometricApproximation} {paid : FiniteRay.PaidOverlap saved unit}
  {apex : Point saved paid 1} {radialDepth : Nat}
  {times : Subdivision.EndpointWord radialDepth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩}
  (row : Cone source contained inverse apex times)

/-- The first radial query is the whole supplied source input. -/
theorem first_input : (DependentProduct.get times.val row.val times.first).1.val = source := row.property.1

/-- The first radial query retains the whole supplied original overlap inverse. -/
theorem first_inverse : HEq (DependentProduct.get times.val row.val times.first).2 inverse := row.property.2.1

/-- The last radial query is the whole same original pole input. -/
theorem last_input : (DependentProduct.get times.val row.val times.last).1.val = apex.input := row.property.2.2.1

/-- The last radial query retains the whole same original pole inverse. -/
theorem last_inverse : HEq (DependentProduct.get times.val row.val times.last).2 apex.inverse :=
  row.property.2.2.2

end Cone

end ConeEndpoints

/-- The actual inverse overlap query and its two retained affine image channels. -/
@[expose] def Overlap (saved : LinearCharts curve one) {unit : GeometricApproximation}
    (paid : FiniteRay.PaidOverlap saved unit) : Type 1 :=
  (point : {value : Point saved paid 0 // value.input = paid.reciprocal}) × point.val.Images

/-- Prepare the inverse overlap once from the supplied finite input and its single reciprocal cache. -/
def prepareOverlap (saved : LinearCharts curve one) {unit : GeometricApproximation}
    (paid : FiniteRay.PaidOverlap saved unit) : Overlap saved paid :=
  let first := prepareFirst saved paid
  let images := first.prepareImages (by constructor <;> decide) (by decide)
  ⟨⟨first, rfl⟩, images⟩

/-- Reuse the complete original inverse endpoint values at either end of the ordered word. -/
def pointAt (saved : LinearCharts curve one) {unit : GeometricApproximation}
    (paid : FiniteRay.PaidOverlap saved unit) (first : Point saved paid 0) (last : Point saved paid 1)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) : Point saved paid time :=
  if zero : time = 0 then Eq.mpr (congrArg (Point saved paid) zero) first
  else if unitClock : time = 1 then Eq.mpr (congrArg (Point saved paid) unitClock) last
  else preparePoint saved paid time inside

/-- A scalar initial clock preserves the entire original inverse overlap query. -/
private theorem pointAt_zero (saved : LinearCharts curve one) {unit : GeometricApproximation}
    (paid : FiniteRay.PaidOverlap saved unit) (first : Point saved paid 0) (last : Point saved paid 1)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) (same : time = 0) :
    HEq (pointAt saved paid first last time inside) first := by
  cases same
  rfl

/-- A scalar final clock preserves the entire original inverse apex query. -/
private theorem pointAt_one (saved : LinearCharts curve one) {unit : GeometricApproximation}
    (paid : FiniteRay.PaidOverlap saved unit) (first : Point saved paid 0) (last : Point saved paid 1)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) (same : time = 1) :
    HEq (pointAt saved paid first last time inside) last := by
  cases same
  rfl

/-- One actual ordered original endpoint word of reciprocal queries, with both complete endpoints cached.

The first point also retains its actual two-channel affine image for the
finite overlap comparison. The final point retains only the true-s inverse
cache at zero. Every original occurrence, including both join views, remains.
-/
@[expose] def Word (saved : LinearCharts curve one) {unit : GeometricApproximation}
    (paid : FiniteRay.PaidOverlap saved unit) (depth : Nat) : Type 1 :=
  (first : {value : Point saved paid 0 // value.input = paid.reciprocal}) ×
  (firstImages : first.val.Images) ×
  ((last : {value : Point saved paid 1 // value.input = GeometricApproximation.exact 0}) ×
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) ×
    {value : DependentProduct times.val (fun index => Point saved paid (times.get index).parameter) //
      value = DependentProduct.ofFn times.val
        (fun index => pointAt saved paid first.val last.val (times.get index).parameter (times.get index).inside)})

/-- Build the original inverse word from both supplied complete endpoints and the same saved overlap images. -/
def Word.ofEndpoints (saved : LinearCharts curve one) {unit : GeometricApproximation}
    (paid : FiniteRay.PaidOverlap saved unit) (overlap : Overlap saved paid) (last : Point saved paid 1)
    (lastRead : last.input = GeometricApproximation.exact 0) (depth : Nat)
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    Word saved paid depth :=
  let first := overlap.1.val
  let nodes := DependentProduct.ofFn times.val
    (fun index => pointAt saved paid first last (times.get index).parameter (times.get index).inside)
  ⟨⟨first, overlap.1.property⟩, overlap.2, ⟨⟨last, lastRead⟩, times, ⟨nodes, rfl⟩⟩⟩

/-- Prepare the two original inverse endpoints and overlap image once before all ordered node callbacks. -/
def prepareWord (saved : LinearCharts curve one) {unit : GeometricApproximation}
    (paid : FiniteRay.PaidOverlap saved unit) (depth : Nat) : Word saved paid depth :=
  let overlap := prepareOverlap saved paid
  let last := prepareLast saved paid
  let times := Subdivision.EndpointWord.build depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩
  Word.ofEndpoints saved paid overlap last rfl depth times

namespace Word

variable {saved : LinearCharts curve one} {unit : GeometricApproximation}
  {paid : FiniteRay.PaidOverlap saved unit} {depth : Nat}

/-- Read the whole retained original overlap inverse point. -/
@[expose] def first (word : Word saved paid depth) : Point saved paid 0 :=
  word.1.val

/-- The first inverse query uses the SAME original reciprocal overlap value. -/
theorem first_input (word : Word saved paid depth) : word.first.input = paid.reciprocal :=
  word.1.property

/-- Read the actual original paired image cache used for the overlap comparison. -/
@[expose] def firstImages (word : Word saved paid depth) : word.first.Images :=
  word.2.1

/-- Read the whole retained original inverse point at true s=0. -/
@[expose] def last (word : Word saved paid depth) : Point saved paid 1 :=
  word.2.2.1.val

/-- The final inverse query uses exact true s=0. -/
theorem last_input (word : Word saved paid depth) : word.last.input = GeometricApproximation.exact 0 :=
  word.2.2.1.property

/-- Read the actual ordered clocks of this original dyadic word. -/
@[expose] def times (word : Word saved paid depth) :
    Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩ :=
  word.2.2.2.1

/-- Read the ordered dependent product of cached inverse queries at those clocks. -/
@[expose] def nodes (word : Word saved paid depth) :
    DependentProduct word.times.val (fun index => Point saved paid (word.times.get index).parameter) :=
  word.2.2.2.2.val

/-- Every stored inverse point is built by endpoint-aware clock selection from the retained endpoints. -/
theorem nodes_eq (word : Word saved paid depth) :
    word.nodes = DependentProduct.ofFn word.times.val
      (fun index => pointAt saved paid word.first word.last
        (word.times.get index).parameter (word.times.get index).inside) :=
  word.2.2.2.2.property

/-- Read one retained original inverse query without preparing its inverse or component return again. -/
@[expose] def get (word : Word saved paid depth) (index : Fin word.times.val.length) :
    Point saved paid (word.times.get index).parameter :=
  DependentProduct.get word.times.val word.nodes index

/-- Every stored inverse point is the original clock's whole cached value. -/
theorem get_eq (word : Word saved paid depth) (index : Fin word.times.val.length) :
    word.get index = pointAt saved paid word.first word.last (word.times.get index).parameter
      (word.times.get index).inside :=
  (congrArg (fun nodes => DependentProduct.get word.times.val nodes index) word.nodes_eq).trans
    (DependentProduct.get_ofFn word.times.val
      (fun entry => pointAt saved paid word.first word.last (word.times.get entry).parameter
        (word.times.get entry).inside) index)

/-- The first stored query is the whole original retained inverse overlap cache. -/
theorem get_first (word : Word saved paid depth) : HEq (word.get word.times.first) word.first :=
  (heq_of_eq (word.get_eq word.times.first)).trans
    (pointAt_zero saved paid word.first word.last _ (word.times.get word.times.first).inside
      (congrArg Subdivision.Endpoint.parameter word.times.get_first))

/-- The last stored query is the whole original retained true-s apex cache. -/
theorem get_last (word : Word saved paid depth) : HEq (word.get word.times.last) word.last :=
  (heq_of_eq (word.get_eq word.times.last)).trans
    (pointAt_one saved paid word.first word.last _ (word.times.get word.times.last).inside
      (congrArg Subdivision.Endpoint.parameter word.times.get_last))

/-- The actual two-channel finite/inverse join uses both retained original endpoints. -/
def overlap (word : Word saved paid depth) :
    NamedEquivalent word.firstImages.original.names.image.1.name paid.finite.terminal.image.1.name ×
      NamedEquivalent word.firstImages.original.names.image.2.name paid.finite.terminal.image.2.name :=
  Point.Images.overlap word.first word.firstImages

/-- The final original query is at true s=0 in its retained inverse owner. -/
theorem apex_input (word : Word saved paid depth) (stage : Nat) : word.last.input.sample stage = 0 :=
  word.last.apex_input stage

/-- Endpoint-based assembly retains the same complete supplied overlap point. -/
theorem ofEndpoints_first (overlap : Overlap saved paid) (last : Point saved paid 1)
    (lastRead : last.input = GeometricApproximation.exact 0)
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    (ofEndpoints saved paid overlap last lastRead depth times).first = overlap.1.val := by rfl

/-- Endpoint-based assembly retains the same complete supplied pole inverse. -/
theorem ofEndpoints_last_inverse (overlap : Overlap saved paid) (last : Point saved paid 1)
    (lastRead : last.input = GeometricApproximation.exact 0)
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    HEq (ofEndpoints saved paid overlap last lastRead depth times).last.inverse last.inverse := by rfl

/-- Endpoint-based assembly retains both supplied original overlap image channels. -/
theorem ofEndpoints_firstImages (overlap : Overlap saved paid) (last : Point saved paid 1)
    (lastRead : last.input = GeometricApproximation.exact 0)
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    HEq (ofEndpoints saved paid overlap last lastRead depth times).firstImages overlap.2 := by rfl

/-- Endpoint-based assembly retains the supplied whole pole input. -/
theorem ofEndpoints_last_input (overlap : Overlap saved paid) (last : Point saved paid 1)
    (lastRead : last.input = GeometricApproximation.exact 0)
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    (ofEndpoints saved paid overlap last lastRead depth times).last.input = last.input := by rfl

/-- Endpoint-based assembly retains the same complete supplied clock word. -/
theorem ofEndpoints_times (overlap : Overlap saved paid) (last : Point saved paid 1)
    (lastRead : last.input = GeometricApproximation.exact 0)
    (times : Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    (ofEndpoints saved paid overlap last lastRead depth times).times = times := by rfl

/-- The cofinal observation views of every original radial query, retaining each original input as their parent. -/
@[expose] def Observations (word : Word saved paid depth) (floor : Nat) : Type _ :=
  DependentProduct word.times.val (fun position =>
    let point := word.get position
    (input : {value : GeometricApproximation // value = point.input.tail floor}) ×
      Equivalence.Equivalent input.val.toApproximation point.input.toApproximation)

/-- Retain observation tails and their actual operational comparisons without preparing any inverse again. -/
def prepareObservations (word : Word saved paid depth) (floor : Nat) : Observations word floor :=
  DependentProduct.ofFn word.times.val (fun position =>
    let point := word.get position
    let input := point.input.tail floor
    ⟨⟨input, rfl⟩, (point.input.tail_equivalent floor).symm⟩)

/-- Every retained observation reads the curved reciprocal boundary of its actual finite overlap.

The complete inverse query is unchanged. Only its observation channel is
clamped, and its stored equivalence returns to that original input name.
-/
theorem observations_sample (word : Word saved paid depth) {floor : Nat}
    (observations : Observations word floor) (position : Fin word.times.val.length) (stage : Nat) :
    (DependentProduct.get word.times.val observations position).1.val.sample stage =
      Gaussian.Cast.Path.ofCoordinate (1 - (word.times.get position).parameter) *
        (1 / paid.finite.input.sample (max floor stage)) := by
  let point := word.get position
  let input := (DependentProduct.get word.times.val observations position).1
  have actual : input.val.sample stage = point.input.sample (max floor stage) :=
    (congrArg (fun value : GeometricApproximation => value.sample stage) input.property).trans
      (point.input.tail_sample floor stage)
  exact actual.trans ((point.input_sample (max floor stage)).trans
    (congrArg (Gaussian.Cast.Path.ofCoordinate (1 - (word.times.get position).parameter) * ·)
      (paid.reciprocal_sample (max floor stage))))

end Word

end InverseRay

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (Progressive)
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Data.Vector (DependentVector)
open Purelib.Calculus.Jet.Progressive.Quadratic (Trace)

variable {sheets : Nat} {curve : Curve sheets} {one : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve one}

/-- One actual input-box radius, monomial Taylor fold and leading inverse shared by a linear path's edges. -/
@[expose] def TracePayment (saved : LinearCharts curve one) (first last : GeometricApproximation) : Type :=
  (radius : {value : Rational // value = 1 + first.centerBound + last.centerBound ∧ 0 < value}) ×
  (box : {value : Geometry.Rational.Box // value = Geometry.Rational.Box.symmetric radius.val radius.property.2.le}) ×
  ({value : Rational // value =
      Polynomial.Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
        (Polynomial.Power.Gaussian.rootPolynomial 0 curve.rootDegree)
        box.val} ×
    {value : Canonical // value = saved.data.leading⁻¹})

/-- Materialize the actual input-box and analytic values once before the original edge callbacks. -/
def prepareTracePayment (saved : LinearCharts curve one) (first last : GeometricApproximation)
    (factor : {value : Canonical // value = saved.data.leading⁻¹}) :
    TracePayment saved first last :=
  let radius : Rational := 1 + first.centerBound + last.centerBound
  have positive : 0 < radius := Order.Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Order.Arithmetic.add_pos_of_pos_of_nonneg_direct
      (show (0 : Rational) < 1 by decide) first.centerBound_nonneg)
    last.centerBound_nonneg
  let box : Geometry.Rational.Box := Geometry.Rational.Box.symmetric radius positive.le
  let coefficient : Rational := Polynomial.Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
    (Polynomial.Power.Gaussian.rootPolynomial 0 curve.rootDegree) box
  ⟨⟨radius, rfl, positive⟩, ⟨box, rfl⟩, ⟨⟨coefficient, rfl⟩, factor⟩⟩

namespace TracePayment

variable {saved : LinearCharts curve one} {first last : GeometricApproximation}

/-- Read the same original finite path's stored bounding radius. -/
@[expose] def radius (payment : TracePayment saved first last) : Rational :=
  payment.1.val

/-- The stored bounding radius equals one plus both endpoint center bounds. -/
theorem radius_eq (payment : TracePayment saved first last) :
    payment.radius = 1 + first.centerBound + last.centerBound :=
  payment.1.property.1

/-- The stored bounding radius is strictly positive. -/
theorem radius_pos (payment : TracePayment saved first last) : 0 < payment.radius :=
  payment.1.property.2

/-- Read the SAME original input box retained before the edge callbacks. -/
@[expose] def box (payment : TracePayment saved first last) : Geometry.Rational.Box :=
  payment.2.1.val

/-- The retained input box has the original symmetric bounds determined by its actual paid radius. -/
theorem box_eq (payment : TracePayment saved first last) :
    payment.box = Geometry.Rational.Box.symmetric payment.radius payment.radius_pos.le :=
  payment.2.1.property

/-- Read the one retained Taylor coefficient of the original positive monomial on this actual box. -/
@[expose] def coefficient (payment : TracePayment saved first last) :
    {value : Rational // value =
      Polynomial.Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
        (Polynomial.Power.Gaussian.rootPolynomial 0 curve.rootDegree)
        payment.box} :=
  payment.2.2.1

/-- Read the same actual linear leading inverse retained before all edges. -/
@[expose] def factor (payment : TracePayment saved first last) :
    {value : Canonical // value = saved.data.leading⁻¹} :=
  payment.2.2.2

/-- Both original input quadrance bounds are paid by the same actual box radius. -/
private theorem bounds (payment : TracePayment saved first last) :
    first.centerBound ≤ payment.radius ^ 2 ∧ last.centerBound ≤ payment.radius ^ 2 := by
  have zeroLeOne : (0 : Rational) ≤ 1 := by decide
  have oneLe : (1 : Rational) ≤ payment.radius :=
    Eq.mpr (congrArg (fun radius : Rational => 1 ≤ radius) payment.radius_eq)
      ((show (1 : Rational) = 1 + 0 + 0 by ring1).trans_le
        (Order.Arithmetic.add_le_add_direct
          (Order.Arithmetic.add_le_add_direct (le_refl (1 : Rational)) first.centerBound_nonneg)
          last.centerBound_nonneg))
  have squared : payment.radius ≤ payment.radius ^ 2 :=
    (Fraction.Field.mul_one_direct payment.radius).symm.trans_le
      ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct oneLe payment.radius_pos.le).trans_eq
        (show payment.radius * payment.radius = payment.radius ^ 2 by ring1))
  have firstBound : first.centerBound ≤ payment.radius :=
    Eq.mpr (congrArg (fun radius : Rational => first.centerBound ≤ radius) payment.radius_eq)
      ((show first.centerBound = 0 + first.centerBound + 0 by ring1).trans_le
        (Order.Arithmetic.add_le_add_direct
          (Order.Arithmetic.add_le_add_direct zeroLeOne (le_refl first.centerBound)) last.centerBound_nonneg))
  have lastBound : last.centerBound ≤ payment.radius :=
    Eq.mpr (congrArg (fun radius : Rational => last.centerBound ≤ radius) payment.radius_eq)
      ((show last.centerBound = 0 + last.centerBound by ring1).trans_le
        (Order.Arithmetic.add_le_add_direct
          (Order.Arithmetic.add_le_add_direct zeroLeOne first.centerBound_nonneg) (le_refl last.centerBound)))
  exact ⟨firstBound.trans squared, lastBound.trans squared⟩

/-- Every actual first endpoint sample belongs to the retained original box. -/
theorem first_inside (payment : TracePayment saved first last) (stage : Nat) :
    payment.box.Contains (first.sample stage) :=
  Eq.mpr (congrArg (fun box : Geometry.Rational.Box => box.Contains (first.sample stage)) payment.box_eq)
    (Gaussian.Norm.Bounds.coordinate_bounds_of_normSq_le payment.radius_pos.le
      ((first.sample_bounded stage).trans payment.bounds.1))

/-- Every actual last endpoint sample belongs to the same retained original box. -/
theorem last_inside (payment : TracePayment saved first last) (stage : Nat) :
    payment.box.Contains (last.sample stage) :=
  Eq.mpr (congrArg (fun box : Geometry.Rational.Box => box.Contains (last.sample stage)) payment.box_eq)
    (Gaussian.Norm.Bounds.coordinate_bounds_of_normSq_le payment.radius_pos.le
      ((last.sample_bounded stage).trans payment.bounds.2))

end TracePayment

namespace AffinePath.Point

variable {firstInput lastInput : GeometricApproximation} {time : Rational}

/-- The actual interpolated samples stay inside the same box paid from BOTH retained endpoints. -/
theorem input_inside (payment : TracePayment saved firstInput lastInput)
    (point : Point saved firstInput lastInput time) (unit : 0 ≤ time ∧ time ≤ 1) (stage : Nat) :
    payment.box.Contains (point.input.sample stage) := by
  have original : payment.box.Contains
      (Affine.line (firstInput.sample stage) (lastInput.sample stage - firstInput.sample stage) time) :=
    Geometry.Rational.Box.contains_line (box := payment.box)
      (start := firstInput.sample stage) (finish := lastInput.sample stage) (parameter := time)
      (payment.first_inside stage) (payment.last_inside stage) unit
  exact Eq.mpr (congrArg payment.box.Contains (point.input_line stage)) original

end AffinePath.Point

namespace FiniteRay.Point

variable {unit : GeometricApproximation} {time : Rational}

/-- Every original finite-ray reading is the affine interpolation of its SAME retained endpoint readings. -/
theorem input_affine (left : Point saved unit 0) (right : Point saved unit 1)
    (point : Point saved unit time) (stage : Nat) :
    point.input.sample stage =
      Affine.line (left.input.sample stage) (right.input.sample stage - left.input.sample stage) time := by
  have endpoints := congrArg₂ (fun first last : Canonical => Affine.line first (last - first) time)
    (left.input_sample stage) (right.input_sample stage)
  have numeric : Gaussian.Cast.Path.ofCoordinate time * unit.sample stage =
      Affine.line (Gaussian.Cast.Path.ofCoordinate 0 * unit.sample stage)
        (Gaussian.Cast.Path.ofCoordinate 1 * unit.sample stage -
          Gaussian.Cast.Path.ofCoordinate 0 * unit.sample stage) time := by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1
  exact (point.input_sample stage).trans (numeric.trans endpoints.symm)

/-- Every original finite-ray node consumes the same paid endpoint-box without replacing its input program. -/
theorem input_inside (left : Point saved unit 0) (right : Point saved unit 1)
    (payment : TracePayment saved left.input right.input) (point : Point saved unit time)
    (inside : 0 ≤ time ∧ time ≤ 1) (stage : Nat) : payment.box.Contains (point.input.sample stage) :=
  Eq.mpr (congrArg payment.box.Contains (input_affine left right point stage))
    (Box.contains_line (payment.first_inside stage) (payment.last_inside stage) inside)

end FiniteRay.Point

namespace AffinePath.Word

variable {firstInput lastInput : GeometricApproximation}
  {firstTerminal : Progressive.Terminal saved.data saved.data.point sheets firstInput}
  {lastTerminal : Progressive.Terminal saved.data saved.data.point sheets lastInput} {depth : Nat}

/-- The two actual retained terminal channels at one consecutive occurrence of this SAME stored word. -/
@[expose] def EdgeTrace (word : Word saved firstInput lastInput firstTerminal lastTerminal depth)
    (payment : TracePayment saved firstInput lastInput) (entry : Fin (word.times.val.length - 1)) : Type :=
  let original := word.times.edgeIndex entry
  let first := word.get (word.times.rightIndex original)
  let second := word.get (word.times.leftIndex original)
  Progressive.Terminal.DifferenceTrace first.input second.input first.terminal second.terminal
    payment.factor.val payment.coefficient.val

/-- Construct both original finite traces from adjacent cached queries and the SAME retained analytic payment. -/
def edge (word : Word saved firstInput lastInput firstTerminal lastTerminal depth)
    (payment : TracePayment saved firstInput lastInput) (entry : Fin (word.times.val.length - 1)) :
    EdgeTrace word payment entry := by
  let original := word.times.edgeIndex entry
  let firstIndex := word.times.rightIndex original
  let secondIndex := word.times.leftIndex original
  let first := word.get firstIndex
  let second := word.get secondIndex
  exact Progressive.Terminal.prepareDifferenceTrace (data := saved.data) (center := saved.data.point)
    curve.rootDegree.positive payment.box payment.coefficient.val payment.coefficient.property
    payment.factor.val payment.factor.property first.input second.input first.terminal second.terminal
    (fun stage => AffinePath.Point.input_inside payment first (word.times.get firstIndex).inside stage)
    (fun stage => AffinePath.Point.input_inside payment second (word.times.get secondIndex).inside stage)

/-- The finite overlap edge keeps the actual endpoint difference and the factor-two original source clock. -/
theorem edge_source_increment (word : Word saved firstInput lastInput firstTerminal lastTerminal depth)
    (payment : TracePayment saved firstInput lastInput) (entry : Fin (word.times.val.length - 1))
    (edge : EdgeTrace word payment entry) (stage : Nat) :
    let original := word.times.edgeIndex entry
    let left := word.times.leftIndex original
    let right := word.times.rightIndex original
    edge.1.val.sample stage = Gaussian.Cast.Path.ofCoordinate
      (2 * ((word.times.get right).parameter / 2 - (word.times.get left).parameter / 2)) *
        word.delta.val.sample stage := by
  let original := word.times.edgeIndex entry
  let left := word.times.leftIndex original
  let right := word.times.rightIndex original
  have same := (edge.1.property stage).symm.trans
    (Point.input_increment (word.get left) (word.get right) word.delta stage)
  have halves := congrArg₂ (fun first last : Rational => first - last)
    (Fraction.Field.div_mul_cancel_of_ne (word.times.get right).parameter 2 (by decide))
    (Fraction.Field.div_mul_cancel_of_ne (word.times.get left).parameter 2 (by decide))
  exact same.trans (congrArg
    (fun time : Rational => Gaussian.Cast.Path.ofCoordinate time * word.delta.val.sample stage)
      (show (word.times.get right).parameter - (word.times.get left).parameter =
        2 * ((word.times.get right).parameter / 2 - (word.times.get left).parameter / 2) from
          halves.symm.trans (by ring1)))

/-- One cached Taylor payment and all original consecutive-edge traces, preserving the stored word's order. -/
@[expose] def Traces (word : Word saved firstInput lastInput firstTerminal lastTerminal depth) : Type 1 :=
  (payment : TracePayment saved firstInput lastInput) ×
    DependentVector (fun entry : Fin (word.times.val.length - 1) => EdgeTrace word payment entry)

/-- Prepare analytic data once, then consume each adjacent pair of original cached queries exactly once. -/
def prepareTraces (word : Word saved firstInput lastInput firstTerminal lastTerminal depth)
    (factor : {value : Canonical // value = saved.data.leading⁻¹}) : Traces word :=
  let payment := prepareTracePayment saved firstInput lastInput factor
  let count := word.times.val.length - 1
  let traces := DependentVector.ofFn (size := count) (fun entry => edge word payment entry)
  ⟨payment, traces⟩

end AffinePath.Word

namespace InverseRay.Word

variable {unit : GeometricApproximation} {paid : FiniteRay.PaidOverlap saved unit} {depth : Nat}

/-- Every same-stage original dyadic input difference has the same positive retained reciprocal floor. -/
theorem input_difference_lower_same (word : Word saved paid depth)
    (entry : Fin (word.times.val.length - 1)) (stage : Nat) :
    quarterRadius paid.reciprocalApart.lowerSq depth ≤
      Gaussian.Norm.Basic.normSq
        ((word.get (word.times.rightIndex (word.times.edgeIndex entry))).input.sample stage -
          (word.get (word.times.leftIndex (word.times.edgeIndex entry))).input.sample stage) := by
  let original := word.times.edgeIndex entry
  let left := word.times.leftIndex original
  let right := word.times.rightIndex original
  let edge := (Subdivision.dyadicEdges depth
    ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)[original.val]'original.isLt
  have displacement := Subdivision.dyadicEdges_displacement depth
    ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩
    (edge := edge) (List.getElem_mem original.isLt)
  have clocks : ((word.times.get left).parameter - (word.times.get right).parameter) ^ 2 =
      quarterRadius 1 depth :=
    (congrArg₂ (fun first last : Subdivision.Endpoint => (first.parameter - last.parameter) ^ 2)
      (word.times.get_leftIndex original) (word.times.get_rightIndex original)).trans
        (displacement.trans (congrArg
          (fun value : Rational => quarterRadius value depth) (by ring1)))
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (paid.reciprocal.sample_lower paid.reciprocalApart stage)
    (Order.Arithmetic.sq_nonneg_direct
      ((word.times.get left).parameter - (word.times.get right).parameter))
  have lowerRead : ((word.times.get left).parameter - (word.times.get right).parameter) ^ 2 *
      paid.reciprocalApart.lowerSq =
      quarterRadius paid.reciprocalApart.lowerSq depth :=
    (congrArg (fun square : Rational => square * paid.reciprocalApart.lowerSq) clocks).trans
      ((quarterRadius_mul 1 paid.reciprocalApart.lowerSq depth).trans
        (congrArg (fun scale : Rational => quarterRadius scale depth)
          (Fraction.Field.one_mul paid.reciprocalApart.lowerSq)))
  have actual := (congrArg Gaussian.Norm.Basic.normSq
    (Point.input_increment_same (word.get left) (word.get right) stage)).trans
      ((Gaussian.Norm.Basic.normSq_mul _ _).trans
        (congrArg (fun value : Rational => value * Gaussian.Norm.Basic.normSq (paid.reciprocal.sample stage))
          ((Gaussian.Norm.Basic.normSq_eq_canonical
            (Gaussian.Cast.Path.ofCoordinate
              ((word.times.get left).parameter - (word.times.get right).parameter))).trans
                (Gaussian.Cast.ofCoordinate_normSq _))))
  exact lowerRead.symm.trans_le (scaled.trans_eq actual.symm)

/-- The same original reciprocal stream's paid coherence preserves a uniform input gap at independent stages.

The two queries and both observation indices remain distinct. The
same-stage dyadic gap is perturbed by only the actual reciprocal reading
movement; that movement is paid before any original inverse-cache reading.
-/
theorem input_difference_lower (word : Word saved paid depth)
    (entry : Fin (word.times.val.length - 1)) (floor firstStage lastStage : Nat)
    (firstLater : floor ≤ firstStage) (lastLater : floor ≤ lastStage)
    (coherent : quarterRadius paid.reciprocal.errorScale floor ≤
      quarterRadius paid.reciprocalApart.lowerSq depth / 4) :
    quarterRadius paid.reciprocalApart.lowerSq depth / 4 ≤
      Gaussian.Norm.Basic.normSq
        ((word.get (word.times.rightIndex (word.times.edgeIndex entry))).input.sample firstStage -
          (word.get (word.times.leftIndex (word.times.edgeIndex entry))).input.sample lastStage) := by
  let original := word.times.edgeIndex entry
  let left := word.times.leftIndex original
  let right := word.times.rightIndex original
  let gap := quarterRadius paid.reciprocalApart.lowerSq depth
  let baseline := (word.get right).input.sample firstStage - (word.get left).input.sample firstStage
  let error := Gaussian.Cast.Path.ofCoordinate (1 - (word.times.get left).parameter) *
    (paid.reciprocal.sample firstStage - paid.reciprocal.sample lastStage)
  have baselineLower : gap ≤ Gaussian.Norm.Basic.normSq baseline :=
    input_difference_lower_same word entry firstStage
  have actual : (word.get right).input.sample firstStage - (word.get left).input.sample lastStage =
      baseline + error := by
    have observations := congrArg₂ (fun output base : Canonical => output - base)
      ((word.get right).input_sample firstStage) ((word.get left).input_sample lastStage)
    have baselineRead := congrArg₂ (fun output base : Canonical => output - base)
      ((word.get right).input_sample firstStage) ((word.get left).input_sample firstStage)
    refine observations.trans (Eq.trans ?_ (congrArg (fun value : Canonical => value + error) baselineRead.symm))
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, error, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1
  have clockNonnegative : 0 ≤ 1 - (word.times.get left).parameter :=
    Order.Arithmetic.sub_nonneg_direct (word.times.get left).inside.2
  have clockLe : 1 - (word.times.get left).parameter ≤ 1 :=
    (Order.Arithmetic.sub_le_sub_left_direct (word.times.get left).inside.1 1).trans_eq (by ring1)
  have clockSquared : (1 - (word.times.get left).parameter) ^ 2 ≤ (1 : Rational) :=
    (Order.Arithmetic.pow_le_pow_direct clockNonnegative clockLe 2).trans_eq (by ring1)
  have movement := paid.reciprocal.samples_sub_of_floor_le floor firstStage lastStage firstLater lastLater
  have scaledError : Gaussian.Norm.Basic.normSq error ≤ Gaussian.Norm.Basic.normSq
      (paid.reciprocal.sample firstStage - paid.reciprocal.sample lastStage) :=
    ((Gaussian.Norm.Basic.normSq_mul _ _).trans
      (congrArg (fun value : Rational => value * Gaussian.Norm.Basic.normSq
        (paid.reciprocal.sample firstStage - paid.reciprocal.sample lastStage))
        ((Gaussian.Norm.Basic.normSq_eq_canonical
          (Gaussian.Cast.Path.ofCoordinate (1 - (word.times.get left).parameter))).trans
            (Gaussian.Cast.ofCoordinate_normSq _)))).trans_le
      ((Order.Arithmetic.mul_le_mul_of_nonneg_right_direct clockSquared
        (Gaussian.Norm.Basic.normSq_nonneg _)).trans_eq (Fraction.Field.one_mul _))
  have errorBound : Gaussian.Norm.Basic.normSq error ≤ gap / 4 :=
    scaledError.trans (movement.trans coherent)
  have halfLower : gap / 2 ≤ Gaussian.Norm.Basic.normSq baseline / 2 :=
    Order.Arithmetic.mul_le_mul_of_nonneg_right_direct baselineLower
      (Fraction.Order.Field.inv_pos_direct (show (0 : Rational) < 2 by decide)).le
  have reduced := Order.Arithmetic.sub_le_sub_direct halfLower errorBound
  have normLower := Gaussian.Norm.Bounds.half_normSq_sub_le_normSq_sub baseline (-error)
  have lowered : Gaussian.Norm.Basic.normSq baseline / 2 - Gaussian.Norm.Basic.normSq error ≤
      Gaussian.Norm.Basic.normSq (baseline - -error) :=
    Eq.mp (congrArg (fun errorSquare : Rational => Gaussian.Norm.Basic.normSq baseline / 2 - errorSquare ≤
      Gaussian.Norm.Basic.normSq (baseline - -error)) (Gaussian.Norm.Basic.normSq_neg error)) normLower
  have join : baseline - -error = baseline + error := by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1
  have quarter : gap / 4 = gap / 2 - gap / 4 := by
    change gap * (4 : Rational)⁻¹ = gap * (2 : Rational)⁻¹ - gap * (4 : Rational)⁻¹
    exact (congrArg (fun coefficient : Rational => gap * coefficient)
      (by decide : (4 : Rational)⁻¹ = (2 : Rational)⁻¹ - (4 : Rational)⁻¹)).trans (by ring1)
  exact quarter.trans_le
    (reduced.trans (lowered.trans_eq
      ((congrArg Gaussian.Norm.Basic.normSq join).trans (congrArg Gaussian.Norm.Basic.normSq actual).symm)))

end InverseRay.Word

namespace InverseRay.Word

variable {unit : GeometricApproximation} {paid : FiniteRay.PaidOverlap saved unit} {depth minimum : Nat}

/-- One actual true-s input difference and its original coordinate trace at a consecutive stored occurrence. -/
@[expose] def InputEdge (word : Word saved paid depth) (entry : Fin (word.times.val.length - 1)) : Type :=
  let original := word.times.edgeIndex entry
  let first := word.get (word.times.rightIndex original)
  let second := word.get (word.times.leftIndex original)
  (increment : {value : GeometricApproximation // value = first.input.sub second.input}) ×
    {trace : Trace increment.val.sample // ∀ stage,
      (trace.certificate stage).output = first.input.sample stage ∧
      (trace.certificate stage).base = second.input.sample stage ∧
      (trace.certificate stage).slope = 1 ∧ (trace.certificate stage).factor = 0}

/-- Construct the true-s coordinate trace using BOTH original cached inverse queries, including the apex. -/
def inputEdge (word : Word saved paid depth) (entry : Fin (word.times.val.length - 1)) : InputEdge word entry :=
  let original := word.times.edgeIndex entry
  let first := word.get (word.times.rightIndex original)
  let second := word.get (word.times.leftIndex original)
  let increment := first.input.sub second.input
  let trace := Trace.differenceOfGeometricApproximations first.input second.input increment
    (fun stage => (first.input.sub_sample second.input stage).symm)
  ⟨⟨increment, rfl⟩, trace⟩

/-- The same stored edge's actual inverse-parameter remainder at two independently selected original observations. -/
@[expose] def EdgeRemainder (word : Word saved paid depth)
    (entry : Fin (word.times.val.length - 1)) (firstStage secondStage : Nat) : Prop :=
  let original := word.times.edgeIndex entry
  let first := word.get (word.times.rightIndex original)
  let second := word.get (word.times.leftIndex original)
  ComponentCoordinates.InverseSamples.ParameterRemainder saved.data first.input second.input
    first.inverse second.inverse firstStage secondStage

/-- Every original node's true-coordinate parameter coefficient meets the same retained paid margin. -/
@[expose] def ParameterRegular (word : Word saved paid depth)
    (payment : ComponentCoordinates.InverseParameterPayment saved.charts saved.component saved.data minimum) : Prop :=
  ∀ (node : Fin word.times.val.length) (stage : Nat), payment.2.2.stage ≤ stage →
    payment.2.1.val ≤ Gaussian.Norm.Basic.normSq
      (saved.data.inverseParameterSlope sheets ((word.get node).input.sample stage)
        ((word.get node).inverse.source.unit.sample stage)) ∧
      saved.data.inverseParameterSlope sheets ((word.get node).input.sample stage)
        ((word.get node).inverse.source.unit.sample stage) ≠ 0

/-- The original dyadic clock gap and the same paid reciprocal floor give the independent-reading input floor. -/
@[expose] def differenceFloor (_word : Word saved paid depth) : Rational :=
  quarterRadius paid.reciprocalApart.lowerSq depth / 4

/-- The actual independent-reading floor is positive for this original positive dyadic word. -/
theorem differenceFloor_positive (word : Word saved paid depth) : 0 < word.differenceFloor :=
  Fraction.Order.Field.div_pos_direct
    (quarterRadius_pos paid.reciprocalApart.positive depth) (by decide)

/-- The two retained original selections pay reciprocal coherence and both independent inverse residuals. -/
@[expose] def TraceSelections (word : Word saved paid depth)
    (payment : ComponentCoordinates.InverseParameterPayment saved.charts saved.component saved.data minimum)
    (factor : {value : Canonical // value = saved.data.leading⁻¹})
    (bounds : ComponentCoordinates.InverseParameterPayment.TraceBounds
      saved.charts saved.component saved.data payment factor) : Type :=
  (coherence : Rational.Geometric.Search.Selection paid.reciprocal.errorScale payment.2.2.stage
    word.differenceFloor) ×
    Rational.Geometric.Search.Selection 2 coherence.stage
      (min word.differenceFloor (bounds.margin.val * word.differenceFloor ^ 2 / 4))

/-- One component-parameter trace over the same complete two cached inverse queries and retained observation floor. -/
@[expose] def ParameterEdge (word : Word saved paid depth)
    (payment : ComponentCoordinates.InverseParameterPayment saved.charts saved.component saved.data minimum)
    (factor : {value : Canonical // value = saved.data.leading⁻¹})
    (bounds : ComponentCoordinates.InverseParameterPayment.TraceBounds
      saved.charts saved.component saved.data payment factor)
    (floor : Nat) (entry : Fin (word.times.val.length - 1)) : Type :=
  let original := word.times.edgeIndex entry
  let first := word.get (word.times.rightIndex original)
  let second := word.get (word.times.leftIndex original)
  ComponentCoordinates.InverseSamples.ParameterPair saved.charts saved.component saved.data payment factor bounds
    first.input second.input first.inverse second.inverse floor floor

/-- The retained selections pay the complete remainder for any two independent observations of any actual edge. -/
theorem residuals_paid (word : Word saved paid depth)
    (payment : ComponentCoordinates.InverseParameterPayment saved.charts saved.component saved.data minimum)
    (factor : {value : Canonical // value = saved.data.leading⁻¹})
    (bounds : ComponentCoordinates.InverseParameterPayment.TraceBounds
      saved.charts saved.component saved.data payment factor)
    (selection : TraceSelections word payment factor bounds)
    (entry : Fin (word.times.val.length - 1)) (firstStage lastStage : Nat)
    (firstLater : selection.2.stage ≤ firstStage) (lastLater : selection.2.stage ≤ lastStage) :
    let original := word.times.edgeIndex entry
    let first := word.get (word.times.rightIndex original)
    let last := word.get (word.times.leftIndex original)
    let residual := quarterRadius 1 firstStage +
      quarterRadius 1 lastStage
    residual ≤ Gaussian.Norm.Basic.normSq (first.input.sample firstStage - last.input.sample lastStage) ∧
      residual ≤ bounds.margin.val *
        Gaussian.Norm.Basic.normSq (first.input.sample firstStage - last.input.sample lastStage) ^ 2 / 4 := by
  let original := word.times.edgeIndex entry
  let first := word.get (word.times.rightIndex original)
  let last := word.get (word.times.leftIndex original)
  let difference := Gaussian.Norm.Basic.normSq (first.input.sample firstStage - last.input.sample lastStage)
  let residual := quarterRadius 1 firstStage +
    quarterRadius 1 lastStage
  have lower : word.differenceFloor ≤ difference :=
    word.input_difference_lower entry selection.1.stage firstStage lastStage
      (selection.2.lower.trans firstLater) (selection.2.lower.trans lastLater)
      (selection.1.later_accurate (Nat.le_refl _)).le
  have residualBound : residual ≤ quarterRadius 2 selection.2.stage :=
    (Order.Arithmetic.add_le_add_direct
      (quarterRadius_antitone
        (show (0 : Rational) ≤ 1 by decide) firstLater)
      (quarterRadius_antitone
        (show (0 : Rational) ≤ 1 by decide) lastLater)).trans_eq
          ((quarterRadius_add_scales 1 1 selection.2.stage).trans
            (congrArg (fun scale : Rational => quarterRadius scale
              selection.2.stage) (by decide : (1 : Rational) + 1 = 2)))
  have selected := (selection.2.later_accurate (Nat.le_refl _)).le
  have small := residualBound.trans (selected.trans (Fraction.Order.Basic.min_le_left _ _))
  have remainder := residualBound.trans (selected.trans (Fraction.Order.Basic.min_le_right _ _))
  have squared := Order.Arithmetic.pow_le_pow_direct word.differenceFloor_positive.le lower 2
  have paid := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squared bounds.margin.property.2.le)
    (Fraction.Order.Field.inv_pos_direct (show (0 : Rational) < 4 by decide)).le
  exact ⟨small.trans lower, remainder.trans paid⟩

/-- The actual three channels of every original edge, retaining both source samplers and all inverse residual laws. -/
@[expose] def Traces (word : Word saved paid depth)
    (payment : ComponentCoordinates.InverseParameterPayment saved.charts saved.component saved.data minimum)
    (factor : {value : Canonical // value = saved.data.leading⁻¹})
    (bounds : ComponentCoordinates.InverseParameterPayment.TraceBounds
      saved.charts saved.component saved.data payment factor) : Type 1 :=
  (selection : TraceSelections word payment factor bounds) ×
    {_traces : DependentVector (fun entry : Fin (word.times.val.length - 1) =>
      InputEdge word entry × ParameterEdge word payment factor bounds selection.2.stage entry) //
      ParameterRegular word payment ∧
        ∀ entry firstStage secondStage, EdgeRemainder word entry firstStage secondStage}

/-- Construct the full parameter and true-s traces from the same word, with no supplied smoothness or topology premise.

The two original selections and their attained stages are retained before
edge callbacks. Both actual inverse caches are sampled at later original
indices, and the independent-stage gap proof pays every residual term of
the original ParameterRemainder. No query or root is prepared again.
-/
def prepareTraces (paid : FiniteRay.PaidOverlap saved unit) (word : Word saved paid depth)
    (payment : ComponentCoordinates.InverseParameterPayment saved.charts saved.component saved.data minimum)
    (factor : {value : Canonical // value = saved.data.leading⁻¹})
    (bounds : ComponentCoordinates.InverseParameterPayment.TraceBounds
      saved.charts saved.component saved.data payment factor) : Traces word payment factor bounds := by
  let lower := word.differenceFloor
  let coherence := Rational.Geometric.Search.Selection.build paid.reciprocal.errorScale
    paid.reciprocal.errorScale_nonneg payment.2.2.stage lower word.differenceFloor_positive
  let target := min lower (bounds.margin.val * lower ^ 2 / 4)
  have targetPositive : 0 < target := Fraction.Order.Basic.lt_min word.differenceFloor_positive
    (Fraction.Order.Field.div_pos_direct
      (Order.Arithmetic.mul_pos_direct bounds.margin.property.2
        (Order.Arithmetic.pow_pos_direct word.differenceFloor_positive 2)) (by decide))
  let residual := Rational.Geometric.Search.Selection.build 2 (by decide) coherence.stage
    target targetPositive
  let selection : TraceSelections word payment factor bounds := ⟨coherence, residual⟩
  have slopePaid : payment.2.2.stage ≤ selection.2.stage := coherence.lower.trans residual.lower
  let count := word.times.val.length - 1
  let traces := DependentVector.ofFn (size := count) (fun entry =>
    let original := word.times.edgeIndex entry
    let first := word.get (word.times.rightIndex original)
    let second := word.get (word.times.leftIndex original)
    let parameter := ComponentCoordinates.InverseSamples.prepareParameterTrace
      saved.charts saved.component saved.data payment factor bounds
      first.input second.input first.inverse second.inverse
      selection.2.stage selection.2.stage slopePaid
      (fun index => (residuals_paid word payment factor bounds selection entry _ _
        ((Nat.Order.le_max_left _ _).trans_eq (Nat.Order.max_eq_natMax _ _))
        ((Nat.Order.le_max_left _ _).trans_eq (Nat.Order.max_eq_natMax _ _))).1)
      (fun index => (residuals_paid word payment factor bounds selection entry _ _
        ((Nat.Order.le_max_left _ _).trans_eq (Nat.Order.max_eq_natMax _ _))
        ((Nat.Order.le_max_left _ _).trans_eq (Nat.Order.max_eq_natMax _ _))).2)
    (⟨inputEdge word entry, parameter⟩ : InputEdge word entry ×
      ParameterEdge word payment factor bounds selection.2.stage entry))
  refine ⟨selection, traces, ?_, ?_⟩
  · intro node stage later
    exact ComponentCoordinates.InverseSamples.parameter_slope_bound saved.charts saved.component saved.data
      (word.get node).input (word.get node).inverse payment stage later
  · intro entry firstStage secondStage
    let original := word.times.edgeIndex entry
    let first := word.get (word.times.rightIndex original)
    let second := word.get (word.times.leftIndex original)
    exact ComponentCoordinates.InverseSamples.parameter_remainder_le saved.data first.input second.input
      first.inverse second.inverse firstStage secondStage

/-- The actual inverse-input edge retains its negative local tangent and the factor-two original source clock. -/
theorem inputEdge_source_increment (word : Word saved paid depth) (entry : Fin (word.times.val.length - 1))
    (edge : InputEdge word entry) (stage : Nat) :
    let original := word.times.edgeIndex entry
    let left := word.times.leftIndex original
    let right := word.times.rightIndex original
    edge.1.val.sample stage = Gaussian.Cast.Path.ofCoordinate
      (-2 * (((1 + (word.times.get right).parameter) / 2) -
        ((1 + (word.times.get left).parameter) / 2))) * paid.reciprocal.sample stage := by
  let original := word.times.edgeIndex entry
  let left := word.times.leftIndex original
  let right := word.times.rightIndex original
  have same := (congrArg (fun value : GeometricApproximation => value.sample stage) edge.1.property).trans
    (((word.get right).input.sub_sample (word.get left).input stage).trans
      (Point.input_increment_same (word.get left) (word.get right) stage))
  have halves := congrArg₂ (fun first last : Rational => first - last)
    (Fraction.Field.div_mul_cancel_of_ne (1 + (word.times.get left).parameter) 2 (by decide))
    (Fraction.Field.div_mul_cancel_of_ne (1 + (word.times.get right).parameter) 2 (by decide))
  have clock : (word.times.get left).parameter - (word.times.get right).parameter =
      -2 * (((1 + (word.times.get right).parameter) / 2) -
        ((1 + (word.times.get left).parameter) / 2)) := by
    calc
      _ = (1 + (word.times.get left).parameter) - (1 + (word.times.get right).parameter) := by ring1
      _ = _ := halves.symm
      _ = _ := by ring1
  exact same.trans (congrArg
    (fun time : Rational => Gaussian.Cast.Path.ofCoordinate time * paid.reciprocal.sample stage)
      clock)

/-- The retained apex inverse has its ORIGINAL nonzero true-s parameter coefficient at every paid later stage. -/
theorem apex_parameter_regular (word : Word saved paid depth)
    (payment : ComponentCoordinates.InverseParameterPayment saved.charts saved.component saved.data minimum)
    (stage : Nat) (later : payment.2.2.stage ≤ stage) :
    saved.data.inverseParameterSlope sheets (word.last.input.sample stage)
      (word.last.inverse.source.unit.sample stage) ≠ 0 :=
  (ComponentCoordinates.InverseSamples.parameter_slope_bound saved.charts saved.component saved.data
    word.last.input word.last.inverse payment stage later).2

end InverseRay.Word

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts
