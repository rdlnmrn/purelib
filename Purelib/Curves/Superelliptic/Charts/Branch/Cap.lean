module

public import Purelib.Curves.Superelliptic.Charts.Branch.Map
public import Purelib.Geometry.Rational.Box.Square.Cap
public import Purelib.Data.Vector.Dependent
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Charts.Branch.Jet
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Geometry.Rational.Box.Square.Corners
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-!
# Geometric parameter caps in the original finite branch charts

A positive square strictly inside an original branch neighborhood retains
its center and four actual corner coordinates. Every coordinate keeps its
original inverse cache, actual curve image and executable curve-equation
comparison. The same square sewing and orientation serve the infinity
caps. One retained power coefficient supplies jets on the original caches.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Mesh.IndexedQuadrilaterals

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape}

/-- A smaller concentric parameter square refines the same original branch neighborhood.

The original chart box has its retained positive half-width about zero.
Scalar endpoint comparisons retain its original owner and place the whole
closed smaller square inside it.
-/
theorem square_refines (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    {radius : Fraction.Rational} (nonnegative : 0 ≤ radius) (bound : radius ≤ neighborhoods.radius index) :
    (Box.symmetric radius nonnegative).Refines (neighborhoods.box index) := by
  rw [neighborhoods.box_eq_centeredBox index]
  have lower : 0 - neighborhoods.radius index ≤ -radius :=
    (show 0 - neighborhoods.radius index = -neighborhoods.radius index by ring1).trans_le
      (Order.Arithmetic.neg_le_neg_direct bound)
  have upper : radius ≤ 0 + neighborhoods.radius index := bound.trans_eq (Fraction.Field.zero_add _).symm
  exact ⟨lower, upper, lower, upper⟩

/-- The retained branch chart's default geometric cap has one quarter of its original half-width. -/
@[expose] def capRadius (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    Fraction.Rational := neighborhoods.radius index / 4

/-- Every original branch cap's prescribed half-width is strictly positive. -/
theorem capRadius_positive (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    0 < neighborhoods.capRadius index :=
  Fraction.Order.Field.div_pos_direct (neighborhoods.radius_positive index) (by decide)

/-- The prescribed cap half-width leaves a strict margin inside its same original branch chart. -/
theorem capRadius_lt (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    neighborhoods.capRadius index < neighborhoods.radius index := by
  apply (Fraction.Order.Field.div_lt_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
  exact (Fraction.Field.mul_one_direct (neighborhoods.radius index)).symm.trans_lt
    (Order.Arithmetic.mul_lt_mul_of_pos_left_direct (neighborhoods.radius_positive index) (by decide))

/-- The exact positive parameter square of the original branch chart's default geometric cap. -/
@[expose] def capBox (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) : Box :=
  Box.symmetric (neighborhoods.capRadius index) (neighborhoods.capRadius_positive index).le

/-- The default cap's complete parameter square refines the same original branch source. -/
theorem capBox_refines (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    (neighborhoods.capBox index).Refines (neighborhoods.box index) :=
  square_refines neighborhoods index (neighborhoods.capRadius_positive index).le (neighborhoods.capRadius_lt index).le

/-- The common polynomial-target and sheet-power residual budget of the actual default cap square. -/
@[expose] def capPowerAllowance (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    Fraction.Rational := (neighborhoods.capRadius index ^ 2) ^ sheets / 4

/-- The actual cap square supplies a strictly positive common power-residual allowance. -/
theorem capPowerAllowance_positive (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    0 < neighborhoods.capPowerAllowance index :=
  Fraction.Order.Field.div_pos_direct (Order.Arithmetic.pow_pos_direct
    (Order.Arithmetic.pow_pos_direct (neighborhoods.capRadius_positive index) 2) sheets) (by decide)

/-- The default cap's residual budget also pays the original full-chart power allowance. -/
theorem capPowerAllowance_le (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    neighborhoods.capPowerAllowance index ≤ neighborhoods.powerAllowance index := by
  have square := Order.Arithmetic.pow_le_pow_direct (neighborhoods.capRadius_positive index).le
    (neighborhoods.capRadius_lt index).le 2
  have power := Order.Arithmetic.pow_le_pow_direct
    (Order.Arithmetic.sq_nonneg_direct (neighborhoods.capRadius index)) square sheets
  apply (Fraction.Order.Field.div_le_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
  exact power.trans_eq (Fraction.Field.div_mul_cancel_of_ne _ 4 (by decide)).symm

/-- Paid polynomial and power-residual bounds place the same actual parameter in the default cap square.

Both bounds use that square's original radius and sheet count. The shared
positive-power containment argument retains the original parameter, rather
than replacing its branch occurrence or constructing another inverse.
-/
theorem capBox_contains_of_residual_le (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    {parameter target : Gaussian.Basic.Canonical}
    (targetBound : Gaussian.Norm.Basic.normSq target ≤ neighborhoods.capPowerAllowance index)
    (residual : Gaussian.Norm.Basic.normSq (parameter ^ sheets - target) ≤
      neighborhoods.capPowerAllowance index) : (neighborhoods.capBox index).Contains parameter := by
  have contained := Box.Square.Centered.centeredBox_contains_of_power_residual_le neighborhoods.sheetsPositive
    (neighborhoods.capRadius_positive index).le targetBound residual
  change 0 - neighborhoods.capRadius index ≤ parameter.re ∧ parameter.re ≤ 0 + neighborhoods.capRadius index ∧
    0 - neighborhoods.capRadius index ≤ parameter.im ∧ parameter.im ≤ 0 + neighborhoods.capRadius index at contained
  have lower : 0 - neighborhoods.capRadius index = -neighborhoods.capRadius index := by ring1
  rw [lower, Fraction.Field.zero_add] at contained
  exact contained

namespace Cap

/-- One original branch coordinate with its stored actual image and complete curve-equation comparison.

The curve, original neighborhood, branch occurrence and exact parameter
remain indices. The retained image is literally that coordinate's image;
its finite comparison procedure is stored with those same two channels.
-/
abbrev Point (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    (parameter : Gaussian.Basic.Canonical) (inside : (neighborhoods.box index).Contains parameter) : Type 1 :=
  (coordinate : Coordinate neighborhoods index parameter inside) ×
  (image : {image : CoherentNamed × CoherentNamed // image = coordinate.image}) ×
    NamedEquivalent (Approximation.Gaussian.Name.Coherent.Power.positivePower image.val.2 (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial image.val.1).name

namespace Point

variable {neighborhoods : Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
  {parameter : Gaussian.Basic.Canonical} {inside : (neighborhoods.box index).Contains parameter}

/-- Read the same original retained branch inverse coordinate. -/
@[expose] def coordinate (point : Point neighborhoods index parameter inside) :
    Coordinate neighborhoods index parameter inside := point.1

/-- Read both actual coherent image programs without preparing the coordinate again. -/
@[expose] def image (point : Point neighborhoods index parameter inside) : CoherentNamed × CoherentNamed :=
  point.2.1.val

/-- The stored image is literally the original coordinate's complete paired program. -/
theorem image_eq (point : Point neighborhoods index parameter inside) : point.image = point.coordinate.image :=
  point.2.1.property

/-- The actual y channel retains the exact original branch parameter. -/
theorem parameter_eq (point : Point neighborhoods index parameter inside) :
    point.image.2 = CoherentNamed.Coherence.exact parameter :=
  (congrArg Prod.snd point.image_eq).trans point.coordinate.image_second

/-- Read the retained original curve-equation comparison without rebuilding either image program. -/
@[expose] def equation (point : Point neighborhoods index parameter inside) :
    NamedEquivalent (Approximation.Gaussian.Name.Coherent.Power.positivePower point.image.2 (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial point.image.1).name := point.2.2

/-- Transport the same retained point cache along an exact parameter identity. -/
@[expose] def transport (point : Point neighborhoods index parameter inside)
    {target : Gaussian.Basic.Canonical} {targetInside : (neighborhoods.box index).Contains target}
    (same : parameter = target) : Point neighborhoods index target targetInside := by
  cases same
  exact point

/-- Exact parameter transport preserves the complete stored image programs. -/
theorem transport_image (point : Point neighborhoods index parameter inside)
    {target : Gaussian.Basic.Canonical} {targetInside : (neighborhoods.box index).Contains target}
    (same : parameter = target) : (point.transport (targetInside := targetInside) same).image = point.image := by
  cases same
  rfl

/-- Retain one original coordinate, its actual paired image and its own complete equation procedure once.

The coordinate is supplied as data and retained with a literal identity.
Both image channels and their comparison consume that same inverse cache;
no branch occurrence or coordinate is prepared by a later request.
-/
def ofCoordinate (coordinate : Coordinate neighborhoods index parameter inside) :
    {point : Point neighborhoods index parameter inside // point.coordinate = coordinate} :=
  let image := coordinate.image
  let equation := coordinate.image_equation
  let retained : Point neighborhoods index parameter inside := ⟨coordinate, ⟨image, rfl⟩, equation⟩
  ⟨retained, rfl⟩

end Point

end Cap

set_option genInjectivity false in
/-- An original finite branch chart's strictly interior square cap with its retained geometric realizations.

The same neighborhood family is retained as actual data with its literal
original identity. A positive radius stays strictly inside its original
parameter box. The center and four corner points keep their original
inverse coordinates, paired curve programs and equation procedures. One
cached original power coefficient serves jets between those coordinates.
-/
structure Cap (original : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) : Type 2 where
  /-- The original neighborhood family retained with its literal owner identity. -/
  family : {family : Neighborhoods curve // family = original}
  /-- The positive parameter half-width strictly inside the branch neighborhood radius. -/
  radiusData : {radius : Fraction.Rational // 0 < radius ∧ radius < family.val.radius index}
  /-- The cached power Taylor remainder coefficient on the complete branch box. -/
  coefficientData : {coefficient : Fraction.Rational // coefficient =
    Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial 0 ⟨sheets, family.val.sheetsPositive⟩) (family.val.box index)}
  /-- The retained branch-center point realization with its paired curve programs. -/
  centerPoint : Cap.Point family.val index 0 (family.val.zero_inside index)
  /-- The four counterclockwise corner point realizations on the cap square. -/
  corners : DependentVector fun corner : Fin 4 => Cap.Point family.val index (Box.Square.corner radiusData.val corner)
    ((square_refines family.val index radiusData.property.1.le radiusData.property.2.le).contains
      (Box.Square.corner_inside radiusData.val radiusData.property.1.le corner))

namespace Cap

variable {original : Neighborhoods curve} {index : Fin curve.polynomial.natDegree}

/-- Read the same original neighborhood family stored as data by the geometric cap. -/
@[expose] def neighborhoods (cap : Cap original index) : Neighborhoods curve := cap.family.val

/-- The cap's retained family is literally its original nominal neighborhood owner. -/
theorem neighborhoods_eq (cap : Cap original index) : cap.neighborhoods = original := cap.family.property

/-- Transport the same complete geometric cap to an equal original neighborhood owner. -/
@[expose] def castOriginal (cap : Cap original index) {other : Neighborhoods curve} (same : original = other) :
    Cap other index := by
  cases same
  exact cap

/-- Read the retained positive half-width of the actual parameter cap. -/
@[expose] def radius (cap : Cap original index) : Fraction.Rational := cap.radiusData.val

/-- The original parameter cap has strictly positive half-width. -/
theorem radius_positive (cap : Cap original index) : 0 < cap.radius := cap.radiusData.property.1

/-- The cap's half-width leaves a strict margin inside its same original branch source. -/
theorem radius_lt (cap : Cap original index) : cap.radius < cap.neighborhoods.radius index := cap.radiusData.property.2

/-- Read the one original power Taylor coefficient retained outside point and jet production. -/
@[expose] def coefficient (cap : Cap original index) : Fraction.Rational := cap.coefficientData.val

/-- Equal-owner transport keeps the exact original parameter half-width. -/
theorem castOriginal_radius (cap : Cap original index) {other : Neighborhoods curve} (same : original = other) :
    (cap.castOriginal same).radius = cap.radius := by
  cases same
  rfl

/-- Equal-owner transport keeps the same cached original power coefficient. -/
theorem castOriginal_coefficient (cap : Cap original index) {other : Neighborhoods curve} (same : original = other) :
    (cap.castOriginal same).coefficient = cap.coefficient := by
  cases same
  rfl

/-- The stored power coefficient belongs to the same original sheet count and complete chart box. -/
theorem coefficient_eq (cap : Cap original index) : cap.coefficient =
    Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial 0 ⟨sheets, cap.neighborhoods.sheetsPositive⟩) (cap.neighborhoods.box index) :=
  cap.coefficientData.property

/-- The cap's actual centered parameter square. -/
@[expose] def box (cap : Cap original index) : Box := Box.symmetric cap.radius cap.radius_positive.le

/-- Equal-owner transport preserves the actual retained cap parameter square. -/
theorem castOriginal_box (cap : Cap original index) {other : Neighborhoods curve} (same : original = other) :
    (cap.castOriginal same).box = cap.box := by
  cases same
  rfl

/-- The exact endpoint norm bound of the same zero-centered cap square is twice its squared half-width. -/
theorem normSqBound_eq (cap : Cap original index) : cap.box.normSqBound = 2 * cap.radius ^ 2 := by
  change 2 * cap.box.coordinateSqBound = 2 * cap.radius ^ 2
  rewrite [Box.coordinateSqBound_eq_original]
  change 2 * max (max ((-cap.radius) ^ 2) (cap.radius ^ 2))
    (max ((-cap.radius) ^ 2) (cap.radius ^ 2)) = 2 * cap.radius ^ 2
  have negative : (-cap.radius) ^ 2 = cap.radius ^ 2 := by ring1
  simp only [-eq_self, -iff_self, negative, Fraction.Order.Basic.max_self]
  rfl

/-- Every actual cap parameter has quadrance at most twice the same retained squared half-width. -/
theorem parameter_upper (cap : Cap original index) {point : Gaussian.Basic.Canonical}
    (inside : cap.box.Contains point) : Gaussian.Norm.Basic.normSq point ≤ 2 * cap.radius ^ 2 :=
  (Box.normSq_le_normSqBound inside).trans_eq cap.normSqBound_eq

/-- Every point of the cap remains inside its same original branch source. -/
theorem refines_neighborhood (cap : Cap original index) : cap.box.Refines (cap.neighborhoods.box index) :=
  square_refines cap.neighborhoods index cap.radius_positive.le cap.radius_lt.le

/-- The cap's original parameter square lies strictly inside the same retained branch source. -/
theorem strict_neighborhood (cap : Cap original index) : cap.box.StrictInterior (cap.neighborhoods.box index) := by
  rw [cap.neighborhoods.box_eq_centeredBox index]
  have lower : 0 - cap.neighborhoods.radius index < -cap.radius :=
    (show 0 - cap.neighborhoods.radius index = -cap.neighborhoods.radius index by ring1).trans_lt
      (Order.Arithmetic.neg_lt_neg_direct cap.radius_lt)
  have upper : cap.radius < 0 + cap.neighborhoods.radius index :=
    cap.radius_lt.trans_eq (Fraction.Field.zero_add _).symm
  exact ⟨lower, upper, lower, upper⟩

/-- Transport cap-square containment to the same original branch parameter box. -/
theorem parameter_inside (cap : Cap original index) {point : Gaussian.Basic.Canonical}
    (inside : cap.box.Contains point) : (cap.neighborhoods.box index).Contains point :=
  cap.refines_neighborhood.contains inside

/-- The original four counterclockwise parameter corners of the geometric branch cap. -/
@[expose] def vertex (cap : Cap original index) (corner : Fin 4) : Gaussian.Basic.Canonical :=
  Box.Square.corner cap.radius corner

/-- Every original parameter corner belongs to the same cap square. -/
theorem vertex_inside (cap : Cap original index) (corner : Fin 4) : cap.box.Contains (cap.vertex corner) :=
  Box.Square.corner_inside cap.radius cap.radius_positive.le corner

/-- Read the original cached branch-center realization, including its actual curve programs. -/
@[expose] def center (cap : Cap original index) :
    Point cap.neighborhoods index 0 (cap.neighborhoods.zero_inside index) :=
  cap.centerPoint

/-- Equal-owner transport retains the same complete original center coordinate and image caches. -/
theorem castOriginal_center (cap : Cap original index) {other : Neighborhoods curve} (same : original = other) :
    HEq (cap.castOriginal same).center cap.center := by
  cases same
  rfl

/-- Read the original corner coordinate, stored image and equation procedure without constructing a point again. -/
@[expose] def vertexPoint (cap : Cap original index) (corner : Fin 4) :
    Point cap.neighborhoods index (cap.vertex corner) (cap.parameter_inside (cap.vertex_inside corner)) :=
  DependentVector.get cap.corners corner

/-- The cap's original two ordered parameter faces. -/
@[expose] def face (_cap : Cap original index) : Fin 2 → Stokes.OrientedTriangle 4 := Box.Square.face

/-- The signed parameter area of an actual retained branch-cap face. -/
@[expose] def faceArea (cap : Cap original index) (face : Fin 2) : Fraction.Rational :=
  Box.Square.faceArea cap.radius face

/-- Every actual branch-cap face has strictly positive parameter orientation. -/
theorem faceArea_positive (cap : Cap original index) (face : Fin 2) : 0 < cap.faceArea face :=
  Box.Square.faceArea_positive cap.radius_positive face

/-- The two original parameter faces sewn along their one actual oppositely directed diagonal. -/
@[expose] def patch (cap : Cap original index) : SewingTree.SewnPatch cap.face := Box.Square.cap

/-- The original branch cap retains precisely its four positively ordered exterior sides. -/
theorem patch_boundary (cap : Cap original index) : cap.patch.boundary = Box.Square.quadrilateral.boundary :=
  Box.Square.cap_boundary

/-- The original branch cap retains its one actual diagonal seam pair. -/
theorem patch_seams (cap : Cap original index) : cap.patch.seams = [Box.Square.quadrilateral.diagonal] :=
  Box.Square.cap_seams

/-- The original branch cap retains both of its actual parameter faces in their original order. -/
theorem patch_faces (cap : Cap original index) : cap.patch.faceIndices = [(0 : Fin 2), (1 : Fin 2)] :=
  Box.Square.cap_faces

/-- Construct a cap from the supplied original center cache and power coefficient.

The original center is retained unchanged. Only the four new radius
corners construct coordinates, images and equation procedures. Both the
original neighborhood family and supplied coefficient are stored outside
corner production; neither preparation is reconstructed by this operation.
-/
@[expose] def ofCenter (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    (radius : Fraction.Rational) (positive : 0 < radius) (small : radius < neighborhoods.radius index)
    (coefficient : Fraction.Rational)
    (coefficient_eq : coefficient = Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial 0 ⟨sheets, neighborhoods.sheetsPositive⟩) (neighborhoods.box index))
    (center : Point neighborhoods index 0 (neighborhoods.zero_inside index)) :
    Cap neighborhoods index :=
  let corners := DependentVector.ofFn fun corner : Fin 4 =>
    let point := Box.Square.corner radius corner
    let inside := (square_refines neighborhoods index positive.le small.le).contains
      (Box.Square.corner_inside radius positive.le corner)
    (Point.ofCoordinate (neighborhoods.coordinate index point inside)).val
  ⟨⟨neighborhoods, rfl⟩, ⟨radius, positive, small⟩, ⟨coefficient, coefficient_eq⟩, center, corners⟩

/-- Prepare a cap at a supplied positive radius strictly inside the same original branch chart.

One power coefficient and one original center coordinate are prepared
before corner production. The shared center constructor retains them with
four new corner caches, using the same original neighborhood family.
-/
@[expose] def ofRadius (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    (radius : Fraction.Rational) (positive : 0 < radius) (small : radius < neighborhoods.radius index) :
    Cap neighborhoods index :=
  let coefficient := Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
    (Power.Gaussian.rootPolynomial 0 ⟨sheets, neighborhoods.sheetsPositive⟩) (neighborhoods.box index)
  let center := (Point.ofCoordinate (neighborhoods.coordinate index 0 (neighborhoods.zero_inside index))).val
  ofCenter neighborhoods index radius positive small coefficient rfl center

/-- A smaller cap retaining the same complete center cache and power coefficient inside its original cap.

The requested radius, actual smaller cap and strict parameter inclusion
remain linked. The original nominal neighborhood owner is unchanged;
the center identity concerns the full coordinate and paired image caches.
-/
abbrev Refinement (cap : Cap original index) (radius : Fraction.Rational) : Type 2 :=
  { smaller : Cap original index // smaller.radius = radius ∧ smaller.coefficient = cap.coefficient ∧
    HEq smaller.center cap.center ∧ smaller.box.StrictInterior cap.box }

/-- Construct a strictly smaller cap using the same original center cache and stored power coefficient.

The original family supplies every new corner inverse. Equal-owner
transport retains the actual family and data after construction, while
the result keeps the requested radius and complete center identity.
-/
def refine (cap : Cap original index) (radius : Fraction.Rational) (positive : 0 < radius)
    (small : radius < cap.radius) : Refinement cap radius := by
  let raw := ofCenter cap.neighborhoods index radius positive (small.trans cap.radius_lt)
    cap.coefficient cap.coefficient_eq cap.center
  let smaller := raw.castOriginal cap.neighborhoods_eq
  have radius_eq : smaller.radius = radius := (raw.castOriginal_radius cap.neighborhoods_eq).trans rfl
  have coefficient_eq : smaller.coefficient = cap.coefficient :=
    (raw.castOriginal_coefficient cap.neighborhoods_eq).trans rfl
  have center_eq : HEq smaller.center cap.center := (raw.castOriginal_center cap.neighborhoods_eq).trans (by rfl)
  have narrower : smaller.radius < cap.radius := radius_eq.symm ▸ small
  have lower := Order.Arithmetic.neg_lt_neg_direct narrower
  exact ⟨smaller, radius_eq, coefficient_eq, center_eq, lower, narrower, lower, narrower⟩

/-- Construct an original branch cap at one quarter of its own retained chart half-width.

The original positive chart radius supplies every numerical and containment
witness. Both the affine terminal and higher-degree original inverse banks
therefore construct their geometric cap without caller-supplied evidence.
-/
@[expose] def ofNeighborhoods (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    Cap neighborhoods index :=
  ofRadius neighborhoods index (neighborhoods.capRadius index)
    (neighborhoods.capRadius_positive index) (neighborhoods.capRadius_lt index)

/-- The constructed default cap retains exactly its prescribed original parameter square. -/
theorem ofNeighborhoods_box (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    (ofNeighborhoods neighborhoods index).box = neighborhoods.capBox index := rfl

/-- Prepare a point of the same retained cap using its original neighborhood and complete curve-map cache. -/
def point (cap : Cap original index) (parameter : Gaussian.Basic.Canonical) (inside : cap.box.Contains parameter) :
    Point cap.neighborhoods index parameter (cap.parameter_inside inside) :=
  (Point.ofCoordinate (cap.neighborhoods.coordinate index parameter (cap.parameter_inside inside))).val

/-- Construct an actual boundary-side image using the same retained branch cap and original corner caches.

Both endpoints reuse the corresponding stored corner point by exact
parameter transport. An interior unit parameter constructs one original
coordinate and retains its image and equation procedure for later requests.
-/
@[expose] def edgePoint (cap : Cap original index) (side : Fin 4) (time : Fraction.Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    Point cap.neighborhoods index (Box.Square.edgePoint cap.radius side time)
      (cap.parameter_inside (Box.Square.edgePoint_inside cap.radius_positive.le side inside)) :=
  if first : time = 0 then
    (cap.vertexPoint (Box.Square.edge side).start).transport (by
      rw [first]
      exact (Box.Square.edgePoint_zero cap.radius side).symm)
  else if last : time = 1 then
    (cap.vertexPoint (Box.Square.edge side).finish).transport (by
      rw [last]
      exact (Box.Square.edgePoint_one cap.radius side).symm)
  else
    cap.point (Box.Square.edgePoint cap.radius side time)
      (Box.Square.edgePoint_inside cap.radius_positive.le side inside)

/-- The actual boundary-side source uses the identical original stored corner image. -/
theorem edgePoint_zero_image (cap : Cap original index) (side : Fin 4) :
    (cap.edgePoint side 0 (by constructor <;> decide)).image =
      (cap.vertexPoint (Box.Square.edge side).start).image := by
  unfold edgePoint
  rw [dite_eq_left rfl]
  exact Point.transport_image _ _

/-- The actual boundary-side target uses the identical original stored corner image. -/
theorem edgePoint_one_image (cap : Cap original index) (side : Fin 4) :
    (cap.edgePoint side 1 (by constructor <;> decide)).image =
      (cap.vertexPoint (Box.Square.edge side).finish).image := by
  unfold edgePoint
  rw [dite_eq_right (by decide : (1 : Fraction.Rational) ≠ 0), dite_eq_left rfl]
  exact Point.transport_image _ _

/-- Prepare a jet between two retained cap-point coordinates using the same cached original power coefficient. -/
def jet (cap : Cap original index) {firstParameter secondParameter : Gaussian.Basic.Canonical}
    {firstInside : (cap.neighborhoods.box index).Contains firstParameter}
    {secondInside : (cap.neighborhoods.box index).Contains secondParameter}
    (first : Point cap.neighborhoods index firstParameter firstInside)
    (second : Point cap.neighborhoods index secondParameter secondInside) : Jet first.coordinate second.coordinate :=
  Jet.ofCoefficient first.coordinate second.coordinate cap.coefficient cap.coefficient_eq

/-- Every actual cap-point jet has paired tangent quadrance at least one, including the ramification center. -/
theorem chart_regular (cap : Cap original index) {firstParameter secondParameter : Gaussian.Basic.Canonical}
    {firstInside : (cap.neighborhoods.box index).Contains firstParameter}
    {secondInside : (cap.neighborhoods.box index).Contains secondParameter}
    {first : Point cap.neighborhoods index firstParameter firstInside}
    {second : Point cap.neighborhoods index secondParameter secondInside}
    (jet : Jet first.coordinate second.coordinate) (stage : Nat) :
    1 ≤ Gaussian.Basic.Canonical.normSq (jet.trace.certificate stage).slope +
      Gaussian.Basic.Canonical.normSq (jet.sheetTrace.certificate stage).slope := jet.image_regular stage

end Cap

end Purelib.Curves.Superelliptic.Branches.Neighborhoods
