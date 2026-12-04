module
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.Affine

public import Purelib.Geometry.Plane.Metric.Positive
public import Purelib.Geometry.Plane.Sector.Dissection
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Triangle corners in an original Gram metric

Corner pairs retain the Gram determinant as their quadratic parameter. The
three sectors dissect a metric half plane after translating their origins,
applying a half turn to the last corner and reordering the actual occurrences.
The projected product identity is separate from this geometric partition.
-/

public section

namespace Purelib.Geometry.Triangles.Metric

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Quadratic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Point.Vector (displacement opposite)
open Point.Determinant (positionDeterminant)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {K : Type*} [ExplicitField K]

/-- The actual corner pair of three original points in their supplied Gram form. -/
@[expose] def corner (form : Gram K) (base first second : Point K) : Pair K form.determinant :=
  form.turn (displacement base first) (displacement base second)

/-- Cyclically changing the base vertex preserves the oriented triangle determinant. -/
theorem determinant_cycle (a b c : Point K) :
    positionDeterminant (displacement b c) (displacement b a) =
      positionDeterminant (displacement a b) (displacement a c) := by
  unfold displacement positionDeterminant
  ring1

/-- The corner norm equals the two actual side quadrances in the original metric. -/
theorem corner_norm (form : Gram K) (a b c : Point K) :
    (corner form a b c).norm =
      form.quadrance (displacement a b) * form.quadrance (displacement a c) :=
  form.turn_norm _ _

/-- Translating all three vertices preserves the actual metric corner pair. -/
theorem corner_translate (form : Gram K) (a b c shift : Point K) :
    corner form ⟨a.x + shift.x, a.y + shift.y⟩
      ⟨b.x + shift.x, b.y + shift.y⟩ ⟨c.x + shift.x, c.y + shift.y⟩ = corner form a b c := by
  unfold corner
  rewrite [Point.Vector.displacement_translate, Point.Vector.displacement_translate]
  rfl

/-- The actual third corner is carried to its dissection sector by the metric half-turn map. -/
theorem third_corner_halfTurn (form : Gram K) (a b c : Point K) :
    corner form c a b = form.turn (displacement a c) (displacement b c) := by
  unfold corner
  rewrite [Point.Vector.displacement_reverse a c, Point.Vector.displacement_reverse b c]
  exact form.turn_halfTurn _ _

/-- Multiplying the three actual corner pairs yields their negative side-quadrance product.

This is the projected half-turn identity. The geometric dissection below
retains the half-open sectors needed to determine the complete-turn lift.
-/
theorem corners_product (form : Gram K) (a b c : Point K) :
    corner form a b c * corner form b c a * corner form c a b =
      Pair.scalar (-(form.quadrance (displacement a b) *
        form.quadrance (displacement b c) * form.quadrance (displacement c a))) := by
  rewrite [third_corner_halfTurn form a b c]
  unfold corner
  rewrite [Point.Vector.displacement_reverse a b]
  calc
    _ = form.turn (displacement a b) (displacement a c) *
        form.turn (displacement a c) (displacement b c) *
          form.turn (displacement b c) (opposite (displacement a b)) := by
      rewrite [mul_assoc, mul_comm (form.turn (displacement b c) (opposite (displacement a b))),
        ← mul_assoc]
      rfl
    _ = Pair.scalar (-(form.quadrance (displacement a b) *
        form.quadrance (displacement a c) * form.quadrance (displacement b c))) :=
      form.turn_cycle_product _ _ _
    _ = _ := by
      apply congrArg Pair.scalar
      rewrite [Point.Vector.displacement_reverse a c]
      change -(form.quadrance (displacement a b) * form.quadrance (displacement a c) *
        form.quadrance (displacement b c)) =
          -(form.quadrance (displacement a b) * form.quadrance (displacement b c) *
            form.quadrance ⟨-(displacement a c).x, -(displacement a c).y⟩)
      rewrite [form.quadrance_halfTurn]
      ring1

/-- Positive oriented area proves that both original corner directions are nonzero. -/
theorem corner_vectors_nonzero (a b c : Point Rational)
    (orientation : 0 < positionDeterminant (displacement a b) (displacement a c)) :
    displacement a b ≠ ⟨0, 0⟩ ∧ displacement a c ≠ ⟨0, 0⟩ := by
  constructor
  · intro zero
    rewrite [zero] at orientation
    change (0 : Rational) < 0 * (displacement a c).y - (displacement a c).x * 0 at orientation
    rewrite [zero_mul, mul_zero, sub_self] at orientation
    exact orientation.false
  · intro zero
    rewrite [zero] at orientation
    change (0 : Rational) < (displacement a b).x * 0 - 0 * (displacement a b).y at orientation
    rewrite [zero_mul, mul_zero, sub_self] at orientation
    exact orientation.false

/-- The actual metric corner of a positive oriented rational triangle is nonzero. -/
theorem corner_ne_zero (form : Gram Rational) (positive : form.Positive) (a b c : Point Rational)
    (orientation : 0 < positionDeterminant (displacement a b) (displacement a c)) :
    corner form a b c ≠ 0 := by
  have nonzero := corner_vectors_nonzero a b c orientation
  exact form.turn_ne_zero positive _ _ nonzero.1 nonzero.2

/-- The actual three corner sectors give an exhaustive half-open metric half plane.

The first corner stays fixed, the third is carried by the rational half turn,
and the second closes the partition at the excluded opposite initial ray.
-/
theorem corner_partition (form : Gram Rational) (positive : form.Positive) (a b c vector : Point Rational)
    (orientation : 0 < positionDeterminant (displacement a b) (displacement a c)) :
    Sector.HalfTurnContains form (displacement a b) vector ↔
      Sector.Contains (displacement a b) (displacement a c) vector ∨
        Sector.Contains (opposite (displacement c a)) (opposite (displacement c b)) vector ∨
          Sector.Contains (displacement b c) (displacement b a) vector := by
  have side : (⟨(displacement a c).x - (displacement a b).x,
      (displacement a c).y - (displacement a b).y⟩ : Point Rational) = displacement b c := by
    apply Point.ext <;> unfold displacement <;> ring1
  have oppositeSide : (⟨-(displacement a b).x, -(displacement a b).y⟩ : Point Rational) =
      displacement b a := (Point.Vector.displacement_reverse a b).symm
  have partition := Sector.triangle_partition form positive (displacement a b) (displacement a c)
    vector orientation
  rewrite [side, oppositeSide] at partition
  rewrite [Point.Vector.displacement_reverse a c, Point.Vector.displacement_reverse b c,
    Point.Vector.opposite_opposite, Point.Vector.opposite_opposite]
  exact partition

set_option genInjectivity false in
/-- A metric corner with cached vectors and turn, indexed by its original vertices.

The defining equalities bind every cache to the supplied points and original
Gram form. The orientation certificate concerns the retained turn itself.
-/
structure Corner (form : Gram Rational) (base first second : Point Rational) where
  /-- The retained displacement to the first endpoint. -/
  left : Point Rational
  /-- The retained displacement uses the original endpoints. -/
  left_eq : left = displacement base first
  /-- The retained displacement to the second endpoint. -/
  right : Point Rational
  /-- The retained displacement uses the original endpoints. -/
  right_eq : right = displacement base second
  /-- The metric turn computed from the retained vectors. -/
  turn : Pair Rational form.determinant
  /-- The retained turn uses the original metric and those same cached vectors. -/
  turn_eq : turn = form.turn left right
  /-- The actual corner is positively oriented. -/
  oriented : 0 < turn.im

constructive_injectivity Corner

namespace Corner

/-- Compute an oriented corner's vectors once, then compute its original metric turn. -/
@[expose] def ofVertices (form : Gram Rational) (a b c : Point Rational)
    (orientation : 0 < positionDeterminant (displacement a b) (displacement a c)) : Corner form a b c :=
  let left := displacement a b
  let right := displacement a c
  let turn := form.turn left right
  ⟨left, rfl, right, rfl, turn, rfl, orientation⟩

/-- Read the retained corner pair as the turn of its original vertex occurrence. -/
theorem turn_readback {form : Gram Rational} {a b c : Point Rational} (value : Corner form a b c) :
    value.turn = corner form a b c := by
  rewrite [value.turn_eq, value.left_eq, value.right_eq]
  rfl

/-- Strict orientation makes the cached corner pair nonzero. -/
theorem turn_ne_zero {form : Gram Rational} {a b c : Point Rational}
    (value : Corner form a b c) : value.turn ≠ 0 := by
  intro zero
  have orientation := value.oriented
  rewrite [zero] at orientation
  change (0 : Rational) < 0 at orientation
  exact orientation.false

/-- Cached corners at the same original vertices and Gram form are uniquely determined by their exact readbacks. -/
theorem unique {form : Gram Rational} {a b c : Point Rational} (first second : Corner form a b c) :
    first = second := by
  cases first with
  | mk left left_eq right right_eq turn turn_eq oriented =>
      cases second with
      | mk otherLeft otherLeft_eq otherRight otherRight_eq otherTurn otherTurn_eq otherOriented =>
          have leftSame := left_eq.trans otherLeft_eq.symm
          cases leftSame
          have rightSame := right_eq.trans otherRight_eq.symm
          cases rightSame
          have turnSame := turn_eq.trans otherTurn_eq.symm
          cases turnSame
          rfl

end Corner

set_option genInjectivity false in
/-- The original triangle corners together with their derived geometric dissection.

The certificate retains the three source-indexed corners. Membership uses
their exact cached vectors, including the half-turn image of the third corner.
-/
structure Dissection (form : Gram Rational) (a b c : Point Rational) where
  /-- The original first corner occurrence and its cached data. -/
  first : Corner form a b c
  /-- The original second corner occurrence and its cached data. -/
  second : Corner form b c a
  /-- The original third corner occurrence and its cached data. -/
  third : Corner form c a b
  /-- The dissection exhausts precisely the original metric half plane. -/
  partition : ∀ vector : Point Rational,
    Sector.HalfTurnContains form first.left vector ↔
      Sector.Contains first.left first.right vector ∨
        Sector.Contains (opposite third.left) (opposite third.right) vector ∨
          Sector.Contains second.left second.right vector

constructive_injectivity Dissection

namespace Dissection

/-- A retained dissection at the same original vertices and Gram form has uniquely determined corner caches. -/
theorem unique {form : Gram Rational} {a b c : Point Rational} (first second : Dissection form a b c) :
    first = second := by
  cases first with
  | mk firstCorner secondCorner thirdCorner partition =>
      cases second with
      | mk otherFirst otherSecond otherThird otherPartition =>
          have firstSame := Corner.unique firstCorner otherFirst
          cases firstSame
          have secondSame := Corner.unique secondCorner otherSecond
          cases secondSame
          have thirdSame := Corner.unique thirdCorner otherThird
          cases thirdSame
          rfl

/-- Read the actual cached outgoing vector at the original cyclic corner position. -/
@[expose] def edgeVectorAt {form : Gram Rational} {a b c : Point Rational} (value : Dissection form a b c)
    (position : Fin 3) : Point Rational :=
  if position.val = 0 then value.first.left else if position.val = 1 then value.second.left else value.third.left

/-- Read the actual cached incoming ray from the original cyclic corner, pointing toward the preceding vertex. -/
@[expose] def rightVectorAt {form : Gram Rational} {a b c : Point Rational} (value : Dissection form a b c)
    (position : Fin 3) : Point Rational :=
  if position.val = 0 then value.first.right else if position.val = 1 then value.second.right else value.third.right

/-- Read the original cached turn at its actual cyclic corner position. -/
@[expose] def turnAt {form : Gram Rational} {a b c : Point Rational} (value : Dissection form a b c)
    (position : Fin 3) : Pair Rational form.determinant :=
  if position.val = 0 then value.first.turn else if position.val = 1 then value.second.turn else value.third.turn

/-- The original cached corner pair is the metric turn between its same retained outgoing and incoming rays. -/
theorem turnAt_eq {form : Gram Rational} {a b c : Point Rational} (value : Dissection form a b c)
    (position : Fin 3) :
    value.turnAt position = form.turn (value.edgeVectorAt position) (value.rightVectorAt position) := by
  unfold turnAt edgeVectorAt rightVectorAt
  split
  · exact value.first.turn_eq
  · split
    · exact value.second.turn_eq
    · exact value.third.turn_eq

/-- Every selected original corner cache remains nonzero. -/
theorem turnAt_nonzero {form : Gram Rational} {a b c : Point Rational} (value : Dissection form a b c)
    (position : Fin 3) : value.turnAt position ≠ 0 := by
  unfold turnAt
  split
  · exact value.first.turn_ne_zero
  · split
    · exact value.second.turn_ne_zero
    · exact value.third.turn_ne_zero

/-- Construct the actual corner caches and derive the geometric half-turn partition. -/
@[expose] def ofVertices (form : Gram Rational) (positive : form.Positive) (a b c : Point Rational)
    (orientation : 0 < positionDeterminant (displacement a b) (displacement a c)) :
    Dissection form a b c :=
  let first := Corner.ofVertices form a b c orientation
  let second := Corner.ofVertices form b c a
    ((determinant_cycle a b c).symm ▸ orientation)
  let third := Corner.ofVertices form c a b
    ((determinant_cycle b c a).symm ▸ (determinant_cycle a b c).symm ▸ orientation)
  ⟨first, second, third, fun vector => corner_partition form positive a b c vector orientation⟩

/-- The transported corner caches share the actual seams of the half-turn dissection. -/
theorem seams {form : Gram Rational} {a b c : Point Rational} (value : Dissection form a b c) :
    opposite value.third.left = value.first.right ∧
      opposite value.third.right = value.second.left ∧
        value.second.right = opposite value.first.left := by
  constructor
  · rewrite [value.third.left_eq, value.first.right_eq, Point.Vector.displacement_reverse a c,
      Point.Vector.opposite_opposite]
    rfl
  · constructor
    · rewrite [value.third.right_eq, value.second.left_eq, Point.Vector.displacement_reverse b c,
        Point.Vector.opposite_opposite]
      rfl
    · rewrite [value.second.right_eq, value.first.left_eq]
      exact Point.Vector.displacement_reverse a b

/-- The retained third corner is the metric turn between the two actual internal dissection seams. -/
theorem third_turn {form : Gram Rational} {a b c : Point Rational} (value : Dissection form a b c) :
    value.third.turn = form.turn value.first.right value.second.left := by
  rewrite [value.third.turn_eq, ← value.seams.1, ← value.seams.2.1]
  exact (form.turn_halfTurn value.third.left value.third.right).symm

/-- The retained middle side is the difference of the retained first-corner vectors. -/
theorem middle_side {form : Gram Rational} {a b c : Point Rational} (value : Dissection form a b c) :
    value.second.left = ⟨value.first.right.x - value.first.left.x,
      value.first.right.y - value.first.left.y⟩ := by
  rewrite [value.second.left_eq, value.first.right_eq, value.first.left_eq]
  apply Point.ext <;> unfold displacement <;> ring1

/-- The derived dissection is pairwise disjoint for every tested vector. -/
theorem disjoint {form : Gram Rational} {a b c : Point Rational}
    (value : Dissection form a b c) (vector : Point Rational) :
    ¬ (Sector.Contains value.first.left value.first.right vector ∧
      Sector.Contains (opposite value.third.left) (opposite value.third.right) vector) ∧
    ¬ (Sector.Contains (opposite value.third.left) (opposite value.third.right) vector ∧
      Sector.Contains value.second.left value.second.right vector) ∧
    ¬ (Sector.Contains value.first.left value.first.right vector ∧
      Sector.Contains value.second.left value.second.right vector) := by
  have seam := value.seams
  rewrite [seam.1, seam.2.1, seam.2.2]
  constructor
  · exact Sector.adjacent_disjoint _ _ _ vector
  · constructor
    · exact Sector.adjacent_disjoint _ _ _ vector
    · rewrite [value.middle_side]
      exact Sector.triangle_first_third_disjoint _ _ vector

/-- The three retained turn caches satisfy the projected triangle product identity. -/
theorem turns_product {form : Gram Rational} {a b c : Point Rational} (value : Dissection form a b c) :
    value.first.turn * value.second.turn * value.third.turn =
      Pair.scalar (-(form.quadrance (displacement a b) *
        form.quadrance (displacement b c) * form.quadrance (displacement c a))) := by
  rewrite [value.first.turn_readback, value.second.turn_readback, value.third.turn_readback]
  exact corners_product form a b c

end Dissection

end Purelib.Geometry.Triangles.Metric

public section

namespace Purelib.Geometry.Triangles.Metric.Corner

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Data.Rat.Fraction (Rational)

variable {form : Gram Rational} {base first last middle : Point Rational}

/-- Split an original corner using its saved endpoint vectors and one supplied actual middle-ray cache.

Both original endpoint vectors and their complete displacement equations
are adopted directly. The same supplied middle vector is shared by the
two children; only their two genuinely missing metric turns are computed.
The two actual positive determinants certify the child orientations.
-/
def split (original : Corner form base first last) (ray : Point Rational)
    (rayOriginal : ray = displacement base middle)
    (initial : 0 < positionDeterminant original.left ray)
    (terminal : 0 < positionDeterminant ray original.right) :
    Corner form base first middle × Corner form base middle last :=
  let firstTurn := form.turn original.left ray
  let lastTurn := form.turn ray original.right
  (⟨original.left, original.left_eq, ray, rayOriginal, firstTurn, rfl, initial⟩,
    ⟨ray, rayOriginal, original.right, original.right_eq, lastTurn, rfl, terminal⟩)

/-- The complete split factory retains the original vector/readback fields and its one supplied shared middle vector. -/
theorem split_original (original : Corner form base first last) (ray : Point Rational)
    (rayOriginal : ray = displacement base middle)
    (initial : 0 < positionDeterminant original.left ray)
    (terminal : 0 < positionDeterminant ray original.right) :
    split original ray rayOriginal initial terminal =
      let firstTurn := form.turn original.left ray
      let lastTurn := form.turn ray original.right
      (⟨original.left, original.left_eq, ray, rayOriginal, firstTurn, rfl, initial⟩,
        ⟨ray, rayOriginal, original.right, original.right_eq, lastTurn, rfl, terminal⟩) := by rfl

/-- The child fields keep the four actual ray pointers and read back only the two new metric turn caches. -/
theorem split_fields (original : Corner form base first last) (ray : Point Rational)
    (rayOriginal : ray = displacement base middle)
    (initial : 0 < positionDeterminant original.left ray)
    (terminal : 0 < positionDeterminant ray original.right) :
    (split original ray rayOriginal initial terminal).1.left = original.left ∧
      (split original ray rayOriginal initial terminal).1.right = ray ∧
      (split original ray rayOriginal initial terminal).2.left = ray ∧
      (split original ray rayOriginal initial terminal).2.right = original.right ∧
      (split original ray rayOriginal initial terminal).1.turn = form.turn original.left ray ∧
      (split original ray rayOriginal initial terminal).2.turn = form.turn ray original.right := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

open Purelib.Algebra.Quadratic (Pair)

/-- A new Gram form keeps the same strict orientation of the original cached corner vectors.

The imaginary turn coordinate is the actual determinant of those same
vectors in either form. Transporting the original orientation through its
saved turn equation needs neither metric equality nor a new sign test.
-/
theorem reform_oriented (newForm : Gram Rational) (original : Corner form base first last) :
    0 < (newForm.turn original.left original.right).im := by
  have same : original.turn.im = (newForm.turn original.left original.right).im :=
    congrArg (fun turn : Pair Rational form.determinant => turn.im) original.turn_eq
  exact same ▸ original.oriented

/-- Put the same retained geometric corner in an independently supplied Gram form.

Both original vectors and their complete displacement equations are
adopted literally. Only the new form's metric turn is computed. Orientation
comes from the original cache; no relation between the two metric turns,
positive lifts, or ambient metric owners is asserted.
-/
def reform (newForm : Gram Rational) (original : Corner form base first last) : Corner newForm base first last :=
  let turn := newForm.turn original.left original.right
  ⟨original.left, original.left_eq, original.right, original.right_eq, turn, rfl,
    reform_oriented newForm original⟩

/-- The complete new-form factory retains the original geometric fields and computes only its own turn. -/
theorem reform_original (newForm : Gram Rational) (original : Corner form base first last) :
    reform newForm original =
      let turn := newForm.turn original.left original.right
      ⟨original.left, original.left_eq, original.right, original.right_eq, turn, rfl,
        reform_oriented newForm original⟩ := by rfl

/-- The two original vector pointers remain unchanged and the new turn reads its actual supplied form. -/
theorem reform_fields (newForm : Gram Rational) (original : Corner form base first last) :
    (reform newForm original).left = original.left ∧ (reform newForm original).right = original.right ∧
      (reform newForm original).turn = newForm.turn original.left original.right :=
  ⟨rfl, rfl, rfl⟩

end Purelib.Geometry.Triangles.Metric.Corner

end

namespace Purelib.Geometry.Triangles.Metric.Corner

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Data.Rat.Fraction (Rational)

/-- Retain two actual oriented rays as a corner at their affine germ endpoints.

The supplied vectors remain the stored left and right operands. The
endpoints are base plus each original vector; only their metric turn is
computed. They need not be endpoints of any underlying curved path.
-/
def ofRays (form : Gram Rational) (base left right : Point Rational)
    (oriented : 0 < positionDeterminant left right) :
    Corner form base ⟨base.x + left.x, base.y + left.y⟩ ⟨base.x + right.x, base.y + right.y⟩ :=
  { left, left_eq := by apply Point.ext <;> dsimp only [displacement] <;> ring1
    right, right_eq := by apply Point.ext <;> dsimp only [displacement] <;> ring1
    turn := form.turn left right
    turn_eq := rfl
    oriented }

/-- The complete factory adopts the supplied vector values and any equivalent displacement certificates. -/
theorem ofRays_original (form : Gram Rational) (base left right : Point Rational)
    (oriented : 0 < positionDeterminant left right)
    (left_original : left = displacement base ⟨base.x + left.x, base.y + left.y⟩)
    (right_original : right = displacement base ⟨base.x + right.x, base.y + right.y⟩) :
    ofRays form base left right oriented =
      ⟨left, left_original, right, right_original, form.turn left right, rfl, oriented⟩ := by rfl

/-- Both original ray values and their same computed metric turn are retained literally. -/
theorem ofRays_fields (form : Gram Rational) (base left right : Point Rational)
    (oriented : 0 < positionDeterminant left right) :
    (ofRays form base left right oriented).left = left ∧
      (ofRays form base left right oriented).right = right ∧
      (ofRays form base left right oriented).turn = form.turn left right :=
  ⟨rfl, rfl, rfl⟩

end Purelib.Geometry.Triangles.Metric.Corner

public section

namespace Purelib.Geometry.Triangles.Metric.Dissection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Affine (translationPoint)
open Purelib.Geometry.Plane.Point.Vector
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {sourceForm : Gram Rational} {a b c : Point Rational}

/-- A positive affine matrix preserves the actual original triangle orientation.

Translation changes neither original displacement. The retained first
corner and the matrix determinant multiply to the target oriented area;
no metric isometry or equality between original and image turns is used.
-/
theorem affineImage_orientation (source : Dissection sourceForm a b c)
    (matrix : Matrix2 Rational) (offset : Point Rational) (oriented : 0 < matrix.determinant) :
    0 < positionDeterminant
      (displacement (translationPoint offset.x offset.y (transform matrix a))
        (translationPoint offset.x offset.y (transform matrix b)))
      (displacement (translationPoint offset.x offset.y (transform matrix a))
        (translationPoint offset.x offset.y (transform matrix c))) := by
  have original := source.first.oriented
  rewrite [source.first.turn_eq, source.first.left_eq, source.first.right_eq] at original
  change 0 < positionDeterminant (displacement a b) (displacement a c) at original
  change 0 < positionDeterminant
    (displacement ⟨(transform matrix a).x + offset.x, (transform matrix a).y + offset.y⟩
      ⟨(transform matrix b).x + offset.x, (transform matrix b).y + offset.y⟩)
    (displacement ⟨(transform matrix a).x + offset.x, (transform matrix a).y + offset.y⟩
      ⟨(transform matrix c).x + offset.x, (transform matrix c).y + offset.y⟩)
  rewrite [displacement_translate, displacement_translate, transform_displacement, transform_displacement,
    transform_determinant]
  exact Arithmetic.mul_pos_direct oriented original

/-- Adopt an actual affine-image dissection or construct only its missing three corner caches.

The original source triangle, positive matrix, translation and target Gram
remain supplied operands. A saved image is returned whole. Otherwise the
existing vertex constructor computes the actual image corners once from
the derived positive area; no original or image turn is assumed equal.
-/
def affineImage (source : Dissection sourceForm a b c) (target : Gram Rational) (positive : target.Positive)
    (matrix : Matrix2 Rational) (offset : Point Rational) (oriented : 0 < matrix.determinant)
    (saved : Option (Dissection target
      (translationPoint offset.x offset.y (transform matrix a))
      (translationPoint offset.x offset.y (transform matrix b))
      (translationPoint offset.x offset.y (transform matrix c)))) :
    Dissection target
      (translationPoint offset.x offset.y (transform matrix a))
      (translationPoint offset.x offset.y (transform matrix b))
      (translationPoint offset.x offset.y (transform matrix c)) :=
  match saved with
  | some actual => actual
  | none => ofVertices target positive
      (translationPoint offset.x offset.y (transform matrix a))
      (translationPoint offset.x offset.y (transform matrix b))
      (translationPoint offset.x offset.y (transform matrix c))
      (affineImage_orientation source matrix offset oriented)

/-- A supplied affine-image cache is adopted with every original field and certificate unchanged. -/
theorem affineImage_some (source : Dissection sourceForm a b c) (target : Gram Rational)
    (positive : target.Positive) (matrix : Matrix2 Rational) (offset : Point Rational)
    (oriented : 0 < matrix.determinant)
    (actual : Dissection target
      (translationPoint offset.x offset.y (transform matrix a))
      (translationPoint offset.x offset.y (transform matrix b))
      (translationPoint offset.x offset.y (transform matrix c))) :
    affineImage source target positive matrix offset oriented (some actual) = actual := by rfl

/-- An absent affine-image cache uses the original three-vertex dissection constructor on the exact image points. -/
theorem affineImage_none (source : Dissection sourceForm a b c) (target : Gram Rational)
    (positive : target.Positive) (matrix : Matrix2 Rational) (offset : Point Rational)
    (oriented : 0 < matrix.determinant) :
    affineImage source target positive matrix offset oriented none =
      ofVertices target positive
        (translationPoint offset.x offset.y (transform matrix a))
        (translationPoint offset.x offset.y (transform matrix b))
        (translationPoint offset.x offset.y (transform matrix c))
        (affineImage_orientation source matrix offset oriented) := by rfl

/-- Every image corner uses the same matrix on the corresponding original cached source rays.

Both possible cache branches retain the full target corner objects. Only
their exact displacement equations are read here; the target form and
turns remain independent of the original form and turns.
-/
theorem affineImage_corners (source : Dissection sourceForm a b c) (target : Gram Rational)
    (positive : target.Positive) (matrix : Matrix2 Rational) (offset : Point Rational)
    (oriented : 0 < matrix.determinant)
    (saved : Option (Dissection target
      (translationPoint offset.x offset.y (transform matrix a))
      (translationPoint offset.x offset.y (transform matrix b))
      (translationPoint offset.x offset.y (transform matrix c)))) :
    let actual := affineImage source target positive matrix offset oriented saved
    actual.first.left = transform matrix source.first.left ∧
      actual.first.right = transform matrix source.first.right ∧
      actual.second.left = transform matrix source.second.left ∧
      actual.second.right = transform matrix source.second.right ∧
      actual.third.left = transform matrix source.third.left ∧
      actual.third.right = transform matrix source.third.right := by
  let actual := affineImage source target positive matrix offset oriented saved
  have image (first last : Point Rational) :
      displacement (translationPoint offset.x offset.y (transform matrix first))
        (translationPoint offset.x offset.y (transform matrix last)) =
      transform matrix (displacement first last) :=
    (displacement_translate (transform matrix first) (transform matrix last) offset).trans
      (transform_displacement matrix first last)
  exact ⟨actual.first.left_eq.trans ((image a b).trans (congrArg (transform matrix) source.first.left_eq.symm)),
    actual.first.right_eq.trans ((image a c).trans (congrArg (transform matrix) source.first.right_eq.symm)),
    actual.second.left_eq.trans ((image b c).trans (congrArg (transform matrix) source.second.left_eq.symm)),
    actual.second.right_eq.trans ((image b a).trans (congrArg (transform matrix) source.second.right_eq.symm)),
    actual.third.left_eq.trans ((image c a).trans (congrArg (transform matrix) source.third.left_eq.symm)),
    actual.third.right_eq.trans ((image c b).trans (congrArg (transform matrix) source.third.right_eq.symm))⟩

end Purelib.Geometry.Triangles.Metric.Dissection

end
