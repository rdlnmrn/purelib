module
public import Purelib.Geometry.Plane.Sector.Splitting
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Geometry.Plane.Metric.Direction
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum

import Purelib.Geometry.Triangles.Metric
public import Purelib.Integration.Partition.Unit.Common
import Purelib.Integration.Partition.Unit.Basic
import Purelib.Data.Rat.Interval.Partition
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.List.GetD
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.Vector.Dependent

public import Purelib.Geometry.Triangles.Metric.Refinement
import Purelib.Geometry.Triangles.Metric.Isometry
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Order.PositiveMul
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Isometric correspondence of original half-open sectors

The two indexed sector views retain their original Corner caches. A supplied
oriented Gram isometry maps the actual source rays to the target rays up to
separately retained positive rational factors. These factors change the
endpoint-vector lengths while preserving the actual half-open cones.

This comparison adds ray provenance to the existing Gram isometry. An
original Corner owns one triangle corner; a face isometry owns a whole
triangle. Neither records these two independently scaled original rays,
which occur at inherited edge-split endpoints and subsequent chart changes.

Two actual finite cut trees of one proper sector can be refined together.
Their saved rays give ordered projective cut coordinates; the original unit
partition engine retains both parent occurrences. Missing local cuts adopt
the old endpoint vectors, while two separate grafts retain their original
point-indexed leaves and stored positive-ray isometries. This local operation
does not supply chart coverage or a global vertex-star assignment.
-/

public section

namespace Purelib.Geometry.Triangles.Metric.Sector

open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform transform_identity)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

variable {sourceForm middleForm targetForm : Gram Rational}
  {source : Sector sourceForm} {middle : Sector middleForm} {target : Sector targetForm}

set_option genInjectivity false in
/-- One retained positive rational ray-scaling correspondence under a linear chart map. -/
structure RayScaling (matrix : Matrix2 Rational) (sourceRay targetRay : Point Rational) where
  /-- The retained positive source-ray scale factor. -/
  factor : Rational
  /-- The retained ray scale factor is strictly positive. -/
  positive : 0 < factor
  /-- The target ray equals the scaled linear image of the source ray. -/
  ray_eq : targetRay = ⟨factor * (transform matrix sourceRay).x, factor * (transform matrix sourceRay).y⟩

constructive_injectivity RayScaling

set_option genInjectivity false in
/-- An actual oriented isometry of the two original half-open sectors, with independent positive ray factors.

Both original Corner views remain indices. The retained matrix and Gram
isometry act on their actual cached vectors. The two positive factors and
vector equations certify the same directed rays, rather than asking for an
angle, balance or lifted-turn equality.
-/
structure Isometry (source : Sector sourceForm) (target : Sector targetForm) where
  /-- The retained original invertible matrix sends source coordinates into the target chart. -/
  map : Matrix2.Invertible Rational
  /-- The same matrix is an actual oriented isometry between the original Gram owners. -/
  change : Gram.Isometry sourceForm targetForm map
  /-- The outgoing-ray positive scaling correspondence. -/
  left : RayScaling map.matrix source.corner.left target.corner.left
  /-- The incoming-ray positive scaling correspondence. -/
  right : RayScaling map.matrix source.corner.right target.corner.right

constructive_injectivity Isometry

namespace Isometry

/-- The actual target outgoing vector retains its positive source-ray factor. -/
abbrev leftFactor (value : Isometry source target) : Rational := value.left.factor

/-- The retained outgoing-ray factor is strictly positive. -/
theorem left_positive (value : Isometry source target) : 0 < value.leftFactor := value.left.positive

/-- The actual target incoming vector retains its positive source-ray factor. -/
abbrev rightFactor (value : Isometry source target) : Rational := value.right.factor

/-- The retained incoming-ray factor is strictly positive. -/
theorem right_positive (value : Isometry source target) : 0 < value.rightFactor := value.right.positive

/-- The outgoing vector equation uses the same original source cache and supplied matrix. -/
theorem left_eq (value : Isometry source target) :
    target.corner.left = ⟨value.leftFactor * (transform value.map.matrix source.corner.left).x,
      value.leftFactor * (transform value.map.matrix source.corner.left).y⟩ :=
  value.left.ray_eq

/-- The incoming vector equation uses the same original source cache and supplied matrix. -/
theorem right_eq (value : Isometry source target) :
    target.corner.right = ⟨value.rightFactor * (transform value.map.matrix source.corner.right).x,
      value.rightFactor * (transform value.map.matrix source.corner.right).y⟩ :=
  value.right.ray_eq

/-- Adopt positive rescalings of the same original rays in two charts with the same retained Gram form.

The constructed identity coordinate matrix and its original Gram isometry
are retained once. The supplied vector equations certify both actual rays,
including distinct scale factors at an inherited edge endpoint.
-/
@[expose] def ofScaled (same : sourceForm = targetForm) (leftFactor rightFactor : Rational)
    (left_positive : 0 < leftFactor) (right_positive : 0 < rightFactor)
    (left_eq : target.corner.left = ⟨leftFactor * source.corner.left.x, leftFactor * source.corner.left.y⟩)
    (right_eq : target.corner.right = ⟨rightFactor * source.corner.right.x, rightFactor * source.corner.right.y⟩) :
    Isometry source target := by
  cases same
  let map := Matrix2.Invertible.identity (by decide : (1 : Rational) ≠ 0)
  let change := Gram.Isometry.identity sourceForm map rfl
  exact ⟨map, change,
    ⟨leftFactor, left_positive,
      (by
        have matrix : map.matrix = Matrix2.identity := rfl
        rewrite [matrix, transform_identity]
        exact left_eq)⟩,
    ⟨rightFactor, right_positive,
      (by
        have matrix : map.matrix = Matrix2.identity := rfl
        rewrite [matrix, transform_identity]
        exact right_eq)⟩⟩

/-- Retain the same original cached sector through its identity coordinate isometry. -/
@[expose] def identity (sector : Sector sourceForm) : Isometry sector sector :=
  ofScaled rfl 1 1 (by decide) (by decide)
    (by apply Point.ext <;> exact (Fraction.one_mul _).symm)
    (by apply Point.ext <;> exact (Fraction.one_mul _).symm)

/-- Adopt the original isometry caches and actual positive ray equations while retaining both original corners. -/
@[expose] def ofRays (map : Matrix2.Invertible Rational) (change : Gram.Isometry sourceForm targetForm map)
    (leftFactor rightFactor : Rational) (left_positive : 0 < leftFactor) (right_positive : 0 < rightFactor)
    (left_eq : target.corner.left = ⟨leftFactor * (transform map.matrix source.corner.left).x,
      leftFactor * (transform map.matrix source.corner.left).y⟩)
    (right_eq : target.corner.right = ⟨rightFactor * (transform map.matrix source.corner.right).x,
      rightFactor * (transform map.matrix source.corner.right).y⟩) : Isometry source target :=
  ⟨map, change, ⟨leftFactor, left_positive, left_eq⟩, ⟨rightFactor, right_positive, right_eq⟩⟩

/-- The actual target corner pair is the supplied parameter image times both retained positive ray factors. -/
theorem turn (value : Isometry source target) : target.corner.turn =
    Pair.scale (value.leftFactor * value.rightFactor) (value.change.parameterMap.apply source.corner.turn) := by
  calc
    target.corner.turn = targetForm.turn target.corner.left target.corner.right := target.corner.turn_eq
    _ = Pair.scale (value.leftFactor * value.rightFactor)
        (targetForm.turn (transform value.map.matrix source.corner.left)
          (transform value.map.matrix source.corner.right)) := by
      rewrite [value.left_eq, value.right_eq]
      apply Pair.ext <;> dsimp only [Gram.turn, Gram.pairing, Pair.scale, positionDeterminant] <;> ring1
    _ = _ := congrArg (Pair.scale (value.leftFactor * value.rightFactor))
      ((value.change.turn source.corner.left source.corner.right).trans
        (congrArg value.change.parameterMap.apply source.corner.turn_eq.symm))

/-- The correspondence preserves the whole canonical lifted turn through the retained original parameter map. -/
theorem lifted (value : Isometry source target) (sourcePositive : sourceForm.Positive)
    (targetPositive : targetForm.Positive) : target.lifted targetPositive =
      Lifted.transport value.change.parameterMap value.change.positive targetPositive.2
        (source.lifted sourcePositive) :=
  (Corner.lifted_eq_of_turn_scale targetPositive (source.corner.transport value.change) target.corner
    (value.leftFactor * value.rightFactor) (Arithmetic.mul_pos_direct value.left_positive value.right_positive)
    value.turn).trans (Corner.transport_lifted value.change sourcePositive targetPositive source.corner)

/-- The actual matrix identifies the two original half-open cones at every vector, including their boundary rays. -/
theorem contains (value : Isometry source target) (vector : Point Rational) :
    Plane.Sector.Contains target.corner.left target.corner.right (transform value.map.matrix vector) ↔
      Plane.Sector.Contains source.corner.left source.corner.right vector := by
  have first : positionDeterminant target.corner.left (transform value.map.matrix vector) =
      value.leftFactor * positionDeterminant (transform value.map.matrix source.corner.left)
        (transform value.map.matrix vector) := by
    rewrite [value.left_eq]
    unfold positionDeterminant
    ring1
  have last : positionDeterminant (transform value.map.matrix vector) target.corner.right =
      value.rightFactor * positionDeterminant (transform value.map.matrix vector)
        (transform value.map.matrix source.corner.right) := by
    rewrite [value.right_eq]
    unfold positionDeterminant
    ring1
  have scaled : Plane.Sector.Contains target.corner.left target.corner.right (transform value.map.matrix vector) ↔
      Plane.Sector.Contains (transform value.map.matrix source.corner.left)
        (transform value.map.matrix source.corner.right) (transform value.map.matrix vector) := by
    unfold Plane.Sector.Contains
    rewrite [first, last]
    constructor
    · intro member
      exact ⟨(PositiveMul.nonnegative_mul_iff_of_positive _ _ value.left_positive).mp member.1,
        (PositiveMul.positive_mul_iff_of_positive _ _ value.right_positive).mp member.2⟩
    · intro member
      exact ⟨(PositiveMul.nonnegative_mul_iff_of_positive _ _ value.left_positive).mpr member.1,
        (PositiveMul.positive_mul_iff_of_positive _ _ value.right_positive).mpr member.2⟩
  exact scaled.trans (value.change.sectorContains_iff source.corner.left source.corner.right vector)

/-- Compose the same two retained sector correspondences through their actual common corner cache.

The product matrix, retained isometry factor and both ray-factor products
are constructed once. Their vector equations follow the same original
cached intermediate rays; no target angle comparison is taken as input.
-/
@[expose] def compose (first : Isometry source middle) (last : Isometry middle target) : Isometry source target :=
  let map := Matrix2.Invertible.mul last.map first.map
  let change := Gram.Isometry.compose first.change last.change map rfl
  ofRays map change (last.leftFactor * first.leftFactor) (last.rightFactor * first.rightFactor)
    (Arithmetic.mul_pos_direct last.left_positive first.left_positive)
    (Arithmetic.mul_pos_direct last.right_positive first.right_positive)
    (by
      rewrite [last.left_eq, first.left_eq]
      apply Point.ext <;> dsimp only [map, Matrix2.Invertible.mul, Matrix2.mul, transform] <;> ring1)
    (by
      rewrite [last.right_eq, first.right_eq]
      apply Point.ext <;> dsimp only [map, Matrix2.Invertible.mul, Matrix2.mul, transform] <;> ring1)

end Isometry

end Purelib.Geometry.Triangles.Metric.Sector

public section

namespace Purelib.Geometry.Triangles.Metric.Sector

open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Data.Rat.Fraction (Rational)

variable {form : Plane.Metric.Gram Rational}

/-- Read the finite projective coordinate in the same retained original sector's two cached bounding rays. -/
abbrev parameter (original : Sector form) (ray : Point Rational) : Rational :=
  Plane.Sector.parameter original.corner.left original.corner.right ray

/-- Read the actual projective denominator from the same two original cached bounding rays. -/
abbrev weight (original : Sector form) (ray : Point Rational) : Rational :=
  positionDeterminant ray original.corner.right + positionDeterminant original.corner.left ray

/-- The original saved sector's bounding rays retain their genuine positive determinant. -/
theorem orientation (original : Sector form) :
    0 < positionDeterminant original.corner.left original.corner.right := by
  have positive := original.corner.oriented
  rewrite [original.corner.turn_eq] at positive
  exact positive

/-- Construct an actual affine point from the same original indexed endpoint coordinates and supplied parameter. -/
def parameterPoint (original : Sector form) (time : Rational) : Point Rational :=
  Affine.affineCombination (1 - time) original.first time original.last

/-- The exact point factory retains the original indexed endpoints as its affine operands. -/
theorem parameterPoint_original (original : Sector form) (time : Rational) :
    original.parameterPoint time = Affine.affineCombination (1 - time) original.first time original.last := by rfl

/-- The constructed point's actual displacement is the same affine combination of the original cached rays. -/
theorem parameterPoint_ray (original : Sector form) (time : Rational) :
    Vector.displacement original.base (original.parameterPoint time) =
      Affine.affineCombination (1 - time) original.corner.left time original.corner.right := by
  rewrite [original.corner.left_eq, original.corner.right_eq]
  apply Point.ext <;> dsimp only [parameterPoint, Affine.affineCombination, Vector.displacement] <;> ring1

/-- The constructed point's displacement retains exactly the positive original basis determinant as its weight. -/
theorem parameterPoint_weight (original : Sector form) (time : Rational) :
    original.weight (Vector.displacement original.base (original.parameterPoint time)) =
      positionDeterminant original.corner.left original.corner.right :=
  (congrArg original.weight (original.parameterPoint_ray time)).trans
    (Plane.Sector.parameter_affine_denominator _ _ time)

/-- The actual displacement from the retained original base point has the exact supplied projective coordinate. -/
theorem parameterPoint_parameter (original : Sector form) (time : Rational) :
    original.parameter (Vector.displacement original.base (original.parameterPoint time)) = time :=
  (congrArg original.parameter (original.parameterPoint_ray time)).trans
    (Plane.Sector.parameter_affine _ _ time original.orientation.ne')

end Purelib.Geometry.Triangles.Metric.Sector

end

public section

namespace Purelib.Geometry.Triangles.Metric.Sector.Refinement

open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Integration
open Purelib.Integration.Partition

variable {form : Plane.Metric.Gram Rational}

/-- The retained leaf-ray intervals are exactly the adjacent intervals through the original saved cut rays.

The scalar endpoint reader may be arbitrary. Both endpoints and every
internal occurrence are read from the actual original corner caches;
the equality does not require an angular or coverage premise.
-/
theorem intervals_readback {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (reading : Point Rational → Rational) :
    leaves.map (fun leaf => (⟨reading leaf.corner.left, reading leaf.corner.right⟩ : Partition.Interval)) =
      Partition.Interval.intervalsBetween (reading original.corner.left) (reading original.corner.right)
        (tree.cuts.map reading) := by
  induction tree with
  | original sector =>
      rewrite [cuts_original]
      rfl
  | cut corner initial terminal before after beforeOriginal afterOriginal =>
      have first : initial.left = corner.left := initial.left_eq.trans corner.left_eq.symm
      have middle : initial.right = terminal.left := initial.right_eq.trans terminal.left_eq.symm
      have last : terminal.right = corner.right := terminal.right_eq.trans corner.right_eq.symm
      rewrite [cuts_cut, Map.map_append]
      change _ = Partition.Interval.intervalsBetween (reading corner.left) (reading corner.right)
        ((before.cuts ++ terminal.left :: after.cuts).map reading)
      rewrite [Map.map_append]
      change _ = Partition.Interval.intervalsBetween (reading corner.left) (reading corner.right)
        (before.cuts.map reading ++ reading terminal.left :: after.cuts.map reading)
      change _ = Partition.Interval.intervalsBetween (reading initial.left) (reading initial.right) _ at beforeOriginal
      change _ = Partition.Interval.intervalsBetween (reading terminal.left) (reading terminal.right) _ at afterOriginal
      rewrite [first, middle] at beforeOriginal
      rewrite [last] at afterOriginal
      exact (congrArg₂ List.append beforeOriginal afterOriginal).trans
        (Partition.Interval.intervalsBetween_split _ _ _ _ _).symm

/-- Each saved cut retains strict unit bounds in the same original root's projective coordinate. -/
theorem cut_parameter_bounds {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (ray : Point Rational) (member : ray ∈ tree.cuts) :
    0 < Plane.Sector.parameter original.corner.left original.corner.right ray ∧
      Plane.Sector.parameter original.corner.left original.corner.right ray < 1 := by
  have inside := tree.cuts_inside ray member
  have domain := Plane.Sector.parameter_denominator_pos _ _ _ ⟨inside.1.le, inside.2⟩
  have positive : 0 < Plane.Sector.parameter original.corner.left original.corner.right ray := by
    rewrite [Plane.Sector.parameter_original]
    exact Fraction.Order.Field.div_pos_direct inside.1 domain
  exact ⟨positive, (Plane.Sector.parameter_mem _ _ _ ⟨inside.1.le, inside.2⟩).2⟩

/-- The actual original internal-cut order gives strictly sorted projective cut coordinates. -/
theorem cut_parameters_sorted {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) :
    (tree.cuts.map (Plane.Sector.parameter original.corner.left original.corner.right)).Pairwise (· < ·) := by
  have basis := original.corner.oriented
  rewrite [original.corner.turn_eq] at basis
  change 0 < positionDeterminant original.corner.left original.corner.right at basis
  have inside := tree.cuts_inside
  have ordered := tree.cuts_ordered
  have mapped (rays : List (Point Rational))
      (inside : ∀ ray ∈ rays, 0 < positionDeterminant original.corner.left ray ∧
        0 < positionDeterminant ray original.corner.right)
      (ordered : rays.Pairwise (fun before after => 0 < positionDeterminant before after)) :
      (rays.map (Plane.Sector.parameter original.corner.left original.corner.right)).Pairwise (· < ·) := by
    induction rays with
    | nil => exact .nil
    | cons head tail retained =>
        cases ordered with
        | cons headRelated tailRelated =>
            apply List.Pairwise.cons
            · intro value member
              rcases Map.mem_map.mp member with ⟨ray, member, same⟩
              have before := inside head (List.Mem.head _)
              have after := inside ray (List.Mem.tail head member)
              have order := Plane.Sector.parameter_lt _ _ _ _ basis
                (Plane.Sector.parameter_denominator_pos _ _ _ ⟨before.1.le, before.2⟩)
                (Plane.Sector.parameter_denominator_pos _ _ _ ⟨after.1.le, after.2⟩) (headRelated ray member)
              exact same ▸ order
            · exact retained (fun ray member => inside ray (List.Mem.tail head member)) tailRelated
  exact mapped tree.cuts inside ordered

/-- Cache the finite unit partition derived from the same original sector's retained internal cut rays.

The original root and cut tree remain operands. Strict determinant order
proves that the request is already sorted and interior, so normalization
preserves every original cut occurrence and its order.
-/
def partition {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) : Unit.Normalized :=
  Unit.Normalized.ofRequest
    (tree.cuts.map (Plane.Sector.parameter original.corner.left original.corner.right))

/-- The complete partition factory uses exactly the displayed root and the same original saved cut-ray list. -/
theorem partition_original {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) : tree.partition = Unit.Normalized.ofRequest
      (tree.cuts.map (Plane.Sector.parameter original.corner.left original.corner.right)) := by rfl

/-- Normalization retains every actual original cut coordinate without deleting or reordering an occurrence. -/
theorem partition_cuts {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) : tree.partition.cuts =
      tree.cuts.map (Plane.Sector.parameter original.corner.left original.corner.right) := by
  have factory := congrArg Unit.Normalized.cuts tree.partition_original
  change tree.partition.cuts = Unit.Normalize.normalize _ at factory
  apply factory.trans
  apply Unit.Normalize.normalize_eq_of_sorted tree.cut_parameters_sorted
  intro value member
  rcases Map.mem_map.mp member with ⟨ray, member, same⟩
  exact same ▸ tree.cut_parameter_bounds ray member

/-- The new scalar interval cache reads the same original leaf corners in their exact retained order. -/
theorem partition_intervals {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) : tree.partition.intervals = leaves.map
      (fun leaf => (⟨Plane.Sector.parameter original.corner.left original.corner.right leaf.corner.left,
        Plane.Sector.parameter original.corner.left original.corner.right leaf.corner.right⟩ :
        Partition.Interval)) := by
  have intervals := tree.partition.intervals_eq
  rewrite [tree.partition_cuts] at intervals
  have basis := original.corner.oriented
  rewrite [original.corner.turn_eq] at basis
  change 0 < positionDeterminant original.corner.left original.corner.right at basis
  have leafReadback := tree.intervals_readback (Plane.Sector.parameter original.corner.left original.corner.right)
  rewrite [Plane.Sector.parameter_first, Plane.Sector.parameter_last _ _ basis.ne'] at leafReadback
  exact intervals.trans leafReadback.symm

/-- Both actual saved vectors of every original leaf retain positive projective denominators in the original root. -/
theorem ray_domains {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (leaf : Sector form) (member : leaf ∈ leaves) :
    0 < original.weight leaf.corner.left ∧ 0 < original.weight leaf.corner.right := by
  have first : original.weight original.corner.left =
      positionDeterminant original.corner.left original.corner.right := by
    dsimp only [weight, positionDeterminant]
    ring1
  have last : original.weight original.corner.right =
      positionDeterminant original.corner.left original.corner.right := by
    dsimp only [weight, positionDeterminant]
    ring1
  have firstPositive : 0 < original.weight original.corner.left := by
    rewrite [first]
    exact original.orientation
  have lastPositive : 0 < original.weight original.corner.right := by
    rewrite [last]
    exact original.orientation
  have inside : ∀ value ∈ tree.cuts.map original.weight, 0 < value := by
    intro value member
    rcases Map.mem_map.mp member with ⟨ray, member, same⟩
    have actual := tree.cuts_inside ray member
    exact same ▸ (Plane.Sector.parameter_denominator_pos _ _ _ ⟨actual.1.le, actual.2⟩)
  have endpoints := Partition.Interval.intervalsBetween_endpoints (fun value => 0 < value)
    (original.weight original.corner.right) (tree.cuts.map original.weight)
    (original.weight original.corner.left) firstPositive lastPositive inside
  have selected : (⟨original.weight leaf.corner.left, original.weight leaf.corner.right⟩ : Partition.Interval) ∈
      leaves.map (fun leaf => (⟨original.weight leaf.corner.left, original.weight leaf.corner.right⟩ :
        Partition.Interval)) := Map.mem_map_of_mem member
  have cache := tree.intervals_readback original.weight
  rewrite [cache] at selected
  exact endpoints _ selected

/-- An actual retained root coordinate inside an original leaf yields the true two positive cut orientations.

Both original leaf-ray domains and the actual base-point equality remain
explicit. The middle vector is the displacement to the root's original
endpoint-affine point; its positive denominator and exact projective
reading are derived before constructing either child corner.
-/
theorem split_geometry (basis original : Sector form) (baseOriginal : original.base = basis.base)
    (leftDomain : 0 < basis.weight original.corner.left)
    (rightDomain : 0 < basis.weight original.corner.right) (time : Rational)
    (inside : basis.parameter original.corner.left < time ∧ time < basis.parameter original.corner.right) :
    let ray := Point.Vector.displacement original.base (basis.parameterPoint time)
    0 < positionDeterminant original.corner.left ray ∧
      0 < positionDeterminant ray original.corner.right ∧ 0 < basis.weight ray ∧ basis.parameter ray = time := by
  let ray := Point.Vector.displacement original.base (basis.parameterPoint time)
  have baseRay : ray = Point.Vector.displacement basis.base (basis.parameterPoint time) :=
    congrArg (fun base => Point.Vector.displacement base (basis.parameterPoint time)) baseOriginal
  have weight : basis.weight ray = positionDeterminant basis.corner.left basis.corner.right :=
    (congrArg basis.weight baseRay).trans (basis.parameterPoint_weight time)
  have domain : 0 < basis.weight ray := by
    rewrite [weight]
    exact basis.orientation
  have parameter : basis.parameter ray = time :=
    (congrArg basis.parameter baseRay).trans (basis.parameterPoint_parameter time)
  have firstOrder : basis.parameter original.corner.left < basis.parameter ray := by
    rewrite [parameter]
    exact inside.1
  have lastOrder : basis.parameter ray < basis.parameter original.corner.right := by
    rewrite [parameter]
    exact inside.2
  exact ⟨(Plane.Sector.parameter_lt_iff _ _ _ _ basis.orientation leftDomain domain).mp firstOrder,
    (Plane.Sector.parameter_lt_iff _ _ _ _ basis.orientation domain rightDomain).mp lastOrder, domain, parameter⟩

/-- The same retained terminal child inherits both actual ray domains and every sorted remaining cut bound. -/
theorem split_tail (basis leaf : Sector form) (baseOriginal : leaf.base = basis.base)
    (leftDomain : 0 < basis.weight leaf.corner.left) (rightDomain : 0 < basis.weight leaf.corner.right)
    (time : Rational) (tail : List Rational) (sorted : (time :: tail).Pairwise (· < ·))
    (inside : ∀ value ∈ time :: tail,
      basis.parameter leaf.corner.left < value ∧ value < basis.parameter leaf.corner.right) :
    let point := basis.parameterPoint time
    let ray := Point.Vector.displacement leaf.base point
    let geometry := split_geometry basis leaf baseOriginal leftDomain rightDomain time (inside time (List.Mem.head _))
    let children := Corner.split (middle := point) leaf.corner ray rfl geometry.1 geometry.2.1
    0 < basis.weight children.2.left ∧ 0 < basis.weight children.2.right ∧
      ∀ next ∈ tail, basis.parameter children.2.left < next ∧ next < basis.parameter children.2.right := by
  let point := basis.parameterPoint time
  let ray := Point.Vector.displacement leaf.base point
  let geometry := split_geometry basis leaf baseOriginal leftDomain rightDomain time (inside time (List.Mem.head _))
  let children := Corner.split (middle := point) leaf.corner ray rfl geometry.1 geometry.2.1
  have fields := Corner.split_fields (middle := point) leaf.corner ray rfl geometry.1 geometry.2.1
  constructor
  · change 0 < basis.weight children.2.left
    rewrite [fields.2.2.1]
    exact geometry.2.2.1
  constructor
  · change 0 < basis.weight children.2.right
    rewrite [fields.2.2.2.1]
    exact rightDomain
  intro next member
  change basis.parameter children.2.left < next ∧ next < basis.parameter children.2.right
  constructor
  · rewrite [fields.2.2.1, geometry.2.2.2]
    exact (List.pairwise_cons.mp sorted).1 next member
  · rewrite [fields.2.2.2.1]
    exact (inside next (List.Mem.tail time member)).2

/-- Construct only the missing original-leaf cuts at their actual retained root coordinates.

An empty cut list returns the original sector and corner literally. Each
new point and middle vector is retained once; Corner.split adopts the
saved endpoint vectors and constructs only the two missing child turns.
The sorted tail is then cut through that same retained terminal child.
-/
def ofParameters (basis : Sector form) : (leaf : Sector form) →
    leaf.base = basis.base → 0 < basis.weight leaf.corner.left → 0 < basis.weight leaf.corner.right →
    (cuts : List Rational) → cuts.Pairwise (· < ·) →
    (∀ time ∈ cuts, basis.parameter leaf.corner.left < time ∧ time < basis.parameter leaf.corner.right) →
    (pieces : List (Sector form)) × Refinement leaf pieces
  | leaf, _, _, _, [], _, _ => ⟨[leaf], .original leaf⟩
  | leaf, baseOriginal, leftDomain, rightDomain, time :: tail, sorted, inside =>
    let point := basis.parameterPoint time
    let ray := Point.Vector.displacement leaf.base point
    let geometry := split_geometry basis leaf baseOriginal leftDomain rightDomain time
      (inside time (List.Mem.head _))
    let children := Corner.split (middle := point) leaf.corner ray rfl geometry.1 geometry.2.1
    let bounds := split_tail basis leaf baseOriginal leftDomain rightDomain time tail sorted inside
    let terminal := ofCorner children.2
    let remaining := ofParameters basis terminal baseOriginal bounds.1 bounds.2.1 tail
      (List.pairwise_cons.mp sorted).2 bounds.2.2
    ⟨ofCorner children.1 :: remaining.1,
      .cut leaf.corner children.1 children.2 (.original _) remaining.2⟩

/-- No new cut adopts the same complete original sector and corner value without a point/vector/turn factory. -/
theorem ofParameters_nil (basis original : Sector form) (baseOriginal : original.base = basis.base)
    (leftDomain : 0 < basis.weight original.corner.left) (rightDomain : 0 < basis.weight original.corner.right)
    (sorted : ([] : List Rational).Pairwise (· < ·))
    (inside : ∀ time ∈ ([] : List Rational),
      basis.parameter original.corner.left < time ∧ time < basis.parameter original.corner.right) :
    ofParameters basis original baseOriginal leftDomain rightDomain [] sorted inside =
      ⟨[original], .original original⟩ := by rfl

/-- The full factory keeps its one middle point/vector, shared child pair and original terminal recursion. -/
theorem ofParameters_cons (basis leaf : Sector form) (baseOriginal : leaf.base = basis.base)
    (leftDomain : 0 < basis.weight leaf.corner.left) (rightDomain : 0 < basis.weight leaf.corner.right)
    (time : Rational) (tail : List Rational) (sorted : (time :: tail).Pairwise (· < ·))
    (inside : ∀ value ∈ time :: tail,
      basis.parameter leaf.corner.left < value ∧ value < basis.parameter leaf.corner.right) :
    ofParameters basis leaf baseOriginal leftDomain rightDomain (time :: tail) sorted inside =
      let point := basis.parameterPoint time
      let ray := Point.Vector.displacement leaf.base point
      let geometry := split_geometry basis leaf baseOriginal leftDomain rightDomain time
        (inside time (List.Mem.head _))
      let children := Corner.split (middle := point) leaf.corner ray rfl geometry.1 geometry.2.1
      let bounds := split_tail basis leaf baseOriginal leftDomain rightDomain time tail sorted inside
      let terminal := ofCorner children.2
      let remaining := ofParameters basis terminal baseOriginal bounds.1 bounds.2.1 tail
        (List.pairwise_cons.mp sorted).2 bounds.2.2
      ⟨ofCorner children.1 :: remaining.1,
        .cut leaf.corner children.1 children.2 (.original _) remaining.2⟩ := by rfl

/-- The new leaf vectors read exactly the ordered interval chain through the actual supplied cut coordinates. -/
theorem ofParameters_intervals (basis leaf : Sector form) (baseOriginal : leaf.base = basis.base)
    (leftDomain : 0 < basis.weight leaf.corner.left) (rightDomain : 0 < basis.weight leaf.corner.right)
    (cuts : List Rational) (sorted : cuts.Pairwise (· < ·))
    (inside : ∀ time ∈ cuts,
      basis.parameter leaf.corner.left < time ∧ time < basis.parameter leaf.corner.right) :
    (ofParameters basis leaf baseOriginal leftDomain rightDomain cuts sorted inside).1.map
      (fun child => (⟨basis.parameter child.corner.left, basis.parameter child.corner.right⟩ : Partition.Interval)) =
      Partition.Interval.intervalsBetween (basis.parameter leaf.corner.left)
        (basis.parameter leaf.corner.right) cuts := by
  induction cuts generalizing leaf with
  | nil =>
      rewrite [ofParameters_nil]
      rfl
  | cons time tail retained =>
      let point := basis.parameterPoint time
      let ray := Point.Vector.displacement leaf.base point
      let geometry := split_geometry basis leaf baseOriginal leftDomain rightDomain time (inside time (List.Mem.head _))
      let children := Corner.split (middle := point) leaf.corner ray rfl geometry.1 geometry.2.1
      let bounds := split_tail basis leaf baseOriginal leftDomain rightDomain time tail sorted inside
      let terminal := ofCorner children.2
      let remaining := ofParameters basis terminal baseOriginal bounds.1 bounds.2.1 tail
        (List.pairwise_cons.mp sorted).2 bounds.2.2
      have cache : (ofParameters basis leaf baseOriginal leftDomain rightDomain (time :: tail) sorted inside).1 =
          ofCorner children.1 :: remaining.1 :=
        congrArg (fun stored : (pieces : List (Sector form)) × Refinement leaf pieces => stored.1)
          (ofParameters_cons basis leaf baseOriginal leftDomain rightDomain time tail sorted inside)
      have fields := Corner.split_fields (middle := point) leaf.corner ray rfl geometry.1 geometry.2.1
      have rest := retained terminal baseOriginal bounds.1 bounds.2.1
        (List.pairwise_cons.mp sorted).2 bounds.2.2
      change remaining.1.map _ = Partition.Interval.intervalsBetween (basis.parameter children.2.left)
        (basis.parameter children.2.right) tail at rest
      rewrite [fields.2.2.1, geometry.2.2.2, fields.2.2.2.1] at rest
      rewrite [cache]
      change (⟨basis.parameter children.1.left, basis.parameter children.1.right⟩ : Partition.Interval) ::
        remaining.1.map _ = ⟨basis.parameter leaf.corner.left, time⟩ ::
          Partition.Interval.intervalsBetween time (basis.parameter leaf.corner.right) tail
      rewrite [fields.1, fields.2.1, geometry.2.2.2]
      exact congrArg (List.cons (⟨basis.parameter leaf.corner.left, time⟩ : Partition.Interval)) rest

open Purelib.Data.Vector (DependentVector)

/-- The retained scalar partition cache has exactly the same original leaf occurrence count. -/
theorem interval_length {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (coarse : Unit.Normalized)
    (coarseOriginal : coarse = tree.partition) : coarse.intervals.length = leaves.length :=
  (congrArg (fun partition : Unit.Normalized => partition.intervals.length) coarseOriginal).trans
    ((congrArg List.length tree.partition_intervals).trans (Map.length_map _ leaves))

/-- The same bounded cached interval reads the actual two saved vectors of its original leaf occurrence. -/
theorem interval_original {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (coarse : Unit.Normalized)
    (coarseOriginal : coarse = tree.partition) (index : Fin leaves.length)
    (bound : index.val < coarse.intervals.length) : coarse.intervals[index.val]'bound =
      (⟨original.parameter (leaves[index.val]'index.isLt).corner.left,
        original.parameter (leaves[index.val]'index.isLt).corner.right⟩ : Partition.Interval) := by
  have cache := (congrArg Unit.Normalized.intervals coarseOriginal).trans tree.partition_intervals
  have values := congrArg (fun intervals => getElem? intervals index.val) cache
  rewrite [getElem?_eq_getElem _ _ bound, getElem?_map, getElem?_eq_getElem leaves index.val index.isLt] at values
  exact Option.some.inj values

namespace Subdivisions

/-- Original bounded parent coordinates derive every sorted local cut and its actual original-leaf endpoint bounds. -/
theorem ofPartition_bounds {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (coarse : Unit.Normalized)
    (coarseOriginal : coarse = tree.partition) (fine : Unit.Normalized)
    (index : Fin leaves.length) (bound : index.val < coarse.intervals.length) :
    let parent := coarse.intervals[index.val]'bound
    let cuts := fine.cuts.filter (fun value => decide (parent.start < value ∧ value < parent.finish))
    cuts.Pairwise (· < ·) ∧ ∀ value ∈ cuts,
      original.parameter (leaves[index.val]'index.isLt).corner.left < value ∧
        value < original.parameter (leaves[index.val]'index.isLt).corner.right := by
  let parent := coarse.intervals[index.val]'bound
  constructor
  · exact Filter.pairwise_filter _ fine.sorted
  intro value member
  have inside := of_decide_eq_true (Filter.mem_filter.mp member).2
  have parentOriginal := tree.interval_original coarse coarseOriginal index bound
  change parent = _ at parentOriginal
  change parent.start < value ∧ value < parent.finish at inside
  rewrite [parentOriginal] at inside
  exact inside

/-- Cache the missing cuts of every original leaf from the same retained fine partition.

Each parent and its endpoints are read from the supplied original coarse
interval cache. Every resulting tree adopts its old corner when there is
no internal fine cut. The dependent vector materializes these actual
subdivision values once; later lookup does not execute their factories.
-/
def ofPartition {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (coarse : Unit.Normalized)
    (coarseOriginal : coarse = tree.partition) (fine : Unit.Normalized) : Cached leaves :=
  DependentVector.ofFn fun index =>
    let leaf := leaves[index.val]'index.isLt
    let member := mem_of_getElem? leaves index.val leaf (getElem?_eq_getElem leaves index.val index.isLt)
    let bound : index.val < coarse.intervals.length :=
      (tree.interval_length coarse coarseOriginal).symm ▸ index.isLt
    let parent := coarse.intervals[index.val]'bound
    let cuts := fine.cuts.filter (fun value => decide (parent.start < value ∧ value < parent.finish))
    let domains := tree.ray_domains leaf member
    let bounds := ofPartition_bounds tree coarse coarseOriginal fine index bound
    ofParameters original leaf (tree.leaf_base leaf member) domains.1 domains.2 cuts bounds.1 bounds.2

/-- Materialize one subdivision per original bounded leaf from the retained interval cache. -/
theorem ofPartition_original {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (coarse : Unit.Normalized)
    (coarseOriginal : coarse = tree.partition) (fine : Unit.Normalized) :
    ofPartition tree coarse coarseOriginal fine = DependentVector.ofFn
      (fun index =>
        let leaf := leaves[index.val]'index.isLt
        let member := mem_of_getElem? leaves index.val leaf (getElem?_eq_getElem leaves index.val index.isLt)
        let bound : index.val < coarse.intervals.length :=
      (tree.interval_length coarse coarseOriginal).symm ▸ index.isLt
        let parent := coarse.intervals[index.val]'bound
        let cuts := fine.cuts.filter (fun value => decide (parent.start < value ∧ value < parent.finish))
        let domains := tree.ray_domains leaf member
        let bounds := ofPartition_bounds tree coarse coarseOriginal fine index bound
        ofParameters original leaf (tree.leaf_base leaf member) domains.1 domains.2 cuts bounds.1 bounds.2) := by rfl

end Subdivisions

namespace Subdivisions

/-- Lookup returns the same complete subdivision stored at its original bounded leaf occurrence. -/
theorem ofPartition_get {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (coarse : Unit.Normalized)
    (coarseOriginal : coarse = tree.partition) (fine : Unit.Normalized) (index : Fin leaves.length) :
    (ofPartition tree coarse coarseOriginal fine).get index =
      let leaf := leaves[index.val]'index.isLt
      let member := mem_of_getElem? leaves index.val leaf (getElem?_eq_getElem leaves index.val index.isLt)
      let bound : index.val < coarse.intervals.length :=
      (tree.interval_length coarse coarseOriginal).symm ▸ index.isLt
      let parent := coarse.intervals[index.val]'bound
      let cuts := fine.cuts.filter (fun value => decide (parent.start < value ∧ value < parent.finish))
      let domains := tree.ray_domains leaf member
      let bounds := ofPartition_bounds tree coarse coarseOriginal fine index bound
      ofParameters original leaf (tree.leaf_base leaf member) domains.1 domains.2 cuts bounds.1 bounds.2 := by
  rewrite [ofPartition_original]
  exact DependentVector.ofFn_get _ index

/-- Each stored original-leaf subdivision has exactly its retained parent block of the fine cut list. -/
theorem ofPartition_intervals {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (coarse : Unit.Normalized)
    (coarseOriginal : coarse = tree.partition) (fine : Unit.Normalized) (index : Fin leaves.length) :
    let bound : index.val < coarse.intervals.length :=
      (tree.interval_length coarse coarseOriginal).symm ▸ index.isLt
    let parent := coarse.intervals[index.val]'bound
    ((ofPartition tree coarse coarseOriginal fine).get index).1.map
      (fun child => (⟨original.parameter child.corner.left,
        original.parameter child.corner.right⟩ : Partition.Interval)) =
      Partition.Interval.intervalsBetween parent.start parent.finish
        (fine.cuts.filter (fun value => decide (parent.start < value ∧ value < parent.finish))) := by
  let leaf := leaves[index.val]'index.isLt
  let member := mem_of_getElem? leaves index.val leaf (getElem?_eq_getElem leaves index.val index.isLt)
  let bound : index.val < coarse.intervals.length :=
      (tree.interval_length coarse coarseOriginal).symm ▸ index.isLt
  let parent := coarse.intervals[index.val]'bound
  let cuts := fine.cuts.filter (fun value => decide (parent.start < value ∧ value < parent.finish))
  let domains := tree.ray_domains leaf member
  let bounds := ofPartition_bounds tree coarse coarseOriginal fine index bound
  have stored := ofPartition_get tree coarse coarseOriginal fine index
  have reading := ofParameters_intervals original leaf (tree.leaf_base leaf member)
    domains.1 domains.2 cuts bounds.1 bounds.2
  change ((ofPartition tree coarse coarseOriginal fine).get index).1.map _ =
    Partition.Interval.intervalsBetween parent.start parent.finish cuts
  rewrite [stored]
  change (ofParameters original leaf (tree.leaf_base leaf member)
    domains.1 domains.2 cuts bounds.1 bounds.2).1.map _ = _
  have endpoints := tree.interval_original coarse coarseOriginal index bound
  change parent = _ at endpoints
  rewrite [endpoints]
  exact reading

end Subdivisions

/-- Grafting the stored fine subdivisions reads the same exact ordered fine interval cache.

Both original coarse intervals and their leaf indices remain retained.
The cut inclusion is the actual local refinement condition; sorted finite
interval blocks derive the complete word rather than assuming it.
-/
theorem graft_partition_intervals {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (coarse : Unit.Normalized)
    (coarseOriginal : coarse = tree.partition) (fine : Unit.Normalized)
    (included : ∀ value ∈ coarse.cuts, value ∈ fine.cuts)
    (cached : Subdivisions.Cached leaves)
    (cachedOriginal : cached = Subdivisions.ofPartition tree coarse coarseOriginal fine) :
    (graft tree cached.get).1.map (fun child => (⟨original.parameter child.corner.left,
      original.parameter child.corner.right⟩ : Partition.Interval)) = fine.intervals := by
  cases cachedOriginal
  let stored := Subdivisions.ofPartition tree coarse coarseOriginal fine
  let reading := fun child : Sector form =>
    (⟨original.parameter child.corner.left, original.parameter child.corner.right⟩ : Partition.Interval)
  let block := fun parent : Partition.Interval => Partition.Interval.intervalsBetween parent.start parent.finish
    (fine.cuts.filter (fun value => decide (parent.start < value ∧ value < parent.finish)))
  let bound := tree.interval_length coarse coarseOriginal
  calc
    (graft tree stored.get).1.map reading =
        (List.ofFn (fun index => (stored.get index).1)).flatten.map reading :=
      congrArg (List.map reading) (graft_pieces tree stored.get)
    _ = ((List.ofFn (fun index => (stored.get index).1)).map (List.map reading)).flatten :=
      Flatten.map_flatten reading _
    _ = (List.ofFn (fun index => (stored.get index).1.map reading)).flatten :=
      congrArg List.flatten OfFn.Basic.map_ofFn
    _ = (List.ofFn (fun index : Fin leaves.length =>
        block (coarse.intervals[(Fin.cast bound.symm index).val]'(Fin.cast bound.symm index).isLt))).flatten := by
      apply congrArg List.flatten
      apply OfFn.Basic.ofFn_congr
      intro index
      exact Subdivisions.ofPartition_intervals tree coarse coarseOriginal fine index
    _ = (coarse.intervals.map block).flatten :=
      congrArg List.flatten (OfFn.Basic.ofFn_map_cast coarse.intervals bound.symm block)
    _ = coarse.intervals.flatMap block := (Flatten.flatMap_eq coarse.intervals block).symm
    _ = fine.intervals := (Unit.Normalized.refinement_blocks coarse fine included).symm

/-- Equal actual interval words retain the same bounded occurrence count of the two original leaf lists. -/
theorem interval_lengths {original : Sector form} {first last : List (Sector form)}
    (same : first.map (fun child => (⟨original.parameter child.corner.left,
      original.parameter child.corner.right⟩ : Partition.Interval)) =
      last.map (fun child => (⟨original.parameter child.corner.left,
        original.parameter child.corner.right⟩ : Partition.Interval))) : first.length = last.length :=
  (Map.length_map _ first).symm.trans ((congrArg List.length same).trans (Map.length_map _ last))

/-- The same interval occurrence gives both original saved endpoint-ray coordinates, without equating the sectors. -/
theorem interval_coordinates {original : Sector form} {first last : List (Sector form)}
    (same : first.map (fun child => (⟨original.parameter child.corner.left,
      original.parameter child.corner.right⟩ : Partition.Interval)) =
      last.map (fun child => (⟨original.parameter child.corner.left,
        original.parameter child.corner.right⟩ : Partition.Interval)))
    (size : first.length = last.length) (index : Fin first.length) :
    original.parameter (first[index.val]'index.isLt).corner.left =
      original.parameter (last[(Fin.cast size index).val]'(Fin.cast size index).isLt).corner.left ∧
    original.parameter (first[index.val]'index.isLt).corner.right =
      original.parameter (last[(Fin.cast size index).val]'(Fin.cast size index).isLt).corner.right := by
  have values := congrArg (fun word => getElem? word index.val) same
  rewrite [getElem?_map, getElem?_map, getElem?_eq_getElem first index.val index.isLt,
    getElem?_eq_getElem last index.val (Fin.cast size index).isLt] at values
  have intervals := Option.some.inj values
  exact ⟨congrArg Partition.Interval.start intervals, congrArg Partition.Interval.finish intervals⟩

/-- Matching original interval occurrences derive their true positive endpoint-ray scale equations. -/
theorem aligned_rays {original : Sector form} {first last : List (Sector form)}
    (before : Refinement original first) (after : Refinement original last)
    (same : first.map (fun child => (⟨original.parameter child.corner.left,
      original.parameter child.corner.right⟩ : Partition.Interval)) =
      last.map (fun child => (⟨original.parameter child.corner.left,
        original.parameter child.corner.right⟩ : Partition.Interval)))
    (size : first.length = last.length) (index : Fin first.length) :
    let source := first[index.val]'index.isLt
    let target := last[(Fin.cast size index).val]'(Fin.cast size index).isLt
    0 < original.weight target.corner.left / original.weight source.corner.left ∧
    0 < original.weight target.corner.right / original.weight source.corner.right ∧
    Point.Vector.scale (original.weight target.corner.left / original.weight source.corner.left)
      source.corner.left = target.corner.left ∧
    Point.Vector.scale (original.weight target.corner.right / original.weight source.corner.right)
      source.corner.right = target.corner.right := by
  let source := first[index.val]'index.isLt
  let target := last[(Fin.cast size index).val]'(Fin.cast size index).isLt
  have sourceMember := mem_of_getElem? first index.val source (getElem?_eq_getElem first index.val index.isLt)
  have targetMember := mem_of_getElem? last index.val target
    (getElem?_eq_getElem last index.val (Fin.cast size index).isLt)
  have sourceDomains := before.ray_domains source sourceMember
  have targetDomains := after.ray_domains target targetMember
  have parameters := interval_coordinates same size index
  exact ⟨Field.div_pos_direct targetDomains.1 sourceDomains.1,
    Field.div_pos_direct targetDomains.2 sourceDomains.2,
    Plane.Sector.parameter_ray_eq _ _ _ _ original.orientation.ne' sourceDomains.1 targetDomains.1 parameters.1,
    Plane.Sector.parameter_ray_eq _ _ _ _ original.orientation.ne' sourceDomains.2 targetDomains.2 parameters.2⟩

open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform transform_identity)

/-- A retained identity coordinate map carries the two aligned original rays with their derived positive factors. -/
theorem aligned_map_rays {original : Sector form} {first last : List (Sector form)}
    (before : Refinement original first) (after : Refinement original last)
    (same : first.map (fun child => (⟨original.parameter child.corner.left,
      original.parameter child.corner.right⟩ : Partition.Interval)) =
      last.map (fun child => (⟨original.parameter child.corner.left,
        original.parameter child.corner.right⟩ : Partition.Interval)))
    (size : first.length = last.length) (map : Matrix2.Invertible Rational)
    (matrixOriginal : map.matrix = Matrix2.identity) (index : Fin first.length) :
    let source := first[index.val]'index.isLt
    let target := last[(Fin.cast size index).val]'(Fin.cast size index).isLt
    0 < original.weight target.corner.left / original.weight source.corner.left ∧
    0 < original.weight target.corner.right / original.weight source.corner.right ∧
    target.corner.left =
      ⟨(original.weight target.corner.left / original.weight source.corner.left) *
          (transform map.matrix source.corner.left).x,
        (original.weight target.corner.left / original.weight source.corner.left) *
          (transform map.matrix source.corner.left).y⟩ ∧
    target.corner.right =
      ⟨(original.weight target.corner.right / original.weight source.corner.right) *
          (transform map.matrix source.corner.right).x,
        (original.weight target.corner.right / original.weight source.corner.right) *
          (transform map.matrix source.corner.right).y⟩ := by
  have actual := aligned_rays before after same size index
  refine ⟨actual.1, actual.2.1, ?_, ?_⟩
  · rewrite [matrixOriginal, transform_identity]
    exact actual.2.2.1.symm
  · rewrite [matrixOriginal, transform_identity]
    exact actual.2.2.2.symm

/-- Store the positive-ray isometry of every aligned pair of actual original leaf occurrences.

The supplied coordinate map and its Gram isometry are retained by every
entry. Bounds and endpoint factors follow the two original cut trees and
their actual interval word; no corner, turn, cut or coordinate-map factory
is executed by an entry reader.
-/
def isometries {original : Sector form} {first last : List (Sector form)}
    (before : Refinement original first) (after : Refinement original last)
    (same : first.map (fun child => (⟨original.parameter child.corner.left,
      original.parameter child.corner.right⟩ : Partition.Interval)) =
      last.map (fun child => (⟨original.parameter child.corner.left,
        original.parameter child.corner.right⟩ : Partition.Interval)))
    (size : first.length = last.length) (map : Matrix2.Invertible Rational)
    (change : Gram.Isometry form form map) (matrixOriginal : map.matrix = Matrix2.identity) :
    DependentVector fun index : Fin first.length => Isometry (first[index.val]'index.isLt)
      (last[(Fin.cast size index).val]'(Fin.cast size index).isLt) :=
  DependentVector.ofFn fun index =>
    let source := first[index.val]'index.isLt
    let target := last[(Fin.cast size index).val]'(Fin.cast size index).isLt
    let geometry := aligned_map_rays before after same size map matrixOriginal index
    Isometry.ofRays map change
      (original.weight target.corner.left / original.weight source.corner.left)
      (original.weight target.corner.right / original.weight source.corner.right)
      geometry.1 geometry.2.1 geometry.2.2.1 geometry.2.2.2

/-- The complete isometry factory keeps both original leaf indices and the same supplied coordinate caches. -/
theorem isometries_original {original : Sector form} {first last : List (Sector form)}
    (before : Refinement original first) (after : Refinement original last)
    (same : first.map (fun child => (⟨original.parameter child.corner.left,
      original.parameter child.corner.right⟩ : Partition.Interval)) =
      last.map (fun child => (⟨original.parameter child.corner.left,
        original.parameter child.corner.right⟩ : Partition.Interval)))
    (size : first.length = last.length) (map : Matrix2.Invertible Rational)
    (change : Gram.Isometry form form map) (matrixOriginal : map.matrix = Matrix2.identity) :
    isometries before after same size map change matrixOriginal = DependentVector.ofFn
      (fun index =>
        let source := first[index.val]'index.isLt
        let target := last[(Fin.cast size index).val]'(Fin.cast size index).isLt
        let geometry := aligned_map_rays before after same size map matrixOriginal index
        Isometry.ofRays map change
          (original.weight target.corner.left / original.weight source.corner.left)
          (original.weight target.corner.right / original.weight source.corner.right)
          geometry.1 geometry.2.1 geometry.2.2.1 geometry.2.2.2) := by rfl

set_option genInjectivity false in
/-- The two original cut families, both stored subdivisions, both actual grafts and their aligned sector maps.

This nominal container retains the existing partition, refinement and dependent
vector owners. The original point-indexed leaf lists remain distinct; the final
vector relates their actual rays at the same retained position.
-/
structure Common (original : Sector form) (first last : List (Sector form)) where
  /-- The retained partition of the original source leaf family. -/
  sourcePartition : Unit.Normalized
  /-- The retained partition of the original target leaf family. -/
  targetPartition : Unit.Normalized
  /-- The ordered common children and both original indexed parent certificates. -/
  partition : Unit.Common.CommonRefinement sourcePartition targetPartition
  /-- The stored subdivisions of the original source leaves without rebuilding any cut. -/
  sourceCuts : Subdivisions.Cached first
  /-- The stored subdivisions of the original target leaves without rebuilding any cut. -/
  targetCuts : Subdivisions.Cached last
  /-- The actual source graft with its distinct point-indexed leaves. -/
  source : (pieces : List (Sector form)) × Refinement original pieces
  /-- The actual target graft with its original corner and cut provenance. -/
  target : (pieces : List (Sector form)) × Refinement original pieces
  /-- The derived equality of the two actual graft occurrence counts. -/
  lengths : source.1.length = target.1.length
  /-- The stored leafwise ray isometries at their same original paired indices. -/
  maps : DependentVector fun index : Fin source.1.length =>
    Isometry (source.1[index.val]'index.isLt)
      (target.1[(Fin.cast lengths index).val]'(Fin.cast lengths index).isLt)

/-- The actual common partition retains every cut of both supplied original partitions. -/
theorem common_inclusions (left right : Unit.Normalized)
    (cuts : Unit.Common.CommonRefinement left right)
    (cutsOriginal : cuts = Unit.Common.commonRefinement left right) :
    (∀ value ∈ left.cuts, value ∈ cuts.partition.cuts) ∧
      ∀ value ∈ right.cuts, value ∈ cuts.partition.cuts := by
  cases cutsOriginal
  exact ⟨fun _ member => Unit.Normalized.mem_common_left left right member,
    fun _ member => Unit.Normalized.mem_common_right left right member⟩

/-- The two stored grafts read the same common interval word through their own original ray caches. -/
theorem common_intervals {original : Sector form} {first last : List (Sector form)}
    (before : Refinement original first) (after : Refinement original last)
    (left right : Unit.Normalized) (leftOriginal : left = before.partition)
    (rightOriginal : right = after.partition)
    (cuts : Unit.Common.CommonRefinement left right)
    (cutsOriginal : cuts = Unit.Common.commonRefinement left right)
    (firstCuts : Subdivisions.Cached first) (lastCuts : Subdivisions.Cached last)
    (firstOriginal : firstCuts = Subdivisions.ofPartition before left leftOriginal cuts.partition)
    (lastOriginal : lastCuts = Subdivisions.ofPartition after right rightOriginal cuts.partition) :
    (graft before firstCuts.get).1.map (fun child => (⟨original.parameter child.corner.left,
      original.parameter child.corner.right⟩ : Partition.Interval)) =
    (graft after lastCuts.get).1.map (fun child => (⟨original.parameter child.corner.left,
      original.parameter child.corner.right⟩ : Partition.Interval)) :=
  let included := common_inclusions left right cuts cutsOriginal
  (graft_partition_intervals before left leftOriginal cuts.partition included.1 firstCuts firstOriginal).trans
    (graft_partition_intervals after right rightOriginal cuts.partition included.2 lastCuts lastOriginal).symm

/-- Merge two actual cut trees of the same proper sector while retaining both original leaf and cache owners.

The common scalar partition is constructed once from the two actual cut
lists. Each original leaf stores its missing cuts once, and grafting retains
every old corner and cut. One identity coordinate isometry is shared by
the materialized leaf correspondences, whose positive factors follow the
actual endpoint-ray coordinates. No global coverage or charge is presumed.
-/
def common {original : Sector form} {first last : List (Sector form)}
    (before : Refinement original first) (after : Refinement original last) : Common original first last :=
  let left := before.partition
  let right := after.partition
  let cuts := Unit.Common.commonRefinement left right
  let firstCuts := Subdivisions.ofPartition before left rfl cuts.partition
  let lastCuts := Subdivisions.ofPartition after right rfl cuts.partition
  let source := graft before firstCuts.get
  let target := graft after lastCuts.get
  let same := common_intervals before after left right rfl rfl cuts rfl firstCuts lastCuts rfl rfl
  let size := interval_lengths same
  let map := Matrix2.Invertible.identity (by decide : (1 : Rational) ≠ 0)
  let change := Gram.Isometry.identity form map rfl
  ⟨left, right, cuts, firstCuts, lastCuts, source, target, size,
    isometries source.2 target.2 same size map change rfl⟩

/-- The complete common-refinement factory retains every original partition, subdivision, graft and coordinate cache. -/
theorem common_original {original : Sector form} {first last : List (Sector form)}
    (before : Refinement original first) (after : Refinement original last) :
    common before after =
      let left := before.partition
      let right := after.partition
      let cuts := Unit.Common.commonRefinement left right
      let firstCuts := Subdivisions.ofPartition before left rfl cuts.partition
      let lastCuts := Subdivisions.ofPartition after right rfl cuts.partition
      let source := graft before firstCuts.get
      let target := graft after lastCuts.get
      let same := common_intervals before after left right rfl rfl cuts rfl firstCuts lastCuts rfl rfl
      let size := interval_lengths same
      let map := Matrix2.Invertible.identity (by decide : (1 : Rational) ≠ 0)
      let change := Gram.Isometry.identity form map rfl
      ⟨left, right, cuts, firstCuts, lastCuts, source, target, size,
        isometries source.2 target.2 same size map change rfl⟩ := by rfl

/-- Both common outputs are the exact grafts through their retained original leaf subdivisions. -/
theorem common_grafts {original : Sector form} {first last : List (Sector form)}
    (before : Refinement original first) (after : Refinement original last)
    (cached : Common original first last) (cachedOriginal : cached = common before after) :
    cached.source = graft before cached.sourceCuts.get ∧ cached.target = graft after cached.targetCuts.get := by
  cases cachedOriginal
  rewrite [common_original]
  exact ⟨rfl, rfl⟩

/-- Both original point-indexed common leaf lists read the same actual ordered scalar children. -/
theorem common_children {original : Sector form} {first last : List (Sector form)}
    (before : Refinement original first) (after : Refinement original last)
    (cached : Common original first last) (cachedOriginal : cached = common before after) :
    cached.source.1.map (fun child => (⟨original.parameter child.corner.left,
      original.parameter child.corner.right⟩ : Partition.Interval)) = cached.partition.entries.map
        Unit.Common.CommonEntry.child ∧
    cached.target.1.map (fun child => (⟨original.parameter child.corner.left,
      original.parameter child.corner.right⟩ : Partition.Interval)) = cached.partition.entries.map
        Unit.Common.CommonEntry.child := by
  cases cachedOriginal
  rewrite [common_original]
  let left := before.partition
  let right := after.partition
  let cuts := Unit.Common.commonRefinement left right
  let included := common_inclusions left right cuts rfl
  constructor
  · exact (graft_partition_intervals before left rfl cuts.partition included.1
      (Subdivisions.ofPartition before left rfl cuts.partition) rfl).trans cuts.children_eq.symm
  · exact (graft_partition_intervals after right rfl cuts.partition included.2
      (Subdivisions.ofPartition after right rfl cuts.partition) rfl).trans cuts.children_eq.symm

/-- The same common child retains both original parent certificates and its true ray interval. -/
theorem common_child {original : Sector form} {first last : List (Sector form)}
    (before : Refinement original first) (after : Refinement original last)
    (cached : Common original first last) (cachedOriginal : cached = common before after)
    (index : Fin cached.partition.entries.length)
    (sourceBound : index.val < cached.source.1.length) (targetBound : index.val < cached.target.1.length) :
    let entry := cached.partition.entries[index.val]'index.isLt
    (⟨original.parameter (cached.source.1[index.val]'sourceBound).corner.left,
      original.parameter (cached.source.1[index.val]'sourceBound).corner.right⟩ : Partition.Interval) = entry.child ∧
    (⟨original.parameter (cached.target.1[index.val]'targetBound).corner.left,
      original.parameter (cached.target.1[index.val]'targetBound).corner.right⟩ : Partition.Interval) =
        entry.child := by
  have readings := common_children before after cached cachedOriginal
  have source := congrArg (fun word => getElem? word index.val) readings.1
  have target := congrArg (fun word => getElem? word index.val) readings.2
  rewrite [getElem?_map, getElem?_map, getElem?_eq_getElem _ _ sourceBound,
    getElem?_eq_getElem _ _ index.isLt] at source
  rewrite [getElem?_map, getElem?_map, getElem?_eq_getElem _ _ targetBound,
    getElem?_eq_getElem _ _ index.isLt] at target
  exact ⟨Option.some.inj source, Option.some.inj target⟩

/-- Both refined leaf lists have exactly the retained common child count. -/
theorem common_counts {original : Sector form} {first last : List (Sector form)}
    (before : Refinement original first) (after : Refinement original last)
    (cached : Common original first last) (cachedOriginal : cached = common before after) :
    cached.source.1.length = cached.partition.entries.length ∧
      cached.target.1.length = cached.partition.entries.length := by
  have readings := common_children before after cached cachedOriginal
  exact ⟨(Map.length_map _ cached.source.1).symm.trans
      ((congrArg List.length readings.1).trans (Map.length_map _ cached.partition.entries)),
    (Map.length_map _ cached.target.1).symm.trans
      ((congrArg List.length readings.2).trans (Map.length_map _ cached.partition.entries))⟩

/-- The cached common parents are the exact scalar partitions of both original cut trees. -/
theorem common_partitions {original : Sector form} {first last : List (Sector form)}
    (before : Refinement original first) (after : Refinement original last)
    (cached : Common original first last) (cachedOriginal : cached = common before after) :
    cached.sourcePartition = before.partition ∧ cached.targetPartition = after.partition := by
  cases cachedOriginal
  rewrite [common_original]
  exact ⟨rfl, rfl⟩

/-- Lookup returns the complete stored isometry with the same original coordinate caches and endpoint factors. -/
theorem isometries_get {original : Sector form} {first last : List (Sector form)}
    (before : Refinement original first) (after : Refinement original last)
    (same : first.map (fun child => (⟨original.parameter child.corner.left,
      original.parameter child.corner.right⟩ : Partition.Interval)) =
      last.map (fun child => (⟨original.parameter child.corner.left,
        original.parameter child.corner.right⟩ : Partition.Interval)))
    (size : first.length = last.length) (map : Matrix2.Invertible Rational)
    (change : Gram.Isometry form form map) (matrixOriginal : map.matrix = Matrix2.identity) (index : Fin first.length) :
    (isometries before after same size map change matrixOriginal).get index =
      let source := first[index.val]'index.isLt
      let target := last[(Fin.cast size index).val]'(Fin.cast size index).isLt
      let geometry := aligned_map_rays before after same size map matrixOriginal index
      Isometry.ofRays map change
        (original.weight target.corner.left / original.weight source.corner.left)
        (original.weight target.corner.right / original.weight source.corner.right)
        geometry.1 geometry.2.1 geometry.2.2.1 geometry.2.2.2 := by
  rewrite [isometries_original]
  exact DependentVector.ofFn_get _ index

end Purelib.Geometry.Triangles.Metric.Sector.Refinement

end

public section

namespace Purelib.Geometry.Triangles.Metric.Sector

open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- Actual cached metric sectors with cyclic positive ray incidence and unique cut coverage have one complete turn.

The original occurrence word, no-duplicate certificate and successor
permutation remain operands. Actual positive terminal-to-initial ray factors
derive the normalized phase joins in the same original Gram parameter.
Coverage and uniqueness concern the original half-open cached rays at the
supplied nonzero cut vector. No desired turn or count, flat-face angle sum,
path winding, source period or Euler equality is an input. A common-chart
metric family must retain its original chart isometries separately.
-/
theorem lifted_sum_of_cover {form : Gram Rational} {Item : Type*} (positive : form.Positive)
    (sectors : Item → Sector form) (next : Item → Item) (factors : Item → Rational) (items : List Item)
    (ordering : List.Perm (items.map next) items)
    (factorPositive : ∀ item ∈ items, 0 < factors item)
    (joined : ∀ item ∈ items, (sectors (next item)).corner.left =
      Vector.scale (factors item) (sectors item).corner.right)
    (distinct : items.Nodup) (cut : Point Rational) (cutNonzero : cut ≠ ⟨0, 0⟩)
    (selected : Item) (selectedMember : selected ∈ items) (selectedInside : (sectors selected).Contains cut)
    (unique : ∀ item ∈ items, (sectors item).Contains cut → item = selected) :
    Lifted.sum positive.2 (fun item => (sectors item).lifted positive) items = Lifted.fullTurn positive.2 := by
  let initial := fun item => form.direction positive cut (sectors item).corner.left
    cutNonzero (sectors item).corner.vectors_nonzero.1
  let terminal := fun item => form.direction positive cut (sectors item).corner.right
    cutNonzero (sectors item).corner.vectors_nonzero.2
  let directions := fun item => (sectors item).corner.direction
  have incidence (item : Item) (inside : item ∈ items) : terminal item = initial (next item) := by
    have pair : form.turn cut (sectors (next item)).corner.left =
        Pair.scale (factors item) (form.turn cut (sectors item).corner.right) := by
      rewrite [joined item inside]
      apply Pair.ext <;>
        dsimp only [Gram.turn, Gram.pairing, Vector.scale, Pair.scale,
          positionDeterminant] <;> ring1
    have same : initial (next item) = terminal item := by
      apply Direction.ext
      change Direction.normalizedPair (form.turn cut (sectors (next item)).corner.left) =
        Direction.normalizedPair (form.turn cut (sectors item).corner.right)
      exact (congrArg Direction.normalizedPair pair).trans (congrArg Direction.value
        (Direction.ofPair_scale (factors item) (factorPositive item inside)
          (form.turn cut (sectors item).corner.right)
          (form.turn_ne_zero positive _ _ cutNonzero (sectors item).corner.vectors_nonzero.2)))
    exact same.symm
  have products (item : Item) (_inside : item ∈ items) :
      Direction.multiply positive.2 (initial item) (directions item) = terminal item :=
    (congrArg (Direction.multiply positive.2 (initial item)) ((sectors item).corner.direction_eq positive)).trans
      (form.direction_compose positive cut (sectors item).corner.left (sectors item).corner.right
        cutNonzero (sectors item).corner.vectors_nonzero.1 (sectors item).corner.vectors_nonzero.2)
  have proper (item : Item) (_inside : item ∈ items) :
      0 < Direction.cross (initial item) (terminal item) := by
    have original := (sectors item).corner.oriented
    rewrite [(sectors item).corner.turn_eq] at original
    exact form.direction_cross_pos positive cut (sectors item).corner.left (sectors item).corner.right
      cutNonzero (sectors item).corner.vectors_nonzero.1 (sectors item).corner.vectors_nonzero.2 original
  have nonnegative (factor value : Rational) (factorPositive : 0 < factor) :
      0 ≤ factor * value ↔ 0 ≤ value := by
    constructor
    · intro inside
      have actual := Arithmetic.mul_nonneg_direct (Field.inv_pos_direct factorPositive).le inside
      have cleared : factor⁻¹ * (factor * value) = value := by
        calc
          factor⁻¹ * (factor * value) = (factor⁻¹ * factor) * value := by ring1
          _ = 1 * value := congrArg (fun scalar => scalar * value)
            (Fraction.Field.inv_mul_cancel _ factorPositive.ne')
          _ = value := by ring1
      rewrite [cleared] at actual
      exact actual
    · exact Arithmetic.mul_nonneg_direct factorPositive.le
  have strict (factor value : Rational) (factorPositive : 0 < factor) :
      0 < factor * value ↔ 0 < value :=
    ⟨fun actual => Arithmetic.pos_of_mul_pos_right_direct actual factorPositive.le,
      Arithmetic.mul_pos_direct factorPositive⟩
  have lengthPositive (ray : Point Rational) (nonzero : ray ≠ ⟨0, 0⟩) : 0 < (form.turn cut ray).l1Norm⁻¹ :=
    Field.inv_pos_direct ((form.turn cut ray).l1Norm_pos (form.turn_ne_zero positive _ _ cutNonzero nonzero))
  have cutGates (item : Item) :
      (0 ≤ Direction.cross (initial item) Direction.one ∧ 0 < Direction.cross Direction.one (terminal item)) ↔
        (sectors item).Contains cut := by
    have left := form.direction_cross positive cut (sectors item).corner.left cut
      cutNonzero (sectors item).corner.vectors_nonzero.1 cutNonzero
    have right := form.direction_cross positive cut cut (sectors item).corner.right
      cutNonzero cutNonzero (sectors item).corner.vectors_nonzero.2
    rewrite [form.direction_self positive cut cutNonzero] at left
    rewrite [form.direction_self positive cut cutNonzero] at right
    have leftPositive := Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (lengthPositive _ (sectors item).corner.vectors_nonzero.1)
        (lengthPositive cut cutNonzero)) (form.quadrance_pos positive cut cutNonzero)
    have rightPositive := Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (lengthPositive cut cutNonzero)
        (lengthPositive _ (sectors item).corner.vectors_nonzero.2)) (form.quadrance_pos positive cut cutNonzero)
    change (0 ≤ Direction.cross (initial item) Direction.one ∧
      0 < Direction.cross Direction.one (terminal item)) ↔
      (0 ≤ positionDeterminant (sectors item).corner.left cut ∧
        0 < positionDeterminant cut (sectors item).corner.right)
    rewrite [left, right]
    exact ⟨fun actual => ⟨(nonnegative _ _ leftPositive).mp actual.1, (strict _ _ rightPositive).mp actual.2⟩,
      fun actual => ⟨(nonnegative _ _ leftPositive).mpr actual.1, (strict _ _ rightPositive).mpr actual.2⟩⟩
  exact Lifted.sum_positive_turns_of_unique_cut positive.2 directions initial terminal next items
    ordering incidence products proper distinct selected selectedMember ((cutGates selected).mpr selectedInside)
    (fun item inside actual => unique item inside ((cutGates item).mp actual))

end Purelib.Geometry.Triangles.Metric.Sector

public section

namespace Purelib.Geometry.Triangles.Metric.Sector

open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- An original open metric-sector fan has its actual positive endpoint opening and retained full-turn correction.

Every original corner, Gram parameter, positive seam factor and ordered
occurrence is retained. The first cached left ray is the nonzero cut.
Independent half-open coverage and uniqueness at that cut calibrate the
complete endpoint-corrected word, including reflex and coincident openings.
No half-turn, winding or desired total is supplied as an input.
-/
theorem lifted_sum_open_of_cover {form : Gram Rational} {Item : Type*} {count : Nat}
    (positive : form.Positive) (sectors : Item → Sector form) (items : Fin (count + 1) → Item)
    (factors : Fin count → Rational) (factorPositive : ∀ index, 0 < factors index)
    (joined : ∀ index, (sectors (items index.succ)).corner.left =
      Vector.scale (factors index) (sectors (items index.castSucc)).corner.right)
    (distinct : (List.ofFn items).Nodup) (selected : Item) (selectedMember : selected ∈ List.ofFn items)
    (selectedInside : (sectors selected).Contains (sectors (items 0)).corner.left)
    (unique : ∀ item ∈ List.ofFn items,
      (sectors item).Contains (sectors (items 0)).corner.left → item = selected) :
    let first := (sectors (items 0)).corner
    let last := (sectors (items (Fin.last count))).corner
    let endpoint := form.direction positive first.left last.right first.vectors_nonzero.1 last.vectors_nonzero.2
    Lifted.sum positive.2 (fun item => (sectors item).lifted positive) (List.ofFn items) =
      Lifted.compose (Lifted.positiveTurn positive.2 endpoint)
        (Lifted.integerTurns positive.2 (if Direction.Before Direction.one endpoint then 0 else 1)) := by
  let cut := (sectors (items 0)).corner.left
  have cutNonzero : cut ≠ ⟨0, 0⟩ := (sectors (items 0)).corner.vectors_nonzero.1
  let initial := fun item => form.direction positive cut (sectors item).corner.left
    cutNonzero (sectors item).corner.vectors_nonzero.1
  let terminal := fun item => form.direction positive cut (sectors item).corner.right
    cutNonzero (sectors item).corner.vectors_nonzero.2
  let directions := fun item => (sectors item).corner.direction
  have incidence (index : Fin count) : initial (items index.succ) = terminal (items index.castSucc) := by
    have pair : form.turn cut (sectors (items index.succ)).corner.left =
        Pair.scale (factors index) (form.turn cut (sectors (items index.castSucc)).corner.right) := by
      rewrite [joined index]
      apply Pair.ext <;>
        dsimp only [Gram.turn, Gram.pairing, Vector.scale, Pair.scale, positionDeterminant] <;> ring1
    apply Direction.ext
    change Direction.normalizedPair (form.turn cut (sectors (items index.succ)).corner.left) =
      Direction.normalizedPair (form.turn cut (sectors (items index.castSucc)).corner.right)
    exact (congrArg Direction.normalizedPair pair).trans (congrArg Direction.value
      (Direction.ofPair_scale (factors index) (factorPositive index)
        (form.turn cut (sectors (items index.castSucc)).corner.right)
        (form.turn_ne_zero positive _ _ cutNonzero (sectors (items index.castSucc)).corner.vectors_nonzero.2)))
  have products (index : Fin (count + 1)) :
      Direction.multiply positive.2 (initial (items index)) (directions (items index)) = terminal (items index) :=
    (congrArg (Direction.multiply positive.2 (initial (items index)))
      ((sectors (items index)).corner.direction_eq positive)).trans
        (form.direction_compose positive cut (sectors (items index)).corner.left (sectors (items index)).corner.right
          cutNonzero (sectors (items index)).corner.vectors_nonzero.1 (sectors (items index)).corner.vectors_nonzero.2)
  have proper (index : Fin (count + 1)) :
      0 < Direction.cross (initial (items index)) (terminal (items index)) := by
    have original := (sectors (items index)).corner.oriented
    rewrite [(sectors (items index)).corner.turn_eq] at original
    exact form.direction_cross_pos positive cut (sectors (items index)).corner.left
      (sectors (items index)).corner.right cutNonzero
      (sectors (items index)).corner.vectors_nonzero.1 (sectors (items index)).corner.vectors_nonzero.2 original
  have nonnegative (factor value : Rational) (factorPositive : 0 < factor) :
      0 ≤ factor * value ↔ 0 ≤ value := by
    constructor
    · intro inside
      have actual := Arithmetic.mul_nonneg_direct (Field.inv_pos_direct factorPositive).le inside
      have cleared : factor⁻¹ * (factor * value) = value := by
        calc
          factor⁻¹ * (factor * value) = (factor⁻¹ * factor) * value := by ring1
          _ = 1 * value := congrArg (fun scalar => scalar * value)
            (Fraction.Field.inv_mul_cancel _ factorPositive.ne')
          _ = value := by ring1
      rewrite [cleared] at actual
      exact actual
    · exact Arithmetic.mul_nonneg_direct factorPositive.le
  have strict (factor value : Rational) (factorPositive : 0 < factor) :
      0 < factor * value ↔ 0 < value :=
    ⟨fun actual => Arithmetic.pos_of_mul_pos_right_direct actual factorPositive.le,
      Arithmetic.mul_pos_direct factorPositive⟩
  have lengthPositive (ray : Point Rational) (nonzero : ray ≠ ⟨0, 0⟩) : 0 < (form.turn cut ray).l1Norm⁻¹ :=
    Field.inv_pos_direct ((form.turn cut ray).l1Norm_pos (form.turn_ne_zero positive _ _ cutNonzero nonzero))
  have cutGates (item : Item) :
      (0 ≤ Direction.cross (initial item) Direction.one ∧ 0 < Direction.cross Direction.one (terminal item)) ↔
        (sectors item).Contains cut := by
    have left := form.direction_cross positive cut (sectors item).corner.left cut
      cutNonzero (sectors item).corner.vectors_nonzero.1 cutNonzero
    have right := form.direction_cross positive cut cut (sectors item).corner.right
      cutNonzero cutNonzero (sectors item).corner.vectors_nonzero.2
    rewrite [form.direction_self positive cut cutNonzero] at left
    rewrite [form.direction_self positive cut cutNonzero] at right
    have leftPositive := Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (lengthPositive _ (sectors item).corner.vectors_nonzero.1)
        (lengthPositive cut cutNonzero)) (form.quadrance_pos positive cut cutNonzero)
    have rightPositive := Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (lengthPositive cut cutNonzero)
        (lengthPositive _ (sectors item).corner.vectors_nonzero.2)) (form.quadrance_pos positive cut cutNonzero)
    change (0 ≤ Direction.cross (initial item) Direction.one ∧
      0 < Direction.cross Direction.one (terminal item)) ↔
      (0 ≤ positionDeterminant (sectors item).corner.left cut ∧
        0 < positionDeterminant cut (sectors item).corner.right)
    rewrite [left, right]
    exact ⟨fun actual => ⟨(nonnegative _ _ leftPositive).mp actual.1, (strict _ _ rightPositive).mp actual.2⟩,
      fun actual => ⟨(nonnegative _ _ leftPositive).mpr actual.1, (strict _ _ rightPositive).mpr actual.2⟩⟩
  have origin : initial (items 0) = Direction.one := form.direction_self positive cut cutNonzero
  exact Lifted.sum_positive_turns_open_of_unique_cut positive.2 directions initial terminal items incidence products
    proper origin distinct selected selectedMember ((cutGates selected).mpr selectedInside)
    (fun item inside actual => unique item inside ((cutGates item).mp actual))

end Purelib.Geometry.Triangles.Metric.Sector

public section

namespace Purelib.Geometry.Triangles.Metric.Sector.Isometry

open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- An actual sector isometry preserves the complete lift through two independently retained positive common maps.

Both original sectors, their actual coordinate isometry and the two common
parameter maps remain operands. Their positive factors and common target
parameter force the actual composite map to equal the original source map.
No map-commutation, turn, coverage or charge equality is supplied as input.
-/
theorem lifted_common {sourceForm targetForm : Gram Rational}
    {source : Sector sourceForm} {target : Sector targetForm} (value : Isometry source target)
    (sourcePositive : sourceForm.Positive) (targetPositive : targetForm.Positive)
    {parameter : Rational} (parameterPositive : 0 < parameter)
    (sourceMap : Pair.ParameterMap Rational sourceForm.determinant parameter)
    (targetMap : Pair.ParameterMap Rational targetForm.determinant parameter)
    (sourceFactorPositive : 0 < sourceMap.factor) (targetFactorPositive : 0 < targetMap.factor) :
    Lifted.transport targetMap targetFactorPositive parameterPositive (target.lifted targetPositive) =
      Lifted.transport sourceMap sourceFactorPositive parameterPositive (source.lifted sourcePositive) := by
  let composite := value.change.parameterMap.compose targetMap
  have compositePositive : 0 < composite.factor :=
    Arithmetic.mul_pos_direct targetFactorPositive value.change.positive
  have same : composite = sourceMap := Pair.ParameterMap.ext_of_sum_ne_zero composite sourceMap
    parameterPositive.ne'
    (Arithmetic.add_pos_of_pos_of_nonneg_direct compositePositive sourceFactorPositive.le).ne'
  have mapped := congrArg (Lifted.transport targetMap targetFactorPositive parameterPositive)
    (value.lifted sourcePositive targetPositive)
  have composed := Lifted.transport_parameters_compose value.change.parameterMap targetMap
    value.change.positive targetFactorPositive targetPositive.2 parameterPositive (source.lifted sourcePositive)
  exact mapped.trans (composed.symm.trans (Lifted.transport_eq_of_map_eq composite sourceMap compositePositive
    sourceFactorPositive parameterPositive (source.lifted sourcePositive) same))

end Purelib.Geometry.Triangles.Metric.Sector.Isometry

end

public section

namespace Purelib.Geometry.Triangles.Metric.Sector.Isometry

open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Point.Vector (transform)
open Point.Determinant (positionDeterminant)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

variable {sourceForm targetForm : Gram Rational} {source : Sector sourceForm} {target : Sector targetForm}

/-- The retained chart isometry preserves both closed sector gates, including the initial and terminal rays.

The actual Jacobian and its positive determinant factor act on the same
source vector. Both target rays retain their independent positive scale
factors. No nonzero-position, strict gate or half-open ownership condition
is required for this closed-cone transport.
-/
theorem closed_gates (value : Isometry source target) (vector : Point Rational) :
    (0 ≤ positionDeterminant target.corner.left (transform value.map.matrix vector) ∧
      0 ≤ positionDeterminant (transform value.map.matrix vector) target.corner.right) ↔
    (0 ≤ positionDeterminant source.corner.left vector ∧
      0 ≤ positionDeterminant vector source.corner.right) := by
  have first : positionDeterminant target.corner.left (transform value.map.matrix vector) =
      (value.leftFactor * value.change.factor) * positionDeterminant source.corner.left vector := by
    rewrite [value.left_eq]
    calc
      _ = value.leftFactor * positionDeterminant (transform value.map.matrix source.corner.left)
          (transform value.map.matrix vector) := by
        dsimp only [positionDeterminant]
        ring1
      _ = _ := (congrArg (fun scalar => value.leftFactor * scalar)
        (value.change.determinant source.corner.left vector)).trans (by ring1)
  have last : positionDeterminant (transform value.map.matrix vector) target.corner.right =
      (value.rightFactor * value.change.factor) * positionDeterminant vector source.corner.right := by
    rewrite [value.right_eq]
    calc
      _ = value.rightFactor * positionDeterminant (transform value.map.matrix vector)
          (transform value.map.matrix source.corner.right) := by
        dsimp only [positionDeterminant]
        ring1
      _ = _ := (congrArg (fun scalar => value.rightFactor * scalar)
        (value.change.determinant vector source.corner.right)).trans (by ring1)
  have firstPositive := Arithmetic.mul_pos_direct value.left_positive value.change.positive
  have lastPositive := Arithmetic.mul_pos_direct value.right_positive value.change.positive
  rewrite [first, last]
  constructor
  · intro gates
    exact ⟨(PositiveMul.nonnegative_mul_iff_of_positive _ _ firstPositive).mp gates.1,
      (PositiveMul.nonnegative_mul_iff_of_positive _ _ lastPositive).mp gates.2⟩
  · intro gates
    exact ⟨(PositiveMul.nonnegative_mul_iff_of_positive _ _ firstPositive).mpr gates.1,
      (PositiveMul.nonnegative_mul_iff_of_positive _ _ lastPositive).mpr gates.2⟩

end Purelib.Geometry.Triangles.Metric.Sector.Isometry

end
