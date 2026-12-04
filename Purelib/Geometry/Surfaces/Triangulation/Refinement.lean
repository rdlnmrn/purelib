module

public import Purelib.Geometry.Surfaces.Triangulation.Realization
import Purelib.Geometry.Surfaces.Triangulation.Face.Sector
public import Purelib.Geometry.Triangles.Metric.Sector
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
public import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original corner refinements into actual target occurrences

Each leaf retains its actual target face corner and an oriented isometry of
the original cached rays. Internal nodes cut the same source sector along an
actual internal ray. The ordered target list is an index of the tree, rather
than an assumed equality of angle sums or symbolic balances.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold)
open Purelib.Topology.Surface.Triangulation renaming Corner → OwnerCorner
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)

variable {vertexCount faceCount targetVertexCount targetFaceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount} {gluing : Gluing owner}
  {orders : VectorData (LinkOrder owner) vertexCount} {surface : Manifold gluing orders}
  {inputs : VectorData FaceData faceCount} {original : FaceBank owner inputs}
  {targetOwner : Stokes.Triangulation targetVertexCount targetFaceCount} {targetGluing : Gluing targetOwner}
  {targetOrders : VectorData (LinkOrder targetOwner) targetVertexCount}
  {targetSurface : Manifold targetGluing targetOrders} {targetInputs : VectorData FaceData targetFaceCount}
  {target : Realization targetSurface targetInputs} {form : Gram Rational} {parameter : Rational}

namespace Refinement

set_option genInjectivity false in
/-- An actual source-sector cut tree retains the ordered target corner occurrences and original chart maps.

The target family retains actual occurrence indices and their independently
owned Gram forms and corner caches. A leaf identifies its two actual cached
rays with the target corner's rays through a supplied oriented isometry and positive ray factors. A cut uses
the original three positive corners sharing the same base and middle point.
No equality of evaluated turns or desired symbolic balances is a field.
-/
inductive Corner {Occurrence : Type} {forms : Occurrence → Gram Rational}
    (sectors : ∀ occurrence, Metric.Sector (forms occurrence)) (form : Gram Rational) :
    Metric.Sector form → List Occurrence → Type
  /-- Retain one actual target corner and its original isometry of the two cached rays. -/
  | original {sector : Metric.Sector form} (occurrence : Occurrence)
      (chart : Metric.Sector.Isometry sector (sectors occurrence)) :
      Corner sectors form sector [occurrence]
  /-- Replace an original corner by its two actual adjacent internal-ray sectors in their retained order. -/
  | cut {base first last middle : Point Rational}
      (corner : Metric.Corner form base first last)
      (initial : Metric.Corner form base first middle) (terminal : Metric.Corner form base middle last)
      {before after : List Occurrence}
      (firstCut : Corner sectors form (Metric.Sector.ofCorner initial) before)
      (lastCut : Corner sectors form (Metric.Sector.ofCorner terminal) after) :
      Corner sectors form (Metric.Sector.ofCorner corner) (before ++ after)
  /-- Retain the same actual corner leaves in their certified original target occurrence order. -/
  | permute {sector : Metric.Sector form} {before after : List Occurrence}
      (original : Corner sectors form sector before) (ordering : List.Perm before after) :
      Corner sectors form sector after

constructive_injectivity Corner

namespace Corner

variable {Occurrence : Type} {forms : Occurrence → Gram Rational}
  {sectors : ∀ occurrence, Metric.Sector (forms occurrence)}

variable {sector : Metric.Sector form} {occurrences : List Occurrence}

/-- Select a source parameter map through the tree's same first retained target chart.

The structural first branch is nonempty by construction. Lookup composes
its stored chart map with the supplied target map; it does not search for
a square root or reconstruct any target face cache.
-/
@[expose] def parameterMap
    (maps : ∀ occurrence, Pair.ParameterMap Rational (forms occurrence).determinant parameter) :
    {sector : Metric.Sector form} → {occurrences : List Occurrence} →
      Corner sectors form sector occurrences → Pair.ParameterMap Rational form.determinant parameter
  | _, _, .original occurrence chart => chart.change.parameterMap.compose (maps occurrence)
  | _, _, .cut _ _ _ firstCut _ => firstCut.parameterMap maps
  | _, _, .permute original _ => original.parameterMap maps

/-- The structurally selected original chart map has a positive retained factor. -/
theorem parameterMap_positive
    (maps : ∀ occurrence, Pair.ParameterMap Rational (forms occurrence).determinant parameter)
    (positive : ∀ index, 0 < (maps index).factor) (value : Corner sectors form sector occurrences) :
    0 < (value.parameterMap maps).factor := by
  induction value with
  | original occurrence chart => exact Arithmetic.mul_pos_direct (positive occurrence) chart.change.positive
  | cut corner initial terminal firstCut lastCut firstPositive lastPositive => exact firstPositive
  | permute original ordering retained => exact retained

/-- The actual ordered target corners have the original corner's whole transported lifted turn.

Soundness follows the actual cut tree. Each leaf uses its retained vector
isometry, and each internal node uses the original positive corner split,
including the independently computed branch carry.
-/
theorem lifted_sum (targetPositive : ∀ occurrence, (forms occurrence).Positive)
    (maps : ∀ occurrence, Pair.ParameterMap Rational (forms occurrence).determinant parameter)
    (mapsPositive : ∀ index, 0 < (maps index).factor) (positive : 0 < parameter) (sourcePositive : form.Positive)
    (change : Pair.ParameterMap Rational form.determinant parameter) (changePositive : 0 < change.factor)
    (value : Corner sectors form sector occurrences) :
    Lifted.sum positive (fun occurrence : Occurrence =>
      Lifted.transport (maps occurrence) (mapsPositive occurrence) positive
        ((sectors occurrence).lifted (targetPositive occurrence))) occurrences =
      Lifted.transport change changePositive positive (sector.lifted sourcePositive) := by
  induction value with
  | @original sourceSector occurrence chart =>
      rewrite [Lifted.sum_singleton]
      have factorPositive := Arithmetic.mul_pos_direct (mapsPositive occurrence) chart.change.positive
      have same : chart.change.parameterMap.compose (maps occurrence) = change :=
        Pair.ParameterMap.ext_of_sum_ne_zero _ change positive.ne'
          (Arithmetic.add_pos_of_pos_of_nonneg_direct factorPositive changePositive.le).ne'
      have actual := congrArg
        (Lifted.transport (maps occurrence) (mapsPositive occurrence) positive)
        (chart.lifted sourcePositive (targetPositive occurrence))
      exact actual.trans
        ((Lifted.transport_parameters_compose chart.change.parameterMap (maps occurrence)
          chart.change.positive (mapsPositive occurrence) (targetPositive occurrence).2 positive
          (sourceSector.lifted sourcePositive)).symm.trans
          (Lifted.transport_eq_of_map_eq _ change _ changePositive positive (sourceSector.lifted sourcePositive)
            same))
  | cut corner initial terminal firstCut lastCut firstSum lastSum =>
      rewrite [Lifted.sum_append, firstSum, lastSum, ← Lifted.transport_compose]
      exact congrArg (Lifted.transport change changePositive positive)
        (Metric.Corner.lifted_split sourcePositive corner initial terminal)
  | permute original ordering retained =>
      exact (Lifted.sum_permutation positive _ ordering.symm).trans retained

/-- Adopt an original cached corner at the same actual target coordinates and inherited Gram form.

The coordinate equalities refer to the actual target occurrence's base,
following point and preceding point. They derive an identity ray isometry;
no target cache is reconstructed and no angle equality is assumed.
-/
@[expose] def ofCoordinates {base first last : Point Rational}
    (corner : Metric.Corner form base first last) (occurrence : OwnerCorner targetOwner)
    (same : form = (targetInputs occurrence.face).form)
    (base_eq : (targetInputs occurrence.face).points occurrence.position = base)
    (first_eq : (targetInputs occurrence.face).points (OwnerCorner.nextPosition occurrence.position) = first)
    (last_eq : (targetInputs occurrence.face).points (OwnerCorner.previousPosition occurrence.position) = last) :
    Corner target.sectors form (Metric.Sector.ofCorner corner) [occurrence] :=
  .original occurrence (Metric.Sector.Isometry.ofScaled same 1 1 (by decide) (by decide)
    (by
      rewrite [Face.sector_left_readback, base_eq, first_eq]
      dsimp only [Metric.Sector.ofCorner, Metric.Sector.corner]
      rewrite [corner.left_eq]
      apply Point.ext <;> exact (Fraction.one_mul _).symm)
    (by
      rewrite [Face.sector_right_readback, base_eq, last_eq]
      dsimp only [Metric.Sector.ofCorner, Metric.Sector.corner]
      rewrite [corner.right_eq]
      apply Point.ext <;> exact (Fraction.one_mul _).symm))

/-- Adopt the same retained triangle corner at an actual target occurrence with its exact inherited input data.

The source dissection remains the original cache. The target input equality
supplies the original form and three coordinate readbacks used by the actual
ray isometry; no face procedure or direction bank is executed again.
-/
@[expose] def ofTriangle {data : FaceData} (triangle : data.Triangle) (occurrence : OwnerCorner targetOwner)
    (same : targetInputs occurrence.face = data) :
    Corner target.sectors data.form (triangle.sector occurrence.position) [occurrence] := by
  rcases occurrence with ⟨face, position⟩
  let family (coordinate : Fin 3) := Corner target.sectors data.form (triangle.sector coordinate) [⟨face, coordinate⟩]
  refine casesDependent (motive := family) ?_
    (fun first => casesDependent (motive := fun coordinate : Fin 2 => family coordinate.succ) ?_
      (fun second => casesDependent (motive := fun coordinate : Fin 1 => family coordinate.succ.succ) ?_
        (fun impossible => Fin.elim0 impossible) second) first) position
  · exact ofCoordinates triangle.first ⟨face, 0⟩ (congrArg FaceData.form same).symm
      (congrArg (fun data => data.points 0) same) (congrArg (fun data => data.points 1) same)
      (congrArg (fun data => data.points 2) same)
  · exact ofCoordinates triangle.second ⟨face, 1⟩ (congrArg FaceData.form same).symm
      (congrArg (fun data => data.points 1) same) (congrArg (fun data => data.points 2) same)
      (congrArg (fun data => data.points 0) same)
  · exact ofCoordinates triangle.third ⟨face, 2⟩ (congrArg FaceData.form same).symm
      (congrArg (fun data => data.points 2) same) (congrArg (fun data => data.points 0) same)
      (congrArg (fun data => data.points 1) same)

end Corner

end Refinement

set_option genInjectivity false in
/-- A whole geometric refinement caches original-corner cut trees under their original bounded occurrence codes.

The original face bank and target realization remain indices. Each stored entry retains the
exact ordered target fiber and actual cached corner isometries, rather than
only an aggregate face or evaluator equation.
-/
structure Refinement (original : FaceBank owner inputs) (target : Realization targetSurface targetInputs) where
  /-- The original bounded corner code selects its actual ordered target occurrences. -/
  fibers : VectorData (List (OwnerCorner targetOwner)) (faceCount * 3)
  /-- Every stored tree starts at the same original cached face sector and ends at that entry's actual target fiber. -/
  corners : DependentVector (fun index => Refinement.Corner target.sectors
    (inputs (OwnerCorner.ofCode owner index).face).form
    ((original.get (OwnerCorner.ofCode owner index).face).sector (OwnerCorner.ofCode owner index).position)
    (fibers index))

constructive_injectivity Refinement

namespace Refinement

/-- Materialize the actual original-corner fibers and their retained geometric cut trees once.

The input lookup is indexed by original nominal corners. The stored vectors
use the original corner enumeration, with explicit readback into that same
lookup; no original face or corner owner is replaced.
-/
@[expose] def ofCorners (fiber : OwnerCorner owner → List (OwnerCorner targetOwner))
    (entries : ∀ occurrence : OwnerCorner owner,
      Corner target.sectors (inputs occurrence.face).form ((original.get occurrence.face).sector occurrence.position)
        (fiber occurrence)) : Refinement original target :=
  let fibers := vectorOfFn (fun index => fiber (OwnerCorner.ofCode owner index))
  let corners := DependentVector.ofFn (fun index =>
    Eq.mp (congrArg
      (Corner target.sectors (inputs (OwnerCorner.ofCode owner index).face).form
        ((original.get (OwnerCorner.ofCode owner index).face).sector (OwnerCorner.ofCode owner index).position))
      (vectorOfFn_apply (fun index => fiber (OwnerCorner.ofCode owner index)) index).symm)
      (entries (OwnerCorner.ofCode owner index)))
  ⟨fibers, corners⟩

/-- Retain every original corner once through its actual identity ray isometry and unchanged cache. -/
@[expose] def identity (original : Realization surface inputs) : Refinement original.bank original :=
  ofCorners (fun occurrence => [occurrence]) (fun occurrence =>
    .original occurrence (Metric.Sector.Isometry.identity ((original.face occurrence.face).sector occurrence.position)))

/-- Read the exact stored target fiber of the same original nominal corner occurrence. -/
@[expose] def fiber (value : Refinement original target) (occurrence : OwnerCorner owner) :
    List (OwnerCorner targetOwner) := value.fibers occurrence.code

/-- Read the same stored geometric cut tree through the original corner enumeration's exact readback. -/
@[expose] def corner (value : Refinement original target) (occurrence : OwnerCorner owner) :
    Corner target.sectors (inputs occurrence.face).form ((original.get occurrence.face).sector occurrence.position)
      (value.fiber occurrence) := by
  have retained := value.corners.get occurrence.code
  have same := OwnerCorner.ofCode_code occurrence
  exact Eq.mp (congrArg (fun entry : OwnerCorner owner =>
    Corner target.sectors (inputs entry.face).form ((original.get entry.face).sector entry.position)
      (value.fiber occurrence)) same) retained

/-- A materialized geometric comparison reads its exact original ordered occurrence lookup. -/
theorem ofCorners_fiber (fiber : OwnerCorner owner → List (OwnerCorner targetOwner))
    (entries : ∀ occurrence : OwnerCorner owner,
      Corner target.sectors (inputs occurrence.face).form ((original.get occurrence.face).sector occurrence.position)
        (fiber occurrence)) (occurrence : OwnerCorner owner) :
    (ofCorners fiber entries).fiber occurrence = fiber occurrence :=
  (vectorOfFn_apply (fun index => fiber (OwnerCorner.ofCode owner index)) occurrence.code).trans
    (congrArg fiber (OwnerCorner.ofCode_code occurrence))

/-- Materialize source face maps through the same first actual target leaf of each original face's first corner. -/
@[expose] def sourceMaps (value : Refinement original target)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (targetInputs index).form.determinant parameter)) :
    DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter) :=
  DependentVector.ofFn (fun index => (value.corner ⟨index, 0⟩).parameterMap
      (fun occurrence : OwnerCorner targetOwner => maps.get occurrence.face))

/-- Every source map reads the exact stored first-branch chart route of its original first corner. -/
theorem sourceMaps_get (value : Refinement original target)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (targetInputs index).form.determinant parameter))
    (index : Fin faceCount) :
    (value.sourceMaps maps).get index = (value.corner ⟨index, 0⟩).parameterMap
      (fun occurrence : OwnerCorner targetOwner => maps.get occurrence.face) :=
  DependentVector.ofFn_get _ index

/-- Positive target maps give positive factors for the same retained original source maps. -/
theorem sourceMaps_positive (value : Refinement original target)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (targetInputs index).form.determinant parameter))
    (positive : ∀ index, 0 < (maps.get index).factor) (index : Fin faceCount) :
    0 < ((value.sourceMaps maps).get index).factor := by
  rewrite [value.sourceMaps_get maps index]
  exact (value.corner ⟨index, 0⟩).parameterMap_positive
    (fun occurrence : OwnerCorner targetOwner => maps.get occurrence.face)
    (fun occurrence : OwnerCorner targetOwner => positive occurrence.face)

/-- Every actual corner fiber reads the same original cached corner through the constructed source map bank. -/
theorem corner_lifted_sum (value : Refinement original target)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (targetInputs index).form.determinant parameter))
    (mapsPositive : ∀ index, 0 < (maps.get index).factor) (positive : 0 < parameter)
    (occurrence : OwnerCorner owner) :
    Lifted.sum positive (fun entry : OwnerCorner targetOwner =>
      Lifted.transport (maps.get entry.face) (mapsPositive entry.face) positive
        ((target.face entry.face).cornerTurn entry.position)) (value.fiber occurrence) =
      Lifted.transport ((value.sourceMaps maps).get occurrence.face)
        (value.sourceMaps_positive maps mapsPositive occurrence.face) positive
        ((original.get occurrence.face).cornerTurn occurrence.position) := by
  have actual := (value.corner occurrence).lifted_sum
    (fun entry : OwnerCorner targetOwner => (target.face entry.face).positive)
    (fun entry : OwnerCorner targetOwner => maps.get entry.face)
    (fun entry : OwnerCorner targetOwner => mapsPositive entry.face) positive
    (original.get occurrence.face).positive ((value.sourceMaps maps).get occurrence.face)
    (value.sourceMaps_positive maps mapsPositive occurrence.face)
  have readings := Lifted.sum_congr positive (value.fiber occurrence)
    (fun entry : OwnerCorner targetOwner => Lifted.transport (maps.get entry.face)
      (mapsPositive entry.face) positive ((target.sectors entry).lifted (target.face entry.face).positive))
    (fun entry : OwnerCorner targetOwner => Lifted.transport (maps.get entry.face)
      (mapsPositive entry.face) positive ((target.face entry.face).cornerTurn entry.position))
    (fun entry _ => congrArg (Lifted.transport (maps.get entry.face) (mapsPositive entry.face) positive)
      (Face.sector_lifted (target.face entry.face) entry.position))
  exact readings.symm.trans (actual.trans
    (congrArg (Lifted.transport ((value.sourceMaps maps).get occurrence.face)
      (value.sourceMaps_positive maps mapsPositive occurrence.face) positive)
      (Face.sector_lifted (original.get occurrence.face) occurrence.position)))

end Refinement

end Purelib.Geometry.Surfaces.Triangulation
