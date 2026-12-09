module

public import Purelib.Examples.Geometry.Sphere.Reference
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Topology.Chain.PathBoundary
import Purelib.Geometry.Plane.Sector.Dissection
import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Geometry.Plane.Sector.Splitting
public import Purelib.Geometry.Triangles.Metric.Refinement
import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Triangles.Metric.Similarity
import Purelib.Geometry.Triangles.Metric.Isometry
import Purelib.Geometry.Triangles.Metric.Lifted

import Purelib.Geometry.Triangles.Metric.Sector
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.Geometry.Surfaces.Triangulation.Refinement.Corner
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Geometry.Space.Face.Chart
import Purelib.Geometry.Plane.Metric.Positive
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Affine

import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Data.Int.Arithmetic
import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Plane.Point.Vector
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quarter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.RationalFunctions.Curve.Differential
public import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Rat.Fraction.Arithmetic

public import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.Geometry.Surfaces.Atlas

import Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows

/-!
# Reference Curved Corners on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Pole

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- The old cached outgoing endpoint is the same retained original radial first jet. -/
public theorem left_original (quarter : Quadrant) :
    (lefts quarter) 0 = (radials.get quarter).1.tangent 0 := by
  rewrite [lefts, vectorOfFn_apply, vectorOfFn_apply]
  change (velocities quarter).1 = _
  rewrite [velocities, vectorOfFn_apply]
  rfl

/-- The old cached inward endpoint keeps its actual incoming radial differential and true pole endpoint. -/
public theorem right_original (quarter : Quadrant) :
    (rights quarter) 0 = -(radials.get quarter).2.tangent 1 := by
  rewrite [rights, vectorOfFn_apply, vectorOfFn_apply]
  change -(velocities quarter).2.2.2 = _
  rewrite [velocities, vectorOfFn_apply]
  have same := (boundaries.radial_in_tangent quarter (radials.get quarter).2 0).trans
    (boundaries.radial_in_tangent quarter (radials.get quarter).2 1).symm
  exact congrArg (fun value : Canonical => -value) same

variable {admitted : Cells.metric.Admitted (⟨0, 0⟩ : Point Rational)}
  (data : Field.Differential Cells.metric (⟨0, 0⟩ : Point Rational) admitted)

/-- Adopt or construct the four missing pole corner caches from the original radial and cached endpoint owners. -/
@[expose] public def corners (saved : Option (Cells.Pole.Corners data.form
    (fun quarter => (lefts quarter) 0) (fun quarter => (rights quarter) 0))) :
    Cells.Pole.Corners data.form (fun quarter => (lefts quarter) 0) (fun quarter => (rights quarter) 0) :=
  Cells.Pole.Corners.ofRadials boundaries radials (fun quarter => (lefts quarter) 0)
    (fun quarter => (rights quarter) 0) left_original right_original data saved

/-- The actual sphere factory retains every original input pointer in its complete shared constructor equation. -/
private theorem corners_original (saved : Option (Cells.Pole.Corners data.form
    (fun quarter => (lefts quarter) 0) (fun quarter => (rights quarter) 0))) :
    corners data saved = Cells.Pole.Corners.ofRadials boundaries radials (fun quarter => (lefts quarter) 0)
      (fun quarter => (rights quarter) 0) left_original right_original data saved := by rfl

/-- A whole original supplied pole corner cache is adopted literally before missing work. -/
private theorem corners_some (saved : Cells.Pole.Corners data.form
    (fun quarter => (lefts quarter) 0) (fun quarter => (rights quarter) 0)) :
    corners data (some saved) = saved :=
  Cells.Pole.Corners.ofRadials_some boundaries radials (fun quarter => (lefts quarter) 0)
    (fun quarter => (rights quarter) 0) left_original right_original data saved

variable (cached : Cells.Pole.Corners data.form
  (fun quarter => (lefts quarter) 0) (fun quarter => (rights quarter) 0))

/-- The same retained north-link corner caches have their true positive sector fold in the original vertex Gram. -/
private theorem turn : Lifted.sum data.positive.2
    (fun original : Corner Octahedron.owner => (cached.get (Cells.quadrant original.face)).lifted data.positive)
    (Octahedron.orders 0).corners = Lifted.fullTurn data.positive.2 :=
  Cells.Pole.Corners.link_turn boundaries radials (fun quarter => (lefts quarter) 0)
    (fun quarter => (rights quarter) 0) left_original right_original data cached

/-- Reflection retains the negative full lift while preserving the original descending source occurrences. -/
private theorem reflected_turn : Lifted.sum data.positive.2
    (fun original : Corner Octahedron.owner =>
      ((cached.get (Cells.quadrant original.face)).lifted data.positive).inverse)
    (Octahedron.orders 0).corners = (Lifted.fullTurn data.positive.2).inverse :=
  Cells.Pole.Corners.reflected_link_turn boundaries radials (fun quarter => (lefts quarter) 0)
    (fun quarter => (rights quarter) 0) left_original right_original data cached

/-- The same actual cached radial endpoints form the reflected north-link path without changing its initial ray. -/
private theorem ray_path : PathEndpoints
    (fun original : Corner Octahedron.owner => (cached.get (Cells.quadrant original.face)).right)
    (fun original : Corner Octahedron.owner => (cached.get (Cells.quadrant original.face)).left)
    (Octahedron.orders 0).corners (cached.get 0).right (cached.get 0).right :=
  Cells.Pole.Corners.reflected_ray_path boundaries radials (fun quarter => (lefts quarter) 0)
    (fun quarter => (rights quarter) 0) left_original right_original data cached

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Pole

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Pole

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Topology.Surface.Triangulation

/-- The original bounded positions belong to the same retained north-link occurrence list. -/
public abbrev Index := Fin (Octahedron.orders 0).corners.length

variable {admitted : Cells.metric.Admitted (⟨0, 0⟩ : Point Rational)}
  (data : Field.Differential Cells.metric (⟨0, 0⟩ : Point Rational) admitted)
  (cached : Cells.Pole.Corners data.form
    (fun quarter => (lefts quarter) 0) (fun quarter => (rights quarter) 0))

/-- Read the same original corner cache at its actual retained north-link occurrence. -/
public abbrev sector (index : Index) : Metric.Sector data.form :=
  Metric.Sector.ofCorner (cached.get (Cells.quadrant
    (((Octahedron.orders 0).corners[index.val]'index.isLt).face)))

/-- The retained original occurrence-sector family indexes the existing corner-refinement owner. -/
private abbrev Cuts := DependentVector fun index : Index =>
  Refinement.Corner (sector data cached) data.form (sector data cached index) [index]

/-- Adopt a whole original cut cache or materialize only the four missing original leaves and ray-isometries. -/
private def cuts (saved : Option (Cuts data cached)) : Cuts data cached :=
  match saved with
  | some original => original
  | none => DependentVector.ofFn fun index =>
    .original (sectors := sector data cached) index (Metric.Sector.Isometry.identity (sector data cached index))

/-- A supplied whole cut vector is returned literally before missing-leaf work. -/
private theorem cuts_some (saved : Cuts data cached) : cuts data cached (some saved) = saved := by rfl

/-- Each missing leaf uses the same actual corner, original bounded occurrence and exact identity ray-isometry. -/
private theorem cuts_none : cuts data cached none = DependentVector.ofFn
    (fun index => Refinement.Corner.original (sectors := sector data cached) index
      (Metric.Sector.Isometry.identity (sector data cached index))) := by rfl

/-- The original cached corner lift is the local sector reading without a replacement direction bank. -/
private abbrev reading (index : Index) : Lifted data.form.determinant :=
  (cached.get (Cells.quadrant (((Octahedron.orders 0).corners[index.val]'index.isLt).face))).lifted data.positive

/-- The same occurrence-indexed sector family retains the exact original positive lift. -/
private theorem reading_original (index : Index) :
    reading data cached index = (sector data cached index).lifted data.positive := by rfl

/-- Any retained actual cut entry transports its supplied original inverse-map list to the same pole sector. -/
private theorem cut_reading (retained : Cuts data cached) (index : Index)
    (maps : List (Refinement.Corner.LeafMap (sector data cached) data.form))
    (mapsOriginal : maps = (retained.get index).leafMaps) :
    Lifted.sum data.positive.2
      (Refinement.Corner.leafTurn (target := sector data cached) (reading data cached) data.positive)
      maps = reading data cached index :=
  (retained.get index).leafMaps_lifted_sum_ofCache (target := sector data cached)
    (fun _ => data.positive) (reading data cached) (reading_original data cached)
    data.positive maps mapsOriginal

/-- The original descending north-link list retains its positive interior-sector fold in the same pole metric. -/
private theorem interior_word :
    Lifted.sum data.positive.2 (reading data cached) (List.ofFn (fun index : Index => index)) =
      Lifted.fullTurn data.positive.2 :=
  (Lifted.sum_getElem data.positive.2
    (fun original : Corner Octahedron.owner => (cached.get (Cells.quadrant original.face)).lifted data.positive)
    (Octahedron.orders 0).corners).trans
      (Cells.Pole.Corners.link_turn boundaries radials (fun quarter => (lefts quarter) 0)
        (fun quarter => (rights quarter) 0) left_original right_original data cached)

/-- Retained inverse-map lists recover that same interior fold without reconstructing their cut entries or readings.

The original north occurrences and positive-sector convention remain
unchanged. This is not a claim that those positive sectors concatenate
in descending order; the old reflected ray path and inverse law remain
separate. No scanner, source-period or global Euler equality is inferred.
-/
private theorem cut_interior_word (retained : Cuts data cached)
    (maps : DependentVector fun _ : Index =>
      List (Refinement.Corner.LeafMap (sector data cached) data.form))
    (mapsOriginal : ∀ index, maps.get index = (retained.get index).leafMaps) :
    Lifted.sum data.positive.2
      (fun index => Lifted.sum data.positive.2
        (Refinement.Corner.leafTurn (target := sector data cached)
          (reading data cached) data.positive) (maps.get index))
      (List.ofFn (fun index : Index => index)) = Lifted.fullTurn data.positive.2 :=
  (Lifted.sum_congr data.positive.2 (List.ofFn (fun index : Index => index)) _ _
    (fun index _ => cut_reading data cached retained index (maps.get index) (mapsOriginal index))).trans
      (interior_word data cached)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Pole

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Pole

open Purelib.Geometry
open Purelib.Integration
open Purelib.Integration.Partition
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Triangles
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Examples.Geometry.Sphere.QuotientTrace
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows

/-- Read the same retained native arc at the terminal parameter of its actual original restoring window. -/
private def nativePoint (quarter : Quadrant) (slot : Fin 2) : Point Rational :=
  boundaries.point quarter 1 (Windows.map (slot.castLE (Nat.le_succ 2)) 1)

/-- Rotate the same saved reference-half midpoint into the actual original pole quadrant. -/
private def referencePoint (quarter : Quadrant) : Point Rational :=
  Quadrant.rotate quarter ⟨(Weights.halfFirst 1).re, (Weights.halfFirst 1).im⟩

/-- The true native arc parameters are retained independently of the later projective ray coordinates. -/
private theorem native_parameters (slot : Fin 2) :
    Windows.map (slot.castLE (Nat.le_succ 2)) 1 = if slot.val = 0 then 1 / 3 else 2 / 3 :=
  (by decide : ∀ slot : Fin 2,
    Windows.map (slot.castLE (Nat.le_succ 2)) 1 = if slot.val = 0 then 1 / 3 else 2 / 3) slot

/-- Both actual native endpoint rays have their same original circle-image coordinate readback. -/
private theorem native_coordinates (quarter : Quadrant) (slot : Fin 2) :
    nativePoint quarter slot = Quadrant.rotate quarter
      (if slot.val = 0 then ⟨4 / 5, 3 / 5⟩ else ⟨5 / 13, 12 / 13⟩) := by
  rewrite [nativePoint, native_parameters, boundaries.arc_rotate]
  have choices : slot = 0 ∨ slot = 1 := (by decide : ∀ slot : Fin 2, slot = 0 ∨ slot = 1) slot
  rcases choices with rfl | rfl
  · have point : (Circle.circle 1).point (1 / 3) = ⟨4 / 5, 3 / 5⟩ := by decide
    rewrite [ite_eq_left (show (0 : Fin 2).val = 0 from rfl), point]
    rfl
  · have point : (Circle.circle 1).point (2 / 3) = ⟨5 / 13, 12 / 13⟩ := by decide
    rewrite [ite_eq_right (show ¬(1 : Fin 2).val = 0 from by decide), point]
    rfl

/-- The same original reference-half cache supplies the actual diagonal ray, independently of the native windows. -/
private theorem reference_coordinates (quarter : Quadrant) :
    referencePoint quarter = Quadrant.rotate quarter ⟨1 / 2, 1 / 2⟩ := by rfl

variable {admitted : Cells.metric.Admitted (⟨0, 0⟩ : Point Rational)}
  (data : Field.Differential Cells.metric (⟨0, 0⟩ : Point Rational) admitted)
  (cached : Cells.Pole.Corners data.form
    (fun quarter => (lefts quarter) 0) (fun quarter => (rights quarter) 0))

/-- The same original bounded pole occurrence reads both original radial-jet axes. -/
private theorem fan_rays (index : Index) :
    let quarter := Cells.quadrant (((Octahedron.orders 0).corners[index.val]'index.isLt).face)
    (sector data cached index).corner.left = Quadrant.axis quarter ∧
      (sector data cached index).corner.right = Quadrant.axis (Quadrant.next quarter) :=
  Cells.Pole.Corners.rays boundaries radials (fun quarter => (lefts quarter) 0)
    (fun quarter => (rights quarter) 0) left_original right_original data cached _

/-- Actual radial endpoint images derive the three strict cuts and their separate projective coordinates.

The three-window native rays and retained reference-half ray remain
independent actual point values. The cut coordinates follow those vectors;
they are not identified with the original nonlinear arc parameters.
-/
private theorem fan_geometry (index : Index) :
    let quarter := Cells.quadrant (((Octahedron.orders 0).corners[index.val]'index.isLt).face)
    let root := sector data cached index
    let first := displacement root.base (nativePoint quarter 0)
    let last := displacement root.base (nativePoint quarter 1)
    let reference := displacement root.base (referencePoint quarter)
    0 < positionDeterminant root.corner.left first ∧
    0 < positionDeterminant first root.corner.right ∧
    0 < positionDeterminant first last ∧
    0 < positionDeterminant last root.corner.right ∧
    0 < positionDeterminant root.corner.left reference ∧
    0 < positionDeterminant reference root.corner.right ∧
    root.parameter first = 3 / 7 ∧ root.parameter last = 12 / 17 ∧ root.parameter reference = 1 / 2 := by
  let quarter := Cells.quadrant (((Octahedron.orders 0).corners[index.val]'index.isLt).face)
  let root := sector data cached index
  have rays := fan_rays data cached index
  change root.corner.left = Quadrant.axis quarter ∧ root.corner.right = Quadrant.axis (Quadrant.next quarter) at rays
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    Plane.Sector.parameter root.corner.left root.corner.right _ = _ ∧
    Plane.Sector.parameter root.corner.left root.corner.right _ = _ ∧
    Plane.Sector.parameter root.corner.left root.corner.right _ = _
  rewrite [Plane.Sector.parameter_original, Plane.Sector.parameter_original,
    Plane.Sector.parameter_original, rays.1, rays.2,
    native_coordinates, native_coordinates, reference_coordinates]
  change 0 < positionDeterminant (Quadrant.axis quarter)
      (displacement (⟨0, 0⟩ : Point Rational) (Quadrant.rotate quarter ⟨4 / 5, 3 / 5⟩)) ∧ _
  let coordinate := fun (quarter : Quadrant) (point : Point Rational) =>
    let ray := displacement (⟨0, 0⟩ : Point Rational) (Quadrant.rotate quarter point)
    positionDeterminant (Quadrant.axis quarter) ray /
      (positionDeterminant ray (Quadrant.axis (Quadrant.next quarter)) +
        positionDeterminant (Quadrant.axis quarter) ray)
  exact (by decide : ∀ quarter : Quadrant,
    0 < positionDeterminant (Quadrant.axis quarter)
      (displacement (⟨0, 0⟩ : Point Rational) (Quadrant.rotate quarter ⟨4 / 5, 3 / 5⟩)) ∧
    0 < positionDeterminant (displacement (⟨0, 0⟩ : Point Rational)
      (Quadrant.rotate quarter ⟨4 / 5, 3 / 5⟩)) (Quadrant.axis (Quadrant.next quarter)) ∧
    0 < positionDeterminant (displacement (⟨0, 0⟩ : Point Rational) (Quadrant.rotate quarter ⟨4 / 5, 3 / 5⟩))
      (displacement (⟨0, 0⟩ : Point Rational) (Quadrant.rotate quarter ⟨5 / 13, 12 / 13⟩)) ∧
    0 < positionDeterminant (displacement (⟨0, 0⟩ : Point Rational)
      (Quadrant.rotate quarter ⟨5 / 13, 12 / 13⟩)) (Quadrant.axis (Quadrant.next quarter)) ∧
    0 < positionDeterminant (Quadrant.axis quarter)
      (displacement (⟨0, 0⟩ : Point Rational) (Quadrant.rotate quarter ⟨1 / 2, 1 / 2⟩)) ∧
    0 < positionDeterminant (displacement (⟨0, 0⟩ : Point Rational)
      (Quadrant.rotate quarter ⟨1 / 2, 1 / 2⟩)) (Quadrant.axis (Quadrant.next quarter)) ∧
    coordinate quarter ⟨4 / 5, 3 / 5⟩ = 3 / 7 ∧
      coordinate quarter ⟨5 / 13, 12 / 13⟩ = 12 / 17 ∧ coordinate quarter ⟨1 / 2, 1 / 2⟩ = 1 / 2) quarter

/-- The second native cut uses the first split's same retained terminal corner vectors. -/
private theorem fan_second_geometry (index : Index)
    (first : Metric.Corner data.form (sector data cached index).base
        (sector data cached index).first
        (nativePoint (Cells.quadrant (((Octahedron.orders 0).corners[index.val]'index.isLt).face)) 0) ×
      Metric.Corner data.form (sector data cached index).base
        (nativePoint (Cells.quadrant (((Octahedron.orders 0).corners[index.val]'index.isLt).face)) 0)
        (sector data cached index).last)
    (firstOriginal : first =
      let quarter := Cells.quadrant (((Octahedron.orders 0).corners[index.val]'index.isLt).face)
      let root := sector data cached index
      let geometry := fan_geometry data cached index
      Metric.Corner.split root.corner (displacement root.base (nativePoint quarter 0)) rfl geometry.1 geometry.2.1) :
    let quarter := Cells.quadrant (((Octahedron.orders 0).corners[index.val]'index.isLt).face)
    let last := displacement (sector data cached index).base (nativePoint quarter 1)
    0 < positionDeterminant first.2.left last ∧ 0 < positionDeterminant last first.2.right := by
  let quarter := Cells.quadrant (((Octahedron.orders 0).corners[index.val]'index.isLt).face)
  let root := sector data cached index
  let geometry := fan_geometry data cached index
  have fields := Metric.Corner.split_fields root.corner (displacement root.base (nativePoint quarter 0))
    rfl geometry.1 geometry.2.1
  rewrite [firstOriginal]
  change 0 < positionDeterminant (Metric.Corner.split root.corner
    (displacement root.base (nativePoint quarter 0)) rfl geometry.1 geometry.2.1).2.left _ ∧ _
  rewrite [fields.2.2.1, fields.2.2.2.1]
  exact ⟨geometry.2.2.1, geometry.2.2.2.1⟩

set_option genInjectivity false in
/-- Retain the actual native/reference points, both distinct local cut trees and their same-root common refinement. -/
private structure Fans (index : Index) where
  /-- The first native window endpoint in the pole chart. -/
  firstPoint : Point Rational
  /-- The second native window endpoint in the pole chart. -/
  lastPoint : Point Rational
  /-- The reference half-cell endpoint in the pole chart. -/
  referencePoint : Point Rational
  /-- The ordered leaves of the native cut fan. -/
  nativeLeaves : List (Metric.Sector data.form)
  /-- The native refinement tree over the root pole sector. -/
  native : Metric.Sector.Refinement (sector data cached index) nativeLeaves
  /-- The ordered leaves of the reference cut fan. -/
  referenceLeaves : List (Metric.Sector data.form)
  /-- The reference refinement tree over the root pole sector. -/
  reference : Metric.Sector.Refinement (sector data cached index) referenceLeaves
  /-- The common refinement of both cut trees over the same root sector. -/
  common : Metric.Sector.Refinement.Common (sector data cached index) nativeLeaves referenceLeaves

/-- Construct only missing split corners at the original saved native-window and reference-half ray values.

The old pole corner and its actual metric remain operands. Native arc
parameters and projective ray coordinates stay distinct. All three point
values and split results are retained before constructing either ordered
tree; the common operation keeps both original point-indexed trees.
-/
private def fans (index : Index) : Fans data cached index :=
  let quarter := Cells.quadrant (((Octahedron.orders 0).corners[index.val]'index.isLt).face)
  let root := sector data cached index
  let firstPoint := nativePoint quarter 0
  let lastPoint := nativePoint quarter 1
  let referencePt := referencePoint quarter
  let firstRay := displacement root.base firstPoint
  let lastRay := displacement root.base lastPoint
  let referenceRay := displacement root.base referencePt
  let geometry := fan_geometry data cached index
  let first := Metric.Corner.split root.corner firstRay rfl geometry.1 geometry.2.1
  let nextGeometry := fan_second_geometry data cached index first rfl
  let last := Metric.Corner.split first.2 lastRay rfl nextGeometry.1 nextGeometry.2
  let reference := Metric.Corner.split root.corner referenceRay rfl
    geometry.2.2.2.2.1 geometry.2.2.2.2.2.1
  let nativeLeaves := [Metric.Sector.ofCorner first.1, Metric.Sector.ofCorner last.1, Metric.Sector.ofCorner last.2]
  let native : Metric.Sector.Refinement root nativeLeaves :=
    .cut root.corner first.1 first.2 (.original _) (.cut first.2 last.1 last.2 (.original _) (.original _))
  let referenceLeaves := [Metric.Sector.ofCorner reference.1, Metric.Sector.ofCorner reference.2]
  let referenceTree : Metric.Sector.Refinement root referenceLeaves :=
    .cut root.corner reference.1 reference.2 (.original _) (.original _)
  { firstPoint := firstPoint
    lastPoint := lastPoint
    referencePoint := referencePt
    nativeLeaves := nativeLeaves
    native := native
    referenceLeaves := referenceLeaves
    reference := referenceTree
    common := Metric.Sector.Refinement.common native referenceTree }

/-- The complete fan factory retains the actual three original points and all split/tree/cache operands. -/
private theorem fans_original (index : Index) : fans data cached index =
    let quarter := Cells.quadrant (((Octahedron.orders 0).corners[index.val]'index.isLt).face)
    let root := sector data cached index
    let firstPoint := nativePoint quarter 0
    let lastPoint := nativePoint quarter 1
    let referencePt := referencePoint quarter
    let firstRay := displacement root.base firstPoint
    let lastRay := displacement root.base lastPoint
    let referenceRay := displacement root.base referencePt
    let geometry := fan_geometry data cached index
    let first := Metric.Corner.split root.corner firstRay rfl geometry.1 geometry.2.1
    let nextGeometry := fan_second_geometry data cached index first rfl
    let last := Metric.Corner.split first.2 lastRay rfl nextGeometry.1 nextGeometry.2
    let reference := Metric.Corner.split root.corner referenceRay rfl
      geometry.2.2.2.2.1 geometry.2.2.2.2.2.1
    let nativeLeaves := [Metric.Sector.ofCorner first.1, Metric.Sector.ofCorner last.1, Metric.Sector.ofCorner last.2]
    let native : Metric.Sector.Refinement root nativeLeaves :=
      .cut root.corner first.1 first.2 (.original _) (.cut first.2 last.1 last.2 (.original _) (.original _))
    let referenceLeaves := [Metric.Sector.ofCorner reference.1, Metric.Sector.ofCorner reference.2]
    let referenceTree : Metric.Sector.Refinement root referenceLeaves :=
      .cut root.corner reference.1 reference.2 (.original _) (.original _)
    { firstPoint := firstPoint
      lastPoint := lastPoint
      referencePoint := referencePt
      nativeLeaves := nativeLeaves
      native := native
      referenceLeaves := referenceLeaves
      reference := referenceTree
      common := Metric.Sector.Refinement.common native referenceTree }
  := by rfl

/-- Both original fan trees have genuinely different retained leaf counts. -/
private theorem fans_counts (index : Index) (cachedFan : Fans data cached index)
    (cachedOriginal : cachedFan = fans data cached index) :
    cachedFan.nativeLeaves.length = 3 ∧ cachedFan.referenceLeaves.length = 2 := by
  cases cachedOriginal
  rewrite [fans_original]
  exact ⟨rfl, rfl⟩

/-- The stored common result is constructed from these same two actual original fan trees. -/
private theorem fans_common (index : Index) (cachedFan : Fans data cached index)
    (cachedOriginal : cachedFan = fans data cached index) :
    cachedFan.common = Metric.Sector.Refinement.common cachedFan.native cachedFan.reference := by
  cases cachedOriginal
  rewrite [fans_original]
  rfl

/-- Both point-indexed refined fans read the same retained common child with its two independent old parents. -/
private theorem fans_children (index : Index) (cachedFan : Fans data cached index)
    (cachedOriginal : cachedFan = fans data cached index) :
    cachedFan.common.source.1.map (fun child =>
      (⟨(sector data cached index).parameter child.corner.left,
        (sector data cached index).parameter child.corner.right⟩ : Partition.Interval)) =
      cachedFan.common.partition.entries.map Unit.Common.CommonEntry.child ∧
    cachedFan.common.target.1.map (fun child =>
      (⟨(sector data cached index).parameter child.corner.left,
        (sector data cached index).parameter child.corner.right⟩ : Partition.Interval)) =
      cachedFan.common.partition.entries.map Unit.Common.CommonEntry.child :=
  Metric.Sector.Refinement.common_children _ _ cachedFan.common (fans_common data cached index cachedFan cachedOriginal)

/-- The reference point keeps the original canonical half-cell endpoint and its original curve owner. -/
private theorem reference_owner (quarter : Quadrant) :
    referencePoint quarter = Quadrant.rotate quarter
      ⟨((Realized.Canonical.canonical.curves 0).point
          (ReferenceHalves.Sources.cell (ReferenceHalves.Incidence.halfIndex 1)).lower).re,
        ((Realized.Canonical.canonical.curves 0).point
          (ReferenceHalves.Sources.cell (ReferenceHalves.Incidence.halfIndex 1)).lower).im⟩ := by
  rewrite [referencePoint, (Weights.half_endpoints 1).1]
  rfl

/-- The actual reference ray lies strictly between both native window rays in their derived projective order. -/
private theorem fan_cut_order (index : Index) :
    let quarter := Cells.quadrant (((Octahedron.orders 0).corners[index.val]'index.isLt).face)
    let root := sector data cached index
    root.parameter (displacement root.base (nativePoint quarter 0)) <
      root.parameter (displacement root.base (referencePoint quarter)) ∧
    root.parameter (displacement root.base (referencePoint quarter)) <
      root.parameter (displacement root.base (nativePoint quarter 1)) := by
  have geometry := fan_geometry data cached index
  dsimp only
  rewrite [geometry.2.2.2.2.2.2.1, geometry.2.2.2.2.2.2.2.1, geometry.2.2.2.2.2.2.2.2]
  decide

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Pole

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Pole

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Triangles
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Topology.Surface.Triangulation
open Purelib.Examples.Geometry.Sphere.QuotientTrace
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings

variable {admitted : Cells.metric.Admitted (⟨0, 0⟩ : Point Rational)}
  (data : Field.Differential Cells.metric (⟨0, 0⟩ : Point Rational) admitted)
  (cached : Cells.Pole.Corners data.form
    (fun quarter => (lefts quarter) 0) (fun quarter => (rights quarter) 0))

/-- Adopt a whole original fan family or materialize its four independent local caches once. -/
private def fanFamily (saved : Option (DependentVector fun index : Index => Fans data cached index)) :
    DependentVector fun index : Index => Fans data cached index :=
  match saved with
  | some original => original
  | none => .ofFn (fans data cached)

/-- A complete saved fan family is returned literally before any native/reference cuts are constructed. -/
private theorem fanFamily_some (saved : DependentVector fun index : Index => Fans data cached index) :
    fanFamily data cached (some saved) = saved := by rfl

/-- The missing whole family uses exactly the existing four fan factories in original north-link order. -/
private theorem fanFamily_none : fanFamily data cached none = DependentVector.ofFn (fans data cached) := by rfl

/-- Each new family entry is the exact original native/reference/common fan cache at that same bounded occurrence. -/
private theorem fanFamily_get (index : Index) : (fanFamily data cached none).get index = fans data cached index :=
  DependentVector.ofFn_get _ index

/-- Every actual nonzero pole tangent ray belongs to one retained original north-link root sector. -/
public theorem root_covers (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ∃ index : Index, (sector data cached index).Contains vector := by
  let selected := Plane.Sector.quadrant_of_closed vector (Quadrant.select vector) nonzero
  have member : selected.val ∈
      (Octahedron.orders 0).corners.map (fun original => Cells.quadrant original.face) := by
    rewrite [Cells.Pole.north_quadrants]
    have cases : selected.val = 0 ∨ selected.val = 1 ∨ selected.val = 2 ∨ selected.val = 3 :=
      (by decide : ∀ quarter : Quadrant, quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3) selected.val
    rcases cases with zero | one | two | three
    · exact zero ▸ List.Mem.head _
    · exact one ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    · exact two ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    · exact three ▸ List.Mem.tail _ (List.Mem.head _)
  rcases Map.mem_map.mp member with ⟨original, originalMember, same⟩
  rcases Membership.getElem_of_mem originalMember with ⟨position, bound, positionOriginal⟩
  let index : Index := ⟨position, bound⟩
  have quarter : Cells.quadrant (((Octahedron.orders 0).corners[index.val]'index.isLt).face) = selected.val :=
    (congrArg (fun original : Corner Octahedron.owner => Cells.quadrant original.face) positionOriginal).trans same
  have rays := fan_rays data cached index
  refine ⟨index, ?_⟩
  change Plane.Sector.Contains (sector data cached index).corner.left
    (sector data cached index).corner.right vector
  rewrite [rays.1, rays.2, quarter]
  exact selected.property

/-- Two original root occurrences containing one actual ray have the same true quadrant, including axis rays. -/
private theorem root_quadrant_unique (first last : Index) (vector : Point Rational)
    (before : (sector data cached first).Contains vector) (after : (sector data cached last).Contains vector) :
    Cells.quadrant (((Octahedron.orders 0).corners[first.val]'first.isLt).face) =
      Cells.quadrant (((Octahedron.orders 0).corners[last.val]'last.isLt).face) := by
  have firstRays := fan_rays data cached first
  have lastRays := fan_rays data cached last
  change Plane.Sector.Contains (sector data cached first).corner.left
    (sector data cached first).corner.right vector at before
  change Plane.Sector.Contains (sector data cached last).corner.left
    (sector data cached last).corner.right vector at after
  rewrite [firstRays.1, firstRays.2] at before
  rewrite [lastRays.1, lastRays.2] at after
  exact Plane.Sector.quadrant_unique _ _ vector before after

/-- The same nonzero ray determines its unique original north-link occurrence, not only a quadrant value. -/
public theorem root_unique (first last : Index) (vector : Point Rational)
    (before : (sector data cached first).Contains vector) (after : (sector data cached last).Contains vector) :
    first = last := by
  let quarter := fun original : Corner Octahedron.owner => Cells.quadrant original.face
  let values := (Octahedron.orders 0).corners.map quarter
  have distinct : values.Nodup := by
    change ((Octahedron.orders 0).corners.map (fun original => Cells.quadrant original.face)).Nodup
    rewrite [Cells.Pole.north_quadrants]
    decide
  have firstBound : first.val < values.length :=
    first.isLt.trans_eq (Map.length_map quarter (Octahedron.orders 0).corners).symm
  have lastBound : last.val < values.length :=
    last.isLt.trans_eq (Map.length_map quarter (Octahedron.orders 0).corners).symm
  have equal : values[first.val]'firstBound = values[last.val]'lastBound :=
    (Map.getElem_map quarter _ _ first.isLt firstBound).trans
      ((root_quadrant_unique data cached first last vector before after).trans
        (Map.getElem_map quarter _ _ last.isLt lastBound).symm)
  exact Fin.ext (Nodup.getElem_index_injective distinct firstBound lastBound equal)

variable (retained : DependentVector fun index : Index => Fans data cached index)

/-- The four actual native/reference fans and both distinct common grafts exhaust every nonzero pole tangent ray. -/
private theorem fan_covers (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ∃ index : Index,
      (∃ leaf ∈ (retained.get index).nativeLeaves, leaf.Contains vector) ∧
      (∃ leaf ∈ (retained.get index).referenceLeaves, leaf.Contains vector) ∧
      (∃ leaf ∈ (retained.get index).common.source.1, leaf.Contains vector) ∧
      (∃ leaf ∈ (retained.get index).common.target.1, leaf.Contains vector) := by
  rcases root_covers data cached vector nonzero with ⟨index, inside⟩
  exact ⟨index, ((retained.get index).native.contains vector).mp inside,
    ((retained.get index).reference.contains vector).mp inside,
    ((retained.get index).common.source.2.contains vector).mp inside,
    ((retained.get index).common.target.2.contains vector).mp inside⟩

/-- Each actual cut family retains pairwise disjoint half-open leaves without identifying its point-indexed owners. -/
private theorem fan_disjoint (index : Index) :
    (retained.get index).nativeLeaves.Pairwise Metric.Sector.Disjoint ∧
      (retained.get index).referenceLeaves.Pairwise Metric.Sector.Disjoint ∧
      (retained.get index).common.source.1.Pairwise Metric.Sector.Disjoint ∧
      (retained.get index).common.target.1.Pairwise Metric.Sector.Disjoint :=
  ⟨(retained.get index).native.pairwise_disjoint,
    (retained.get index).reference.pairwise_disjoint,
    (retained.get index).common.source.2.pairwise_disjoint,
    (retained.get index).common.target.2.pairwise_disjoint⟩

/-- The actual native positive-sector fold inherits the independently calibrated original pole full turn.

The original north-link order is descending. These positive interior
sectors need not concatenate in that order; the existing reflected ray
path and inverse-turn law retain their separate traversal meaning.
-/
private theorem native_word :
    Lifted.sum data.positive.2
      (fun index => Lifted.sum data.positive.2 (Metric.Sector.lifted data.positive)
        (retained.get index).nativeLeaves) (List.ofFn (fun index : Index => index)) =
      Lifted.fullTurn data.positive.2 :=
  (Lifted.sum_congr data.positive.2 (List.ofFn (fun index : Index => index)) _ _
    (fun index _ => (retained.get index).native.lifted_sum data.positive)).trans
      (interior_word data cached)

/-- The same original reference-half fan word has its own retained leaves and the same derived root charge. -/
private theorem reference_word :
    Lifted.sum data.positive.2
      (fun index => Lifted.sum data.positive.2 (Metric.Sector.lifted data.positive)
        (retained.get index).referenceLeaves) (List.ofFn (fun index : Index => index)) =
      Lifted.fullTurn data.positive.2 :=
  (Lifted.sum_congr data.positive.2 (List.ofFn (fun index : Index => index)) _ _
    (fun index _ => (retained.get index).reference.lifted_sum data.positive)).trans
      (interior_word data cached)

/-- The retained source common grafts preserve the same full original pole charge and all local cut carries. -/
private theorem common_source_word :
    Lifted.sum data.positive.2
      (fun index => Lifted.sum data.positive.2 (Metric.Sector.lifted data.positive)
        (retained.get index).common.source.1) (List.ofFn (fun index : Index => index)) =
      Lifted.fullTurn data.positive.2 :=
  (Lifted.sum_congr data.positive.2 (List.ofFn (fun index : Index => index)) _ _
    (fun index _ => (retained.get index).common.source.2.lifted_sum data.positive)).trans
      (interior_word data cached)

/-- The distinct target common grafts retain their own caches while deriving the same complete lifted charge. -/
private theorem common_target_word :
    Lifted.sum data.positive.2
      (fun index => Lifted.sum data.positive.2 (Metric.Sector.lifted data.positive)
        (retained.get index).common.target.1) (List.ofFn (fun index : Index => index)) =
      Lifted.fullTurn data.positive.2 :=
  (Lifted.sum_congr data.positive.2 (List.ofFn (fun index : Index => index)) _ _
    (fun index _ => (retained.get index).common.target.2.lifted_sum data.positive)).trans
      (interior_word data cached)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Pole

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.QuotientTrace

/-- The original outgoing corner ray is the same saved initial arc differential. -/
private theorem outgoing_jet (quarter : Quadrant) :
    (lefts quarter) 1 = (preparations.get quarter).differential.tangent 0 := by
  rewrite [lefts, vectorOfFn_apply, vectorOfFn_apply]
  change (velocities quarter).2.1 = _
  rewrite [velocities, vectorOfFn_apply]
  rfl

/-- The original incoming corner ray is the negative of that same retained terminal arc differential. -/
private theorem incoming_jet (quarter : Quadrant) :
    (rights quarter) 2 = -(preparations.get quarter).differential.tangent 1 := by
  rewrite [rights, vectorOfFn_apply, vectorOfFn_apply]
  change -(velocities quarter).2.2.1 = _
  rewrite [velocities, vectorOfFn_apply]
  rfl

/-- The same two retained arc jets identify their actual ambient tangent with the full nonlinear signed speed.

The target preparation, source preparation and original overlap differential
are all retained. Signed scaling also applies to the incoming corner ray;
the ambient chart first-jet law supplies the geometric equality separately
from the existing metric pullback.
-/
private theorem arc_ambient_tangent (quarter : Quadrant) (time factor : Rational) (lower : 0 ≤ time)
    {admission : Transition.expressions.Admitted (boundaries.point quarter 1 time)}
    (data : RationalMap.Differential Transition.expressions (boundaries.point quarter 1 time) admission) :
    Chart.coordinates
      (Opposite.tangent (boundaries.point (Quadrant.reflected quarter) 1 (Circle.reverseQuarter time)) 0)
      (Opposite.tangent (boundaries.point (Quadrant.reflected quarter) 1 (Circle.reverseQuarter time)) 1)
      (Point.Vector.scale factor
        (let target := (preparations.get (Quadrant.reflected quarter)).differential.tangent
          (Circle.reverseQuarter time) * (⟨-2 / (1 + time) ^ 2, 0⟩ : Canonical)
        (⟨target.re, target.im⟩ : Point Rational))) =
      Stereographic.pushforward (boundaries.point quarter 1 time)
        (Point.Vector.scale factor
          ⟨((preparations.get quarter).differential.tangent time).re,
            ((preparations.get quarter).differential.tangent time).im⟩) := by
  have original := Transition.tangent_chain data (boundaries.arc_overlap quarter time)
    (Point.Vector.scale factor
      ⟨((preparations.get quarter).differential.tangent time).re,
        ((preparations.get quarter).differential.tangent time).im⟩)
  have image := data.image_eq.trans (boundaries.arc_transition quarter time lower)
  have jets := boundaries.arc_transition_tangent preparations quarter time data lower
  have scaled := (Point.Vector.transform_scale data.jacobian factor _).trans
    (congrArg (Point.Vector.scale factor) jets)
  rewrite [scaled, image] at original
  exact original

/-- The actual outgoing equatorial germ uses its same original arc preparation and true initial speed. -/
private theorem initial_ambient_tangent (quarter : Quadrant)
    {admission : Transition.expressions.Admitted (boundaries.point quarter 1 0)}
    (data : RationalMap.Differential Transition.expressions (boundaries.point quarter 1 0) admission) :
    Chart.coordinates (Opposite.tangent (boundaries.point (Quadrant.reflected quarter) 1 1) 0)
      (Opposite.tangent (boundaries.point (Quadrant.reflected quarter) 1 1) 1)
      (let target := (preparations.get (Quadrant.reflected quarter)).differential.tangent 1 *
        (⟨-2, 0⟩ : Canonical)
      (⟨target.re, target.im⟩ : Point Rational)) =
      Stereographic.pushforward (boundaries.point quarter 1 0)
        ⟨((lefts quarter) 1).re, ((lefts quarter) 1).im⟩ := by
  rewrite [outgoing_jet]
  have original := arc_ambient_tangent quarter 0 1 (by decide) data
  rewrite [Circle.reverseQuarter_endpoints.1] at original
  have speed : (-2 / (1 + (0 : Rational)) ^ 2 : Rational) = -2 := by decide
  rewrite [speed, Point.Vector.scale_one, Point.Vector.scale_one] at original
  exact original

/-- The incoming negative arc germ keeps the original final speed and its genuine opposite half-speed target. -/
private theorem terminal_ambient_tangent (quarter : Quadrant)
    {admission : Transition.expressions.Admitted (boundaries.point quarter 1 1)}
    (data : RationalMap.Differential Transition.expressions (boundaries.point quarter 1 1) admission) :
    Chart.coordinates (Opposite.tangent (boundaries.point (Quadrant.reflected quarter) 1 0) 0)
      (Opposite.tangent (boundaries.point (Quadrant.reflected quarter) 1 0) 1)
      (Point.Vector.scale (-1)
        (let target := (preparations.get (Quadrant.reflected quarter)).differential.tangent 0 *
          (⟨-1 / 2, 0⟩ : Canonical)
        (⟨target.re, target.im⟩ : Point Rational))) =
      Stereographic.pushforward (boundaries.point quarter 1 1)
        ⟨((rights quarter) 2).re, ((rights quarter) 2).im⟩ := by
  have original := arc_ambient_tangent quarter 1 (-1) (by decide) data
  rewrite [Circle.reverseQuarter_endpoints.2] at original
  have speed : (-2 / (1 + (1 : Rational)) ^ 2 : Rational) = -1 / 2 := by decide
  rewrite [speed] at original
  have velocity : Point.Vector.scale (-1)
      (⟨((preparations.get quarter).differential.tangent 1).re,
        ((preparations.get quarter).differential.tangent 1).im⟩ : Point Rational) =
      ⟨((rights quarter) 2).re, ((rights quarter) 2).im⟩ := by
    rewrite [incoming_jet]
    apply Point.ext
    · rewrite [Basic.neg_re]
      change (-1 : Rational) * _ = -_
      ring1
    · rewrite [Basic.neg_im]
      change (-1 : Rational) * _ = -_
      ring1
  exact original.trans (congrArg (Stereographic.pushforward (boundaries.point quarter 1 1)) velocity)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Affine (translationPoint)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Triangles.Metric (Corner)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic

/-- Each retained equatorial axis is in the original overlap, with its actual unit squared radius. -/
public theorem axis_overlap (quarter : Quadrant) : Transition.Overlap (Quadrant.axis quarter) := by
  change 0 < Stereographic.radiusSquared.eval (Point.environment (Quadrant.axis quarter))
  rewrite [Stereographic.radiusSquared_eval, Quadrant.axis_radius]
  decide

/-- The original unit-axis metric readings retain the original coefficient and partial-bank owner. -/
public abbrev Metrics := DependentVector fun quarter : Quadrant =>
  Field.Differential Stereographic.metric (Quadrant.axis quarter)
    (Stereographic.metric_admitted (Quadrant.axis quarter))

/-- Evaluate the four genuinely missing vertex metrics once from the original retained coefficient banks. -/
@[expose] public def metricData : Metrics := .ofFn fun quarter =>
  Field.Differential.ofPoint metricPartials (Quadrant.axis quarter)
    (Stereographic.metric_admitted (Quadrant.axis quarter))

/-- The complete original vertex metric factory consumes the same saved expression owner. -/
private theorem metricData_original (quarter : Quadrant) : metricData.get quarter =
    Field.Differential.ofPoint metricPartials (Quadrant.axis quarter)
      (Stereographic.metric_admitted (Quadrant.axis quarter)) :=
  DependentVector.ofFn_get _ quarter

/-- The original overlap expression bank is retained at each actual equatorial axis. -/
public abbrev Maps := DependentVector fun quarter : Quadrant =>
  RationalMap.Differential Transition.expressions (Quadrant.axis quarter)
    (Transition.admitted (Quadrant.axis quarter) (axis_overlap quarter))

/-- Evaluate each genuinely missing original vertex overlap jet once before corner lookup. -/
@[expose] public def mapData : Maps := .ofFn fun quarter =>
  Transition.differential (Quadrant.axis quarter) (axis_overlap quarter)

/-- Each saved vertex overlap jet has its complete original factory equation. -/
private theorem mapData_original (quarter : Quadrant) : mapData.get quarter =
    Transition.differential (Quadrant.axis quarter) (axis_overlap quarter) :=
  DependentVector.ofFn_get _ quarter

/-- The reflected unit axis retains the original bounded quadrant operations. -/
public abbrev imageQuarter (quarter : Quadrant) := Quadrant.next (Quadrant.reflected quarter)

/-- The actual retained overlap image reads the reflected original unit axis. -/
private theorem image_axis (quarter : Quadrant)
    {admission : Transition.expressions.Admitted (Quadrant.axis quarter)}
    (data : RationalMap.Differential Transition.expressions (Quadrant.axis quarter) admission) :
    data.image = Quadrant.axis (imageQuarter quarter) := by
  have original := data.image_eq.trans (Transition.map_eval (Quadrant.axis quarter) (axis_overlap quarter))
  rewrite [Quadrant.axis_radius] at original
  exact original.trans ((by decide : ∀ selected : Quadrant,
    (⟨(Quadrant.axis selected).x / 1, -((Quadrant.axis selected).y / 1)⟩ : Point Rational) =
      Quadrant.axis (imageQuarter selected)) quarter)

/-- The actual source and target vertex metric caches are related by their retained positive overlap Jacobian. -/
public abbrev Isometries (metrics : Metrics) (maps : Maps) := DependentVector fun quarter : Quadrant =>
  Gram.Isometry (metrics.get quarter).form (metrics.get (imageQuarter quarter)).form
    (maps.get quarter).invertible

/-- Build each pointwise isometry once from the actual cached pullback, factor and original vertex metrics. -/
public def isometries (metrics : Metrics) (maps : Maps) : Isometries metrics maps := .ofFn fun quarter =>
  let source := metrics.get quarter
  let target := metrics.get (imageQuarter quarter)
  let data := maps.get quarter
  let pullback := target.form.pullback data.jacobian
  Gram.Isometry.ofPullback data.factor data.factor_eq (Transition.factor_positive data (axis_overlap quarter))
    pullback rfl (by
      change source.form.matrix = (target.form.pullback data.jacobian).matrix
      apply congrArg Gram.matrix
      rewrite [source.form_eq, target.form_eq, ← image_axis quarter data]
      exact Transition.metric_pullback data (axis_overlap quarter))

/-- The original nonpole corner index remains one or two in the original three-corner layout. -/
public abbrev position (selected : Fin 2) : Fin 3 := if selected.val = 0 then 1 else 2

/-- Read the original coordinate vertex of that same nonpole corner occurrence. -/
public abbrev vertexQuarter (quarter : Quadrant) (selected : Fin 2) : Quadrant :=
  if selected.val = 0 then quarter else Quadrant.next quarter

/-- The original primary and opposite occurrences retain their exact coordinate vertex indices. -/
public theorem corner_points (quarter : Quadrant) (selected : Fin 2) :
    Cells.cornerPoint ⟨Cells.primaryFace quarter, position selected⟩ =
        Quadrant.axis (vertexQuarter quarter selected) ∧
      Cells.cornerPoint ⟨Cells.oppositeFace quarter, position selected⟩ =
        Quadrant.axis (vertexQuarter quarter selected) := by
  have choices : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases choices selected with rfl | rfl
  · constructor
    · change Quadrant.axis (Cells.quadrant (Cells.primaryFace quarter)) = _
      rewrite [Cells.quadrant_primary]
      rfl
    · change Quadrant.axis (Cells.quadrant (Cells.oppositeFace quarter)) = _
      rewrite [Cells.quadrant_opposite]
      rfl
  · constructor
    · change Quadrant.axis (Quadrant.next (Cells.quadrant (Cells.primaryFace quarter))) = _
      rewrite [Cells.quadrant_primary]
      rfl
    · change Quadrant.axis (Quadrant.next (Cells.quadrant (Cells.oppositeFace quarter))) = _
      rewrite [Cells.quadrant_opposite]
      rfl

/-- The same saved actual formal left velocity is retained as a plane vector. -/
public abbrev left (quarter : Quadrant) (selected : Fin 2) : Point Rational :=
  let original := (Corners.lefts quarter) (position selected)
  ⟨original.re, original.im⟩

/-- The same saved negative incoming formal velocity is retained as a plane vector. -/
public abbrev right (quarter : Quadrant) (selected : Fin 2) : Point Rational :=
  let original := (Corners.rights quarter) (position selected)
  ⟨original.re, original.im⟩

/-- Both actual nonpole ray speeds keep their strict interior orientation. -/
public theorem oriented (quarter : Quadrant) (selected : Fin 2) :
    0 < positionDeterminant (left quarter selected) (right quarter selected) := by
  have same : positionDeterminant (left quarter selected) (right quarter selected) =
      ((Corners.lefts quarter) (position selected)).re * ((Corners.rights quarter) (position selected)).im -
        ((Corners.lefts quarter) (position selected)).im * ((Corners.rights quarter) (position selected)).re := by
    dsimp only [positionDeterminant, left, right]
    ring1
  rewrite [same]
  exact Corners.Scans.determinant quarter (position selected)

/-- The affine glyph endpoint adds the supplied actual ray to its same original base point. -/
public abbrev endpoint (base vector : Point Rational) : Point Rational :=
  ⟨base.x + vector.x, base.y + vector.y⟩

/-- The genuine curved-germ corners retain the actual vertex metric and two original formal ray caches. -/
public abbrev Germs (metrics : Metrics) := DependentVector fun quarter : Quadrant =>
  DependentVector fun selected : Fin 2 =>
    Corner (metrics.get (vertexQuarter quarter selected)).form
      (Quadrant.axis (vertexQuarter quarter selected))
      (endpoint (Quadrant.axis (vertexQuarter quarter selected)) (left quarter selected))
      (endpoint (Quadrant.axis (vertexQuarter quarter selected)) (right quarter selected))

/-- Construct only the eight missing genuine curved-germ turns, retaining their original endpoint velocities. -/
@[expose] public def germs (metrics : Metrics) : Germs metrics := .ofFn fun quarter => .ofFn fun selected =>
  Corner.ofRays (metrics.get (vertexQuarter quarter selected)).form
    (Quadrant.axis (vertexQuarter quarter selected)) (left quarter selected) (right quarter selected)
    (oriented quarter selected)

/-- Each genuine germ adopts both exact saved velocities and only computes its actual vertex-metric turn. -/
private theorem germs_fields (metrics : Metrics) (quarter : Quadrant) (selected : Fin 2) :
    (((germs metrics).get quarter).get selected).left = left quarter selected ∧
    (((germs metrics).get quarter).get selected).right = right quarter selected ∧
    (((germs metrics).get quarter).get selected).turn =
      (metrics.get (vertexQuarter quarter selected)).form.turn (left quarter selected) (right quarter selected) := by
  have row := DependentVector.ofFn_get (fun quarter => DependentVector.ofFn fun selected =>
    Corner.ofRays (metrics.get (vertexQuarter quarter selected)).form
      (Quadrant.axis (vertexQuarter quarter selected)) (left quarter selected) (right quarter selected)
      (oriented quarter selected)) quarter
  have entry := DependentVector.ofFn_get (fun selected =>
    Corner.ofRays (metrics.get (vertexQuarter quarter selected)).form
      (Quadrant.axis (vertexQuarter quarter selected)) (left quarter selected) (right quarter selected)
      (oriented quarter selected)) selected
  change (germs metrics).get quarter = _ at row
  rewrite [row, entry]
  exact Corner.ofRays_fields _ _ _ _ _

/-- The target germ is based at the genuine nonlinear chart image, with actual Jacobian-image ray endpoints. -/
public abbrev MappedGerms (metrics : Metrics) (maps : Maps) := DependentVector fun quarter : Quadrant =>
  DependentVector fun selected : Fin 2 =>
    let vertex := vertexQuarter quarter selected
    let data := maps.get vertex
    Corner (metrics.get (imageQuarter vertex)).form data.image
      (endpoint data.image (transform data.jacobian (left quarter selected)))
      (endpoint data.image (transform data.jacobian (right quarter selected)))

/-- Map the retained affine germ by the genuine vertex Jacobian and align its base with the nonlinear chart image.

Only the germ endpoints are affine Jacobian images. They are distinct from
nonlinear images of other curved-side points, and both original ray speeds
remain in the transported caches.
-/
public def mappedGerm (metrics : Metrics) (maps : Maps) (changes : Isometries metrics maps)
    (original : Germs metrics) (quarter : Quadrant) (selected : Fin 2) :
    let vertex := vertexQuarter quarter selected
    let data := maps.get vertex
    Corner (metrics.get (imageQuarter vertex)).form data.image
      (endpoint data.image (transform data.jacobian (left quarter selected)))
      (endpoint data.image (transform data.jacobian (right quarter selected))) := by
  let vertex := vertexQuarter quarter selected
  let base := Quadrant.axis vertex
  let data := maps.get vertex
  let first := left quarter selected
  let last := right quarter selected
  let moved := (((original.get quarter).get selected).transport (changes.get vertex))
  let shift : Point Rational :=
    ⟨data.image.x - (transform data.jacobian base).x, data.image.y - (transform data.jacobian base).y⟩
  let aligned := moved.translate shift
  have base_original : data.image = translationPoint shift.x shift.y (transform data.jacobian base) := by
    apply Point.ext <;> dsimp only [translationPoint, shift] <;> ring1
  have first_original : endpoint data.image (transform data.jacobian first) =
      translationPoint shift.x shift.y (transform data.jacobian (endpoint base first)) := by
    apply Point.ext <;> dsimp only [endpoint, translationPoint, shift, transform] <;> ring1
  have last_original : endpoint data.image (transform data.jacobian last) =
      translationPoint shift.x shift.y (transform data.jacobian (endpoint base last)) := by
    apply Point.ext <;> dsimp only [endpoint, translationPoint, shift, transform] <;> ring1
  exact aligned.reindex _ _ _ base_original first_original last_original

/-- Materialize each transported actual germ once, adopting the same source family and saved pointwise isometries. -/
@[expose] public def mappedGerms (metrics : Metrics) (maps : Maps) (changes : Isometries metrics maps)
    (original : Germs metrics) : MappedGerms metrics maps := .ofFn fun quarter => .ofFn fun selected =>
  mappedGerm metrics maps changes original quarter selected

/-- Each transported germ retains the exact original source ray and applies the original cached Jacobian. -/
public theorem mappedGerms_fields (metrics : Metrics) (maps : Maps) (changes : Isometries metrics maps)
    (original : Germs metrics) (quarter : Quadrant) (selected : Fin 2) :
    (((mappedGerms metrics maps changes original).get quarter).get selected).left =
        transform (maps.get (vertexQuarter quarter selected)).jacobian
          ((original.get quarter).get selected).left ∧
      (((mappedGerms metrics maps changes original).get quarter).get selected).right =
        transform (maps.get (vertexQuarter quarter selected)).jacobian
          ((original.get quarter).get selected).right ∧
      (((mappedGerms metrics maps changes original).get quarter).get selected).turn =
        (changes.get (vertexQuarter quarter selected)).parameterMap.apply
          ((original.get quarter).get selected).turn := by
  have row := DependentVector.ofFn_get (fun quarter => DependentVector.ofFn fun selected =>
    mappedGerm metrics maps changes original quarter selected) quarter
  change (mappedGerms metrics maps changes original).get quarter = _ at row
  have entry := DependentVector.ofFn_get (fun selected =>
    mappedGerm metrics maps changes original quarter selected) selected
  rewrite [row, entry]
  exact ⟨rfl, rfl, rfl⟩

/-- Retain the four actual positive overlap isometries outside all original corner readers. -/
@[expose] public def changes := isometries metricData mapData

/-- Retain the eight actual source-chart germ corners before any mapped occurrence is read. -/
@[expose] public def sourceGerms := germs metricData

/-- Retain the eight mapped germ corners using those same original metric, map, isometry and source-corner banks. -/
@[expose] public def targetGerms := mappedGerms metricData mapData changes sourceGerms

/-- The complete retained source and target factories preserve all four original parent-bank pointers. -/
private theorem original_factories :
    changes = isometries metricData mapData ∧ sourceGerms = germs metricData ∧
      targetGerms = mappedGerms metricData mapData changes sourceGerms := ⟨rfl, rfl, rfl⟩

/-- Both chart metric operands read their own actual coordinate vertices, retaining the nonlinear target image. -/
private theorem metric_points (quarter : Quadrant) (selected : Fin 2) :
    (metricData.get (vertexQuarter quarter selected)).form =
        Stereographic.metric.formAt
          (Cells.cornerPoint ⟨Cells.primaryFace quarter, position selected⟩) ∧
      (metricData.get (imageQuarter (vertexQuarter quarter selected))).form =
        Opposite.metric.formAt (mapData.get (vertexQuarter quarter selected)).image := by
  constructor
  · rewrite [(corner_points quarter selected).1]
    exact (metricData.get (vertexQuarter quarter selected)).form_eq
  · rewrite [image_axis (vertexQuarter quarter selected) (mapData.get (vertexQuarter quarter selected))]
    exact (metricData.get (imageQuarter (vertexQuarter quarter selected))).form_eq

/-- The retained genuine source germs use the same original formal velocity fields and actual pointwise metric. -/
public theorem source_fields (quarter : Quadrant) (selected : Fin 2) :
    ((sourceGerms.get quarter).get selected).left = left quarter selected ∧
      ((sourceGerms.get quarter).get selected).right = right quarter selected ∧
      ((sourceGerms.get quarter).get selected).turn =
        (metricData.get (vertexQuarter quarter selected)).form.turn (left quarter selected) (right quarter selected) :=
  germs_fields metricData quarter selected

/-- The two actual nonpole incoming and outgoing germ rays commute with the genuine ambient chart derivatives.

The source and target corners retain their own vertex metrics. This uses
the actual overlap first jets, including both original chart tangent banks;
affine glyph endpoints are not nonlinear curved-side endpoint images.
-/
private theorem ambient_rays (quarter : Quadrant) (selected : Fin 2) :
    let vertex := vertexQuarter quarter selected
    let data := mapData.get vertex
    let source := (sourceGerms.get quarter).get selected
    let target := (targetGerms.get quarter).get selected
    Chart.coordinates
        (Stereographic.Opposite.tangent data.image 0) (Stereographic.Opposite.tangent data.image 1) target.left =
      Stereographic.pushforward (Quadrant.axis vertex) source.left ∧
    Chart.coordinates
        (Stereographic.Opposite.tangent data.image 0) (Stereographic.Opposite.tangent data.image 1) target.right =
      Stereographic.pushforward (Quadrant.axis vertex) source.right := by
  dsimp only
  have fields := mappedGerms_fields metricData mapData changes sourceGerms quarter selected
  have first := fields.1
  have last := fields.2.1
  change ((targetGerms.get quarter).get selected).left = _ at first
  change ((targetGerms.get quarter).get selected).right = _ at last
  constructor
  · rewrite [first]
    exact Transition.tangent_chain (mapData.get (vertexQuarter quarter selected))
      (axis_overlap (vertexQuarter quarter selected)) ((sourceGerms.get quarter).get selected).left
  · rewrite [last]
    exact Transition.tangent_chain (mapData.get (vertexQuarter quarter selected))
      (axis_overlap (vertexQuarter quarter selected)) ((sourceGerms.get quarter).get selected).right

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator.Stars

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Point.Vector (transform scale transform_mul transform_identity)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data.List

/-- The same original nonpole slot retains its true initial-ray speed. -/
public abbrev speed (selected : Fin 2) : Rational := if selected.val = 0 then 2 else 1

/-- Read the initial source-chart sector quadrant of the same original nonpole germ. -/
private abbrev sourceQuarter (quarter : Quadrant) (selected : Fin 2) : Quadrant :=
  if selected.val = 0 then Quadrant.next quarter else Quadrant.reflected (imageQuarter quarter)

/-- Read the initial target-chart sector quadrant after the actual retained overlap jet. -/
private abbrev targetQuarter (quarter : Quadrant) (selected : Fin 2) : Quadrant :=
  if selected.val = 0 then Quadrant.reflected quarter else imageQuarter (Quadrant.next quarter)

/-- Both original formal nonpole velocities retain their actual positive axis factors. -/
private theorem source_rays (quarter : Quadrant) (selected : Fin 2) :
    ((sourceGerms.get quarter).get selected).left =
        scale (speed selected) (Quadrant.axis (sourceQuarter quarter selected)) ∧
      ((sourceGerms.get quarter).get selected).right =
        Quadrant.axis (Quadrant.next (sourceQuarter quarter selected)) := by
  have original := source_fields quarter selected
  have actual := Corners.actual_pair quarter (position selected)
  have first : left quarter selected =
      ⟨(Sector.base quarter *
          (if (position selected).val = 0 then (⟨1, 0⟩ : Canonical)
           else if (position selected).val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)).re,
        (Sector.base quarter *
          (if (position selected).val = 0 then (⟨1, 0⟩ : Canonical)
           else if (position selected).val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)).im⟩ :=
    congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) actual.1
  have last : right quarter selected =
      ⟨(Sector.base quarter *
          (if (position selected).val = 0 then (⟨0, 1⟩ : Canonical)
           else if (position selected).val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)).re,
        (Sector.base quarter *
          (if (position selected).val = 0 then (⟨0, 1⟩ : Canonical)
           else if (position selected).val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)).im⟩ :=
    congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) actual.2
  constructor
  · exact original.1.trans (first.trans ((by decide : ∀ (quarter : Quadrant) (selected : Fin 2),
      (⟨(Sector.base quarter *
          (if (position selected).val = 0 then (⟨1, 0⟩ : Canonical)
           else if (position selected).val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)).re,
        (Sector.base quarter *
          (if (position selected).val = 0 then (⟨1, 0⟩ : Canonical)
           else if (position selected).val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)).im⟩ : Point Rational) =
      scale (speed selected) (Quadrant.axis (sourceQuarter quarter selected))) quarter selected))
  · exact original.2.1.trans (last.trans ((by decide : ∀ (quarter : Quadrant) (selected : Fin 2),
      (⟨(Sector.base quarter *
          (if (position selected).val = 0 then (⟨0, 1⟩ : Canonical)
           else if (position selected).val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)).re,
        (Sector.base quarter *
          (if (position selected).val = 0 then (⟨0, 1⟩ : Canonical)
           else if (position selected).val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)).im⟩ : Point Rational) =
      Quadrant.axis (Quadrant.next (sourceQuarter quarter selected))) quarter selected))

/-- Both actual transported ray fields retain their full original speeds and their true cached Jacobian signs. -/
private theorem target_rays (quarter : Quadrant) (selected : Fin 2) :
    ((targetGerms.get quarter).get selected).left =
        scale (speed selected) (Quadrant.axis (targetQuarter quarter selected)) ∧
      ((targetGerms.get quarter).get selected).right =
        Quadrant.axis (Quadrant.next (targetQuarter quarter selected)) := by
  have fields := mappedGerms_fields metricData mapData changes sourceGerms quarter selected
  have first := fields.1
  have last := fields.2.1
  change ((targetGerms.get quarter).get selected).left = _ at first
  change ((targetGerms.get quarter).get selected).right = _ at last
  rewrite [(source_rays quarter selected).1] at first
  rewrite [(source_rays quarter selected).2] at last
  have jacobian := Transition.jacobian_cached (mapData.get (vertexQuarter quarter selected))
    (axis_overlap (vertexQuarter quarter selected))
  have firstJacobian := congrArg
    (fun matrix : Matrix Rational => transform matrix
      (scale (speed selected) (Quadrant.axis (sourceQuarter quarter selected)))) jacobian
  have lastJacobian := congrArg
    (fun matrix : Matrix Rational => transform matrix
      (Quadrant.axis (Quadrant.next (sourceQuarter quarter selected)))) jacobian
  constructor
  · exact first.trans (firstJacobian.trans ((by decide : ∀ (quarter : Quadrant) (selected : Fin 2),
      transform (let point := Quadrant.axis (vertexQuarter quarter selected)
        let radius := point.x * point.x + point.y * point.y
        (⟨(point.y * point.y - point.x * point.x) / (radius * radius),
          (-2 * point.x * point.y) / (radius * radius),
          (2 * point.x * point.y) / (radius * radius),
          (point.y * point.y - point.x * point.x) / (radius * radius)⟩ : Matrix Rational))
        (scale (speed selected) (Quadrant.axis (sourceQuarter quarter selected))) =
      scale (speed selected) (Quadrant.axis (targetQuarter quarter selected))) quarter selected))
  · exact last.trans (lastJacobian.trans ((by decide : ∀ (quarter : Quadrant) (selected : Fin 2),
      transform (let point := Quadrant.axis (vertexQuarter quarter selected)
        let radius := point.x * point.x + point.y * point.y
        (⟨(point.y * point.y - point.x * point.x) / (radius * radius),
          (-2 * point.x * point.y) / (radius * radius),
          (2 * point.x * point.y) / (radius * radius),
          (point.y * point.y - point.x * point.x) / (radius * radius)⟩ : Matrix Rational))
        (Quadrant.axis (Quadrant.next (sourceQuarter quarter selected))) =
      Quadrant.axis (Quadrant.next (targetQuarter quarter selected))) quarter selected))

/-- The same global equatorial vertex keeps its original bounded mesh label. -/
public abbrev vertex (quarter : Quadrant) : Fin 6 :=
  ⟨quarter.val + 2, Nat.add_lt_add_right quarter.isLt 2⟩

/-- The occurrence index belongs to that same retained original exhaustive vertex link. -/
public abbrev Index (quarter : Quadrant) := Fin (Octahedron.orders (vertex quarter)).corners.length

/-- Read the same original mesh corner from its retained vertex-link position. -/
public abbrev occurrence (quarter : Quadrant) (index : Index quarter) :=
  (Octahedron.orders (vertex quarter)).corners[index.val]'index.isLt

/-- Read the nonpole slot of the original three-corner occurrence without replacing its face index. -/
public abbrev slot (original : Corner Octahedron.owner) : Fin 2 := if original.position.val = 1 then 0 else 1

/-- The actual retained equator link contains only the two genuine nonpole corner positions. -/
public theorem nonpole : ∀ (quarter : Quadrant) (index : Index quarter),
    (occurrence quarter index).position = position (slot (occurrence quarter index)) := by decide

/-- Read the sector quadrant of the original occurrence in the common primary chart at its actual vertex. -/
private abbrev rayQuarter (original : Corner Octahedron.owner) :=
  if original.face.val < 4 then sourceQuarter (Cells.quadrant original.face) (slot original)
  else targetQuarter (Cells.quadrant original.face) (slot original)

/-- Read the actual first germ ray from its original primary or mapped opposite-chart corner cache. -/
@[expose] public def initial (original : Corner Octahedron.owner) : Point Rational :=
  let quarter := Cells.quadrant original.face
  if original.face.val < 4 then ((sourceGerms.get quarter).get (slot original)).left
  else ((targetGerms.get quarter).get (slot original)).left

/-- Read the actual last germ ray from the same retained chart occurrence and corner cache. -/
@[expose] public def terminal (original : Corner Octahedron.owner) : Point Rational :=
  let quarter := Cells.quadrant original.face
  if original.face.val < 4 then ((sourceGerms.get quarter).get (slot original)).right
  else ((targetGerms.get quarter).get (slot original)).right

/-- The same original nonpole occurrence keeps both derived actual common-chart bounding rays. -/
private theorem rays (original : Corner Octahedron.owner) :
    initial original = scale (speed (slot original)) (Quadrant.axis (rayQuarter original)) ∧
      terminal original = Quadrant.axis (Quadrant.next (rayQuarter original)) := by
  by_cases primary : original.face.val < 4
  · constructor
    · dsimp only [initial, rayQuarter]
      rewrite [ite_eq_left primary, ite_eq_left primary]
      exact (source_rays (Cells.quadrant original.face) (slot original)).1
    · dsimp only [terminal, rayQuarter]
      rewrite [ite_eq_left primary, ite_eq_left primary]
      exact (source_rays (Cells.quadrant original.face) (slot original)).2
  · constructor
    · dsimp only [initial, rayQuarter]
      rewrite [ite_eq_right primary, ite_eq_right primary]
      exact (target_rays (Cells.quadrant original.face) (slot original)).1
    · dsimp only [terminal, rayQuarter]
      rewrite [ite_eq_right primary, ite_eq_right primary]
      exact (target_rays (Cells.quadrant original.face) (slot original)).2

/-- Positive scaling of the retained initial ray keeps exactly the same half-open sector and terminal-axis cut. -/
private theorem speed_contains (selected : Fin 2) (first last vector : Point Rational) :
    Plane.Sector.Contains (scale (speed selected) first) last vector ↔
      Plane.Sector.Contains first last vector := by
  let factor := speed selected
  have positive : 0 < factor := (by decide : ∀ selected : Fin 2, 0 < speed selected) selected
  have actual : positionDeterminant (scale factor first) vector = positionDeterminant first vector * factor := by
    dsimp only [positionDeterminant, scale]
    ring1
  constructor
  · intro inside
    refine ⟨?_, inside.2⟩
    have bound := inside.1
    rewrite [actual] at bound
    have zero : (0 : Rational) = 0 * factor := by ring1
    exact Arithmetic.le_of_mul_le_mul_right_direct (zero ▸ bound) positive
  · intro inside
    refine ⟨?_, inside.2⟩
    rewrite [actual]
    exact Arithmetic.mul_nonneg_direct inside.1 positive.le

/-- Actual original germ membership is exactly its derived half-open unit-axis quadrant, with full speeds retained. -/
private theorem contains_iff (original : Corner Octahedron.owner) (vector : Point Rational) :
    Plane.Sector.Contains (initial original) (terminal original) vector ↔
      Plane.Sector.Contains (Quadrant.axis (rayQuarter original))
        (Quadrant.axis (Quadrant.next (rayQuarter original))) vector := by
  have actual := rays original
  rewrite [actual.1, actual.2]
  exact speed_contains (slot original) _ _ vector

/-- Every original half-open quadrant occurs in the same actual equator link's derived sector list. -/
private theorem quadrant_member (quarter selected : Quadrant) :
    selected ∈ (Octahedron.orders (vertex quarter)).corners.map rayQuarter := by
  have choices : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases choices quarter with rfl | rfl | rfl | rfl <;>
    rcases choices selected with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact List.Mem.head _
    | exact List.Mem.tail _ (List.Mem.head _)
    | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

/-- The actual common-chart sectors of each original equator link occur without duplication. -/
private theorem quadrant_nodup : ∀ quarter : Quadrant,
    ((Octahedron.orders (vertex quarter)).corners.map rayQuarter).Nodup := by decide

/-- Every nonzero common-chart tangent ray belongs to an actual retained original equator corner sector.

The chart-jet ray equations supply the sectors. The original exhaustive
link supplies its occurrence index; the half-open selector advances a
terminal axis to its genuine adjacent sector rather than resetting a cut.
-/
private theorem covers (quarter : Quadrant) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ∃ index : Index quarter,
      Plane.Sector.Contains (initial (occurrence quarter index))
        (terminal (occurrence quarter index)) vector := by
  let selected := Plane.Sector.quadrant_of_closed vector (Quadrant.select vector) nonzero
  have member := quadrant_member quarter selected.val
  rcases Map.mem_map.mp member with ⟨original, originalMember, same⟩
  rcases Membership.getElem_of_mem originalMember with ⟨position, bound, positionOriginal⟩
  let index : Index quarter := ⟨position, bound⟩
  have actual : rayQuarter (occurrence quarter index) = selected.val :=
    (congrArg rayQuarter positionOriginal).trans same
  refine ⟨index, (contains_iff (occurrence quarter index) vector).mpr ?_⟩
  rewrite [actual]
  exact selected.property

/-- Two retained original equator sectors containing one ray have the same actual common-chart quadrant. -/
private theorem quadrant_unique (quarter : Quadrant) (first last : Index quarter) (vector : Point Rational)
    (before : Plane.Sector.Contains (initial (occurrence quarter first))
      (terminal (occurrence quarter first)) vector)
    (after : Plane.Sector.Contains (initial (occurrence quarter last))
      (terminal (occurrence quarter last)) vector) :
    rayQuarter (occurrence quarter first) = rayQuarter (occurrence quarter last) :=
  Plane.Sector.quadrant_unique _ _ vector
    ((contains_iff (occurrence quarter first) vector).mp before)
    ((contains_iff (occurrence quarter last) vector).mp after)

/-- The same nonzero tangent ray determines its unique original equator-link occurrence, including axis rays. -/
private theorem unique (quarter : Quadrant) (first last : Index quarter) (vector : Point Rational)
    (before : Plane.Sector.Contains (initial (occurrence quarter first))
      (terminal (occurrence quarter first)) vector)
    (after : Plane.Sector.Contains (initial (occurrence quarter last))
      (terminal (occurrence quarter last)) vector) : first = last := by
  let values := (Octahedron.orders (vertex quarter)).corners.map rayQuarter
  have firstBound : first.val < values.length :=
    first.isLt.trans_eq (Map.length_map rayQuarter (Octahedron.orders (vertex quarter)).corners).symm
  have lastBound : last.val < values.length :=
    last.isLt.trans_eq (Map.length_map rayQuarter (Octahedron.orders (vertex quarter)).corners).symm
  have equal : values[first.val]'firstBound = values[last.val]'lastBound :=
    (Map.getElem_map rayQuarter _ _ first.isLt firstBound).trans
      ((quadrant_unique quarter first last vector before after).trans
        (Map.getElem_map rayQuarter _ _ last.isLt lastBound).symm)
  exact Fin.ext (Nodup.getElem_index_injective (quadrant_nodup quarter) firstBound lastBound equal)

/-- Each actual retained equatorial Jacobian has its true signed unit-matrix reading. -/
private theorem axis_jacobian (quarter : Quadrant) :
    (mapData.get quarter).jacobian = if quarter.val = 0 ∨ quarter.val = 2 then
      (⟨-1, 0, 0, -1⟩ : Matrix Rational) else ⟨1, 0, 0, 1⟩ := by
  have actual := Transition.jacobian_cached (mapData.get quarter) (axis_overlap quarter)
  exact actual.trans ((by decide : ∀ quarter : Quadrant,
    (let point := Quadrant.axis quarter
     let radius := point.x * point.x + point.y * point.y
     (⟨(point.y * point.y - point.x * point.x) / (radius * radius),
       (-2 * point.x * point.y) / (radius * radius),
       (2 * point.x * point.y) / (radius * radius),
       (point.y * point.y - point.x * point.x) / (radius * radius)⟩ : Matrix Rational)) =
    if quarter.val = 0 ∨ quarter.val = 2 then ⟨-1, 0, 0, -1⟩ else ⟨1, 0, 0, 1⟩) quarter)

/-- The same two original reflected-axis jet caches compose to the actual identity matrix. -/
private theorem jacobian_twice (quarter : Quadrant) :
    Matrix.mul (mapData.get (imageQuarter quarter)).jacobian (mapData.get quarter).jacobian = Matrix.identity :=
  (congrArg₂ Matrix.mul (axis_jacobian (imageQuarter quarter)) (axis_jacobian quarter)).trans
    ((by decide : ∀ quarter : Quadrant,
      Matrix.mul (if (imageQuarter quarter).val = 0 ∨ (imageQuarter quarter).val = 2 then
        (⟨-1, 0, 0, -1⟩ : Matrix Rational) else ⟨1, 0, 0, 1⟩)
        (if quarter.val = 0 ∨ quarter.val = 2 then ⟨-1, 0, 0, -1⟩ else ⟨1, 0, 0, 1⟩) =
      Matrix.identity) quarter)

/-- An actual opposite-chart tangent is read in the primary image chart through the same retained inverse jets.

This is the converse ambient chart correspondence. It is derived from the
original forward first-jet chain at the reflected axis and the actual
Jacobian product, rather than relabeling the forward chart statement.
-/
private theorem opposite_ambient (quarter : Quadrant) (velocity : Point Rational) :
    Stereographic.pushforward (mapData.get quarter).image (transform (mapData.get quarter).jacobian velocity) =
      Chart.coordinates (Opposite.tangent (Quadrant.axis quarter) 0)
        (Opposite.tangent (Quadrant.axis quarter) 1) velocity := by
  have original := Transition.tangent_chain (mapData.get (imageQuarter quarter))
    (axis_overlap (imageQuarter quarter)) (transform (mapData.get quarter).jacobian velocity)
  have image := image_axis (imageQuarter quarter) (mapData.get (imageQuarter quarter))
  have restored : imageQuarter (imageQuarter quarter) = quarter :=
    (by decide : ∀ quarter : Quadrant, imageQuarter (imageQuarter quarter) = quarter) quarter
  rewrite [restored] at image
  have jets : transform (mapData.get (imageQuarter quarter)).jacobian
      (transform (mapData.get quarter).jacobian velocity) = velocity :=
    (transform_mul _ _ velocity).symm.trans
      ((congrArg (fun matrix : Matrix Rational => transform matrix velocity) (jacobian_twice quarter)).trans
        (transform_identity velocity))
  rewrite [image, jets] at original
  exact (congrArg (fun point : Point Rational =>
    Stereographic.pushforward point (transform (mapData.get quarter).jacobian velocity))
      (image_axis quarter (mapData.get quarter))).trans original.symm

/-- The original common-chart vertex index is derived from the same actual source or inverse-chart occurrence. -/
private theorem vertex_index : ∀ (quarter : Quadrant) (index : Index quarter),
    (if (occurrence quarter index).face.val < 4 then
      vertexQuarter (Cells.quadrant (occurrence quarter index).face) (slot (occurrence quarter index))
    else imageQuarter
      (vertexQuarter (Cells.quadrant (occurrence quarter index).face) (slot (occurrence quarter index)))) = quarter :=
  by decide

/-- Each retained equatorial metric cache has its genuine unit Gram reading at that same original axis point. -/
public theorem metric_axis (quarter : Quadrant) :
    (metricData.get quarter).form = Gram.ofCoefficients 1 0 1 := by
  have denominator : 1 + (Quadrant.axis quarter).x * (Quadrant.axis quarter).x +
      (Quadrant.axis quarter).y * (Quadrant.axis quarter).y = (2 : Rational) :=
    (show 1 + (Quadrant.axis quarter).x * (Quadrant.axis quarter).x +
      (Quadrant.axis quarter).y * (Quadrant.axis quarter).y =
      1 + ((Quadrant.axis quarter).x * (Quadrant.axis quarter).x +
        (Quadrant.axis quarter).y * (Quadrant.axis quarter).y) by ring1).trans
      ((congrArg (fun radius : Rational => 1 + radius) (Quadrant.axis_radius quarter)).trans (by decide))
  rewrite [(metricData.get quarter).form_eq]
  change Gram.ofCoefficients (Stereographic.density.eval (Point.environment (Quadrant.axis quarter)))
    ((RationalFunction.constant 0).eval (Point.environment (Quadrant.axis quarter)))
    (Stereographic.density.eval (Point.environment (Quadrant.axis quarter))) = _
  rewrite [RationalFunction.eval_constant, Stereographic.density_eval, denominator]
  rfl

/-- The actual pointwise unit metric reads the two proper axis-germ coefficients with their full initial speed. -/
private theorem unit_pair (form : Gram Rational) (formOriginal : form = Gram.ofCoefficients 1 0 1)
    (quarter : Quadrant) (selected : Fin 2) (first last : Point Rational)
    (firstOriginal : first = scale (speed selected) (Quadrant.axis quarter))
    (lastOriginal : last = Quadrant.axis (Quadrant.next quarter)) :
    (form.turn first last).re = 0 ∧ (form.turn first last).im = speed selected := by
  cases formOriginal
  rewrite [firstOriginal, lastOriginal]
  exact (by decide : ∀ (quarter : Quadrant) (selected : Fin 2),
    ((Gram.ofCoefficients 1 0 1).turn
      (scale (speed selected) (Quadrant.axis quarter)) (Quadrant.axis (Quadrant.next quarter))).re = 0 ∧
    ((Gram.ofCoefficients 1 0 1).turn
      (scale (speed selected) (Quadrant.axis quarter)) (Quadrant.axis (Quadrant.next quarter))).im =
      speed selected) quarter selected

/-- The same proper cached corner has its full positive quarter lift from genuine unit-metric coefficient readings. -/
private theorem unit_lift {form : Gram Rational} {base first last : Point Rational}
    (corner : Triangles.Metric.Corner form base first last) (positive : form.Positive)
    (formOriginal : form = Gram.ofCoefficients 1 0 1) (selected : Fin 2)
    (real : corner.turn.re = 0) (imaginary : corner.turn.im = speed selected) :
    HEq (corner.lifted positive)
      (Lifted.positiveTurn (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1)) := by
  cases formOriginal
  have pair : corner.turn = (⟨0, speed selected⟩ : Pair Rational 1) := Pair.ext real imaginary
  have actual : corner.lifted positive =
      Lifted.positiveTurn (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1) := by
    apply Lifted.ext
    · apply Direction.ext
      change Direction.normalizedPair corner.turn = (Direction.imaginary : Direction 1).value
      rewrite [pair]
      exact (by decide : ∀ selected : Fin 2,
        Direction.normalizedPair (⟨0, speed selected⟩ : Pair Rational 1) =
          (Direction.imaginary : Direction 1).value) selected
    · rfl
  exact heq_of_eq actual

/-- The genuine source and mapped pointwise-metric corners retain the same full local lift as their original scan.

Both original corner caches and the original independent comparison remain
operands. The full quarter lift follows the proper affine sector and the
actual vertex metric, while absolute endpoint phases and raw corrections
remain attached to the original comparison rather than being reset.
-/
private theorem scan_meaning (quarter : Quadrant) (selected : Fin 2) :
    HEq (((sourceGerms.get quarter).get selected).lifted
        (metricData.get (vertexQuarter quarter selected)).positive)
      (((Corners.Scans.comparisons.get quarter).get (position selected)).traversal.turn) ∧
    HEq (((targetGerms.get quarter).get selected).lifted
        (metricData.get (imageQuarter (vertexQuarter quarter selected))).positive)
      (((Corners.Scans.comparisons.get quarter).get (position selected)).traversal.turn) := by
  have original := Corners.Scans.turn_value quarter (position selected)
  constructor
  · let corner := (sourceGerms.get quarter).get selected
    let data := metricData.get (vertexQuarter quarter selected)
    have pair := unit_pair data.form (metric_axis (vertexQuarter quarter selected))
      (sourceQuarter quarter selected) selected corner.left corner.right
      (source_rays quarter selected).1 (source_rays quarter selected).2
    have real :=
      (congrArg (fun value : Pair Rational data.form.determinant => value.re) corner.turn_eq).trans pair.1
    have imaginary :=
      (congrArg (fun value : Pair Rational data.form.determinant => value.im) corner.turn_eq).trans pair.2
    have actual := unit_lift corner data.positive (metric_axis (vertexQuarter quarter selected))
      selected real imaginary
    exact actual.trans (heq_of_eq original.symm)
  · let corner := (targetGerms.get quarter).get selected
    let data := metricData.get (imageQuarter (vertexQuarter quarter selected))
    have pair := unit_pair data.form (metric_axis (imageQuarter (vertexQuarter quarter selected)))
      (targetQuarter quarter selected) selected corner.left corner.right
      (target_rays quarter selected).1 (target_rays quarter selected).2
    have real :=
      (congrArg (fun value : Pair Rational data.form.determinant => value.re) corner.turn_eq).trans pair.1
    have imaginary :=
      (congrArg (fun value : Pair Rational data.form.determinant => value.im) corner.turn_eq).trans pair.2
    have actual := unit_lift corner data.positive (metric_axis (imageQuarter (vertexQuarter quarter selected)))
      selected real imaginary
    exact actual.trans (heq_of_eq original.symm)

/-- Read the original independently scanned proper curved corner at its same mesh face and position. -/
@[expose] public def reading (original : Corner Octahedron.owner) : Lifted 1 :=
  ((Corners.Scans.comparisons.get (Cells.quadrant original.face)).get original.position).traversal.turn

/-- The same ordered equator link retains four actual original corner occurrences. -/
public theorem link_length : ∀ quarter : Quadrant,
    (Octahedron.orders (vertex quarter)).corners.length = 4 := by decide

/-- The actual retained equator corner word has its independently calibrated full positive interior charge.

The original occurrence order and comparisons remain fixed. Genuine
pointwise-metric germ meanings and half-open coverage are proved above;
this positive sector fold does not assert a new closed physical scan or
identify its absolute endpoint and raw corrections.
-/
private theorem link_turn (quarter : Quadrant) :
    Lifted.sum (by decide : (0 : Rational) < 1) reading
      (Octahedron.orders (vertex quarter)).corners = Lifted.fullTurn (by decide) := by
  let turn := Lifted.positiveTurn (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1)
  have actual := Lifted.sum_congr (by decide : (0 : Rational) < 1)
    (Octahedron.orders (vertex quarter)).corners reading (fun _ => turn)
    (fun original _ => Corners.Scans.turn_value (Cells.quadrant original.face) original.position)
  have constant := Lifted.sum_constant turn (Octahedron.orders (vertex quarter)).corners
  rewrite [link_length quarter] at constant
  have calibrated : Lifted.naturalMultiple turn 4 = Lifted.fullTurn (by decide : (0 : Rational) < 1) := by
    apply Lifted.ext
    · apply Direction.ext
      apply Pair.ext <;> decide
    · decide
  exact actual.trans (constant.trans calibrated)

/-- The same original nonpole mesh occurrence retains its actual source-chart coordinate vertex. -/
public theorem source_point : ∀ (quarter : Quadrant) (index : Index quarter),
    Cells.cornerPoint (occurrence quarter index) =
      Quadrant.axis (vertexQuarter (Cells.quadrant (occurrence quarter index).face)
        (slot (occurrence quarter index))) := by decide

/-- Every actual nonpole occurrence transports its true ambient tangent through the same saved overlap jet.

Primary occurrences keep their original chart. Opposite occurrences use
the derived converse chart chain at the actual source vertex, and the
original link incidence identifies the common primary-chart point.
-/
private theorem ambient (quarter : Quadrant) (index : Index quarter) (velocity : Point Rational) :
    let original := occurrence quarter index
    Chart.coordinates (Cells.tangent original.face (Cells.cornerPoint original) 0)
      (Cells.tangent original.face (Cells.cornerPoint original) 1) velocity =
      Stereographic.pushforward (Quadrant.axis quarter)
        (if original.face.val < 4 then velocity else
          transform (mapData.get (vertexQuarter (Cells.quadrant original.face) (slot original))).jacobian
            velocity) := by
  dsimp only
  have original := vertex_index quarter index
  by_cases primary : (occurrence quarter index).face.val < 4
  · rewrite [ite_eq_left primary] at original
    have point :=
      (source_point quarter index).trans (congrArg Quadrant.axis original)
    change Chart.coordinates
      (if (occurrence quarter index).face.val < 4 then _ else _)
      (if (occurrence quarter index).face.val < 4 then _ else _) velocity = _
    rewrite [ite_eq_left primary, ite_eq_left primary, ite_eq_left primary]
    change Stereographic.pushforward (Cells.cornerPoint (occurrence quarter index)) velocity = _
    exact congrArg (fun point => Stereographic.pushforward point velocity) point
  · rewrite [ite_eq_right primary] at original
    have point := (image_axis
      (vertexQuarter (Cells.quadrant (occurrence quarter index).face) (slot (occurrence quarter index)))
      (mapData.get (vertexQuarter (Cells.quadrant (occurrence quarter index).face)
        (slot (occurrence quarter index))))).trans (congrArg Quadrant.axis original)
    change Chart.coordinates
      (if (occurrence quarter index).face.val < 4 then _ else _)
      (if (occurrence quarter index).face.val < 4 then _ else _) velocity = _
    rewrite [ite_eq_right primary, ite_eq_right primary, ite_eq_right primary]
    have actual := opposite_ambient
      (vertexQuarter (Cells.quadrant (occurrence quarter index).face) (slot (occurrence quarter index))) velocity
    have input := source_point quarter index
    exact (congrArg (fun source : Point Rational => Chart.coordinates (Opposite.tangent source 0)
      (Opposite.tangent source 1) velocity) input).trans
        (actual.symm.trans (congrArg (fun target : Point Rational => Stereographic.pushforward target
          (transform (mapData.get (vertexQuarter (Cells.quadrant (occurrence quarter index).face)
            (slot (occurrence quarter index)))).jacobian velocity)) point))

/-- Both common-chart sector rays are the first-jet images of the same genuine original source-corner vectors. -/
private theorem physical_rays (quarter : Quadrant) (index : Index quarter) :
    let original := occurrence quarter index
    let source := (sourceGerms.get (Cells.quadrant original.face)).get (slot original)
    Chart.coordinates (Cells.tangent original.face (Cells.cornerPoint original) 0)
        (Cells.tangent original.face (Cells.cornerPoint original) 1) source.left =
      Stereographic.pushforward (Quadrant.axis quarter) (initial original) ∧
    Chart.coordinates (Cells.tangent original.face (Cells.cornerPoint original) 0)
        (Cells.tangent original.face (Cells.cornerPoint original) 1) source.right =
      Stereographic.pushforward (Quadrant.axis quarter) (terminal original) := by
  dsimp only
  have first := ambient quarter index
    ((sourceGerms.get (Cells.quadrant (occurrence quarter index).face)).get
      (slot (occurrence quarter index))).left
  have last := ambient quarter index
    ((sourceGerms.get (Cells.quadrant (occurrence quarter index).face)).get
      (slot (occurrence quarter index))).right
  dsimp only at first last
  by_cases primary : (occurrence quarter index).face.val < 4
  · rewrite [ite_eq_left primary] at first last
    constructor
    · exact first.trans (congrArg (Stereographic.pushforward (Quadrant.axis quarter))
        (show ((sourceGerms.get (Cells.quadrant (occurrence quarter index).face)).get
          (slot (occurrence quarter index))).left = initial (occurrence quarter index) by
          dsimp only [initial]; rewrite [ite_eq_left primary]; rfl))
    · exact last.trans (congrArg (Stereographic.pushforward (Quadrant.axis quarter))
        (show ((sourceGerms.get (Cells.quadrant (occurrence quarter index).face)).get
          (slot (occurrence quarter index))).right = terminal (occurrence quarter index) by
          dsimp only [terminal]; rewrite [ite_eq_left primary]; rfl))
  · rewrite [ite_eq_right primary] at first last
    have fields := mappedGerms_fields metricData mapData changes sourceGerms
      (Cells.quadrant (occurrence quarter index).face) (slot (occurrence quarter index))
    have firstRay := fields.1
    have lastRay := fields.2.1
    change ((targetGerms.get (Cells.quadrant (occurrence quarter index).face)).get
      (slot (occurrence quarter index))).left = _ at firstRay
    change ((targetGerms.get (Cells.quadrant (occurrence quarter index).face)).get
      (slot (occurrence quarter index))).right = _ at lastRay
    constructor
    · exact first.trans (congrArg (Stereographic.pushforward (Quadrant.axis quarter))
        (firstRay.symm.trans (show
          ((targetGerms.get (Cells.quadrant (occurrence quarter index).face)).get
            (slot (occurrence quarter index))).left = initial (occurrence quarter index) by
              dsimp only [initial]; rewrite [ite_eq_right primary]; rfl)))
    · exact last.trans (congrArg (Stereographic.pushforward (Quadrant.axis quarter))
        (lastRay.symm.trans (show
          ((targetGerms.get (Cells.quadrant (occurrence quarter index).face)).get
            (slot (occurrence quarter index))).right = terminal (occurrence quarter index) by
              dsimp only [terminal]; rewrite [ite_eq_right primary]; rfl)))

/-- Materialize source glyph points from the same already-cached ray vectors, retaining the original corner fields. -/
public def sourceSector (quarter : Quadrant) (selected : Fin 2) :
    Triangles.Metric.Sector (metricData.get (vertexQuarter quarter selected)).form :=
  let original := (sourceGerms.get quarter).get selected
  let base := Quadrant.axis (vertexQuarter quarter selected)
  let first := endpoint base original.left
  let last := endpoint base original.right
  let adopted := original.reindex base first last rfl
    (congrArg (endpoint base) (source_fields quarter selected).1)
    (congrArg (endpoint base) (source_fields quarter selected).2.1)
  Triangles.Metric.Sector.ofCorner adopted

/-- Materialize target glyph points from the same cached mapped vectors.

The actual retained Jacobian action is not computed again. -/
public def targetSector (quarter : Quadrant) (selected : Fin 2) :
    Triangles.Metric.Sector (metricData.get (imageQuarter (vertexQuarter quarter selected))).form := by
  let original := (targetGerms.get quarter).get selected
  let data := mapData.get (vertexQuarter quarter selected)
  have fields := mappedGerms_fields metricData mapData changes sourceGerms quarter selected
  have first := fields.1.trans (congrArg (transform data.jacobian) (source_fields quarter selected).1)
  have last := fields.2.1.trans (congrArg (transform data.jacobian) (source_fields quarter selected).2.1)
  change original.left = _ at first
  change original.right = _ at last
  let adopted := original.reindex data.image (endpoint data.image original.left)
    (endpoint data.image original.right) rfl
      (congrArg (endpoint data.image) first) (congrArg (endpoint data.image) last)
  exact Triangles.Metric.Sector.ofCorner adopted

/-- The source glyph view retains both exact original ray vectors and the same complete local lifted turn. -/
private theorem sourceSector_fields (quarter : Quadrant) (selected : Fin 2) :
    (sourceSector quarter selected).corner.left = ((sourceGerms.get quarter).get selected).left ∧
      (sourceSector quarter selected).corner.right = ((sourceGerms.get quarter).get selected).right ∧
      (sourceSector quarter selected).lifted (metricData.get (vertexQuarter quarter selected)).positive =
        ((sourceGerms.get quarter).get selected).lifted
          (metricData.get (vertexQuarter quarter selected)).positive := ⟨rfl, rfl, rfl⟩

/-- The target glyph view retains both exact original mapped vectors and its same complete local lifted turn. -/
private theorem targetSector_fields (quarter : Quadrant) (selected : Fin 2) :
    (targetSector quarter selected).corner.left = ((targetGerms.get quarter).get selected).left ∧
      (targetSector quarter selected).corner.right = ((targetGerms.get quarter).get selected).right ∧
      (targetSector quarter selected).lifted
          (metricData.get (imageQuarter (vertexQuarter quarter selected))).positive =
        ((targetGerms.get quarter).get selected).lifted
          (metricData.get (imageQuarter (vertexQuarter quarter selected))).positive := ⟨rfl, rfl, rfl⟩

/-- Adopt the actual source or mapped corner in the same original vertex metric through its derived index equality. -/
public def sectorEntry (quarter : Quadrant) (index : Index quarter) :
    Triangles.Metric.Sector (metricData.get quarter).form :=
  if primary : (occurrence quarter index).face.val < 4 then
    let same := (show vertexQuarter (Cells.quadrant (occurrence quarter index).face)
        (slot (occurrence quarter index)) = quarter from by
      have original := vertex_index quarter index
      rewrite [ite_eq_left primary] at original
      exact original)
    Eq.mp (congrArg (fun selected : Quadrant =>
      Triangles.Metric.Sector (metricData.get selected).form) same)
      (sourceSector (Cells.quadrant (occurrence quarter index).face) (slot (occurrence quarter index)))
  else
    let same := (show imageQuarter (vertexQuarter (Cells.quadrant (occurrence quarter index).face)
        (slot (occurrence quarter index))) = quarter from by
      have original := vertex_index quarter index
      rewrite [ite_eq_right primary] at original
      exact original)
    Eq.mp (congrArg (fun selected : Quadrant =>
      Triangles.Metric.Sector (metricData.get selected).form) same)
      (targetSector (Cells.quadrant (occurrence quarter index).face) (slot (occurrence quarter index)))

/-- Store the sixteen actual sector views once in their original vertex and chronological link indices. -/
@[expose] public def sectors : DependentVector fun quarter : Quadrant =>
    DependentVector fun _ : Index quarter =>
      Triangles.Metric.Sector (metricData.get quarter).form :=
  .ofFn fun quarter => .ofFn fun index => sectorEntry quarter index

/-- Every retained vertex-sector view is the exact original occurrence adopter, without any turn or jet factory. -/
private theorem sectors_original (quarter : Quadrant) (index : Index quarter) :
    (sectors.get quarter).get index = sectorEntry quarter index := by
  have row := DependentVector.ofFn_get
    (fun quarter => DependentVector.ofFn fun index => sectorEntry quarter index) quarter
  change sectors.get quarter = _ at row
  rewrite [row]
  exact DependentVector.ofFn_get _ index

/-- Reindexing the same saved pointwise metric retains its sector vectors and full cached-corner lift. -/
private theorem sector_cast (first last : Quadrant) (same : first = last)
    (value : Triangles.Metric.Sector (metricData.get first).form) :
    (Eq.mp (congrArg (fun selected : Quadrant =>
      Triangles.Metric.Sector (metricData.get selected).form) same) value).corner.left =
        value.corner.left ∧
    (Eq.mp (congrArg (fun selected : Quadrant =>
      Triangles.Metric.Sector (metricData.get selected).form) same) value).corner.right =
        value.corner.right ∧
    HEq (Eq.mp (congrArg (fun selected : Quadrant =>
      Triangles.Metric.Sector (metricData.get selected).form) same) value) value ∧
    HEq ((Eq.mp (congrArg (fun selected : Quadrant =>
      Triangles.Metric.Sector (metricData.get selected).form) same) value).lifted
        (metricData.get last).positive) (value.lifted (metricData.get first).positive) := by
  cases same
  exact ⟨rfl, rfl, HEq.rfl, HEq.rfl⟩

/-- The actual retained common-metric sector has the same complete lift as its original independently scanned corner. -/
public theorem sector_meaning (quarter : Quadrant) (index : Index quarter) :
    HEq (((sectors.get quarter).get index).lifted (metricData.get quarter).positive)
      (reading (occurrence quarter index)) := by
  rewrite [sectors_original]
  have side := nonpole quarter index
  have scans := scan_meaning (Cells.quadrant (occurrence quarter index).face) (slot (occurrence quarter index))
  have sameReading : reading (occurrence quarter index) =
      ((Corners.Scans.comparisons.get (Cells.quadrant (occurrence quarter index).face)).get
        (position (slot (occurrence quarter index)))).traversal.turn := by
    change ((Corners.Scans.comparisons.get (Cells.quadrant (occurrence quarter index).face)).get
      (occurrence quarter index).position).traversal.turn = _
    exact congrArg (fun position =>
      ((Corners.Scans.comparisons.get (Cells.quadrant (occurrence quarter index).face)).get
        position).traversal.turn) side
  by_cases primary : (occurrence quarter index).face.val < 4
  · dsimp only [sectorEntry]
    rewrite [dite_eq_left primary]
    have same := vertex_index quarter index
    rewrite [ite_eq_left primary] at same
    have retained := sector_cast _ _ same
      (sourceSector (Cells.quadrant (occurrence quarter index).face) (slot (occurrence quarter index)))
    exact retained.2.2.2.trans ((heq_of_eq (sourceSector_fields _ _).2.2).trans
      (scans.1.trans (heq_of_eq sameReading.symm)))
  · dsimp only [sectorEntry]
    rewrite [dite_eq_right primary]
    have same := vertex_index quarter index
    rewrite [ite_eq_right primary] at same
    have retained := sector_cast _ _ same
      (targetSector (Cells.quadrant (occurrence quarter index).face) (slot (occurrence quarter index)))
    exact retained.2.2.2.trans ((heq_of_eq (targetSector_fields _ _).2.2).trans
      (scans.2.trans (heq_of_eq sameReading.symm)))

/-- The actual ordered sector word in its own retained vertex metric has the independently derived full-turn charge. -/
private theorem sector_word (quarter : Quadrant) :
    Lifted.sum (metricData.get quarter).positive.2
      (fun index : Index quarter => ((sectors.get quarter).get index).lifted (metricData.get quarter).positive)
      (List.ofFn (fun index : Index quarter => index)) = Lifted.fullTurn (metricData.get quarter).positive.2 := by
  have parameter : (1 : Rational) = (metricData.get quarter).form.determinant := by
    rewrite [metric_axis]
    rfl
  have actual := Lifted.sum_heq parameter (by decide : (0 : Rational) < 1)
    (metricData.get quarter).positive.2 (List.ofFn (fun index : Index quarter => index))
    (fun index => ((sectors.get quarter).get index).lifted (metricData.get quarter).positive)
    (fun index => reading (occurrence quarter index)) (fun index _ => sector_meaning quarter index)
  have original := Lifted.sum_getElem (by decide : (0 : Rational) < 1) reading
    (Octahedron.orders (vertex quarter)).corners
  have scanned := original.trans (link_turn quarter)
  have same (source target : Rational) (sameParameter : source = target)
      (sourcePositive : 0 < source) (targetPositive : 0 < target) :
      HEq (Lifted.fullTurn sourcePositive) (Lifted.fullTurn targetPositive) := by
    cases sameParameter
    rfl
  exact eq_of_heq (actual.trans ((heq_of_eq scanned).trans
    (same 1 _ parameter (by decide) (metricData.get quarter).positive.2)))

section
attribute [local irreducible] metricData Octahedron.orders

/-- The retained sector views preserve their complete original corner parents and both actual common-chart rays. -/
public theorem sector_fields (quarter : Quadrant) (index : Index quarter) :
    ((sectors.get quarter).get index).corner.left = initial (occurrence quarter index) ∧
      ((sectors.get quarter).get index).corner.right = terminal (occurrence quarter index) ∧
      (if (occurrence quarter index).face.val < 4 then
        HEq ((sectors.get quarter).get index)
          (sourceSector (Cells.quadrant (occurrence quarter index).face) (slot (occurrence quarter index)))
      else HEq ((sectors.get quarter).get index)
          (targetSector (Cells.quadrant (occurrence quarter index).face) (slot (occurrence quarter index)))) := by
  rewrite [sectors_original]
  let faceQuarter := Cells.quadrant (occurrence quarter index).face
  let faceSlot := slot (occurrence quarter index)
  by_cases primary : (occurrence quarter index).face.val < 4
  · dsimp only [sectorEntry]
    rewrite [dite_eq_left primary, ite_eq_left primary]
    have same := vertex_index quarter index
    rewrite [ite_eq_left primary] at same
    have retained := sector_cast _ _ same (sourceSector faceQuarter faceSlot)
    refine ⟨?_, ?_, retained.2.2.1⟩
    · dsimp only [initial]
      rewrite [ite_eq_left primary]
      exact retained.1.trans (sourceSector_fields faceQuarter faceSlot).1
    · dsimp only [terminal]
      rewrite [ite_eq_left primary]
      exact retained.2.1.trans (sourceSector_fields faceQuarter faceSlot).2.1
  · dsimp only [sectorEntry]
    rewrite [dite_eq_right primary, ite_eq_right primary]
    have same := vertex_index quarter index
    rewrite [ite_eq_right primary] at same
    have retained := sector_cast _ _ same (targetSector faceQuarter faceSlot)
    refine ⟨?_, ?_, retained.2.2.1⟩
    · dsimp only [initial]
      rewrite [ite_eq_right primary]
      exact retained.1.trans (targetSector_fields faceQuarter faceSlot).1
    · dsimp only [terminal]
      rewrite [ite_eq_right primary]
      exact retained.2.1.trans (targetSector_fields faceQuarter faceSlot).2.1

end

/-- The actual retained sector family exhausts every nonzero original vertex tangent ray. -/
public theorem sectors_cover (quarter : Quadrant) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ∃ index : Index quarter, ((sectors.get quarter).get index).Contains vector := by
  rcases covers quarter vector nonzero with ⟨index, inside⟩
  refine ⟨index, ?_⟩
  change Plane.Sector.Contains ((sectors.get quarter).get index).corner.left
    ((sectors.get quarter).get index).corner.right vector
  rewrite [(sector_fields quarter index).1, (sector_fields quarter index).2.1]
  exact inside

/-- Half-open membership determines a unique actual retained sector at the same original vertex-link index. -/
public theorem sectors_unique (quarter : Quadrant) (first last : Index quarter) (vector : Point Rational)
    (before : ((sectors.get quarter).get first).Contains vector)
    (after : ((sectors.get quarter).get last).Contains vector) : first = last := by
  change Plane.Sector.Contains ((sectors.get quarter).get first).corner.left
    ((sectors.get quarter).get first).corner.right vector at before
  change Plane.Sector.Contains ((sectors.get quarter).get last).corner.left
    ((sectors.get quarter).get last).corner.right vector at after
  rewrite [(sector_fields quarter first).1, (sector_fields quarter first).2.1] at before
  rewrite [(sector_fields quarter last).1, (sector_fields quarter last).2.1] at after
  exact unique quarter first last vector before after

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator.Stars

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Gates

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

/-- The native disk gate keeps the original squared-radius function and its actual inward sign. -/
private def gate : RationalMap :=
  ⟨RationalFunction.sub (RationalFunction.constant 1) radiusSquared, RationalFunction.constant 0⟩

/-- An original first-bank cache retains its actual map and genuine derivative equations. -/
public abbrev Partials (map : RationalMap) :=
  { bank : RationalMap.FirstDerivatives // RationalMap.FirstDerivatives.Equations map bank }

/-- The same actual disk-gate first bank is retained once outside every arc reader. -/
private def gatePartials : Partials gate :=
  ⟨RationalMap.FirstDerivatives.ofMap gate, RationalMap.FirstDerivatives.ofMap_equations gate⟩

/-- Each actual arc keeps its shared composition cache and two separate original first-bank owners. -/
private abbrev Entry (quarter : Quadrant) :=
  Σ composed : Prepared.Composition (preparations.get quarter) gate,
    Partials composed.coordinates.val × Partials composed.actual.1

namespace Entry

/-- Read the same original prepared composition cache. -/
private abbrev composition {quarter : Quadrant} (value : Entry quarter) := value.1

/-- Read the same retained source-coordinate first bank. -/
private abbrev sourceFirst {quarter : Quadrant} (value : Entry quarter) := value.2.1

/-- Read the same retained target-coordinate first bank. -/
private abbrev targetFirst {quarter : Quadrant} (value : Entry quarter) := value.2.2

end Entry

/-- Adopt an already supplied shared composition and both original first caches without rerunning any factory. -/
private def ofComposition (quarter : Quadrant) (composed : Prepared.Composition (preparations.get quarter) gate)
    (sourceFirst : Partials composed.coordinates.val) (targetFirst : Partials composed.actual.1) : Entry quarter :=
  ⟨composed, sourceFirst, targetFirst⟩

/-- The actual arc view retains every supplied shared composition and first-bank field exactly. -/
private theorem ofComposition_original (quarter : Quadrant)
    (composed : Prepared.Composition (preparations.get quarter) gate)
    (sourceFirst : Partials composed.coordinates.val) (targetFirst : Partials composed.actual.1) :
    ofComposition quarter composed sourceFirst targetFirst = ⟨composed, sourceFirst, targetFirst⟩ := by
  rfl

/-- Construct only the genuinely missing gate image and first caches for the same old saved arc preparation.

The shared original-owner constructor retains the nonlinear guarded target.
The original preparation and its Differential remain unchanged operands;
no second source Horizontal or source Differential is constructed.
-/
private def prepare (quarter : Quadrant) : Entry quarter :=
  let composed := Prepared.Composition.prepare (preparations.get quarter) gate
  let sourceFirst : Partials composed.coordinates.val :=
    ⟨RationalMap.FirstDerivatives.ofMap composed.coordinates.val,
      RationalMap.FirstDerivatives.ofMap_equations composed.coordinates.val⟩
  let targetFirst : Partials composed.actual.1 :=
    ⟨RationalMap.FirstDerivatives.ofMap composed.actual.1,
      RationalMap.FirstDerivatives.ofMap_equations composed.actual.1⟩
  ofComposition quarter composed sourceFirst targetFirst

/-- The true original arc domain gives the same retained gate map its actual plane-domain evidence. -/
private theorem gate_defined (point : Point Rational) : gate.Defined point :=
  ⟨RationalFunction.defined_sub _ _ _ (RationalFunction.defined_constant _ _) (radiusSquared_defined point),
    RationalFunction.defined_constant _ _⟩

/-- The genuine curved whole-arc radius identity makes its native disk gate zero at the same original point. -/
private theorem gate_zero (quarter : Quadrant) (time : Rational) :
    Point.environment (gate.eval (boundaries.point quarter 1 time)) 0 = 0 := by
  change (RationalFunction.sub (RationalFunction.constant 1) radiusSquared).eval
    (Point.environment (boundaries.point quarter 1 time)) = 0
  rewrite [RationalFunction.eval_sub _ _ _ (RationalFunction.defined_constant _ _)
    (radiusSquared_defined _), RationalFunction.eval_constant, boundaries.arc_radius]
  decide

/-- The retained native disk-gate first jet annihilates the same old saved arc tangent, including both closed endpoints.

Actual original arc domains and its whole radius equation discharge the
shared finite-interval law. The target quotient/Differential and all three
first banks remain distinct retained operands. No affine-ray cache, endpoint
agreement, desired sector charge or source/period premise substitutes for
this curved identity.
-/
private theorem arc_annihilates {quarter : Quadrant} (value : Entry quarter) (time : Rational) :
    ((gatePartials.val.get 0).get 0).eval (Point.environment (boundaries.point quarter 1 time)) *
        ((preparations.get quarter).differential.tangent time).re +
      ((gatePartials.val.get 1).get 0).eval (Point.environment (boundaries.point quarter 1 time)) *
        ((preparations.get quarter).differential.tangent time).im = 0 := by
  exact (Entry.composition value).gate_annihilates_of_interval gatePartials.val gatePartials.property
    (Entry.sourceFirst value).val (Entry.sourceFirst value).property
    (Entry.targetFirst value).val (Entry.targetFirst value).property 0 0 1 0 (by decide)
    (fun input _ _ => ⟨boundaries.defined quarter 1 input, gate_defined _⟩)
    (fun input _ _ => gate_zero quarter input) time (boundaries.defined quarter 1 time) (gate_defined _)

/-- One actual quadrant-zero arc retains only the genuinely missing composition and first-bank caches once. -/
private def retained : Entry 0 := prepare 0

/-- The actual bounded entry remains the same original preparation's complete cache construction. -/
private theorem retained_original : retained = prepare 0 := by
  rfl

/-- The actual bounded source-coordinate map retains the same old arc preparation factory index. -/
private theorem retained_coordinates :
    (Entry.composition retained).coordinates.val = (preparations.get 0).rationalMap 0 :=
  (Entry.composition retained).coordinates.property

/-- The genuine retained first arc consumes the original Differential annihilation at every actual parameter. -/
private theorem retained_arc_annihilates (time : Rational) :
    ((gatePartials.val.get 0).get 0).eval (Point.environment (boundaries.point 0 1 time)) *
        ((preparations.get 0).differential.tangent time).re +
      ((gatePartials.val.get 1).get 0).eval (Point.environment (boundaries.point 0 1 time)) *
        ((preparations.get 0).differential.tangent time).im = 0 := arc_annihilates retained time

/-- The actual first-arc target keeps its true guarded denominator on the same original whole source domain. -/
private theorem retained_target_defined (time : Rational) :
    (Entry.composition retained).target.curve.denominatorAt time ≠ 0 :=
  (Entry.composition retained).defined time (boundaries.defined 0 1 time) (gate_defined _)

/-- The actual bounded target quotient reads its same zero disk-gate value, not a manifold point or angular path. -/
private theorem retained_target_point (time : Rational) :
    (Entry.composition retained).target.curve.point time = 0 := by
  have reading := (Entry.composition retained).target.point time
    ((Entry.composition retained).result_defined time (boundaries.defined 0 1 time) (gate_defined _))
  rewrite [(Entry.composition retained).result_eval time (boundaries.defined 0 1 time) (gate_defined _)] at reading
  apply reading.trans
  apply Canonical.ext
  · exact gate_zero 0 time
  · exact RationalFunction.eval_constant _ _

/-- Both closed endpoint contractions use the same retained source and target caches. -/
private theorem retained_endpoints :
    (((gatePartials.val.get 0).get 0).eval (Point.environment (boundaries.point 0 1 0)) *
          ((preparations.get 0).differential.tangent 0).re +
        ((gatePartials.val.get 1).get 0).eval (Point.environment (boundaries.point 0 1 0)) *
          ((preparations.get 0).differential.tangent 0).im = 0) ∧
      (((gatePartials.val.get 0).get 0).eval (Point.environment (boundaries.point 0 1 1)) *
          ((preparations.get 0).differential.tangent 1).re +
        ((gatePartials.val.get 1).get 0).eval (Point.environment (boundaries.point 0 1 1)) *
          ((preparations.get 0).differential.tangent 1).im = 0) :=
  ⟨retained_arc_annihilates 0, retained_arc_annihilates 1⟩

end

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Space.Sphere.Stereographic

/-- The four original curved arcs adopt the retained first entry and construct only the three missing gate images. -/
private def arcEntries : DependentVector Entry :=
  .cons retained (.cons (prepare 1) (.cons (prepare 2) (.cons (prepare 3) .nil)))

/-- The complete stored arc family keeps the original first cache and its three distinct missing constructors. -/
private theorem arcEntries_original : arcEntries =
    .cons retained (.cons (prepare 1) (.cons (prepare 2) (.cons (prepare 3) .nil))) := by
  rfl

/-- Reading the first arc consumes the complete previously retained cache without recomputation. -/
private theorem arcEntries_first : arcEntries.get 0 = retained := by
  rfl

/-- Each actual original curved arc uses its own stored composition and original prepared Differential. -/
private theorem arcs_annihilate (quarter : Quadrant) (time : Rational) :
    ((gatePartials.val.get 0).get 0).eval (Point.environment (boundaries.point quarter 1 time)) *
        ((preparations.get quarter).differential.tangent time).re +
      ((gatePartials.val.get 1).get 0).eval (Point.environment (boundaries.point quarter 1 time)) *
        ((preparations.get quarter).differential.tangent time).im = 0 :=
  arc_annihilates (arcEntries.get quarter) time

/-- The same stored native inward gate first bank reads minus twice each original coordinate. -/
private theorem gate_first (point : Point Rational) (direction : Fin 2) :
    ((gatePartials.val.get direction).get 0).eval (Point.environment point) =
      -(2 * Point.environment point direction) := by
  rewrite [gatePartials.property direction 0]
  change ((RationalFunction.sub (RationalFunction.constant 1) radiusSquared).derivative direction).eval
    (Point.environment point) = _
  rewrite [RationalFunction.derivative_eval_sub _ _ _ _ (RationalFunction.defined_constant _ _)
    (radiusSquared_defined point), RationalFunction.derivative_eval_constant, radiusSquared_derivative]
  ring1

/-- The real native disk gate and actual curved preparation derive whole-arc radial orthogonality. -/
private theorem arc_normal (quarter : Quadrant) (time : Rational) :
    (boundaries.point quarter 1 time).x * ((preparations.get quarter).differential.tangent time).re +
      (boundaries.point quarter 1 time).y * ((preparations.get quarter).differential.tangent time).im = 0 := by
  have actual := arcs_annihilate quarter time
  rewrite [gate_first, gate_first] at actual
  change -(2 * (boundaries.point quarter 1 time).x) * _ +
    -(2 * (boundaries.point quarter 1 time).y) * _ = 0 at actual
  have scaled := congrArg (fun value : Rational => (-((1 : Rational) / 2)) * value) actual
  have recover (x y a b : Rational) :
      (-((1 : Rational) / 2)) * (-(2 * x) * a + -(2 * y) * b) = x * a + y * b := by
    calc
      _ = ((1 : Rational) / 2 * 2) * (x * a + y * b) := by ring1
      _ = _ := by rewrite [(by decide : (1 : Rational) / 2 * 2 = 1)]; ring1
  exact (recover _ _ _ _).symm.trans (scaled.trans (by ring1))

/-- Both genuine arc endpoint normals annihilate the original supplied formal endpoint tangents. -/
private theorem arc_endpoint_normals (quarter : Quadrant) :
    Cells.Equator.radial quarter
        (⟨((preparations.get quarter).differential.tangent 0).re,
          ((preparations.get quarter).differential.tangent 0).im⟩ : Point Rational) = 0 ∧
      Cells.Equator.radial (Quadrant.next quarter)
        (⟨((preparations.get quarter).differential.tangent 1).re,
          ((preparations.get quarter).differential.tangent 1).im⟩ : Point Rational) = 0 := by
  have first := arc_normal quarter 0
  have last := arc_normal quarter 1
  rewrite [(boundaries.arc_endpoints quarter).1] at first
  rewrite [(boundaries.arc_endpoints quarter).2] at last
  rewrite [Cells.Equator.radial_original, Cells.Equator.radial_original]
  exact ⟨first, last⟩

/-- The original outward meridian is constant in its true linear transverse gate. -/
private theorem meridian_out_gate (quarter : Quadrant) (time : Rational) :
    Cells.Equator.across quarter (boundaries.point quarter 0 time) = 0 := by
  rewrite [boundaries.radial_out_point, Cells.Equator.across_original]
  dsimp only [Point.Vector.scale]
  ring1

/-- The original returning meridian is constant in the corresponding terminal-axis transverse gate. -/
private theorem meridian_in_gate (quarter : Quadrant) (time : Rational) :
    Cells.Equator.across (Quadrant.next quarter) (boundaries.point quarter 2 time) = 0 := by
  rewrite [boundaries.radial_in_point, Cells.Equator.across_original]
  dsimp only [Point.Vector.scale]
  ring1

/-- The same saved outward and returning meridian Differentials annihilate their actual linear gate covectors. -/
private theorem meridian_tangents (quarter : Quadrant) (time : Rational) :
    Cells.Equator.across quarter
        (⟨((Corners.radials.get quarter).1.tangent time).re,
          ((Corners.radials.get quarter).1.tangent time).im⟩ : Point Rational) = 0 ∧
      Cells.Equator.across (Quadrant.next quarter)
        (⟨((Corners.radials.get quarter).2.tangent time).re,
          ((Corners.radials.get quarter).2.tangent time).im⟩ : Point Rational) = 0 := by
  rewrite [boundaries.radial_out_tangent, boundaries.radial_in_tangent,
    Cells.Equator.across_original, Cells.Equator.across_original]
  constructor
  · change -(Quadrant.axis quarter).y * (Quadrant.axis quarter).x +
      (Quadrant.axis quarter).x * (Quadrant.axis quarter).y = 0
    ring1
  · change -(Quadrant.axis (Quadrant.next quarter)).y * (-(Quadrant.axis (Quadrant.next quarter)).x) +
      (Quadrant.axis (Quadrant.next quarter)).x * (-(Quadrant.axis (Quadrant.next quarter)).y) = 0
    ring1

end

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Gates
namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Each source germ reads the exact saved arc or meridian endpoint Differential with its original incoming sign. -/
public theorem source_endpoint_rays (quarter : Quadrant) :
    ((sourceGerms.get quarter).get 0).left =
        (⟨((preparations.get quarter).differential.tangent 0).re,
          ((preparations.get quarter).differential.tangent 0).im⟩ : Point Rational) ∧
      ((sourceGerms.get quarter).get 0).right =
        (⟨(-((Corners.radials.get quarter).1.tangent 1)).re,
          (-((Corners.radials.get quarter).1.tangent 1)).im⟩ : Point Rational) ∧
      ((sourceGerms.get quarter).get 1).left =
        (⟨((Corners.radials.get quarter).2.tangent 0).re,
          ((Corners.radials.get quarter).2.tangent 0).im⟩ : Point Rational) ∧
      ((sourceGerms.get quarter).get 1).right =
        (⟨(-((preparations.get quarter).differential.tangent 1)).re,
          (-((preparations.get quarter).differential.tangent 1)).im⟩ : Point Rational) := by
  constructor
  · apply (source_fields quarter 0).1.trans
    dsimp only [left, position, Corners.lefts]
    rewrite [vectorOfFn_apply, vectorOfFn_apply]
    dsimp only [Corners.velocities]
    rewrite [vectorOfFn_apply]
    rfl
  constructor
  · apply (source_fields quarter 0).2.1.trans
    dsimp only [right, position, Corners.rights]
    rewrite [vectorOfFn_apply, vectorOfFn_apply]
    dsimp only [Corners.velocities]
    rewrite [vectorOfFn_apply]
    apply congrArg (fun value : Canonical => (⟨(-value).re, (-value).im⟩ : Point Rational))
    exact (boundaries.radial_out_tangent quarter (Corners.radials.get quarter).1 0).trans
      (boundaries.radial_out_tangent quarter (Corners.radials.get quarter).1 1).symm
  constructor
  · apply (source_fields quarter 1).1.trans
    dsimp only [left, position, Corners.lefts]
    rewrite [vectorOfFn_apply, vectorOfFn_apply]
    dsimp only [Corners.velocities]
    rewrite [vectorOfFn_apply]
    rfl
  · apply (source_fields quarter 1).2.1.trans
    dsimp only [right, position, Corners.rights]
    rewrite [vectorOfFn_apply, vectorOfFn_apply]
    dsimp only [Corners.velocities]
    rewrite [vectorOfFn_apply]
    rfl

/-- The same native arc and meridian endpoint gates annihilate their retained source-germ rays. -/
private theorem source_gate_zero (quarter : Quadrant) (selected : Fin 2) :
    let point := vertexQuarter quarter selected
    let corner := (sourceGerms.get quarter).get selected
    Cells.Equator.radial point (if selected.val = 0 then corner.left else corner.right) = 0 ∧
      Cells.Equator.across point (if selected.val = 0 then corner.right else corner.left) = 0 := by
  have choices : selected = 0 ∨ selected = 1 := (by decide : ∀ selected : Fin 2, selected = 0 ∨ selected = 1) selected
  rcases choices with rfl | rfl
  · change Cells.Equator.radial quarter ((sourceGerms.get quarter).get 0).left = 0 ∧
      Cells.Equator.across quarter ((sourceGerms.get quarter).get 0).right = 0
    rewrite [(source_endpoint_rays quarter).1, (source_endpoint_rays quarter).2.1]
    constructor
    · exact (Gates.arc_endpoint_normals quarter).1
    · have actual := (Gates.meridian_tangents quarter 1).1
      rewrite [Cells.Equator.across_original] at actual ⊢
      change -(Quadrant.axis quarter).y * (-_) + (Quadrant.axis quarter).x * (-_) = 0
      exact (show _ = -(-(Quadrant.axis quarter).y * ((Corners.radials.get quarter).1.tangent 1).re +
        (Quadrant.axis quarter).x * ((Corners.radials.get quarter).1.tangent 1).im) by ring1).trans
          ((congrArg (fun value : Rational => -value) actual).trans (by ring1))
  · change Cells.Equator.radial (Quadrant.next quarter) ((sourceGerms.get quarter).get 1).right = 0 ∧
      Cells.Equator.across (Quadrant.next quarter) ((sourceGerms.get quarter).get 1).left = 0
    rewrite [(source_endpoint_rays quarter).2.2.1, (source_endpoint_rays quarter).2.2.2]
    constructor
    · have actual := (Gates.arc_endpoint_normals quarter).2
      rewrite [Cells.Equator.radial_original] at actual ⊢
      change (Quadrant.axis (Quadrant.next quarter)).x * (-_) +
        (Quadrant.axis (Quadrant.next quarter)).y * (-_) = 0
      exact (show _ = -((Quadrant.axis (Quadrant.next quarter)).x *
          ((preparations.get quarter).differential.tangent 1).re +
        (Quadrant.axis (Quadrant.next quarter)).y *
          ((preparations.get quarter).differential.tangent 1).im) by ring1).trans
          ((congrArg (fun value : Rational => -value) actual).trans (by ring1))
    · exact (Gates.meridian_tangents quarter 0).2

/-- The original overlap Jacobian reverses both native radial and transverse components at the true chart image.

The statement retains the same original axis, numeric map Differential and
full arbitrary vector. It uses the genuine cached Jacobian expression,
not a derivative of pointwise chart equality or a replacement metric.
-/
private theorem gate_transport (quarter : Quadrant) (vector : Point Rational) :
    Cells.Equator.radial (imageQuarter quarter) (transform (mapData.get quarter).jacobian vector) =
        -Cells.Equator.radial quarter vector ∧
      Cells.Equator.across (imageQuarter quarter) (transform (mapData.get quarter).jacobian vector) =
        -Cells.Equator.across quarter vector := by
  have actual := Transition.jacobian_cached (mapData.get quarter) (axis_overlap quarter)
  rewrite [actual, Cells.Equator.radial_original, Cells.Equator.radial_original,
    Cells.Equator.across_original, Cells.Equator.across_original]
  have quarters : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
    (by decide : ∀ quarter : Quadrant, quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3) quarter
  rcases quarters with rfl | rfl | rfl | rfl
  · change (1 * (-1 * vector.x + 0 * vector.y) + 0 * (0 * vector.x + -1 * vector.y) =
        -(1 * vector.x + 0 * vector.y)) ∧
      (-0 * (-1 * vector.x + 0 * vector.y) + 1 * (0 * vector.x + -1 * vector.y) =
        -(-0 * vector.x + 1 * vector.y))
    constructor <;> ring1
  · change (0 * (1 * vector.x + 0 * vector.y) + -1 * (0 * vector.x + 1 * vector.y) =
        -(0 * vector.x + 1 * vector.y)) ∧
      (-(-1) * (1 * vector.x + 0 * vector.y) + 0 * (0 * vector.x + 1 * vector.y) =
        -(-1 * vector.x + 0 * vector.y))
    constructor <;> ring1
  · change (-1 * (-1 * vector.x + 0 * vector.y) + 0 * (0 * vector.x + -1 * vector.y) =
        -(-1 * vector.x + 0 * vector.y)) ∧
      (-0 * (-1 * vector.x + 0 * vector.y) + -1 * (0 * vector.x + -1 * vector.y) =
        -(-0 * vector.x + -1 * vector.y))
    constructor <;> ring1
  · change (0 * (1 * vector.x + 0 * vector.y) + 1 * (0 * vector.x + 1 * vector.y) =
        -(0 * vector.x + -1 * vector.y)) ∧
      (-1 * (1 * vector.x + 0 * vector.y) + 0 * (0 * vector.x + 1 * vector.y) =
        -(-(-1) * vector.x + 0 * vector.y))
    constructor <;> ring1

/-- The actual opposite-chart germ rays keep their native gate annihilation after the original cached Jacobian. -/
private theorem target_gate_zero (quarter : Quadrant) (selected : Fin 2) :
    let point := imageQuarter (vertexQuarter quarter selected)
    let corner := (targetGerms.get quarter).get selected
    Cells.Equator.radial point (if selected.val = 0 then corner.left else corner.right) = 0 ∧
      Cells.Equator.across point (if selected.val = 0 then corner.right else corner.left) = 0 := by
  have fields := mappedGerms_fields metricData mapData changes sourceGerms quarter selected
  have firstRay := fields.1
  have lastRay := fields.2.1
  change ((targetGerms.get quarter).get selected).left = _ at firstRay
  change ((targetGerms.get quarter).get selected).right = _ at lastRay
  have source := source_gate_zero quarter selected
  dsimp only at source
  dsimp only
  by_cases first : selected.val = 0
  · rewrite [ite_eq_left first, ite_eq_left first, firstRay, lastRay]
    have nativeRadial := (gate_transport (vertexQuarter quarter selected)
      ((sourceGerms.get quarter).get selected).left).1
    have nativeAcross := (gate_transport (vertexQuarter quarter selected)
      ((sourceGerms.get quarter).get selected).right).2
    rewrite [ite_eq_left first, ite_eq_left first] at source
    exact ⟨nativeRadial.trans ((congrArg (fun value : Rational => -value) source.1).trans (by ring1)),
      nativeAcross.trans ((congrArg (fun value : Rational => -value) source.2).trans (by ring1))⟩
  · rewrite [ite_eq_right first, ite_eq_right first, firstRay, lastRay]
    have nativeRadial := (gate_transport (vertexQuarter quarter selected)
      ((sourceGerms.get quarter).get selected).right).1
    have nativeAcross := (gate_transport (vertexQuarter quarter selected)
      ((sourceGerms.get quarter).get selected).left).2
    rewrite [ite_eq_right first, ite_eq_right first] at source
    exact ⟨nativeRadial.trans ((congrArg (fun value : Rational => -value) source.1).trans (by ring1)),
      nativeAcross.trans ((congrArg (fun value : Rational => -value) source.2).trans (by ring1))⟩

end

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Space.Sphere.Stereographic

/-- The original radial and transverse gate coordinates are exactly the retained inverse quarter rotation. -/
private theorem gate_coordinates (quarter : Quadrant) (vector : Point Rational) :
    Cells.Equator.radial quarter vector = (Quadrant.unrotate quarter vector).x ∧
      Cells.Equator.across quarter vector = (Quadrant.unrotate quarter vector).y := by
  rewrite [Cells.Equator.radial_original, Cells.Equator.across_original]
  have quarters : quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
    (by decide : ∀ quarter : Quadrant, quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3) quarter
  rcases quarters with rfl | rfl | rfl | rfl
  · change (1 * vector.x + 0 * vector.y = vector.x) ∧ (-0 * vector.x + 1 * vector.y = vector.y)
    constructor <;> ring1
  · change (0 * vector.x + 1 * vector.y = vector.y) ∧ (-1 * vector.x + 0 * vector.y = -vector.x)
    constructor <;> ring1
  · change (-1 * vector.x + 0 * vector.y = -vector.x) ∧ (-0 * vector.x + -1 * vector.y = -vector.y)
    constructor <;> ring1
  · change (0 * vector.x + -1 * vector.y = -vector.y) ∧ (-(-1) * vector.x + 0 * vector.y = vector.x)
    constructor <;> ring1

/-- The actual two gate coordinates compute the same oriented determinant without a metric or angle premise. -/
private theorem gate_determinant (quarter : Quadrant) (first last : Point Rational) :
    positionDeterminant first last =
      Cells.Equator.radial quarter first * Cells.Equator.across quarter last -
        Cells.Equator.across quarter first * Cells.Equator.radial quarter last := by
  have actual := Quadrant.unrotate_determinant quarter first last
  rewrite [← (gate_coordinates quarter first).1, ← (gate_coordinates quarter last).2,
    ← (gate_coordinates quarter first).2, ← (gate_coordinates quarter last).1] at actual
  exact (show positionDeterminant first last = first.x * last.y - first.y * last.x by
    dsimp only [positionDeterminant]
    ring1).trans actual.symm

/-- Actual saved endpoint velocities point strictly inward across the complementary native gates.

The endpoint arc derivative retains its factor two initially and factor
one terminally. The incoming radial ray retains its true sign and endpoint;
only the original curve derivative laws and unit-axis geometry are used.
-/
private theorem source_gate_inward (quarter : Quadrant) (selected : Fin 2) :
    let point := vertexQuarter quarter selected
    let corner := (sourceGerms.get quarter).get selected
    Cells.Equator.radial point (if selected.val = 0 then corner.right else corner.left) = -1 ∧
      Cells.Equator.across point (if selected.val = 0 then corner.left else corner.right) =
        (if selected.val = 0 then 2 else -1) := by
  have choices : selected = 0 ∨ selected = 1 := (by decide : ∀ selected : Fin 2, selected = 0 ∨ selected = 1) selected
  rcases choices with rfl | rfl
  · change Cells.Equator.radial quarter ((sourceGerms.get quarter).get 0).right = -1 ∧
      Cells.Equator.across quarter ((sourceGerms.get quarter).get 0).left = 2
    rewrite [(source_endpoint_rays quarter).2.1, (source_endpoint_rays quarter).1,
      boundaries.radial_out_tangent, boundaries.arc_tangent_initial,
      Cells.Equator.radial_original, Cells.Equator.across_original]
    have unit := Quadrant.axis_radius quarter
    constructor
    · change (Quadrant.axis quarter).x * (-(Quadrant.axis quarter).x) +
        (Quadrant.axis quarter).y * (-(Quadrant.axis quarter).y) = -1
      exact (show _ = -((Quadrant.axis quarter).x * (Quadrant.axis quarter).x +
        (Quadrant.axis quarter).y * (Quadrant.axis quarter).y) by ring1).trans
          (congrArg (fun value : Rational => -value) unit)
    · change -(Quadrant.axis quarter).y * ((Quadrant.axis quarter).x * 0 - (Quadrant.axis quarter).y * 2) +
        (Quadrant.axis quarter).x * ((Quadrant.axis quarter).x * 2 + (Quadrant.axis quarter).y * 0) = 2
      exact (show _ = 2 * ((Quadrant.axis quarter).x * (Quadrant.axis quarter).x +
        (Quadrant.axis quarter).y * (Quadrant.axis quarter).y) by ring1).trans
          ((congrArg (fun value : Rational => 2 * value) unit).trans (by ring1))
  · change Cells.Equator.radial (Quadrant.next quarter) ((sourceGerms.get quarter).get 1).left = -1 ∧
      Cells.Equator.across (Quadrant.next quarter) ((sourceGerms.get quarter).get 1).right = -1
    rewrite [(source_endpoint_rays quarter).2.2.1, (source_endpoint_rays quarter).2.2.2,
      boundaries.radial_in_tangent, boundaries.arc_tangent_terminal,
      Cells.Equator.radial_original, Cells.Equator.across_original]
    have unit := Quadrant.axis_radius (Quadrant.next quarter)
    have orientation := Quadrant.axis_determinant quarter
    constructor
    · change (Quadrant.axis (Quadrant.next quarter)).x * (-(Quadrant.axis (Quadrant.next quarter)).x) +
        (Quadrant.axis (Quadrant.next quarter)).y * (-(Quadrant.axis (Quadrant.next quarter)).y) = -1
      exact (show _ = -((Quadrant.axis (Quadrant.next quarter)).x * (Quadrant.axis (Quadrant.next quarter)).x +
        (Quadrant.axis (Quadrant.next quarter)).y * (Quadrant.axis (Quadrant.next quarter)).y) by ring1).trans
          (congrArg (fun value : Rational => -value) unit)
    · change -(Quadrant.axis (Quadrant.next quarter)).y *
          (-((Quadrant.axis quarter).x * -1 - (Quadrant.axis quarter).y * 0)) +
        (Quadrant.axis (Quadrant.next quarter)).x *
          (-((Quadrant.axis quarter).x * 0 + (Quadrant.axis quarter).y * -1)) = -1
      exact (show _ = -((Quadrant.axis quarter).x * (Quadrant.axis (Quadrant.next quarter)).y -
        (Quadrant.axis quarter).y * (Quadrant.axis (Quadrant.next quarter)).x) by ring1).trans
          (congrArg (fun value : Rational => -value) orientation)

/-- The original retained overlap Jacobian gives both complementary inward values in the actual common chart. -/
private theorem target_gate_inward (quarter : Quadrant) (selected : Fin 2) :
    let point := imageQuarter (vertexQuarter quarter selected)
    let corner := (targetGerms.get quarter).get selected
    Cells.Equator.radial point (if selected.val = 0 then corner.right else corner.left) = 1 ∧
      Cells.Equator.across point (if selected.val = 0 then corner.left else corner.right) =
        (if selected.val = 0 then -2 else 1) := by
  have fields := mappedGerms_fields metricData mapData changes sourceGerms quarter selected
  have firstRay := fields.1
  have lastRay := fields.2.1
  change ((targetGerms.get quarter).get selected).left = _ at firstRay
  change ((targetGerms.get quarter).get selected).right = _ at lastRay
  have source := source_gate_inward quarter selected
  dsimp only at source ⊢
  by_cases first : selected.val = 0
  · rewrite [ite_eq_left first, ite_eq_left first, ite_eq_left first, firstRay, lastRay]
    rewrite [ite_eq_left first, ite_eq_left first, ite_eq_left first] at source
    have radial := (gate_transport (vertexQuarter quarter selected)
      ((sourceGerms.get quarter).get selected).right).1
    have across := (gate_transport (vertexQuarter quarter selected)
      ((sourceGerms.get quarter).get selected).left).2
    exact ⟨radial.trans ((congrArg (fun value : Rational => -value) source.1).trans (by decide)),
      across.trans ((congrArg (fun value : Rational => -value) source.2).trans (by decide))⟩
  · rewrite [ite_eq_right first, ite_eq_right first, ite_eq_right first, firstRay, lastRay]
    rewrite [ite_eq_right first, ite_eq_right first, ite_eq_right first] at source
    have radial := (gate_transport (vertexQuarter quarter selected)
      ((sourceGerms.get quarter).get selected).left).1
    have across := (gate_transport (vertexQuarter quarter selected)
      ((sourceGerms.get quarter).get selected).right).2
    exact ⟨radial.trans ((congrArg (fun value : Rational => -value) source.1).trans (by decide)),
      across.trans ((congrArg (fun value : Rational => -value) source.2).trans (by decide))⟩

end

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator.Stars

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.List

/-- The physical query's original occurrence keeps the same bounded slot in the retained original star. -/
@[expose] public def originalIndex (quarter : Quadrant) (index : Cells.Equator.Index quarter) : Index quarter :=
  ⟨index.val, Eq.mp (congrArg (fun count => index.val < count)
    ((Cells.Equator.length quarter).trans (link_length quarter).symm)) index.isLt⟩

/-- Both original index views name the same original mesh corner, despite their separate length witnesses. -/
private theorem occurrence_original : ∀ (quarter : Quadrant) (index : Cells.Equator.Index quarter),
    occurrence quarter (originalIndex quarter index) = Cells.Equator.occurrence quarter index := by decide

/-- The positive sector successor is the previous occurrence in the actual descending original link order. -/
@[expose] public def positiveSuccessor (quarter : Quadrant) (index : Index quarter) : Index quarter :=
  ⟨if index.val = 0 then 3 else index.val - 1, by
    have bound : index.val < 4 := Eq.mp (congrArg (fun count => index.val < count) (link_length quarter)) index.isLt
    have small : (if index.val = 0 then 3 else index.val - 1) < 4 := by split <;> omega0
    exact Eq.mpr (congrArg (fun count => (if index.val = 0 then 3 else index.val - 1) < count)
      (link_length quarter)) small⟩

/-- The positive successor's actual common-chart quadrant is the next quadrant of the same original rays. -/
private theorem positiveSuccessor_quadrant : ∀ (quarter : Quadrant) (index : Index quarter),
    rayQuarter (occurrence quarter (positiveSuccessor quarter index)) =
      Quadrant.next (rayQuarter (occurrence quarter index)) := by decide

/-- The same positive sector successor retains the actual original manifold-link predecessor occurrence. -/
private theorem positiveSuccessor_link : ∀ (quarter : Quadrant) (index : Index quarter),
    Incidence.predecessor Octahedron.surface.incidence (occurrence quarter index) =
      some (occurrence quarter (positiveSuccessor quarter index)) := by decide

/-- The actual positive predecessor map permutes the same original bounded occurrences. -/
private theorem positiveSuccessor_permutation (quarter : Quadrant) :
    List.Perm ((List.ofFn (fun index : Index quarter => index)).map (positiveSuccessor quarter))
      (List.ofFn (fun index : Index quarter => index)) := by
  exact (Octahedron.surface.links (vertex quarter)).predecessor_permutation
    (Octahedron.closed_links _) (positiveSuccessor quarter) (positiveSuccessor_link quarter)

/-- The actual retained gate first jet is its two original coordinate derivatives on every source direction. -/
public theorem gate_linear (quarter : Quadrant) (index : Cells.Equator.Index quarter)
    (side : Fin 2) (vector : Point Rational) :
    Cells.Equator.slopes quarter ⟨1, 0⟩ index side * vector.x +
      Cells.Equator.slopes quarter ⟨0, 1⟩ index side * vector.y =
        Cells.Equator.slopes quarter vector index side := by
  have choices : side = 0 ∨ side = 1 := (by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) side
  rcases choices with rfl | rfl
  · rewrite [Cells.Equator.slopes_original, Cells.Equator.slopes_original, Cells.Equator.slopes_original]
    change (2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter ⟨1, 0⟩) * vector.x +
      (2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter ⟨0, 1⟩) * vector.y =
        2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter vector
    rewrite [Cells.Equator.across_original, Cells.Equator.across_original, Cells.Equator.across_original]
    ring1
  · rewrite [Cells.Equator.slopes_original, Cells.Equator.slopes_original, Cells.Equator.slopes_original]
    change (2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter ⟨1, 0⟩) * vector.x +
      (2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter ⟨0, 1⟩) * vector.y =
        2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter vector
    rewrite [Cells.Equator.radial_original, Cells.Equator.radial_original, Cells.Equator.radial_original]
    ring1

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator.Stars

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator.Stars

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic

/-- The original incident occurrence has its true source or nonlinear overlap-image coordinate vertex. -/
private theorem occurrence_native_vertex : ∀ (quarter : Quadrant) (index : Cells.Equator.Index quarter),
    let original := occurrence quarter (originalIndex quarter index)
    (if original.face.val < 4 then vertexQuarter (Cells.quadrant original.face) (slot original)
     else imageQuarter (vertexQuarter (Cells.quadrant original.face) (slot original))) = quarter := by decide

/-- Genuine curve constancy and retained endpoint jets annihilate both actual common-chart bounding rays.

The native disk gate uses the arc preparation and its real whole radius
identity. The linear meridian uses the original stored radial Differential.
Opposite-chart rays pass through the same cached positive overlap Jacobian;
the physical occurrence and negative incoming convention are unchanged.
-/
private theorem curve_gate_normals (quarter : Quadrant) (index : Cells.Equator.Index quarter) :
    let original := occurrence quarter (originalIndex quarter index)
    Cells.Equator.radial quarter
        (if original.position.val = 1 then initial original else terminal original) = 0 ∧
      Cells.Equator.across quarter
        (if original.position.val = 1 then terminal original else initial original) = 0 := by
  dsimp only
  let original := occurrence quarter (originalIndex quarter index)
  have vertex := occurrence_native_vertex quarter index
  change (if original.face.val < 4 then vertexQuarter (Cells.quadrant original.face) (slot original)
    else imageQuarter (vertexQuarter (Cells.quadrant original.face) (slot original))) = quarter at vertex
  change Cells.Equator.radial quarter
      (if original.position.val = 1 then initial original else terminal original) = 0 ∧
    Cells.Equator.across quarter
      (if original.position.val = 1 then terminal original else initial original) = 0
  by_cases primary : original.face.val < 4
  · rewrite [ite_eq_left primary] at vertex
    have zeros := source_gate_zero (Cells.quadrant original.face) (slot original)
    dsimp only at zeros
    have radialScalar (direction : Point Rational) :
        Cells.Equator.radial quarter direction =
          Cells.Equator.radial (vertexQuarter (Cells.quadrant original.face) (slot original)) direction :=
      (congrArg (fun axis => Cells.Equator.radial axis direction) vertex).symm
    have acrossScalar (direction : Point Rational) :
        Cells.Equator.across quarter direction =
          Cells.Equator.across (vertexQuarter (Cells.quadrant original.face) (slot original)) direction :=
      (congrArg (fun axis => Cells.Equator.across axis direction) vertex).symm
    dsimp only [initial, terminal]
    rewrite [ite_eq_left primary, ite_eq_left primary]
    by_cases first : original.position.val = 1
    · have chosen : (slot original).val = 0 := congrArg Fin.val (ite_eq_left first : slot original = 0)
      rewrite [ite_eq_left chosen, ite_eq_left chosen] at zeros
      rewrite [ite_eq_left first, ite_eq_left first]
      exact ⟨(radialScalar _).trans zeros.1, (acrossScalar _).trans zeros.2⟩
    · have chosen : ¬ (slot original).val = 0 := by
        have selected : slot original = 1 := ite_eq_right first
        rewrite [selected]
        decide
      rewrite [ite_eq_right chosen, ite_eq_right chosen] at zeros
      rewrite [ite_eq_right first, ite_eq_right first]
      exact ⟨(radialScalar _).trans zeros.1, (acrossScalar _).trans zeros.2⟩
  · rewrite [ite_eq_right primary] at vertex
    have zeros := target_gate_zero (Cells.quadrant original.face) (slot original)
    dsimp only at zeros
    have radialScalar (direction : Point Rational) :
        Cells.Equator.radial quarter direction =
          Cells.Equator.radial (imageQuarter (vertexQuarter (Cells.quadrant original.face) (slot original)))
            direction := (congrArg (fun axis => Cells.Equator.radial axis direction) vertex).symm
    have acrossScalar (direction : Point Rational) :
        Cells.Equator.across quarter direction =
          Cells.Equator.across (imageQuarter (vertexQuarter (Cells.quadrant original.face) (slot original)))
            direction := (congrArg (fun axis => Cells.Equator.across axis direction) vertex).symm
    dsimp only [initial, terminal]
    rewrite [ite_eq_right primary, ite_eq_right primary]
    by_cases first : original.position.val = 1
    · have chosen : (slot original).val = 0 := congrArg Fin.val (ite_eq_left first : slot original = 0)
      rewrite [ite_eq_left chosen, ite_eq_left chosen] at zeros
      rewrite [ite_eq_left first, ite_eq_left first]
      exact ⟨(radialScalar _).trans zeros.1, (acrossScalar _).trans zeros.2⟩
    · have chosen : ¬ (slot original).val = 0 := by
        have selected : slot original = 1 := ite_eq_right first
        rewrite [selected]
        decide
      rewrite [ite_eq_right chosen, ite_eq_right chosen] at zeros
      rewrite [ite_eq_right first, ite_eq_right first]
      exact ⟨(radialScalar _).trans zeros.1, (acrossScalar _).trans zeros.2⟩

/-- Both signed physical cell-gate first jets annihilate their same original curved boundary rays with clearing two.

This retains the original height/transverse signs and occurrence-selected
gate order. No determinant-factor, cone, turn, source or charge equality
is used to derive either zero contraction.
-/
public theorem curve_gate_annihilates (quarter : Quadrant) (index : Cells.Equator.Index quarter) :
    let original := occurrence quarter (originalIndex quarter index)
    Cells.Equator.slopes quarter (initial original) index
        (if original.position.val = 1 then 1 else 0) = 0 ∧
      Cells.Equator.slopes quarter (terminal original) index
        (if original.position.val = 1 then 0 else 1) = 0 := by
  dsimp only
  let original := occurrence quarter (originalIndex quarter index)
  have actual := curve_gate_normals quarter index
  change Cells.Equator.radial quarter
      (if original.position.val = 1 then initial original else terminal original) = 0 ∧
    Cells.Equator.across quarter
      (if original.position.val = 1 then terminal original else initial original) = 0 at actual
  by_cases first : original.position.val = 1
  · rewrite [ite_eq_left first, ite_eq_left first] at actual ⊢
    rewrite [Cells.Equator.slopes_original, Cells.Equator.slopes_original]
    change 2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter (initial original) = 0 ∧
      2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter (terminal original) = 0
    rewrite [actual.1, actual.2]
    constructor <;> ring1
  · rewrite [ite_eq_right first, ite_eq_right first] at actual ⊢
    rewrite [Cells.Equator.slopes_original, Cells.Equator.slopes_original]
    change 2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter (initial original) = 0 ∧
      2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter (terminal original) = 0
    rewrite [actual.1, actual.2]
    constructor <;> ring1

end

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Geometry
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Space.Sphere.Stereographic

/-- Every original occurrence keeps its actual complementary radial and transverse inward readings. -/
private theorem curve_gate_inward_values (quarter : Quadrant) (index : Cells.Equator.Index quarter) :
    let original := occurrence quarter (originalIndex quarter index)
    Cells.Equator.radial quarter
        (if original.position.val = 1 then terminal original else initial original) =
          (if original.face.val < 4 then -1 else 1) ∧
      Cells.Equator.across quarter
        (if original.position.val = 1 then initial original else terminal original) =
          (if original.face.val < 4 then (if original.position.val = 1 then 2 else -1)
           else (if original.position.val = 1 then -2 else 1)) := by
  dsimp only
  let original := occurrence quarter (originalIndex quarter index)
  have vertex := occurrence_native_vertex quarter index
  change (if original.face.val < 4 then vertexQuarter (Cells.quadrant original.face) (slot original)
    else imageQuarter (vertexQuarter (Cells.quadrant original.face) (slot original))) = quarter at vertex
  change Cells.Equator.radial quarter
      (if original.position.val = 1 then terminal original else initial original) =
        (if original.face.val < 4 then -1 else 1) ∧
    Cells.Equator.across quarter
      (if original.position.val = 1 then initial original else terminal original) =
        (if original.face.val < 4 then (if original.position.val = 1 then 2 else -1)
         else (if original.position.val = 1 then -2 else 1))
  by_cases primary : original.face.val < 4
  · rewrite [ite_eq_left primary] at vertex
    have values := source_gate_inward (Cells.quadrant original.face) (slot original)
    dsimp only at values
    have radialScalar (direction : Point Rational) :
        Cells.Equator.radial quarter direction =
          Cells.Equator.radial (vertexQuarter (Cells.quadrant original.face) (slot original)) direction :=
      (congrArg (fun axis => Cells.Equator.radial axis direction) vertex).symm
    have acrossScalar (direction : Point Rational) :
        Cells.Equator.across quarter direction =
          Cells.Equator.across (vertexQuarter (Cells.quadrant original.face) (slot original)) direction :=
      (congrArg (fun axis => Cells.Equator.across axis direction) vertex).symm
    dsimp only [initial, terminal]
    rewrite [ite_eq_left primary, ite_eq_left primary, ite_eq_left primary, ite_eq_left primary]
    by_cases first : original.position.val = 1
    · have chosen : (slot original).val = 0 := congrArg Fin.val (ite_eq_left first : slot original = 0)
      rewrite [ite_eq_left chosen, ite_eq_left chosen, ite_eq_left chosen] at values
      constructor
      · calc
          _ = Cells.Equator.radial quarter
              ((sourceGerms.get (Cells.quadrant original.face)).get (slot original)).right :=
            congrArg (Cells.Equator.radial quarter) (ite_eq_left first)
          _ = -1 := (radialScalar _).trans values.1
      · calc
          _ = Cells.Equator.across quarter
              ((sourceGerms.get (Cells.quadrant original.face)).get (slot original)).left :=
            congrArg (Cells.Equator.across quarter) (ite_eq_left first)
          _ = 2 := (acrossScalar _).trans values.2
          _ = (if original.position.val = 1 then 2 else -1) := (ite_eq_left first).symm
    · have chosen : ¬ (slot original).val = 0 := by
        have selected : slot original = 1 := ite_eq_right first
        rewrite [selected]
        decide
      rewrite [ite_eq_right chosen, ite_eq_right chosen, ite_eq_right chosen] at values
      constructor
      · calc
          _ = Cells.Equator.radial quarter
              ((sourceGerms.get (Cells.quadrant original.face)).get (slot original)).left :=
            congrArg (Cells.Equator.radial quarter) (ite_eq_right first)
          _ = -1 := (radialScalar _).trans values.1
      · calc
          _ = Cells.Equator.across quarter
              ((sourceGerms.get (Cells.quadrant original.face)).get (slot original)).right :=
            congrArg (Cells.Equator.across quarter) (ite_eq_right first)
          _ = -1 := (acrossScalar _).trans values.2
          _ = (if original.position.val = 1 then 2 else -1) := (ite_eq_right first).symm
  · rewrite [ite_eq_right primary] at vertex
    have values := target_gate_inward (Cells.quadrant original.face) (slot original)
    dsimp only at values
    have radialScalar (direction : Point Rational) :
        Cells.Equator.radial quarter direction =
          Cells.Equator.radial (imageQuarter (vertexQuarter (Cells.quadrant original.face) (slot original)))
            direction := (congrArg (fun axis => Cells.Equator.radial axis direction) vertex).symm
    have acrossScalar (direction : Point Rational) :
        Cells.Equator.across quarter direction =
          Cells.Equator.across (imageQuarter (vertexQuarter (Cells.quadrant original.face) (slot original)))
            direction := (congrArg (fun axis => Cells.Equator.across axis direction) vertex).symm
    dsimp only [initial, terminal]
    rewrite [ite_eq_right primary, ite_eq_right primary, ite_eq_right primary, ite_eq_right primary]
    by_cases first : original.position.val = 1
    · have chosen : (slot original).val = 0 := congrArg Fin.val (ite_eq_left first : slot original = 0)
      rewrite [ite_eq_left chosen, ite_eq_left chosen, ite_eq_left chosen] at values
      constructor
      · calc
          _ = Cells.Equator.radial quarter
              ((targetGerms.get (Cells.quadrant original.face)).get (slot original)).right :=
            congrArg (Cells.Equator.radial quarter) (ite_eq_left first)
          _ = 1 := (radialScalar _).trans values.1
      · calc
          _ = Cells.Equator.across quarter
              ((targetGerms.get (Cells.quadrant original.face)).get (slot original)).left :=
            congrArg (Cells.Equator.across quarter) (ite_eq_left first)
          _ = -2 := (acrossScalar _).trans values.2
          _ = (if original.position.val = 1 then -2 else 1) := (ite_eq_left first).symm
    · have chosen : ¬ (slot original).val = 0 := by
        have selected : slot original = 1 := ite_eq_right first
        rewrite [selected]
        decide
      rewrite [ite_eq_right chosen, ite_eq_right chosen, ite_eq_right chosen] at values
      constructor
      · calc
          _ = Cells.Equator.radial quarter
              ((targetGerms.get (Cells.quadrant original.face)).get (slot original)).left :=
            congrArg (Cells.Equator.radial quarter) (ite_eq_right first)
          _ = 1 := (radialScalar _).trans values.1
      · calc
          _ = Cells.Equator.across quarter
              ((targetGerms.get (Cells.quadrant original.face)).get (slot original)).right :=
            congrArg (Cells.Equator.across quarter) (ite_eq_right first)
          _ = 1 := (acrossScalar _).trans values.2
          _ = (if original.position.val = 1 then -2 else 1) := (ite_eq_right first).symm

/-- Original curve jets and chart Jacobians derive the complete signed inward-ray gate certificate.

Both vanishing gates come from genuine boundary constancy. Complementary
values come from the retained endpoint velocities, and the independent
coordinate determinant law gives proper orientation. No supplied gate
factor, sector charge, angle or final word is used.
-/
private theorem curve_gate_jet_data (quarter : Quadrant) (index : Cells.Equator.Index quarter) :
    let original := occurrence quarter (originalIndex quarter index)
    let firstSide : Fin 2 := if original.position.val = 1 then 1 else 0
    let lastSide : Fin 2 := if original.position.val = 1 then 0 else 1
    Cells.Equator.slopes quarter (initial original) index firstSide = 0 ∧
      Cells.Equator.slopes quarter (terminal original) index firstSide = 2 ∧
      Cells.Equator.slopes quarter (terminal original) index lastSide = 0 ∧
      Cells.Equator.slopes quarter (initial original) index lastSide = 2 * speed (slot original) ∧
      positionDeterminant (initial original) (terminal original) = speed (slot original) := by
  dsimp only
  let original := occurrence quarter (originalIndex quarter index)
  have zeros := curve_gate_annihilates quarter index
  have normals := curve_gate_normals quarter index
  have values := curve_gate_inward_values quarter index
  dsimp only at zeros normals values
  have radialSign := Cells.Equator.radialSign_original quarter index
  have heightSign := Cells.Equator.heightSign_original quarter index
  rewrite [← occurrence_original quarter index] at radialSign heightSign
  change Cells.Equator.radialSign quarter index =
    (if original.face.val < 4 then (if original.position.val = 1 then 1 else -1)
     else (if original.position.val = 1 then -1 else 1)) at radialSign
  change Cells.Equator.heightSign quarter index = (if original.face.val < 4 then -1 else 1) at heightSign
  have determinant := gate_determinant quarter (initial original) (terminal original)
  have speedReading : speed (slot original) = (if original.position.val = 1 then 2 else 1) := by
    dsimp only [slot]
    by_cases first : original.position.val = 1
    · rewrite [ite_eq_left first, ite_eq_left first]
      rfl
    · rewrite [ite_eq_right first, ite_eq_right first]
      rfl
  have remaining :
      Cells.Equator.slopes quarter (terminal original) index
          (if original.position.val = 1 then 1 else 0) = 2 ∧
        Cells.Equator.slopes quarter (initial original) index
          (if original.position.val = 1 then 0 else 1) = 2 * speed (slot original) ∧
        positionDeterminant (initial original) (terminal original) = speed (slot original) := by
    by_cases primary : original.face.val < 4
    · rewrite [ite_eq_left primary, ite_eq_left primary] at values
      rewrite [ite_eq_left primary] at radialSign heightSign
      by_cases first : original.position.val = 1
      · rewrite [ite_eq_left first, ite_eq_left first, ite_eq_left first] at values
        rewrite [ite_eq_left first] at radialSign
        rewrite [ite_eq_left first, ite_eq_left first] at normals
        rewrite [normals.1, normals.2, values.1, values.2] at determinant
        rewrite [ite_eq_left first, ite_eq_left first, speedReading, ite_eq_left first]
        rewrite [Cells.Equator.slopes_original, Cells.Equator.slopes_original]
        change 2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter (terminal original) = 2 ∧
          2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter (initial original) = 2 * 2 ∧
          positionDeterminant (initial original) (terminal original) = 2
        rewrite [radialSign, heightSign, values.1, values.2, determinant]
        decide
      · rewrite [ite_eq_right first, ite_eq_right first, ite_eq_right first] at values
        rewrite [ite_eq_right first] at radialSign
        rewrite [ite_eq_right first, ite_eq_right first] at normals
        rewrite [normals.1, normals.2, values.1, values.2] at determinant
        rewrite [ite_eq_right first, ite_eq_right first, speedReading, ite_eq_right first]
        rewrite [Cells.Equator.slopes_original, Cells.Equator.slopes_original]
        change 2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter (terminal original) = 2 ∧
          2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter (initial original) = 2 * 1 ∧
          positionDeterminant (initial original) (terminal original) = 1
        rewrite [radialSign, heightSign, values.1, values.2, determinant]
        decide
    · rewrite [ite_eq_right primary, ite_eq_right primary] at values
      rewrite [ite_eq_right primary] at radialSign heightSign
      by_cases first : original.position.val = 1
      · rewrite [ite_eq_left first, ite_eq_left first, ite_eq_left first] at values
        rewrite [ite_eq_left first] at radialSign
        rewrite [ite_eq_left first, ite_eq_left first] at normals
        rewrite [normals.1, normals.2, values.1, values.2] at determinant
        rewrite [ite_eq_left first, ite_eq_left first, speedReading, ite_eq_left first]
        rewrite [Cells.Equator.slopes_original, Cells.Equator.slopes_original]
        change 2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter (terminal original) = 2 ∧
          2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter (initial original) = 2 * 2 ∧
          positionDeterminant (initial original) (terminal original) = 2
        rewrite [radialSign, heightSign, values.1, values.2, determinant]
        decide
      · rewrite [ite_eq_right first, ite_eq_right first, ite_eq_right first] at values
        rewrite [ite_eq_right first] at radialSign
        rewrite [ite_eq_right first, ite_eq_right first] at normals
        rewrite [normals.1, normals.2, values.1, values.2] at determinant
        rewrite [ite_eq_right first, ite_eq_right first, speedReading, ite_eq_right first]
        rewrite [Cells.Equator.slopes_original, Cells.Equator.slopes_original]
        change 2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter (terminal original) = 2 ∧
          2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter (initial original) = 2 * 1 ∧
          positionDeterminant (initial original) (terminal original) = 1
        rewrite [radialSign, heightSign, values.1, values.2, determinant]
        decide
  exact ⟨zeros.1, remaining.1, zeros.2, remaining.2.1, remaining.2.2⟩

/-- The original signed physical gate covectors have an independently positive dual orientation.

This finite coordinate reading uses only the original incident occurrence
and its two signed gate first jets. No tangent, metric corner, scan, primal
determinant or turning word occurs in its proof.
-/
private theorem curve_gate_dual_orientation : ∀ (quarter : Quadrant) (index : Cells.Equator.Index quarter),
    let original := occurrence quarter (originalIndex quarter index)
    let firstSide : Fin 2 := if original.position.val = 1 then 1 else 0
    let lastSide : Fin 2 := if original.position.val = 1 then 0 else 1
    positionDeterminant
      (⟨Cells.Equator.slopes quarter ⟨1, 0⟩ index lastSide,
        Cells.Equator.slopes quarter ⟨0, 1⟩ index lastSide⟩ : Point Rational)
      ⟨Cells.Equator.slopes quarter ⟨1, 0⟩ index firstSide,
        Cells.Equator.slopes quarter ⟨0, 1⟩ index firstSide⟩ = 4 := by
  intro quarter index
  dsimp only
  let original := occurrence quarter (originalIndex quarter index)
  have radialSign := Cells.Equator.radialSign_original quarter index
  have heightSign := Cells.Equator.heightSign_original quarter index
  rewrite [← occurrence_original quarter index] at radialSign heightSign
  change Cells.Equator.radialSign quarter index =
    (if original.face.val < 4 then (if original.position.val = 1 then 1 else -1)
     else (if original.position.val = 1 then -1 else 1)) at radialSign
  change Cells.Equator.heightSign quarter index = (if original.face.val < 4 then -1 else 1) at heightSign
  have unit := Quadrant.axis_radius quarter
  by_cases first : original.position.val = 1
  · rewrite [ite_eq_left first, ite_eq_left first]
    rewrite [Cells.Equator.slopes_original, Cells.Equator.slopes_original,
      Cells.Equator.slopes_original, Cells.Equator.slopes_original]
    change positionDeterminant
      (⟨2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter ⟨1, 0⟩,
        2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter ⟨0, 1⟩⟩ : Point Rational)
      ⟨2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter ⟨1, 0⟩,
        2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter ⟨0, 1⟩⟩ = 4
    rewrite [Cells.Equator.radial_original, Cells.Equator.radial_original,
      Cells.Equator.across_original, Cells.Equator.across_original]
    calc
      _ = -4 * Cells.Equator.radialSign quarter index * Cells.Equator.heightSign quarter index *
        ((Quadrant.axis quarter).x * (Quadrant.axis quarter).x +
          (Quadrant.axis quarter).y * (Quadrant.axis quarter).y) := by
        dsimp only [positionDeterminant]
        ring1
      _ = 4 := by
        rewrite [unit]
        by_cases primary : original.face.val < 4
        · rewrite [ite_eq_left primary, ite_eq_left first] at radialSign
          rewrite [ite_eq_left primary] at heightSign
          rewrite [radialSign, heightSign]
          decide
        · rewrite [ite_eq_right primary, ite_eq_left first] at radialSign
          rewrite [ite_eq_right primary] at heightSign
          rewrite [radialSign, heightSign]
          decide
  · rewrite [ite_eq_right first, ite_eq_right first]
    rewrite [Cells.Equator.slopes_original, Cells.Equator.slopes_original,
      Cells.Equator.slopes_original, Cells.Equator.slopes_original]
    change positionDeterminant
      (⟨2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter ⟨1, 0⟩,
        2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter ⟨0, 1⟩⟩ : Point Rational)
      ⟨2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter ⟨1, 0⟩,
        2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter ⟨0, 1⟩⟩ = 4
    rewrite [Cells.Equator.radial_original, Cells.Equator.radial_original,
      Cells.Equator.across_original, Cells.Equator.across_original]
    calc
      _ = 4 * Cells.Equator.radialSign quarter index * Cells.Equator.heightSign quarter index *
        ((Quadrant.axis quarter).x * (Quadrant.axis quarter).x +
          (Quadrant.axis quarter).y * (Quadrant.axis quarter).y) := by
        dsimp only [positionDeterminant]
        ring1
      _ = 4 := by
        rewrite [unit]
        by_cases primary : original.face.val < 4
        · rewrite [ite_eq_left primary, ite_eq_right first] at radialSign
          rewrite [ite_eq_left primary] at heightSign
          rewrite [radialSign, heightSign]
          decide
        · rewrite [ite_eq_right primary, ite_eq_right first] at radialSign
          rewrite [ite_eq_right primary] at heightSign
          rewrite [radialSign, heightSign]
          decide

/-- Genuine saved boundary jets have strict complementary inward gate contractions.

The source endpoint velocities and actual retained overlap Jacobian supply
the radial and transverse values. Their original occurrence signs make
both contractions positive; no primal determinant is read.
-/
public theorem curve_gate_inward_signs (quarter : Quadrant) (index : Cells.Equator.Index quarter) :
    let original := occurrence quarter (originalIndex quarter index)
    0 < Cells.Equator.slopes quarter (terminal original) index
        (if original.position.val = 1 then 1 else 0) ∧
      0 < Cells.Equator.slopes quarter (initial original) index
        (if original.position.val = 1 then 0 else 1) := by
  dsimp only
  let original := occurrence quarter (originalIndex quarter index)
  have values := curve_gate_inward_values quarter index
  dsimp only at values
  have radialSign := Cells.Equator.radialSign_original quarter index
  have heightSign := Cells.Equator.heightSign_original quarter index
  rewrite [← occurrence_original quarter index] at radialSign heightSign
  change Cells.Equator.radialSign quarter index =
    (if original.face.val < 4 then (if original.position.val = 1 then 1 else -1)
     else (if original.position.val = 1 then -1 else 1)) at radialSign
  change Cells.Equator.heightSign quarter index = (if original.face.val < 4 then -1 else 1) at heightSign
  by_cases primary : original.face.val < 4
  · rewrite [ite_eq_left primary, ite_eq_left primary] at values
    rewrite [ite_eq_left primary] at radialSign heightSign
    by_cases first : original.position.val = 1
    · rewrite [ite_eq_left first, ite_eq_left first, ite_eq_left first] at values
      rewrite [ite_eq_left first] at radialSign
      rewrite [ite_eq_left first, ite_eq_left first, Cells.Equator.slopes_original, Cells.Equator.slopes_original]
      change 0 < 2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter (terminal original) ∧
        0 < 2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter (initial original)
      rewrite [radialSign, heightSign, values.1, values.2]
      decide
    · rewrite [ite_eq_right first, ite_eq_right first, ite_eq_right first] at values
      rewrite [ite_eq_right first] at radialSign
      rewrite [ite_eq_right first, ite_eq_right first, Cells.Equator.slopes_original, Cells.Equator.slopes_original]
      change 0 < 2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter (terminal original) ∧
        0 < 2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter (initial original)
      rewrite [radialSign, heightSign, values.1, values.2]
      decide
  · rewrite [ite_eq_right primary, ite_eq_right primary] at values
    rewrite [ite_eq_right primary] at radialSign heightSign
    by_cases first : original.position.val = 1
    · rewrite [ite_eq_left first, ite_eq_left first, ite_eq_left first] at values
      rewrite [ite_eq_left first] at radialSign
      rewrite [ite_eq_left first, ite_eq_left first, Cells.Equator.slopes_original, Cells.Equator.slopes_original]
      change 0 < 2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter (terminal original) ∧
        0 < 2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter (initial original)
      rewrite [radialSign, heightSign, values.1, values.2]
      decide
    · rewrite [ite_eq_right first, ite_eq_right first, ite_eq_right first] at values
      rewrite [ite_eq_right first] at radialSign
      rewrite [ite_eq_right first, ite_eq_right first, Cells.Equator.slopes_original, Cells.Equator.slopes_original]
      change 0 < 2 * Cells.Equator.radialSign quarter index * Cells.Equator.across quarter (terminal original) ∧
        0 < 2 * Cells.Equator.heightSign quarter index * Cells.Equator.radial quarter (initial original)
      rewrite [radialSign, heightSign, values.1, values.2]
      decide

/-- The same genuine curved boundary rays are oriented by their independent signed physical gate jets.

Boundary constancy supplies both annihilations and saved endpoint jets
supply the strict contractions. The independent dual coordinate orientation
then derives the primal orientation required by the existing corner and
sector constructors.
-/
public theorem curve_gate_orientation (quarter : Quadrant) (index : Cells.Equator.Index quarter) :
    let original := occurrence quarter (originalIndex quarter index)
    0 < positionDeterminant (initial original) (terminal original) := by
  dsimp only
  let original := occurrence quarter (originalIndex quarter index)
  let firstSide : Fin 2 := if original.position.val = 1 then 1 else 0
  let lastSide : Fin 2 := if original.position.val = 1 then 0 else 1
  let firstNormal : Point Rational := ⟨Cells.Equator.slopes quarter ⟨1, 0⟩ index firstSide,
    Cells.Equator.slopes quarter ⟨0, 1⟩ index firstSide⟩
  let lastNormal : Point Rational := ⟨Cells.Equator.slopes quarter ⟨1, 0⟩ index lastSide,
    Cells.Equator.slopes quarter ⟨0, 1⟩ index lastSide⟩
  have zeros := curve_gate_annihilates quarter index
  have inward := curve_gate_inward_signs quarter index
  have dual : 0 < positionDeterminant lastNormal firstNormal :=
    (by decide : (0 : Rational) < 4).trans_eq (curve_gate_dual_orientation quarter index).symm
  exact Point.Determinant.orientation_of_gates (initial original) (terminal original) firstNormal lastNormal dual
    ((gate_linear quarter index firstSide (initial original)).trans zeros.1)
    ((gate_linear quarter index lastSide (terminal original)).trans zeros.2)
    (inward.1.trans_eq (gate_linear quarter index firstSide (terminal original)).symm)
    (inward.2.trans_eq (gate_linear quarter index lastSide (initial original)).symm)

/-- Genuine saved boundary jets identify both weak and strict physical tangent gates with the original sector cone.

The original signed gates, clearing factors, two endpoint rays and tested
vector remain operands. Properness and complementary inward values are
derived from the actual curve jets and chart Jacobian above; the public
covector sign laws supply the cone comparison without an angle premise.
-/
private theorem curve_gate_signs (quarter : Quadrant) (index : Cells.Equator.Index quarter)
    (vector : Point Rational) :
    let original := occurrence quarter (originalIndex quarter index)
    let firstSide : Fin 2 := if original.position.val = 1 then 1 else 0
    let lastSide : Fin 2 := if original.position.val = 1 then 0 else 1
    (0 ≤ positionDeterminant (initial original) vector ↔ Cells.Equator.slopes quarter vector index firstSide ≥ 0) ∧
      (0 < positionDeterminant (initial original) vector ↔ Cells.Equator.slopes quarter vector index firstSide > 0) ∧
      (0 ≤ positionDeterminant vector (terminal original) ↔ Cells.Equator.slopes quarter vector index lastSide ≥ 0) ∧
      (0 < positionDeterminant vector (terminal original) ↔
        Cells.Equator.slopes quarter vector index lastSide > 0) := by
  dsimp only
  let original := occurrence quarter (originalIndex quarter index)
  let firstSide : Fin 2 := if original.position.val = 1 then 1 else 0
  let lastSide : Fin 2 := if original.position.val = 1 then 0 else 1
  let firstNormal : Point Rational := ⟨Cells.Equator.slopes quarter ⟨1, 0⟩ index firstSide,
    Cells.Equator.slopes quarter ⟨0, 1⟩ index firstSide⟩
  let lastNormal : Point Rational := ⟨Cells.Equator.slopes quarter ⟨1, 0⟩ index lastSide,
    Cells.Equator.slopes quarter ⟨0, 1⟩ index lastSide⟩
  have zeros := curve_gate_annihilates quarter index
  have inward := curve_gate_inward_signs quarter index
  have firstZero : firstNormal.x * (initial original).x + firstNormal.y * (initial original).y = 0 :=
    (gate_linear quarter index firstSide (initial original)).trans zeros.1
  have lastZero : lastNormal.x * (terminal original).x + lastNormal.y * (terminal original).y = 0 :=
    (gate_linear quarter index lastSide (terminal original)).trans zeros.2
  have firstPositive : 0 < firstNormal.x * (terminal original).x + firstNormal.y * (terminal original).y :=
    inward.1.trans_eq (gate_linear quarter index firstSide (terminal original)).symm
  have lastPositive : 0 < lastNormal.x * (initial original).x + lastNormal.y * (initial original).y :=
    inward.2.trans_eq (gate_linear quarter index lastSide (initial original)).symm
  have orientation := curve_gate_orientation quarter index
  have first := Plane.Sector.initial_gate_signs (initial original) (terminal original)
    firstNormal vector orientation firstZero firstPositive
  have last := Plane.Sector.terminal_gate_signs (initial original) (terminal original)
    lastNormal vector orientation lastZero lastPositive
  have firstReading : firstNormal.x * vector.x + firstNormal.y * vector.y =
      Cells.Equator.slopes quarter vector index firstSide := gate_linear quarter index firstSide vector
  have lastReading : lastNormal.x * vector.x + lastNormal.y * vector.y =
      Cells.Equator.slopes quarter vector index lastSide := gate_linear quarter index lastSide vector
  rewrite [firstReading] at first
  rewrite [lastReading] at last
  exact ⟨first.1, first.2, last.1, last.2⟩

end

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator.Stars

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator.Stars

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.List

/-- Actual curved-boundary rays annihilate their own gate first jets and point strictly inward to the other.

The five readbacks use the same retained endpoint rays and true original
cell-sign jets. They contain no determinant-to-gate, cone-membership or
turn equality as an input. The factor two is the original chart clearing.
-/
private theorem gate_jet_data (quarter : Quadrant) (index : Cells.Equator.Index quarter) :
    let original := occurrence quarter (originalIndex quarter index)
    let firstSide : Fin 2 := if original.position.val = 1 then 1 else 0
    let lastSide : Fin 2 := if original.position.val = 1 then 0 else 1
    Cells.Equator.slopes quarter (initial original) index firstSide = 0 ∧
      Cells.Equator.slopes quarter (terminal original) index firstSide = 2 ∧
      Cells.Equator.slopes quarter (terminal original) index lastSide = 0 ∧
      Cells.Equator.slopes quarter (initial original) index lastSide = 2 * speed (slot original) ∧
      positionDeterminant (initial original) (terminal original) = speed (slot original) := by
  exact curve_gate_jet_data quarter index

/-- The geometric coverage certificate retains its complete original chart, query, bounds and time operands. -/
public abbrev PhysicalCover (quarter : Quadrant) (vector : Point Rational)
    (saved : Cells.Equator.Bounds quarter vector) :=
  Surfaces.Atlas.Chart.TangentCoverage Stereographic.position (Cells.Equator.Region quarter)
    (Cells.Equator.CellRegion quarter) (Cells.Equator.ray quarter vector) (Quadrant.axis quarter)
    (Cells.Equator.slopes quarter vector) (Cells.Equator.errors quarter vector saved) (Cells.Equator.rayRadius vector)
    (Cells.Equator.Query quarter) (Cells.Equator.query quarter) (fun _ value => value.index)

/-- The actual rich physical coverage selection gives closed gates for the same original cached corner rays. -/
@[expose] public def closedOccurrence (quarter : Quadrant) (vector : Point Rational)
    (saved : Cells.Equator.Bounds quarter vector) (value : PhysicalCover quarter vector saved) :
    { index : Index quarter // 0 ≤ positionDeterminant (initial (occurrence quarter index)) vector ∧
      0 ≤ positionDeterminant vector (terminal (occurrence quarter index)) } := by
  let original (index : Cells.Equator.Index quarter) := occurrence quarter (originalIndex quarter index)
  let firstSide (index : Cells.Equator.Index quarter) : Fin 2 :=
    if (original index).position.val = 1 then 1 else 0
  let lastSide (index : Cells.Equator.Index quarter) : Fin 2 :=
    if (original index).position.val = 1 then 0 else 1
  let coefficients (index : Cells.Equator.Index quarter) (side : Fin 2) : Point Rational :=
    ⟨Cells.Equator.slopes quarter ⟨1, 0⟩ index side, Cells.Equator.slopes quarter ⟨0, 1⟩ index side⟩
  have firstZero (index : Cells.Equator.Index quarter) :
      (coefficients index (firstSide index)).x * (initial (original index)).x +
        (coefficients index (firstSide index)).y * (initial (original index)).y = 0 :=
    (gate_linear quarter index (firstSide index) _).trans (curve_gate_annihilates quarter index).1
  have firstInward (index : Cells.Equator.Index quarter) :
      0 < (coefficients index (firstSide index)).x * (terminal (original index)).x +
        (coefficients index (firstSide index)).y * (terminal (original index)).y :=
    (curve_gate_inward_signs quarter index).1.trans_eq (gate_linear quarter index (firstSide index) _).symm
  have lastZero (index : Cells.Equator.Index quarter) :
      (coefficients index (lastSide index)).x * (terminal (original index)).x +
        (coefficients index (lastSide index)).y * (terminal (original index)).y = 0 :=
    (gate_linear quarter index (lastSide index) _).trans (curve_gate_annihilates quarter index).2
  have lastInward (index : Cells.Equator.Index quarter) :
      0 < (coefficients index (lastSide index)).x * (initial (original index)).x +
        (coefficients index (lastSide index)).y * (initial (original index)).y :=
    (curve_gate_inward_signs quarter index).2.trans_eq (gate_linear quarter index (lastSide index) _).symm
  let chosen : value.SelectedIndex := ⟨value.cached.index, rfl⟩
  have slopesOriginal : ∀ (index : Fin (Octahedron.orders (Cells.Equator.vertex quarter)).corners.length)
      (side : Fin 2), Cells.Equator.slopes quarter vector index side =
        (coefficients index side).x * vector.x + (coefficients index side).y * vector.y :=
    fun index side => (gate_linear quarter index side vector).symm
  have orientations := curve_gate_orientation quarter
  exact value.sectorSelectionOfGates chosen (originalIndex quarter chosen.val)
    (fun index => initial (occurrence quarter index)) (fun index => terminal (occurrence quarter index))
    (firstSide chosen.val) (lastSide chosen.val) (coefficients chosen.val) vector (slopesOriginal chosen.val)
    (orientations chosen.val) (firstZero chosen.val) (firstInward chosen.val) (lastZero chosen.val)
    (lastInward chosen.val)

/-- Every original cached corner has its genuine positive common-chart ray orientation. -/
private theorem physical_orientations (quarter : Quadrant) (index : Index quarter) :
    0 < positionDeterminant (initial (occurrence quarter index)) (terminal (occurrence quarter index)) := by
  have original := rays (occurrence quarter index)
  have actual : positionDeterminant (initial (occurrence quarter index)) (terminal (occurrence quarter index)) =
      speed (slot (occurrence quarter index)) := by
    rewrite [original.1, original.2]
    have determinant := Quadrant.axis_determinant (rayQuarter (occurrence quarter index))
    calc
      _ = speed (slot (occurrence quarter index)) * positionDeterminant
          (Quadrant.axis (rayQuarter (occurrence quarter index)))
          (Quadrant.axis (Quadrant.next (rayQuarter (occurrence quarter index)))) := by
        dsimp only [positionDeterminant, scale]
        ring1
      _ = speed (slot (occurrence quarter index)) *
          ((Quadrant.axis (rayQuarter (occurrence quarter index))).x *
              (Quadrant.axis (Quadrant.next (rayQuarter (occurrence quarter index)))).y -
            (Quadrant.axis (rayQuarter (occurrence quarter index))).y *
              (Quadrant.axis (Quadrant.next (rayQuarter (occurrence quarter index)))).x) := by
        dsimp only [positionDeterminant]
        ring1
      _ = _ := (congrArg (fun value : Rational => speed (slot (occurrence quarter index)) * value)
        determinant).trans (by ring1)
  exact ((by decide : ∀ selected : Fin 2, 0 < speed selected) _).trans_eq actual.symm

/-- The original positive successor uses exactly its own positive initial speed at the same terminal ray. -/
public theorem physical_joined (quarter : Quadrant) (index : Index quarter) :
    initial (occurrence quarter (positiveSuccessor quarter index)) =
      scale (speed (slot (occurrence quarter (positiveSuccessor quarter index))))
        (terminal (occurrence quarter index)) := by
  have first := (rays (occurrence quarter (positiveSuccessor quarter index))).1
  have last := (rays (occurrence quarter index)).2
  rewrite [positiveSuccessor_quadrant] at first
  exact first.trans (congrArg (scale (speed (slot (occurrence quarter (positiveSuccessor quarter index))))) last.symm)

/-- A supplied original sector adopts scalar membership through its same cached ray equations. -/
private theorem contains_of_fields {form : Plane.Metric.Gram Rational}
    (sector : Triangles.Metric.Sector form) (first last vector : Point Rational)
    (firstOriginal : sector.corner.left = first) (lastOriginal : sector.corner.right = last)
    (inside : Plane.Sector.Contains first last vector) : sector.Contains vector := by
  change Plane.Sector.Contains sector.corner.left sector.corner.right vector
  rewrite [firstOriginal, lastOriginal]
  exact inside

/-- The same cached sector adopts membership of its original exact bounding rays. -/
private theorem contains_original (quarter : Quadrant) (index : Index quarter) (vector : Point Rational)
    (inside : Plane.Sector.Contains (initial (occurrence quarter index)) (terminal (occurrence quarter index)) vector) :
    ((sectors.get quarter).get index).Contains vector :=
  contains_of_fields (form := (metricData.get quarter).form) ((sectors.get quarter).get index)
    (initial (occurrence quarter index)) (terminal (occurrence quarter index)) vector
    (sector_fields quarter index).1 (sector_fields quarter index).2.1 inside

/-- Retain the actual physical closed-cone query and assign its true included half-open cached sector.

The original occurrence is kept away from its excluded terminal ray. On
that ray the exact positive original-link predecessor is used instead;
all original corner, metric, overlap-Jacobian and scan caches stay operands.
-/
public def ofPhysicalCover (quarter : Quadrant) (vector : Point Rational)
    (saved : Cells.Equator.Bounds quarter vector) (value : PhysicalCover quarter vector saved)
    (nonzero : vector ≠ ⟨0, 0⟩) :
    { index : Index quarter // ((sectors.get quarter).get index).Contains vector } :=
  let original := closedOccurrence quarter vector saved value
  let selected := Plane.Sector.ofClosed
    (fun index => initial (occurrence quarter index)) (fun index => terminal (occurrence quarter index))
    (positiveSuccessor quarter)
    (fun index => speed (slot (occurrence quarter (positiveSuccessor quarter index))))
    (physical_orientations quarter) (fun _ => (by decide : ∀ selected : Fin 2, 0 < speed selected) _)
    (physical_joined quarter) vector nonzero original
  ⟨selected.val, contains_original quarter selected.val vector selected.property⟩

/-- The physical selector retains the exact original closed occurrence or its genuine positive successor. -/
private theorem ofPhysicalCover_index (quarter : Quadrant) (vector : Point Rational)
    (saved : Cells.Equator.Bounds quarter vector) (value : PhysicalCover quarter vector saved)
    (nonzero : vector ≠ ⟨0, 0⟩) :
    (ofPhysicalCover quarter vector saved value nonzero).val =
      if 0 < positionDeterminant vector (terminal (occurrence quarter
          (closedOccurrence quarter vector saved value).val)) then
        (closedOccurrence quarter vector saved value).val
      else positiveSuccessor quarter (closedOccurrence quarter vector saved value).val := by
  dsimp only [ofPhysicalCover]
  exact Plane.Sector.ofClosed_index
    (fun index => initial (occurrence quarter index)) (fun index => terminal (occurrence quarter index))
    (positiveSuccessor quarter)
    (fun index => speed (slot (occurrence quarter (positiveSuccessor quarter index))))
    (physical_orientations quarter) (fun _ => (by decide : ∀ selected : Fin 2, 0 < speed selected) _)
    (physical_joined quarter) vector nonzero (closedOccurrence quarter vector saved value)

/-- The complete original cached sectors inherit the genuine positive predecessor ray incidence. -/
private theorem sector_joined (quarter : Quadrant) (index : Index quarter) :
    ((sectors.get quarter).get (positiveSuccessor quarter index)).corner.left =
      scale (speed (slot (occurrence quarter (positiveSuccessor quarter index))))
        ((sectors.get quarter).get index).corner.right :=
  (sector_fields quarter (positiveSuccessor quarter index)).1.trans
    ((physical_joined quarter index).trans (congrArg
      (scale (speed (slot (occurrence quarter (positiveSuccessor quarter index)))))
      (sector_fields quarter index).2.1.symm))

/-- The actual bounded occurrence list retains each of its original indices exactly once. -/
private theorem indices_distinct : ∀ quarter : Quadrant,
    (List.ofFn (fun index : Index quarter => index)).Nodup := by decide

/-- Every retained original bounded index belongs to that same original occurrence list. -/
private theorem index_member : ∀ (quarter : Quadrant) (index : Index quarter),
    index ∈ List.ofFn (fun selected : Index quarter => selected) := by
  intro quarter index
  exact Permutation.ofFn_mem (fun selected : Index quarter => selected) index

/-- The same original star slot retains its original bounded index in the physical gate family. -/
private def queryIndex (quarter : Quadrant) (index : Index quarter) : Cells.Equator.Index quarter :=
  ⟨index.val, Eq.mp (congrArg (fun count => index.val < count)
    ((link_length quarter).trans (Cells.Equator.length quarter).symm)) index.isLt⟩

/-- The physical and original cached-sector index views recover the same original slot. -/
private theorem original_queryIndex (quarter : Quadrant) (index : Index quarter) :
    originalIndex quarter (queryIndex quarter index) = index := by rfl

/-- Strict determinants of the same original cached rays give both actual signed gate first jets. -/
private theorem strict_slopes_of_determinants (quarter : Quadrant) (index : Index quarter) (vector : Point Rational)
    (strict : 0 < positionDeterminant (initial (occurrence quarter index)) vector ∧
      0 < positionDeterminant vector (terminal (occurrence quarter index))) :
    0 < Cells.Equator.slopes quarter vector (queryIndex quarter index) 0 ∧
      0 < Cells.Equator.slopes quarter vector (queryIndex quarter index) 1 := by
  let physical := queryIndex quarter index
  let original := occurrence quarter (originalIndex quarter physical)
  let firstSide : Fin 2 := if original.position.val = 1 then 1 else 0
  let lastSide : Fin 2 := if original.position.val = 1 then 0 else 1
  let coefficients (side : Fin 2) : Point Rational :=
    ⟨Cells.Equator.slopes quarter ⟨1, 0⟩ physical side,
      Cells.Equator.slopes quarter ⟨0, 1⟩ physical side⟩
  have data := gate_jet_data quarter physical
  have orientation : 0 < positionDeterminant (initial original) (terminal original) :=
    curve_gate_orientation quarter physical
  have speedPositive : 0 < speed (slot original) := orientation.trans_eq data.2.2.2.2
  have firstZero : (coefficients firstSide).x * (initial original).x +
      (coefficients firstSide).y * (initial original).y = 0 :=
    (gate_linear quarter physical firstSide _).trans data.1
  have firstInward : 0 < (coefficients firstSide).x * (terminal original).x +
      (coefficients firstSide).y * (terminal original).y :=
    (by decide : (0 : Rational) < 2).trans_eq
      ((gate_linear quarter physical firstSide _).trans data.2.1).symm
  have lastZero : (coefficients lastSide).x * (terminal original).x +
      (coefficients lastSide).y * (terminal original).y = 0 :=
    (gate_linear quarter physical lastSide _).trans data.2.2.1
  have lastInward : 0 < (coefficients lastSide).x * (initial original).x +
      (coefficients lastSide).y * (initial original).y :=
    (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) speedPositive).trans_eq
      ((gate_linear quarter physical lastSide _).trans data.2.2.2.1).symm
  have strictOriginal : 0 < positionDeterminant (initial original) vector ∧
      0 < positionDeterminant vector (terminal original) := by
    change 0 < positionDeterminant (initial (occurrence quarter (originalIndex quarter (queryIndex quarter index))))
      vector ∧ 0 < positionDeterminant vector
        (terminal (occurrence quarter (originalIndex quarter (queryIndex quarter index))))
    rewrite [original_queryIndex]
    exact strict
  have gates := Plane.Sector.strict_gate_values (initial original) (terminal original) coefficients
    firstSide lastSide vector orientation firstZero firstInward lastZero lastInward strictOriginal
  exact ⟨gates.1.trans_eq (gate_linear quarter physical 0 vector),
    gates.2.trans_eq (gate_linear quarter physical 1 vector)⟩

/-- Retained original quotient caches exclude strict overlap of the actual cached common-chart rays. -/
private theorem strict_determinants_disjoint (quarter : Quadrant) (vector : Point Rational)
    (saved : Cells.Equator.Bounds quarter vector)
    (radii : Purelib.Data.Vector Rational (Octahedron.orders (Cells.Equator.vertex quarter)).corners.length)
    (radiiOriginal : radii = Surfaces.Atlas.Chart.interiorRadii
      (Cells.Equator.slopes quarter vector) (Cells.Equator.errors quarter vector saved))
    (first last : Index quarter) (different : first ≠ last) :
    ¬ ((0 < positionDeterminant (initial (occurrence quarter first)) vector ∧
        0 < positionDeterminant vector (terminal (occurrence quarter first))) ∧
      (0 < positionDeterminant (initial (occurrence quarter last)) vector ∧
        0 < positionDeterminant vector (terminal (occurrence quarter last)))) := by
  have distinct : queryIndex quarter first ≠ queryIndex quarter last := by
    intro same
    exact different ((original_queryIndex quarter first).symm.trans
      ((congrArg (originalIndex quarter) same).trans (original_queryIndex quarter last)))
  intro overlap
  exact Cells.Equator.strict_slopes_disjoint quarter vector saved radii radiiOriginal
    (queryIndex quarter first) (queryIndex quarter last) distinct
      ⟨strict_slopes_of_determinants quarter first vector overlap.1,
        strict_slopes_of_determinants quarter last vector overlap.2⟩

/-- Independent original physical-cell separation proves uniqueness of the same old half-open sector caches.

The original overlap vector and cached rays determine one explicit finite
perturbation. Only the genuinely missing bounds for that new direction are
prepared, once; both occurrences use those same six-cache entries and the
same computed common step. No query, old scan or original cut-bound cache
is replayed or retargeted, and no full-turn claim is used.
-/
public theorem unique_of_physical_interiors (quarter : Quadrant) (first last : Index quarter)
    (vector : Point Rational) (before : ((sectors.get quarter).get first).Contains vector)
    (after : ((sectors.get quarter).get last).Contains vector) : first = last := by
  by_cases same : first = last
  · exact same
  · change Plane.Sector.Contains ((sectors.get quarter).get first).corner.left
      ((sectors.get quarter).get first).corner.right vector at before
    change Plane.Sector.Contains ((sectors.get quarter).get last).corner.left
      ((sectors.get quarter).get last).corner.right vector at after
    rewrite [(sector_fields quarter first).1, (sector_fields quarter first).2.1] at before
    rewrite [(sector_fields quarter last).1, (sector_fields quarter last).2.1] at after
    have separated (direction : Point Rational) :
        ¬ ((0 < positionDeterminant (initial (occurrence quarter first)) direction ∧
            0 < positionDeterminant direction (terminal (occurrence quarter first))) ∧
          (0 < positionDeterminant (initial (occurrence quarter last)) direction ∧
            0 < positionDeterminant direction (terminal (occurrence quarter last)))) := by
      intro overlap
      let saved := Cells.Equator.prepareBounds quarter direction
      let radii := Surfaces.Atlas.Chart.interiorRadii (Cells.Equator.slopes quarter direction)
        (Cells.Equator.errors quarter direction saved)
      exact strict_determinants_disjoint quarter direction saved radii rfl first last same overlap
    exact False.elim (Plane.Sector.disjoint_of_interiors_disjoint
      (initial (occurrence quarter first)) (terminal (occurrence quarter first))
      (initial (occurrence quarter last)) (terminal (occurrence quarter last))
      (physical_orientations quarter first) (physical_orientations quarter last) separated vector ⟨before, after⟩)

/-- Genuine physical coverage and independent cached-sector uniqueness calibrate the original complete positive star.

The retained pointwise metric, original corner caches and predecessor
incidence remain unchanged. The selected cut comes from the actual rich
physical coverage query and its derived first-jet gates. No old full-turn
claim, descending path winding, source period or Euler equality is used.
-/
public theorem word_of_physical_cover (quarter : Quadrant) (cut : Point Rational)
    (saved : Cells.Equator.Bounds quarter cut) (value : PhysicalCover quarter cut saved)
    (nonzero : cut ≠ ⟨0, 0⟩) :
    Lifted.sum (metricData.get quarter).positive.2
      (fun index : Index quarter => ((sectors.get quarter).get index).lifted (metricData.get quarter).positive)
      (List.ofFn (fun index : Index quarter => index)) = Lifted.fullTurn (metricData.get quarter).positive.2 := by
  let selected := ofPhysicalCover quarter cut saved value nonzero
  exact Triangles.Metric.Sector.lifted_sum_of_cover (metricData.get quarter).positive
    (fun index => (sectors.get quarter).get index) (positiveSuccessor quarter)
    (fun index => speed (slot (occurrence quarter (positiveSuccessor quarter index))))
    (List.ofFn (fun index : Index quarter => index)) (positiveSuccessor_permutation quarter)
    (fun _ _ => (by decide : ∀ selected : Fin 2, 0 < speed selected) _)
    (fun index _ => sector_joined quarter index) (indices_distinct quarter)
    cut nonzero selected.val (index_member quarter selected.val) selected.property
    (fun index _ inside => unique_of_physical_interiors quarter index selected.val cut inside selected.property)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator.Stars
