module

import Purelib.Geometry.Plane.Point.Vector.Pivot

import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.Dense.Basic
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Sign.Pair.Cut
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Geometry.Triangles.Metric

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Affine

import Purelib.Data.Rat.Sign.Jump
import Purelib.Geometry.Plane.Point.Vector.Pivot
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Data.Int.Arithmetic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Bounds.Horner
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Dense.Evaluation
import Purelib.LinearAlgebra.Coordinates2.Matrix.Interpolation
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Polynomial.Ascending.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Exact
import Purelib.Approximation.Gaussian.Equivalence

public import Purelib.Examples.Geometry.Sphere.Reference.Seams.Strips

/-!
# Reference Seams Occurrences on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Occurrences

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open EquatorialStrips
open RadialStrips

/-- Every original internal pair is one retained equatorial pair or one retained radial pair. -/
private theorem cell_cases (cell : Fin Octahedron.owner.internalEdges.length) :
    (∃ quarter : Quadrant, cell = equatorialCell quarter) ∨
      ∃ index : Fin 8, cell = RadialStrips.cells index := by
  let code : Fin 12 := ⟨cell.val, by
    exact (congrArg (fun size : Nat => cell.val < size) Octahedron.cell_counts.2).mp cell.isLt⟩
  have original : cell = Cells.edgeIndex code := Fin.ext rfl
  rewrite [original]
  refine Fin.cases ?_ (fun code => ?_) code
  · exact Or.inr ⟨0, rfl⟩
  refine Fin.cases ?_ (fun code => ?_) code
  · exact Or.inl ⟨0, rfl⟩
  refine Fin.cases ?_ (fun code => ?_) code
  · exact Or.inr ⟨1, rfl⟩
  refine Fin.cases ?_ (fun code => ?_) code
  · exact Or.inl ⟨1, rfl⟩
  refine Fin.cases ?_ (fun code => ?_) code
  · exact Or.inr ⟨2, rfl⟩
  refine Fin.cases ?_ (fun code => ?_) code
  · exact Or.inl ⟨2, rfl⟩
  refine Fin.cases ?_ (fun code => ?_) code
  · exact Or.inr ⟨3, rfl⟩
  refine Fin.cases ?_ (fun code => ?_) code
  · exact Or.inl ⟨3, rfl⟩
  refine Fin.cases ?_ (fun code => ?_) code
  · exact Or.inr ⟨4, rfl⟩
  refine Fin.cases ?_ (fun code => ?_) code
  · exact Or.inr ⟨5, rfl⟩
  refine Fin.cases ?_ (fun code => ?_) code
  · exact Or.inr ⟨6, rfl⟩
  refine Fin.cases ?_ (fun code => ?_) code
  · exact Or.inr ⟨7, rfl⟩
  exact Fin.elim0 code

/-- The four equatorial pairs and eight radial pairs select disjoint original internal cells. -/
private theorem pair_disjoint (quarter : Quadrant) (index : Fin 8) :
    equatorialCell quarter ≠ RadialStrips.cells index :=
  (by decide : ∀ quarter : Quadrant, ∀ index : Fin 8,
    equatorialCell quarter ≠ RadialStrips.cells index) quarter index

/-- The primary face's middle side is the original forward equatorial occurrence. -/
private theorem primary_equatorial_slot : ∀ quarter : Quadrant,
    Octahedron.surface.incidence.slot ⟨Cells.primaryFace quarter, 1⟩ =
      .interior (equatorialCell quarter) false := by decide

/-- The opposite face's middle side retains the reflected equatorial pair and original reverse bit. -/
private theorem opposite_equatorial_slot : ∀ quarter : Quadrant,
    Octahedron.surface.incidence.slot ⟨Cells.oppositeFace quarter, 1⟩ =
      .interior (equatorialCell (Quadrant.reflected quarter)) true := by decide

/-- The primary outgoing radial side retains its actual radial pair and orientation. -/
private theorem primary_radial_out_slot : ∀ quarter : Quadrant,
    Octahedron.surface.incidence.slot ⟨Cells.primaryFace quarter, 0⟩ =
      .interior (RadialStrips.cells ⟨quarter.val, by have bound := quarter.isLt; omega0⟩)
        (if quarter.val = 0 then false else true) := by decide

/-- The primary incoming radial side retains the next ray's actual pair and orientation. -/
private theorem primary_radial_in_slot : ∀ quarter : Quadrant,
    Octahedron.surface.incidence.slot ⟨Cells.primaryFace quarter, 2⟩ =
      .interior (RadialStrips.cells ⟨(Quadrant.next quarter).val, by
        have bound := (Quadrant.next quarter).isLt; omega0⟩)
        (if quarter.val = 3 then true else false) := by decide

/-- The opposite outgoing radial side retains its own hemisphere's actual pair and orientation. -/
private theorem opposite_radial_out_slot : ∀ quarter : Quadrant,
    Octahedron.surface.incidence.slot ⟨Cells.oppositeFace quarter, 0⟩ =
      .interior (RadialStrips.cells ⟨4 + quarter.val, by have bound := quarter.isLt; omega0⟩)
        (if quarter.val = 0 then false else true) := by decide

/-- The opposite incoming radial side retains the next ray's actual pair and orientation. -/
private theorem opposite_radial_in_slot : ∀ quarter : Quadrant,
    Octahedron.surface.incidence.slot ⟨Cells.oppositeFace quarter, 2⟩ =
      .interior (RadialStrips.cells ⟨4 + (Quadrant.next quarter).val, by
        have bound := (Quadrant.next quarter).isLt; omega0⟩)
        (if quarter.val = 3 then true else false) := by decide

/-- Every original face-side occurrence keeps its checked source or target corner in the Eq/Rad partition.

The original slot and its reverse bit are retained, so this assignment selects
an existing occurrence rather than matching endpoints or copying a scan bank.
-/
private theorem corner_cases (corner : Corner Octahedron.owner) :
    (∃ quarter : Quadrant, ∃ reversed : Bool,
      Octahedron.surface.incidence.slot corner = .interior (equatorialCell quarter) reversed ∧
        corner = Cells.seamCorner (equatorialCell quarter) reversed) ∨
    (∃ index : Fin 8, ∃ reversed : Bool,
      Octahedron.surface.incidence.slot corner = .interior (RadialStrips.cells index) reversed ∧
        corner = Cells.seamCorner (RadialStrips.cells index) reversed) := by
  have recovered := Octahedron.surface.incidence.corner_slot corner
  cases original : Octahedron.surface.incidence.slot corner with
  | boundary index =>
    have impossible : index.val < 0 :=
      (congrArg (fun size : Nat => index.val < size) Octahedron.cell_counts.1).mp index.isLt
    exact False.elim (Nat.not_lt_zero index.val impossible)
  | interior cell reversed =>
    rewrite [original] at recovered
    rcases cell_cases cell with ⟨quarter, same⟩ | ⟨index, same⟩
    · apply Or.inl
      exact ⟨quarter, reversed, congrArg (fun value => Slot.interior value reversed) same,
        recovered.symm.trans (congrArg (fun value => Cells.seamCorner value reversed) same)⟩
    · apply Or.inr
      exact ⟨index, reversed, congrArg (fun value => Slot.interior value reversed) same,
        recovered.symm.trans (congrArg (fun value => Cells.seamCorner value reversed) same)⟩

/-- The exact existing leaf type at one original side, including its original coefficient and floor indices. -/
private def LeafAt (corner : Corner Octahedron.owner) : Type 1 :=
  if corner.position.val = 1 then
    if corner.face.val < 4 then
      Grid.LeafData (Orientation.sourceCoordinatesForward (Cells.quadrant corner.face) 0)
        (Orientation.sourceCoordinatesForward (Cells.quadrant corner.face) 1) Box.unit ((1 / 2) ^ 2)
    else
      Grid.LeafData (Orientation.imageCoordinatesForward (Quadrant.reflected (Cells.quadrant corner.face)) 0)
        (Orientation.imageCoordinatesForward (Quadrant.reflected (Cells.quadrant corner.face)) 1) Box.unit ((1 / 2) ^ 2)
  else
    Grid.LeafData (Chords.coordinateBanks (Chords.rayIndex corner) 0)
      (Chords.coordinateBanks (Chords.rayIndex corner) 1) Box.unit 2

/-- Select the supplied complete leaf itself; every branch returns an existing retained bank. -/
private def leafAt (corner : Corner Octahedron.owner) : LeafAt corner :=
  if middle : corner.position.val = 1 then
    if primary : corner.face.val < 4 then by
      dsimp only [LeafAt]
      rewrite [ite_eq_left middle, ite_eq_left primary]
      exact Orientation.sourceLeavesForward.get (Cells.quadrant corner.face)
    else by
      dsimp only [LeafAt]
      rewrite [ite_eq_left middle, ite_eq_right primary]
      exact Orientation.imageLeavesForward.get (Quadrant.reflected (Cells.quadrant corner.face))
  else by
    dsimp only [LeafAt]
    rewrite [ite_eq_right middle]
    exact (Chords.leaves.get (Chords.rayIndex corner)).val

/-- Select the retained native-forward or common-radial path bank at this original face-side occurrence. -/
@[expose] public def pathsAt (corner : Corner Octahedron.owner) : Paths Quadrilateral.disk :=
  if corner.position.val = 1 then
    if corner.face.val < 4 then (Orientation.sourceLeavesForward.get (Cells.quadrant corner.face)).originalPaths
    else (Orientation.imageLeavesForward.get (Quadrant.reflected (Cells.quadrant corner.face))).originalPaths
  else (Chords.leaves.get (Chords.rayIndex corner)).val.originalPaths

/-- Select the same complete cached comparison bank without rebuilding a leaf or rescanning an edge. -/
@[expose] public def comparisonsAt (corner : Corner Octahedron.owner) : Comparisons (pathsAt corner) 1 :=
  if middle : corner.position.val = 1 then
    if primary : corner.face.val < 4 then by
      dsimp only [pathsAt]
      rewrite [ite_eq_left middle, ite_eq_left primary]
      exact (Orientation.sourceLeavesForward.get (Cells.quadrant corner.face)).originalComparisons
    else by
      dsimp only [pathsAt]
      rewrite [ite_eq_left middle, ite_eq_right primary]
      exact (Orientation.imageLeavesForward.get
        (Quadrant.reflected (Cells.quadrant corner.face))).originalComparisons
  else by
    dsimp only [pathsAt]
    rewrite [ite_eq_right middle]
    exact (Chords.leaves.get (Chords.rayIndex corner)).val.originalComparisons

/-- Read the original slot's complete leaf with all original paths, scans and filling certificates. -/
private abbrev leaf (slot : Slot Octahedron.owner) := leafAt (Octahedron.surface.incidence.corner slot)

/-- Read the original slot's path bank through its actual inverse incidence corner. -/
public abbrev paths (slot : Slot Octahedron.owner) := pathsAt (Octahedron.surface.incidence.corner slot)

/-- Read the original slot's completed comparison bank through the same retained corner. -/
public abbrev comparisons (slot : Slot Octahedron.owner) := comparisonsAt (Octahedron.surface.incidence.corner slot)

/-- Read one actual strip side without materializing another path bank. -/
public abbrev side (slot : Slot Octahedron.owner) (boundary : Fin 4) :=
  path (paths slot) (.boundary boundary)

/-- Read the same actual side's completed comparison and all of its original scan caches. -/
public abbrev scan (slot : Slot Octahedron.owner) (boundary : Fin 4) :=
  comparison (comparisons slot) (.boundary boundary)

/-- The primary equatorial occurrence keeps the exact supplied native-forward path-bank pointer. -/
private theorem primary_paths_original (quarter : Quadrant) :
    pathsAt ⟨Cells.primaryFace quarter, 1⟩ = (Orientation.sourceLeavesForward.get quarter).originalPaths := by
  dsimp only [pathsAt]
  rewrite [ite_eq_left (show (1 : Fin 3).val = 1 from rfl),
    ite_eq_left (show (Cells.primaryFace quarter).val < 4 from quarter.isLt), Cells.quadrant_primary]
  rfl

/-- The paired opposite occurrence keeps its actual negative-reference native-forward path bank. -/
private theorem opposite_paths_original (quarter : Quadrant) :
    pathsAt ⟨Cells.oppositeFace (Quadrant.reflected quarter), 1⟩ =
      (Orientation.imageLeavesForward.get quarter).originalPaths := by
  have opposite : ¬ (Cells.oppositeFace (Quadrant.reflected quarter)).val < 4 := by
    change ¬ 4 + (Quadrant.reflected quarter).val < 4
    omega0
  dsimp only [pathsAt]
  rewrite [ite_eq_left (show (1 : Fin 3).val = 1 from rfl), ite_eq_right opposite,
    Cells.quadrant_opposite, Quadrant.reflected_reflected]
  rfl

/-- Every radial occurrence reads its existing common numeric leaf through the same signed-ray index. -/
private theorem radial_paths_original (corner : Corner Octahedron.owner) (radial : corner.position.val ≠ 1) :
    pathsAt corner = (Chords.leaves.get (Chords.rayIndex corner)).val.originalPaths := by
  dsimp only [pathsAt]
  rewrite [ite_eq_right radial]
  rfl

universe u

/-- Equality transport retains the complete supplied comparison value. -/
private theorem transport_original {first last : Sort u} (same : first = last) (value : last) :
    HEq (Eq.mpr same value) value := by
  cases same
  rfl

/-- The primary complete-leaf getter retains the exact supplied native-forward owner. -/
private theorem primary_leaf_original (quarter : Quadrant) :
    HEq (leafAt ⟨Cells.primaryFace quarter, 1⟩) (Orientation.sourceLeavesForward.get quarter) := by
  dsimp only [leafAt, LeafAt]
  simp only [dite_eq_left (show (1 : Fin 3).val = 1 from rfl),
    dite_eq_left (show (Cells.primaryFace quarter).val < 4 from quarter.isLt), -eq_self, -iff_self]
  apply HEq.trans (transport_original _ _)
  apply HEq.trans (transport_original _ _)
  rewrite [Cells.quadrant_primary]
  rfl

/-- The opposite complete-leaf getter retains its actual signed native-forward owner. -/
private theorem opposite_leaf_original (quarter : Quadrant) :
    HEq (leafAt ⟨Cells.oppositeFace (Quadrant.reflected quarter), 1⟩)
      (Orientation.imageLeavesForward.get quarter) := by
  have opposite : ¬ (Cells.oppositeFace (Quadrant.reflected quarter)).val < 4 := by
    change ¬ 4 + (Quadrant.reflected quarter).val < 4
    omega0
  dsimp only [leafAt, LeafAt]
  simp only [dite_eq_left (show (1 : Fin 3).val = 1 from rfl), dite_eq_right opposite, -eq_self, -iff_self]
  apply HEq.trans (transport_original _ _)
  apply HEq.trans (transport_original _ _)
  rewrite [Cells.quadrant_opposite, Quadrant.reflected_reflected]
  rfl

/-- Every radial leaf getter returns the original common numeric leaf without reconstructing it. -/
private theorem radial_leaf_original (corner : Corner Octahedron.owner) (radial : corner.position.val ≠ 1) :
    HEq (leafAt corner) (Chords.leaves.get (Chords.rayIndex corner)).val := by
  dsimp only [leafAt, LeafAt]
  simp only [dite_eq_right radial, -eq_self, -iff_self]
  exact transport_original _ _

/-- The primary getter preserves the complete original comparison bank and its dependent path owner. -/
private theorem primary_comparisons_original (quarter : Quadrant) :
    HEq (comparisonsAt ⟨Cells.primaryFace quarter, 1⟩)
      (Orientation.sourceLeavesForward.get quarter).originalComparisons := by
  dsimp only [comparisonsAt, pathsAt]
  simp only [dite_eq_left (show (1 : Fin 3).val = 1 from rfl),
    dite_eq_left (show (Cells.primaryFace quarter).val < 4 from quarter.isLt), -eq_self, -iff_self]
  apply HEq.trans (transport_original _ _)
  apply HEq.trans (transport_original _ _)
  rewrite [Cells.quadrant_primary]
  rfl

/-- The opposite getter preserves all original signed native comparison caches. -/
private theorem opposite_comparisons_original (quarter : Quadrant) :
    HEq (comparisonsAt ⟨Cells.oppositeFace (Quadrant.reflected quarter), 1⟩)
      (Orientation.imageLeavesForward.get quarter).originalComparisons := by
  have opposite : ¬ (Cells.oppositeFace (Quadrant.reflected quarter)).val < 4 := by
    change ¬ 4 + (Quadrant.reflected quarter).val < 4
    omega0
  dsimp only [comparisonsAt, pathsAt]
  simp only [dite_eq_left (show (1 : Fin 3).val = 1 from rfl), dite_eq_right opposite, -eq_self, -iff_self]
  apply HEq.trans (transport_original _ _)
  apply HEq.trans (transport_original _ _)
  rewrite [Cells.quadrant_opposite, Quadrant.reflected_reflected]
  rfl

/-- The radial getter preserves the original complete leaf comparison bank after dependent transport. -/
private theorem radial_comparisons_original (corner : Corner Octahedron.owner) (radial : corner.position.val ≠ 1) :
    HEq (comparisonsAt corner) (Chords.leaves.get (Chords.rayIndex corner)).val.originalComparisons := by
  dsimp only [comparisonsAt, pathsAt]
  simp only [dite_eq_right radial, -eq_self, -iff_self]
  exact transport_original _ _

/-- The checked inverse incidence retains the complete same original face-side leaf. -/
private theorem leaf_corner (corner : Corner Octahedron.owner) :
    HEq (leaf (Octahedron.surface.incidence.slot corner)) (leafAt corner) := by
  dsimp only [leaf]
  rewrite [Octahedron.surface.incidence.corner_slot]
  rfl

/-- The checked slot assignment preserves the original face-side path bank in every one of the 24 occurrences. -/
public theorem paths_corner (corner : Corner Octahedron.owner) :
    paths (Octahedron.surface.incidence.slot corner) = pathsAt corner := by
  dsimp only [paths]
  rewrite [Octahedron.surface.incidence.corner_slot]
  rfl

/-- The checked inverse slot transport preserves the entire same completed comparison bank. -/
public theorem comparisons_corner (corner : Corner Octahedron.owner) :
    HEq (comparisons (Octahedron.surface.incidence.slot corner)) (comparisonsAt corner) := by
  dsimp only [comparisons]
  rewrite [Octahedron.surface.incidence.corner_slot]
  rfl

/-- Every selected original path keeps its retained canonical unit parameter endpoints. -/
public theorem unitsAt (corner : Corner Octahedron.owner) : UnitParameters (pathsAt corner) := by
  dsimp only [pathsAt]
  split
  · split
    · exact (Orientation.sourceLeavesForward.get (Cells.quadrant corner.face)).law.2.1
    · exact (Orientation.imageLeavesForward.get
        (Quadrant.reflected (Cells.quadrant corner.face))).law.2.1
  · exact (Chords.leaves.get (Chords.rayIndex corner)).val.law.2.1

/-- Every original slot's selected strip side retains its actual unit path interval. -/
private theorem side_unit (slot : Slot Octahedron.owner) (boundary : Fin 4) :
    (side slot boundary).start = 0 ∧ (side slot boundary).stop = 1 :=
  unitsAt _ (.boundary boundary)

/-- The same completed selected comparison retains both actual unit normalization endpoints. -/
public theorem scan_unit (slot : Slot Octahedron.owner) (boundary : Fin 4) :
    (scan slot boundary).interval.lower = 0 ∧ (scan slot boundary).interval.upper = 1 :=
  ⟨(scan slot boundary).start_eq.trans (side_unit slot boundary).1,
    (scan slot boundary).stop_eq.trans (side_unit slot boundary).2⟩

/-- Exact original path and bank retention transports a single completed side comparison. -/
public theorem scan_original {first last : Paths Quadrilateral.disk}
    (firstBank : Comparisons first 1) (lastBank : Comparisons last 1)
    (same : first = last) (retained : HEq firstBank lastBank) (boundary : Fin 4) :
    HEq (comparison firstBank (.boundary boundary)) (comparison lastBank (.boundary boundary)) := by
  cases same
  cases (eq_of_heq retained)
  rfl

/-- The forward equatorial slot selects its same complete native-forward path bank. -/
private theorem source_paths (quarter : Quadrant) :
    paths (.interior (equatorialCell quarter) false) = (Orientation.sourceLeavesForward.get quarter).originalPaths := by
  have selected := paths_corner ⟨Cells.primaryFace quarter, 1⟩
  rewrite [primary_equatorial_slot] at selected
  exact selected.trans (primary_paths_original quarter)

/-- The reverse equatorial slot selects its same negative-reference native-forward path bank. -/
private theorem image_paths (quarter : Quadrant) :
    paths (.interior (equatorialCell quarter) true) = (Orientation.imageLeavesForward.get quarter).originalPaths := by
  have selected := paths_corner ⟨Cells.oppositeFace (Quadrant.reflected quarter), 1⟩
  rewrite [opposite_equatorial_slot, Quadrant.reflected_reflected] at selected
  exact selected.trans (opposite_paths_original quarter)

/-- The forward equatorial slot preserves every original completed comparison and controller. -/
private theorem source_comparisons (quarter : Quadrant) :
    HEq (comparisons (.interior (equatorialCell quarter) false))
      (Orientation.sourceLeavesForward.get quarter).originalComparisons := by
  have selected := comparisons_corner ⟨Cells.primaryFace quarter, 1⟩
  rewrite [primary_equatorial_slot] at selected
  exact selected.trans (primary_comparisons_original quarter)

/-- The reverse equatorial slot preserves the original signed comparison bank after incidence transport. -/
private theorem image_comparisons (quarter : Quadrant) :
    HEq (comparisons (.interior (equatorialCell quarter) true))
      (Orientation.imageLeavesForward.get quarter).originalComparisons := by
  have selected := comparisons_corner ⟨Cells.oppositeFace (Quadrant.reflected quarter), 1⟩
  rewrite [opposite_equatorial_slot, Quadrant.reflected_reflected] at selected
  exact selected.trans (opposite_comparisons_original quarter)

/-- Every forward equatorial side is its same original native-forward polynomial path. -/
public theorem source_side (quarter : Quadrant) (boundary : Fin 4) :
    side (.interior (equatorialCell quarter) false) boundary = Orientation.sourceSideForward quarter boundary :=
  congrArg (fun retained : Paths Quadrilateral.disk => path retained (.boundary boundary)) (source_paths quarter)

/-- Every reverse equatorial side retains its actual negative-reference polynomial coefficients. -/
public theorem image_side (quarter : Quadrant) (boundary : Fin 4) :
    side (.interior (equatorialCell quarter) true) boundary = Orientation.imageSideForward quarter boundary :=
  congrArg (fun retained : Paths Quadrilateral.disk => path retained (.boundary boundary)) (image_paths quarter)

/-- Every forward equatorial comparison is the supplied complete original side comparison. -/
public theorem source_scan (quarter : Quadrant) (boundary : Fin 4) :
    HEq (scan (.interior (equatorialCell quarter) false) boundary)
      (Orientation.sourceScanForward quarter boundary) :=
  scan_original _ _ (source_paths quarter) (source_comparisons quarter) boundary

/-- Every reverse equatorial comparison retains its original scan, cuts, normalization and controller. -/
public theorem image_scan (quarter : Quadrant) (boundary : Fin 4) :
    HEq (scan (.interior (equatorialCell quarter) true) boundary)
      (Orientation.imageScanForward quarter boundary) :=
  scan_original _ _ (image_paths quarter) (image_comparisons quarter) boundary

/-- The radial source occurrence selects the original common leaf's entire path bank. -/
private theorem radial_source_paths (index : Fin 8) :
    paths (.interior (RadialStrips.cells index) false) =
      (Chords.leaves.get (Chords.rayIndex (RadialStrips.sourceCorner index))).val.originalPaths := by
  exact radial_paths_original _ (RadialStrips.radial index).1

/-- The radial target occurrence retains its own original common ray and orientation. -/
private theorem radial_image_paths (index : Fin 8) :
    paths (.interior (RadialStrips.cells index) true) =
      (Chords.leaves.get (Chords.rayIndex (RadialStrips.imageCorner index))).val.originalPaths := by
  exact radial_paths_original _ (RadialStrips.radial index).2.1

/-- The radial source occurrence retains all six completed comparisons of its same common leaf. -/
private theorem radial_source_comparisons (index : Fin 8) :
    HEq (comparisons (.interior (RadialStrips.cells index) false))
      (Chords.leaves.get (Chords.rayIndex (RadialStrips.sourceCorner index))).val.originalComparisons := by
  exact radial_comparisons_original _ (RadialStrips.radial index).1

/-- The radial target occurrence retains all six original comparisons without a source/target cache identification. -/
private theorem radial_image_comparisons (index : Fin 8) :
    HEq (comparisons (.interior (RadialStrips.cells index) true))
      (Chords.leaves.get (Chords.rayIndex (RadialStrips.imageCorner index))).val.originalComparisons := by
  exact radial_comparisons_original _ (RadialStrips.radial index).2.1

/-- The selected radial source physical side is its exact retained common polynomial. -/
public theorem radial_source_side (index : Fin 8) :
    side (.interior (RadialStrips.cells index) false) 3 =
      Chords.physical (Chords.rayIndex (RadialStrips.sourceCorner index)) :=
  congrArg (fun retained : Paths Quadrilateral.disk => path retained (.boundary ⟨3, by decide⟩))
    (radial_source_paths index)

/-- The selected radial target physical side is its own retained signed common polynomial. -/
public theorem radial_image_side (index : Fin 8) :
    side (.interior (RadialStrips.cells index) true) 3 =
      Chords.physical (Chords.rayIndex (RadialStrips.imageCorner index)) :=
  congrArg (fun retained : Paths Quadrilateral.disk => path retained (.boundary ⟨3, by decide⟩))
    (radial_image_paths index)

/-- The selected radial source physical comparison is the same completed original four-ray-bank entry. -/
public theorem radial_source_scan (index : Fin 8) :
    HEq (scan (.interior (RadialStrips.cells index) false) 3) (Chords.sourceScan index) := by
  have retained := scan_original _ _ (radial_source_paths index) (radial_source_comparisons index) 3
  apply retained.trans
  dsimp only [Chords.sourceScan, Chords.comparisons]
  rewrite [Purelib.Data.Vector.DependentVector.ofFn_get]
  rfl

/-- The selected radial target physical comparison preserves its exact completed original pointer. -/
public theorem radial_image_scan (index : Fin 8) :
    HEq (scan (.interior (RadialStrips.cells index) true) 3) (Chords.imageScan index) := by
  have retained := scan_original _ _ (radial_image_paths index) (radial_image_comparisons index) 3
  apply retained.trans
  dsimp only [Chords.imageScan, Chords.comparisons]
  rewrite [Purelib.Data.Vector.DependentVector.ofFn_get]
  rfl

/-- Exact same-path comparison transport preserves every proposition about the retained completed scan. -/
public theorem scan_property {firstEdge lastEdge : PolynomialEdge}
    (first : Comparison firstEdge (1 : Rational)) (last : Comparison lastEdge (1 : Rational))
    (same : firstEdge = lastEdge) (retained : HEq first last)
    (property : (edge : PolynomialEdge) → Comparison edge (1 : Rational) → Prop)
    (original : property lastEdge last) : property firstEdge first := by
  cases same
  cases (eq_of_heq retained)
  exact original

/-- The selected source side keeps the original physical velocity at its actual native time and frame clearing. -/
private theorem source_velocity (quarter : Quadrant) (time : Rational) :
    Path.value (side (.interior (equatorialCell quarter) false) 3) 1 time =
      EquatorialStrips.sourceMultipliers quarter * Path.value (Ordinary.Scans.views quarter).edge 1 time := by
  rewrite [source_side]
  exact Orientation.source_native_velocity quarter time

/-- The selected target side keeps the actual nonlinear common-time velocity, reflection and native outgoing sign. -/
private theorem image_velocity (quarter : Quadrant) (time : Rational) :
    Path.value (side (.interior (equatorialCell quarter) true) 3) 1 time =
      -(EquatorialStrips.imageMultipliers quarter *
        Path.value (CommonTime.preparations.get quarter).edge 1 (1 - time)) := by
  rewrite [image_side]
  exact Orientation.image_native_velocity quarter time

/-- The selected radial source retains the same whole signed ray in its original face's common chord frame. -/
private theorem radial_source_value (index : Fin 8) (time : Rational) :
    Path.value (side (.interior (RadialStrips.cells index) false) 3) 1 time =
      (⟨(Chords.ray (RadialStrips.sourceCorner index)).x,
        (Chords.ray (RadialStrips.sourceCorner index)).y⟩ : Pair Rational 1) := by
  rewrite [radial_source_side, Chords.physical_value, ← Chords.ray_original _ (RadialStrips.radial index).1]
  rfl

/-- The selected radial target retains its own whole signed ray and distinct opposite frame. -/
private theorem radial_image_value (index : Fin 8) (time : Rational) :
    Path.value (side (.interior (RadialStrips.cells index) true) 3) 1 time =
      (⟨(Chords.ray (RadialStrips.imageCorner index)).x,
        (Chords.ray (RadialStrips.imageCorner index)).y⟩ : Pair Rational 1) := by
  rewrite [radial_image_side, Chords.physical_value, ← Chords.ray_original _ (RadialStrips.radial index).2.1]
  rfl

/-- The selected source physical comparison retains its full inverse lift, both endpoint carries and raw correction. -/
private theorem source_readings (quarter : Quadrant) :
    Orientation.ScanReflection (EquatorialStrips.sourceComparison quarter)
      (scan (.interior (equatorialCell quarter) false) 3) 1 :=
  scan_property _ _ (source_side quarter 3) (source_scan quarter 3)
    (fun _ actual => Orientation.ScanReflection (EquatorialStrips.sourceComparison quarter) actual 1)
    (Orientation.source_physical_reading_forward quarter)

/-- The selected target keeps the full signed inverse reading and negative-phase raw endpoint terms. -/
private theorem image_readings (quarter : Quadrant) :
    Orientation.ScanReflection (EquatorialStrips.imageComparison quarter)
      (scan (.interior (equatorialCell quarter) true) 3) (-1) :=
  scan_property _ _ (image_side quarter 3) (image_scan quarter 3)
    (fun _ actual => Orientation.ScanReflection (EquatorialStrips.imageComparison quarter) actual (-1))
    (Orientation.image_physical_reading_forward quarter)

/-- Every selected radial pair retains its actual common-frame transition and full inverse/carry/raw scan tuple.

The phase is the retained image-to-source factor ratio, with the genuine
negative velocity incidence. No phase scan or phase-sum-zero is supplied.
-/
private theorem radial_readings (index : Fin 8) :
    Orientation.ScanReflection (scan (.interior (RadialStrips.cells index) false) 3)
      (scan (.interior (RadialStrips.cells index) true) 3) (-(Chords.Pairs.phase index)) := by
  have image : Orientation.ScanReflection (Chords.sourceScan index)
      (scan (.interior (RadialStrips.cells index) true) 3) (-(Chords.Pairs.phase index)) :=
    scan_property _ _ (radial_image_side index) (radial_image_scan index)
      (fun _ actual => Orientation.ScanReflection (Chords.sourceScan index) actual (-(Chords.Pairs.phase index)))
      (Chords.Pairs.readings index)
  exact scan_property _ _ (radial_source_side index) (radial_source_scan index)
    (fun _ actual => Orientation.ScanReflection actual
      (scan (.interior (RadialStrips.cells index) true) 3) (-(Chords.Pairs.phase index))) image

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Select the exact original coefficient pair of this native-oriented face-side strip. -/
public def coordinatesAt (corner : Corner Octahedron.owner) : VectorData (Sparse Rational 2) 2 :=
  if corner.position.val = 1 then
    if corner.face.val < 4 then Orientation.sourceCoordinatesForward (Cells.quadrant corner.face)
    else Orientation.imageCoordinatesForward (Quadrant.reflected (Cells.quadrant corner.face))
  else Chords.coordinateBanks (Chords.rayIndex corner)

/-- Retain the original squared coordinate floor attached to each selected complete leaf. -/
public def floorAt (corner : Corner Octahedron.owner) : Rational :=
  if corner.position.val = 1 then (1 / 2) ^ 2 else 2

/-- Select the original native-forward matrix family, retaining the actual reflection and common-radial identity. -/
@[expose] public def matricesAt (corner : Corner Octahedron.owner) (time : Rational) : Matrix Rational :=
  if corner.position.val = 1 then
    if corner.face.val < 4 then sourceMatrices (Cells.quadrant corner.face) (1 - time)
    else imageMatrices (Quadrant.reflected (Cells.quadrant corner.face)) (1 - time)
  else RadialStrips.matrices time

/-- Select the same original signed reference vector, including the negative native opposite equatorial chord. -/
public def vectorAt (corner : Corner Octahedron.owner) : Point Rational :=
  if corner.position.val = 1 then
    if corner.face.val < 4 then EquatorialStrips.sourceVector (Cells.quadrant corner.face)
    else Orientation.imageReferencesForward (Quadrant.reflected (Cells.quadrant corner.face))
  else Chords.rays (Chords.rayIndex corner)

/-- Each selected original polynomial pair realizes its actual whole matrix family on the same signed reference. -/
public theorem realizationAt (corner : Corner Octahedron.owner) :
    Strip.Realization (matricesAt corner) (vectorAt corner) (coordinatesAt corner) := by
  intro point
  by_cases middle : corner.position.val = 1
  · by_cases primary : corner.face.val < 4
    · dsimp only [matricesAt, vectorAt, coordinatesAt]
      simp only [ite_eq_left middle, ite_eq_left primary]
      exact Orientation.source_realization_forward _ point
    · dsimp only [matricesAt, vectorAt, coordinatesAt]
      simp only [ite_eq_left middle, ite_eq_right primary]
      exact Orientation.image_realization_forward _ point
  · dsimp only [matricesAt, vectorAt, coordinatesAt]
    simp only [ite_eq_right middle]
    exact Chords.common_realization _ point

/-- Reindex the same complete leaf through equal coefficient pairs and equal squared floors. -/
public def reindexLeaf {first last : VectorData (Sparse Rational 2) 2} {before after : Rational}
    (retained : Grid.LeafData (first 0) (first 1) Box.unit before)
    (coefficients : first = last) (floor : before = after) :
    Grid.LeafData (last 0) (last 1) Box.unit after := by
  cases coefficients
  cases floor
  exact retained

/-- Reindexing preserves the entire original leaf value. -/
private theorem reindex_original {first last : VectorData (Sparse Rational 2) 2} {before after : Rational}
    (retained : Grid.LeafData (first 0) (first 1) Box.unit before)
    (coefficients : first = last) (floor : before = after) :
    HEq (reindexLeaf retained coefficients floor) retained := by
  cases coefficients
  cases floor
  rfl

/-- Reindexing retains every original vertex, path and completed comparison-bank pointer. -/
private theorem reindex_fields {first last : VectorData (Sparse Rational 2) 2} {before after : Rational}
    (retained : Grid.LeafData (first 0) (first 1) Box.unit before)
    (coefficients : first = last) (floor : before = after) :
    (reindexLeaf retained coefficients floor).vertices = retained.vertices ∧
      (reindexLeaf retained coefficients floor).originalPaths = retained.originalPaths ∧
        HEq (reindexLeaf retained coefficients floor).originalComparisons retained.originalComparisons := by
  cases coefficients
  cases floor
  exact ⟨rfl, rfl, HEq.rfl⟩

/-- Select the same original leaf at the explicit uniform coefficient and floor indices. -/
@[expose] public def leafInCoordinatesAt (corner : Corner Octahedron.owner) :
    Grid.LeafData (coordinatesAt corner 0) (coordinatesAt corner 1) Box.unit (floorAt corner) :=
  if middle : corner.position.val = 1 then
    if primary : corner.face.val < 4 then
      reindexLeaf (Orientation.sourceLeavesForward.get (Cells.quadrant corner.face))
        (by
          dsimp only [coordinatesAt]
          simp only [ite_eq_left middle, ite_eq_left primary, -eq_self, -iff_self]
          rfl)
        (by dsimp only [floorAt]; rewrite [ite_eq_left middle]; rfl)
    else
      reindexLeaf (Orientation.imageLeavesForward.get (Quadrant.reflected (Cells.quadrant corner.face)))
        (by
          dsimp only [coordinatesAt]
          simp only [ite_eq_left middle, ite_eq_right primary, -eq_self, -iff_self]
          rfl)
        (by dsimp only [floorAt]; rewrite [ite_eq_left middle]; rfl)
  else
    reindexLeaf (Chords.leaves.get (Chords.rayIndex corner)).val
      (by dsimp only [coordinatesAt]; rewrite [ite_eq_right middle]; rfl)
      (by dsimp only [floorAt]; rewrite [ite_eq_right middle]; rfl)

/-- The primary native side selects its same original complete leaf at the uniform indices. -/
private theorem leaf_primary (corner : Corner Octahedron.owner) (middle : corner.position.val = 1)
    (primary : corner.face.val < 4) :
    leafInCoordinatesAt corner =
      reindexLeaf (Orientation.sourceLeavesForward.get (Cells.quadrant corner.face))
        (by
          dsimp only [coordinatesAt]
          simp only [ite_eq_left middle, ite_eq_left primary, -eq_self, -iff_self]
          rfl)
        (by dsimp only [floorAt]; rewrite [ite_eq_left middle]; rfl) := by
  dsimp only [leafInCoordinatesAt]
  rewrite [dite_eq_left middle, dite_eq_left primary]
  rfl

/-- The opposite native side selects its exact negative-reference complete leaf. -/
private theorem leaf_opposite (corner : Corner Octahedron.owner) (middle : corner.position.val = 1)
    (primary : ¬ corner.face.val < 4) :
    leafInCoordinatesAt corner =
      reindexLeaf (Orientation.imageLeavesForward.get (Quadrant.reflected (Cells.quadrant corner.face)))
        (by
          dsimp only [coordinatesAt]
          simp only [ite_eq_left middle, ite_eq_right primary, -eq_self, -iff_self]
          rfl)
        (by dsimp only [floorAt]; rewrite [ite_eq_left middle]; rfl) := by
  dsimp only [leafInCoordinatesAt]
  rewrite [dite_eq_left middle, dite_eq_right primary]
  rfl

/-- A radial native side selects its original common numeric leaf through the same signed ray. -/
private theorem leaf_radial (corner : Corner Octahedron.owner) (middle : corner.position.val ≠ 1) :
    leafInCoordinatesAt corner =
      reindexLeaf (Chords.leaves.get (Chords.rayIndex corner)).val
        (by dsimp only [coordinatesAt]; rewrite [ite_eq_right middle]; rfl)
        (by dsimp only [floorAt]; rewrite [ite_eq_right middle]; rfl) := by
  dsimp only [leafInCoordinatesAt]
  rewrite [dite_eq_right middle]
  rfl

/-- The uniform coefficient-indexed view preserves the complete original selected leaf pointer. -/
private theorem leaf_coordinates_original (corner : Corner Octahedron.owner) :
    HEq (leafInCoordinatesAt corner) (leafAt corner) := by
  by_cases middle : corner.position.val = 1
  · by_cases primary : corner.face.val < 4
    · have original : HEq (leafAt corner)
          (Orientation.sourceLeavesForward.get (Cells.quadrant corner.face)) := by
        dsimp only [leafAt, LeafAt]
        simp only [dite_eq_left middle, dite_eq_left primary, -eq_self, -iff_self]
        apply HEq.trans (transport_original _ _)
        exact transport_original _ _
      rewrite [leaf_primary corner middle primary]
      exact (reindex_original _ _ _).trans original.symm
    · have original : HEq (leafAt corner)
          (Orientation.imageLeavesForward.get (Quadrant.reflected (Cells.quadrant corner.face))) := by
        dsimp only [leafAt, LeafAt]
        simp only [dite_eq_left middle, dite_eq_right primary, -eq_self, -iff_self]
        apply HEq.trans (transport_original _ _)
        exact transport_original _ _
      rewrite [leaf_opposite corner middle primary]
      exact (reindex_original _ _ _).trans original.symm
  · have original : HEq (leafAt corner) (Chords.leaves.get (Chords.rayIndex corner)).val := by
      dsimp only [leafAt, LeafAt]
      simp only [dite_eq_right middle, -eq_self, -iff_self]
      exact transport_original _ _
    rewrite [leaf_radial corner middle]
    exact (reindex_original _ _ _).trans original.symm

/-- The uniform view retains the actual original vertices, path bank and completed comparison-bank pointer. -/
public theorem leaf_fields (corner : Corner Octahedron.owner) :
    (leafInCoordinatesAt corner).vertices = Grid.vertices Box.unit ∧
      (leafInCoordinatesAt corner).originalPaths = pathsAt corner ∧
        HEq (leafInCoordinatesAt corner).originalComparisons (comparisonsAt corner) := by
  by_cases middle : corner.position.val = 1
  · by_cases primary : corner.face.val < 4
    · have originalPaths : pathsAt corner = (Orientation.sourceLeavesForward.get
          (Cells.quadrant corner.face)).originalPaths := by
        dsimp only [pathsAt]
        rewrite [ite_eq_left middle, ite_eq_left primary]
        rfl
      have originalBank : HEq (comparisonsAt corner)
          (Orientation.sourceLeavesForward.get (Cells.quadrant corner.face)).originalComparisons := by
        dsimp only [comparisonsAt, pathsAt]
        simp only [dite_eq_left middle, dite_eq_left primary, -eq_self, -iff_self]
        apply HEq.trans (transport_original _ _)
        exact transport_original _ _
      rewrite [leaf_primary corner middle primary]
      exact ⟨(reindex_fields _ _ _).1.trans (Orientation.source_leaf_forward_original _).1,
        (reindex_fields _ _ _).2.1.trans originalPaths.symm,
        (reindex_fields _ _ _).2.2.trans originalBank.symm⟩
    · have originalPaths : pathsAt corner = (Orientation.imageLeavesForward.get
          (Quadrant.reflected (Cells.quadrant corner.face))).originalPaths := by
        dsimp only [pathsAt]
        rewrite [ite_eq_left middle, ite_eq_right primary]
        rfl
      have originalBank : HEq (comparisonsAt corner)
          (Orientation.imageLeavesForward.get
            (Quadrant.reflected (Cells.quadrant corner.face))).originalComparisons := by
        dsimp only [comparisonsAt, pathsAt]
        simp only [dite_eq_left middle, dite_eq_right primary, -eq_self, -iff_self]
        apply HEq.trans (transport_original _ _)
        exact transport_original _ _
      rewrite [leaf_opposite corner middle primary]
      exact ⟨(reindex_fields _ _ _).1.trans (Orientation.image_leaf_forward_original _).1,
        (reindex_fields _ _ _).2.1.trans originalPaths.symm,
        (reindex_fields _ _ _).2.2.trans originalBank.symm⟩
  · have originalPaths : pathsAt corner = (Chords.leaves.get (Chords.rayIndex corner)).val.originalPaths := by
      dsimp only [pathsAt]
      rewrite [ite_eq_right middle]
      rfl
    have originalBank : HEq (comparisonsAt corner)
        (Chords.leaves.get (Chords.rayIndex corner)).val.originalComparisons := by
      dsimp only [comparisonsAt, pathsAt]
      simp only [dite_eq_right middle, -eq_self, -iff_self]
      exact transport_original _ _
    rewrite [leaf_radial corner middle]
    exact ⟨(reindex_fields _ _ _).1.trans (Chords.leaves.get (Chords.rayIndex corner)).property,
      (reindex_fields _ _ _).2.1.trans originalPaths.symm,
      (reindex_fields _ _ _).2.2.trans originalBank.symm⟩

/-- Read the original slot's actual coefficient pair through its checked incident face. -/
public abbrev coordinates (slot : Slot Octahedron.owner) := coordinatesAt (Octahedron.surface.incidence.corner slot)

/-- Read the same original slot's whole native-oriented matrix family. -/
public abbrev matrices (slot : Slot Octahedron.owner) := matricesAt (Octahedron.surface.incidence.corner slot)

/-- Read the same retained signed reference ray through the original slot incidence. -/
public abbrev vector (slot : Slot Octahedron.owner) := vectorAt (Octahedron.surface.incidence.corner slot)

/-- Read the supplied complete coefficient-indexed leaf through the same original slot. -/
public abbrev retainedLeaf (slot : Slot Octahedron.owner) :=
  leafInCoordinatesAt (Octahedron.surface.incidence.corner slot)

/-- The original slot geometry realizes its selected coefficients on the entire original strip. -/
public theorem realization (slot : Slot Octahedron.owner) :
    Strip.Realization (matrices slot) (vector slot) (coordinates slot) :=
  realizationAt _

/-- The original slot's uniform geometry view retains the same complete operational banks. -/
public theorem retained_original (slot : Slot Octahedron.owner) :
    (retainedLeaf slot).vertices = Grid.vertices Box.unit ∧
      (retainedLeaf slot).originalPaths = paths slot ∧
        HEq (retainedLeaf slot).originalComparisons (comparisons slot) :=
  leaf_fields _

/-- The slot-indexed uniform view retains the same full original strip leaf value. -/
private theorem retained_leaf_original (slot : Slot Octahedron.owner) :
    HEq (retainedLeaf slot) (leaf slot) :=
  leaf_coordinates_original _

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Occurrences

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Attachments

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Topology.Surface.Triangulation
open Purelib.Examples.Geometry.Sphere.Reference.Seams.EquatorialStrips

/-- The first external corner side is the exact native-forward equatorial initial connector. -/
private abbrev firstEdge (quarter : Quadrant) := Orientation.sourceSideForward quarter 2

/-- Its independently retained comparison is read directly from the same native-forward leaf. -/
private abbrev first (quarter : Quadrant) := Orientation.sourceScanForward quarter 2

/-- The previous external side is the upper connector of the same retained common radial leaf. -/
private abbrev previousEdge := path (RadialStrips.Chords.leaves.get 0).val.originalPaths (.boundary ⟨0, by decide⟩)

/-- Read that exact radial controller without creating a corner boundary scan. -/
private abbrev previous :=
  comparison (RadialStrips.Chords.leaves.get 0).val.originalComparisons (.boundary ⟨0, by decide⟩)

/-- Both external first-side operands retain the complete original native-forward edge and controller. -/
private theorem first_retained (quarter : Quadrant) :
    firstEdge quarter = path (Orientation.sourceLeavesForward.get quarter).originalPaths (.boundary ⟨2, by decide⟩) ∧
    HEq (first quarter)
      (comparison (Orientation.sourceLeavesForward.get quarter).originalComparisons (.boundary ⟨2, by decide⟩)) :=
  ⟨rfl, HEq.rfl⟩

/-- The previous operand retains its whole original common-radial edge and independently completed controller. -/
private theorem previous_retained :
    previousEdge = path (RadialStrips.Chords.leaves.get 0).val.originalPaths (.boundary ⟨0, by decide⟩) ∧
    HEq previous (comparison (RadialStrips.Chords.leaves.get 0).val.originalComparisons (.boundary ⟨0, by decide⟩)) :=
  ⟨rfl, HEq.rfl⟩

/-- These same external controllers have the genuine original unit endpoints required by the corner filling. -/
private theorem units (quarter : Quadrant) :
    ((firstEdge quarter).start = 0 ∧ (firstEdge quarter).stop = 1) ∧
      (previousEdge.start = 0 ∧ previousEdge.stop = 1) :=
  ⟨(Orientation.sourceLeavesForward.get quarter).law.2.1 (.boundary ⟨2, by decide⟩),
    (RadialStrips.Chords.leaves.get 0).val.law.2.1 (.boundary ⟨0, by decide⟩)⟩

/-- The unit box bottom parameter is the same explicit point used by the retained corner realization. -/
private theorem bottom_parameter (time : Rational) :
    Affine.line (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0 - Corners.sideStart Box.unit 0) time =
        (⟨time, 0⟩ : Canonical) := by
  apply Canonical.ext
  · change (0 : Rational) + (time * (1 - 0) - 0 * (0 - 0)) = time
    ring1
  · change (0 : Rational) + (time * (0 - 0) + 0 * (1 - 0)) = 0
    ring1

/-- The original native-forward equatorial controller reads the entire bottom of the same retained corner homotopy. -/
private theorem bottom_value (time : Rational) :
    Path.value (firstEdge 0) 1 time =
      let point := Affine.line (Corners.sideStart Box.unit 0)
        (Corners.sideFinish Box.unit 0 - Corners.sideStart Box.unit 0) time
      let actual := Grid.image (First.coordinates 0) (First.coordinates 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  rewrite [bottom_parameter]
  exact (Orientation.source_connector_forward 0 false time).trans (First.bottom time).symm

/-- The same common-radial controller reads the negative whole top without a newly cast edge or scan. -/
private theorem previous_value (time : Rational) :
    Path.value previousEdge 1 time =
      -(⟨(Grid.image (First.coordinates 0) (First.coordinates 1) (⟨1 - time, 1⟩ : Canonical)).x,
        (Grid.image (First.coordinates 0) (First.coordinates 1) (⟨1 - time, 1⟩ : Canonical)).y⟩ : Pair Rational 1) := by
  have actual := congrArg (fun value : Pair Rational 1 => -value) (First.negative_top_common time)
  apply Eq.trans _ actual.symm
  apply Pair.ext <;> dsimp only [Pair.neg_re, Pair.neg_im] <;> ring1

/-- The attached first corner and its predecessor keep their original face-side incidence and reverse bits. -/
private theorem slots :
    Octahedron.surface.incidence.slot (⟨Cells.primaryFace 0, 1⟩ : Corner Octahedron.owner) =
      .interior (equatorialCell 0) false ∧
    Octahedron.surface.incidence.slot (⟨Cells.primaryFace 0, 0⟩ : Corner Octahedron.owner) =
      .interior (RadialStrips.cells 0) false :=
  ⟨Occurrences.primary_equatorial_slot 0, Occurrences.primary_radial_out_slot 0⟩

/-- The final source corner uses the retained common-radial lower connector along its complete bottom. -/
private theorem last_bottom_value (time : Rational) :
    Path.value (path (RadialStrips.Chords.leaves.get 1).val.originalPaths (.boundary ⟨2, by decide⟩)) 1 time =
      (⟨(Grid.image (Last.coordinates 0) (Last.coordinates 1) (⟨time, 0⟩ : Canonical)).x,
        (Grid.image (Last.coordinates 0) (Last.coordinates 1) (⟨time, 0⟩ : Canonical)).y⟩ : Pair Rational 1) :=
  (Last.bottom time).symm

/-- The native equatorial terminal controller is exactly the previous side of the retained final-corner homotopy. -/
private theorem last_previous_value (time : Rational) :
    Path.value (Orientation.sourceSideForward 0 0) 1 time =
      -(⟨(Grid.image (Last.coordinates 0) (Last.coordinates 1) (⟨1 - time, 1⟩ : Canonical)).x,
        (Grid.image (Last.coordinates 0) (Last.coordinates 1) (⟨1 - time, 1⟩ : Canonical)).y⟩ : Pair Rational 1) := by
  have actual := congrArg (fun value : Pair Rational 1 => -value) (Last.negative_top time)
  apply (Orientation.source_connector_forward 0 true time).trans
  apply Eq.trans _ actual.symm
  exact (_root_.neg_neg _).symm

/-- Every native source starts at the same original cleared initial tangent, with its original quadrant retained. -/
private theorem source_start (quarter : Quadrant) :
    Path.value (Orientation.sourceSideForward quarter 3) 1 0 = (⟨2, -2⟩ : Pair Rational 1) := by
  have actual := Orientation.source_physical_forward quarter 0
  rewrite [show (1 : Rational) - 0 = 1 by decide] at actual
  exact actual.trans ((EquatorialStrips.source_restriction quarter 1).trans (source_upper quarter))

/-- Every native source ends at the old independently cleared terminal tangent, without exchanging its occurrence. -/
private theorem source_finish (quarter : Quadrant) :
    Path.value (Orientation.sourceSideForward quarter 3) 1 1 = (⟨16, 16⟩ : Pair Rational 1) := by
  have actual := Orientation.source_physical_forward quarter 1
  rewrite [show (1 : Rational) - 1 = 0 by decide] at actual
  exact actual.trans ((EquatorialStrips.source_restriction quarter 0).trans (source_lower quarter))

/-- Each native target starts with the spatial negative of its true original terminal clearing. -/
private theorem image_start (quarter : Quadrant) :
    Path.value (Orientation.imageSideForward quarter 3) 1 0 =
      -Pair.scale (CommonTime.clearing quarter 1) (⟨16, -16⟩ : Pair Rational 1) := by
  have actual := Orientation.image_physical_forward quarter 0
  rewrite [show (1 : Rational) - 0 = 1 by decide] at actual
  exact actual.trans (congrArg Neg.neg
    ((EquatorialStrips.image_restriction quarter 1).trans (image_upper quarter)))

/-- Each native target finishes at the distinct original initial clearing under its retained nonlinear time. -/
private theorem image_finish (quarter : Quadrant) :
    Path.value (Orientation.imageSideForward quarter 3) 1 1 =
      -Pair.scale (CommonTime.clearing quarter 0) (⟨2, 2⟩ : Pair Rational 1) := by
  have actual := Orientation.image_physical_forward quarter 1
  rewrite [show (1 : Rational) - 1 = 0 by decide] at actual
  exact actual.trans (congrArg Neg.neg
    ((EquatorialStrips.image_restriction quarter 0).trans (image_lower quarter)))

/-- Both independent target endpoint clearings retain their original strict positivity. -/
private theorem endpoint_clearings (quarter : Quadrant) :
    0 < CommonTime.clearing quarter 1 ∧ 0 < CommonTime.clearing quarter 0 :=
  ⟨CommonTime.clearing_positive quarter 1 (by decide), CommonTime.clearing_positive quarter 0 (by decide)⟩

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Attachments

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Pole

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

/-- Retain the original pole corner's two actual native rays in its same cached face chord frame. -/
@[expose] public def rays : Point Rational × Point Rational :=
  let corner : Corner Octahedron.owner := ⟨sourceFace 0, 0⟩
  let frame := (Chords.frames.get corner.face).map.matrix
  ⟨transform frame ((realization.face corner.face).triangle.edgeVectorAt corner.position),
    transform frame ((realization.face corner.face).triangle.rightVectorAt corner.position)⟩

/-- Both native pole rays derive their actual common-coordinate values from the original triangle and frame. -/
public theorem rays_value : rays = ((⟨-1, -1⟩ : Point Rational), (⟨1, -1⟩ : Point Rational)) := by
  have original := Curved.Corners.reference_pair (⟨sourceFace 0, 0⟩ : Corner Octahedron.owner)
  have left : (realization.face (sourceFace 0)).triangle.edgeVectorAt 0 = (⟨1, 0⟩ : Point Rational) := by
    apply Point.ext
    · exact (congrArg Canonical.re original.1).trans (by decide)
    · exact (congrArg Canonical.im original.1).trans (by decide)
  have right : (realization.face (sourceFace 0)).triangle.rightVectorAt 0 = (⟨0, 1⟩ : Point Rational) := by
    apply Point.ext
    · exact (congrArg Canonical.re original.2).trans (by decide)
    · exact (congrArg Canonical.im original.2).trans (by decide)
  dsimp only [rays]
  rewrite [Chords.source_matrix]
  change (transform (EquatorialStrips.seam 0).source.map.matrix _,
    transform (EquatorialStrips.seam 0).source.map.matrix _) = _
  rewrite [EquatorialStrips.source_matrix, left, right]
  decide

/-- Materialize only the missing invertible column basis of the same two original noncollinear pole rays. -/
@[expose] public def basis : Matrix.Invertible Rational :=
  { matrix := ⟨rays.1.x, rays.2.x, rays.1.y, rays.2.y⟩
    determinantNonzero := by
      change rays.1.x * rays.2.y - rays.2.x * rays.1.y ≠ 0
      rewrite [rays_value]
      decide }

/-- Retain the actual original basis inverse once before any corner coefficient or path producer. -/
@[expose] public def inverse : Matrix.Invertible Rational := basis.inverse

/-- Read both actual endpoint actions from the two same retained native radial matrix families. -/
public def images : Point Rational × Point Rational :=
  ⟨transform (RadialStrips.matrices 0) rays.1, transform (RadialStrips.matrices 1) rays.2⟩

/-- The genuine native radial endpoint families fix both same original pole rays. -/
private theorem images_original : images = rays := by
  apply Prod.ext
  · exact Point.Vector.transform_identity _
  · exact Point.Vector.transform_identity _

/-- Construct the genuinely missing pole matrix from the retained endpoint images and supplied cached inverse. -/
@[expose] public def matrix : Matrix Rational := Point.Vector.mapOfImages basis inverse rfl images.1 images.2

/-- The actual endpoint actions derive the complete pole matrix without assigning its value. -/
public theorem matrix_original : matrix = Matrix.identity := by
  apply Point.Vector.mapOfImages_original basis inverse rfl images.1 images.2 Matrix.identity
  · change transform Matrix.identity rays.1 = images.1
    exact (Point.Vector.transform_identity _).trans (congrArg Prod.fst images_original).symm
  · change transform Matrix.identity rays.2 = images.2
    exact (Point.Vector.transform_identity _).trans (congrArg Prod.snd images_original).symm

/-- The original shared constructor materializes only the missing pole homotopy coefficient pair. -/
@[expose] public def coordinates := Grid.Matrix.Corner.coefficients matrix rays.1 rays.2

/-- The actual shared matrix/ray constructor supplies its full original two-parameter realization. -/
public theorem realized : Grid.Matrix.Corner.Realization matrix rays.1 rays.2 coordinates :=
  Grid.Matrix.Corner.coefficients_value matrix rays.1 rays.2

/-- The whole bottom is the same current radial strip's actual cached lower connector. -/
private theorem bottom (time : Rational) :
    (⟨(Grid.image (coordinates 0) (coordinates 1) (⟨time, 0⟩ : Canonical)).x,
      (Grid.image (coordinates 0) (coordinates 1) (⟨time, 0⟩ : Canonical)).y⟩ : Pair Rational 1) =
      Path.value (path (RadialStrips.Chords.leaves.get 0).val.originalPaths (.boundary ⟨2, by decide⟩)) 1 time := by
  have actual := Grid.Matrix.Corner.bottom realized time
  have fixed : transform matrix rays.1 = rays.1 := by
    rewrite [matrix_original]
    exact Point.Vector.transform_identity _
  have first := (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) actual).trans
    (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
      (Matrix.identityInterpolation_fixed matrix rays.1 time fixed))
  have original : RadialStrips.Chords.rays 0 = rays.1 := by
    dsimp only [RadialStrips.Chords.rays]
    rewrite [vectorOfFn_apply]
    rfl
  exact first.trans ((congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
    original.symm).trans (RadialStrips.Chords.connector_value 0 false time).symm)

/-- The whole top is the negative of the same preceding radial strip's actual cached upper connector. -/
private theorem negative_top (time : Rational) :
    (⟨(Grid.image (coordinates 0) (coordinates 1) (⟨1 - time, 1⟩ : Canonical)).x,
      (Grid.image (coordinates 0) (coordinates 1) (⟨1 - time, 1⟩ : Canonical)).y⟩ : Pair Rational 1) =
      -Path.value (path (RadialStrips.Chords.leaves.get 1).val.originalPaths (.boundary ⟨0, by decide⟩)) 1 time := by
  have actual := Grid.Matrix.Corner.top realized time
  have fixed : transform matrix rays.2 = rays.2 := by
    rewrite [matrix_original]
    exact Point.Vector.transform_identity _
  have first := (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) actual).trans
    (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
      (Matrix.identityInterpolation_fixed matrix rays.2 (1 - time) fixed))
  have original : RadialStrips.Chords.rays 1 = (⟨-1, 1⟩ : Point Rational) := by
    dsimp only [RadialStrips.Chords.rays]
    rewrite [vectorOfFn_apply, RadialStrips.Chords.ray_value _ (by decide)]
    decide
  have endpoint : (⟨rays.2.x, rays.2.y⟩ : Pair Rational 1) = -(⟨-1, 1⟩ : Pair Rational 1) := by
    rewrite [rays_value]
    decide
  exact first.trans (endpoint.trans
    ((congrArg (fun vector : Point Rational => -(⟨vector.x, vector.y⟩ : Pair Rational 1)) original.symm).trans
      (congrArg (fun value : Pair Rational 1 => -value)
        (RadialStrips.Chords.connector_value 1 true time).symm)))

/-- Retain both genuinely missing pole coefficient-bound caches before the original grid entry producer. -/
@[expose] public def coefficientBounds :=
  (Sparse.Bounds.bounds (coordinates 0) Box.unit.normSqBound,
    Sparse.Bounds.bounds (coordinates 1) Box.unit.normSqBound)

/-- The same actual pole matrix fixes its original nonzero first ray. -/
public theorem fixed : transform matrix rays.1 = rays.1 := by
  rewrite [matrix_original]
  exact Point.Vector.transform_identity _

/-- The fixed original pole ray is nonzero by its actual native coordinate readback. -/
public theorem fixed_positive : (0 : Rational) < rays.1.x ^ 2 + rays.1.y ^ 2 := by
  rewrite [rays_value]
  decide

/-- The actual radial endpoint matrix has its positive original determinant. -/
public theorem determinant_positive : (0 : Rational) < matrix.determinant := by
  rewrite [matrix_original]
  decide

/-- The genuine original pole rays remain noncollinear in the same cached common frame. -/
public theorem noncollinear : rays.1.x * rays.2.y - rays.1.y * rays.2.x ≠ 0 := by
  rewrite [rays_value]
  decide

/-- The actual pole homotopy has vertical coordinate minus one everywhere. -/
public theorem vertical_value (point : Canonical) :
    (Grid.image (coordinates 0) (coordinates 1) point).y = -1 := by
  have actual := congrArg Point.y (realized point)
  rewrite [matrix_original, rays_value] at actual
  apply actual.trans
  dsimp only [transform, Matrix.identityInterpolation, Matrix.add, Matrix.scalarScale,
    Matrix.identity, Point.Affine.affineCombination]
  ring1

/-- The retained image selects the imaginary coordinate at the tied initial vertex. -/
private theorem vertical_pivot :
    Point.Vector.Pivot.axis (Grid.image (coordinates 0) (coordinates 1) (Grid.vertices Box.unit 0)) = true := by
  have origin : Grid.vertices Box.unit 0 = (⟨0, 0⟩ : Canonical) := Grid.vertices_get Box.unit 0
  have value : Grid.image (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) =
      (⟨-1, -1⟩ : Point Rational) := by
    have actual := realized (⟨0, 0⟩ : Canonical)
    rewrite [matrix_original, rays_value] at actual
    exact actual.trans (by decide)
  rewrite [origin, value]
  exact Point.Vector.Pivot.axis_eq_true_of_le _ (by decide)

/-- The genuine vertical coordinate stays at most minus one throughout the unit box. -/
private theorem vertical_upper (point : Canonical) (_inside : Box.unit.Contains point) :
    Point.Vector.Pivot.coordinate true (Grid.image (coordinates 0) (coordinates 1) point) ≤ -(1 : Rational) := by
  change (Grid.image (coordinates 0) (coordinates 1) point).y ≤ -(1 : Rational)
  rewrite [vertical_value]
  decide

/-- Construct the original whole-box paths and scans using their actual negative vertical coordinate. -/
private def verticalLeaf : Grid.LeafData (coordinates 0) (coordinates 1) Box.unit (1 ^ 2) :=
  Grid.ofCoordinateUpper (coordinates 0) (coordinates 1) Box.unit true 1 (by decide)
    vertical_pivot vertical_upper

/-- The original determinant and ray floor is bounded by the direct vertical square floor. -/
private theorem original_floor_le : Grid.Matrix.Corner.fixedFloor matrix rays.1 rays.2 ≤ (1 : Rational) ^ 2 := by
  let point : Canonical := ⟨0, 1 / 2⟩
  have inside : Box.unit.Contains point := by decide
  have actual : Grid.image (coordinates 0) (coordinates 1) point = (⟨0, -1⟩ : Point Rational) := by
    have original := realized point
    rewrite [matrix_original, rays_value] at original
    exact original.trans (by decide)
  have bound := Grid.Matrix.Corner.image_floor_of_fixed Box.unit matrix rays.1 rays.2 rays.1 coordinates realized
    fixed_positive fixed determinant_positive noncollinear (by decide) (by decide) point inside
  rewrite [actual] at bound
  exact bound.trans_eq (by decide)

/-- Retain the original whole-box paths, scans and centers at the original fixed-ray floor. -/
public def leaf : Grid.LeafData (coordinates 0) (coordinates 1) Box.unit
    (Grid.Matrix.Corner.fixedFloor matrix rays.1 rays.2) := by
  let original := verticalLeaf
  refine ⟨original.vertices, original.originalPaths, original.originalComparisons, original.centers, ?_⟩
  obtain ⟨inside, unit, realization, endpoints, opposite, centers, floor, products⟩ := original.law
  exact ⟨inside, unit, realization, endpoints, opposite, centers,
    fun face => original_floor_le.trans (floor face), products⟩

/-- The direct pole leaf retains the original unit-box vertices. -/
public theorem leaf_vertices : leaf.vertices = Grid.vertices Box.unit := by
  change verticalLeaf.vertices = Grid.vertices Box.unit
  exact Grid.ofCoordinateUpper_vertices (coordinates 0) (coordinates 1) Box.unit true 1
    (by decide) vertical_pivot vertical_upper

/-- Adopt the original coefficient caches and fixed-ray floor in a certified single-leaf preparation. -/
public def prepared : {retained : Grid.Prepared Box.unit (coordinates 0) (coordinates 1)
    coefficientBounds.1 coefficientBounds.2 (Grid.Matrix.Corner.fixedFloor matrix rays.1 rays.2) //
    Grid.CanonicalVertices retained} :=
  ⟨Grid.ofSingleLeaf Box.unit (coordinates 0) (coordinates 1) coefficientBounds.1 coefficientBounds.2
      (Grid.Matrix.Corner.fixedFloor matrix rays.1 rays.2) leaf,
    Grid.ofSingleLeaf_vertices Box.unit (coordinates 0) (coordinates 1) coefficientBounds.1 coefficientBounds.2
      (Grid.Matrix.Corner.fixedFloor matrix rays.1 rays.2) leaf leaf_vertices⟩

/-- The named original-owner law reads the same retained preparation's exact canonical vertices. -/
public theorem canonical : Grid.CanonicalVertices prepared.val := prepared.property

/-- The genuine original filling adopts the exact newly retained pole preparation once. -/
public def filled : Grid.Filled prepared.val := Grid.fill prepared.val ⟨by decide, by decide⟩

/-- The shared ray-coefficient constructor preserves the complete previously retained first-corner coordinate pair. -/
public theorem first_coefficients_original :
    Grid.Matrix.Corner.coefficients First.matrix First.rays.1 First.rays.2 = First.coordinates := by rfl

/-- The shared ray-coefficient constructor preserves the complete previously retained final-corner coordinate pair. -/
public theorem last_coefficients_original :
    Grid.Matrix.Corner.coefficients Last.matrix Last.rays.1 Last.rays.2 = Last.coordinates := by rfl

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Pole

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs.Phases

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison quarterPhase)

/-- The signed physical multiplier retains the original transition phase and its actual negative velocity incidence. -/
private abbrev multiplier (index : Fin 8) : Pair Rational 1 := -(phase index)

/-- The actual incidence sign is scalar minus one on the same retained common-frame transition phase. -/
private theorem multiplier_original (index : Fin 8) :
    multiplier index = Pair.scale (-1) (phase index) := by
  apply Pair.ext
  all_goals change -_ = (-1 : Rational) * _
  all_goals ring1

/-- The genuine signed radial multiplier retains the original derived unit quadrance. -/
private theorem multiplier_norm (index : Fin 8) : (multiplier index).norm = 1 := by
  have same : (multiplier index).norm = (phase index).norm := by
    change (-(phase index).re) * (-(phase index).re) +
        1 * (-(phase index).im) * (-(phase index).im) =
      (phase index).re * (phase index).re + 1 * (phase index).im * (phase index).im
    ring1
  exact same.trans (phase_norm index)

/-- The same signed multiplier is genuinely nonzero; no identity-phase substitution is used. -/
private theorem multiplier_nonzero (index : Fin 8) : multiplier index ≠ 0 := by
  intro zero
  have actual := multiplier_norm index
  rewrite [zero] at actual
  exact (by decide : (0 : Rational) ≠ 1) actual

/-- Construct the genuinely missing constant path and independent scan from this signed radial transition multiplier. -/
private def prepare (index : Fin 8) : (edge : PolynomialEdge) × Comparison edge (1 : Rational) :=
  let retained := multiplier index
  let edge : PolynomialEdge :=
    ⟨DensePolynomial.constant retained.re, DensePolynomial.constant retained.im, 0, 1⟩
  let point : Canonical := ⟨retained.re, retained.im⟩
  have nonzero : point ≠ 0 := by
    intro zero
    apply multiplier_nonzero index
    exact Pair.ext (congrArg Canonical.re zero) (congrArg Canonical.im zero)
  let actual := Comparison.ofConstant edge (by decide : (0 : Rational) < 1) point
    (fun time => DensePolynomial.eval_constant retained.re time)
    (fun time => DensePolynomial.eval_constant retained.im time) rfl rfl nonzero
  ⟨edge, actual⟩

/-- Retain the eight new phase paths and their independently computed comparisons once in original radial order. -/
public def bank : DependentVector (fun _ : Fin 8 =>
    (edge : PolynomialEdge) × Comparison edge (1 : Rational)) :=
  .ofFn prepare

/-- Each new cache entry is the complete value produced from its same original signed transition multiplier. -/
private theorem bank_original (index : Fin 8) : bank.get index = prepare index :=
  DependentVector.ofFn_get prepare index

/-- Read the same retained constant phase polynomial edge without constructing another path. -/
public abbrev edge (index : Fin 8) := (bank.get index).1

/-- Read the same independent completed phase comparison, including its cover and endpoint caches. -/
public abbrev comparison (index : Fin 8) := (bank.get index).2

/-- The retained path contains exactly the saved signed multiplier's two constant tables and unit endpoints. -/
private theorem edge_original (index : Fin 8) :
    edge index = (⟨DensePolynomial.constant (multiplier index).re,
      DensePolynomial.constant (multiplier index).im, 0, 1⟩ : PolynomialEdge) := by
  have retained := congrArg (fun value : (edge : PolynomialEdge) × Comparison edge (1 : Rational) => value.1)
    (bank_original index)
  exact retained

/-- The actual original phase's real coefficient is constant throughout the complete new path. -/
private theorem real_value (index : Fin 8) (time : Rational) :
    (edge index).realPart.eval time = (multiplier index).re := by
  rewrite [edge_original]
  exact DensePolynomial.eval_constant _ _

/-- The imaginary coefficient retains the same original saved signed multiplier throughout the whole path. -/
private theorem imaginary_value (index : Fin 8) (time : Rational) :
    (edge index).imagPart.eval time = (multiplier index).im := by
  rewrite [edge_original]
  exact DensePolynomial.eval_constant _ _

/-- Every actual value is the saved common-frame transition multiplier, including its original sign. -/
private theorem value (index : Fin 8) (time : Rational) :
    Path.value (edge index) 1 time = multiplier index := by
  apply Pair.ext
  · exact real_value index time
  · exact imaginary_value index time

/-- The complete original phase path retains its derived unit quadrance and genuine zero exclusion. -/
private theorem norm (index : Fin 8) (time : Rational) :
    (Path.value (edge index) 1 time).norm = 1 ∧ Path.value (edge index) 1 time ≠ 0 := by
  rewrite [value]
  exact ⟨multiplier_norm index, multiplier_nonzero index⟩

/-- Both independently retained phase normalization endpoints are the actual unit parameter endpoints. -/
private theorem units (index : Fin 8) :
    (comparison index).interval.lower = 0 ∧ (comparison index).interval.upper = 1 := by
  have first : (edge index).start = 0 := congrArg PolynomialEdge.start (edge_original index)
  have last : (edge index).stop = 1 := congrArg PolynomialEdge.stop (edge_original index)
  exact ⟨(comparison index).start_eq.trans first, (comparison index).stop_eq.trans last⟩

/-- The signed phase scan has exactly the same original unit interval as its retained radial source scan. -/
private theorem source_interval (index : Fin 8) :
    (comparison index).interval = (sourceScan index).interval :=
  intervals_eq ((units index).1.trans (physical_unit (rayIndex (sourceCorner index))).1.symm)
    ((units index).2.trans (physical_unit (rayIndex (sourceCorner index))).2.symm)

/-- The signed phase comparison retains the same target interval required by the original three-scan theorem. -/
private theorem image_interval (index : Fin 8) :
    (comparison index).interval = (imageScan index).interval :=
  intervals_eq ((units index).1.trans (physical_unit (rayIndex (imageCorner index))).1.symm)
    ((units index).2.trans (physical_unit (rayIndex (imageCorner index))).2.symm)

/-- The initial sample retains its actual positive scale and the same signed transition multiplier. -/
private theorem initial_value (index : Fin 8) :
    multiplier index = Pair.scale (comparison index).traversal.initial.length
      (comparison index).traversal.initial.direction.value :=
  (value index _).symm.trans (comparison index).traversal.initial.source_eq

/-- The terminal sample retains its own cached normalization of the same original signed multiplier. -/
private theorem terminal_value (index : Fin 8) :
    multiplier index = Pair.scale (comparison index).traversal.terminal.length
      (comparison index).traversal.terminal.direction.value :=
  (value index _).symm.trans (comparison index).traversal.terminal.source_eq

/-- Whole-time constancy identifies the two actual independently retained endpoint directions. -/
private theorem directions (index : Fin 8) :
    (comparison index).traversal.initial.direction = (comparison index).traversal.terminal.direction :=
  Sample.direction_eq_of_value_eq _ _ ((value index _).trans (value index _).symm)

/-- The original positive-cut quarter phase is read from the same two saved scalar coordinates at either endpoint. -/
private theorem cut_value (index : Fin 8) (time : Rational) :
    quarterPhase (edge index) time =
      Cut.quarterPhase (Sign.ofCoordinate (multiplier index).re) (Sign.ofCoordinate (multiplier index).im) := by
  dsimp only [quarterPhase]
  rewrite [real_value, imaginary_value]
  rfl

/-- The absolute initial cut value is computed from the actual negatively signed saved multiplier. -/
private theorem initial_cut (index : Fin 8) :
    quarterPhase (edge index) (comparison index).interval.lower =
      Cut.quarterPhase (Sign.ofCoordinate (multiplier index).re) (Sign.ofCoordinate (multiplier index).im) :=
  cut_value index _

/-- The terminal cut retains its same absolute signed phase value, including any original axis convention. -/
private theorem terminal_cut (index : Fin 8) :
    quarterPhase (edge index) (comparison index).interval.upper =
      Cut.quarterPhase (Sign.ofCoordinate (multiplier index).re) (Sign.ofCoordinate (multiplier index).im) :=
  cut_value index _

/-- The whole constant path, rather than endpoint agreement alone, gives zero actual geometric cut crossings. -/
private theorem crossings (index : Fin 8) : (comparison index).traversal.crossings = 0 :=
  (comparison index).traversal.crossings_of_constant
    (fun first last _ _ => (value index first).trans (value index last).symm)

/-- The same independent comparison has zero full lifted displacement by the original constant-path theorem. -/
private theorem turn (index : Fin 8) :
    (comparison index).traversal.turn = Lifted.zero (by decide : (0 : Rational) < 1) :=
  Comparison.turn_of_constant (edge index) ⟨(multiplier index).re, (multiplier index).im⟩
    (real_value index) (imaginary_value index) (comparison index)

/-- The retained endpoint branch carry vanishes by the actual common endpoint direction. -/
private theorem endpoint_carry (index : Fin 8) :
    Direction.branchCarry (comparison index).traversal.initial.direction
      (comparison index).traversal.terminal.direction = 0 := by
  rewrite [← directions]
  exact Direction.branchCarry_of_not_before _ _ (Direction.before_irrefl _)

/-- The actual constant coefficient tables independently compute zero raw doubled winding. -/
private theorem raw (index : Fin 8) : (edge index).doubledWinding = 0 := by
  rewrite [edge_original]
  exact Basic.cauchyIndex2_constants _ _ _ _

/-- The same phase scan retains the original factor-four raw normalization and both endpoint cut terms. -/
private theorem raw_normalization (index : Fin 8) :
    (edge index).doubledWinding = quarterPhase (edge index) (edge index).stop -
      quarterPhase (edge index) (edge index).start + 4 * (comparison index).traversal.crossings :=
  (comparison index).raw_eq

/-- Original frame incidence derives the signed phase product on the same whole reflected physical paths. -/
private theorem product (index : Fin 8) (time : Rational) :
    Path.value (physical (rayIndex (imageCorner index))) 1 time =
      Path.value (edge index) 1 time * Path.value (physical (rayIndex (sourceCorner index))) 1 (1 - time) := by
  rewrite [value, physical_value, physical_value]
  have original := congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
    (vector_incidence index)
  change (⟨(rays (rayIndex (imageCorner index))).x, (rays (rayIndex (imageCorner index))).y⟩ : Pair Rational 1) =
    -(⟨(transform (transition index) (rays (rayIndex (sourceCorner index)))).x,
      (transform (transition index) (rays (rayIndex (sourceCorner index)))).y⟩ : Pair Rational 1) at original
  apply original.trans
  rewrite [transition_value]
  apply Pair.ext
  all_goals dsimp only [multiplier, Pair.mul_re, Pair.mul_im, Pair.neg_re, Pair.neg_im]
  all_goals ring1

/-- The actual three independently retained radial scans satisfy the full signed reflected product reading.

Both endpoint product carries and raw correction terms consume the new
signed phase samples and the same old physical comparisons. The product
premise is derived from the original frame and vector incidence above.
-/
public theorem readings (index : Fin 8) :
    (imageScan index).traversal.turn =
      Lifted.compose (comparison index).traversal.turn (sourceScan index).traversal.turn.inverse ∧
    (imageScan index).traversal.crossings = (comparison index).traversal.crossings -
      (sourceScan index).traversal.crossings +
        Direction.carry (imageScan index).traversal.positive (comparison index).traversal.terminal.direction
          (sourceScan index).traversal.initial.direction -
        Direction.carry (imageScan index).traversal.positive (comparison index).traversal.initial.direction
          (sourceScan index).traversal.terminal.direction ∧
    (physical (rayIndex (imageCorner index))).doubledWinding = (edge index).doubledWinding -
      (physical (rayIndex (sourceCorner index))).doubledWinding -
        (Sign.Jump.signJump 1
          ((physical (rayIndex (imageCorner index))).imagPart.eval (imageScan index).interval.lower *
            ((edge index).imagPart.eval (comparison index).interval.lower *
              (physical (rayIndex (sourceCorner index))).imagPart.eval (sourceScan index).interval.upper)) : Int) +
        Sign.Jump.signJump 1
          ((physical (rayIndex (imageCorner index))).imagPart.eval (imageScan index).interval.upper *
            ((edge index).imagPart.eval (comparison index).interval.upper *
              (physical (rayIndex (sourceCorner index))).imagPart.eval (sourceScan index).interval.lower)) := by
  have sourceUnits : (sourceScan index).interval.lower = 0 ∧ (sourceScan index).interval.upper = 1 :=
    physical_unit (rayIndex (sourceCorner index))
  have imageUnits : (imageScan index).interval.lower = 0 ∧ (imageScan index).interval.upper = 1 :=
    physical_unit (rayIndex (imageCorner index))
  have proper : (imageScan index).interval.lower < (imageScan index).interval.upper := by
    rewrite [imageUnits.1, imageUnits.2]
    decide
  have first : 1 - (imageScan index).interval.lower = (sourceScan index).interval.upper := by
    rewrite [imageUnits.1, sourceUnits.2]
    decide
  have last : 1 - (imageScan index).interval.upper = (sourceScan index).interval.lower := by
    rewrite [imageUnits.2, sourceUnits.1]
    decide
  have original := @Comparison.reflected_product_readings (1 : Rational) (edge index)
    (physical (rayIndex (sourceCorner index))) (physical (rayIndex (imageCorner index)))
    (comparison index) (sourceScan index) (imageScan index)
    (image_interval index) proper 1 first last (fun _ => 1) (fun _ _ => by decide)
    (fun time _ => by rewrite [Pair.scale_one]; exact product index time)
  refine ⟨original.1, original.2.1, ?_⟩
  have lower := congrArg (fun interval => interval.lower) (image_interval index)
  have upper := congrArg (fun interval => interval.upper) (image_interval index)
  rewrite [lower, upper]
  exact original.2.2

/-- The complete original ordered radial phase word has zero full lift by the eight actual constant-path readings. -/
private theorem turn_sum :
    Lifted.sum (by decide : (0 : Rational) < 1) (fun index : Fin 8 => (comparison index).traversal.turn)
      (List.ofFn fun index : Fin 8 => index) = Lifted.zero (by decide : (0 : Rational) < 1) :=
  (Lifted.sum_congr _ _ _ _ (fun index _ => turn index)).trans (Lifted.sum_zero _ _)

namespace Source

open Purelib.Data renaming Vector → VectorData
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- The eight retained constant phase tables share one actual zero coordinate-derivative bank. -/
private def partials : VectorData (DensePolynomial Rational) 2 := vectorOfFn fun _ => 0

/-- The shared zero derivatives are the exact formal derivatives of each original constant phase edge. -/
private theorem partials_original (index : Fin 8) : partials = (edge index).derivatives := by
  rewrite [edge_original]
  rfl

/-- Each original signed constant phase has genuinely zero turning coefficient throughout its whole path. -/
private theorem coefficient (index : Fin 8) (time : Rational) :
    (⟨Path.turning (edge index) partials 1 time, 0⟩ : Canonical) = 0 := by
  have tangent : PolynomialEdge.tangent partials 1 time = (0 : Pair Rational 1) := by
    apply Pair.ext
    all_goals
      dsimp only [PolynomialEdge.tangent, partials]
      rewrite [vectorOfFn_apply, DensePolynomial.eval_zero]
      rfl
  dsimp only [Path.turning]
  rewrite [tangent]
  apply Purelib.Data.Gaussian.Basic.ext
  · dsimp only [Differential.eta]
    change (_ * 0 - _ * 0) / _ = 0
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · rfl

/-- Retain one exact zero polynomial for the shared genuine constant-path source. -/
public def polynomial := Purelib.Polynomial.Ascending.Gaussian.Basic.constant (0 : Canonical)

/-- Construct the single genuinely missing constant-path source programme on the proper unit interval. -/
@[expose] public def program := RefinementProgram.exactPolynomial 0 1 polynomial

/-- The same exact polynomial programme admits the actual zero coefficient, independently of phase direction. -/
public theorem zero_admitted : program.Admits (fun _ => (0 : Canonical)) :=
  RefinementProgram.Admits.ofExactConstant program polynomial 0 rfl rfl

/-- The same shared programme admits each retained phase edge's actual coefficient and true derivative bank. -/
private theorem admitted (index : Fin 8) : program.Admits
    (fun time => (⟨Path.turning (edge index) partials 1 time, 0⟩ : Canonical)) :=
  zero_admitted.congr (fun time _ _ => (coefficient index time).symm)

/-- Complete only one shared output observation for the eight genuine constant phase paths. -/
@[expose] public def output : CoherentNamed := program.output

/-- Actual constant coefficient admission gives the same retained output its exact zero interpretation. -/
@[expose] public def output_reading : NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name :=
  zero_admitted.output_equivalent_exact_ofOutput 0 output rfl

end Source

end Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs.Phases

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.InternalPhases

open EquatorialStrips
open RadialStrips.Chords
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

/-- Decode an original internal cell into its retained equatorial or radial index without selecting a witness. -/
@[expose] public def index (cell : Fin Octahedron.owner.internalEdges.length) : Quadrant ⊕ Fin 8 :=
  if first : cell.val < 8 then
    if cell.val % 2 = 1 then
      .inl ⟨cell.val / 2, by omega0⟩
    else .inr ⟨cell.val / 2, by omega0⟩
  else .inr ⟨cell.val - 4, by
    have bounded : cell.val < 12 :=
      (congrArg (fun size : Nat => cell.val < size) Octahedron.cell_counts.2).mp cell.isLt
    omega0⟩

/-- Return the original cell owned by the supplied equatorial or radial bounded index. -/
@[expose] public def cell : Quadrant ⊕ Fin 8 → Fin Octahedron.owner.internalEdges.length
  | .inl quarter => equatorialCell quarter
  | .inr radial => RadialStrips.cells radial

/-- Decoding an original equatorial cell returns its same original quarter index. -/
private theorem index_equatorial (quarter : Quadrant) : index (equatorialCell quarter) = .inl quarter :=
  (by decide : ∀ quarter : Quadrant, index (equatorialCell quarter) = .inl quarter) quarter

/-- Decoding an original radial cell returns its same original radial index. -/
private theorem index_radial (radial : Fin 8) : index (RadialStrips.cells radial) = .inr radial :=
  (by decide : ∀ radial : Fin 8, index (RadialStrips.cells radial) = .inr radial) radial

/-- The executable decoder and original constructors recover the complete same internal-cell index. -/
public theorem cell_original (original : Fin Octahedron.owner.internalEdges.length) : cell (index original) =
    original := by
  let code : Fin 12 := ⟨original.val, by
    exact (congrArg (fun size : Nat => original.val < size) Octahedron.cell_counts.2).mp original.isLt⟩
  have same : Cells.edgeIndex code = original := Fin.ext rfl
  rewrite [← same]
  exact (by decide : ∀ code : Fin 12, cell (index (Cells.edgeIndex code)) = Cells.edgeIndex code) code

/-- Select an existing complete phase path from its original family index. -/
public def edgeAt : Quadrant ⊕ Fin 8 → PolynomialEdge
  | .inl quarter => Orientation.phaseEdgesForward quarter
  | .inr radial => Pairs.Phases.edge radial

/-- Select the corresponding saved independent comparison without scanning the selected path again. -/
public def comparisonAt (selected : Quadrant ⊕ Fin 8) : Comparison (edgeAt selected) (1 : Rational) :=
  match selected with
  | .inl quarter => Orientation.phaseComparisonsForward.get quarter
  | .inr radial => Pairs.Phases.comparison radial

/-- Read the same saved phase path at the original internal-cell owner. -/
public abbrev edge (original : Fin Octahedron.owner.internalEdges.length) : PolynomialEdge := edgeAt (index original)

/-- Read the same complete saved phase comparison at the original internal-cell owner. -/
public abbrev comparison (original : Fin Octahedron.owner.internalEdges.length) : Comparison (edge original) 1 :=
  comparisonAt (index original)

/-- Equatorial selection retains the entire native-forward path and complete original comparison. -/
public theorem equatorial_original (quarter : Quadrant) :
    edge (equatorialCell quarter) = Orientation.phaseEdgesForward quarter ∧
      HEq (comparison (equatorialCell quarter)) (Orientation.phaseComparisonsForward.get quarter) := by
  dsimp only [edge, comparison]
  rewrite [index_equatorial]
  exact ⟨rfl, HEq.rfl⟩

/-- Radial selection retains the entire signed constant path and its same independent completed comparison. -/
public theorem radial_original (radial : Fin 8) :
    edge (RadialStrips.cells radial) = Pairs.Phases.edge radial ∧
      HEq (comparison (RadialStrips.cells radial)) (Pairs.Phases.comparison radial) := by
  dsimp only [edge, comparison]
  rewrite [index_radial]
  exact ⟨rfl, HEq.rfl⟩

/-- Every supplied family index retains its own actual initial and terminal phase normalization values. -/
private theorem unitsAt (selected : Quadrant ⊕ Fin 8) :
    (comparisonAt selected).interval.lower = 0 ∧ (comparisonAt selected).interval.upper = 1 := by
  cases selected with
  | inl quarter =>
    exact ⟨(Orientation.phaseComparisonsForward.get quarter).start_eq.trans
        (Orientation.phase_forward_units quarter).1,
      (Orientation.phaseComparisonsForward.get quarter).stop_eq.trans (Orientation.phase_forward_units quarter).2⟩
  | inr radial => exact Pairs.Phases.units radial

/-- Every original internal cell's same retained phase comparison has its genuine unit normalization interval. -/
private theorem units (original : Fin Octahedron.owner.internalEdges.length) :
    (comparison original).interval.lower = 0 ∧ (comparison original).interval.upper = 1 :=
  unitsAt (index original)

/-- The selected original phase interval matches the same retained target physical occurrence's interval. -/
private theorem image_interval (original : Fin Octahedron.owner.internalEdges.length) :
    (comparison original).interval = (Occurrences.scan (.interior original true) 3).interval :=
  RadialStrips.Chords.intervals_eq
    ((units original).1.trans (Occurrences.scan_unit (.interior original true) 3).1.symm)
    ((units original).2.trans (Occurrences.scan_unit (.interior original true) 3).2.symm)

/-- The phase interval also matches the exact coefficient-indexed leaf comparison required by frame assembly. -/
private theorem retained_image_interval (original : Fin Octahedron.owner.internalEdges.length) :
    (comparison original).interval =
      (Filling.comparison (Occurrences.retainedLeaf (.interior original true)).originalComparisons
        (.boundary ⟨3, by decide⟩)).interval := by
  have retained := Occurrences.retained_original (.interior original true)
  have edgeOriginal := congrArg (fun paths => Filling.path paths (.boundary ⟨3, by decide⟩)) retained.2.1
  have scanOriginal := Occurrences.scan_original
    (Occurrences.retainedLeaf (.interior original true)).originalComparisons
    (Occurrences.comparisons (.interior original true)) retained.2.1 retained.2.2 3
  exact Occurrences.scan_property _ _ edgeOriginal scanOriginal
    (fun _ value => (comparison original).interval = value.interval) (image_interval original)

/-- A supplied original family index reads the actual equatorial turn or independently scanned radial zero. -/
private theorem turnAt (selected : Quadrant ⊕ Fin 8) :
    (comparisonAt selected).traversal.turn =
      match selected with
      | .inl quarter => (Orientation.phaseComparisonsForward.get quarter).traversal.turn
      | .inr _ => Lifted.zero (by decide : (0 : Rational) < 1) := by
  cases selected with
  | inl quarter => rfl
  | inr radial => exact Pairs.Phases.turn radial

/-- Original cell decoding preserves the same actual family turn, with no phase charge premise. -/
private theorem turn (original : Fin Octahedron.owner.internalEdges.length) :
    (comparison original).traversal.turn =
      match index original with
      | .inl quarter => (Orientation.phaseComparisonsForward.get quarter).traversal.turn
      | .inr _ => Lifted.zero (by decide : (0 : Rational) < 1) :=
  turnAt (index original)

/-- The retained independent edge-count readback identifies the complete original twelve-cell enumeration in order. -/
private theorem original_order :
    List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original) =
      List.ofFn Cells.edgeIndex :=
  OfFn.Basic.ofFn_congr_size Octahedron.cell_counts.2 (fun original => original) Cells.edgeIndex
    (fun _ _ same => Fin.ext same)

/-- The same original twelve-cell ordered phase fold reads two turns from four actual halves and eight actual zeros.

This is a lifted fold of separately retained paths, not a claim that those
paths concatenate. The actual equatorial order is preserved while the
original constant-path turn laws eliminate only radial zero displacements.
-/
public theorem ordered_turn :
    Lifted.sum (by decide : (0 : Rational) < 1) (fun original => (comparison original).traversal.turn)
      (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original)) =
        Lifted.integerTurns (by decide : (0 : Rational) < 1) 2 := by
  have actual := Lifted.sum_congr (by decide : (0 : Rational) < 1)
    (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original))
    (fun original => (comparison original).traversal.turn)
    (fun original => match index original with
      | .inl quarter => (Orientation.phaseComparisonsForward.get quarter).traversal.turn
      | .inr _ => Lifted.zero (by decide : (0 : Rational) < 1))
    (fun original _ => turn original)
  apply actual.trans
  rewrite [original_order]
  let zero := Lifted.zero (by decide : (0 : Rational) < 1)
  let value := fun quarter => (Orientation.phaseComparisonsForward.get quarter).traversal.turn
  change Lifted.compose zero (Lifted.compose (value 0)
    (Lifted.compose zero (Lifted.compose (value 1)
      (Lifted.compose zero (Lifted.compose (value 2)
        (Lifted.compose zero (Lifted.compose (value 3)
          (Lifted.compose zero (Lifted.compose zero (Lifted.compose zero (Lifted.compose zero zero))))))))))) = _
  simp only [zero, Lifted.zero_compose, -eq_self, -iff_self]
  exact Orientation.phase_fold_forward

/-- The computed ordered phase coefficient agrees with the independent original octahedral Euler count. -/
public theorem ordered_euler :
    Lifted.sum (by decide : (0 : Rational) < 1) (fun original => (comparison original).traversal.turn)
      (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original)) =
        Lifted.integerTurns (by decide : (0 : Rational) < 1) Octahedron.owner.eulerCharacteristic :=
  ordered_turn.trans (congrArg (Lifted.integerTurns (by decide : (0 : Rational) < 1)) Octahedron.euler.symm)

namespace Source

open Purelib.Data renaming Vector → VectorData
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Arithmetic
open RadialStrips.Chords.Pairs

/-- Read each existing equatorial reversal programme or the one shared constant-path zero programme. -/
private def programAt : Quadrant ⊕ Fin 8 → RefinementProgram
  | .inl quarter => Orientation.Source.programs.get quarter
  | .inr _ => Phases.Source.program

/-- Read the same completed source head without rerunning either original producer. -/
private def headAt : Quadrant ⊕ Fin 8 → CoherentNamed
  | .inl quarter => Orientation.Source.heads.get quarter
  | .inr _ => Phases.Source.output

/-- Select the retained true coefficient derivatives of that same original phase path. -/
private def partialsAt : Quadrant ⊕ Fin 8 → VectorData (DensePolynomial Rational) 2
  | .inl quarter => Orientation.Source.partials.get quarter
  | .inr _ => Phases.Source.partials

/-- Each selected derivative view is the actual formal derivative bank of its retained original phase edge. -/
private theorem partialsAt_original (selected : Quadrant ⊕ Fin 8) :
    partialsAt selected = (edgeAt selected).derivatives := by
  cases selected with
  | inl quarter => exact Orientation.Source.partials_original quarter
  | inr radial => exact Phases.Source.partials_original radial

/-- Each completed selected head keeps its exact actual source programme. -/
private theorem headAt_original (selected : Quadrant ⊕ Fin 8) :
    headAt selected = (programAt selected).output := by
  cases selected with
  | inl quarter => exact Orientation.Source.head_original quarter
  | inr _ => rfl

/-- Genuine coefficient and domain laws admit the true polynomial turning form for every selected phase path. -/
private theorem admittedAt (selected : Quadrant ⊕ Fin 8) : (programAt selected).Admits
    (fun time => (⟨Path.turning (edgeAt selected) (partialsAt selected) 1 time, 0⟩ :
      Purelib.Data.Gaussian.Basic.Canonical)) := by
  cases selected with
  | inl quarter => exact Orientation.Source.admitted quarter
  | inr radial => exact Phases.Source.admitted radial

/-- The source getter retains the actual original internal-cell decoder and programme parent. -/
private abbrev program (original : Fin Octahedron.owner.internalEdges.length) := programAt (index original)

/-- The head getter reads only the original cell decoder and its retained completed observation. -/
private abbrev head (original : Fin Octahedron.owner.internalEdges.length) := headAt (index original)

/-- Each actual original internal cell's source admits its same retained phase path and genuine derivative bank. -/
private theorem admitted (original : Fin Octahedron.owner.internalEdges.length) : (program original).Admits
    (fun time => (⟨Path.turning (edge original) (partialsAt (index original)) 1 time, 0⟩ :
      Purelib.Data.Gaussian.Basic.Canonical)) := admittedAt (index original)

/-- The selected completed head belongs to that same original cell's retained programme. -/
private theorem head_original (original : Fin Octahedron.owner.internalEdges.length) :
    head original = (program original).output := headAt_original (index original)

/-- Equatorial cell selection retains the actual reversed programme and its complete saved head. -/
private theorem equatorial_original (quarter : Quadrant) :
    program (equatorialCell quarter) = Orientation.Source.programs.get quarter ∧
      head (equatorialCell quarter) = Orientation.Source.heads.get quarter := by
  dsimp only [program, head]
  rewrite [index_equatorial]
  exact ⟨rfl, rfl⟩

/-- Every radial cell reuses the one exact-zero source observation while its original path and scan remain distinct. -/
private theorem radial_original (radial : Fin 8) :
    program (RadialStrips.cells radial) = Phases.Source.program ∧
      head (RadialStrips.cells radial) = Phases.Source.output := by
  dsimp only [program, head]
  rewrite [index_radial]
  exact ⟨rfl, rfl⟩

/-- Retain the genuinely missing source fold in the exact original twelve-cell order. -/
public def output : CoherentNamed := Sum.sumList
  ((List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original)).map head)

/-- The original twelve-cell word removes only the eight genuinely admitted constant-path zero sources.

All twelve original cell occurrences stay ordered. Each radial occurrence
uses the same saved zero controller; the remaining four heads have the
exact original native-quarter order. No path, scan, head or programme is
identified from its projected direction or numerical winding total.
-/
private def equatorial_output : NamedEquivalent output.name Orientation.Source.output.name := by
  have removeZero (tail : CoherentNamed) : NamedEquivalent
      (CoherentNamed.add Phases.Source.output tail).name tail.name :=
    (Congruence.coherentAdd_respects Phases.Source.output (CoherentNamed.Coherence.exact 0)
      tail tail Phases.Source.output_reading (NamedEquivalent.refl _)).trans (Add.coherentAdd_zero_left tail)
  change NamedEquivalent (Sum.sumList
    ((List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original)).map head)).name _
  rewrite [original_order]
  change NamedEquivalent (CoherentNamed.add Phases.Source.output
    (CoherentNamed.add (Orientation.Source.heads.get 0)
      (CoherentNamed.add Phases.Source.output (CoherentNamed.add (Orientation.Source.heads.get 1)
        (CoherentNamed.add Phases.Source.output (CoherentNamed.add (Orientation.Source.heads.get 2)
          (CoherentNamed.add Phases.Source.output (CoherentNamed.add (Orientation.Source.heads.get 3)
            (CoherentNamed.add Phases.Source.output (CoherentNamed.add Phases.Source.output
              (CoherentNamed.add Phases.Source.output (CoherentNamed.add Phases.Source.output
                (CoherentNamed.Coherence.exact 0))))))))))))).name _
  apply (removeZero _).trans
  apply Congruence.coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _)
  apply (removeZero _).trans
  apply Congruence.coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _)
  apply (removeZero _).trans
  apply Congruence.coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _)
  apply (removeZero _).trans
  apply Congruence.coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _)
  apply (removeZero _).trans
  apply (removeZero _).trans
  apply (removeZero _).trans
  exact removeZero _

/-- The actual internal phase source reads the opposite original twelve-window frame source through genuine jets.

Signed reflection and actual coefficient admission derive the four new
source observations. The old whole-source/window comparison then retains
the same original frame programme word and its saved output, rather than
identifying these sources by equality of integer winding totals.
-/
public def frame_reading : NamedEquivalent output.name
    (CoherentNamed.neg QuotientTrace.quotientOutput).name :=
  equatorial_output.trans (Orientation.Source.output_reading.trans
    (coherentNeg_respects _ _ QuotientTrace.Windows.Observations.source_meaning))

/-- The same actual phase source has the original canonical period calibrated by the genuine reflected frame source. -/
public def period_reading : NamedEquivalent output.name (intMultiple 2 Links.Frame.period).name :=
  equatorial_output.trans Orientation.Source.period_reading

/-- The source coefficient is the winding of the same original ordered twelve phase comparisons.

The true coefficient/observation comparison establishes the source
interpretation before the independently computed scan word indexes it.
The eight radial factors remain signed constant paths with zero derivative,
not open canonical direction arcs. All original cut and carry readbacks
remain owned by the unchanged twelve supplied comparisons.
-/
private def scanned_period_reading : NamedEquivalent output.name
    (intMultiple (Lifted.sum (by decide : (0 : Rational) < 1)
      (fun original => (comparison original).traversal.turn)
      (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original))).winding
        Links.Frame.period).name := by
  have winding := congrArg Lifted.winding ordered_turn
  change (Lifted.sum (by decide : (0 : Rational) < 1)
    (fun original => (comparison original).traversal.turn)
    (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original))).winding = 2 at winding
  exact Eq.ndrec (motive := fun count : Int => NamedEquivalent output.name
    (intMultiple count Links.Frame.period).name) period_reading winding.symm

/-- The coefficient-derived phase source cancels the original frame output without changing the old filling residual. -/
private def frame_cancel : NamedEquivalent (CoherentNamed.add QuotientTrace.quotientOutput output).name
    (CoherentNamed.Coherence.exact 0).name :=
  (Congruence.coherentAdd_respects QuotientTrace.quotientOutput QuotientTrace.quotientOutput output
    (CoherentNamed.neg QuotientTrace.quotientOutput) (NamedEquivalent.refl _) frame_reading).trans
      (Neg.coherentAdd_neg_right QuotientTrace.quotientOutput)

end Source

end Purelib.Examples.Geometry.Sphere.Reference.Seams.InternalPhases

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation

/-- Read both original native corner rays in the same retained face chord frame. -/
@[expose] public def nativeRays (corner : Corner Octahedron.owner) : Point Rational × Point Rational :=
  let triangle := (realization.face corner.face).triangle
  let frame := (Chords.frames.get corner.face).map.matrix
  ⟨transform frame (triangle.edgeVectorAt corner.position),
    transform frame (triangle.rightVectorAt corner.position)⟩

/-- The retained oriented frame and original corner cache preserve positive signed noncollinearity. -/
public theorem native_orientation (corner : Corner Octahedron.owner) :
    0 < positionDeterminant (nativeRays corner).1 (nativeRays corner).2 := by
  dsimp only [nativeRays]
  rewrite [Point.Vector.transform_determinant]
  exact Arithmetic.mul_pos_direct (Chords.frames.get corner.face).oriented
    ((realization.face corner.face).triangle.edge_orientation corner.position)

/-- The same original pair supplies a nonzero signed determinant for its retained basis. -/
private theorem native_noncollinear (corner : Corner Octahedron.owner) :
    positionDeterminant (nativeRays corner).1 (nativeRays corner).2 ≠ 0 :=
  (native_orientation corner).ne'

/-- The original incoming native ray is the negative of the preceding occurrence's outgoing ray.

The dissection's cached seams supply the cyclic identity before the same
retained linear frame is applied. Different original corner occurrences
remain separate even when their physical vertex agrees.
-/
private theorem native_previous (corner : Corner Octahedron.owner) :
    (nativeRays corner).2 = opposite (nativeRays corner.previous).1 := by
  let triangle := (realization.face corner.face).triangle
  have seams := triangle.seams
  have vector : triangle.rightVectorAt corner.position =
      opposite (triangle.edgeVectorAt (Corner.previousPosition corner.position)) := by
    have casesPosition : corner.position = 0 ∨ corner.position = 1 ∨ corner.position = 2 := by
      have choices : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2 := by decide
      exact choices corner.position
    rcases casesPosition with original | original | original
    · rewrite [original]
      change triangle.first.right = opposite triangle.third.left
      exact seams.1.symm
    · rewrite [original]
      change triangle.second.right = opposite triangle.first.left
      exact seams.2.2
    · rewrite [original]
      change triangle.third.right = opposite triangle.second.left
      exact (Point.Vector.opposite_opposite triangle.third.right).symm.trans
        (congrArg opposite seams.2.1)
  dsimp only [nativeRays, Corner.previous]
  change transform _ (triangle.rightVectorAt corner.position) = _
  rewrite [vector, Point.Vector.transform_opposite]
  rfl

/-- Both native endpoints are the same original reference vectors in the supplied cached face frame. -/
public theorem native_reference (corner : Corner Octahedron.owner) :
    nativeRays corner =
      (transform (Chords.frames.get corner.face).map.matrix
        (⟨(Curved.Corners.referenceLeft corner).re, (Curved.Corners.referenceLeft corner).im⟩ : Point Rational),
      transform (Chords.frames.get corner.face).map.matrix
        (⟨(Curved.Corners.referenceRight corner).re, (Curved.Corners.referenceRight corner).im⟩ : Point Rational)) :=
  rfl

/-- The original primary face is recovered from its own finite quadrant index. -/
private theorem primary_face : ∀ face : Fin 8, face.val < 4 → Cells.primaryFace (Cells.quadrant face) = face := by
  decide

/-- The original opposite face is recovered from its own finite quadrant index. -/
public theorem opposite_face : ∀ face : Fin 8,
    ¬face.val < 4 → Cells.oppositeFace (Cells.quadrant face) = face := by
  decide

/-- The original occurrence callback reads its actual native outgoing ray in the same cached chord frame. -/
private theorem vector_original (corner : Corner Octahedron.owner) :
    Occurrences.vectorAt corner = (nativeRays corner).1 := by
  by_cases middle : corner.position.val = 1
  · have position : corner.position = 1 := Fin.ext middle
    by_cases primary : corner.face.val < 4
    · let quarter := Cells.quadrant corner.face
      have face : sourceFace quarter = corner.face := by
        change (Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.sourceCorner
          (surface := Octahedron.surface) (equatorialCell quarter) false).face = corner.face
        rewrite [source_corner]
        exact primary_face corner.face primary
      have axis : EquatorialStrips.sourceAxis quarter =
          (realization.face corner.face).triangle.edgeVectorAt corner.position := by
        dsimp only [EquatorialStrips.sourceAxis]
        rewrite [source_corner, primary_face corner.face primary, position]
        rfl
      have actual := Chords.source_reference quarter
      rewrite [face, axis] at actual
      dsimp only [Occurrences.vectorAt]
      rewrite [ite_eq_left middle, ite_eq_left primary]
      exact actual
    · let quarter := Quadrant.reflected (Cells.quadrant corner.face)
      have face : imageFace quarter = corner.face := by
        change (Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.targetCorner
          (surface := Octahedron.surface) (equatorialCell quarter) false).face = corner.face
        rewrite [target_corner, Quadrant.reflected_reflected]
        exact opposite_face corner.face primary
      have axis : EquatorialStrips.imageAxis quarter =
          opposite ((realization.face corner.face).triangle.edgeVectorAt corner.position) := by
        dsimp only [EquatorialStrips.imageAxis]
        rewrite [target_corner, Quadrant.reflected_reflected, opposite_face corner.face primary, position]
        rfl
      have actual := Chords.image_reference quarter
      rewrite [face, axis, Point.Vector.transform_opposite] at actual
      dsimp only [Occurrences.vectorAt]
      rewrite [ite_eq_left middle, ite_eq_right primary]
      dsimp only [EquatorialStrips.Orientation.imageReferencesForward]
      rewrite [vectorOfFn_apply, actual, Point.Vector.opposite_opposite]
      rfl
  · dsimp only [Occurrences.vectorAt]
    rewrite [ite_eq_right middle]
    exact (RadialStrips.Chords.ray_original corner middle).symm

/-- The actual preceding occurrence supplies the same native incoming ray with its necessary half-turn. -/
public theorem previous_vector_original (corner : Corner Octahedron.owner) :
    opposite (Occurrences.vectorAt corner.previous) = (nativeRays corner).2 :=
  (congrArg opposite (vector_original corner.previous)).trans (native_previous corner).symm

/-- The actual checked opposite-target frame retains precisely its original hemisphere sign. -/
private theorem native_sign : ∀ face : Fin 8,
    RadialStrips.Chords.sign face = if face.val < 4 then 1 else -1 := by decide

/-- Each actual outgoing native ray has the coordinate readback of its same cached chord frame. -/
private theorem native_left_value (corner : Corner Octahedron.owner) :
    (nativeRays corner).1 =
      if corner.position.val = 1 then
        (⟨2 * RadialStrips.Chords.sign corner.face, 0⟩ : Point Rational)
      else ⟨-(RadialStrips.Chords.sign corner.face),
        RadialStrips.Chords.sign corner.face * (if corner.position.val = 0 then -1 else 1)⟩ := by
  by_cases middle : corner.position.val = 1
  · rewrite [ite_eq_left middle, ← vector_original]
    dsimp only [Occurrences.vectorAt]
    rewrite [ite_eq_left middle, native_sign]
    by_cases primary : corner.face.val < 4
    · rewrite [ite_eq_left primary, (EquatorialStrips.vectors _).1, ite_eq_left primary]
      decide
    · rewrite [ite_eq_right primary]
      dsimp only [EquatorialStrips.Orientation.imageReferencesForward]
      rewrite [vectorOfFn_apply, (EquatorialStrips.vectors _).2, ite_eq_right primary]
      decide
  · rewrite [ite_eq_right middle]
    exact RadialStrips.Chords.ray_value corner middle

/-- The six shared native affine rows derive from the original face sign and cyclic corner occurrence.

The two hemispheres retain their different original cached frames. These
readbacks select identical numeric rays without identifying the original
corner occurrences or reconstructing their frame and scan banks.
-/
public theorem native_values (corner : Corner Octahedron.owner) :
    nativeRays corner =
      if (Chords.entry corner.face).2 then
        if corner.position.val = 0 then
          ((⟨1, 1⟩ : Point Rational), (⟨-1, 1⟩ : Point Rational))
        else if corner.position.val = 1 then (⟨-2, 0⟩, ⟨-1, -1⟩)
        else (⟨1, -1⟩, ⟨2, 0⟩)
      else if corner.position.val = 0 then (⟨-1, -1⟩, ⟨1, -1⟩)
        else if corner.position.val = 1 then (⟨2, 0⟩, ⟨1, 1⟩)
        else (⟨-1, 1⟩, ⟨-2, 0⟩) := by
  have right := (native_previous corner).trans
    (congrArg opposite (native_left_value corner.previous))
  have pair : nativeRays corner =
      ((if corner.position.val = 1 then
        (⟨2 * RadialStrips.Chords.sign corner.face, 0⟩ : Point Rational)
      else ⟨-(RadialStrips.Chords.sign corner.face),
        RadialStrips.Chords.sign corner.face * (if corner.position.val = 0 then -1 else 1)⟩),
      opposite (if corner.previous.position.val = 1 then
        (⟨2 * RadialStrips.Chords.sign corner.previous.face, 0⟩ : Point Rational)
      else ⟨-(RadialStrips.Chords.sign corner.previous.face),
        RadialStrips.Chords.sign corner.previous.face *
          (if corner.previous.position.val = 0 then -1 else 1)⟩)) :=
    Prod.ext (native_left_value corner) right
  apply pair.trans
  dsimp only [RadialStrips.Chords.sign, Corner.previous]
  exact (by decide : ∀ negative : Bool, ∀ position : Fin 3,
    ((if position.val = 1 then
      (⟨2 * (if negative then -1 else 1), 0⟩ : Point Rational)
    else ⟨-(if negative then -1 else 1),
      (if negative then -1 else 1) * (if position.val = 0 then -1 else 1)⟩),
    opposite (if (Corner.previousPosition position).val = 1 then
      (⟨2 * (if negative then -1 else 1), 0⟩ : Point Rational)
    else ⟨-(if negative then -1 else 1),
      (if negative then -1 else 1) * (if (Corner.previousPosition position).val = 0 then -1 else 1)⟩)) =
    if negative then
      if position.val = 0 then (⟨1, 1⟩, ⟨-1, 1⟩)
      else if position.val = 1 then (⟨-2, 0⟩, ⟨-1, -1⟩)
      else (⟨1, -1⟩, ⟨2, 0⟩)
    else if position.val = 0 then (⟨-1, -1⟩, ⟨1, -1⟩)
      else if position.val = 1 then (⟨2, 0⟩, ⟨1, 1⟩)
      else (⟨-1, 1⟩, ⟨-2, 0⟩)) (Chords.entry corner.face).2 corner.position

open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)

/-- Read both original strip reference endpoints without replacing their retained occurrence owners. -/
@[expose] public def references (corner : Corner Octahedron.owner) : Point Rational × Point Rational :=
  ⟨Occurrences.vectorAt corner, opposite (Occurrences.vectorAt corner.previous)⟩

/-- The supplied strip references are exactly the original two native corner rays in the same cached face frame. -/
public theorem references_original (corner : Corner Octahedron.owner) :
    references corner = nativeRays corner :=
  Prod.ext (vector_original corner) (previous_vector_original corner)

/-- Read the actual two adjacent native-oriented strip matrix actions at their own retained interval endpoints. -/
@[expose] public def physical (corner : Corner Octahedron.owner) : Point Rational × Point Rational :=
  ⟨transform (Occurrences.matricesAt corner 0) (Occurrences.vectorAt corner),
    opposite (transform (Occurrences.matricesAt corner.previous 1) (Occurrences.vectorAt corner.previous))⟩

/-- Both physical corner endpoints are the actions of the same original adjacent matrices on its genuine native rays. -/
public theorem physical_original (corner : Corner Octahedron.owner) :
    physical corner =
      (transform (Occurrences.matricesAt corner 0) (nativeRays corner).1,
        transform (Occurrences.matricesAt corner.previous 1) (nativeRays corner).2) := by
  apply Prod.ext
  · exact congrArg (transform (Occurrences.matricesAt corner 0)) (vector_original corner)
  · exact (Point.Vector.transform_opposite _ _).symm.trans
      (congrArg (transform (Occurrences.matricesAt corner.previous 1)) (previous_vector_original corner))

/-- Division by the fixed nonzero coefficient retains the original scalar factor. -/
private theorem scalar_half (coefficient scalar : Rational) :
    coefficient * scalar / 2 = coefficient * (scalar / 2) := by
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The saved lower image endpoint derives its actual coefficient matrix and original positive common-time clearing. -/
private theorem image_lower_matrix (quarter : Quadrant) :
    EquatorialStrips.imageMatrices quarter 0 =
      Matrix.scalarScale (CommonTime.clearing quarter 0) (⟨1, -1, 1, 1⟩ : Matrix Rational) := by
  have real := congrArg Pair.re (image_lower quarter)
  have imaginary := congrArg Pair.im (image_lower quarter)
  dsimp only [Purelib.Geometry.Rational.Plane.Turn.Path.value] at real imaginary
  dsimp only [EquatorialStrips.imageMatrices, EquatorialStrips.coefficientMatrix]
  rewrite [real, imaginary]
  dsimp only [Matrix.scalarScale, Pair.scale]
  simp only [scalar_half, (show (2 : Rational) / 2 = 1 from by decide), -eq_self, -iff_self]
  apply Matrix.ext <;> ring1

/-- The independently retained upper image endpoint gives its own actual cleared coefficient matrix. -/
private theorem image_upper_matrix (quarter : Quadrant) :
    EquatorialStrips.imageMatrices quarter 1 =
      Matrix.scalarScale (CommonTime.clearing quarter 1) (⟨8, 8, -8, 8⟩ : Matrix Rational) := by
  have real := congrArg Pair.re (image_upper quarter)
  have imaginary := congrArg Pair.im (image_upper quarter)
  dsimp only [Purelib.Geometry.Rational.Plane.Turn.Path.value] at real imaginary
  dsimp only [EquatorialStrips.imageMatrices, EquatorialStrips.coefficientMatrix]
  rewrite [real, imaginary]
  dsimp only [Matrix.scalarScale, Pair.scale]
  simp only [scalar_half,
    (show (16 : Rational) / 2 = 8 from by decide),
    (show (-16 : Rational) / 2 = -8 from by decide), -eq_self, -iff_self]
  apply Matrix.ext <;> ring1

/-- The native initial endpoint retains its genuine reflected matrix and independent clearing. -/
public theorem initial_matrix (corner : Corner Octahedron.owner) :
    Occurrences.matricesAt corner 0 =
      if corner.position.val = 1 then
        if corner.face.val < 4 then (⟨1, 1, -1, 1⟩ : Matrix Rational)
        else Matrix.scalarScale (CommonTime.clearing (Quadrant.reflected (Cells.quadrant corner.face)) 1)
          ⟨8, 8, -8, 8⟩
      else Matrix.identity := by
  dsimp only [Occurrences.matricesAt]
  have time : (1 : Rational) - 0 = 1 := by decide
  rewrite [time]
  by_cases middle : corner.position.val = 1
  · simp only [ite_eq_left middle]
    by_cases primary : corner.face.val < 4
    · simp only [ite_eq_left primary]
      exact source_upper_matrix _
    · simp only [ite_eq_right primary]
      exact image_upper_matrix _
  · simp only [ite_eq_right middle]
    rfl

/-- The same strip's terminal endpoint retains the other actual coefficient matrix and its own clearing. -/
public theorem terminal_matrix (corner : Corner Octahedron.owner) :
    Occurrences.matricesAt corner 1 =
      if corner.position.val = 1 then
        if corner.face.val < 4 then (⟨8, -8, 8, 8⟩ : Matrix Rational)
        else Matrix.scalarScale (CommonTime.clearing (Quadrant.reflected (Cells.quadrant corner.face)) 0)
          ⟨1, -1, 1, 1⟩
      else Matrix.identity := by
  dsimp only [Occurrences.matricesAt]
  have time : (1 : Rational) - 1 = 0 := by decide
  rewrite [time]
  by_cases middle : corner.position.val = 1
  · simp only [ite_eq_left middle]
    by_cases primary : corner.face.val < 4
    · simp only [ite_eq_left primary]
      exact source_lower_matrix _
    · simp only [ite_eq_right primary]
      exact image_lower_matrix _
  · simp only [ite_eq_right middle]
    rfl

/-- The original checked source or opposite-target chord frame keeps its actual hemisphere branch. -/
public theorem native_side : ∀ face : Fin 8,
    (Chords.entry face).2 = if face.val < 4 then false else true := by decide

/-- Every physical endpoint pair derives from its actual adjacent matrices and retained common-time clearings.

The equatorial and radial occurrences remain chronological and separate.
The two image endpoint clearings are the original independently retained
values, not a common scale assigned from endpoint directions.
-/
public theorem physical_value (corner : Corner Octahedron.owner) :
    physical corner =
      if corner.face.val < 4 then
        if corner.position.val = 0 then ((⟨-1, -1⟩ : Point Rational), (⟨1, -1⟩ : Point Rational))
        else if corner.position.val = 1 then (⟨2, -2⟩, ⟨1, 1⟩)
        else (⟨-1, 1⟩, ⟨-16, -16⟩)
      else if corner.position.val = 0 then (⟨1, 1⟩, ⟨-1, 1⟩)
        else if corner.position.val = 1 then
          (Point.Vector.scale
            (CommonTime.clearing (Quadrant.reflected (Cells.quadrant corner.face)) 1) ⟨-16, 16⟩, ⟨-1, -1⟩)
        else (⟨1, -1⟩, Point.Vector.scale
          (CommonTime.clearing (Quadrant.reflected (Cells.quadrant corner.face)) 0) ⟨2, 2⟩) := by
  cases corner with
  | mk face position =>
    have positions : position = 0 ∨ position = 1 ∨ position = 2 :=
      (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position
    rcases positions with rfl | rfl | rfl
    · rewrite [physical_original, initial_matrix, terminal_matrix, native_values, native_side]
      dsimp only [Corner.previous, Corner.previousPosition]
      by_cases primary : face.val < 4
      · simp only [
          ite_eq_left primary,
          ite_eq_left (show ((0 : Fin 3).val = 0) from by decide),
          ite_eq_right (show ¬((0 : Fin 3).val = 1) from by decide),
          ite_eq_right (show ¬((2 : Fin 3).val = 1) from by decide),
          ite_eq_right (show ¬(false = true) from by decide), -eq_self, -iff_self]
        apply Prod.ext <;> apply Point.ext <;>
          dsimp only [Matrix.identity, Matrix.scalarScale, transform,
            Point.Vector.scale] <;> ring1
      · simp only [
          ite_eq_right primary,
          ite_eq_left (show ((0 : Fin 3).val = 0) from by decide),
          ite_eq_right (show ¬((0 : Fin 3).val = 1) from by decide),
          ite_eq_right (show ¬((2 : Fin 3).val = 1) from by decide),
          ite_eq_left (show true = true from rfl), -eq_self, -iff_self]
        apply Prod.ext <;> apply Point.ext <;>
          dsimp only [Matrix.identity, Matrix.scalarScale, transform,
            Point.Vector.scale] <;> ring1
    · rewrite [physical_original, initial_matrix, terminal_matrix, native_values, native_side]
      dsimp only [Corner.previous, Corner.previousPosition]
      by_cases primary : face.val < 4
      · simp only [
          ite_eq_left primary,
          ite_eq_right (show ¬((1 : Fin 3).val = 0) from by decide),
          ite_eq_left (show ((1 : Fin 3).val = 1) from by decide),
          ite_eq_right (show ¬((0 : Fin 3).val = 1) from by decide),
          ite_eq_right (show ¬(false = true) from by decide), -eq_self, -iff_self]
        apply Prod.ext <;> apply Point.ext <;>
          dsimp only [Matrix.identity, Matrix.scalarScale, transform,
            Point.Vector.scale] <;> ring1
      · simp only [
          ite_eq_right primary,
          ite_eq_right (show ¬((1 : Fin 3).val = 0) from by decide),
          ite_eq_left (show ((1 : Fin 3).val = 1) from by decide),
          ite_eq_right (show ¬((0 : Fin 3).val = 1) from by decide),
          ite_eq_left (show true = true from rfl), -eq_self, -iff_self]
        apply Prod.ext <;> apply Point.ext <;>
          dsimp only [Matrix.identity, Matrix.scalarScale, transform,
            Point.Vector.scale] <;> ring1
    · rewrite [physical_original, initial_matrix, terminal_matrix, native_values, native_side]
      dsimp only [Corner.previous, Corner.previousPosition]
      by_cases primary : face.val < 4
      · simp only [
          ite_eq_left primary,
          ite_eq_right (show ¬((2 : Fin 3).val = 0) from by decide),
          ite_eq_right (show ¬((2 : Fin 3).val = 1) from by decide),
          ite_eq_left (show ((1 : Fin 3).val = 1) from by decide),
          ite_eq_right (show ¬(false = true) from by decide), -eq_self, -iff_self]
        apply Prod.ext <;> apply Point.ext <;>
          dsimp only [Matrix.identity, Matrix.scalarScale, transform,
            Point.Vector.scale]
        all_goals first | ring1 | (rewrite (config := {transparency := .default}) [ite_eq_left primary]; ring1)
      · simp only [
          ite_eq_right primary,
          ite_eq_right (show ¬((2 : Fin 3).val = 0) from by decide),
          ite_eq_right (show ¬((2 : Fin 3).val = 1) from by decide),
          ite_eq_left (show ((1 : Fin 3).val = 1) from by decide),
          ite_eq_left (show true = true from rfl), -eq_self, -iff_self]
        apply Prod.ext <;> apply Point.ext <;>
          dsimp only [Matrix.identity, Matrix.scalarScale, transform,
            Point.Vector.scale]
        all_goals first | ring1 | (rewrite (config := {transparency := .default}) [ite_eq_right primary]; ring1)

/-- The actual initial tangent scale retains its own native image clearing only at the initial equatorial corner. -/
@[expose] public def initialWeight (corner : Corner Octahedron.owner) : Rational :=
  if corner.position.val = 1 then
    if corner.face.val < 4 then 1
    else 8 * CommonTime.clearing (Quadrant.reflected (Cells.quadrant corner.face)) 1
  else 1

/-- The terminal tangent scale retains the independent final clearing and original finite polynomial factor. -/
@[expose] public def terminalWeight (corner : Corner Octahedron.owner) : Rational :=
  if corner.position.val = 2 then
    if corner.face.val < 4 then 16
    else 2 * CommonTime.clearing (Quadrant.reflected (Cells.quadrant corner.face)) 0
  else 1

/-- The true original common-time domain proves the computed initial endpoint scale strictly positive. -/
public theorem initialWeight_positive (corner : Corner Octahedron.owner) : 0 < initialWeight corner := by
  dsimp only [initialWeight]
  split
  · split
    · decide
    · exact Arithmetic.mul_pos_direct (by decide) (CommonTime.clearing_positive _ 1 (by decide))
  · decide

/-- The other actual endpoint keeps its own independently proved strictly positive scale. -/
public theorem terminalWeight_positive (corner : Corner Octahedron.owner) : 0 < terminalWeight corner := by
  dsimp only [terminalWeight]
  split
  · split
    · decide
    · exact Arithmetic.mul_pos_direct (by decide) (CommonTime.clearing_positive _ 0 (by decide))
  · decide

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs
